"""Type checking for Deduce types, terms, calls, patterns, and unions.

File charter:
- Put code here when it checks or synthesizes term types, validates type
  expressions, resolves overloaded calls, checks patterns and constructors,
  enforces recursive-call escape/count rules, or validates union strict
  positivity and parameter polarity.
- Keep proof rules in ``checker_proofs.py`` and statement phase ordering in
  ``checker_pipeline.py``. This module should answer "what type does this
  expression have?" and "is this type-shaped thing valid?".
- Helpers for view-recursive declarations may live here only when they are
  needed by type checking itself; orchestration of view declarations belongs in
  ``checker_pipeline.py``.
"""

from pathlib import Path
from collections.abc import Sequence
from typing import TypeAlias as TypingTypeAlias, cast

from lark.tree import Meta

from abstract_syntax.ops import _walk_ast_descendants
from abstract_syntax import (
    All,
    And,
    AssocType,
    ConceptMember,
    Array,
    ArrayGet,
    ArrayLength,
    ArrayType,
    Bool,
    BoolType,
    Call,
    Conditional,
    Env,
    Formula,
    FunctionType,
    GenRecFun,
    Generic,
    GenericUnknownInst,
    Hole,
    IfThen,
    Numeral,
    uint_name,
    IntType,
    Lambda,
    MakeArray,
    Mark,
    MutableArrayType,
    Omitted,
    Or,
    OverloadType,
    OverloadedVar,
    Pattern,
    PatternBool,
    PatternCons,
    RecFun,
    ResolvedVar,
    Some,
    Switch,
    SwitchCase,
    TAnnote,
    TLet,
    Term,
    TermInst,
    Type,
    ObjectDecl,
    TypeAlias,
    TypeInst,
    TypeType,
    Constructor,
    Union,
    Var,
    VarRef,
    get_type_name,
    ViewDecl,
    base_name,
    bijective_view_for_source_type,
    callable_name,
    is_associative,
    is_infix_operator,
    isNumberConstant,
    tower_conversion,
    tower_rank,
    type_match,
    type_names,
    WhereClause,
    where_params,
)
from checker_common import *
from error import MatchFailed, UserError, internal_error, user_error, wrap_user_error, error_header
from flags import (
    get_postulate_report, get_verbose, record_implicit_use, swap_implicit_uses,
)

TypeExpr: TypingTypeAlias = Type | VarRef
TypeMatching: TypingTypeAlias = dict[str, TypeExpr | None]
ViewInstantiation: TypingTypeAlias = tuple[object, TypeExpr, TypeExpr]
ViewMatch: TypingTypeAlias = tuple[ViewDecl, TypeExpr, TypeExpr]
PatternCoverage: TypingTypeAlias = dict[str, bool]
# The functions whose body is being checked: a `recursive` function, or
# every function of a mutually recursive group.
RecursiveName: TypingTypeAlias = tuple[str, ...] | None
SubtermNames: TypingTypeAlias = Sequence[str]
ParamBindings: TypingTypeAlias = list[tuple[str, Type]]

def _type_base_name(typ: TypeExpr | None) -> str | None:
  if typ is None:
    return None
  if isinstance(typ, VarRef):
    return cast(str, typ.get_name()).split('.')[0]
  match typ:
    case TypeInst(_, inner_typ, _):
      return _type_base_name(inner_typ)
    case GenericUnknownInst(_, inner_typ):
      return _type_base_name(inner_typ)
    case _:
      return None

def _type_named(typ: TypeExpr | None, name: str) -> bool:
  return _type_base_name(typ) == name or (typ is not None and str(typ) == name)

def _var_ref_base_name(term: Term) -> str | None:
  if isinstance(term, VarRef):
    return cast(str, term.get_name()).split('.')[0]
  return None

# A mutable-array index must be `UInt`: `length(a)` is typed as the stdlib list
# length (`UInt`) and the `<` overloads compare homogeneous pairs, so only a
# `UInt` index can form the natural `i < length(a)` bound. Checked on the
# mutable-array path only (#1117); pure-array indexing is left untouched.
def _check_array_index_type(index: Term) -> None:
  if _type_named(index.typeof, 'UInt'):
    return
  user_error(index.location,
             'a mutable-array index must be a UInt, not '
             + str(index.typeof))

def _array_length_result_type(loc: Meta, rator: Term) -> Type:
  # The result type of `length` applied to an array handle is whatever the
  # in-scope `length` function returns for a list (`UInt` in the stdlib). We
  # read it off the resolved operator so no `UInt` node is fabricated here and
  # `length(a)` on an array agrees with `length` on a list.
  match rator.typeof:
    case FunctionType(_, _, _, return_type):
      return return_type
    case OverloadType(_, overloads):
      for _, overload_type in overloads:
        if isinstance(overload_type, FunctionType):
          return overload_type.return_type
  user_error(loc, 'cannot determine the result type of length for an array; '
                  'is the standard library imported?')

def _length_of_array(
    loc: Meta, rator: Term, args: list[Term], env: Env,
    recfun: RecursiveName, subterms: SubtermNames,
) -> Term | None:
  # `length(a)` where `a` is a mutable-array handle `[T]!` types as the
  # array-length type (`UInt`) and stays symbolic (#1117). Returns None for any
  # other `length` call -- including on a pure `[T]` array -- so the caller
  # falls back to the ordinary list-`length` resolution. Scoping the intercept
  # to `[T]!` keeps `ArrayLength` confined to procedure specifications and
  # array-bounds obligations, which never reach the recursive-call or compiler
  # walkers that pure runtime terms do.
  if len(args) != 1 or _var_ref_base_name(rator) != 'length':
    return None
  new_arg = type_synth_term(args[0], env, recfun, subterms)
  if not isinstance(new_arg.typeof, MutableArrayType):
    return None
  new_rator = type_synth_term(rator, env, recfun, subterms)
  return ArrayLength(loc, _array_length_result_type(loc, new_rator), new_arg)

# Lazy adapter for checker_pipeline._instantiate_view_type: a module-level
# import would close the cycle
# checker_types -> checker_pipeline -> checker_induction -> checker_proofs
# -> checker_types and crash at import time.
def _instantiate_view_type(
    loc: Meta, typ: TypeExpr, env: Env
) -> ViewInstantiation | None:
  import checker_pipeline
  return cast(ViewInstantiation | None,
              checker_pipeline._instantiate_view_type(loc, typ, env))

def _term_bijective_view_for_source_type(
    loc: Meta, typ: TypeExpr, env: Env
) -> ViewMatch | None:
  match = bijective_view_for_source_type(loc, cast(Type, typ), env)
  if match is None:
    return None
  view, source_ty, target_ty, _ = match
  return view, source_ty, target_ty

def _switch_subject_via_bijective_view(
    loc: Meta,
    new_subject: Term,
    source_ty: TypeExpr,
    cases: list[SwitchCase],
    env: Env,
    recfun: RecursiveName,
    subterms: SubtermNames,
) -> tuple[Term, TypeExpr] | None:
  view_match = _term_bijective_view_for_source_type(loc, source_ty, env)
  if view_match is None:
    return None
  view, _, target_ty = view_match
  target_union = lookup_union(loc, target_ty, env)
  if not any(switch_pattern_could_match_alts(c.pattern,
                                             target_union.alternatives)
             for c in cases):
    return None
  checked_view = type_check_term(
      view_call(loc, view.into, new_subject), target_ty, env, recfun,
      subterms)
  return checked_view, target_ty

def _has_overload_type(ty: TypeExpr | None) -> bool:
  """Whether ``ty`` is, or contains, the type of an overloaded constant
  such as ``zero`` (``Nat`` or the ``UInt`` view), e.g. ``List<(zero:
  Nat & zero: UIntView)>``. Such a term should take its type from its
  context rather than impose one on it (issues #1232, #1236)."""
  return any(isinstance(n, OverloadType) for n in _walk_ast_descendants(ty))

def _ambiguous_overload_error(loc: Meta, term: Term, ty: TypeExpr | None) -> None:
  """Report that ``term``, whose type ``ty`` contains an overloaded
  constant's type, could not be given a single type by its context, e.g.
  ``zero`` in ``pair(zero, suc(zero))`` (issue #1237)."""
  over = next(n for n in _walk_ast_descendants(ty) if isinstance(n, OverloadType))
  name = base_name(over.types[0][0])
  user_error(loc, str(term) + ' is ambiguous here: '
             + ('it' if str(term) == name else name)
             + ' could have any of these types:\n\t'
             + '\n\t'.join(str(t) for (_, t) in over.types)
             + '\nAdd a type annotation to disambiguate, e.g. ('
             + name + ' : ' + str(over.types[0][1]) + ')')

def _select_overload(
    loc: Meta,
    call: Call,
    arg: Term,
    over: OverloadType,
    typarams: list[str],
    type_params: list[ResolvedVar],
    param_type: Type,
    matching: TypeMatching,
) -> Type:
  """The type of the overloaded ``arg`` to use for a generic function's
  parameter of type ``param_type``: the one member of ``over`` that matches
  it, e.g. for ``divides`` passed to a parameter of type ``fn T, T -> bool``.
  Several members matching is an error, because the choice decides the
  type arguments."""
  candidates: list[tuple[Type, TypeMatching]] = []
  for (_, ty) in over.types:
    trial = dict(matching)
    try:
      type_match(loc, type_params, param_type, ty, trial)
      candidates.append((ty, trial))
    except MatchFailed:
      pass
  if len(candidates) == 1:
    return candidates[0][0]
  if not candidates:
    raise MatchFailed(loc, lambda: str(over) + " does not match " + str(param_type))
  (ty, trial) = candidates[0]
  choices = '\nChoose one with a type annotation:\n\t(' \
      + str(arg) + ' : ' + str(ty) + ')'
  if all(x in trial for x in typarams):
    choices += '\nor by giving the type arguments:\n\t@' + str(call.rator) \
        + '<' + ', '.join(str(trial[x]) for x in typarams) + '>(' \
        + ', '.join(str(a) for a in call.args) + ')'
  user_error(loc, str(arg) + ' is overloaded and more than one of its types'
             + ' matches the parameter type ' + str(param_type) + ':\n\t'
             + '\n\t'.join(str(t) for (t, _) in candidates) + choices)

def _is_generic_unknown_argument(arg: Term, env: Env) -> bool:
  match arg:
    case Mark(_, _, subject):
      return _is_generic_unknown_argument(subject, env)
    case OverloadedVar(_, _, _) | ResolvedVar(_, _, _):
      return isinstance(env.get_type_of_term_var(arg), GenericUnknownInst)
    case _:
      return False

def _annotate_lambda(arg: Term, param_type: Type, type_params: list[str]) -> Term:
  """Give an untyped parameter of the lambda `arg` its type from `param_type`
  once the other arguments have fixed it, so that its body's type can fix
  the rest: in `image({1, 2}, fun x { 2 * x })`, `x : UInt` (#1462)."""
  match arg, param_type:
    case Lambda(loc, ty, params, body), FunctionType(_, [], ptys, _) \
        if len(params) == len(ptys) \
        and not any(p.free_vars() & set(type_params) for p in ptys):
      return Lambda(loc, ty, [(x, t or p) for ((x, t), p) in zip(params, ptys)], body)
  return arg

def type_check_call_funty(
    loc: Meta,
    new_rator: Term,
    args: list[Term],
    env: Env,
    recfun: RecursiveName,
    subterms: SubtermNames,
    ret_ty: TypeExpr | None,
    call: Call,
    typarams: list[str],
    param_types: list[Type],
    return_type: Type,
    where: WhereClause | None = None,
) -> Call:
  assoc_name = callable_name(new_rator)
  is_assoc = assoc_name is not None and is_associative(loc, assoc_name,
                                                       return_type, env)
  if get_verbose():
      print('is_assoc? ' + (assoc_name or '<anonymous>') + ' : '
            + str(return_type) + ' = ' + str(is_assoc))
  if (is_assoc and len(args) < len(param_types)) \
      or ((not is_assoc) and len(args) != len(param_types)):
    user_error(loc, 'incorrect number of arguments in call:\n\t' + str(call) \
          + '\n\texpected ' + str(len(param_types)) \
          + ' arguments, not ' + str(len(args)))
  # We force associative operators to have the same param type
  if is_assoc:
    param_types = [param_types[0]] * len(args)

  if len(typarams) == 0:
    if ret_ty != None and ret_ty != return_type:
      user_error(
          loc,
          'expected ' + str(ret_ty) + ' but the call returns '
          + str(return_type),
      )
    new_args: list[Term] = []
    for (param_type, arg) in zip(param_types, args):
      new_args.append(type_check_term(arg, param_type, env, recfun, subterms))
    return Call(loc, return_type, new_rator, new_args)
  else:
    #print('type check call to generic: ' + str(call))
    matching: TypeMatching = {}
    # If there is an expected return type, match that first. The proxies
    # of the where clause's associated types (#1321) are matched too; the
    # models determine them, and must agree.
    proxies = where.proxies() if where else []
    type_params = type_names(loc, typarams + proxies)
    if ret_ty:
      try:
          type_match(loc, type_params, return_type, ret_ty, matching)
      except MatchFailed:
        new_msg = 'expected type ' + str(ret_ty) + '\n' \
            + '\tbut the call ' + str(call) + '\n' \
            + '\thas return type ' + str(return_type) + '\n\n' \
            + '\tinferred type arguments: ' \
            + ', '.join([base_name(x) + ' := ' + str(ty) \
                         for (x,ty) in matching.items()])
        user_error(call.location, new_msg)
          
    # If we have already deduced the type parameters in the parameter type,
    # then we can check the term. Otherwise, we synthesize the term's type
    # and match it against the parameter type.
    try:
      checked_args: list[Term | None] = [None] * len(args)
      delayed_args: list[tuple[int, Term, Type]] = []
      for index, (arg, param_ty) in enumerate(zip(args, param_types)):
          param_type = param_ty.substitute(matching)
          fvs = param_type.free_vars()\
                          .intersection(set([ty.name for ty in type_params]))
          if get_verbose():
            print('arg = ' + str(arg))
            print('param_type = ' + str(param_type))
            print('fvs = ' + ', '.join([base_name(x) for x in fvs]) + '\n')
          if len(fvs) == 0:
            new_arg = type_check_term(arg, param_type, env, recfun, subterms)
          elif _is_generic_unknown_argument(arg, env):
            delayed_args.append((index, arg, param_ty))
            continue
          else:
            try:
              new_arg = type_synth_term(
                  _annotate_lambda(arg, param_type, [ty.name for ty in type_params]),
                  env, recfun, subterms)
            except UserError:
              # A call with no arguments, such as `∅` in `∅ ⊆ single(1)`,
              # may get its type only from the context: check it after
              # the other arguments, which may fix the type parameters
              # (#1457). If they do not, synthesizing it again reports
              # the error.
              if not (isinstance(arg, Call) and not arg.args):
                raise
              delayed_args.append((index, arg, param_ty))
              continue
            if _has_overload_type(new_arg.typeof):
              # An overloaded constant such as `zero` (Nat or UInt view):
              # let the other arguments fix the type parameters first,
              # then check it against the result (issue #1232).
              delayed_args.append((index, arg, param_ty))
              continue
            type_match(loc, type_params, param_type, new_arg.typeof, matching)
          checked_args[index] = new_arg

      for (index, arg, param_ty) in delayed_args:
          param_type = param_ty.substitute(matching)
          fvs = param_type.free_vars()\
                          .intersection(set([ty.name for ty in type_params]))
          if len(fvs) == 0:
            new_arg = type_check_term(arg, param_type, env, recfun, subterms)
          else:
            new_arg = type_synth_term(arg, env, recfun, subterms)
            if isinstance(new_arg.typeof, OverloadType) \
               and not isinstance(param_type, VarRef):
              new_arg = type_check_term(
                  arg, _select_overload(loc, call, arg, new_arg.typeof, typarams,
                                        type_params, param_type, matching),
                  env, recfun, subterms)
            type_match(loc, type_params, param_type, new_arg.typeof, matching)
          checked_args[index] = new_arg
    except (UserError, MatchFailed) as e:
        context = '\n\n\t' + 'in context of call ' + str(call) + '\n' \
            + '\tfunction type: ' + str(FunctionType(loc, typarams, param_types,
                                                     return_type))
        # A type argument bound to an overloaded constant's type is not a
        # real type, so leave it out (issue #1237).
        inferred = [base_name(x) + ' := ' + str(ty)
                    for (x, ty) in matching.items() if not _has_overload_type(ty)]
        if inferred:
          context += '\n\tinferred type arguments: ' + ', '.join(inferred)
        raise wrap_user_error(e, context) from e

    # The where clause's same-type constraints determine some type
    # parameters from the others (#1321).
    for (x, ty) in where.solution.items() if where else []:
      if x in typarams and x not in matching:
        matching[x] = ty.substitute(matching)

    # Were all the type parameters deduced?
    for x in typarams:
        if x not in matching.keys():
            user_error(loc, 'in call ' + str(call) \
                  + '\n\tcould not deduce a type for ' \
                  + base_name(x) + ' to instantiate ' + str(call.rator) \
                  + '\n\twhose type is: ' + str(new_rator.typeof))

    missing_args = [
        str(index) for index, arg in enumerate(checked_args) if arg is None
    ]
    if missing_args:
      internal_error(loc, 'internal error in generic call: unchecked arguments for '
                     + ', '.join(missing_args))
    new_checked_args = [arg for arg in checked_args if arg is not None]
    type_args = [cast(Type, matching[x]) for x in typarams]
    inst_return_type = return_type.substitute(matching)
    inst_rator = instantiate_term(
        loc, new_rator, FunctionType(loc, typarams, param_types, return_type,
                                     where=where),
        type_args, True, call.models, env)
    if where is not None and proxies:
      inst_return_type = cast(FunctionType, inst_rator.typeof).return_type
      for ((i, t, p), ty) in zip([a for a in where.assoc if a[2] in proxies],
                                 inst_rator.assoc):
        if p in matching and matching[p] != ty:
          user_error(loc, 'in call ' + str(call) + '\n\t@'
                     + str(i.substitute(matching)) + '.' + base_name(t)
                     + ' is ' + str(ty) + ', not ' + str(matching[p]))
    ret = Call(loc, inst_return_type, inst_rator, new_checked_args)
    # print('{{{ type deduction for call: ' + str(ret))
    # print('arg_types: ' + ', '.join([str(arg.typeof) for arg in new_args]))
    # print(', '.join([x + ' = ' + str(t) for (x,t) in matching.items()]))
    # print('inst return type = ' + str(inst_return_type))
    # print('env:\n' + env.term_vars_str())
    # print('}}}')
    return ret

def instantiate_term(loc: Meta, subject: Term, funty: Type, type_args: list[Type],
                inferred: bool, models: list[str], env: Env) -> TermInst:
  """``subject<type_args>``. For a function type with a where clause,
  this is F^G's type application (#1282): look up the models of its
  concepts at ``type_args`` among ``models`` (or the where clauses in
  scope) and pass their operations."""
  retty = _instantiation_result_type(loc, funty, type_args,
                                     'cannot instantiate a term of type ')
  dicts: list[Term] = []
  proxy_types: list[Type] = []
  if isinstance(funty, FunctionType) and funty.where is not None:
    from checker_concepts import where_arguments
    where = funty.where.substitute(dict(zip(funty.type_params, type_args)))
    dicts, assoc = where_arguments(loc, where, models, env)
    retty = retty.substitute(assoc)
    proxy_types = [cast(Type, assoc[p]) for p in where.proxies()]
  return TermInst(loc, retty, subject, type_args, inferred, dicts=dicts,
                  assoc=proxy_types, models=models)

def where_fun_type(loc: Meta, typarams: list[str], params: list[Type],
                   returns: Type, where: WhereClause | None) -> FunctionType:
  """The type of a function whose parameters ``params`` end with the
  operations of its where clause (#1282): `∀typarams where {...}` over
  the parameters the programmer wrote."""
  k = len(where.operations()) if where else 0
  return FunctionType(loc, typarams, params[:len(params) - k], returns,
                      where=where)

def _function_type_covers(loc: Meta, general: Type, specific: Type) -> bool:
  """Return true when every call accepted by ``specific`` also fits
  ``general`` by instantiating ``general``'s type parameters."""
  match (general, specific):
    case (FunctionType(_, general_typarams, general_params, general_return),
          FunctionType(_, _, specific_params, specific_return)) \
        if len(general_params) == len(specific_params):
      type_params = type_names(loc, general_typarams)
      matching: TypeMatching = {}
      try:
        for (general_param, specific_param) in zip(general_params, specific_params):
          type_match(loc, type_params, general_param, specific_param, matching)
        type_match(loc, type_params, general_return, specific_return, matching)
        return True
      except MatchFailed:
        return False
    case _:
      return False

def _is_strictly_more_specific(loc: Meta, lhs: Type, rhs: Type) -> bool:
  return _function_type_covers(loc, rhs, lhs) \
      and not _function_type_covers(loc, lhs, rhs)

def type_check_call_helper(
    loc: Meta,
    new_rator: Term,
    args: list[Term],
    env: Env,
    recfun: RecursiveName,
    subterms: SubtermNames,
    ret_ty: TypeExpr | None,
    call: Call,
) -> Call:
  if get_verbose():
      print('tc_call_helper(' + str(call) + ') rator type: ' + str(new_rator.typeof))
  funty = new_rator.typeof
  match funty:
    case OverloadType(_, overloads):
      global _call_memo
      outer_memo = _call_memo
      if _call_memo is None:
        _call_memo = {}
      try:
        return _resolve_overload(loc, new_rator, overloads, args, env, recfun,
                                 subterms, ret_ty, call, outer_memo is None)
      finally:
        _call_memo = outer_memo
    case FunctionType(_, typarams, param_types, return_type, where=where):
      return type_check_call_funty(loc, new_rator, args, env, recfun, subterms, ret_ty, call,
                                   typarams, param_types, return_type, where)
    case _:
      user_error(loc, 'expected operator to have function type, not ' + str(funty))

def _is_whole(typ: TypeExpr | None) -> bool:
  return any(_type_named(typ, name) for name in ('UInt', 'Int', 'Nat'))

def _whole_division(term: Term) -> Call | None:
  """The first `a / b` of two whole numbers in the checked ``term``."""
  for node in [term, *_walk_ast_descendants(term)]:
    if isinstance(node, Call) and len(node.args) == 2 \
       and callable_name(node.rator) is not None \
       and base_name(cast(str, callable_name(node.rator))) == '/' \
       and all(_is_whole(a.typeof) for a in node.args):
      return node
  return None

def _division_hint(division: Call) -> str:
  """What to write instead of a `/` that gives a Rat where a whole number
  is expected (#1478)."""
  loc = division.location
  int_div = str(Call(loc, None, Var(loc, None, '÷'), division.args))
  return ('\n`/` gives a fraction (a Rat); for whole-number division write\n\t'
          + int_div + '\n(ASCII ' + int_div.replace(' ÷ ', ' ./. ') + ')')

def _a(ty: TypeExpr | None) -> str:
  """``ty`` with an indefinite article: `a UInt`, `an Int`."""
  s = str(ty)
  return ('an ' if s[:1] in ('A', 'E', 'I', 'O', 'a', 'e', 'i', 'o') else 'a ') + s

def _type_list(types: list[TypeExpr], conj: str) -> str:
  """`UInt, Int or Rat`: the numbers of the tower first, narrowest first."""
  ranked = sorted(types, key=lambda t: r if (r := tower_rank(t)) is not None else 9)
  names = list(dict.fromkeys(str(t) for t in ranked))
  shown = names[:6] + (['…'] if len(names) > 6 else [])
  return shown[0] if len(shown) == 1 \
    else ', '.join(shown[:-1]) + ' ' + conj + ' ' + shown[-1]

def _one_of(types: list[TypeExpr]) -> str:
  """`a UInt, Int or Rat`."""
  return _a(cast(TypeExpr, _type_list(types, 'or')))

_ORDINALS = ('first', 'second', 'third', 'fourth', 'fifth', 'sixth')

def _known(arg_types: list[TypeExpr | None]) -> list[TypeExpr | None]:
  """``arg_types`` for ``_fits``: an overloaded constant's type, as that
  of ``zero``, fits whatever its context needs."""
  return [None if _has_overload_type(t) else t for t in arg_types]

def _fits(loc: Meta, funty: FunctionType, positions: Sequence[int],
          arg_types: list[TypeExpr | None]) -> bool:
  """Whether ``funty`` takes the argument types at ``positions`` together.
  An unknown argument type (None) fits anything."""
  matching: TypeMatching = {}
  try:
    for i in positions:
      if arg_types[i] is not None:
        type_match(loc, type_names(loc, funty.type_params), funty.param_types[i],
                   arg_types[i], matching)
    return True
  except MatchFailed:
    return False

def _result_fits(loc: Meta, funty: FunctionType, ret_ty: TypeExpr | None) -> bool:
  return _fits(loc, FunctionType(loc, funty.type_params, [funty.return_type],
                                 funty.return_type), [0], _known([ret_ty]))

def _why_no_match(loc: Meta, call: Call, rator: Term, funtys: list[FunctionType],
                  args: list[Term], arg_types: list[TypeExpr | None],
                  ret_ty: TypeExpr | None) -> str:
  """One line that says why no overload of ``rator`` fits the call,
  from the overloads themselves (#1487): wrong number of arguments; one
  argument that fits no overload given the others; arguments that each
  fit some overload but not one together; arguments that fit but a
  result of the wrong type; or arguments that fit no overload."""
  name = '`' + str(base_name(cast(str, callable_name(rator)))) + '`'
  k = len(args)
  arity = [f for f in funtys if len(f.param_types) == k]
  known = _known(arg_types)
  if not arity:
    counts = sorted({len(f.param_types) for f in funtys})
    return name + ' takes ' + ' or '.join(str(c) for c in counts) + ' argument' \
      + ('' if counts == [1] else 's') + ', but ' + str(k) \
      + (' was' if k == 1 else ' were') + ' given'
  fit = [f for f in arity if _fits(loc, f, range(k), known)]
  if fit:
    if ret_ty is not None and not any(_result_fits(loc, f, ret_ty) for f in fit):
      return '`' + str(call) + '` is ' + _one_of([f.return_type for f in fit]) \
        + ', but ' + _a(ret_ty) + ' is expected here'
    return 'none of the overloads of ' + name + ' fit these arguments'
  infix = is_infix_operator(rator) and k == 2
  def nth(i: int) -> str:
    return (_ORDINALS[i] if i < len(_ORDINALS) else str(i + 1) + 'th') + ' argument'
  def where(i: int) -> str:
    return ('on the left' if i == 0 else 'on the right') if infix else 'as the ' + nth(i)
  others = {p: [f for f in arity if _fits(loc, f, [q for q in range(k) if q != p], known)]
            for p in range(k)}
  culprits = [p for p in range(k) if others[p]]
  if len(culprits) == 1:
    p = culprits[0]
    wanted = _one_of([f.param_types[p] for f in others[p]])
    given = ', but ' + str(args[p]) + ' is ' + _a(arg_types[p])
    if k == 1:
      return name + ' takes ' + wanted + given
    if k == 2:
      q = 1 - p
      return 'with ' + _a(arg_types[q]) + ' ' + where(q) + ', ' + name + ' needs ' \
        + wanted + ' ' + where(p) + given
    return 'the ' + nth(p) + ' of ' + name + ' must be ' + wanted + given
  if culprits:
    return name + ' is defined for ' + ' and for '.join(
      _a(arg_types[p]) + ' ' + where(p) for p in culprits) \
      + ', but not for these together'
  given_types = list(dict.fromkeys(str(t) for t in arg_types))
  return name + ' is not defined for ' + ' and '.join(_a(cast(TypeExpr, t)) for t in given_types) \
    + '; it is defined for ' + _type_list([p for f in arity for p in f.param_types], 'and')

def _closest(loc: Meta, funtys: list[FunctionType], arg_types: list[TypeExpr | None],
             ret_ty: TypeExpr | None, shown: int = 3) -> str:
  """The overloads that fit the most arguments (and then the result)."""
  known = _known(arg_types)
  def score(f: FunctionType) -> tuple[bool, int, bool]:
    k = len(arg_types)
    if len(f.param_types) != k:
      return (False, 0, False)
    return (True, sum(_fits(loc, f, [i], known) for i in range(k)),
            ret_ty is None or _result_fits(loc, f, ret_ty))
  # Overloads with another number of parameters only if none has this one.
  same = [f for f in funtys if len(f.param_types) == len(arg_types)]
  ranked = sorted(same or funtys, key=score, reverse=True)
  if len(ranked) <= shown + 1:
    shown = len(ranked)
  return 'closest overloads:' + ''.join('\n\t' + str(f) for f in ranked[:shown]) \
    + ('\n\t… and ' + str(len(ranked) - shown) + ' more' if len(ranked) > shown else '')

def _convert(term: Term, wide: TypeExpr | None, env: Env) -> Term | None:
  """``term``, a number, converted to the wider type ``wide`` of the
  number tower, as `rat(n)`; None if there is no such conversion."""
  narrow = term.typeof
  name = tower_conversion(narrow, wide, env)
  if name is None:
    return None
  loc = term.location
  return Call(loc, wide, ResolvedVar(loc, FunctionType(loc, [], [narrow], wide), name),
              [term])

def _conversion_hint(term: Term, wide: TypeExpr | None, env: Env) -> str:
  """How to write a number of a narrower type where a wider one is
  expected, as in `define two : Rat = 2`: write `rat(2)` (#1487). Only a
  literal or a variable is shown, since this runs on every overload that
  does not fit."""
  conversion = tower_conversion(term.typeof, wide, env)
  if conversion is None:
    return ''
  shown = str(term) if isinstance(term, VarRef) or isNumberConstant(term) else '…'
  return '\nTo use a ' + str(term.typeof) + ' as ' + _a(wide) + ', write ' \
    + str(base_name(conversion)) + '(' + shown + ')'

def _mix_numbers(lhs: Term, rhs: Term, env: Env) -> tuple[Term, Term] | None:
  """The two sides of an equation between numbers of different types,
  with the narrower one converted to the wider type (#1487)."""
  if (left := _convert(lhs, rhs.typeof, env)) is not None:
    return left, rhs
  if (right := _convert(rhs, lhs.typeof, env)) is not None:
    return lhs, right
  return None

def _tower_ranks(args: list[Term], env: Env) -> list[int | None]:
  """For each argument that is a variable or a UInt literal, the rank of
  its type in the number tower, if any: with many overloads of `+` for
  mixed numbers, this skips trying those that cannot fit."""
  def rank(a: Term) -> int | None:
    if isinstance(a, Numeral):
      return 0
    try:
      return tower_rank(env.get_type_of_term_var(a)) if isinstance(a, VarRef) else None
    except Exception:  # not a term variable: its check reports it
      return None
  return [rank(a) for a in args]

def _resolve_overload(
    loc: Meta,
    new_rator: Term,
    overloads: list[tuple[str, Type]],
    args: list[Term],
    env: Env,
    recfun: RecursiveName,
    subterms: SubtermNames,
    ret_ty: TypeExpr | None,
    call: Call,
    top: bool,
) -> Call:
  """``top`` if no enclosing call is being resolved."""
  matches = []
  # Implicit uses (for the postulate report) recorded while trying
  # each overload; only the chosen overload's are kept.
  trial_uses: dict[str, set[str]] = {}
  ranks = _tower_ranks(args, env)
  for (x, funty) in overloads:
      match funty:
        case FunctionType(_, typarams, param_types, return_type, where=where):
          if any(r is not None and (q := tower_rank(p)) is not None and q != r
                 for (r, p) in zip(ranks, param_types)):
            continue  # an argument is a number of another type
          # Preserve the rator's use-site location (e.g. the `+'
          # token in `x + y') on the resolved variable.  Using
          # `loc2' (the FunctionType's declaration site) here
          # would leak the operator's declaration location into
          # every Call.rator, breaking F12 / hover for overloaded
          # operators -- the location info is the only thing the
          # LSP can use to spot the use site.  Non-overloaded
          # names go through the `FunctionType' arm below where
          # ``new_rator'' is passed through unchanged.
          trial_uses[x] = set()
          outer_uses = swap_implicit_uses(trial_uses[x])
          try:
            new_call = type_check_call_funty(loc, ResolvedVar(new_rator.location, funty, x), args, env, recfun,
                                             subterms, ret_ty, call,
                                             typarams, param_types, return_type,
                                             where)
            matches.append((x, funty, new_call))
          except (UserError, MatchFailed):
            pass
          finally:
            swap_implicit_uses(outer_uses)
  if len(matches) > 1:
      matches = [
          candidate for candidate in matches
          if not any(
              _is_strictly_more_specific(loc, other[1], candidate[1])
              for other in matches
          )
      ]
  if len(matches) == 0:
      global _call_memo
      if not top:
        # Inside the trial of an overload of an enclosing call, whose
        # failure discards this error: skip the explanation.
        user_error(loc, 'could not find a match for function call:\n\t' + str(call))
      # Synthesize the arguments afresh, explaining their own errors, such
      # as an ill-formed recursive call (#1454).
      outer_memo, _call_memo = _call_memo, None
      try:
        checked = [type_synth_term(arg, env, recfun, subterms) for arg in args]
      finally:
        _call_memo = outer_memo
      arg_types = [arg.typeof for arg in checked]
      funtys = [ty for (_, ty) in overloads if isinstance(ty, FunctionType)]
      msg = 'could not find a match for function call:\n\t' \
            + str(call) + '\n' \
            + 'argument types: ' + ', '.join([str(t) for t in arg_types]) + '\n'
      if ret_ty is not None:
          msg += 'expected return type: ' + str(ret_ty) + '\n'
      msg += _why_no_match(loc, call, new_rator, funtys, args, arg_types, ret_ty) + '\n' \
        + _closest(loc, funtys, arg_types, ret_ty)
      if _is_whole(ret_ty) \
         and (division := _whole_division(Call(loc, None, new_rator, checked))):
          msg += '\n' + _division_hint(division)
      elif base_name(cast(str, callable_name(new_rator))) == '÷' and len(args) == 2 \
           and not all(_is_whole(t) for t in arg_types):
          msg += '\n\n`÷` divides whole numbers; for a fraction write\n\t' \
            + str(Call(loc, None, Var(loc, None, '/'), args))
      user_error(loc, msg)
  elif len(matches) > 1:
      user_error(loc, 'in call to ' + str(new_rator) + '\n'\
            + 'ambiguous overloads:\n' \
            + '\n'.join([error_header(ty.location) + str(ty) for (x,ty,_) in matches]))
  else:
      for name in trial_uses[matches[0][0]]:
        record_implicit_use(name)
      return matches[0][2]

def type_check_call(
    loc: Meta,
    rator: Term,
    args: list[Term],
    env: Env,
    recfun: RecursiveName,
    subterms: SubtermNames,
    ret_ty: TypeExpr | None,
    call: Call,
) -> Call:
  if get_verbose():
      print('tc_check_call(' + str(call) + ')')
      print('rator: ' + str(rator))
  if _call_memo is None:
    new_rator = type_synth_term(rator, env, recfun, subterms)
    return type_check_call_helper(loc, new_rator, args, env, recfun, subterms,
                                  ret_ty, call)
  # Inside overload resolution, each overload of `+` in `a + b + c`
  # checks `a + b` again, so remember each result (or error), with the
  # implicit uses it recorded.
  entries = _call_memo.setdefault(
      (id(call), id(env), recfun, tuple(subterms)), [])
  for (_, _, ty, result, uses) in entries:
    if ty == ret_ty:
      break
  else:
    outer_uses = swap_implicit_uses(set())
    try:
      new_rator = type_synth_term(rator, env, recfun, subterms)
      result = type_check_call_helper(loc, new_rator, args, env, recfun,
                                      subterms, ret_ty, call)
    except (UserError, MatchFailed) as e:
      result = e
    finally:
      uses = swap_implicit_uses(outer_uses) or set()
    # The call and env are kept so that their ids are not reused.
    entries.append((call, env, ret_ty, result, uses))
  for name in uses:
    record_implicit_use(name)
  if isinstance(result, Exception):
    raise result
  return result

# Results of type_check_call while an overloaded call is resolved, by
# the call, env, recfun, and subterms, then the expected type: (call, env,
# expected type, the result or its error, implicit uses).
_call_memo: dict[tuple[int, int, RecursiveName, tuple[str, ...]],
                 list[tuple[Call, Env, TypeExpr | None, Call | Exception,
                            set[str]]]] | None = None

recursive_call_count = 0

def get_recursive_call_count() -> int:
    global recursive_call_count
    return recursive_call_count

def increment_recursive_call_count() -> None:
    global recursive_call_count
    recursive_call_count += 1

def reset_recursive_call_count() -> None:
    global recursive_call_count
    recursive_call_count = 0

def check_recursive_call(
    call: Call, recfun: RecursiveName, subterms: SubtermNames, env: Env
) -> None:
  if recfun is None or callable_name(call.rator) not in recfun:
      return
  increment_recursive_call_count()
  arg = call.args[0]
  if isinstance(arg, VarRef) and arg.get_name() in subterms:
    return
  user_error(call.location, "ill-formed recursive call\n"
      + "expected first argument to be "
      + " or ".join([base_name(x) for x in subterms]) + ", not " + str(arg)
      + (_nested_recursion_hint(call, recfun, subterms, env)
         or '\n\nA recursive call must be on a part of the value that its '
            'case takes apart, so that the recursion ends.'))

def occurs_in(ty: Type, outer: Type) -> bool:
  """Whether the type `ty` is a type argument of `outer`, at any depth."""
  return isinstance(outer, TypeInst) \
    and any(t == ty or occurs_in(ty, t) for t in outer.arg_types)

def _nested_recursion_hint(call: Call, recfun: tuple[str, ...],
                           subterms: SubtermNames, env: Env) -> str:
  """If a part of the pattern holds values of the type of the call's first
  argument inside another type, as `ts : List<RTree>` holds trees, say
  how to recurse into it: with a function on that type, in a group of
  mutually recursive functions (#1475)."""
  ty = call.args[0].typeof
  for x in subterms:
    x_ty = env.get_type_of_term_var(ResolvedVar(call.location, None, x))
    if ty is not None and isinstance(x_ty, Type) and occurs_in(ty, x_ty):
      return '\n\nThe part ' + str(base_name(x)) + ' : ' + str(x_ty) \
        + ' holds values of type ' + str(ty) + '. To recurse into it,' \
        + ' define a function on ' + str(x_ty) + ' together with ' \
        + str(base_name(recfun[0])) + ', joined by `and`, for example:\n' \
        + '\trecursive size(RTree) -> UInt {\n' \
        + '\t  size(rnode(ts)) = 1 + size_all(ts)\n' \
        + '\t}\n' \
        + '\tand size_all(List<RTree>) -> UInt {\n' \
        + '\t  size_all([]) = 0\n' \
        + '\t  size_all(node(t, ts\')) = size(t) + size_all(ts\')\n' \
        + '\t}'
  return ''

def _is_recfun_ref(node: Term, recfun: str) -> bool:
  if isinstance(node, ResolvedVar):
    return bool(node.name == recfun)
  if isinstance(node, OverloadedVar):
    return bool(recfun in node.resolved_names)
  if isinstance(node, Var):
    return bool(node.name == recfun)
  return False

def _escape_error(loc: Meta, recfun: str) -> None:
  user_error(loc,
        "the name '" + base_name(recfun) + "'"
        + " of a recursive function may only appear as the operator"
        + " of a function call within its own body")

def check_no_recfun_escape(term: Term | None, recfun: str) -> None:
  # Walk ``term`` and raise an error if ``recfun`` (the uniquified
  # name of the enclosing recursive function) appears anywhere other
  # than as the (optionally type-instantiated) operator of a Call.
  # This is the escape analysis from issue #215: it stops a body from
  # smuggling the recursive function out via a let-binding, an
  # argument position, or a return value, which would otherwise let
  # callers loop without the first-argument decreases check.
  if term is None:
    return
  if isinstance(term, VarRef):
    if _is_recfun_ref(term, recfun):
      _escape_error(term.location, recfun)
    return
  match term:
    case Call(_, _, rator, args):
      _check_rator_no_escape(rator, recfun)
      for a in args:
        check_no_recfun_escape(a, recfun)
    case TermInst(_, _, subject, _, _):
      check_no_recfun_escape(subject, recfun)
    case Generic(_, _, _, body):
      check_no_recfun_escape(body, recfun)
    case Conditional(_, _, cond, thn, els):
      check_no_recfun_escape(cond, recfun)
      check_no_recfun_escape(thn, recfun)
      check_no_recfun_escape(els, recfun)
    case TAnnote(_, _, subject, _):
      check_no_recfun_escape(subject, recfun)
    case Lambda(_, _, _, body):
      check_no_recfun_escape(body, recfun)
    case Switch(_, _, subject, cases):
      check_no_recfun_escape(subject, recfun)
      for c in cases:
        check_no_recfun_escape(c.body, recfun)
    case Array(_, _, elements):
      for e in elements:
        check_no_recfun_escape(e, recfun)
    case MakeArray(_, _, subject):
      check_no_recfun_escape(subject, recfun)
    case ArrayGet(_, _, subject, position):
      check_no_recfun_escape(subject, recfun)
      check_no_recfun_escape(position, recfun)
    case TLet(_, _, _, rhs, body):
      check_no_recfun_escape(rhs, recfun)
      check_no_recfun_escape(body, recfun)
    case Mark(_, _, subject):
      check_no_recfun_escape(subject, recfun)
    case And(_, _, args):
      for a in args:
        check_no_recfun_escape(a, recfun)
    case Or(_, _, args):
      for a in args:
        check_no_recfun_escape(a, recfun)
    case IfThen(_, _, premise, conclusion):
      check_no_recfun_escape(premise, recfun)
      check_no_recfun_escape(conclusion, recfun)
    case All(_, _, _, _, body):
      check_no_recfun_escape(body, recfun)
    case Some(_, _, _, body):
      check_no_recfun_escape(body, recfun)
    case Numeral() | Bool() | Hole() | Omitted():
      pass
    case _:
      # Other AST nodes (e.g. RecFun, GenRecFun appearing as values)
      # are conservatively rejected if they reference the recfun
      # name, allowed otherwise.
      if _is_recfun_ref(term, recfun):
        _escape_error(term.location, recfun)

def _check_rator_no_escape(rator: Term, recfun: str) -> None:
  # At a Call rator position, a direct VarRef to ``recfun`` is the
  # only place the name is legal; TermInst wrapping such a VarRef
  # (the ``@foo<T>(...)`` syntax) is the same shape. Anything else
  # is recursively walked as a non-rator subterm.
  if isinstance(rator, VarRef):
    return
  match rator:
    case TermInst(_, _, subject, _, _):
      _check_rator_no_escape(subject, recfun)
    case _:
      check_no_recfun_escape(rator, recfun)

# Helper for check_type: a bare reference to a generic union (one with N>0
# type parameters) is ill-formed. The arity check used to live in a separate
# `validate_union_type` pass that was only run on union-constructor parameters
# (issue #257); folding it into `check_type` makes every site that accepts a
# user-written type — postulate/define/recursive/theorem signatures, etc. —
# reject `Foo` when it should be `Foo<...>`.
def _check_union_arity(head: VarRef, given: int, env: Env) -> None:
  if not env.type_var_is_defined(head):
    return
  type_def = env.get_def_of_type_var(head)
  if isinstance(type_def, Union) and len(type_def.type_params) != given:
    user_error(head.location,
          f"Expected union type '{head}' to have "
          f"{len(type_def.type_params)} type arguments, not {given}")
  if isinstance(type_def, ObjectDecl) and len(type_def.type_params) != given:
    user_error(head.location,
          f"Expected object type '{head}' to have "
          f"{len(type_def.type_params)} type arguments, not {given}")

def _lookup_type_alias(loc: Meta, typ: TypeExpr, env: Env) -> TypeAlias | None:
  match typ:
    case OverloadedVar(_, _, resolved_names):
      if not env.type_var_is_defined(typ):
        user_error(loc, 'undefined type variable ' + str(typ))
      if len(resolved_names) > 1:
        user_error(loc, 'type names may not be overloaded ' + str(typ))
      defn = env.get_def_of_type_var(typ)
    case ResolvedVar():
      if not env.type_var_is_defined(typ):
        user_error(loc, 'undefined type variable ' + str(typ))
      defn = env.get_def_of_type_var(typ)
    case _:
      return None
  return defn if isinstance(defn, TypeAlias) else None

def _type_alias_arity_error(loc: Meta, name: str, expected: int, got: int) -> None:
  user_error(loc,
        f"Expected type alias '{base_name(name)}' to have "
        f"{expected} type arguments, not {got}")

def _resolve_type_var_ref(loc: Meta, typ: TypeExpr, resolved: TypeExpr,
                          env: Env, arity_required: bool) -> TypeExpr:
  """The shared tail of ``check_type`` for a bare type-variable reference.

  ``typ`` is an already-defined ``OverloadedVar``/``ResolvedVar`` head and
  ``resolved`` is the reference to return once it is confirmed to name a
  plain union (the single-candidate promotion for an ``OverloadedVar``, or
  ``typ`` itself for a ``ResolvedVar``). A bijective-view or type-alias head
  is expanded instead; otherwise the union's zero-arity use is validated."""
  view_info = _instantiate_view_type(loc, typ, env)
  if view_info is not None:
    _, source_ty, _ = view_info
    return source_ty
  alias = _lookup_type_alias(loc, typ, env)
  if alias is not None:
    if len(alias.type_params) != 0:
      if arity_required:
        _type_alias_arity_error(loc, alias.name, len(alias.type_params), 0)
      return resolved
    return alias.body
  if arity_required:
    _check_union_arity(typ, 0, env)
  return resolved

# Validate that ``typ`` is well-formed in ``env`` and return the type
# with every single-candidate ``OverloadedVar`` narrowed to
# ``ResolvedVar``. The returned type may share structure with ``typ``
# when nothing changed; otherwise it's a freshly constructed copy.
# Callers MUST use the returned value, not the original ``typ`` —
# the strict post-typecheck invariant rejects single-candidate
# OverloadedVars, so dropping the return on the floor leaks them.
#
# ``arity_required`` is internal: callers that wrap a bare generic union
# head (TypeInst, GenericUnknownInst) and certain declaration sites (e.g.
# ``inductive Foo by ...``, which legitimately names a union by its bare
# name) pass False to suppress the zero-arity error.
def check_type(typ: TypeExpr, env: Env, arity_required: bool = True) -> TypeExpr:
  match typ:
    case OverloadedVar(loc, tyof, rs):
      if not env.type_var_is_defined(typ):
        user_error(loc, 'undefined type variable ' + str(typ))
      if len(rs) > 1:
        user_error(loc, 'type names may not be overloaded ' + str(typ))
      # len(rs) == 1: this is a non-overloaded type reference. Promote.
      return _resolve_type_var_ref(loc, typ, ResolvedVar(loc, tyof, rs[0]),
                                   env, arity_required)
    case ResolvedVar(loc, _, _):
      if not env.type_var_is_defined(typ):
        user_error(loc, 'undefined type variable ' + str(typ))
      return _resolve_type_var_ref(loc, typ, typ, env, arity_required)
    case IntType(loc) | BoolType(loc) | TypeType(loc):
      return typ
    case FunctionType(loc, typarams, param_types, return_type, where=where):
      from checker_concepts import function_where_scope
      new_where, body_env = function_where_scope(loc, where, env, typarams)
      new_param_types = [check_type(ty, body_env) for ty in param_types]
      new_return_type = check_type(return_type, body_env)
      return FunctionType(loc, typarams, new_param_types, new_return_type,
                          where=new_where)
    case TypeInst(loc, inner_typ, arg_types):
      view_info = _instantiate_view_type(loc, typ, env)
      if view_info is not None:
        _, source_ty, _ = view_info
        return source_ty
      alias = _lookup_type_alias(loc, inner_typ, env)
      if alias is not None:
        new_args = [check_type(ty, env) for ty in arg_types]
        if len(alias.type_params) != len(new_args):
          _type_alias_arity_error(loc, alias.name,
                                  len(alias.type_params), len(new_args))
        subst = dict(zip(alias.type_params, new_args))
        expanded = alias.body.substitute(subst)
        return check_type(expanded, env)
      # The head is a generic-union reference applied to ``arg_types``;
      # suppress the bare-head arity check and validate against the
      # actual arg count instead.
      new_inner = check_type(inner_typ, env, arity_required=False)
      if isinstance(new_inner, VarRef):
        _check_union_arity(new_inner, len(arg_types), env)
      new_args = [check_type(ty, env) for ty in arg_types]
      return TypeInst(loc, new_inner, new_args)
    case GenericUnknownInst(loc, inner_typ):
      # Internal node deliberately wrapping an unapplied generic union.
      return GenericUnknownInst(loc, check_type(inner_typ, env, arity_required=False))
    case ArrayType(loc, elt_type):
      return ArrayType(loc, check_type(elt_type, env))
    case MutableArrayType(loc, elt_type):
      return MutableArrayType(loc, check_type(elt_type, env))
    case AssocType():
      from checker_concepts import check_assoc_type
      return check_assoc_type(typ, env)
    case OverloadType(loc, overloads):
      # An unresolved overloaded reference (e.g. an overloaded function name
      # not yet narrowed by a call/expected type). Validate each candidate
      # type; the overload itself is resolved later at the use site.
      return OverloadType(loc, [(x, check_type(t, env)) for (x, t) in overloads])
    case _:
      internal_error(typ.location, 'error in check_type: unhandled type ' + repr(typ) + ' ' + str(type(typ)))

def type_first_letter(typ: TypeExpr) -> str:
  if isinstance(typ, VarRef):
    return str(typ.get_name()[0])
  match typ:
    case IntType(_):
      return 'i'
    case BoolType(_):
      return 'b'
    case TypeType(_):
      return 't'
    case FunctionType(_, _, _, _):
      return 'f'
    case MutableArrayType(_, _):
      return 'm'
    case TypeInst(_, typ, _):
      return type_first_letter(typ)
    case GenericUnknownInst(_, typ):
      return type_first_letter(typ)
    case _:
      print('error in type_first_letter: unhandled type ' + repr(typ))
      exit(-1)

def _instantiation_result_type(
    loc: Meta, ty: Type, tyargs: list[Type], not_instantiable_msg: str,
) -> Type:
  if isinstance(ty, VarRef):
    return TypeInst(loc, ty, tyargs)
  match ty:
    case FunctionType() as fty:
      return fty.instantiate(tyargs)
    case GenericUnknownInst(loc2, union_type):
      return TypeInst(loc2, union_type, tyargs)
    case _:
      user_error(loc, not_instantiable_msg + str(ty))

def type_check_term_inst(
    term: TermInst,
    recfun: RecursiveName,
    subterms: SubtermNames,
    env: Env,
) -> TermInst:
  tyargs = [check_type(ty, env) for ty in term.type_args]
  new_subject = type_synth_term(term.subject, env, recfun, subterms)
  assert new_subject.typeof is not None
  return instantiate_term(term.location, new_subject, new_subject.typeof, tyargs,
                     term.inferred, term.models, env)

def type_check_term_inst_var(term: TermInst, env: Env) -> TermInst:
  subject_var = term.subject
  if isinstance(subject_var, VarRef):
      tyargs = [check_type(ty, env) for ty in term.type_args]
      # Subject is now resolved (we've narrowed to its single typed name).
      subject = ResolvedVar(subject_var.location, subject_var.typeof,
                            subject_var.get_name())
      return instantiate_term(term.location, subject,
                         env.get_type_of_term_var(subject_var), tyargs,
                         term.inferred, term.models, env)
  internal_error(term.location, 'internal error, expected variable, not ' + str(subject_var))

def _checked_where(term: Generic, env: Env) -> WhereClause | None:
  from checker_concepts import function_where_scope
  return function_where_scope(term.location, term.where, env,
                              term.type_params)[0]

def _generic_env(term: Generic, env: Env) -> Env:
  """The environment of a generic's body: its type parameters and the
  models its where clause provides (#1282)."""
  from checker_concepts import function_where_scope
  return function_where_scope(term.location, term.where, env,
                              term.type_params)[1]

def type_synth_term(
    term: Term, env: Env, recfun: RecursiveName, subterms: SubtermNames
) -> Term:
  if get_verbose():
    print('type_synth_term: ' + str(term) + '\n' \
          + '\tin ' + str(recfun))
  match term:
    case Mark(loc, _, subject):
      new_subject = type_synth_term(subject, env, recfun, subterms)
      ret = Mark(loc, new_subject.typeof, new_subject)

    case OverloadedVar(loc, _, rs):
      try:
        ty = env.get_type_of_term_var(term)
        if ty == None:
          raise Exception('while type checking, undefined variable ' + str(term))
      except Exception as e:
        user_error(loc, str(e))
      match ty:
        case GenericUnknownInst(loc2, _):
          user_error(loc, 'Cannot infer type arguments for\n' \
                + '\t' + base_name(rs[0]) + '\nPlease make them explicit.')

      if len(rs) == 1:
          # No real overload — promote to ResolvedVar so downstream
          # code can rely on the type-system narrowing.
          ret = ResolvedVar(loc, ty, rs[0])
      else:
          if get_verbose():
              print('type_synth_term(' + str(term) + ') waiting to resolve name')
          ret = OverloadedVar(loc, ty, rs)

    case ResolvedVar(loc, _, name):
      ty = env.get_type_of_term_var(term)
      if ty is None:
        user_error(loc, 'while type checking, undefined variable ' + str(term))
      match ty:
        case GenericUnknownInst(loc2, _):
          user_error(loc, 'Cannot infer type arguments for\n' \
                + '\t' + base_name(name) + '\nPlease make them explicit.')
      ret = ResolvedVar(loc, ty, name)
      
    case Generic(loc, _, type_params, body):
      body_env = _generic_env(term, env)
      new_body = type_synth_term(body, body_env, recfun, subterms)
      match new_body.typeof:
        case FunctionType(loc2, [], param_types, return_type):
          ty = where_fun_type(loc, type_params, param_types, return_type,
                              _checked_where(term, env))
          ret = Generic(loc, ty, type_params, new_body, where=term.where)
        case _:
          user_error(loc, 'body of generic must be a function, not ' \
                + str(new_body.typeof))

    case Lambda(loc, _, params, body):
      checked_params = [(p, check_type(t, env) if t else None)
                        for (p, t) in params]
      vars = [p for (p,t) in params]
      param_types = [t for (p,t) in checked_params]
      if any([t == None for t in param_types]):
          user_error(loc, 'Cannot synthesize a type for ' + str(term) + '.\n'\
                + 'Add type annotations to the parameters.')
      body_env = env.declare_term_vars(loc, checked_params)
      new_body = type_synth_term(body, body_env, recfun, subterms)
      typ = FunctionType(loc, [], param_types, new_body.typeof)
      return Lambda(loc, typ, checked_params, new_body)
      
    case TLet(loc, _, var, rhs, body):
      new_rhs = type_synth_term(rhs, env, recfun, subterms)
      body_env = env.declare_term_var(loc, var, new_rhs.typeof)
      new_body = type_synth_term(body, body_env, recfun, subterms)
      ret = TLet(loc, new_body.typeof, var, new_rhs, new_body)
  
    case Conditional(loc, _, cond, thn, els):
      new_cond = type_check_term(cond, BoolType(loc), env, recfun, subterms)
      new_thn = type_synth_term(thn, env, recfun, subterms)
      new_els = type_synth_term(els, env, recfun, subterms)
      if _has_overload_type(new_thn.typeof) \
          and not _has_overload_type(new_els.typeof):
        new_thn = type_check_term(thn, new_els.typeof, env, recfun, subterms)
      elif _has_overload_type(new_els.typeof) \
          and not _has_overload_type(new_thn.typeof):
        new_els = type_check_term(els, new_thn.typeof, env, recfun, subterms)
      if new_thn.typeof != new_els.typeof:
        user_error(loc, 'conditional expects same type for the two branches'\
              + ' but ' + str(new_thn.typeof) + ' ≠ ' + str(new_els.typeof)
              + _conversion_hint(new_thn, new_els.typeof, env)
              + _conversion_hint(new_els, new_thn.typeof, env))
      ret = Conditional(loc, new_thn.typeof, new_cond, new_thn, new_els)
      
    case Numeral(loc, _, value):
      binary = uint_name('Binary', env)
      if binary is None:
        user_error(loc, f'the number {value} is a UInt, so this file needs '
                   '`import UInt`')
      ret = Numeral(loc, ResolvedVar(loc, None, binary), value)
      
    case Bool(loc, _, value):
      ty = BoolType(loc)
      ret = Bool(loc, ty, value)
      
    case And(loc, _, args):
      new_args = [check_formula(arg, env, recfun, subterms) for arg in args]
      ty = BoolType(loc)
      ret = And(loc, ty, new_args)
      
    case Or(loc, _, args):
      new_args = [check_formula(arg, env, recfun, subterms) for arg in args]
      ty = BoolType(loc)
      ret = Or(loc, ty, new_args)
      
    case IfThen(loc, _, prem, conc):
      new_prem = check_formula(prem, env, recfun, subterms)
      new_conc = check_formula(conc, env, recfun, subterms)
      ty = BoolType(loc)
      ret = IfThen(loc, ty, new_prem, new_conc)
      
    case ConceptMember():
      from checker_concepts import check_concept_member
      ret = check_concept_member(term, env)

    case All() if term.where is not None:
      from checker_concepts import check_where_all
      ret = check_where_all(
          term, env, lambda b, e: check_formula(b, e, recfun, subterms))

    case All(loc, _, var, pos, body):
      x, ty = var
      new_ty = check_type(ty, env)
      new_var = (x, new_ty)
      body_env = env.declare_term_vars(loc, [new_var])
      new_body = check_formula(body, body_env, recfun, subterms)
      ret = All(loc, BoolType(loc), new_var, pos, new_body)

    case Some(loc, _, vars, body):
      new_vars = [(x, check_type(ty, env)) for (x, ty) in vars]
      body_env = env.declare_term_vars(loc, new_vars)
      new_body = check_formula(body, body_env, recfun, subterms)
      ret = Some(loc, BoolType(loc), new_vars, new_body)
      
    case MakeArray(loc, _, arg):
      lst = type_synth_term(arg, env, recfun, subterms)
      match lst.typeof:
        case TypeInst(loc2, lst_ty, [elt_type]):
          union_def = lookup_union(loc, lst_ty, env)
          if base_name(union_def.name) == 'List':
            ret = MakeArray(loc, ArrayType(loc, elt_type), lst)
          else:
            user_error(loc, 'expected List, not union ' + union_def.name)
        case _:
          user_error(loc, 'expected List, not ' + str(lst.typeof))

    case ArrayGet(loc, _, array, index):
      new_array = type_synth_term(array, env, recfun, subterms)
      new_index = type_synth_term(index, env, recfun, subterms)
      match new_array.typeof:
        case ArrayType(loc2, elt_type):
          ret = ArrayGet(loc, elt_type, new_array, new_index)
        case MutableArrayType(loc2, elt_type):
          # A mutable-array read `a[i]` has the element type, requires an
          # unsigned/integer index, and (in a later verifier pass) carries an
          # `i < length(a)` bounds obligation built by imperative_verifier.
          _check_array_index_type(new_index)
          ret = ArrayGet(loc, elt_type, new_array, new_index)
        case _:
          user_error(loc, 'expected an array, not ' + str(new_array.typeof))

    case Call(loc, _, rator, [arg]) if _var_ref_base_name(rator) == 'length':
      # `length(a)` on an array handle types as the array-length type (`UInt`)
      # and stays symbolic (#1117); on any other argument it is an ordinary
      # `length` call on a list, handled by the general Call path.
      length_term = _length_of_array(loc, rator, [arg], env, recfun, subterms)
      if length_term is not None:
        ret = length_term
      else:
        ret = type_check_call(loc, rator, [arg], env, recfun, subterms, None,
                              term)
        check_recursive_call(ret, recfun, subterms, env)
          
    case Call(loc, _, (OverloadedVar(loc2, ty2, [op_name, *_])
                       | ResolvedVar(loc2, ty2, op_name)), args) \
        if op_name == '=' or op_name == '≠':
      assert len(args) == 2
      lhs = type_synth_term(args[0], env, recfun, subterms)
      right = type_synth_term(args[1], env, recfun, subterms) \
          if _has_overload_type(lhs.typeof) else None
      if right is not None and not _has_overload_type(right.typeof):
        # `zero = suc(zero)`: take the type from the right side (#1236).
        rhs = right
        lhs = type_check_term(args[0], rhs.typeof, env, recfun, subterms)
      else:
        try:
          rhs = type_check_term(args[1], lhs.typeof, env, recfun, subterms)
        except UserError:
          # Numbers of two types in the tower: the narrower side is
          # converted, so `x = 0` is `x = rat(0)` (#1487).
          try:
            right = type_synth_term(args[1], env, recfun, subterms)
          except UserError:
            right = None
          mixed = None if right is None else _mix_numbers(lhs, right, env)
          if mixed is None:
            raise
          lhs, rhs = mixed
      ty = BoolType(loc)
      if lhs.typeof != rhs.typeof:
          user_error(loc, 'expected arguments of equality to have the same type, but\n' \
                + '\t' + str(lhs.typeof) + ' ≠ ' + str(rhs.typeof))
      ret = Call(loc, ty, ResolvedVar(loc2, ty2, op_name), [lhs, rhs])
        
    case Call(loc, _, rator, args):
      ret = type_check_call(loc, rator, args, env, recfun, subterms, None, term)
      check_recursive_call(ret, recfun, subterms, env)
      
    case Switch(loc, _, subject, cases):
      new_subject = type_synth_term(subject, env, recfun, subterms)
      ty = new_subject.typeof
      view_subject = _switch_subject_via_bijective_view(
          loc, new_subject, ty, cases, env, recfun, subterms)
      if view_subject is not None:
        new_subject, ty = view_subject

      cases_present: PatternCoverage = {}
      checked: list[tuple[SwitchCase, Env, Term]] = []
      for c in cases:
        new_env = check_pattern(c.pattern, ty, env, cases_present)
        checked.append(
            (c, new_env, type_synth_term(c.body, new_env, recfun, subterms)))
      # A body that is an overloaded constant (e.g. `zero`) takes the
      # type of the other bodies, as in a conditional (#1236).
      known = next((b.typeof for (_, _, b) in checked
                    if not _has_overload_type(b.typeof)), None)
      new_cases: list[SwitchCase] = []
      for (c, new_env, new_body) in checked:
        if known is not None and _has_overload_type(new_body.typeof):
          new_body = type_check_term(c.body, known, new_env, recfun, subterms)
        if new_cases and new_body.typeof != new_cases[0].body.typeof:
          user_error(c.location, 'bodies of cases must have same type, but ' \
                + str(new_body.typeof) + ' ≠ ' + str(new_cases[0].body.typeof))
        new_cases.append(SwitchCase(c.location, c.pattern, new_body))
      result_type = new_cases[0].body.typeof if new_cases else None
      ret = Switch(loc, result_type, new_subject, new_cases)
      
      # check exhaustiveness
      match ty:
        case BoolType(loc2):
          has_true_case = False
          has_false_case = False
          for scase in cases:
            match scase.pattern:
              case PatternBool(_, True):
                has_true_case = True
              case PatternBool(_, False):
                has_false_case = True
              case _:
                user_error(scase.location, 'not an appropriate case for bool\n\t' \
                           + str(scase))
          if not has_true_case:
            user_error(loc, 'missing case for true')
          if not has_false_case:
            user_error(loc, 'missing case for false')
        case _:
          dfn = lookup_union(loc, ty, env)
          match dfn:
            case Union(loc2, name, typarams, alts):
              for alt in alts:
                  if alt.name not in cases_present.keys():
                      user_error(loc, 'this switch is missing a case for: ' \
                            + str(alt))
            case _:
              user_error(loc, 'expected a union type, not ' + str(ty))

      # An empty switch (over an uninhabited type) is vacuously exhaustive
      # but has no inferrable result type; ask for an annotation.
      if result_type is None:
        user_error(loc, 'cannot infer the type of an empty switch.\n'\
              + 'Add a type annotation, e.g. "(switch ' + str(subject) \
              + ' { } : T)".')

    case TermInst(_, _, subject, _, _) if isinstance(subject, VarRef):
      ret = type_check_term_inst_var(term, env)

    case TermInst():
      ret = type_check_term_inst(term, recfun, subterms, env)

    case TAnnote(loc, _, subject, typ):
      checked_typ = check_type(typ, env)
      ret = type_check_term(subject, checked_typ, env, recfun, subterms)

    case RecFun(loc, name, typarams, params, returns, cases):
      fun_type = where_fun_type(loc, typarams, params, returns, term.where)
      ret = term
      term.typeof = fun_type
      
    case GenRecFun(loc, name, typarams, params, returns, _, _,
                   body, _):
      param_types = [t for (p,t) in params]
      fun_type = where_fun_type(loc, typarams, param_types, returns, term.where)
      ret = term
      term.typeof = fun_type
      
    case _:
      if isinstance(term, Type):
        internal_error(term.location, 'type_synth_term called on type ' + str(term))
      else:
        user_error(term.location, 'cannot synthesize a type for ' + str(term))
  if get_verbose():
    print('\ttype synth: ' + str(term) + '\n\t=> ' + str(ret) + ' : ' + str(ret.typeof))
  return ret

def type_check_formula(term: Term, env: Env) -> Term:
  return type_check_term(term, BoolType(term.location), env, None, [])

def type_check_term(
    term: Term, typ: TypeExpr, env: Env, recfun: RecursiveName, subterms: SubtermNames
) -> Term:
  if get_verbose():
    print('\ntype_check_term: ' + str(term) + ' : ' + str(typ) + '?\n')
  match term:
    case Mark(loc, _, subject):
      new_subject = type_check_term(subject, typ, env, recfun, subterms)
      return Mark(loc, new_subject.typeof, new_subject)
    case Hole(loc, _):
      return Hole(loc, typ)
    case Omitted(loc, _):
      return Omitted(loc, typ)
    case Generic(loc, _, type_params, body):
      match typ:
        case FunctionType(loc2, type_params2, param_types2, return_type2):
          sub = {U: ResolvedVar(loc, None, T) \
                 for (T,U) in zip(type_params, type_params2) }
          if typ.where is not None and term.where is not None:
            sub.update({q: ResolvedVar(loc, None, p) for ((_, _, q), (_, _, p))
                        in zip(typ.where.assoc, term.where.assoc)})
          new_param_types = [ty.substitute(sub) for ty in param_types2]
          new_return_type = return_type2.substitute(sub)
          # The where clauses must agree (#1282); the body also takes the
          # operations of the generic's clause.
          expected_where = typ.where.substitute(sub) if typ.where else None
          actual_where = _checked_where(term, env)
          if actual_where != expected_where:
            user_error(loc, 'the where clause of the generic ('
                       + (str(term.where) if term.where else 'none')
                       + ') does not match that of its type ('
                       + (str(typ.where) if typ.where else 'none') + ')')
          body_env = _generic_env(term, env)
          if term.where is not None:
            new_param_types = new_param_types \
              + [check_type(ty, body_env) for (_, ty) in where_params(term.where)]
          funty = FunctionType(loc2, [], new_param_types, new_return_type)
          new_body = type_check_term(body, funty, body_env, recfun, subterms)
          return Generic(loc, typ, type_params, new_body, where=term.where)
        case _:
          user_error(loc, 'unexpected generic term, expected ' + str(typ))
        
    case ResolvedVar(loc, _, name):
      var_typ = env.get_type_of_term_var(term)
      if var_typ is None:
        user_error(loc, 'variable ' + str(term) + ' is not defined')
      match (var_typ, typ):
        case (GenericUnknownInst(loc2, union1), TypeInst(_, union2, tyargs)):
          if union1 == union2:
            return TermInst(loc, typ, ResolvedVar(loc, typ, name),
                            tyargs, True)
        case (FunctionType(_, typarams, param_types1, ret_type1),
              FunctionType(loc2, [], param_types2, ret_type2)):
          if len(typarams) > 0:
            resolved_matching: TypeMatching = {}
            type_params = type_names(loc, typarams)
            try:
              type_match(loc, type_params, ret_type1, ret_type2, resolved_matching)
              for (p1, p2) in zip(param_types1, param_types2):
                  type_match(loc, type_params, p1, p2, resolved_matching)
              type_args = [cast(Type, resolved_matching[x]) for x in typarams]
              return instantiate_term(loc, ResolvedVar(loc, var_typ, name),
                                      var_typ, type_args, True, term.models,
                                      env)
            except UserError:
              pass
      if var_typ != typ:
        user_error(loc, 'expected a term of type ' + str(typ) \
                   + '\nbut got term ' + str(term) \
                   + ' of type ' + str(var_typ))
      return ResolvedVar(loc, typ, name)

    case OverloadedVar(loc, _, rs):
      var_typ = env.get_type_of_term_var(term)
      if get_verbose():
          print('var_typ = ' + str(var_typ))
      if var_typ == None:
        user_error(loc, 'variable ' + str(term) + ' is not defined')
      match (var_typ, typ):
        case (OverloadType(loc2, overloads), _):
          if _has_overload_type(typ):
            _ambiguous_overload_error(loc, term, var_typ)
          for (x, ty) in overloads:
              if ty == typ:
                  if get_verbose():
                      print('found overload ' + x + ' of type ' + str(typ))
                  return ResolvedVar(loc, typ, x)
          user_error(loc, 'could not find an overload of ' + base_name(rs[0]) \
                + ' of type ' + str(typ) + '\nin: ' + str(var_typ))
        case (GenericUnknownInst(loc2, union1), TypeInst(_, union2, tyargs)):
          if union1 == union2:
              return TermInst(loc, typ, ResolvedVar(loc, typ, rs[0]),
                              tyargs, True)
        case (FunctionType(_, typarams, param_types1, ret_type1),
              FunctionType(loc2, [], param_types2, ret_type2)):
          if len(typarams) > 0:
            overloaded_matching: TypeMatching = {}
            type_params = type_names(loc, typarams)
            try:
              type_match(loc, type_params, ret_type1, ret_type2, overloaded_matching)
              for (p1, p2) in zip(param_types1, param_types2):
                  type_match(loc, type_params, p1, p2, overloaded_matching)
              type_args = [cast(Type, overloaded_matching[x]) for x in typarams]
              return instantiate_term(loc, ResolvedVar(loc, var_typ, rs[0]),
                                      var_typ, type_args, True, term.models,
                                      env)
            except UserError:
              pass
      if var_typ != typ:
        user_error(loc, 'expected a term of type ' + str(typ) \
                   + '\nbut got term ' + str(term) \
                   + ' of type ' + str(var_typ))
      return ResolvedVar(loc, typ, rs[0])
  
    case Lambda(loc, _, params, body):
      match typ:
        case FunctionType(loc2, [], param_types, return_type):
          if len(params) != len(param_types):
            user_error(loc, 'expected a function of ' + str(len(param_types))
                       + ' parameters, of type ' + str(typ)
                       + '\nbut the lambda has ' + str(len(params)))
          # The parameters' types as checked, so that `fun x:UInt {...}`
          # is the same term however it was checked (#1445): `check_type`
          # resolves `UInt` to its representation.
          checked_params: list[tuple[str, Type | None]] = []
          for ((n, t), pt) in zip(params, param_types):
            if t is not None:
              ct = check_type(t, env)
              if ct != pt:
                user_error(loc, 'expected a parameter ' + base_name(n)
                           + ' of type ' + str(pt) + '\nbut it is annotated '
                           + str(t))
            checked_params.append((n, pt))
          body_env = env.declare_term_vars(loc, checked_params)
          new_body = type_check_term(body, return_type, body_env,
                                     recfun, subterms)
          return Lambda(loc, typ, checked_params, new_body)
        case FunctionType(loc2, ty_params, _, _):
          pretty_params = ", ".join([base_name(x) for x in ty_params])
          plural = 's' if len(ty_params) > 1 else ''
          user_error(loc, f'Expected type parameter{plural} {pretty_params}, ' \
                     + 'but got a lambda.\n\t' + \
                     f'Add generic {pretty_params} {"{ ... }"} around ' + \
                     'the function body.')
        case _:
          user_error(loc, 'expected a term of type ' + str(typ) + '\n'\
                + 'but instead got a lambda')
          
    case TLet(loc, _, var, rhs, body):
      new_rhs = type_synth_term(rhs, env, recfun, subterms)
      body_env = env.declare_term_var(loc, var, new_rhs.typeof)
      new_body = type_check_term(body, typ, body_env, recfun, subterms)
      return TLet(loc, typ, var, new_rhs, new_body)
      
    case Call(loc, _, (OverloadedVar(loc2, _, [op_name, *_])
                       | ResolvedVar(loc2, _, op_name)), args) \
        if op_name == '=' or op_name == '≠':
      new_term = type_synth_term(term, env, recfun, subterms)
      ty = new_term.typeof
      if ty != typ:
        user_error(term.location, 'expected term of type ' + str(typ) \
              + ' but got ' + str(ty) + _conversion_hint(new_term, typ, env))
      return new_term
      
    case Call(loc, _, rator, [arg]) if _var_ref_base_name(rator) == 'length':
      length_term = _length_of_array(loc, rator, [arg], env, recfun, subterms)
      if length_term is not None:
        if length_term.typeof != typ:
          user_error(loc, 'expected a term of type ' + str(typ)
                     + '\nbut got ' + str(length_term) + ' of type '
                     + str(length_term.typeof))
        return length_term
      ret = type_check_call(loc, rator, [arg], env, recfun, subterms, typ, term)
      check_recursive_call(ret, recfun, subterms, env)
      return ret

    case Call(loc, _, rator, args):
      ret = type_check_call(loc, rator, args, env, recfun, subterms, typ, term)
      check_recursive_call(ret, recfun, subterms, env)
      return ret

    case Switch(loc, _, subject, cases):
      new_subject = type_synth_term(subject, env, recfun, subterms)
      ty = new_subject.typeof
      view_subject = _switch_subject_via_bijective_view(
          loc, new_subject, ty, cases, env, recfun, subterms)
      if view_subject is not None:
        new_subject, ty = view_subject

      cases_present: PatternCoverage = {}
      result_type: list[TypeExpr | None] = [None] # boxed to allow mutable update in process_case

      def process_case(
          c: SwitchCase,
          result_type: list[TypeExpr | None],
          cases_present: PatternCoverage,
      ) -> SwitchCase:
        new_env = check_pattern(c.pattern, ty, env, cases_present)
        #print('\n$\n' + str(c) + '\nnew env:\n' + str(new_env))
        new_body = type_check_term(c.body, typ, new_env, recfun, subterms)
        case_type = new_body.typeof
        if result_type[0] == None:
          result_type[0] = case_type
        elif case_type != result_type[0]:
          user_error(c.location, 'bodies of cases must have same type, but ' \
                + str(case_type) + ' ≠ ' + str(result_type[0]))
        return SwitchCase(c.location, c.pattern, new_body)

      new_cases = [process_case(c, result_type, cases_present) for c in cases]
      # An empty switch (over an uninhabited type) runs no case, so
      # `result_type` was never set; the switch has the expected type.
      if result_type[0] is None:
        result_type[0] = typ

      # Check case coverage
      match ty:
        case BoolType(loc2):
          if 'True' not in cases_present.keys():
            user_error(loc, 'missing case for true')
          if 'False' not in cases_present.keys():
            user_error(loc, 'missing case for false')
        case _:
          dfn = lookup_union(loc, ty, env)
          match dfn:
            case Union(loc2, name, typarams, alts):
              for alt in alts:
                  if alt.name not in cases_present.keys():
                      user_error(loc, 'missing a case for:\n\t' \
                            + str(alt))
            case _:
              user_error(loc, 'expected a union type, not ' + str(ty))
      
      return Switch(loc, result_type[0], new_subject, new_cases)
      
    case Conditional(loc, _, cond, thn, els):
      new_cond = type_check_term(cond, BoolType(loc), env, recfun, subterms)
      new_thn = type_check_term(thn, typ, env, recfun, subterms)
      new_els = type_check_term(els, typ, env, recfun, subterms)
      return Conditional(loc, typ, new_cond, new_thn, new_els)
  
    case TermInst(_, _, subject, _, _) if isinstance(subject, VarRef):
      return type_check_term_inst_var(term, env)

    case TermInst():
      return type_check_term_inst(term, recfun, subterms, env)

    case _:
      if get_verbose():
          print('type_check_term delegating to type_synth_term')
      new_term = type_synth_term(term, env, recfun, subterms)
      ty = new_term.typeof
      if ty != typ:
        user_error(term.location, 'expected term of type ' + str(typ) \
              + ' but got ' + str(ty) + _conversion_hint(new_term, typ, env))
      return new_term
  
def lookup_union(loc: Meta, typ: TypeExpr, env: Env) -> Union:
  if isinstance(typ, VarRef):
    defn = env.get_def_of_type_var(typ)
  else:
    match typ:
      case TypeInst(_, inst_typ, _) if isinstance(inst_typ, VarRef):
        defn = env.get_def_of_type_var(inst_typ)
      case _:
        user_error(loc, 'expected a union type but instead got ' + str(typ))
  if isinstance(defn, Union):
    return defn
  user_error(loc, 'expected a union type but instead got ' + str(typ))

def check_constructor_pattern(
    loc: Meta,
    pat_constr: VarRef,
    params: list[str],
    typ: TypeExpr,
    env: Env,
    cases_present: PatternCoverage,
) -> tuple[ResolvedVar, ParamBindings]:
  if get_verbose():
    print('check_constructor_pattern: ' + str(pat_constr))
  defn = lookup_union(loc, typ, env)
  if get_verbose():
    print('for union: ' + str(defn))
  match defn:
    case Union(_, _, typarams, alts):
      # example:
      # typ is List<E>
      # union List<T> { empty; node(T, List<T>); }
      # pat_constr == node
      #found_pat_constr = False
      # Candidates the parser/uniquify pass observed for this pattern's
      # constructor. For an OverloadedVar this is the full list; for an
      # already-narrowed ResolvedVar we just have the chosen name.
      if isinstance(pat_constr, OverloadedVar):
        candidates = pat_constr.resolved_names
      else:
        candidates = [pat_constr.get_name()]
      for constr in alts:
        # constr = node(T, List<T>)
        if constr.name in candidates:
          # Narrowing happens via class transition: the surrounding
          # PatternCons gets a new ResolvedVar in place of its old
          # (overloaded) constructor. We return that new node alongside
          # the parameter types so the caller can swap it in. (We don't
          # have the PatternCons here, so the caller does the mutation.)
          if len(typarams) > 0 and not isinstance(typ, TypeInst):
            internal_error(loc, 'problem in check_constr_pattern with: ' + str(typ))
          type_args = typ.arg_types if isinstance(typ, TypeInst) else []
          parameter_types = constr.instantiate_parameters(typarams, type_args)
          cases_present[constr.name] = True
          new_constr = ResolvedVar(pat_constr.location,
                                   pat_constr.typeof, constr.name)
          return new_constr, list(zip(params, parameter_types))
      user_error(loc, base_name(pat_constr.get_name()) \
            + ' is not a constructor of union ' + str(defn))
      #return env
    case _:
      user_error(loc, str(typ) + ' is not a union type')
        
def check_pattern(
    pattern: Pattern, typ: TypeExpr, env: Env, cases_present: PatternCoverage
) -> Env:
  if get_verbose():
    print('check pattern: ' + str(pattern))
    print('against type: ' + str(typ))
    #print('in env: ' + str(env))
#  pattern.typeof = typ
  match pattern:
    case PatternBool(loc, value):
      match typ:
        case BoolType(_):
          cases_present[str(value)] = True
          return env
        case _:
          user_error(pattern.location, 'expected a pattern of type\n\t' \
                + str(typ) + '\nbut got\n\t' + str(pattern))
    case PatternCons(loc, constr, params):
      if not isinstance(constr, VarRef):
        user_error(loc, 'expected a constructor name in pattern, not\n\t'
                   + str(constr))
      new_constr, param_types = check_constructor_pattern(
          loc, constr, params, typ, env, cases_present)
      pattern.constructor = new_constr
      return env.declare_term_vars(loc, param_types)
    case _:
      user_error(pattern.location, 'expected a pattern, not\n\t' \
            + str(pattern))

def check_formula(
    frm: Term,
    env: Env,
    recfun: RecursiveName = None,
    subterms: SubtermNames = (),
) -> Term:
  return type_check_term(frm, BoolType(frm.location), env, recfun, subterms)

modules: set[str] = set()

dirty_files: set[str] = set()

def is_modified(filename: str) -> bool:
    if get_postulate_report():
        return True
    path = Path(filename)
    last_mod = path.stat().st_mtime
    thm_path = path.with_suffix('.thm')
    if thm_path.exists():
        thm_last_mod = thm_path.stat().st_mtime
        return thm_last_mod < last_mod
    else:
        return True
          
# Strict-positivity check for inductive (union) types.
#
# A constructor parameter type is strictly positive in the unions being defined
# (`union_names`) if none of them appears in any "negative position",
# i.e. to the left of an arrow in a `FunctionType`. Without this restriction
# the type theory is inconsistent: `union Bad { Wrap(fn Bad -> bool) }` admits
# Russell's paradox via `R = Wrap(fun x { not unwrap(x)(x) })`.
#
# When walking through a `TypeInst(D, args)` of some other generic union `D`,
# the polarity for each arg is adjusted by the polarity that `D` uses for that
# parameter. Per-parameter polarities for each generic union are inferred by
# `infer_param_polarities` and stored on the `Union` AST node before this
# check runs. This catches "nested" non-positivity such as
# `union B { Mk(Set<B>) }`, where `Set<X>` is `char_fun(fn X -> bool)` — `Set`'s
# parameter `X` is negative, so `B` ends up in a negative position.
#
# A union mentions only itself, the unions of its group (`union A ... and
# B ...`), and the types declared above it, so polarities are computed in
# source order, by a joint fixpoint for the unions of a group.
def _flip_polarity(pol: str) -> str:
  return '-' if pol == '+' else '+'

def _lookup_param_polarities(head: TypeExpr, env: Env) -> list[str] | None:
  """If `head` resolves to a Union, return its inferred per-parameter polarities
  (or None if not yet inferred)."""
  if not isinstance(head, VarRef):
    return None
  try:
    head_def = env.get_def_of_type_var(head)
  except Exception:
    return None
  if isinstance(head_def, Union):
    return getattr(head_def, 'param_polarities', None)
  return None

def check_strict_positivity(
    ty: TypeExpr, union_names: Sequence[str], env: Env, forbidden: bool = False
) -> None:
  """`union_names` are the union being declared, or every union of its
  group (`union A ... and B ...`)."""
  if isinstance(ty, VarRef):
    ref_name = ty.get_name()
    if forbidden and ref_name in union_names:
      whose = 'its own' if len(union_names) == 1 else 'its group\'s'
      user_error(ty.location,
            f"the union '{base_name(ref_name)}' must not occur in a "
            f"negative position (to the left of '->') of {whose} "
            f"constructor parameters; this would make the logic "
            f"inconsistent (Russell's paradox)")
    return
  match ty:
    case TypeInst(_, head, type_args):
      check_strict_positivity(head, union_names, env, forbidden)
      head_pols = _lookup_param_polarities(head, env)
      for i, t in enumerate(type_args):
        if head_pols is not None and i < len(head_pols) and head_pols[i] == '-':
          # Sticky: passing through a negative parameter forbids occurrences
          # in this arg, even under further negations.
          eff_forbidden = True
        else:
          eff_forbidden = forbidden
        check_strict_positivity(t, union_names, env, eff_forbidden)
    case FunctionType(_, _, param_types, return_type):
      for t in param_types:
        check_strict_positivity(t, union_names, env, forbidden=True)
      check_strict_positivity(return_type, union_names, env, forbidden)
    case ArrayType(_, elt_ty):
      check_strict_positivity(elt_ty, union_names, env, forbidden)
    case MutableArrayType(_, elt_ty):
      check_strict_positivity(elt_ty, union_names, env, forbidden)
    case _:
      pass

# Infer per-parameter polarities for `union_decl` and stash them on the AST
# node as `param_polarities`. The list is mutable and used in-place during a
# fixpoint iteration so self-references read the in-progress polarities. This
# converges in at most |type_params| iterations because polarity is monotone
# (only goes '+' -> '-').
def infer_param_polarities(union_decl: Union, env: Env) -> None:
  if not union_decl.type_params:
    union_decl.param_polarities = []
    return

  polarities = ['+'] * len(union_decl.type_params)
  union_decl.param_polarities = polarities  # exposed in-place for self-refs

  type_param_names = set(union_decl.type_params)

  def walk(ty: TypeExpr, current: str) -> None:
    if isinstance(ty, VarRef):
      ref_name = ty.get_name()
      if ref_name in type_param_names:
        idx = union_decl.type_params.index(ref_name)
        if current == '-':
          polarities[idx] = '-'
      return
    match ty:
      case TypeInst(_, head, type_args):
        walk(head, current)
        head_pols = _lookup_param_polarities(head, env)
        for i, arg in enumerate(type_args):
          if head_pols is not None and i < len(head_pols) and head_pols[i] == '-':
            # Sticky: descending through a negative parameter records this arg
            # as negative regardless of how deeply further function arrows
            # nest. This matches Coq's strict positivity (no parity flipping).
            eff = '-'
          else:
            eff = current
          walk(arg, eff)
      case FunctionType(_, _, param_types, return_type):
        for t in param_types:
          walk(t, '-')
        walk(return_type, current)
      case ArrayType(_, elt_ty):
        walk(elt_ty, current)
      case MutableArrayType(_, elt_ty):
        walk(elt_ty, current)
      case _:
        pass

  while True:
    before = list(polarities)
    for con in union_decl.alternatives:
      for ty in con.parameters:
        walk(ty, '+')
    if before == polarities:
      break
