"""The proof-checker environment ``Env`` and its ``Binding`` nodes.

Scope: the immutable, functionally-updated name environment that the type
checker and proof checker thread through their recursive walks, plus the
``Binding`` variants it stores: ``TypeBinding``, ``TermBinding``,
``ProofBinding``, ``AutoEquationBinding``, ``ViewBinding``,
``AssociativeBinding``. Also includes small environment-shape helpers
such as ``type_params_str``.

Goes here:
  * a new kind of static binding the checker needs to track
  * methods on ``Env`` for adding/looking up bindings

Does NOT go here:
  * the runtime *value* environment used by the interpreter (lives in
    ``proof_checker`` / interpreter code)
  * concrete AST nodes for declarations (``declarations``)
"""

from __future__ import annotations

import dataclasses
from typing import TYPE_CHECKING

from .core import *
from .terms import *
from .proofs import *
from .declarations import *

if TYPE_CHECKING:
    from .literals import AutoRewriteRule, split_auto_rule
    from .rewrite import call_head_name

@dataclass(kw_only=True)
class Binding(AST):
  module : str
  visibility : str = 'public'

@dataclass
class TypeBinding(Binding):
  defn : Optional[AST] = None

  def __str__(self) -> str:
    return str(self.defn)

@dataclass
class TermBinding(Binding):
  typ : Optional[Type]
  defn : Optional[Term | RecFun | GenRecFun] = None
  local : bool = False
  # `defn` is already reduced (a call's argument in full evaluation), so
  # a reference to it needn't reduce it again (#1368).
  value : bool = False

  def __str__(self) -> str:
    return str(self.typ) + (' = ' + str(self.defn) if self.defn else '')

@dataclass
class ProofBinding(Binding):
  formula : Formula
  local : bool
  
  def __str__(self) -> str:
    return str(self.formula)

@dataclass
class AutoEquationBinding(Binding):
  equations : dict[str, list[AutoRewriteRule]]
  fallback_equations : list[AutoRewriteRule] = field(default_factory=list)
  
  def __str__(self) -> str:
    head_equations = [e for equations in self.equations.values() for e in equations]
    return ', '.join([str(e.equation) for e in head_equations + self.fallback_equations])

@dataclass
class ViewBinding(Binding):
  view: ViewDecl

  def __str__(self) -> str:
    return str(self.view)

@dataclass
class ProcBinding(Binding):
  # A procedure's checked signature: its type parameters, ordinary and ghost
  # parameters, optional return type, and ordered spec clauses. The body is
  # deliberately absent -- callers only need the contract to resolve and
  # instantiate a `call` (a later verifier phase, #854), and imports expose
  # the signature without the body.
  type_params: List[str]
  params: List[ProcParam]
  return_type: Optional[Type]
  specs: List[ProcSpec]

  def __str__(self) -> str:
    header = 'proc ' + type_params_str(self.type_params) \
      + '(' + ', '.join(str(p) for p in self.params) + ')'
    if self.return_type is not None:
      header += ' -> ' + str(self.return_type)
    return header


def type_params_str(type_params: Sequence[str]) -> str:
  if len(type_params) > 0:
    return '<' + ','.join(type_params) + '>'
  else:
    return ''

def _view_source_head_name(ty: Type | VarRef) -> Optional[str]:
  if isinstance(ty, VarRef):
    return ty.get_name()
  if isinstance(ty, TypeInst):
    return _view_source_head_name(ty.typ)
  return None
  
@dataclass
class AssociativeBinding(Binding):
  opname: str
  # (type parameters, type, name of the associativity proof)
  types: List[Tuple[List[str], Type, str]]

  def __str__(self) -> str:
    return 'associative ' + self.opname \
      + ' ' + ', '.join(type_params_str(type_params) + str(t) \
                        for (type_params, t, _) in self.types)

class Env:
  def __init__(self, env: Optional[dict[str, object]] = None) -> None:
    if env:
      self.dict: dict[str, object] = copy_dict(env)
    else:
      self.dict = {}
    self._constructors: frozenset[str] | None = None

  def constructors(self) -> frozenset[str]:
    """The constructors of the unions in scope, computed once per
    environment: scanning every binding for each `=` between
    constructor terms made `algebra`'s evaluation slow (#1368)."""
    if self._constructors is None:
      self._constructors = frozenset(
        constr.name for b in self.dict.values()
        if isinstance(b, TypeBinding) and isinstance(b.defn, Union)
        for constr in b.defn.alternatives)
    return self._constructors

  def __str__(self) -> str:
    return ',\n'.join(['\t' + name2str(k) + ': ' + str(v) \
                       for (k,v) in reversed(self.dict.items())])

  def __contains__(self, item: str) -> bool:
    return item in self.dict.keys()
    
  def shown_proofs(self) -> list[tuple[str, ProofBinding]]:
    """The givens that `proofs_str` shows: the local ones, or all of
    them with `--verbose full`."""
    return [(k, v) for (k, v) in reversed(self.dict.items())
            if isinstance(v, ProofBinding)
            and (v.local or get_verbose() == VerboseLevel.FULL)]

  def proofs_str(self) -> str:
    return ',\n'.join(['\t' + name2str(k) + ': ' + str(v)
                       for (k, v) in self.shown_proofs()])

  def term_vars_str(self) -> str:
    return ',\n'.join(['\t' + base_name(k) + ': ' + str(v.typ) \
                       for (k,v) in reversed(self.dict.items()) \
                       if isinstance(v,TermBinding) and v.local])
  
  def _with_binding(self, name: str, binding: object) -> Env:
    new_env = Env(self.dict)
    if not isinstance(binding, TypeBinding) \
       and not isinstance(self.dict.get(name), TypeBinding):
      new_env._constructors = self._constructors
    new_env.dict[name] = binding
    return new_env

  def declare_type(self, loc: Meta, name: str, vis: str = 'public') -> Env:
    return self._with_binding(name, TypeBinding(loc, module=self.get_current_module(), visibility=vis))

  def declare_type_vars(self, loc: Meta, type_vars: Sequence[str]) -> Env:
    new_env = self
    for x in type_vars:
      new_env = new_env.declare_type(loc, x)
    return new_env
  
  def define_type(self, loc: Meta, name: str, defn: AST,
                  visibility: str = 'public') -> Env:
    if defn == None:
      internal_error(loc, 'None not allowed in define_type')
    return self._with_binding(name, TypeBinding(loc, defn, module=self.get_current_module(), visibility=visibility))

  def declare_view(self, loc: Meta, view: ViewDecl,
                   visibility: str = 'public') -> Env:
    new_env = Env(self.dict)
    new_env.dict[view.name] = ViewBinding(loc, view,
                                          module=self.get_current_module(),
                                          visibility=visibility)
    src_head = _view_source_head_name(view.source)
    if src_head is not None:
      from flags import register_view_source_alias
      register_view_source_alias(src_head, view.name)
    return new_env
  
  def declare_proc(self, loc: Meta, name: str, type_params: List[str],
                   params: List[ProcParam], return_type: Optional[Type],
                   specs: List[ProcSpec], visibility: str = 'public') -> Env:
    return self._with_binding(name, ProcBinding(loc, type_params, params, return_type,
                                                specs,
                                                module=self.get_current_module(),
                                                visibility=visibility))

  def get_proc(self, name: str | VarRef) -> Optional[ProcBinding]:
    if isinstance(name, VarRef):
      name = name.get_name()
    binding = self.dict.get(name)
    return binding if isinstance(binding, ProcBinding) else None

  def declare_term_var(self, loc: Meta, name: str, typ: Type,
                       local: bool = False, visibility: str = 'public') -> Env:
    if typ == None:
      internal_error(loc, 'None not allowed as type of variable in declare_term_var')
    return self._with_binding(name, TermBinding(loc, typ, local=local,
                                                module=self.get_current_module(),
                                                visibility=visibility))

  def declare_assoc(self, loc: Meta, opname: str, typarams: List[str],
                    typ: Type, proof_name: str) -> Env:
    #print('declaring assoc ' + opname + ' ' + str(typ))
    new_env = Env(self.dict)
    full_name = '__associative_' + opname
    if full_name in new_env:
      old = cast(AssociativeBinding, new_env.dict[full_name])
      new_env.dict[full_name] = AssociativeBinding(loc, opname, [(typarams, typ, proof_name)] + old.types,
                                                   module=self.get_current_module())
    else:
      new_env.dict[full_name] = AssociativeBinding(loc, opname, [(typarams, typ, proof_name)],
                                                   module=self.get_current_module())
    return new_env

  def declare_auto_rewrite(self, loc: Meta, name: str, equation: Formula,
                           on_literals: bool = False) -> Env:
    from .literals import split_auto_rule
    from .rewrite import call_head_name

    new_env = Env(self.dict)
    full_name = '__auto__'
    rule = dataclasses.replace(split_auto_rule(loc, equation, new_env, name),
                               on_literals=on_literals)
    head_lhs = call_head_name(rule.lhs)
    #print('declare auto: ' + head_lhs + '\n\t' + str(equation))
    if full_name in self.dict:
        old = cast(AutoEquationBinding, self.dict[full_name])
        new_equations = {head: [*equations]
                         for (head, equations) in old.equations.items()}
        new_fallback_equations = [*old.fallback_equations]
    else:
        new_equations = {}
        new_fallback_equations = []
    if head_lhs is None:
        new_fallback_equations.append(rule)
    else:
        new_equations.setdefault(head_lhs, []).append(rule)
    new_env.dict[full_name] = AutoEquationBinding(loc, new_equations,
                                                  new_fallback_equations,
                                                  module=self.get_current_module())
    return new_env

  def get_auto_rewrites(self, head: str | None) -> list[AutoRewriteRule]:
    full_name = '__auto__'
    if full_name in self.dict.keys():
        binding = cast(AutoEquationBinding, self.dict[full_name])
        if head is None:
            return binding.fallback_equations
        return binding.equations.get(head, binding.fallback_equations)
    else:
      return []

  def has_auto_rewrites(self, head: str) -> bool:
    """Whether the left side of some auto rule is a call of `head`."""
    binding = self.dict.get('__auto__')
    return isinstance(binding, AutoEquationBinding) and head in binding.equations

  def declare_inductive(self, loc: Meta, ind_dict: InductiveInfo,
                        thm: Proof | Term) -> Env:
    new_env = Env(self.dict)
    full_name = '__inductive__'
    typ = ind_dict["ind_ty"]
    ind_dict["thm"] = thm
    type_name = cast(VarRef, get_type_name(typ)).get_name()

    # Copy the table rather than adding to it: an Env must not change
    # once built, since environments are shared (e.g. the cached prelude
    # imports, #1245).
    inductives = dict(cast(dict[str, InductiveInfo], new_env.dict.get(full_name, {})))
    if type_name not in inductives:
      inductives[type_name] = ind_dict
    new_env.dict[full_name] = inductives

    return new_env

  def declare_decreasing(self, view: str, thm: str) -> Env:
    """`decreasing view by thm` (#1435)."""
    return self._with_binding('__decreasing__' + view, thm)

  def get_decreasing(self, view: str) -> str | None:
    return cast(str | None, self.dict.get('__decreasing__' + view))

  def get_inductive(self, typ: Type) -> InductiveInfo | None:
    full_name = '__inductive__'
    type_name = cast(VarRef, get_type_name(typ)).get_name()
    if full_name in self.dict:
      inductives = cast(dict[str, InductiveInfo], self.dict[full_name])
      if type_name in inductives:
        info = inductives[type_name]
        if isinstance(info["thm"], PVar):
          record_implicit_use(info["thm"].name)
        return info

    return None

  def declare_term_vars(self, loc: Meta,
                        xty_pairs: Iterable[tuple[str, Type]],
                        local: bool = False) -> Env:
    new_env = self
    for (x,ty) in xty_pairs:
      new_env = new_env.declare_term_var(loc, x, ty, local)
    return new_env
  
  def define_term_var(self, loc: Meta, name: str, typ: Type | None,
                      val: Term | RecFun | GenRecFun,
                      visibility: str = 'public', value: bool = False,
                      local: bool = False) -> Env:
    if val == None:
      internal_error(loc, 'None not allowed as value in define_term_var')
    return self._with_binding(name, TermBinding(loc, cast(Type, typ), cast(Term, val),
                                                local=local, value=value,
                                                module=self.get_current_module(),
                                                visibility=visibility))

  def define_term_vars(self, loc: Meta,
                       xv_pairs: Iterable[tuple[str, Term]]) -> Env:
    new_env = self
    for (x,v) in xv_pairs:
      new_env = new_env.define_term_var(loc, x, None, v)
    return new_env
  
  def declare_proof_var(self, loc: Meta, name: str, frm: Formula) -> Env:
    return self._with_binding(name, ProofBinding(loc, frm, False, module=self.get_current_module()))

  def declare_local_proof_var(self, loc: Meta, name: str,
                              frm: Formula) -> Env:
    return self._with_binding(name, ProofBinding(loc, frm, True, module=self.get_current_module()))

  def declare_module(self, module: str) -> Env:
    return self._with_binding('__current_module__', module)
  
  def import_env(self, module_env: Env) -> Env:
    """This env with the bindings of an imported module's env added
    (#1250). A module is processed in an env of its own, so its names
    can't collide with this env's except where both import the same
    module, and those bindings are the same. This env keeps its current
    module and tracing; the auto rules, induction schemes and
    associativity declarations combine, since a module sees those of
    everything it imports."""
    new_env = Env(self.dict)
    for key, theirs in module_env.dict.items():
      if key in ('__current_module__', 'tracing'):
        continue
      ours = new_env.dict.get(key)
      if ours is None:
        new_env.dict[key] = theirs
      elif key == '__auto__':
        mine = cast(AutoEquationBinding, ours)
        other = cast(AutoEquationBinding, theirs)
        equations = {head: list(rules) for head, rules in mine.equations.items()}
        for head, rules in other.equations.items():
          equations[head] = _union(equations.get(head, []), rules)
        new_env.dict[key] = AutoEquationBinding(
            mine.location, equations,
            _union(mine.fallback_equations, other.fallback_equations),
            module=mine.module)
      elif key == '__inductive__':
        new_env.dict[key] = {**cast(dict[str, object], theirs),
                             **cast(dict[str, object], ours)}
      elif key.startswith('__associative_'):
        mine_assoc = cast(AssociativeBinding, ours)
        other_assoc = cast(AssociativeBinding, theirs)
        # Newest first, as ``declare_assoc`` keeps them.
        new_types = [t for t in other_assoc.types if t not in mine_assoc.types]
        new_env.dict[key] = AssociativeBinding(
            mine_assoc.location, mine_assoc.opname,
            new_types + mine_assoc.types, module=mine_assoc.module)
    return new_env

  def declare_tracing(self, function_name: str) -> Env:
    new_env = Env(self.dict)
    new_env.dict['tracing'] = cast(set[str], self.dict.get('tracing', set())) | {function_name}
    return new_env

  def get_current_module(self) -> str:
      return cast(str, self.dict['__current_module__'])
  
  def _def_of_type_var(self, curr: dict[str, object],
                       name: str) -> AST | None:
    if name in curr.keys():
      binding = curr[name]
      if isinstance(binding, ViewBinding):
        return binding.view.source
      if isinstance(binding, TypeBinding):
        return binding.defn
      if isinstance(binding, TermBinding):
        return binding.defn
      raise Exception('expected a type variable, not ' + base_name(name))
    else:
      raise Exception('variable not in env: ' + name)
  

  def _type_of_term_var(self, curr: dict[str, object],
                        name: str) -> Type | None:
    if name in curr.keys():
      binding = curr[name]
      if isinstance(binding, TermBinding):
        return binding.typ
      elif isinstance(binding, TypeBinding):
        return TypeType(cast(Meta, None))
      elif isinstance(binding, ViewBinding):
        raise Exception('expected a term or type variable, not view ' + base_name(name))
      elif isinstance(binding, ProcBinding):
        raise Exception("'" + base_name(name) + "' is a procedure and cannot"
                        + ' be used as an ordinary term; procedures are'
                        + ' invoked with a `call` statement inside a proc')
      else:
        raise Exception('expected a term or type variable, not ' + base_name(name))
    else:
      return None

  def _term_var_defined(self, curr: dict[str, object], name: str) -> bool:
    if name in curr.keys():
      binding = curr[name]
      if isinstance(binding, TermBinding) or isinstance(binding, TypeBinding):
        return True
    return False

  def _value_of_term_var(self, curr: dict[str, object], name: str) -> Term | RecFun | GenRecFun | None:
    if name in curr.keys(): # the name '=' is not in the env
      binding = curr[name]
      if isinstance(binding, TermBinding):
        return binding.defn
      if isinstance(binding, TypeBinding):
        return cast(Term | RecFun | GenRecFun | None, binding.defn)
      return None
    else:
      return None
  
  def _formula_of_proof_var(self, curr: dict[str, object],
                            name: str) -> Formula | None:
    if name in curr.keys():
      match curr[name]:
        case ProofBinding(_, formula):
          return formula
        case TermBinding(_, FunctionType()):
          raise UserError('expected a proof but instead got term `' + base_name(name) + '`.'\
                        + '\nPerhaps you meant `expand ' + base_name(name) + '`?')
        case TermBinding():
          raise UserError('expected a proof but instead got term `' + base_name(name) + '`.'\
                        + '\nPerhaps you meant `recall ' + base_name(name) + '`?')
        case TypeBinding():
          raise UserError('expected a proof but instead got type ' + base_name(name))
        case _:
          raise UserError('expected a proof but instead got ' + base_name(name))
    else:
      return None
    
  def type_var_is_defined(self, tyname: VarRef) -> bool:
    if isinstance(tyname, VarRef):
      name = tyname.get_name()
      # A procedure name lives in the env (so `call` can resolve it) but is
      # not a type. Exclude it here so a proc used in a type position gets a
      # clean `check_type` "undefined type variable" diagnostic instead of
      # silently type-checking or hitting the bare-Exception fallback in
      # `_def_of_type_var` (which would escape the error sink and abort LSP
      # checking).
      return name in self.dict.keys() \
        and not isinstance(self.dict[name], ProcBinding)
    raise Exception('expected a type name, not ' + str(tyname))

  def term_var_is_defined(self, tvar: VarRef) -> bool:
    match tvar:
      case OverloadedVar(_, _, resolved_names):
        return any([self._term_var_defined(self.dict, x) for x in resolved_names])
      case ResolvedVar(_, _, name):
        return self._term_var_defined(self.dict, name)
      case Var(_, _, name):
        return self._term_var_defined(self.dict, name)
      case _:
        raise Exception('expected term var, not ' + str(tvar))
        
  def proof_var_is_defined(self, pvar: PVar) -> bool:
    match pvar:
      case PVar(_, name):
        if self._formula_of_proof_var(self.dict, name):
          return True
        else:
          return False
      case _:
        raise Exception('expected proof var, not ' + str(pvar))

  def get_assoc_types(self, opname: str) -> list[Tuple[List[str], Type, str]]:
    full_name = '__associative_' + opname
    if full_name in self.dict.keys():
      return cast(AssociativeBinding, self.dict[full_name]).types
    else:
      return []
      
  def get_def_of_type_var(self, var: VarRef) -> AST | None:
    if isinstance(var, VarRef):
      return self._def_of_type_var(self.dict, var.get_name())
    raise Exception('get_def_of_type_var: unexpected ' + str(var))

  def get_view(self, name: str | VarRef) -> ViewDecl | None:
    if isinstance(name, VarRef):
      name = name.get_name()
    if name in self.dict and isinstance(self.dict[name], ViewBinding):
      return cast(ViewBinding, self.dict[name]).view
    return None
      
  def get_formula_of_proof_var(self, pvar: PVar | Term) -> Formula:
    match pvar:
      case PVar(_, name):
        return cast(Formula, self._formula_of_proof_var(self.dict, name))
      case _:
        raise Exception('get_formula_of_proof_var: expected PVar, not ' + str(pvar))
          
  def names_in_scope(self, var: OverloadedVar) -> list[str]:
    """The candidates of ``var`` in env, dropping, for example, overloads
    from modules that haven't been imported here."""
    return [x for x in var.resolved_names
            if self._type_of_term_var(self.dict, x) is not None]

  def get_type_of_term_var(self, tvar: Term) -> Type | None:
    match tvar:
      case OverloadedVar(loc):
        overloads = [(x, cast(Type, self._type_of_term_var(self.dict, x)))
                     for x in self.names_in_scope(tvar)]
        if len(overloads) == 0:
          return None
        if len(overloads) > 1:
          return OverloadType(loc, overloads)
        return overloads[0][1]
      case ResolvedVar(loc, _, name):
        return self._type_of_term_var(self.dict, name)
      case Var(loc, _, name):
        return self._type_of_term_var(self.dict, name)
      case _:
        raise Exception('get_type_of_term_var: expected VarRef, not ' + str(tvar))

  def get_value_of_term_var(self, tvar: VarRef) -> Term | RecFun | GenRecFun | None:
    return self._value_of_term_var(self.dict, tvar.get_name())
      
  def get_tracing(self, function_name: str) -> bool:
    if 'tracing' not in self.dict:
      return False
    return function_name in cast(set[str], self.dict['tracing'])

  def local_proofs(self) -> list[Formula]:
    return [b.formula for (name, b) in self.dict.items() \
            if isinstance(b, ProofBinding) and b.local]

  def proof_name_of(self, formula: Formula) -> str | None:
    for (name, b) in self.dict.items():
      if isinstance(b, ProofBinding) and b.formula == formula:
        return name
    return None

  def proofs(self) -> list[Formula]:
    return [b.formula for (name, b) in self.dict.items() \
            if isinstance(b, ProofBinding)]


def _union[T](first: list[T], second: list[T]) -> list[T]:
  """``first`` followed by the items of ``second`` not already in it
  (by identity: modules imported along two paths share their objects)."""
  return first + [x for x in second if not any(x is y for y in first)]
