"""Custom induction matching and generated-case helpers.

File charter:
- Put helpers here when they recognize a user-supplied induction theorem,
  validate custom induction conjuncts, generate custom induction proof bodies,
  or format custom induction case advice.
- Keep ordinary proof tactic dispatch in ``checker_proofs.py`` and ordinary
  term/type validation in ``checker_types.py``. This module may call those
  services, but it should only own induction-specific structure.
- If a helper is useful for non-induction proof advice, move it to
  ``checker_proofs.py`` or ``checker_logic.py`` instead.
"""

from lark.tree import Meta

from abstract_syntax import (
    All,
    AllIntro,
    And,
    ApplyDefsGoal,
    BoolType,
    Call,
    Env,
    Formula,
    FunctionType,
    IfThen,
    ImpIntroAnd,
    IndCase,
    InductiveInfo,
    OverloadedVar,
    PatternBool,
    PatternCons,
    PatternTerm,
    Proof,
    ResolvedVar,
    Term,
    Type,
    TypeInst,
    TypeType,
    Var,
    VarRef,
    base_name,
    isUInt,
    reducing_as_written,
    uintToInt,
)
from checker_common import *
from checker_proofs import generate_proof_name
from checker_types import check_formula, type_check_term, type_synth_term
from error import UserError, internal_error, user_error
from flags import get_verbose


INDUCTION_SHAPE = """
An induction theorem for a type T has one of the forms
\tall P: fn T -> bool, ys. if premises then all x:T. P(x)
\tall P: fn T -> bool, ys. if premises then all x:T. if guard then P(x)
\tall P: fn T -> bool, ys, x:T. if premises then P(x)
\tall P: fn T -> bool, ys, x:T. if premises then (if guard then P(x))
where each premise has the form
\t[all xs.] [if hypotheses then] P(t)"""

def is_var(term: object, name: str) -> bool:
  return isinstance(term, VarRef) and term.get_name() == name

def validate_conjunct(loc: Meta, conj: Formula, fun: str) -> None:
  """A premise of an induction theorem is
  `[all xs.] [if hypotheses then] P(t)`; the hypotheses are any formulas."""
  match conj:
    case All(_, _, _, _, body):
      validate_conjunct(loc, body, fun)
    case IfThen(_, _, _, conc):
      validate_conjunct(loc, conc, fun)
    case Call(_, _, rator, [_]) if is_var(rator, fun):
      pass
    case _:
      user_error(loc, "invalid premise in induction theorem:\n\t"
                 + str(conj) + INDUCTION_SHAPE)

def generate_conjunct_body(
    loc: Meta,
    conjunct: Formula,
    case: IndCase,
    pred: dict[str, Term],
    env: Env,
    param_i: int = 0,
    hyp_i: int = 0,
    case_hint: str | None = None,
) -> Proof:
  """The proof of one premise of an induction theorem, built from the
  user's `case`. `pred` maps the theorem's predicate variable to the
  predicate being proved, so the case's assumptions are stated in terms
  of the goal."""
  if get_verbose():
    print("generate_conjunct_body", conjunct)
  if case_hint is None:
    case_hint = custom_induction_case_hint(conjunct)
  hyps = case.induction_hypotheses
  definitions: list[Term] = [ResolvedVar(loc, None, x) for x in pred]
  match conjunct:
    case All(_, _, (name, ty), _, body):
      if len(case.pattern.parameters) <= param_i:
        user_error(case.pattern.location, "custom induction case pattern is missing a bound variable"
              + "\nExpected a case shaped like:\n" + case_hint)
      inst_name = case.pattern.parameters[param_i]
      env = env.declare_term_var(loc, inst_name, ty)
      body = body.substitute({name: ResolvedVar(loc, ty, inst_name)})
      return AllIntro(loc, (inst_name, ty), (0, 1),
                      generate_conjunct_body(loc, body, case, pred, env, param_i + 1, hyp_i, case_hint))
    case IfThen(_, _, prem, conc):
      assumptions: list[tuple[str, Formula]] = []
      for part in (prem.args if isinstance(prem, And) else [prem]):
        # The assumption as written: only the predicate is applied (#1458).
        with reducing_as_written():
          expected = part.substitute(pred).reduce(env)
        label, stated = hyps[hyp_i] if hyp_i < len(hyps) \
            else (generate_proof_name('_'), None)
        hyp_i += 1
        if stated is not None:
          stated = check_formula(stated, env)
          if stated.reduce(env) != expected.reduce(env):
            user_error(stated.location, "incorrect assumption in induction case, expected\n\t"
                  + str(expected) + "\nbut got\n\t" + str(stated)
                  + "\nExpected a case shaped like:\n" + case_hint)
        assumptions.append((label, expected if stated is None else stated))
      return ImpIntroAnd(loc, assumptions, definitions,
                         generate_conjunct_body(loc, conc, case, pred, env, param_i, hyp_i, case_hint))
    case Call(_, _, _, [arg]):
      if hyp_i < len(hyps):
        user_error(case.location, "custom induction case has " + str(len(hyps))
              + " assumptions, but expected " + str(hyp_i)
              + "\nExpected a case shaped like:\n" + case_hint)
      match case.pattern:
        case PatternTerm(_, term, _):
          try:
            term = type_check_term(term, arg.typeof, env, None, [])
          except UserError as e:
            user_error(case.pattern.location, "problem type checking custom induction pattern"
                  + "\nExpected a case shaped like:\n" + case_hint
                  + "\n" + str(e))
          if term.reduce(env) != arg.reduce(env):
            user_error(case.pattern.location, "custom induction pattern did not match"
                  + "\nExpected a case shaped like:\n" + case_hint
                  + "\nThe pattern\n\t" + str(term)
                  + "\ndid not match\n\t" + str(arg))

        case PatternBool():
          user_error(case.pattern.location, "boolean patterns are not allowed in custom induction"
                + "\nExpected a case shaped like:\n" + case_hint)
        # TODO: Do I really need to handle constructors without parameters differently?
        case PatternCons(_, constructor, []):
          if isUInt(arg):
            i = uintToInt(arg)
            if i == 0 and base_name(constructor.name) == 'zero':
              pass
            else:
              user_error(case.pattern.location, "custom induction pattern did not match UInt literal " + str(i)
                    + "\nExpected a case shaped like:\n" + case_hint)
          else:
            arg = type_synth_term(arg, env, None, [])
            constructor = type_check_term(constructor,  arg.typeof, env, None, [])
            if constructor != arg:
              user_error(case.pattern.location, "custom induction pattern did not match"
                    + "\nExpected a case shaped like:\n" + case_hint)
        case PatternCons(_, constructor, args):
          match arg: # This is in the actual theorem conjunct
            case Call(_, _, rator, call_args):
              constructor = type_check_term(constructor, rator.typeof, env, None, [])
              new_args = [ResolvedVar(loc, None, a) for a in args]
              if not (rator == constructor and new_args == call_args):
                user_error(case.pattern.location, "custom induction pattern did not match"
                      + "\nExpected a case shaped like:\n" + case_hint)
            case _:
              user_error(case.pattern.location, "custom induction case expected a constructor-like pattern"
                    + "\nExpected a case shaped like:\n" + case_hint)
        case _:
          internal_error(loc, "Unsupported pattern type: " + str(type(case.pattern)))
      return ApplyDefsGoal(loc, definitions, case.body)
    case _:
      internal_error(loc, "not a premise of an induction theorem: " + str(conjunct))

def match_induction_generics(frm: Formula) -> tuple[Formula, list[str]]:
  match frm:
    case All(_, _, (name, ty), _, body) if isinstance(ty, TypeType):
      new_frm, tys = match_induction_generics(body)
      return new_frm, [name] + tys
    case _:
      return frm, []

def match_induction_fun(loc: Meta, frm: Formula, ty_tys: list[str], ind_ty: Type) -> tuple[Formula, str, Type]:
  match frm:
    case All(_, _, (_, FunctionType(_, _, [param_ty], BoolType())), _, body):
      type_mismatch = False
      match param_ty:
        case TypeInst(_, typ, ps):
          if len(ps) != len(ty_tys):
            user_error(loc, "Theorem and predicate should have the same number of type parameters")
          # TODO: Name should be defined for the parameters all the time?
          if not all([isinstance(x, VarRef) and x.name == y for x, y in zip(ps, ty_tys)]):
            user_error(loc, "Theorem type params don't match function type params for inductive declaration")
          type_mismatch = ind_ty != typ
        case Var() | OverloadedVar() | ResolvedVar():
          type_mismatch = ind_ty != param_ty
        case _:
          internal_error(loc, "unexpected predicate parameter type " + str(param_ty))

      if type_mismatch:
        user_error(loc, "the induction theorem is for the type " + str(param_ty)
                   + ", not " + str(ind_ty) + ":\n\t" + str(frm))

      return body, *frm.var
    case _:
      user_error(loc, "expected an induction theorem for " + str(ind_ty)
                 + ", which starts with a predicate\n\tall P: fn "
                 + str(ind_ty) + " -> bool\nnot\n\t" + str(frm)
                 + INDUCTION_SHAPE)

def match_induction(loc: Meta, frm: Formula, ind_ty: Type) -> InductiveInfo:
  """Take apart the induction theorem `frm` for the type `ind_ty`; see
  `InductiveInfo` for the accepted shapes. Errors are reported at `loc`,
  where the theorem is used."""
  new_frm, ty_tys = match_induction_generics(frm)
  new_frm, fun, fun_ty = match_induction_fun(loc, new_frm, ty_tys, ind_ty)
  params: list[tuple[str, Type]] = []
  while isinstance(new_frm, All):
    params.append(new_frm.var)
    new_frm = new_frm.body
  shape = "invalid form for induction theorem:\n\t" + str(frm) + INDUCTION_SHAPE
  match new_frm:
    case IfThen(_, _, prem, conc):
      pass
    case _:
      user_error(loc, shape)
  var = None
  if isinstance(conc, All):
    var = conc.var[0]
    conc = conc.body
  guard = None
  if isinstance(conc, IfThen):
    guard = conc.premise
    conc = conc.conclusion
  match conc:
    case Call(_, _, rator, [VarRef() as arg]) if is_var(rator, fun) \
         and (arg.get_name() == var if var is not None
              else arg.get_name() in [x for (x, _) in params]):
      var = arg.get_name()
    case _:
      user_error(loc, shape)
  conjuncts = prem.args if isinstance(prem, And) else [prem]
  for conjunct in conjuncts:
    validate_conjunct(loc, conjunct, fun)
  return {"tys": ty_tys, "conjuncts": conjuncts, "fun": fun, "ind_ty": ind_ty,
          "fun_ty": fun_ty, "params": params, "var": var, "guard": guard}
