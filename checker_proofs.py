"""Proof checking and goal-directed tactic dispatch.

File charter:
- Put code here when it checks proof terms, checks proofs against goals,
  dispatches proof/tactic handler tables, produces proof advice, manages
  proof-time fresh names, or handles proof-local diagnostic collection.
- This module may call type checking and formula logic, but it should not own
  the implementation of term/type synthesis, predicate lowering, statement
  caching, or whole-file phase orchestration.
- When adding a new proof syntax form, place its handler and dispatch-table
  entry here unless the form is only an implementation detail of predicate
  lowering or custom induction generation.
"""

import dataclasses
from contextlib import nullcontext
from dataclasses import dataclass
from typing import TYPE_CHECKING, Callable, Iterable, Optional, TypeAlias, cast

from lark.tree import Meta

from abstract_syntax import (
    distinct_operations, goal_errors, row_errors,
    All, AllElim, AllElimTypes, AllIntro, And, ApplyDefsFact, ConceptMemberProof,
    ApplyDefsGoal, Bool, BoolType, Call, Cases,
    AlgebraGoal, Constructor, Env, EvaluateFact, EvaluateGoal, Formula,
    FunctionType, Hole, IfThen, ImpIntro, ImpIntroAnd, IndCase, Induction,
    InductiveInfo, Lambda,
    ModusPonens, Omitted, Or, OverloadedVar, OverloadType, PAndElim, PAnnot,
    PExtensionality, PHelpUse, PHole, PInjective, PLet, PModel, PRecall,
    Pattern, PatternTerm, PReflexive, Proof, PSorry, PSymmetric, PTLetNew,
    PTransitive, PTrue,
    PTuple, PVar, PatternBool, PatternCons, ProofBinding, ResolvedVar,
    RewriteFact, RewriteGoal, RuleInduction, RuleInversion,
    SimplifyFact, SimplifyGoal, Some, SomeElim, SomeIntro, Suffices,
    SwitchProof, SwitchProofCase, TLet, Term, TermBinding, TermInst, Type,
    TypeInst, TypeType,
    Union, Var, VarRef, ViewDecl, base_name, bijective_view_for_source_type,
    callable_name, formula_match,
    get_predicate_decl, get_type_name, head_step, is_constructor, is_equation,
    is_true, mkEqual, reduce_lets, reducing_as_written, remove_mark,
    set_dont_reduce_opaque, set_reduce_all,
    get_reduce_only, set_reduce_only, split_equation, type_match, where_body,
)
from checker_common import *
from checker_logic import (
    apply_rewrites, check_implies, collect_all_if_then,
    expand_definitions, expand_residual_hint, ground_goal_evaluate_hint,
    instantiate, isolate_difference, pattern_to_term, rewrite,
)
from checker_concepts import (
    collect_model, concept_member_formula, instantiate_where, intro_where,
    model_obligations, process_model, scope_models, where_instances,
)
from checker_types import (
    check_formula, check_pattern, check_type, type_check_term,
    lookup_union, occurs_in, type_first_letter, type_synth_term,
)
from error import (
    Diagnostic, IncompleteProof, InternalError, MatchFailed, UserError,
    add_diagnostic, add_incomplete, get_active_sink,
    incomplete_error, internal_error, match_failed,
    speculative_probe, tag_doc_entry, user_error, warning, wrap_user_error,
)
from flags import get_proof_outline, get_target_hole_location, get_verbose
import style

# ``generate_conjunct_body`` and ``match_induction`` are defined in
# ``checker_induction`` and injected into this module's namespace at
# runtime by the ``proof_checker`` facade (see ``proof_checker._link_modules``). The TYPE_CHECKING import avoids a
# static cycle with ``checker_induction`` (which imports
# ``generate_proof_name`` from this file) while still letting mypy resolve
# the symbol.
if TYPE_CHECKING:
    from checker_induction import generate_conjunct_body, match_induction

CheckedFormula: TypeAlias = Term
Substitution: TypeAlias = dict[str, Term | Type]
ViewMatch: TypeAlias = tuple[ViewDecl, Type, Type, list[Type]]

name_id = 0

# ---------------------------------------------------------------------------
# In-proof error collection
# ---------------------------------------------------------------------------
#
# ``check_deduce`` already collects one error per top-level statement.
# Inside a single proof, ``check_proof_of`` recurses; many of those
# recursions are sequential (each subproof's success is the parent's
# premise) but a handful are *sibling-independent*: each conjunct of
# a ``?, ?, ?`` tuple, each arm of a ``switch``, each case of an
# ``induction`` proves the same goal under different hypotheses with
# no value flowing between siblings. Catching and continuing at those
# loops surfaces every hole / failed subgoal in the proof, not just
# the first.
#
# Set by ``check_deduce`` for the duration of a single run with an
# error sink in scope; ``None`` otherwise (CLI / goal_at / MCP all
# leave it ``None`` and keep raise-on-first behaviour).  Mirrors the
# existing ``flags.target_hole_location`` pattern -- a module-level
# flag is how the rest of the checker plumbs run-wide context into
# ``check_proof_of`` without dragging an extra parameter through 50+
# recursive call sites.

def _try_check_proof_of(pf: Proof, frm: CheckedFormula, env: Env,
                        label: str = '_') -> None:
  """Call ``check_proof_of`` and, when an error sink is active, catch
  any raised exception, append it to the sink, and return normally so
  the surrounding sibling loop continues. When ``pf`` is the reason of
  row N of a two-column proof (``label`` is N), the error begins with
  "row N: ".

  Use this only at sibling-independent recursion sites (PTuple
  conjuncts, switch / induction / cases arms). At sequential sites a
  failure means the parent can't continue meaningfully -- stick with
  a plain ``check_proof_of`` call there.
  """
  try:
    with row_errors(label):
      check_proof_of(pf, frm, env)
  except Diagnostic as e:
    sink = get_active_sink()
    if sink is None:
      raise
    sink.add(e)

@dataclass
class StepRecord:
  """One proof node seen during a proof-outline run (#1214): the goal
  it was checked against (``None`` when only synthesized), the formula
  it establishes when known, and the env holding the givens."""
  proof: Proof
  env: Env
  goal: Optional[Term] = None
  formula: Optional[Term] = None

def step_key(proof: Proof) -> tuple[Optional[str], int, int, int, int]:
  """The key of ``proof``'s record in the proof outline: its source range."""
  loc = proof.location
  return (getattr(loc, 'filename', None), loc.line, loc.column,
          loc.end_line, loc.end_column)

def record_step(proof: Proof, env: Env, goal: Optional[Term] = None,
                formula: Optional[Term] = None) -> None:
  """Record ``proof`` in the active proof outline, if any. Nodes that
  share a source range (``arbitrary x, y`` desugars to nested
  ``AllIntro``s; synthesized nodes reuse their source's location) merge
  into one record: the first visit wins, later ones fill in blanks."""
  steps = get_proof_outline()
  if steps is None or proof.location.empty:
    return
  key = step_key(proof)
  rec = steps.get(key)
  if rec is None:
    steps[key] = StepRecord(proof, env, goal, formula)
  else:
    rec.goal = rec.goal if rec.goal is not None else goal
    rec.formula = rec.formula if rec.formula is not None else formula

def generate_proof_name(name: str) -> str:
    """Allocate a fresh label/binder name at proof-check time.

    Uses ``proof_checker.name_id`` rather than a ``UniquifyContext`` —
    these are generated during proof checking (e.g. for synthesised
    induction-case bindings and rule-induction validators), not during
    the uniquify pass. Distinct counter so the names don't collide
    with the ones uniquify already minted."""
    global name_id
    ls = name.split('.')
    new_id = name_id
    name_id += 1
    return ls[0] + '.' + str(new_id)


# ---------------------------------------------------------------------------
# Per-statement cache
# ---------------------------------------------------------------------------
#

def _check_proof_recall(proof: PRecall, env: Env) -> CheckedFormula:
  loc = proof.location
  results = []
  for fact in proof.facts:
    new_fact = type_check_term(fact, BoolType(loc), env, None, [])
    if new_fact in env.local_proofs():
        results.append(new_fact)
    else:
        with distinct_operations([new_fact, *(b.formula for (_, b) in env.shown_proofs())]):
          user_error(loc, ('Given: ' + str(new_fact) + '\nis not one of the givens in scope\n'
                           if proof.header else
                           'Could not find a proof of\n\t' + str(new_fact)
                           + '\nin the current scope\n')
                     + style.orange('Givens:') + '\n' + env.proofs_str())
  if len(results) > 1:
      return And(loc, BoolType(loc), results)
  if len(results) == 1:
      return results[0]
  user_error(loc, 'expected some facts after `recall`')

def _types_given(proof: Proof) -> bool:
  """Whether the theorem at the base of ``proof`` is instantiated with
  types (``thm<τ>``) right away."""
  above = None
  while isinstance(proof, (AllElim, AllElimTypes)):
    above, proof = proof, proof.univ
  return isinstance(above, AllElimTypes)

def _chain_base(proof: Proof) -> Proof:
  while isinstance(proof, (AllElim, AllElimTypes)):
    proof = proof.univ
  return proof

def _proof_var_formula(name: str, env: Env) -> Formula | None:
  binding = env.dict.get(name)
  return binding.formula if isinstance(binding, ProofBinding) else None

def _base_candidates(proof: Proof, env: Env) -> list[Proof] | None:
  """What the theorem name at the base of ``proof`` (a name, possibly
  instantiated with ``[...]`` and ``<...>``) can mean, when the checker
  has to choose (#1264): the theorems a where clause overloads it with,
  and, for a where theorem used without its types, its instantiations at
  the types that the models in scope allow. ``None`` when there is no
  choice to make."""
  base = _chain_base(proof)
  if not isinstance(base, PVar):
    return None
  explicit = _types_given(proof)
  names = [name for name in base.overloads
           if _proof_var_formula(name, env) is not None] \
      if base.overloads else [base.name]
  candidates: list[Proof] = []
  inferred = False
  for name in names:
    pvar = PVar(base.location, name, models=base.models)
    frm = _proof_var_formula(name, env)
    instances = None if explicit or frm is None \
        else where_instances(base.location, frm, pvar, base.models, env)
    if instances is None:
      candidates.append(pvar)
    else:
      candidates += instances
      inferred = True
  if not base.overloads and not inferred:
    return None
  return candidates

def _with_base(proof: Proof, replacement: Proof) -> Proof:
  """``proof`` with the name at its base replaced by ``replacement``."""
  if isinstance(proof, (AllElim, AllElimTypes)):
    return dataclasses.replace(proof, univ=_with_base(proof.univ, replacement))
  return replacement

def _choice_site(proof: Proof) -> tuple[Proof, Callable[[Proof], Proof]] | None:
  """The part of ``proof`` whose base theorem may need choosing, and how
  to rebuild ``proof`` around a choice: the theorem itself, or the
  implication of `apply ... to ...`."""
  if isinstance(proof, (PVar, AllElim, AllElimTypes)):
    return proof, lambda p: p
  if isinstance(proof, ModusPonens):
    return proof.implication, lambda p: dataclasses.replace(proof, implication=p)
  return None

def _choices(proof: Proof, env: Env) -> list[Proof] | None:
  """``proof`` with each candidate meaning of its base theorem, if it
  has a choice to make."""
  site = _choice_site(proof)
  if site is None:
    return None
  sub, rebuild = site
  candidates = _base_candidates(sub, env)
  if candidates is None:
    return None
  return [rebuild(_with_base(sub, c)) for c in candidates]

def _check_proof_by_choice(proof: Proof, options: list[Proof],
                           env: Env) -> CheckedFormula:
  """The formula of the option that fits: each is tried in full, so
  `add_commute[zero, a]` resolves by `a` even though `zero` alone fits
  several. Options that fit with different results are ambiguous."""
  found: list[CheckedFormula] = []
  for option in options:
    try:
      with speculative_probe():
        found.append(check_proof(option, env))
    except UserError:
      pass
  if not found:
    if not options:
      user_error(proof.location, 'cannot infer the types of the where clause in\n\t'
                 + str(proof) + '\nbecause no model in scope fits it.'
                 + ' Import a model, or give the types, as in `thm<Rat>`.')
    # Report why the first option does not fit.
    return check_proof(options[0], env)
  if any(f != found[0] for f in found[1:]):
    site = _choice_site(proof)
    assert site is not None
    shown = list(dict.fromkeys(map(str, found)))
    user_error(proof.location, 'ambiguous use of ' + str(_chain_base(site[0]))
               + ': it could mean ' + str(len(found))
               + ' theorems that fit here, giving\n\t' + '\n\t'.join(shown)
               + '\nGive the type of an argument, as in `(x:T)`,'
               + ' or the types of the theorem, as in `thm<Rat>`.')
  return found[0]

def _resolve_rewrite_overloads(loc: Meta, proofs: list[Proof],
                               formula: Formula, env: Env) -> list[Proof]:
  """For each equation of ``replace`` whose theorem needs choosing, the
  first choice that rewrites the formula (the equations apply in order)."""
  choices = [_choices(p, env) for p in proofs]
  if all(c is None for c in choices):
    return proofs
  current = formula
  resolved = []
  for p, options in zip(proofs, choices):
    for option in options or [p]:
      try:
        with speculative_probe():
          rewritten = apply_rewrites(loc, current, [check_proof(option, env)], env)
        resolved.append(option)
        current = rewritten
        break
      except UserError:
        continue
    else:
      resolved.append((options or [p])[0])   # replace itself reports the error
  return resolved

Shape = type[Formula] | tuple[type[Formula], ...] | Callable[[Formula], bool]

def _as_shape(formula: Formula, shape: Shape, env: Env) -> Formula:
  """``formula`` for a tactic that needs a ``shape`` (an `and`, an `or`,
  an `all`, an equation, ...): as written if it has that shape (#1458).
  Otherwise it is normalized at the top only, one `head_step` at a time,
  until the shape appears, so its parts stay as written:
  `a ∈ (A - E) ∪ D` is the `or` of `a ∈ A - E` and `a ∈ D`. Failing
  that, its normal form if that has the shape. If nothing does, as
  written, for the error message."""
  def fits(f: Formula) -> bool:
    return isinstance(f, shape) if isinstance(shape, (type, tuple)) \
        else bool(shape(f))
  top: Formula | None = formula
  for _ in range(100):
    if top is None or fits(top):
      break
    top = head_step(top, env)
  if top is not None and fits(top):
    return top
  normal = formula.reduce(env)
  return normal if fits(normal) else formula

def _flat(formula: And | Or) -> list[Formula]:
  """The parts of an `and` or `or` without the parentheses around its
  nested connectives of the same kind: `P`, `Q`, `R` for `P or (Q or R)`."""
  return [part for arg in formula.args
          for part in (_flat(arg) if type(arg) is type(formula) else [arg])]

def _is_equation(formula: Formula) -> bool:
  """An equation, perhaps under `all`s."""
  while isinstance(formula, All):
    formula = formula.body
  return bool(is_equation(formula))

def _check_proof_var(proof: PVar, env: Env) -> CheckedFormula:
  loc = proof.location
  if proof.overloads:
    # Every candidate is a given, so the name stands for all of them.
    return And(loc, BoolType(loc),
               [_check_proof_var(PVar(loc, name), env)
                for name in proof.overloads
                if _proof_var_formula(name, env) is not None])
  try:
    formula = env.get_formula_of_proof_var(proof)
    if formula:
        return formula
    raise UserError('could not find given: ' + proof.name)
  except UserError as e:
    user_error(loc, str(e))

def _check_proof_true(proof: PTrue, env: Env) -> CheckedFormula:
  return Bool(proof.location, BoolType(proof.location), True)

def _check_proof_and_elim(proof: PAndElim, env: Env) -> CheckedFormula:
  loc = proof.location
  formula = _as_shape(check_proof(proof.subject, env), And, env)

  match formula:
    case And(_, _, args):
      if proof.which >= len(args):
        # Without the parentheses there are more parts: `A and (B and C)`
        # has three. The normal form may have yet more.
        args = _flat(formula)
        normal = formula.reduce(env)
        if proof.which >= len(args) and isinstance(normal, And):
          args = normal.args
      if proof.which >= len(args):
        user_error(loc, 'out of bounds, access to conjunct ' + str(proof.which) \
                   + ' but there are only ' + str(len(args)) + ' conjuncts' \
                   + ' in formula\n\t' + str(formula))
      return args[proof.which]
    case _:
      user_error(loc, 'expected a conjunction, not ' + str(formula))

def _check_proof_evaluate_fact(proof: EvaluateFact, env: Env) -> CheckedFormula:
  formula = check_proof(proof.subject, env)
  # Opaque definitions stay folded, as in `evaluate` on the goal (#1447).
  set_reduce_all(True)
  set_dont_reduce_opaque(True)
  try:
    return formula.reduce(env)
  finally:
    set_reduce_all(False)
    set_dont_reduce_opaque(False)

def _check_proof_apply_defs_fact(proof: ApplyDefsFact, env: Env) -> CheckedFormula:
  formula = check_proof(proof.subject, env)
  return expand_definitions(proof.location, formula, proof.definitions, env,
                            proof.subject)

def _check_proof_rewrite_fact(proof: RewriteFact, env: Env) -> CheckedFormula:
  formula = check_proof(proof.subject, env)
  sources = _resolve_rewrite_overloads(proof.location, proof.equations, formula, env)
  eqns = [check_proof(equation_proof, env) for equation_proof in sources]
  return apply_rewrites(proof.location, formula, eqns, env, sources=sources,
                        given=proof.subject)

def _check_proof_simplify_fact(proof: SimplifyFact, env: Env) -> CheckedFormula:
  formula = check_proof(proof.subject, env)
  preds = [check_proof(given, env) for given in proof.givens]
  equations = [pred_to_equality(proof.location, p.reduce(env)) for p in preds]
  new_formula = apply_rewrites(proof.location, formula, equations, env,
                               sources=proof.givens, simplify=True)
  return new_formula.reduce(env)

def _check_proof_hole(proof: PHole, env: Env) -> CheckedFormula:
  incomplete_error(proof.location, 'unfinished proof')

def _check_proof_sorry(proof: PSorry, env: Env) -> CheckedFormula:
  user_error(proof.location, "can't use sorry in context with unknown goal")

def _check_proof_help_use(proof: PHelpUse, env: Env) -> CheckedFormula:
  formula = check_proof(proof.proof, env)
  user_error(proof.location, proof_use_advice(proof.proof, formula, env))

def _check_proof_tlet_new(proof: PTLetNew, env: Env) -> CheckedFormula:
  new_rhs = type_synth_term(proof.rhs, env, None, [])
  body_env = env.define_term_var(proof.location, proof.var,
                                 new_rhs.typeof, new_rhs, local=True)
  return check_proof(proof.body, body_env)

def _local_model_env(proof: PModel, env: Env) -> Env:
  """The scope of a `model` inside a proof (#1321): the model's
  operations, defined, and the model itself, ahead of the outer models
  of its concept instance. Its theorems are checked here."""
  model, env = process_model(proof.model, env)
  env = collect_model(model, env)
  for (pf, frm, thm_env) in model_obligations(model, env):
    _try_check_proof_of(pf, frm, thm_env)
  return scope_models([model.name], env)

def _check_proof_model(proof: PModel, env: Env) -> CheckedFormula:
  return check_proof(proof.body, _local_model_env(proof, env))

def _check_proof_let(proof: PLet, env: Env) -> CheckedFormula:
  loc = proof.location
  new_frm = check_formula(proof.proved, env)
  match new_frm:
    case Hole(_, _):
      proved_formula = check_proof(proof.because, env)
      user_error(loc, "\nhave " + proof.label + ':\n\t' + str(proved_formula))
    case _:
      _try_check_proof_of(proof.because, new_frm, env, proof.label)
      body_env = env.declare_local_proof_var(loc, proof.label,
                                             remove_mark(new_frm))
      return check_proof(proof.body, body_env)

def _check_proof_annot(proof: PAnnot, env: Env) -> CheckedFormula:
  loc = proof.location
  new_claim = check_formula(proof.claim, env)
  match new_claim:
    case Hole(_, _):
      proved_formula = check_proof(proof.body, env)
      user_error(loc, '\nconclude ' + str(proved_formula))
    case _:
      _try_check_proof_of(proof.body, new_claim, env)
      return remove_mark(new_claim)

def _check_proof_tuple(proof: PTuple, env: Env) -> CheckedFormula:
  loc = proof.location
  frms = [check_proof(pf, env) for pf in proof.args]
  return And(loc, BoolType(loc), frms)

def _check_proof_imp_intro(proof: ImpIntro, env: Env) -> CheckedFormula:
  loc = proof.location
  if proof.premise is not None:
      new_prem = check_formula(proof.premise, env)
  else:
      new_prem = None
  body_env = env.declare_local_proof_var(loc, proof.label, new_prem)
  conc = check_proof(proof.body, body_env)
  return IfThen(loc, BoolType(loc), new_prem, conc)

def _check_proof_all_intro(proof: AllIntro, env: Env) -> CheckedFormula:
  loc = proof.location
  body_env = env
  x, ty = proof.var
  checked_ty = check_type(ty, env)
  checked_var = (x, checked_ty)
  if isinstance(checked_ty, TypeType):
    body_env = body_env.declare_type(loc, x)
  else:
    body_env = body_env.declare_term_var(loc, x, checked_ty)
  formula = check_proof(proof.body, body_env)
  return All(loc, BoolType(loc), checked_var, proof.pos, formula)

def _infer_type_arg(loc: Meta, allfrm: All, arg: Term, env: Env) -> Type | VarRef | None:
  """The type for the leading `all T:type` of ``allfrm`` that makes the
  term ``arg`` fit the variable after it: `single_member[+1]` for
  `all T:type. all x:T. x ∈ single(x)` is at `Int` (#1459 C10)."""
  inner = allfrm.body
  if allfrm.where is not None or not isinstance(inner, All):
    return None
  tyvar = ResolvedVar(loc, None, allfrm.var[0])
  try:
    arg_ty = type_synth_term(arg, env, None, []).typeof
    matching: dict[str, Type | VarRef | None] = {}
    type_match(loc, [tyvar], inner.var[1], arg_ty, matching)
  except (UserError, MatchFailed):
    return None
  return matching.get(tyvar.get_name())

def _check_proof_all_elim(proof: AllElim, env: Env) -> CheckedFormula:
  loc = proof.location
  allfrm = _as_shape(check_proof(proof.univ, env), All, env)
  if isinstance(allfrm, All) and isinstance(allfrm.var[1], TypeType) \
     and isinstance(proof.arg, Term) \
     and (inferred := _infer_type_arg(loc, allfrm, proof.arg, env)) is not None:
    allfrm = _as_shape(instantiate(loc, allfrm, inferred), All, env)

  match allfrm:
    case All(_, _, var, _, _):
      sub: Substitution = {}
      _, ty = var
      try:
        new_arg = type_check_term(proof.arg, ty.substitute(sub), env, None, [])
        if isinstance(new_arg, TermInst):
            new_arg.inferred = False
      except UserError as e:
        if isinstance(ty, TypeType):
          user_error(loc, f"In instantiation of\n\t{str(proof.univ)} : {str(allfrm)}\n" \
                     + f"expected a type argument, but was given '{proof.arg}'")
        else:
          raise e
      if isinstance(ty, TypeType):
        user_error(loc, 'to instantiate:\n\t' + str(proof.univ)+' : '+str(allfrm) \
                   +'\nwith type arguments, instead write:\n\t' \
                   +str(proof.univ) + '<' + str(proof.arg) + '>\n')
    case _:
      user_error(loc, 'expected all formula to instantiate, not ' + str(allfrm) \
                 + '\n' + style.orange('Givens:') + '\n' + env.proofs_str())
  return _call_funs(instantiate(loc, allfrm, new_arg), [new_arg], env)

def _call_funs(formula: Formula, args: Iterable[Term | Type], env: Env) -> Formula:
  """``formula`` after ``args`` were substituted into it: if one of them
  is a `fun`, its calls are performed, since nobody wrote them. `P(x)`
  with `fun n { 0 ≤ n }` for `P` is `0 ≤ x` (#1458)."""
  if not any(isinstance(arg, Lambda) for arg in args):
    return formula
  with reducing_as_written():
    return formula.reduce(env)

def _check_proof_all_elim_types(proof: AllElimTypes, env: Env) -> CheckedFormula:
  loc = proof.location
  allfrm = _as_shape(check_proof(proof.univ, env), All, env)

  match allfrm:
    case All(_, _, vars, _, _):
      sub = {}
      var, ty = vars
      type_arg = check_type(proof.arg, env)
      if not isinstance(ty, TypeType):
        user_error(loc, 'unexpected term parameter ' + str(var) + ' in type instantiation')
      sub[var] = type_arg
    case _:
      user_error(loc, 'expected all formula to instantiate, not ' + str(allfrm))
  if allfrm.where is not None:
    return instantiate_where(loc, allfrm, type_arg, env, proof.models)
  return instantiate(loc, allfrm, type_arg)

def _check_proof_modus_ponens(proof: ModusPonens, env: Env) -> CheckedFormula:
  loc = proof.location
  ifthen = _as_shape(check_proof(proof.implication, env), (IfThen, All, And), env)
  match ifthen:
    case IfThen(loc2, tyof, prem, conc):
      _try_check_proof_of(proof.arg, prem, env)
      return conc
    case And(loc2, tyof, _):
      vars, imps = collect_all_if_then(loc, ifthen, env)
      arg_frm = check_proof(proof.arg, env)
      rets = []
      for prem, conc in imps:
        try:
          with speculative_probe():
            check_proof_of(proof.arg, prem, env)
          rets.append(conc)
        except UserError:
          pass
      if len(rets) == 1: return rets[0]
      elif len(rets) > 1: return And(loc2, tyof, rets)
      else:
        user_error(loc, "could not prove that " +str(arg_frm) +
                   " implies at least one of\n\t"\
                   + "\n\t".join([str(p) for p, _ in imps])
                   + "\nfor application of \n\t"+str(ifthen)
                   + "\nto \n\t" + str(proof.arg) + ': ' + str(arg_frm))
    case All(loc2, tyof, _, _, _):
      (vars, imps) = collect_all_if_then(loc, ifthen, env)
      rets = []
      reasons = []
      arg_frm = check_proof(proof.arg, env)
      def instantiate_prem(prem: Formula, frm: Formula) -> dict[str, Term]:
        matching: dict[str, Term] = {}
        formula_match(loc, vars, prem, frm, matching, env,
                      numeric_literals=True)
        type_vars = [x for x in vars if isinstance(x.typeof, TypeType)]
        term_vars = [x for x in vars if not isinstance(x.typeof, TypeType)]
        if len(type_vars) > 0:
          var_type = {x.name : x.typeof for x in term_vars}
          formula_matches = [(x,trm) for (x,trm) in matching.items()]
          for (x,trm) in formula_matches:
              if x in var_type.keys():
                new_var_type = var_type[x].substitute(matching)
                type_match(loc, type_vars, new_var_type, trm.typeof, matching)
        for x in vars:
          if x.name not in matching.keys():
            # Bind ``x`` now: the message renders after the loop moves on.
            def msg(x: Term = x) -> str:
              return "could not deduce an instantiation for variable " \
                + str(x) + '\n' \
                + 'for application of\n\t' + str(ifthen) + '\n' \
                + 'to\n\t' + str(proof.arg) + ': ' + str(frm)
            match_failed(loc, msg)
        return matching
      for prem, conc in imps:
        try:
          try:
            matching = instantiate_prem(prem, arg_frm)
          except MatchFailed as e:
            # The argument as written did not fit: try its normal form.
            try:
              matching = instantiate_prem(prem, arg_frm.reduce(env))
            except MatchFailed:
              raise e from None
          rets.append(_call_funs(cast(Formula, conc.substitute(matching)),
                                 matching.values(), env))
        except MatchFailed as e:
          reasons.append(e)
      if len(rets) == 1: return rets[0]
      elif len(rets) > 1: return And(loc2, tyof, rets)
      else:
        def matches(unfold: Callable[[Formula], Formula]) -> bool:
          for prem, _ in imps:
            try:
              instantiate_prem(prem, unfold(arg_frm))
              return True
            except MatchFailed:
              pass
          return False
        user_error(loc, "could not deduce an instantiation for any of the variables "\
              + "for application of \n\t" + str(ifthen) + '\n'\
              + 'to\n\t' + str(proof.arg) + ': ' + str(arg_frm) + '\n'\
              + 'because:\n' + '\n\t'.join([str(e) for e in reasons])
              + _define_hint_if(env, [arg_frm], matches))
    case _:
      user_error(loc, "in 'apply', expected an if-then formula, not " + str(ifthen))

def _check_proof_injective(proof: PInjective, env: Env) -> CheckedFormula:
  loc = proof.location
  check_type(proof.constr, env)
  if not is_constructor(proof.constr.name, env):
    user_error(loc, 'in injective, expected a constructor, not\n\t' + base_name(proof.constr.name)
          + givens_str(env))
  def constructor_equation(frm: Formula) -> bool:
    if not is_equation(frm):
      return False
    return all(isinstance(side, Call) and (name := callable_name(side.rator)) is not None
               and is_constructor(name, env)
               for side in split_equation(loc, frm, env))
  formula = _as_shape(check_proof(proof.body, env), constructor_equation, env)
  (a,b) = split_equation(loc, formula, env)
  match (a,b):
    case (Call(_, _, rator1, args1),
          Call(_, _, rator2, args2)) if len(args1) == len(args2):
      name1 = callable_name(rator1)
      name2 = callable_name(rator2)
      if name1 is None or name2 is None:
        user_error(loc, 'in injective, expected constructor calls, not '
              + str(formula))
      f1 = base_name(name1)
      f2 = base_name(name2)
      if f1 != f2:
        user_error(loc, 'in injective, ' + f1 + ' ≠ ' + f2)
      if str(proof.constr) != f1:
        user_error(loc, 'in injective, ' + str(proof.constr) + ' ≠ ' + f1)
      if not is_constructor(name1, env):
        user_error(loc, 'in injective, ' + name1 + ' not a constructor')
      boolty = BoolType(loc)
      eqs = [mkEqual(loc, arg1, arg2) for (arg1,arg2) in zip(args1, args2)]
      if len(eqs) > 1:
          return And(loc, boolty, eqs)
      elif len(eqs) == 1:
          return eqs[0]
      else:
          return Bool(loc, boolty, True)
    case _:
      user_error(loc, 'in injective, non-applicable formula: ' + str(formula))

def _check_proof_symmetric(proof: PSymmetric, env: Env) -> CheckedFormula:
  loc = proof.location
  return _swap_sides(loc, _as_shape(check_proof(proof.body, env), _is_equation, env), env)

def _swap_sides(loc: Meta, frm: CheckedFormula, env: Env) -> CheckedFormula:
  """``all x. R = L`` from ``all x. L = R``: the quantifiers stay, so
  ``replace symmetric thm`` rewrites any instance (#1198)."""
  frm = reduce_lets(frm, env)
  if isinstance(frm, All):
    return dataclasses.replace(frm, body=_swap_sides(loc, frm.body, env))
  (a,b) = split_equation(loc, frm, env)
  return mkEqual(loc, b, a)

def _same_binder(loc: Meta, frm: Formula, other: Formula, env: Env) -> tuple[Formula, Formula] | None:
  """When ``frm`` and ``other`` both start with ``all`` over the same
  type, their bodies, with ``other``'s variable renamed to ``frm``'s."""
  frm, other = reduce_lets(frm, env), reduce_lets(other, env)
  if not (isinstance(frm, All) and isinstance(other, All) and frm.var[1] == other.var[1]):
    return None
  x, ty = frm.var
  return frm.body, instantiate(loc, other, ResolvedVar(loc, ty, x))

def _unquantified(loc: Meta, eq: Formula, env: Env) -> Formula:
  """``eq``, which transitive needs without leftover quantifiers."""
  eq = reduce_lets(eq, env)
  if isinstance(eq, All):
    user_error(loc, 'in transitive, the equations and the goal must be '
               'quantified over the same variables, but this one has extra:\n\t'
               + str(eq) + '\ninstantiate it, as in thm[x], or quantify the others'
               + givens_str(env))
  return eq

def _check_proof_transitive(proof: PTransitive, env: Env) -> CheckedFormula:
  return _chain(proof.location,
                _as_shape(check_proof(proof.first, env), _is_equation, env),
                _as_shape(check_proof(proof.second, env), _is_equation, env), env)

def _chain(loc: Meta, eq1: Formula, eq2: Formula, env: Env) -> CheckedFormula:
  """``all x. a = c`` from ``all x. a = b`` and ``all y. b = c`` (#1275)."""
  bodies = _same_binder(loc, eq1, eq2, env)
  if bodies is not None:
    return dataclasses.replace(cast(All, reduce_lets(eq1, env)),
                               body=_chain(loc, *bodies, env))
  eq1, eq2 = _unquantified(loc, eq1, env), _unquantified(loc, eq2, env)
  (a,b1) = split_equation(loc, eq1, env)
  (b2,c) = split_equation(loc, eq2, env)
  b1r = b1.reduce(env)
  b2r = b2.reduce(env)
  if b1r != b2r:
    user_error(loc, 'error in transitive,\nyou proved\n\t'
          + str(eq1) + '\nand\n\t' + str(eq2) + '\n' \
          + 'but the middle formulas do not match:\n\t' \
          + str(b1r) + '\n≠\n\t' + str(b2r))
  else:
    return mkEqual(loc, a, c)

_CHECK_PROOF_HANDLERS = {
  PRecall: _check_proof_recall,
  PVar: _check_proof_var,
  ConceptMemberProof: lambda proof, env: concept_member_formula(proof, env),
  PTrue: _check_proof_true,
  PAndElim: _check_proof_and_elim,
  EvaluateFact: _check_proof_evaluate_fact,
  ApplyDefsFact: _check_proof_apply_defs_fact,
  RewriteFact: _check_proof_rewrite_fact,
  SimplifyFact: _check_proof_simplify_fact,
  PHole: _check_proof_hole,
  PSorry: _check_proof_sorry,
  PHelpUse: _check_proof_help_use,
  PTLetNew: _check_proof_tlet_new,
  PModel: _check_proof_model,
  PLet: _check_proof_let,
  PAnnot: _check_proof_annot,
  PTuple: _check_proof_tuple,
  ImpIntro: _check_proof_imp_intro,
  AllIntro: _check_proof_all_intro,
  AllElim: _check_proof_all_elim,
  AllElimTypes: _check_proof_all_elim_types,
  ModusPonens: _check_proof_modus_ponens,
  PInjective: _check_proof_injective,
  PSymmetric: _check_proof_symmetric,
  PTransitive: _check_proof_transitive,
}

def check_proof(proof: Proof, env: Env) -> CheckedFormula:
  try:
    return _check_proof(proof, env)
  except UserError as e:
    tag_doc_entry(e, proof.doc_entry)
    raise

def _check_proof(proof: Proof, env: Env) -> CheckedFormula:
  if get_verbose():
    print('check_proof:')
    print('\t' + str(proof))
  # Record before dispatch so a node whose handler raises is still a step.
  record_step(proof, env)
  if not isinstance(proof, PVar) and (options := _choices(proof, env)) is not None:
    return _check_proof_by_choice(proof, options, env)
  handler = _CHECK_PROOF_HANDLERS.get(type(proof))
  if handler is not None:
    formula = cast(CheckedFormula, handler(proof, env))
    record_step(proof, env, formula=formula)
    return formula
  user_error(proof.location, goal_only_proof_error(proof))

# Tactic-keyword name used for each "goal-only" Proof class. These tactics
# transform the current goal rather than producing a proof of a formula, so
# they can only be checked by `check_proof_of`, not `check_proof`.
GOAL_ONLY_TACTIC_NAME = {
  ApplyDefsGoal: 'expand',
  RewriteGoal: 'replace',
  SimplifyGoal: 'simplify',
  EvaluateGoal: 'evaluate',
  AlgebraGoal: 'algebra',
  Suffices: 'suffices',
  Induction: 'induction',
  RuleInduction: 'induction',
  RuleInversion: 'cases',
  Cases: 'cases',
  SwitchProof: 'switch',
}

def goal_only_proof_error(proof: Proof) -> str:
  """Error message for a proof that can only be used in goal-directed mode.

  Detects common user mistakes (e.g. chaining tactics with `|` as in
  ``replace eq | expand X``) and offers actionable advice instead of the
  internal phrase "need to be in goal-directed mode".
  """
  tactic = GOAL_ONLY_TACTIC_NAME.get(type(proof))
  if tactic is None:
    return 'a proof of a formula is expected here, not the tactic\n\t' \
        + str(proof)
  return '`' + tactic + '` is a goal-directed tactic — it transforms ' \
      + 'the current goal, but it does not by itself produce a proof of a ' \
      + 'formula. It cannot be used here.\n\n' \
      + 'If you wrote something like `replace eq | ' + tactic + ' ...` or ' \
      + '`expand f | ' + tactic + ' ...`, note that `|` separates ' \
      + 'arguments to the leading tactic, not a sequence of tactics. ' \
      + 'To run tactics in sequence, write them as separate proof steps:\n' \
      + '\treplace eq\n' \
      + '\t' + tactic + ' ...'

def get_type_args(ty: Type | VarRef) -> list[Type]:
  if isinstance(ty, VarRef):
    return []
  match ty:
    case TypeInst(_, ty, type_args):
      return cast(list[Type], type_args)
    case _:
      raise InternalError('unhandled case in get_type_args: ' + repr(ty))

label_count = 0

def reset_label() -> None:
    pass

def generate_label() -> str:
    global label_count
    l = 'label_' + str(label_count)
    label_count = label_count + 1
    return l
  
def proof_use_advice(proof: Proof, formula: CheckedFormula, env: Env) -> str:
    prefix = style.dark_green('Advice about using fact:') + '\n' \
        + '\t' + str(formula) + '\n\n'
    match formula:
      case Bool(loc, _, True):
        return prefix + '\tThe "true" fact is useless.\n'
      case Bool(loc, _, False):
        return prefix \
            + '\tUse this "false" fact to implicitly prove anything!\n'
      case And(loc, _, args):
        return prefix \
            + '\tUse this logical-and to implicitly prove any of its parts:\n' \
            + '\n'.join('\t\t' + str(arg) for arg in args)
      case Or(loc, _, args):
        reset_label()
        return prefix \
            + '\tUse this logical-or by proceeding with a "cases" statement:\n'\
            + '\t\tcases ' + str(proof) + '\n' \
            + '\n'.join(['\t\tcase ' + generate_label() + ' : ' + str(arg) \
                         + ' { ? }' for arg in args])
      case IfThen(loc, _, prem, conc):
        return prefix \
            + '\tApply this if-then formula to a proof of its premise:\n' \
            + '\t\t' + str(prem) + '\n' \
            + '\tto obtain a proof of its conclusion:\n' \
            + '\t\t' + str(conc) + '\n' \
            + '\tby using an apply-to statement:\n' \
            + '\t\tapply ' + str(proof) + ' to ?'
      case All(loc, _, var, (s, _), body):
        vars = [var]
        while s != 0:
          match body:
            case All(_, _, var2, (s, _), body):
              vars.append(var2)

        letters = []
        all_new_vars: Substitution = {}
        i = 65
        type_param = False
        for (x,ty) in vars:
          if isinstance(ty, TypeType):
              type_param = True
          letters.append(chr(i))
          all_new_vars[x] = ResolvedVar(loc,ty, chr(i))
          i = i + 1
        plural = 's' if len(vars) > 1 else ''
        pronoun = 'them' if len(vars) > 1 else 'it'
        
        if type_param:
            how = ' between `<` and `>` like so:\n' \
                + '\t\t ' + str(proof) + '<' + ', '.join(letters) + '>' + '\n'
        else:
            how = ' in square-brackets like so:\n' \
                + '\t\t ' + str(proof) + '[' + ', '.join(letters) + ']' + '\n'
        
        return prefix \
            + '\tInstantiate this all formula with your choice' + plural \
            + ' for ' + ', '.join([base_name(x) for (x,ty) in vars]) + '\n' \
            + '\tby writing ' + pronoun + how \
            + '\tto obtain a proof of:\n' \
            + '\t\t' + str(body.substitute(all_new_vars))
      case Some(loc, _, vars, body):
        letters = []
        some_new_vars: Substitution = {}
        i = 65
        for (x,ty) in vars:
            letters.append(chr(i))
            some_new_vars[x] = ResolvedVar(loc,ty, chr(i))
            i = i + 1
        new_body = body.substitute(some_new_vars)
        return prefix \
            + 'To use this "some" formula, proceed with:\n' \
            + '\tobtain ' + ', '.join(letters) + \
            ' where label: ' + str(new_body) + ' from ' + str(proof) +'\n' \
            + 'where ' + ', '.join(letters) \
            + (' are new names of your choice' if len(vars) > 1 \
               else ' is a new name of your choice' ) + ',\n' \
            + 'followed by a proof of the goal.'

      case Call(_, _, rator, [_, _]) if isinstance(rator, VarRef) and rator.get_name() == '=':
        return prefix \
            + '\tYou can use this equality in a replace statement:\n' \
            + '\t\treplace ' + str(proof) + '\n'
      case _:
        return 'Sorry, I have no advice for this kind of formula.'

def make_unique(name: str, env: Env) -> str:
    if name in env:
        return make_unique(name + "'", env)
    else:
        return name

def is_recursive(name: str, typ: Type | VarRef) -> bool:
    match typ:
      case OverloadedVar(_, _, rs):
        return bool(name == rs[0])
      case ResolvedVar(_, _, r):
        return bool(name == r)
      case TypeInst(_, ty, _):
        return is_recursive(name, ty)
      case _:
        return False

def update_all_head(r: Formula) -> Formula:
    match r:
      case All(loc2, tyof, var, (s, e), frm):
        if s == 0:  
          return All(loc2, tyof, var, (s, e-1), frm, where=r.where)
        else:
          return All(loc2, tyof, var, (s, e-1), update_all_head(frm),
                     where=r.where)
      case _:
        return r

def _bijective_view_for_source_type(loc: Meta, ty: Type, env: Env
                                    ) -> ViewMatch | None:
  match = bijective_view_for_source_type(loc, ty, env)
  if match is None:
    return None
  view, source_ty, target_ty, sub = match
  type_args = [cast(Type, sub[name]) for name in view.type_params]
  return view, source_ty, target_ty, type_args

def _view_switch_expected_cases(alts: list[Constructor], env: Env) -> str:
  lines = []
  for alt in alts:
    params = [make_unique(type_first_letter(ty) + str(i + 1), env)
              for i, ty in enumerate(alt.parameters)]
    line = '\tcase ' + base_name(alt.name)
    if params:
      line += '(' + ', '.join(params) + ')'
    line += ' {\n\t  ?\n\t}'
    lines.append(line)
  return '\n'.join(lines)

def view_out_shape(loc: Meta, view: ViewDecl, pattern: Pattern,
                   target_ty: Type, source_ty: Type, type_args: list[Type],
                   env: Env) -> Term:
  """The value of the source type that the view case ``pattern`` stands
  for: `out(C(xs))` with only `out` unfolded. For UInt, `zero` stands for
  `0` and `suc(m)` for `1 + m`. ``env`` declares the pattern's
  variables."""
  checked_pattern = type_check_term(pattern_to_term(pattern), target_ty,
                                    env, None, [])
  out_term = type_check_term(
      view_call(loc, view.out, checked_pattern, type_args),
      source_ty, env, None, [])
  return unfold_view_out(view, out_term, env)

def unfold_view_out(view: ViewDecl, term: Term, env: Env) -> Term:
  """``term`` with only the view's `out` function unfolded."""
  old_reduce_only = get_reduce_only()
  set_reduce_only(old_reduce_only + [ResolvedVar(term.location, None, view.out)])
  try:
    return cast(Term, term.reduce(env))
  finally:
    set_reduce_only(old_reduce_only)

def _custom_induction_proof(
    loc: Meta,
    typ: Type,
    goal: All,
    cases: list[IndCase],
    custom_ind: InductiveInfo,
    args: list[Term],
    env: Env,
    where: str,
    expected_cases: str | None = None,
) -> Proof | None:
  """A proof of ``goal`` (``all x:typ. ...``) by the induction theorem
  ``custom_ind`` applied to ``args``: the theorem, instantiated with a
  predicate read off the goal, applied to the proofs of its premises, one
  per case. Reports a diagnostic and returns None when the goal or the
  cases don't fit the theorem."""
  fun_name = custom_ind["fun"]
  fun_var = ResolvedVar(loc, custom_ind["fun_ty"], fun_name)
  thm = cast(Proof, custom_ind["thm"])
  subst: Substitution = {}

  if custom_ind["tys"]:
    match typ:
      case TypeInst(_, _, type_args):
        assert len(custom_ind["tys"]) == len(type_args) # Enforced by match_induction_fun
        for k, v in zip(custom_ind["tys"], type_args):
          subst[k] = v
          thm = AllElimTypes(loc, thm, v, (0, 1))
      case _:
        internal_error(loc, "expected a TypeInst for generic custom induction")
  thm = AllElim(loc, thm, fun_var, (0, 1))

  # The theorem's other variables: the conclusion's variable, if it is
  # one of them, becomes a fresh variable; `args` are the rest.
  var = custom_ind["var"]
  extra = [(x, ty) for (x, ty) in custom_ind["params"] if x != var]
  if len(args) != len(extra):
    add_diagnostic(loc, 'induction theorem ' + str(custom_ind["thm"]) + ' expects '
          + str(len(extra)) + ' argument' + ('' if len(extra) == 1 else 's')
          + (' (' + ', '.join(base_name(x) + ':' + str(ty) for (x, ty) in extra)
             + ')' if extra else '')
          + ' in brackets, but was given ' + str(len(args)) + givens_str(env))
    return None
  args = list(args)
  fresh_x = generate_proof_name('x')
  for name, ty in custom_ind["params"]:
    ty = ty.substitute(subst)
    arg: Term
    if name == var:
      arg = subst[name] = ResolvedVar(loc, ty, fresh_x)
      env = env.declare_term_var(loc, fresh_x, ty)
    else:
      arg = args.pop(0)
      subst[name] = type_check_term(arg, ty, env, None, [])
    thm = AllElim(loc, thm, arg, (0, 1))

  # The predicate: the goal's body, less the theorem's guard.
  goal_x, goal_ty = goal.var
  body = goal.body if goal.pos[0] == 0 else update_all_head(goal.body)
  guard = custom_ind["guard"]
  if guard is not None:
    goal_guard = guard.substitute(
        subst | {var: ResolvedVar(loc, goal_ty, goal_x)}).reduce(env)
    match body:
      case IfThen(_, _, prem, conc) if prem.reduce(env) == goal_guard:
        body = conc
      case _:
        add_diagnostic(loc, 'induction theorem ' + str(custom_ind["thm"]) + ' proves a formula of the form\n\tall '
              + base_name(goal_x) + ':' + str(goal_ty) + '. if ' + str(goal_guard)
              + ' then ...\nnot\n\t' + str(goal) + givens_str(env))
        return None
  pfun = Lambda(loc, custom_ind["fun_ty"], [goal.var], body)

  conjuncts = [c.substitute(subst) for c in custom_ind["conjuncts"]]
  if len(cases) != len(conjuncts):
    plural = '' if len(conjuncts) == 1 else 's'
    if expected_cases is None:
      expected_cases = custom_induction_expected_cases(conjuncts)
    add_diagnostic(loc, 'expected ' + str(len(conjuncts)) \
          + ' case' + plural + ' ' + where \
          + ' but have ' + str(len(cases)) \
          + '\nExpected cases:\n' + expected_cases \
          + givens_str(env))
    return None

  annots: list[Proof] = [
      PAnnot(loc, conjunct,
             generate_conjunct_body(loc, conjunct, case, {fun_name: pfun}, env))
      for (conjunct, case) in zip(conjuncts, cases)]
  new_pf: Proof = ModusPonens(loc, thm,
                              annots[0] if len(annots) == 1 else PTuple(loc, annots))
  if var in subst:
    conclusion: Formula = Call(loc, BoolType(loc), fun_var, [subst[var]])
    if guard is not None:
      conclusion = IfThen(loc, BoolType(loc), guard.substitute(subst), conclusion)
    new_pf = PAnnot(loc, All(loc, BoolType(loc), (fresh_x, typ), (0, 1), conclusion),
                    AllIntro(loc, (fresh_x, typ), (0, 1), new_pf))
  new_pf = PTLetNew(loc, fun_name, pfun, ApplyDefsFact(loc, [fun_var], new_pf))

  if get_verbose():
    print("Generated custom induction:")
    print(new_pf)
  return new_pf

def _check_induction_via_custom_induction(
    loc: Meta,
    typ: Type,
    formula: All,
    cases: list[IndCase],
    custom_ind: InductiveInfo,
    env: Env,
    expected_cases: str | None = None,
    args: list[Term] = [],
) -> None:
  new_pf = _custom_induction_proof(
      loc, typ, formula, cases, custom_ind, args, env,
      'for custom induction on ' + str(typ) + ',', expected_cases)
  if new_pf is not None:
    _try_check_proof_of(new_pf, formula, env)

def _check_induction_via_view(loc: Meta, typ: Type,
                              formula: All,
                              cases: list[IndCase],
                              view: ViewDecl,
                              source_ty: Type,
                              target_ty: Type,
                              type_args: list[Type],
                              custom_ind: InductiveInfo | None,
                              env: Env) -> None:
  if custom_ind is None:
    add_diagnostic(loc, 'induction on `' + str(typ) + '` via view `'
          + base_name(view.name) + '` needs an induction theorem for `'
          + str(typ) + '` until view induction can prove recursive view '
          + 'cases directly.' + givens_str(env))
    return

  target_union = lookup_union(loc, target_ty, env)
  alts = target_union.alternatives
  if len(cases) != len(alts):
    plural = '' if len(alts) == 1 else 's'
    add_diagnostic(loc, 'expected ' + str(len(alts)) + ' view case'
          + plural + ' for induction on `' + str(typ) + '` via view `'
          + base_name(view.name) + '`, but have ' + str(len(cases))
          + '\nExpected cases:\n' + _view_switch_expected_cases(alts, env)
          + givens_str(env))
    return

  translated_cases = []
  cases_present: dict[str, bool] = {}
  for alt, indcase in zip(alts, cases):
    match indcase.pattern:
      case PatternCons(_, _, _):
        body_env = check_pattern(indcase.pattern, target_ty, env, cases_present)
        if indcase.pattern.constructor.name != alt.name:
          add_diagnostic(indcase.location, "expected a view case for "
                + str(base_name(alt.name)) + " not "
                + str(base_name(indcase.pattern.constructor.name))
                + givens_str(env))
          return
        out_term = view_out_shape(loc, view, indcase.pattern, target_ty,
                                  source_ty, type_args, body_env)
        translated_cases.append(
            IndCase(indcase.location,
                    PatternTerm(indcase.pattern.location, out_term,
                                indcase.pattern.bindings()),
                    indcase.induction_hypotheses,
                    indcase.body))
      case _:
        add_diagnostic(indcase.location, 'expected a constructor pattern for '
              + 'induction on `' + str(typ) + '` via view `'
              + base_name(view.name) + '`'
              + '\nExpected cases:\n' + _view_switch_expected_cases(alts, env)
              + givens_str(env))
        return

  _check_induction_via_custom_induction(
      loc, typ, formula, translated_cases, custom_ind, env,
      expected_cases=_view_switch_expected_cases(alts, env))

def _check_switch_via_view(loc: Meta, new_subject: Term,
                           formula: CheckedFormula,
                           cases: list[SwitchProofCase],
                           ty: Type, view: ViewDecl,
                           target_ty: Type, type_args: list[Type],
                           env: Env) -> None:
  if not isinstance(new_subject, VarRef):
    add_diagnostic(loc, '`switch` on `' + str(ty) + '` through view '
          + '`' + base_name(view.name) + '` with a non-variable subject '
          + 'is not supported. Bind the subject first: `define n = '
          + str(new_subject) + '` and then `switch n`.'
          + givens_str(env))
    return

  target_union = lookup_union(loc, target_ty, env)
  alts = target_union.alternatives
  if len(cases) != len(alts):
    plural = '' if len(alts) == 1 else 's'
    add_diagnostic(loc, 'expected ' + str(len(alts)) + ' view case'
          + plural + ' in switch on `' + str(ty) + '` via view `'
          + base_name(view.name) + '`, but have ' + str(len(cases))
          + '\nExpected cases:\n' + _view_switch_expected_cases(alts, env)
          + givens_str(env))
    return

  bind_eq = _switch_binds_equation(cases, env)
  if bind_eq is None:
    return

  view_value_name = generate_proof_name('v')
  view_value = ResolvedVar(loc, target_ty, view_value_name)
  out_value = view_call(loc, view.out, view_value, type_args)
  view_formula_body = cast(
      CheckedFormula,
      formula.substitute({new_subject.get_name(): out_value}),
  )
  if bind_eq:
    # `assume e` in a case binds `e: n = <out-pattern>` (#1523).
    view_formula_body = IfThen(loc, BoolType(loc),
                               mkEqual(loc, new_subject, out_value),
                               view_formula_body)
  view_formula = All(loc, None, (view_value_name, target_ty), (0, 1),
                     view_formula_body)

  # Each case body sees the goal with the subject replaced by the view
  # out-pattern with `out` unfolded, `1 + m` rather than
  # `uint_unview(suc(m))` for UInt, so that `expand` of a function
  # defined on the view finds its `suc` clause (#1450).
  unfold_out = bind_eq or new_subject.get_name() in formula.free_vars()
  ind_cases = [
      IndCase(scase.location, scase.pattern, [],
              ApplyDefsGoal(scase.location,
                            [ResolvedVar(scase.location, None, view.out)],
                            _switch_case_body(scase, bind_eq))
              if unfold_out else scase.body)
      for scase in cases
  ]
  prove_view_formula = PAnnot(loc, view_formula,
                              Induction(loc, target_ty, ind_cases))
  into_subject = view_call(loc, view.into, new_subject, type_args)
  prove_out_into: Proof = AllElim(loc, prove_view_formula, into_subject, (0, 1))

  inverse: Proof = PVar(loc, cast(str, view.inverse))
  for type_arg in type_args:
    inverse = AllElimTypes(loc, inverse, type_arg, (0, 1))
  inverse_eq = AllElim(loc, inverse, new_subject, (0, 1))
  if bind_eq:
    prove_out_into = ModusPonens(loc, prove_out_into,
                                 PSymmetric(loc, inverse_eq))

  try:
    with speculative_probe():
      check_proof_of(prove_out_into, formula, env)
      return
  except UserError:
    pass

  new_pf = RewriteGoal(loc, [PSymmetric(loc, inverse_eq)], prove_out_into)

  if get_verbose():
    print("Generated view switch:")
    print(new_pf)

  _try_check_proof_of(new_pf, formula, env)

def _check_switch_via_custom_induction(loc: Meta, new_subject: Term,
                                       formula: CheckedFormula,
                                       cases: list[SwitchProofCase],
                                       ty: Type, custom_ind: InductiveInfo,
                                       env: Env) -> None:
  """Discharge ``switch <subject> { ... }`` on a type whose union
  constructors are wrapped by a custom-induction (public) view, by
  reducing it to one application of the custom induction theorem.

  The motive is ``lambda x. formula[subject -> x]``, so each case body
  is checked against the goal with the subject replaced by the case
  pattern (matching the ``switch`` semantics for ``Var`` subjects).
  The induction hypothesis is auto-suppressed (named ``_``); the user
  doesn't write ``assume IH`` and doesn't get an IH in scope. If a case
  writes ``assume e``, the motive is instead
  ``lambda x. if subject = x then formula[subject -> x]``, so ``e`` is
  ``subject = <case pattern>``, and the instance at the subject is
  discharged by reflexivity (#1523). We refuse non-``Var`` subjects on
  this path because the ``formula[subject -> x]`` substitution only
  works reliably when the subject is a variable name."""
  if not isinstance(new_subject, VarRef):
    add_diagnostic(loc, '`switch` on `' + str(ty) + '` with a non-variable'
          + ' subject is not supported (would need a case-analysis lemma'
          + ' to relate the subject to each case pattern). Bind the'
          + ' subject first: `define n = ' + str(new_subject)
          + '` and then `switch n`.'
          + givens_str(env))
    return

  bind_eq = _switch_binds_equation(cases, env)
  if bind_eq is None:
    return

  fresh_x = generate_proof_name('x')
  motive_var = ResolvedVar(loc, ty, fresh_x)
  motive_body = cast(Formula, formula.substitute({new_subject.get_name(): motive_var}))
  if bind_eq:
    motive_body = IfThen(loc, BoolType(loc), mkEqual(loc, new_subject, motive_var),
                         motive_body)
  motive = All(loc, BoolType(loc), (fresh_x, ty), (0, 1), motive_body)
  new_pf = _custom_induction_proof(
      loc, ty, motive,
      [IndCase(scase.location, scase.pattern, [], _switch_case_body(scase, bind_eq))
       for scase in cases],
      custom_ind, [], env, 'in switch on `' + str(ty) + '`,')
  if new_pf is not None:
    pf: Proof = AllElim(loc, new_pf, new_subject, (0, 1))
    if bind_eq:
      pf = ModusPonens(loc, pf, PAnnot(loc, mkEqual(loc, new_subject, new_subject),
                                       PReflexive(loc)))
    _try_check_proof_of(pf, formula, env)

def _switch_binds_equation(cases: list[SwitchProofCase], env: Env) -> bool | None:
  """Whether a `switch` through a view or a custom induction theorem
  binds the case equation: some case writes `assume e` (#1523). None,
  with a diagnostic, if a case has more than one assumption."""
  for scase in cases:
    if len(scase.assumptions) > 1:
      add_diagnostic(scase.location, 'only one assumption is allowed in a switch case'
            + givens_str(env))
      return None
  return any(scase.assumptions for scase in cases)

def _switch_case_body(scase: SwitchProofCase, bind_eq: bool) -> Proof:
  """The body of a case, introducing the equation premise of the
  motive under the case's label (a fresh one if the case has none)."""
  if not bind_eq:
    return scase.body
  label, premise = scase.assumptions[0] if scase.assumptions \
      else (generate_proof_name('_'), None)
  return ImpIntro(scase.location, label, premise, scase.body)

def proof_advice(formula: CheckedFormula, env: Env) -> str:
    prefix = style.dark_green('Advice:') + '\n'

    red_formula = formula.reduce(env)
    if str(formula) != str(red_formula):
        prefix += '\tThis goal simplifies to\n\t\t' + str(red_formula) + '\n' \
            + '\tConsider using\n\t\tsimplify\n\n'
    
    match formula:
      case Bool(loc, _, True):
        return prefix + '\tYou can prove "true" with a period.\n'
      case Bool(loc, _, False):
        return prefix \
            + '\tProve "false" by proving a contradiction:\n' \
            + '\tif you prove both "P" and "not P", \n' \
            + '\tthen "contradict (recall not P), (recall P)" proves "false".\n'
      case And(loc, _, args):
        return prefix \
            + '\tProve this logical-and formula by proving each of its'\
            + ' parts,\n\tshown below, then combine the proofs with commas.\n' \
            + '\n'.join('\t\t' + str(arg) for arg in args)
      case Or(loc, _, args):
        return prefix \
            + '\tProve this logical-or formula by proving one of its parts:\n' \
            + '\n'.join('\t\t' + str(arg) for arg in args)
      case IfThen(loc, _, prem, conc):
        return prefix \
            + '\tProve this if-then formula with:\n' \
            + '\t\tassume label: ' + str(prem) + '\n' \
            + '\tfollowed by a proof of:\n' \
            + '\t\t' + str(conc)
      case All(loc, _, var, (s, _), body):
        pf = "arbitrary "
        cur = formula
        prev_s = s + 1 # This variable stops spillover into other alls

        while isinstance(cur, All) and cur.pos[0] >= 0 and cur.pos[0] < prev_s:
          pf += f"{base_name(cur.var[0])}:{cur.var[1]}{', ' if cur.pos[0] > 0 else ''}"
          if cur.where is not None:
            pf += f" {cur.where}"
          prev_s = cur.pos[0]
          cur = where_body(cur)

        arb_advice = prefix \
            + '\tProve this "all" formula with:\n' \
            + '\t\t' + pf + '\n' \
            + '\tfollowed by a proof of:\n' \
            + '\t\t' + str(cur)

        # NOTE: Maybe we shouldn't give induction advice for non recursively
        # defined unions. However right now we will because I haven't added
        # that check yet. Maybe even suggest a switch instead.
        
        var_x, var_ty = var
        match var_ty:
          # NOTE: These are the types that are handled in get_type_name, and
          # get_def_of_type_var
          case TypeInst() | Var() | OverloadedVar() | ResolvedVar():
            pass
          case _:
            return arb_advice # don't give induction advice for type variables

        # When foralls are generated, the def of type var is not in the environment?
        # Seems to be a problem with extensionality
        # I'm ok for now with just failing the match if this happens
        ty = None
        try:
          ty = env.get_def_of_type_var(get_type_name(var_ty))
        except Exception:
          pass

        match ty:
          case Union(_, name, _, alts):
            has_custom_ind = env.get_inductive(var_ty)

            if ty.visibility == 'opaque':
              binding = env.dict[name]
              if binding.location.filename != env.get_current_module() and not has_custom_ind:
                return arb_advice

            if len(alts) < 2:
              return arb_advice # Can't do induction if there's only one case

            unlisted = None if has_custom_ind \
              else unlisted_part_message([var_ty], env)
            if unlisted is not None:
              return arb_advice + '\n\n\tInduction on ' + str(var_ty) \
                + ' alone does not work here: ' \
                + unlisted.replace('\n', '\n\t')

            ind_advice = '\n\n\tAlternatively, you can try induction with:\n' \
              +  '\t\tinduction ' + str(var_ty) + '\n'

            if has_custom_ind:
              # Do advice based on the theorem
              ind_advice += gen_custom_induction_advice(has_custom_ind["conjuncts"])
            else:
              # Do advice based on the alts of the union
              for alt in alts:
                match alt:
                  case Constructor(loc3, constr_name, param_types):
                    params = [make_unique(type_first_letter(ty)+str(i+1), env)\
                              for i,ty in enumerate(param_types)]
                    ind_advice += '\t\tcase ' + base_name(constr_name)
                    if len(param_types) > 0:
                      ind_advice += '(' + ', '.join(params) + ')'
                    num_recursive = sum([1 if is_recursive(name, ty) else 0 \
                                         for ty in param_types])
                    if num_recursive > 0:
                      rec_params =[(p,ty) for (p,ty) in zip(params,param_types)\
                                   if is_recursive(name, ty)]
                      ind_advice += ' assume '
                      ind_advice += ',\n\t\t\t'.join(['IH' + str(i+1) + ': ' \
                            + str(update_all_head(body.substitute({var_x: ResolvedVar(loc3, param_ty, param)}))) \
                            for i, (param,param_ty) in enumerate(rec_params)])

                    ind_advice += ' {\n\t\t  ?\n\t\t}\n'
                    
            return arb_advice + ind_advice
        
          case _:
            return arb_advice


      case Some(loc, _, vars, body):
        letters = []
        new_vars: Substitution = {}
        i = 65
        for (x,ty) in vars:
            letters.append(chr(i))
            new_vars[x] = ResolvedVar(loc,ty, chr(i))
            i = i + 1
        return prefix \
            + '\tProve this "some" formula with:\n' \
            + '\t\tchoose ' + ', '.join(letters) + '\n' \
            + '\twhere you replace ' + ', '.join(letters) \
            + ' with your choice(s),\n' \
            + '\tthen prove:\n' \
            + '\t\t' + str(body.substitute(new_vars))
      case Call(_, _, rator, [_, _]) if isinstance(rator, VarRef) and rator.get_name() == '=':
        return prefix \
            + '\tTo prove this equality, one of these statements might help:\n'\
            + '\t\texpand\n' \
            + '\t\treplace\n' \
            + '\t\tequations\n'
      case TLet(_, _, var, _, body):
        return proof_advice(body, env)
      case _:
        for (name, b) in env.dict.items():
            if isinstance(b, ProofBinding) and b.local and b.formula == formula:
                msg = '\nYou can conclude the proof with:\n'
                if base_name(name) == '_':
                    msg += '\trecall ' + str(formula)
                else:
                    msg += '\tconclude ' + str(formula) \
                        + ' by ' + base_name(name)                
                return msg

        return ''

def givens_str(env: Env) -> str:
    env_str = env.proofs_str()
    if len(env_str) > 0:
        givens = '\n' + style.orange('Givens:') + '\n' + env_str
    else:
        givens = ''
    return cast(str, givens)

def pred_to_equality(meta: Meta, pred: CheckedFormula) -> CheckedFormula:
    # What `simplify with` rewrites by: an equation as it stands, `not P`
    # as `P = false`, and any other `P` as `P = true`.
    match pred:
      case _ if _is_equation(pred):
          return pred
      case IfThen(_, _, p, Bool(_, _, False)):
          return Call(meta, None, ResolvedVar(meta, None, '='),
                      [p , Bool(meta, None, False)])
      case _:
          return Call(meta, None, ResolvedVar(meta, None, '='),
                      [pred , Bool(meta, None, True)])

def _check_rule_induction(proof: RuleInduction, goal: CheckedFormula, env: Env) -> None:
  """See `_check_rule_inversion`: same shape, applies the
  `<pred>_rule_induction` theorem instead of the inversion theorem."""
  _check_rule_induction_or_inversion(proof, goal, env, is_inversion=False)

def _check_rule_inversion(proof: RuleInversion, goal: CheckedFormula, env: Env) -> None:
  """Desugar `rule inversion <pred> case <r1> { ... } ...` to
     `apply <pred>_rule_inversion[<motive>] to (<case_1>, ..., <case_k>)`.
  Same goal shape as `rule induction`, but each case proves the rule's
  *non*-augmented conjunct (premises in their original form, no
  motive's induction hypothesis paired with recursive premises)."""
  _check_rule_induction_or_inversion(proof, goal, env, is_inversion=True)

def _check_rule_induction_or_inversion(
    proof: RuleInduction | RuleInversion,
    goal: CheckedFormula,
    env: Env,
    is_inversion: bool,
) -> None:
  loc = proof.location
  pred_name_in = proof.hyp_name  # the predicate name after the keyword
  ri_cases = proof.cases
  keyword_phrase = 'rule inversion' if is_inversion else 'rule induction'

  # Strip outer `all` quantifiers and the `if pred(xs) then ...` from
  # the goal.
  binders = []
  rest = goal
  while isinstance(rest, All):
    binders.append(rest.var)
    rest = rest.body
  if not isinstance(rest, IfThen):
    user_error(loc, keyword_phrase + " expects a goal of the form "
          "'all xs. if <pred>(xs) then Q(xs)', got '" + str(goal) + "'")
  pred_call = rest.premise
  q_formula = rest.conclusion
  if not isinstance(pred_call, Call):
    user_error(loc, keyword_phrase + " expects the goal's premise to be a call "
          "to the predicate, got '" + str(pred_call) + "'")

  rator = pred_call.rator
  rator_callable_name = callable_name(rator)
  if rator_callable_name != pred_name_in:
    user_error(loc, keyword_phrase + " over '" + base_name(pred_name_in)
          + "' but the goal's premise is a call to '"
          + str(rator) + "'")
  pred_decl = get_predicate_decl(rator_callable_name)
  if pred_decl is None:
    user_error(loc, keyword_phrase + ": '" + base_name(rator_callable_name)
          + "' is not a predicate or relation declared with the "
          "'predicate' or 'relation' keyword")

  # The args of the goal's `pred(xs)` should be the binders' Vars, in
  # order. They give us the motive parameters.
  args = pred_call.args
  arg_names = []
  for a in args:
    if not isinstance(a, VarRef):
      user_error(loc, keyword_phrase + ": predicate arguments in the goal "
            "must be plain variables (got '" + str(a) + "')")
    arg_names.append(a.get_name())
  if len(set(arg_names)) != len(arg_names):
    user_error(loc, keyword_phrase + ": duplicate predicate argument vars in "
          "the goal (motive inference does not yet handle this)")

  arity = len(args)
  param_types = []
  if isinstance(pred_decl.signature, FunctionType):
    param_types = pred_decl.signature.param_types

  # Match user case names to predicate rule names.
  rule_unique_names = [r.name for r in pred_decl.rules]
  user_cases_by_rule = {}
  for c in ri_cases:
    if c.rule_name not in rule_unique_names:
      base = base_name(c.rule_name)
      user_error(c.location,
            keyword_phrase + ": '" + base
            + "' is not a rule of predicate '"
            + base_name(rator_callable_name) + "'")
    if c.rule_name in user_cases_by_rule:
      user_error(c.location,
            keyword_phrase + ": duplicate case for rule '"
            + base_name(c.rule_name) + "'")
    user_cases_by_rule[c.rule_name] = c
  missing = [base_name(rn) for rn in rule_unique_names
             if rn not in user_cases_by_rule]
  if missing:
    user_error(loc, keyword_phrase + ": missing case"
          + ('s' if len(missing) > 1 else '')
          + " for rule" + ('s' if len(missing) > 1 else '') + ": "
          + ', '.join(missing))

  # Build the motive as a lambda whose binders match the goal's outer
  # `all` binders (renaming if needed for cleanliness). The body is the
  # goal's `Q(xs)` with arg-vars left intact (since they're the lambda's
  # own binders).
  motive = Lambda(loc, None,
                  [(arg_names[i], param_types[i].copy())
                   for i in range(arity)],
                  q_formula.copy())

  thm_name = pred_decl.rule_inversion_name if is_inversion \
             else pred_decl.rule_induction_name
  thm_proof = PVar(loc, thm_name)
  with_motive = AllElim(loc, thm_proof, motive, (0, 1))
  case_proofs = [user_cases_by_rule[rn].body
                 for rn in rule_unique_names]
  if len(case_proofs) == 1:
    rules_proof = case_proofs[0]
  else:
    rules_proof = PTuple(loc, case_proofs)
  desugared = ModusPonens(loc, with_motive, rules_proof)

  _try_check_proof_of(desugared, goal, env)

def _check_proof_of_hole(proof: PHole, formula: CheckedFormula, env: Env) -> None:
  loc = proof.location
  new_formula = check_formula(remove_mark(formula), env)
  # Uncommented by i ran into a proof where I had to prove
  # (A = A or A = B) which should have just reduced to A = A
  # but it didn't.
  # new_formula = new_formula.reduce(env)
  target = get_target_hole_location()
  if target is not None and (loc.line, loc.column) != target:
    return
  with distinct_operations([new_formula, *(b.formula for (_, b) in env.shown_proofs())]):
    advice = proof_advice(new_formula, env)
    givens = givens_str(env)
    goal = str(new_formula)
  if not givens:
    advice = advice.rstrip('\n')
  add_incomplete(loc, style.bold_red('incomplete proof') + '\n' \
                   + style.orange('Goal:') + '\n\t' + goal + '\n'\
                   + advice \
                   + givens,
                   formula=new_formula, env=env)

def _check_proof_of_sorry(proof: PSorry, formula: CheckedFormula, env: Env) -> None:
  warning(proof.location, 'unfinished proof')

def _check_proof_of_reflexive(proof: PReflexive, formula: CheckedFormula, env: Env) -> None:
  match formula:
    case Call(_, _, rator, [lhs, rhs]) if isinstance(rator, VarRef) and rator.get_name() == '=':
      lhsNF = lhs.reduce(env)
      rhsNF = rhs.reduce(env)
      if lhsNF != rhsNF:
        (small_lhs, small_rhs) = isolate_difference(lhsNF, rhsNF)
        msg = 'error in proof by reflexive:\n'
        if small_lhs == lhsNF:
          msg = msg + str(lhsNF) + ' ≠ ' + str(rhsNF)
        else:
          msg = msg + str(small_lhs) + ' ≠ ' + str(small_rhs) + '\n' \
            + 'therefore\n' + str(lhsNF) + ' ≠ ' + str(rhsNF)
        user_error(proof.location, msg + '\n' + givens_str(env))
    case _:
      add_diagnostic(proof.location,
                     'reflexive proves an equality, not\n\t' \
                     + str(formula) \
                     + givens_str(env))

def _check_proof_of_symmetric(proof: PSymmetric, formula: CheckedFormula, env: Env) -> None:
  _try_check_proof_of(proof.body, _swap_sides(
      proof.location, _as_shape(formula, _is_equation, env), env), env)

def _check_proof_of_transitive(proof: PTransitive, formula: CheckedFormula, env: Env) -> None:
  loc = proof.location
  formula = _as_shape(formula, _is_equation, env)
  eq1 = _as_shape(check_proof(proof.first, env), _is_equation, env)
  # Line the goal's quantifiers up with the first equation's (#1275).
  goal, binders = formula, []
  while (bodies := _same_binder(loc, goal, eq1, env)) is not None:
    binders.append(cast(All, reduce_lets(goal, env)))
    goal, eq1 = bodies
  (a1,c) = split_equation(loc, _unquantified(loc, goal, env), env)
  (a2,b) = split_equation(loc, _unquantified(loc, eq1, env), env)

  second: Formula = mkEqual(loc, b, c)
  for binder in reversed(binders):
    second = dataclasses.replace(binder, body=second)
  _try_check_proof_of(proof.second, second, env)

  a1r = a1.reduce(env)
  a2r = a2.reduce(env)
  if remove_mark(a1r) != remove_mark(a2r):
    add_diagnostic(loc, 'for transitive, from proofs of\n'
          + '\t' + str(eq1) + '\n'
          + 'and\n'
          + '\t' + str(b) + ' = ' + str(c) + '\n'
          + 'the transitive rule concludes\n\t' + str(a2) + ' = ' + str(c) + '\n'
          + 'but that does not match the goal\n\t' + str(formula) + '\n'
          + givens_str(env))

def _check_proof_of_extensionality(proof: PExtensionality, formula: CheckedFormula, env: Env) -> None:
  loc = proof.location
  (lhs,rhs) = split_equation(loc, _as_shape(formula, is_equation, env), env)
  match lhs.typeof:
    case FunctionType(_, [], typs, _):
      names = [generate_proof_name('x') for ty in typs]
      args = [ResolvedVar(loc, None, x) for x in names]
      call_lhs = Call(loc, None, lhs, args)
      call_rhs = Call(loc, None, rhs, args)
      formula = mkEqual(loc, call_lhs, call_rhs)
      for i, v in enumerate(reversed(list(zip(names, typs)))):
        formula = All(loc, None, v, (i, len(names)), formula)
      _try_check_proof_of(proof.body, formula, env)
    case FunctionType(_, ty_params, _, _):
      add_diagnostic(loc, 'extensionality expects function without any type parameters, not ' + str(len(ty_params))
            + givens_str(env))
    case _:
      add_diagnostic(loc, 'extensionality expects a function, not ' + str(lhs.typeof)
            + givens_str(env))

def _check_proof_of_evaluate_goal(proof: EvaluateGoal, formula: CheckedFormula, env: Env) -> None:
  loc = proof.location
  set_reduce_all(True)
  set_dont_reduce_opaque(True)
  red_formula = remove_mark(formula).reduce(env)
  set_reduce_all(False)
  set_dont_reduce_opaque(False)
  if red_formula != Bool(loc, None, True):
    add_diagnostic(loc, 'the goal did not evaluate to `true`, but instead:\n\t' \
          + str(red_formula)
          + givens_str(env))

def _missing_period_after_tactic(tactic_loc: Meta, body: Proof,
                                 residual: CheckedFormula,
                                 tactic: str, env: Env) -> bool:
  # When a tactic-style goal (`replace` / `expand` / `simplify`) has a
  # `PHole` body and the residual reduces to `true`, the user is one
  # period away from a valid proof. The generic `PHole` diagnostic
  # reports `Goal: true` with the equally generic advice "prove `true`
  # with a period," which is correct but doesn't point at the tactic
  # that produced the tautology -- in an `equations` chain especially,
  # the body location reads as the next step's boundary and the user
  # has to figure out which step is missing the period. Emit a
  # targeted hint anchored at the tactic itself and return `True` so
  # the caller skips the generic path.
  if not isinstance(body, PHole):
    return False
  reduced = remove_mark(residual).reduce(env)
  if not (isinstance(reduced, Bool) and reduced.value is True):
    return False
  add_incomplete(tactic_loc,
    style.bold_red('incomplete proof') + '\n'
    + 'the `' + tactic + '` already reduced the goal to `true`.\n'
    + style.dark_green('Advice:') + '\n'
    + '\tAdd a trailing `.` after `' + tactic
    + '` (e.g. `by ' + tactic + ' ... .`) to close this step.\n'
    + givens_str(env),
    formula=reduced, env=env)
  return True

def _check_proof_of_rewrite_goal(proof: RewriteGoal, formula: CheckedFormula, env: Env) -> None:
  loc = proof.location
  equation_proofs = _resolve_rewrite_overloads(loc, proof.equations, formula, env)
  equations = [check_proof(p, env) for p in equation_proofs]
  new_formula = apply_rewrites(loc, formula, equations, env, sources=equation_proofs)
  record_step(proof, env, formula=new_formula)
  if _missing_period_after_tactic(loc, proof.body, new_formula, 'replace', env):
    return
  _try_check_proof_of(proof.body, new_formula, env)

def _check_proof_of_simplify_goal(proof: SimplifyGoal, formula: CheckedFormula, env: Env) -> None:
  loc = proof.location
  preds = [check_proof(p, env) for p in proof.givens]
  equations = [pred_to_equality(loc, p.reduce(env)) for p in preds]
  new_formula = apply_rewrites(loc, formula, equations, env,
                               sources=proof.givens, simplify=True)
  new_formula = new_formula.reduce(env)
  record_step(proof, env, formula=new_formula)
  if _missing_period_after_tactic(loc, proof.body, new_formula, 'simplify', env):
    return
  _try_check_proof_of(proof.body, new_formula, env)

def _check_proof_of_apply_defs_goal(proof: ApplyDefsGoal, formula: CheckedFormula, env: Env) -> None:
  loc = proof.location
  new_formula = expand_definitions(loc, formula, proof.definitions, env)
  record_step(proof, env, formula=new_formula)
  if _missing_period_after_tactic(loc, proof.body, new_formula, 'expand', env):
    return
  sink = get_active_sink()
  before_len = len(sink.errors) if sink is not None else 0
  try:
    _try_check_proof_of(proof.body, new_formula, env)
  except UserError as e:
    hint = expand_residual_hint(new_formula.reduce(env), proof.definitions, env,
                                original=formula)
    if hint:
      raise wrap_user_error(e, hint) from e
    raise
  # Sink path: _try_check_proof_of swallows the exception into the sink
  # and returns normally, so the except clause above never fires. Walk
  # any entries it added during this call and attach the same hint so
  # collect_errors mode (MCP / LSP) sees the helpful tail the CLI gets.
  if sink is not None and len(sink.errors) > before_len:
    hint = expand_residual_hint(new_formula.reduce(env), proof.definitions, env,
                                original=formula)
    if hint:
      for i in range(before_len, len(sink.errors)):
        entry = sink.errors[i]
        if isinstance(entry, UserError):
          sink.errors[i] = wrap_user_error(entry, hint)

def _check_proof_of_all_intro(proof: AllIntro, formula: CheckedFormula, env: Env) -> None:
  loc = proof.location
  var = proof.var
  body = proof.body
  x, ty = var
  checked_ty = check_type(ty, env)

  formula = _as_shape(formula, All, env)

  match formula:
    case All(_, _, var2, (s, _), formula2):
      _, ty2 = var2
      if checked_ty != ty2:
        add_diagnostic(loc, "arbitrary expects " + base_name(x)
              + " to have type\n\t" + str(ty2)
              + "\nbut got type\n\t" + str(ty))
        return
      if (formula.where is None) != (proof.where is None):
        add_diagnostic(loc, "arbitrary " + base_name(x)
              + (" needs the where clause\n\t" + str(formula.where)
                 if formula.where is not None
                 else " has a where clause, but the goal has none:\n\t"
                      + str(formula)))
        return
      if formula.where is not None and proof.where is not None:
        frm2, body_env = intro_where(loc, formula, x, proof.where, env)
        _try_check_proof_of(body, frm2, body_env)
        return
      sub = {}
      sub[ var2[0] ] = OverloadedVar(loc, checked_ty, [ var[0] ])

      frm2 = formula2.substitute(sub)

      if s != 0:
        frm2 = update_all_head(frm2)

      body_env = env.declare_term_vars(loc, [(x, checked_ty)])
      _try_check_proof_of(body, frm2, body_env)
    case _:
      add_diagnostic(loc, 'arbitrary is proof of an all formula, not\n' \
            + str(formula)
            + givens_str(env))

def _check_proof_of_some_intro(proof: SomeIntro, formula: CheckedFormula, env: Env) -> None:
  loc = proof.location
  # room for improvement, if var has type annotation, could type_check the witness
  witnesses = [type_synth_term(trm, env, None, []) for trm in proof.witnesses]

  formula = _as_shape(formula, Some, env)

  match formula:
    case Some(_, _, vars, formula2):
      sub = {var[0]: trm for (var,trm) in zip(vars, witnesses) }
      body_frm = formula2.substitute(sub)
      _try_check_proof_of(proof.body, body_frm, env)
    case _:
      add_diagnostic(loc, "choose expects the goal to start with 'some', not " + str(formula)
            + givens_str(env))

def _check_proof_of_some_elim(proof: SomeElim, formula: CheckedFormula, env: Env) -> None:
  loc = proof.location
  someFormula = _as_shape(check_proof(proof.some, env), Some, env)

  match someFormula:
    case Some(loc2, _, vars, formula2):
      sub = {var[0]: ResolvedVar(loc2, None, x) for (var,x) in zip(vars,proof.witnesses)}
      witnessFormula = formula2.substitute(sub)

      witnesses_types = [(x,var[1]) for (var,x) in zip(vars,proof.witnesses)]
      body_env = env.declare_term_vars(loc, witnesses_types)
      if proof.prop:
        prop = check_formula(proof.prop, body_env)
        _check_implies(env, loc, witnessFormula.reduce(env), prop.reduce(body_env))
      else:
        prop = witnessFormula
      body_env = body_env.declare_local_proof_var(loc, proof.label, prop)
      _try_check_proof_of(proof.body, formula, body_env)
    case _:
      add_diagnostic(loc, "obtain expects 'from' to be a proof of a 'some' formula, not " + str(someFormula)
            + givens_str(env))

def _check_proof_of_imp_intro(proof: ImpIntro, formula: CheckedFormula, env: Env) -> None:
  loc = proof.location
  formula = _as_shape(formula, IfThen, env)

  if proof.premise is None:
    match formula:
      case IfThen(_, _, prem, conc):
        body_env = env.declare_local_proof_var(loc, proof.label, prem)
        _try_check_proof_of(proof.body, conc, body_env)
      case _:
        add_diagnostic(proof.location, 'expected proof of ' + str(formula) + \
              '\n\tnot a proof of if-then: ' + str(proof)
              + givens_str(env))
    return

  new_prem1 = check_formula(proof.premise, env)
  match formula:
    case IfThen(_, _, prem2, conc):
      prem1_red = new_prem1.reduce(env)
      prem2_red = prem2.reduce(env)
      if prem1_red != prem2_red:
        (small1, small2) = isolate_difference(prem1_red, prem2_red)
        msg = str(prem1_red) + ' ≠ ' + str(prem2_red) + '\n' \
            + 'because\n' + str(small1) + ' ≠ ' + str(small2)
        add_diagnostic(loc, 'mismatch in premise:\n' + msg
            + givens_str(env))
      body_env = env.declare_local_proof_var(loc, proof.label, new_prem1)
      _try_check_proof_of(proof.body, conc, body_env)
    case _:
      add_diagnostic(proof.location, 'the assume statement is for if-then formula, not ' + str(formula)
            + givens_str(env))

def _check_proof_of_imp_intro_and(proof: ImpIntroAnd, formula: CheckedFormula, env: Env) -> None:
  loc = proof.location
  frms = [frm for (_, frm) in proof.assumptions]
  defs = {d.get_name(): env.get_value_of_term_var(d)
          for d in proof.definitions if isinstance(d, ResolvedVar)}
  match formula:
    case IfThen(_, _, prem, conc) \
         if And(loc, BoolType(loc), frms).reduce(env) \
            == prem.substitute(defs).reduce(env):
      body_env = env
      for (label, frm) in proof.assumptions:
        body_env = body_env.declare_local_proof_var(loc, label, frm)
      _try_check_proof_of(proof.body, conc, body_env)
    case _:
      add_diagnostic(loc, 'expected a proof of\n\t' + str(formula)
            + '\nwhich the assumptions\n\t' + ', '.join(str(frm) for frm in frms)
            + '\ndo not fit' + givens_str(env))

def _check_implies(env: Env, loc: Meta, frm1: Formula, frm2: Formula) -> None:
  """``check_implies``, with ``_define_hint`` added to its error."""
  try:
    check_implies(loc, frm1, frm2)
  except UserError as e:
    if not (hint := _define_hint(env, loc, frm1, frm2)):
      raise
    raise wrap_user_error(e, hint) from None

def _define_hint(env: Env, loc: Meta, frm1: Formula, frm2: Formula) -> str:
  """If ``frm1`` fails to prove ``frm2`` only because one of them says
  `k` where the other says the term `t` of a `define k = t` in the proof
  (#1380), a hint to write `k` or to `expand` it. Definitions are not
  unfolded automatically: this only explains the error."""
  def holds(unfold: Callable[[Formula], Formula]) -> bool:
    try:
      check_implies(loc, unfold(frm1), unfold(frm2))
      return True
    except UserError:
      return False
  return _define_hint_if(env, [frm1, frm2], holds)

def _define_hint_if(env: Env, frms: list[Formula],
                    holds: Callable[[Callable[[Formula], Formula]], bool]) -> str:
  """The hint for the proof's definitions that ``frms`` mention, directly
  or through another definition, if ``holds`` with them unfolded."""
  defs = {k: b.defn for (k, b) in env.dict.items()
          if isinstance(b, TermBinding) and b.local and isinstance(b.defn, Term)}
  def mentions(t: Term, k: str) -> bool:
    return bool(t.substitute({k: defs[k]}) != t)
  used = {k for k in defs if any(mentions(f, k) for f in frms)}
  for _ in defs:
    used |= {k for k in defs if any(mentions(defs[u], k) for u in used)}
  def unfold(frm: Formula) -> Formula:
    for _ in defs:
      frm = cast(Formula, frm.substitute(defs))
    return frm.reduce(env)
  if not used or not holds(unfold):
    return ''
  return ''.join(_define_note(base_name(k), defs[k]) for k in defs if k in used)

def _define_note(k: str, t: Term) -> str:
  t_ = str(t)
  return ('\n`' + k + '` stands for `' + t_ + '`, by `define ' + k
          + '` in this proof. The define replaced `' + t_ + '` with `' + k
          + '` in the goal and the givens, and Deduce does not unfold `' + k
          + '` automatically. Ways to make them match:'
          + '\n\t* In formulas written after the define, write `' + k
          + '` instead of `' + t_ + '`.'
          + '\n\t* Unfold `' + k + '` in the goal with `expand ' + k
          + '`, or in a given `g` with `expand ' + k + ' in g`.'
          + '\n\t* Fold `' + t_ + '` into `' + k + '` with the equation'
          + '\n\t\thave ' + k + '_def: ' + k + ' = ' + t_ + ' by expand ' + k + '.'
          + '\n\t  and then `replace symmetric ' + k + '_def` in the goal,'
          + ' or `replace symmetric ' + k + '_def in g` in a given `g`.')

def _check_proof_of_tlet_new(proof: PTLetNew, formula: CheckedFormula, env: Env) -> None:
  loc = proof.location
  new_rhs = type_synth_term(proof.rhs, env, None, [])
  body_env = env.define_term_var(loc, proof.var, new_rhs.typeof, new_rhs,
                                 local=True)
  equation = mkEqual(loc, new_rhs, ResolvedVar(loc, None, proof.var))
  # Fold the definition into the goal and the givens as written (#1458).
  def fold(frm: Formula) -> Formula:
    with reducing_as_written():
      return rewrite(loc, frm, equation, env)
  # Only the local givens: the theorems in scope can't mention the
  # proof's variables.
  new_body_env = Env({k: dataclasses.replace(b, formula=fold(b.formula))
                      if isinstance(b, ProofBinding) and b.local else b
                      for (k,b) in body_env.dict.items()})
  _try_check_proof_of(proof.body, fold(formula), new_body_env)

def _check_proof_of_model(proof: PModel, formula: CheckedFormula, env: Env) -> None:
  _try_check_proof_of(proof.body, formula, _local_model_env(proof, env))

def _check_proof_of_let(proof: PLet, formula: CheckedFormula, env: Env) -> None:
  loc = proof.location
  new_frm = check_formula(proof.proved, env)
  match new_frm:
    case Hole(_, _):
      proved_formula = check_proof(proof.because, env)
      warning(loc, "\nhave " + base_name(proof.label) + ':\n\t' + str(proved_formula))
    case _:
      _try_check_proof_of(proof.because, new_frm, env, proof.label)
      proved_formula = remove_mark(new_frm)
  record_step(proof, env, formula=proved_formula)
  body_env = env.declare_local_proof_var(loc, proof.label, proved_formula)
  if proof.concludes():
    with goal_errors('row ' + base_name(proof.label) + ': ' + str(proved_formula), formula):
      check_proof_of(proof.body, formula, body_env)
  else:
    _try_check_proof_of(proof.body, formula, body_env)

def _check_proof_of_annot(proof: PAnnot, formula: CheckedFormula, env: Env) -> None:
  loc = proof.location
  new_claim = check_formula(proof.claim, env)
  match new_claim:
    case Hole(_, _):
      _try_check_proof_of(proof.body, formula, env)
      add_diagnostic(loc, '\nneed to show:\n\t' + str(formula)
            + givens_str(env))
    case _:
      record_step(proof, env, formula=new_claim)
      claim_red = new_claim.reduce(env)
      formula_red = formula.reduce(env)
      with goal_errors('Prove: ' + str(new_claim), formula) if proof.header \
           else nullcontext():
        _check_implies(env, loc, remove_mark(claim_red).reduce(env),
                       remove_mark(formula_red).reduce(env))
      _try_check_proof_of(proof.body, new_claim, env)

def _check_proof_of_tuple(proof: PTuple, formula: CheckedFormula, env: Env) -> None:
  loc = proof.location
  try:
    with speculative_probe():
      # One proof per part of the goal as written, or of the goal
      # without the parentheses around nested `and`s, or of its normal form.
      red_formula = _as_shape(formula, And, env)
      frms = red_formula.args if isinstance(red_formula, And) else []
      if len(frms) != len(proof.args) and isinstance(red_formula, And):
        frms = _flat(red_formula)
      if len(frms) != len(proof.args):
        red_formula = formula.reduce(env)
      match red_formula:
        case And(_, _, args):
          if len(frms) != len(proof.args):
            frms = args
          for (frm,pf) in zip(frms, proof.args):
            check_proof_of(pf, frm, env)
          if len(proof.args) < len(frms):
            incomplete_error(loc, 'expected ' + str(len(frms)) + ' proofs but only got '\
                             + str(len(proof.args)))
        case _:
          user_error(loc, 'comma proves logical-and, not ' + str(red_formula))
  except IncompleteProof as ex:
    raise ex
  except UserError as ex1:
    try:
      with speculative_probe():
        form = check_proof(proof, env)
        form_red = form.reduce(env)
        formula_red = formula.reduce(env)
        _check_implies(env, proof.location, form_red, remove_mark(formula_red))
    except UserError as ex2:
      add_diagnostic(loc, 'failed to prove: ' + str(formula) + '\n' \
            + '\tfirst tried each subproof in goal-directed mode, but:\n' \
            + str(ex1) + '\n' \
            + '\tthen tried synthesis mode, but:\n'\
            + str(ex2)
            + givens_str(env))

def _cover(alts: list[Formula], cases: list[tuple[str, Formula | None, Proof]],
           env: Env) -> list[Formula] | str:
  """The formula that each case of a `cases` assumes, if the cases cover
  the alternatives ``alts`` in order (#1458): a case without a formula
  covers one alternative, and a case with a formula covers the run of
  alternatives whose `or` equals its formula up to normalization. The
  case is given its formula as the student wrote it. If the cases do not
  cover ``alts``, the reason."""
  assumed: list[Formula] = []
  i = 0
  for (label, stated, _) in cases:
    if i == len(alts):
      return 'there are ' + str(len(cases)) + ' cases, but only ' \
          + str(len(alts)) + ' alternatives'
    if stated is None:
      assumed.append(alts[i])
      i += 1
      continue
    want = stated.reduce(env)
    for j in range(i + 1, len(alts) + 1):
      run = alts[i] if j == i + 1 else Or(stated.location, stated.typeof, alts[i:j])
      if run.reduce(env) == want:
        break
    else:
      return 'case ' + str(base_name(label)) + ': ' + str(stated) \
          + '\ndoes not match the alternative\n\t' + str(alts[i]) \
          + ('\nor the `or` of it and the alternatives after it'
             if i + 1 < len(alts) else '')
    assumed.append(stated)
    i = j
  if i < len(alts):
    return 'there is no case for\n' + '\n'.join('\t' + str(a) for a in alts[i:]) \
        + '\nA case covers one alternative, unless its formula is the `or`' \
        + ' of several in a row, as in\n\tcase label: P or Q { ... }'
  return assumed

def _check_proof_of_cases(proof: Cases, formula: CheckedFormula, env: Env) -> None:
  loc = proof.location
  sub_frm = check_proof(proof.subject, env)
  sub_red = _as_shape(sub_frm, Or, env)
  if not isinstance(sub_red, Or):
    add_diagnostic(proof.location, "expected 'or', not " + str(sub_red)
          + givens_str(env))
    return
  cases = [(label, check_formula(frm, env) if frm else None, body)
           for (label, frm, body) in proof.cases]
  # The alternatives as written, then without the parentheses around
  # nested `or`s, then of the normal form: the first that the cases cover.
  layouts = [sub_red.args, _flat(sub_red)]
  normal = sub_red.reduce(env)
  if isinstance(normal, Or):
    layouts.append(normal.args)
  covers = [_cover(alts, cases, env) for alts in layouts]
  assumed = next((c for c in covers if not isinstance(c, str)), None)
  if assumed is None:
    # Explain against the layout with as many alternatives as cases, if any.
    k = next((k for k, alts in enumerate(layouts) if len(alts) == len(cases)),
             0 if len(cases) <= len(layouts[0]) else 1)
    msg = 'the cases do not cover the alternatives of\n\t' + str(sub_frm) \
        + '\nwhich are\n' + '\n'.join('\t' + str(a) for a in layouts[k]) \
        + '\n' + cast(str, covers[k])
    add_diagnostic(loc, msg + givens_str(env))
    return
  for ((label, _, body), frm) in zip(cases, assumed):
    body_env = env.declare_local_proof_var(loc, label, frm)
    _try_check_proof_of(body, formula, body_env)

def _check_proof_of_algebra(proof: AlgebraGoal, formula: CheckedFormula, env: Env) -> None:
  from checker_algebra import check_algebra
  try:
    with speculative_probe():
      check_algebra(proof, formula, env, check_proof)
  except UserError as written_error:
    # The goal as written did not fit: try its normal form.
    try:
      with speculative_probe():
        check_algebra(proof, formula.reduce(env), env, check_proof)
    except UserError:
      raise written_error from None

def _check_proof_of_suffices(proof: Suffices, formula: CheckedFormula, env: Env) -> None:
  loc = proof.location
  claim = proof.claim
  reason = proof.reason
  rest = proof.body
  evaluate = False

  match reason:
    case EvaluateGoal(_):
       evaluate = True

  if evaluate:
    new_claim = type_check_term(claim, BoolType(loc), env, None, [])
    set_reduce_all(True)
    set_dont_reduce_opaque(True)
    new_formula = formula.reduce(env)
    red_claim = new_claim.reduce(env)
    set_reduce_all(False)
    set_dont_reduce_opaque(False)

    match red_claim:
      case Omitted(_, _):
        _try_check_proof_of(rest, new_formula, env)
      case Hole(loc2, _):
        newer_formula = check_formula(new_formula, env)
        warning(loc, '\nsuffices to prove:\n\t' + str(newer_formula))
        check_proof_of(rest, newer_formula, env)
      case _:
        try:
          _check_implies(env, loc, red_claim, new_formula)
        except UserError as e:
          raise wrap_user_error(e, '\n' + style.orange('Givens:') + '\n' + env.proofs_str()) from e
        _try_check_proof_of(rest, new_claim, env)
    return

  new_claim = type_check_term(claim, BoolType(loc), env, None, [])
  claim_red = new_claim.reduce(env)

  match claim_red:
    case Hole(loc2, _):
      proved_formula = check_proof(reason, env)
      match proved_formula:
        case IfThen(_, _, prem, conc):
          _check_implies(env, loc, conc, formula)
          warning(loc2, '\nsuffices to prove:\n\t' + str(prem))
          _try_check_proof_of(rest, prem, env)
        case _:
          add_diagnostic(loc, 'expected a proof of an "if"-"then" formula, not ' + str(proved_formula)
                + givens_str(env))
    case Omitted(_, _):
      proved_formula = check_proof(reason, env)
      match proved_formula:
        case IfThen(_, _, prem, conc):
          _check_implies(env, loc, conc, formula)
          _try_check_proof_of(rest, prem, env)
        case _:
          add_diagnostic(loc, 'expected a proof of an "if"-"then" formula, not ' + str(proved_formula)
                + givens_str(env))
    case _:
      imp = IfThen(loc, BoolType(loc), new_claim, formula)
      _try_check_proof_of(reason, imp, env)
      _try_check_proof_of(rest, new_claim, env)

def _check_proof_of_induction(proof: Induction, formula: CheckedFormula, env: Env) -> None:
  loc = proof.location
  typ = check_type(proof.typ, env)
  cases = proof.cases
  if proof.joint:
    _check_joint_induction(loc, [typ] + [check_type(t, env) for t in proof.joint],
                           formula, cases, env)
    return

  formula = _as_shape(formula, All, env)
  match formula:
    case All(_, _, (_,ty), _, _):
      if typ != ty:
        add_diagnostic(loc, "type of induction: " + str(typ) \
              + "\ndoes not match the all-formula's type: " + str(ty)
              + givens_str(env))
    case _:
      add_diagnostic(loc, 'induction expected an all-formula, not ' + str(formula)
            + givens_str(env))

  if proof.thm is not None:
    thm = proof.thm
    args: list[Term] = []
    while isinstance(thm, AllElim):
      args.insert(0, thm.arg)
      thm = thm.univ
    if not isinstance(thm, PVar):
      add_diagnostic(loc, 'expected the name of an induction theorem after `by`, '
            + 'perhaps with arguments in brackets, not ' + str(proof.thm)
            + givens_str(env))
      return
    if not isinstance(formula, All):
      return
    named_ind = match_induction(loc, env.get_formula_of_proof_var(thm),
                                cast(Type, get_type_name(typ)))
    named_ind["thm"] = thm
    _check_induction_via_custom_induction(loc, typ, formula, cases, named_ind,
                                          env, args=args)
    return

  custom_ind = env.get_inductive(typ)

  view_match = _bijective_view_for_source_type(loc, typ, env)
  if view_match is not None:
    view, source_ty, view_target_ty, view_type_args = view_match
    view_alts = lookup_union(loc, view_target_ty, env).alternatives
    if any(switch_pattern_could_match_alts(c.pattern, view_alts)
           for c in cases):
      _check_induction_via_view(loc, typ, cast(All, formula), cases, view,
                                source_ty, view_target_ty, view_type_args,
                                custom_ind, env)
      return

  if custom_ind:
    if get_verbose():
      print(f"Using custom induction for type {typ}")
    _check_induction_via_custom_induction(loc, typ, cast(All, formula),
                                          cases, custom_ind, env)
  else:
    match env.get_def_of_type_var(get_type_name(typ)):
      case Union(_, name, typarams, alts):
        unlisted = unlisted_part_message([typ], env)
        if unlisted is not None:
          add_diagnostic(loc, unlisted + givens_str(env))
          return
        if len(cases) != len(alts):
          add_diagnostic(loc, 'expected ' + str(len(alts)) + ' cases for induction' \
                + ', but only have ' + str(len(cases))
                + givens_str(env))
        cases_present: dict[str, bool] = {}
        for (constr,indcase) in zip(alts, cases):
          _check_induction_case(
            loc, typ, typarams, constr, indcase, cast(All, formula),
            lambda declared, _: formula if is_recursive(name, declared) else None,
            cases_present, env)
      case blah:
        add_diagnostic(loc, "induction expected name of union, not " + str(typ)
              + '\nwhich resolves to\n' + str(blah) + '\nin ' + str(env))

def _check_induction_case(
    loc: Meta, typ: Type, typarams: list[str], constr: Constructor,
    indcase: IndCase, formula: All,
    goal_of_field: Callable[[Type, Type], Formula | None],
    cases_present: dict[str, bool], env: Env) -> None:
  """Check the case `indcase` for the constructor `constr` of the union
  type `typ` in an induction that proves `formula` for `typ`.
  `goal_of_field(declared, instantiated)` is the `all` formula whose
  induction hypothesis a field of the constructor with that type gets,
  or None."""
  check_pattern(indcase.pattern, typ, env, cases_present)
  if get_verbose():
      print('\nCase ' + str(indcase.pattern))
  if indcase.pattern.constructor.name != constr.name:
    add_diagnostic(indcase.location, "expected a case for " + str(base_name(constr.name)) \
          + " not " + str(base_name(indcase.pattern.constructor.name))
          + givens_str(env))
  if len(indcase.pattern.parameters) != len(constr.parameters):
    add_diagnostic(indcase.location, "expected " + str(len(constr.parameters)) \
          + " arguments to " + base_name(constr.name) \
          + " not " + str(len(indcase.pattern.parameters))
          + givens_str(env))
  parameter_types = constr.instantiate_parameters(
      typarams,
      typ.arg_types if isinstance(typ, TypeInst) else [])
  induction_hypotheses = []
  for (param, declared, ty) in zip(indcase.pattern.parameters,
                                   constr.parameters, parameter_types):
    field_goal = goal_of_field(declared, ty)
    if field_goal is not None:
      induction_hypotheses.append(
        instantiate(loc, field_goal, ResolvedVar(loc, None, param)))
  body_env = env.declare_term_vars(loc,
                                   zip(indcase.pattern.parameters,
                                       parameter_types),
                                   True)

  trm = pattern_to_term(indcase.pattern)
  new_trm = type_check_term(trm, typ, body_env, None, [])
  if isinstance(new_trm, TermInst):
      new_trm.inferred = False
  pre_goal = instantiate(loc, formula, new_trm)
  goal = check_formula(pre_goal, body_env)

  # fill the rest of the given induction_hypotheses with _ labels
  for i in range(len(indcase.induction_hypotheses), len(induction_hypotheses)):
    indcase.induction_hypotheses.append((generate_proof_name('_'), None))

  for ((x,frm1),frm2) in zip(indcase.induction_hypotheses, induction_hypotheses):
    if frm1 != None:
      new_frm1 = check_formula(frm1, body_env)
      if new_frm1 != frm2:
        (small_frm1,small_frm2) = isolate_difference(new_frm1, frm2)
        msg = 'incorrect induction hypothesis, expected\n' \
            + str(frm2) + '\nbut got\n' + str(new_frm1) \
            + '\nin particular\n' + str(small_frm1) + '\n≠\n' + str(small_frm2)
        add_diagnostic(frm1.location, msg
              + givens_str(body_env))
    body_env = body_env.declare_local_proof_var(loc, x, frm2)

  _try_check_proof_of(indcase.body, goal, body_env)

def union_of(ty: Type, env: Env) -> Union | None:
  """The union that the type `ty` (`U` or `U<...>`) is an instance of."""
  if not isinstance(ty, (VarRef, TypeInst)):
    return None
  name = get_type_name(ty)
  if not isinstance(name, VarRef) or not env.type_var_is_defined(name):
    return None
  defn = env.get_def_of_type_var(name)
  return defn if isinstance(defn, Union) else None

def _mentions(ty: Type, names: list[str]) -> bool:
  """Whether the type `ty` mentions one of the types `names` other than
  inside a function type."""
  match ty:
    case VarRef():
      return ty.get_name() in names
    case TypeInst(_, head, args):
      return _mentions(head, names) or any(_mentions(a, names) for a in args)
  return False

def induction_types(typs: list[Type], env: Env
                    ) -> tuple[list[Type], tuple[Constructor, Type, Union] | None]:
  """The types that an induction on `typs` must list (#1489): `typs`,
  then the type of each part of a constructor of a listed union that
  needs an induction hypothesis, in the order found. A part needs one
  if its declared type mentions a union of the constructor's group
  (`union A ... and B ...`, or just the union itself), as `ts:List<RTree>`
  in `rnode(List<RTree>)`, or if it holds a listed type inside another
  type. A mention inside a function type, as in `lim(fn UInt -> Ord)`,
  does not count: no induction can list a function type. Neither does a
  part whose type is another instance of a listed union, as
  `Nest<Pair<T,T>>` in `union Nest<T> { nil_  cons(T, Nest<Pair<T,T>>) }`:
  no induction can list every instance (and so the list stays finite:
  the list grows only by types of unions not yet listed). Also returns
  the first such part that `typs` does not list, with its constructor and
  union, or None."""
  listed = list(typs)
  missing = None
  for typ in listed:  # grows as parts are found
    union = union_of(typ, env)
    if union is None:
      continue
    group = union.mutual or [union.name]
    args = typ.arg_types if isinstance(typ, TypeInst) else []
    for c in union.alternatives:
      for (declared, part) in zip(c.parameters,
                                  c.instantiate_parameters(union.type_params, args)):
        part_union = union_of(part, env)
        if part in listed or part_union is None \
           or any(getattr(union_of(t, env), 'name', None) == part_union.name
                  for t in listed):
          continue
        if _mentions(declared, group) or any(occurs_in(t, part) for t in listed):
          listed.append(part)
          if missing is None:
            missing = (c, part, union)
  return listed, missing

def _induction_skeleton(typs: list[Type]) -> str:
  """`(all x:T1. ...) and ...`, then how to prove it: `induction T1 and ...`."""
  used: set[str] = set()
  def var_of(ty: Type) -> str:
    inner = next((a for a in getattr(ty, 'arg_types', []) if a in typs), None)
    x = type_first_letter(inner).lower() + 's' if inner is not None \
      else type_first_letter(ty).lower()
    y, i = x, 1
    while y in used:
      i += 1
      y = x + str(i)
    used.add(y)
    return y
  return 'State a formula for each type:\n\t' \
    + ' and '.join('(all ' + var_of(t) + ':' + str(t) + '. ...)' for t in typs) \
    + '\nand prove ' + ('both' if len(typs) == 2 else 'them') + ' with\n\t' \
    + 'induction ' + ' and '.join(str(t) for t in typs)

def unlisted_part_message(typs: list[Type], env: Env) -> str | None:
  """If the induction on `typs` must list more types, say which part
  needs one and show the induction that lists them all (#1489)."""
  listed, missing = induction_types(typs, env)
  if missing is None:
    return None
  c, part, union = missing
  if len(typs) > 1:
    why, which = 'which is not listed', 'this'
  else:
    which = 'plain'
    mate = next((u for u in union.mutual if _mentions(part, [u])), None)
    if occurs_in(typs[0], part) or mate is None:
      why = 'which contains ' + str(typs[0])
    elif cast(VarRef, get_type_name(part)).get_name() == mate:
      why = 'which is declared together with ' + base_name(union.name)
    else:
      why = 'which contains ' + base_name(mate) + ', declared together with ' \
        + base_name(union.name)
  return str(base_name(c.name)) + ' has a part of type ' + str(part) + ', ' + why \
    + ',\nso ' + which + ' induction gives no hypothesis for it.\n' \
    + _induction_skeleton(listed)

def _check_joint_induction(loc: Meta, typs: list[Type], formula: Formula,
                           cases: list[IndCase], env: Env) -> None:
  """`induction T_1 and ... and T_n` proves
  `(all x_1:T_1. P_1) and ... and (all x_n:T_n. P_n)`, with the cases
  for the constructors of `T_1`, in order, then those of `T_2`, and so
  on. A field whose type is one of the `T_j` gets the induction
  hypothesis `P_j` for it (#1475)."""
  types_str = ' and '.join(str(t) for t in typs)
  shape = '\n\t' + ' and '.join('(all x' + str(i + 1) + ':' + str(t) + '. ...)'
                                 for (i, t) in enumerate(typs))
  formula = _as_shape(formula, And, env)
  goals = formula.args if isinstance(formula, And) else [formula]
  if len(goals) != len(typs):
    add_diagnostic(loc, 'induction ' + types_str + ' proves a formula of the form'
                   + shape + '\nnot\n\t' + str(formula)
                   + '\nTo prove a formula about ' + str(typs[0]) + ' alone, prove'
                   + ' it together with one about each of the other types,'
                   + ' joined by `and`, then use `conjunct 0 of` that theorem.'
                   + givens_str(env))
    return
  alls: list[All] = []
  unions: list[Union] = []
  for (i, (typ, goal)) in enumerate(zip(typs, goals)):
    goal = _as_shape(goal, All, env)
    if not isinstance(goal, All) or goal.var[1] != typ:
      add_diagnostic(loc, 'induction ' + types_str + ' expected part '
                     + str(i + 1) + ' of the goal to be an all-formula for '
                     + str(typ) + ', not\n\t' + str(goal) + givens_str(env))
      return
    if typ in typs[:i]:
      add_diagnostic(loc, 'the type ' + str(typ) + ' appears twice in induction '
                     + types_str + givens_str(env))
      return
    union = env.get_def_of_type_var(get_type_name(typ))
    if not isinstance(union, Union):
      add_diagnostic(loc, 'induction ' + types_str + ' expected unions, but '
                     + str(typ) + ' is not a union' + givens_str(env))
      return
    alls.append(goal)
    unions.append(union)
  unlisted = unlisted_part_message(typs, env)
  if unlisted is not None:
    add_diagnostic(loc, unlisted + givens_str(env))
    return
  constructors = [c for u in unions for c in u.alternatives]
  if len(cases) != len(constructors):
    add_diagnostic(loc, 'induction ' + types_str + ' expected '
                   + str(len(constructors))
                   + ' cases, one for each constructor in this order:\n\t'
                   + ', '.join(base_name(c.name) for c in constructors)
                   + '\nbut have ' + str(len(cases)) + givens_str(env))
  def goal_of_field(_: Type, ty: Type) -> Formula | None:
    return next((g for (t, g) in zip(typs, alls) if t == ty), None)
  remaining = iter(cases)
  for (typ, goal, union) in zip(typs, alls, unions):
    cases_present: dict[str, bool] = {}
    for (constr, indcase) in zip(union.alternatives, remaining):
      _check_induction_case(loc, typ, union.type_params, constr, indcase, goal,
                            goal_of_field, cases_present, env)

def _check_proof_of_switch(proof: SwitchProof, formula: CheckedFormula, env: Env) -> None:
  loc = proof.location
  new_subject = type_synth_term(proof.subject, env, None, [])
  cases = proof.cases
  ty = new_subject.typeof
  match ty:
    case BoolType(_):
      # check exhaustiveness
      has_true_case = False
      has_false_case = False
      for scase in cases:
        match scase.pattern:
          case PatternBool(_, True):
            has_true_case = True
          case PatternBool(_, False):
            has_false_case = True
          case _:
            internal_error(loc, 'unhandled case in switch proof')
      if not has_true_case:
        add_diagnostic(loc, 'missing case for true'
            + givens_str(env))
      if not has_false_case:
        add_diagnostic(loc, 'missing case for false'
            + givens_str(env))

      # check each case
      for scase in cases:
        if not isinstance(scase.pattern, PatternBool):
          add_diagnostic(scase.location, "expected pattern 'true' or 'false' in switch on bool"
                + givens_str(env))

        subject_case = Bool(scase.location, BoolType(scase.location), True) if scase.pattern.value \
                       else Bool(scase.location, BoolType(scase.location), False)
        equation = mkEqual(scase.location, new_subject, subject_case)
        predicate = new_subject if scase.pattern.value \
                                else IfThen(loc, None, new_subject, Bool(loc, None, False))

        body_env = env

        if len(scase.assumptions) == 0:
              scase.assumptions.append((generate_proof_name('_'), None))

        assumptions = [(label, check_formula(asm, body_env) if asm else None) for (label,asm) in scase.assumptions]
        if len(assumptions) == 1:
          if assumptions[0][1] != None and assumptions[0][1] != predicate:
            subject_str = str(new_subject)
            msg = 'expected assumption\n' + str(predicate) \
                + '\nbut got\n' + str(assumptions[0][1]) \
                + '\n\nIn a `switch <expr>` where `<expr>` is a boolean,' \
                + ' `case true` introduces\nan assumption of formula `<expr>`' \
                + ' directly (here: `' + subject_str + '`), not' \
                + ' `<expr> = true`.\n`case false` introduces `not <expr>`.'
            add_diagnostic(scase.location, msg
                  + givens_str(env))
          body_env = body_env.declare_local_proof_var(loc, assumptions[0][0], predicate)

        if len(assumptions) > 1:
          add_diagnostic(scase.location, 'only one assumption is allowed in a switch case'
                + givens_str(env))
        # The goal as written, with the subject replaced (#1458); an
        # `if true then A else B` that this leaves is `A`.
        with reducing_as_written():
          new_frm = rewrite(loc, formula, equation, env).reduce(env)
        _try_check_proof_of(scase.body, new_frm, body_env)
    case TypeType(_):
      # As far as I know, it is not possible to switch on a type
      add_diagnostic(loc, "In 'switch' expected a term, got " + str(new_subject)
            + givens_str(env))
    case OverloadType():
      # e.g. `switch zero`: Nat or the UInt view (#1236).
      add_diagnostic(loc, "the subject of 'switch' is ambiguous: "
            + str(proof.subject) + ' could have any of the types ' + str(ty)
            + '\nAdd a type annotation, e.g. `switch (' + str(proof.subject)
            + ' : T) { ... }`' + givens_str(env))
    case _:
      tname = get_type_name(ty)
      match env.get_def_of_type_var(tname):
        case Union(_, _, typarams, alts):
          # Prefer a bijective view when the cases are written against
          # the view target constructors. This is the public UInt path:
          # `case zero` / `case suc(m)` are handled by the view before
          # any custom-induction fallback is considered.
          view_match = _bijective_view_for_source_type(loc, ty, env)
          if view_match is not None:
            view, _, view_target_ty, view_type_args = view_match
            view_alts = lookup_union(loc, view_target_ty, env).alternatives
            if any(switch_pattern_could_match_alts(c.pattern, view_alts)
                   for c in cases):
              _check_switch_via_view(loc, new_subject, formula, cases, ty,
                                     view, view_target_ty, view_type_args,
                                     env)
              return

          # If the type has a custom induction theorem and a case
          # misses both the view target constructors and the underlying
          # union constructors, fall back to the custom-induction path.
          # UInt keeps this hook as the support theorem for recursive
          # view induction and for legacy theorem-shaped cases such as
          # `case 0` / `case with m. 1 + m`.
          custom_ind = env.get_inductive(ty)
          if custom_ind is not None and any(
              not switch_pattern_could_match_alts(c.pattern, alts)
              for c in cases):
            _check_switch_via_custom_induction(loc, new_subject, formula,
                                               cases, ty, custom_ind, env)
            return
          if len(cases) != len(alts):
            alt_name_list = [base_name(c.name) for c in alts]
            def case_pattern_name(p: object) -> str:
              if isinstance(p, PatternCons) and isinstance(p.constructor, Var):
                return cast(str, base_name(p.constructor.name))
              return str(p)
            present_names = [case_pattern_name(c.pattern) for c in cases]
            present_set = set(present_names)
            missing = [n for n in alt_name_list if n not in present_set]
            extras = [n for n in present_names if n not in set(alt_name_list)]
            suffix_parts = []
            if missing:
              suffix_parts.append('missing: ' + ', '.join(missing))
            if extras:
              suffix_parts.append('unexpected: ' + ', '.join(extras))
            if not suffix_parts:
              suffix_parts.append('got ' + str(len(cases)))
            add_diagnostic(loc, 'expected ' + str(len(alts)) + ' cases in switch ('
                  + ', '.join(alt_name_list) + '), ' + '; '.join(suffix_parts)
                  + givens_str(env))
          cases_present: dict[str, bool] = {}
          for (constr,scase) in zip(alts, cases):
            check_pattern(scase.pattern, ty, env, cases_present)
            if scase.pattern.constructor.name != constr.name:
              add_diagnostic(scase.location, "expected a case for " + str(constr) \
                    + " not " + str(scase.pattern.constructor)
                    + givens_str(env))
            if len(scase.pattern.parameters) != len(constr.parameters):
              add_diagnostic(scase.location, "expected " + str(len(constr.parameters)) \
                    + " arguments to " + base_name(constr.name) \
                    + " not " + str(len(scase.pattern.parameters))
                    + givens_str(env))
            subject_case = pattern_to_term(scase.pattern)
            body_env = env

            constr_params = constr.instantiate_parameters(typarams,
                                                          get_type_args(ty))
            body_env = body_env.declare_term_vars(loc, zip(scase.pattern.parameters,
                                                           constr_params))

            new_subject_case = type_check_term(subject_case, ty, body_env, None, [])
            if isinstance(new_subject_case, TermInst):
                new_subject_case.inferred = False

            if len(scase.assumptions) == 0:
              scase.assumptions.append((generate_proof_name('_'), None))

            assumptions = [(label,check_formula(asm, body_env) if asm else None) for (label,asm) in scase.assumptions]
            if len(assumptions) == 1:
              assumption = mkEqual(scase.location, new_subject, subject_case)
              new_assumption = type_synth_term(assumption, body_env, None, [])
              if assumptions[0][1] != None:
                  case_assumption = type_synth_term(assumptions[0][1], body_env, None, [])
                  if case_assumption != new_assumption:
                      add_diagnostic(scase.location, 'in case, expected assume of\n' + str(new_assumption) \
                            + '\nnot\n' + str(case_assumption)
                            + givens_str(body_env))
              body_env = body_env.declare_local_proof_var(loc, assumptions[0][0], new_assumption)
            if len(assumptions) > 1:
              add_diagnostic(scase.location, 'only one assumption is allowed in a switch case'
                    + givens_str(body_env))

            if isinstance(new_subject, VarRef):
              frm = formula.substitute({new_subject.name: new_subject_case})
            else:
              frm = formula
            _try_check_proof_of(scase.body, frm, body_env)
        case _:
          add_diagnostic(loc, "switch expected union type or bool, not " + str(ty)
                + givens_str(env))

def _check_synthesized_proof_against_goal(
    proof: Proof,
    formula: CheckedFormula,
    env: Env,
) -> None:
  try:
    form = check_proof(proof, env)
    form_red = form.reduce(env)
    formula_red = remove_mark(formula).reduce(env)
    try:
      check_implies(proof.location, form_red, formula_red)
    except UserError:
      # Reducing the goal can take apart what an instance of the proof
      # would match: `x ∈ set_of([1])` becomes `1 = x`, which the premise
      # `x ∈ B` of `member_equal` does not match. The goal as written
      # does (#1517).
      try:
        check_implies(proof.location, form, remove_mark(formula))
      except UserError:
        pass
      else:
        return
      raise
  except IncompleteProof as e:
    raise e
  except UserError as e:
    # It could be that form is never reduced, such as in a PHelpUse.
    # In that case, we don't give 'replace' advice.
    extra_advice = ''
    try:
      if (hint := _define_hint(env, proof.location, form_red, formula_red)):
        extra_advice = hint
      elif is_equation(form_red):
        extra_advice = '\nDid you mean `replace ' + str(proof) + '`?'
      else:
        extra_advice = ground_goal_evaluate_hint(form_red, formula_red, env)
    finally:
      raise wrap_user_error(e, extra_advice) from e

def _check_proof_of_goal_agnostic(proof: Proof, formula: CheckedFormula, env: Env) -> None:
  return _check_synthesized_proof_against_goal(proof, formula, env)

_GOAL_AGNOSTIC_PROOF_TYPES = {
  PRecall,
  PVar,
  PTrue,
  PAndElim,
  EvaluateFact,
  ApplyDefsFact,
  RewriteFact,
  SimplifyFact,
  PHelpUse,
  AllElim,
  AllElimTypes,
  ModusPonens,
  PInjective,
}

_CHECK_PROOF_OF_GOAL_AGNOSTIC_HANDLERS = {
  proof_type: _check_proof_of_goal_agnostic
  for proof_type in _GOAL_AGNOSTIC_PROOF_TYPES
}

_CHECK_PROOF_OF_HANDLERS = {
  **_CHECK_PROOF_OF_GOAL_AGNOSTIC_HANDLERS,
  PHole: _check_proof_of_hole,
  PSorry: _check_proof_of_sorry,
  PReflexive: _check_proof_of_reflexive,
  PSymmetric: _check_proof_of_symmetric,
  PTransitive: _check_proof_of_transitive,
  PExtensionality: _check_proof_of_extensionality,
  EvaluateGoal: _check_proof_of_evaluate_goal,
  AlgebraGoal: _check_proof_of_algebra,
  RewriteGoal: _check_proof_of_rewrite_goal,
  SimplifyGoal: _check_proof_of_simplify_goal,
  ApplyDefsGoal: _check_proof_of_apply_defs_goal,
  AllIntro: _check_proof_of_all_intro,
  SomeIntro: _check_proof_of_some_intro,
  SomeElim: _check_proof_of_some_elim,
  ImpIntro: _check_proof_of_imp_intro,
  ImpIntroAnd: _check_proof_of_imp_intro_and,
  PTLetNew: _check_proof_of_tlet_new,
  PModel: _check_proof_of_model,
  PLet: _check_proof_of_let,
  PAnnot: _check_proof_of_annot,
  PTuple: _check_proof_of_tuple,
  Cases: _check_proof_of_cases,
  Induction: _check_proof_of_induction,
  SwitchProof: _check_proof_of_switch,
  Suffices: _check_proof_of_suffices,
  RuleInduction: _check_rule_induction,
  RuleInversion: _check_rule_inversion,
}

def check_proof_of(proof: Proof, formula: CheckedFormula, env: Env) -> None:
  try:
    return _check_proof_of(proof, formula, env)
  except UserError as e:
    tag_doc_entry(e, proof.doc_entry)
    raise

def _check_proof_of(proof: Proof, formula: CheckedFormula, env: Env) -> None:
  if get_verbose():
    print('check_proof_of: ' + str(formula) + '?')
    print('\t' + str(proof))
  record_step(proof, env, goal=formula)
  if (options := _choices(proof, env)) is not None and options:
    # Any choice that proves the goal will do; the first is used.
    for option in options:
      try:
        with speculative_probe():
          check_proof_of(option, formula, env)
        return None
      except UserError:
        pass
    return check_proof_of(options[0], formula, env)
  handler = _CHECK_PROOF_OF_HANDLERS.get(type(proof))
  if handler is not None:
    return handler(proof, formula, env)
  match proof:
    case _:
      return _check_synthesized_proof_against_goal(proof, formula, env)
