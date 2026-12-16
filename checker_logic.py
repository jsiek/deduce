"""Formula/proof utility logic independent of whole-file orchestration.

File charter:
- Put implication checking, formula instantiation, formula difference
  reporting, explicit rewrite/expand operations, and rewrite/expand hints here.
- This module may depend on already-checked terms and formulas, but it should
  not own top-level declaration processing, recursive-call checks, or proof
  tactic dispatch.
- If a helper primarily synthesizes or checks a proof object, place it in
  ``checker_proofs.py``. If it primarily assigns types to terms, place it in
  ``checker_types.py``.
"""

from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence
from typing import TYPE_CHECKING, TypeAlias, cast

from lark.tree import Meta

from abstract_syntax import (
    All,
    assoc_splits,
    TypeType,
    And,
    AST,
    AutoRewriteRule,
    Bool,
    complete_name,
    distinct_operations,
    Call,
    Env,
    Formula,
    GenRecFun,
    IfThen,
    Lambda,
    Mark,
    MarkException,
    Or,
    OverloadedVar,
    Pattern,
    PatternCons,
    Proof,
    RecFun,
    ResolvedVar,
    Switch,
    SwitchCase,
    TermBinding,
    Term,
    Type,
    VarRef,
    base_name,
    count_marks,
    find_mark,
    formula_match,
    formulas_equal_modulo_numeric_literals,
    get_dont_reduce_opaque,
    get_num_rewrites,
    get_reduce_all,
    get_reduced_defs,
    is_equation,
    is_true,
    name2str,
    reduce_lets,
    reducing_as_written,
    replace_mark,
    reset_num_rewrites,
    reset_reduced_defs,
    rewrite_aux,
    set_dont_reduce_opaque,
    set_reduce_all,
    split_equation,
)
from checker_common import *
if TYPE_CHECKING:
    from checker_proofs import update_all_head
from checker_types import check_formula
from error import MatchFailed, UserError, internal_error, user_error, warning, wrap_user_error
from flags import get_verbose, print_verbose

SubstitutionValue: TypeAlias = Term | Type | RecFun | GenRecFun
Difference: TypeAlias = tuple[AST, AST]
ImplicationPremise: TypeAlias = tuple[Formula, Formula]

def commute_diff_hint(frm: Formula) -> str:
  """If ``frm`` is an equation ``s = t`` whose two sides are calls of
  the same operator applied to argument lists that differ only by
  reordering, return a hint suggesting an explicit commute step.
  Otherwise return ``''``.

  This catches the beginner trap where ``+`` (or ``*``) is registered
  associative but not commutative: the goal flattens by associativity
  to a form that looks trivially equal, but the closing tactic still
  fails because a commute step has not been applied.
  """
  if not isinstance(frm, Call):
    return ''
  if not (isinstance(frm.rator, VarRef) and frm.rator.get_name() == '='):
    return ''
  if len(frm.args) != 2:
    return ''
  L, R = frm.args
  if not (isinstance(L, Call) and isinstance(R, Call)):
    return ''
  if not (isinstance(L.rator, VarRef) and isinstance(R.rator, VarRef)):
    return ''
  if L.rator.get_name() != R.rator.get_name():
    return ''
  if len(L.args) != len(R.args) or len(L.args) < 2:
    return ''
  if L.args == R.args:
    return ''
  # Multiset equality on argument lists (Term.__eq__ is structural).
  remaining = list(R.args)
  for a in L.args:
    for i, b in enumerate(remaining):
      if a == b:
        del remaining[i]
        break
    else:
      return ''
  if remaining:
    return ''
  op = str(base_name(L.rator.get_name()))
  return ('\nhint: the two sides differ only by reordering arguments of `'
          + op + '`. `' + op + '` is registered associative but not '
          + 'commutative, so commute steps must be applied explicitly. '
          + 'Try a `replace` step with the relevant commute lemma — e.g. '
          + '`replace uint_add_commute[x, y]` for `+` on UInt '
          + '(or `int_add_commute` for Int; '
          + '`uint_mult_commute` / `int_mult_commute` for `*`). '
          + 'See CheatSheet.md "Equations involving `+` that look trivial".')


def _implies_context(frm1: Formula, frm2: Formula) -> str:
  # The "while proving frm1 implies frm2" note appended to a nested
  # failure so the reported error keeps the enclosing implication goal.
  return '\n\nWhile trying to prove that\n\t' + str(frm1) \
      + '\nimplies\n' + '\t' + str(frm2)

def check_implies(loc: Meta, frm1: Formula, frm2: Formula) -> None:
  """Whether a proof of ``frm1`` is accepted as a proof of ``frm2``.

  Design goal: fill in only the steps most students would take for
  granted and not write down in a proof on paper, never the steps an
  exercise is about (`assume`, `arbitrary`, and `cases` beyond an `or`
  each of whose sides proves the goal by itself). The rules are
  listed for users under "Implicit Reasoning" in
  gh_pages/doc/Reference.md; keep that list in step with this function.

  ``frm1`` is split into a set of hypotheses (``_assume``) and ``frm2``
  is searched for from them (``_prove``), so that what is accepted does
  not depend on the order the rules are tried in (#1290).
  """
  if get_verbose():
    print('check_implies? ' + str(frm1) + ' => ' + str(frm2))
  try:
    _prove(loc, _assume(loc, [frm1]), frm2)
  except _Unproved as e:
    if e.goal == frm2:
      raise e.error() from None
    raise wrap_user_error(e.error(), _implies_context(frm1, frm2)) from None

class _Unproved(Exception):
  """``goal`` does not follow from ``hyps``. The search fails often, so
  the error saying why is built only when it is reported."""
  def __init__(self, loc: Meta, hyps: list[Formula], goal: Formula):
    super().__init__()
    self.loc, self.hyps, self.goal = loc, hyps, goal

  def error(self) -> UserError:
    if len(self.hyps) == 1 and not isinstance(self.goal, (And, Or)):
      return _mismatch(self.loc, self.hyps[0], self.goal)
    goals = self.goal.args if isinstance(self.goal, Or) else [self.goal]
    return _error(self.loc, '\nCould not prove' + (' any of' if len(goals) > 1 else '')
                  + '\n' + '\n'.join('\t' + str(g) for g in goals)
                  + '\nfrom\n' + '\n'.join('\t' + str(h) for h in self.hyps))

def _error(loc: Meta, msg: str) -> UserError:
  try:
    user_error(loc, msg)
  except UserError as e:
    return e

def _assume(loc: Meta, frms: list[Formula]) -> list[Formula]:
  """The hypotheses ``frms`` gives: each `and` split into its parts,
  plus the conclusion of each `if`-`then` whose premise the other
  hypotheses prove (modus ponens)."""
  hyps: list[Formula] = []
  def add(frm: Formula) -> None:
    if isinstance(frm, And):
      for arg in frm.args:
        add(arg)
    elif frm not in hyps:
      hyps.append(frm)
  for frm in frms:
    add(frm)
  # Each implication fires at most once; one whose premise does not
  # follow yet is retried after the others have added their conclusions.
  used: list[Formula] = []
  progress = True
  while progress:
    progress = False
    for hyp in hyps:
      if isinstance(hyp, IfThen) and hyp not in used:
        try:
          _prove(loc, [h for h in hyps if h != hyp], hyp.premise)
        except _Unproved:
          continue
        used.append(hyp)
        add(hyp.conclusion)
        progress = True
  return hyps

def _prove(loc: Meta, hyps: list[Formula], goal: Formula) -> None:
  """Prove ``goal`` from ``hyps``, or raise ``_Unproved``."""
  if is_true(goal) or any(isinstance(hyp, Bool) and not hyp.value for hyp in hyps) \
     or any(_closes(loc, hyp, goal) for hyp in hyps):
    return
  match goal:
    case And(_, _, args):
      for arg in args:
        _prove(loc, hyps, arg)
      return
    case Or(_, _, args):
      for arg in args:
        try:
          _prove(loc, hyps, arg)
          return
        except _Unproved:
          pass
  # An `or` whose every side proves the goal by itself.
  for hyp in hyps:
    if isinstance(hyp, Or):
      try:
        for arg in hyp.args:
          _prove(loc, _assume(loc, [arg]), goal)
        return
      except _Unproved:
        pass
  raise _Unproved(loc, hyps, goal)

def _closes(loc: Meta, hyp: Formula, goal: Formula) -> bool:
  """Whether ``hyp`` proves ``goal`` directly."""
  match (hyp, goal):
    case _ if (prefix := _type_prefix(hyp, goal)) is not None:
      try:
        formula_match(loc, prefix[0], prefix[1], prefix[2], {}, Env(), numeric_literals=True)
        return True
      except MatchFailed:
        return False
    case (IfThen() | All(), IfThen() | All()) if type(hyp) is type(goal):
      try:
        for (h, g) in _parts(hyp, goal):
          _prove(loc, _assume(loc, [h]), g)
        return True
      except _Unproved:
        return False
    case (All(), _):
      vars, body = collect_all(hyp)
      try:
        formula_match(loc, vars, body, goal, {}, Env(), numeric_literals=True)
        return True
      except MatchFailed:
        return False
  return bool(formulas_equal_modulo_numeric_literals(hyp, goal))

def _type_prefix(hyp: Formula, goal: Formula) -> tuple[list[Term], Formula, Formula] | None:
  """If ``hyp`` begins with type quantifiers and ``goal`` with a term
  quantifier, as `all U:type, xs:List<U>. P` and `all xs:List<UInt>. Q`:
  the variables of ``hyp``, its body, and the body of ``goal``. ``hyp``
  proves ``goal`` when its body matches the goal's, the goal's variables
  standing for themselves (#1482). The variables of ``hyp`` need not
  correspond one for one: in `length_map`, `f` is found by matching."""
  if not (isinstance(hyp, All) and isinstance(hyp.var[1], TypeType)
          and isinstance(goal, All) and not isinstance(goal.var[1], TypeType)):
    return None
  vars, body = collect_all(hyp)
  return vars, body, collect_all(goal)[1]

def _parts(hyp: Formula, goal: Formula) -> list[tuple[Formula, Formula]]:
  """For two implications or two `all`s, the pairs of parts where the
  first must prove the second."""
  if _type_prefix(hyp, goal) is not None:
    return []
  match (hyp, goal):
    case (IfThen(_, _, prem1, conc1), IfThen(_, _, prem2, conc2)):
      return [(prem2, prem1), (conc1, conc2)]
    case (All(_, _, var1, _, body1), All(loc2, _, var2, _, body2)):
      sub = { var2[0]: OverloadedVar(loc2, var1[1], [var1[0]]) }
      return [(body1, cast(Formula, body2.substitute(sub)))]
  return []

def _mismatch(loc: Meta, hyp: Formula, goal: Formula) -> UserError:
  """Why ``hyp`` does not prove ``goal``, pointing at where they differ."""
  with distinct_operations([hyp, goal]):
    return _mismatch_shown(loc, hyp, goal)

def _mismatch_shown(loc: Meta, hyp: Formula, goal: Formula) -> UserError:
  for (h, g) in _parts(hyp, goal):
    try:
      _prove(loc, _assume(loc, [h]), g)
    except _Unproved as e:
      return wrap_user_error(e.error(), _implies_context(hyp, goal))
  if isinstance(hyp, All):
    try:
      vars, body, target = _type_prefix(hyp, goal) or (*collect_all(hyp), goal)
      formula_match(loc, vars, body, target, {}, Env(), numeric_literals=True)
    except MatchFailed as e:
      return _error(loc, '\nCould not prove that\n\t' + str(hyp) \
                    + '\ninstantiates to\n\t' + str(goal) \
                    + '\nbecause\n' + str(e))
  diff = isolate_difference(hyp, goal)
  if not diff:
    internal_error(loc, 'internal error, could not isolate difference for\n\t' \
                   + str(hyp) + '\nand\n\t' + str(goal))
  (small_hyp, small_goal) = diff
  hint = commute_diff_hint(goal)
  if small_hyp != hyp:
    return _error(loc, 'error, the proved formula:\n' \
                  + '\t' + str(hyp) + '\n' \
                  + 'does not match the goal:\n' \
                  + '\t' + str(goal) + '\n' \
                  + 'because\n\t' + str(small_hyp) + '\n\t=\u0338 ' + str(small_goal) + '\n' \
                  + hint)
  return _error(loc, '\nYou provided a proof of:\n\t' + str(hyp) \
                + '\nbut that is different from what you need to prove:\n\t' + str(goal) \
                + hint)

def instantiate(loc: Meta, allfrm: Formula, arg: SubstitutionValue) -> Formula:
  match allfrm:
    case All(_, _, (var, _), (s, _), frm):
      sub = { var : arg }
      ret = cast(Formula, frm.substitute(sub))
      if s != 0:
        ret = update_all_head(ret)
      return ret
    case _:
      internal_error(loc, 'expected all formula to instantiate, not ' + str(allfrm))
  
def str_of_env(env: Mapping[str, object]) -> str:
  return '{' + ', '.join([k + ": " + str(e) for (k,e) in env.items()]) + '}'

def pattern_to_term(pat: Pattern) -> Term:
  match pat:
    case PatternCons(loc, constr, params):
      if len(params) > 0:
        ret = Call(loc, None, constr,
                   [ResolvedVar(loc, None, param) for param in params])
        return ret
      else:
        return constr
    case _:
      internal_error(pat.location, "expected a pattern, not " + str(pat))

def rewrite(loc: Meta, formula: Formula, equation: Formula | AutoRewriteRule,
            env: Env) -> Formula:
    num_marks = count_marks(formula)
    subject = _single_marked_subject(loc, formula, num_marks, 'replace', 'replace')
    ret = rewrite_aux(loc, subject, equation, env)
    if num_marks == 0:
        print_verbose(lambda: '\trewrote ' + str(formula) + '\n\t    ==> ' + str(ret) \
                      + '\n\tusing ' + str(equation))
        return ret
    return replace_mark(formula, ret)

def facts_to_str(env: Mapping[str, object]) -> str:
  result = ''
  for (x,p) in env.items():
    if isinstance(p, Formula) or isinstance(p, Term):
      result += x + ': ' + str(p) + '\n'
  return result

def isolate_difference_list(list1: Iterable[AST],
                            list2: Iterable[AST]) -> Difference | None:
  for (t1, t2) in zip(list1, list2):
    diff = _isolate_difference(t1, t2)
    if diff:
      return diff
  return None
  
def isolate_difference(term1: AST, term2: AST) -> Difference:
  diff = _isolate_difference(term1, term2)
  return diff if diff is not None else (term1, term2)

def _isolate_difference(term1: AST, term2: AST) -> Difference | None:
  if get_verbose():
    print('isolate_difference(' + str(term1) + ',' + str(term2) + ')')
  if term1 == term2:
    return None
  else:
    match (term1, term2):
      case (Lambda(l1, _, vs1, body1), Lambda(_, _, vs2, body2)):
        ren = {x: ResolvedVar(l1, t2, y) for ((x,t1),(y,t2)) in zip(vs1, vs2)}
        return _isolate_difference(body1.substitute(ren), body2)
      case (Call(l1, _, fun1, args1), Call(_, _, fun2, args2)):
        if fun1 == fun2:
          if len(args1) == len(args2):
              return isolate_difference_list(args1, args2)
          else:
              return (term1, term2)
        else:
          return _isolate_difference(fun1, fun2)
      case (SwitchCase(l1, p1, body1), SwitchCase(_, p2, body2)):
        if p1 == p2:
          return _isolate_difference(body1, body2)
        else:
          return (p1, p2)
      case (Switch(l1, _, s1, cs1), Switch(_, _, s2, cs2)):
        if s1 == s2:
          return isolate_difference_list(cs1, cs2)
        else:
          return (s1, s2)
      case(And(l1, _, args1), And(_, _, args2)):
        return isolate_difference_list(args1, args2)
      case (All(l1, _, _, _, body1), All(_, _, _, _, body2)):
        return (term1, term2)
      case _:
        return (term1, term2)

def collect_all_if_then(loc: Meta, frm: Formula,
                        env: Env) -> tuple[list[Term], list[ImplicationPremise]]:
    """Returns a list of all variables that need be instantiated, and anythings that need applied"""

    frm = cast(Formula, reduce_lets(frm, env))

    match frm:
      case All(loc2, _, var, _, frm):
        (rest_vars, mps) = collect_all_if_then(loc, frm, env)
        x, t = var
        return ([ResolvedVar(loc2, t, x)] + rest_vars, mps)
      case IfThen(loc2, _, prem, conc):
        return ([], [(prem, conc)])
      case And(loc2, _, args):
        mps1: list[ImplicationPremise] = []
        for arg in args:
          try:
            (rest_vars, mps) = collect_all_if_then(loc, arg, env)
          except Exception:
            continue
          # Making the executive decision that we can't apply for alls nested within ands
          if len(rest_vars) > 0: continue
          mps1 += mps
        if len(mps1) == 0:
          user_error(loc, "in 'apply', expected at least one if-then formula as a conjunct of " + str(frm))
        return ([], mps1)
      case _:
        user_error(loc, "in 'apply', expected an if-then formula, not " + str(frm))

def collect_all(frm: Formula) -> tuple[list[Term], Formula]:
    match frm:
      case All(loc2, _, var, _, frm):
        (rest_vars, body) = collect_all(frm)
        x, t = var
        prefix: list[Term] = [ResolvedVar(loc2, t, x)]
        return (prefix + rest_vars, body)
      case _:
        return ([], frm)

def _walk_ast(root: object) -> Iterator[object]:
  # Yield every node reachable from `root` through its dataclass fields
  # (recursing into lists/tuples/dict values, skipping scalars), id-deduplicated
  # and in DFS pop-order. Callers that need every `VarRef` occurrence (bound
  # ones, and every candidate of an `OverloadedVar`, included) walk the
  # fields directly via this generator; `Term.free_vars` gives the free ones.
  seen: set[int] = set()
  stack: list[object] = [root]
  while stack:
    n = stack.pop()
    nid = id(n)
    if nid in seen:
      continue
    seen.add(nid)
    yield n
    if hasattr(n, '__dict__'):
      for v in vars(n).values():
        if isinstance(v, (list, tuple)):
          stack.extend(v)
        elif isinstance(v, dict):
          stack.extend(v.values())
        elif v is not None and not isinstance(v, (str, int, float, bool)):
          stack.append(v)


def _ast_mentions_any(node: AST, target_names: set[str]) -> bool:
  # AST traversal: does `node` reference any name in `target_names`?
  for n in _walk_ast(node):
    if isinstance(n, VarRef):
      if isinstance(n, OverloadedVar):
        if any(nm in target_names for nm in n.resolved_names):
          return True
      elif n.get_name() in target_names:
        return True
  return False


def _expand_would_progress(residual: Formula | Term, defs: Sequence[Term],
                           env: Env) -> bool:
  # Would running `expand_definitions` on `residual` with the same `defs`
  # actually change the formula? Used to gate the "unfold further" hint
  # so it doesn't fire when more expand wouldn't help -- e.g. when the
  # def is stuck because its arg is a free variable rather than a
  # constructor, or when the def has already fully unfolded.
  current = residual
  for var in defs:
    if not isinstance(var, VarRef):
      continue
    try:
      var = var.reduce(env)
    except Exception:
      continue
    if not isinstance(var, VarRef):
      continue
    if isinstance(var, OverloadedVar):
      candidate_names = var.resolved_names
    else:
      candidate_names = [var.get_name()]
    for var_name in candidate_names:
      if var_name not in env.dict:
        continue
      binding = env.dict[var_name]
      if binding.visibility == 'opaque' \
         and binding.module != env.get_current_module():
        continue
      rvar = ResolvedVar(var.location, var.typeof, var_name)
      try:
        rhs = env.get_value_of_term_var(rvar)
      except Exception:
        continue
      if rhs is None:
        continue
      try:
        new = current.substitute({rvar.name: rhs}).reduce(env)
      except Exception:
        continue
      if new != current:
        return True
      current = new
  return False


def _equation_marked_side(formula: Formula | None) -> str | None:
  # Return 'lhs' / 'rhs' if `formula` is an equation `L = R` whose single
  # mark sits on exactly one side (explicit, or implicit from `equations`).
  # Otherwise None.
  if count_marks(formula) != 1:
    return None
  match formula:
    case Call(_, _, rator, [side0, side1]) \
         if isinstance(rator, VarRef) and rator.get_name() == '=':
      marks0 = count_marks(side0)
      marks1 = count_marks(side1)
      if marks0 == 1 and marks1 == 0:
        return 'lhs'
      if marks0 == 0 and marks1 == 1:
        return 'rhs'
      return None
    case _:
      return None


def _marked_equation_other_side(
    formula: Formula,
) -> tuple[Term, str] | None:
  # If `formula` is an equation `L = R` with exactly one mark sitting on a
  # single side, return the *unmarked* side together with its human-readable
  # label ('left-hand side' / 'right-hand side'); otherwise None. Shared by the
  # `expand`/`replace` backward-mark hints, which both suggest wrapping the
  # unmarked side in `#...#`.
  side = _equation_marked_side(formula)
  if side is None:
    return None
  assert isinstance(formula, Call) and len(formula.args) == 2
  left, right = formula.args
  return (right, 'right-hand side') if side == 'lhs' \
      else (left, 'left-hand side')


def _defs_mentioned_in(node: AST, defs: Sequence[Term]) -> list[str]:
  # Display names of `defs` (VarRefs) that appear anywhere in `node`.
  result: list[str] = []
  for d in defs:
    if not isinstance(d, VarRef):
      continue
    if isinstance(d, OverloadedVar):
      targets = set(d.resolved_names)
    else:
      targets = {d.get_name()}
    if _ast_mentions_any(node, targets):
      display = base_name(d.get_name())
      if display not in result:
        result.append(display)
  return result


def expand_residual_hint(residual: Formula, defs: Sequence[Term], env: Env,
                         original: Formula | None = None) -> str:
  # When `expand f.` fails and `f` still appears in the residual goal,
  # tell the user the unfolding depth was too shallow. The common case
  # is a recursive function whose body re-introduces its own name; one
  # extra step (`expand f | f.` or `expand 2*f.`) finishes the proof.
  # Only fire when another expand pass would actually change the
  # residual -- otherwise the suggestion is misdirection (e.g. the
  # function is stuck on a variable arg and the real fix is `switch`).
  #
  # `original` is the pre-expansion formula (with marks intact). When it
  # is a marked equation -- explicit `#L# = R` or the implicit-LHS form
  # that `equations` blocks inject -- `expand` only ever rewrites the
  # marked side. Suggesting `N*expand` when the residual `f` lives on the
  # unmarked side is misleading: chaining more expands won't touch it.
  # In that case point the user at the `#...#` workaround instead (the
  # advice already produced by [[expand_backward_mark_hint]] when expand
  # itself fails -- #450).
  still_present = _defs_mentioned_in(residual, defs)
  if not still_present:
    return ''
  marked_side = _equation_marked_side(original) if original is not None else None
  if marked_side is not None and isinstance(residual, Call) \
     and isinstance(residual.rator, VarRef) \
     and residual.rator.get_name() == '=' \
     and len(residual.args) == 2:
    if marked_side == 'lhs':
      marked_residual = residual.args[0]
      unmarked_residual = residual.args[1]
      other_label = 'right-hand side'
    else:
      marked_residual = residual.args[1]
      unmarked_residual = residual.args[0]
      other_label = 'left-hand side'
    if _expand_would_progress(marked_residual, defs, env):
      return _chain_expand_msg(_defs_mentioned_in(marked_residual, defs)
                               or still_present)
    if _expand_would_progress(unmarked_residual, defs, env):
      unmarked_names = _defs_mentioned_in(unmarked_residual, defs) \
                       or still_present
      if len(unmarked_names) == 1:
        listed = '`' + unmarked_names[0] + '`'
      else:
        listed = ', '.join('`' + n + '`' for n in unmarked_names)
      return ('\nThe ' + other_label + ' contains ' + listed \
              + ', but `expand` only unfolds inside the marked subterm. ' \
              'Inside an `equations` block, the left-hand side of each step is ' \
              'implicitly marked. To unfold the ' + other_label \
              + ' instead, wrap that side in `#...#`:\n' \
              '\t# ' + str(unmarked_residual) + ' #')
    return ''
  if not _expand_would_progress(residual, defs, env):
    return ''
  return _chain_expand_msg(still_present)


def _chain_expand_msg(names: list[str]) -> str:
  if len(names) == 1:
    name: str = complete_name(names[0])
    return ('\nThe goal still contains `' + names[0] + '`. ' \
            'To unfold it again, chain another expand:\n' \
            '\texpand ' + name + ' | ' + name + '.\n' \
            'or equivalently\n' \
            '\texpand 2*' + name + '.')
  listed = ', '.join('`' + n + '`' for n in names)
  return ('\nThe goal still contains ' + listed + '. ' \
          'Chain another expand with `|` (e.g. `expand f | f.`) or use `N*f` to unfold further.')


def _collect_unfoldable_recfun_names(formula: Formula, env: Env) -> list[str]:
  # Walk `formula`; return display names of any `VarRef` whose binding is
  # a non-opaque recursive function (`recursive`, `generic recursive`,
  # `view recursive`). Used to name concrete `expand` targets in the
  # closed-goal hint below; we deliberately skip `define`/operator
  # bindings here -- `expand` accepts them, but the dominant beginner
  # trip-up is forgetting to unfold a `recursive` definition, and naming
  # only those keeps the hint focused.
  names: list[str] = []
  seen_names: set[str] = set()
  for n in _walk_ast(formula):
    if not isinstance(n, VarRef):
      continue
    if isinstance(n, OverloadedVar):
      candidates = list(n.resolved_names)
    else:
      candidates = [n.get_name()]
    for nm in candidates:
      if nm not in env.dict:
        continue
      binding = env.dict[nm]
      if not isinstance(binding, TermBinding):
        continue
      if not isinstance(binding.defn, (RecFun, GenRecFun)):
        continue
      if binding.visibility == 'opaque' \
         and binding.module != env.get_current_module():
        continue
      display = base_name(nm)
      if display in seen_names:
        continue
      seen_names.add(display)
      names.append(display)
  return names


def ground_goal_evaluate_hint(form_red: Formula, formula_red: Formula,
                              env: Env) -> str:
  # Fires when the user supplies `.` (proof of `true`) for a non-`true`
  # goal and that goal would actually evaluate to `true` once recursive
  # definitions are unfolded. Points the beginner at `evaluate` (and
  # names the unfoldable recursive functions, if any, for `expand`) so
  # the bare "proof of true vs. <complex goal>" error isn't a dead end.
  if not is_true(form_red):
    return ''
  if is_true(formula_red):
    return ''
  prev_reduce_all = get_reduce_all()
  prev_dont_reduce_opaque = get_dont_reduce_opaque()
  set_reduce_all(True)
  set_dont_reduce_opaque(True)
  try:
    fully_reduced = formula_red.reduce(env)
  except Exception:
    return ''
  finally:
    set_reduce_all(prev_reduce_all)
    set_dont_reduce_opaque(prev_dont_reduce_opaque)
  if not is_true(fully_reduced):
    return ''
  fns = _collect_unfoldable_recfun_names(formula_red, env)
  base = '\nThe goal is a closed term but is not yet reduced. Try `evaluate`'
  if not fns:
    return base + '.'
  if len(fns) == 1:
    return base + ', or `expand ' + fns[0] + '` to unfold the definition.'
  return base + ', or `expand ' + ' | '.join(fns) \
              + '` to unfold the definitions.'


def expand_backward_mark_hint(formula: Formula, var: Term, env: Env) -> str:
  # When `expand X` fails inside a marked equation `# L # = R` (or the
  # mirrored form), expand only saw the marked side. If unfolding X on
  # the *other* side would succeed, suggest wrapping that side in
  # `#...#`. This is the common newcomer trip-up in `equations` blocks,
  # where the LHS of each step is implicitly marked: an `expand` whose
  # unfolding belongs on the RHS fails with a confusing "could not find
  # a place to expand" error and no pointer at the mark form.
  other_side = _marked_equation_other_side(formula)
  if other_side is None:
    return ''
  other, other_label = other_side
  if not _expand_would_progress(other, [var], env):
    return ''
  display_name = name2str(var.get_name()) if isinstance(var, VarRef) \
                 else str(var)
  return ('\nThe ' + other_label + ' contains `' + display_name \
          + '`, but `expand` only unfolds inside the marked subterm. ' \
          'Inside an `equations` block, the left-hand side of each step is ' \
          'implicitly marked. To unfold the ' + other_label \
          + ' instead, wrap that side in `#...#`:\n' \
          '\t# ' + str(other) + ' #')


def replace_backward_mark_hint(formula: Formula, eq: Formula | AutoRewriteRule,
                               env: Env) -> str:
  # Mirror of `expand_backward_mark_hint` for the `replace` tactic: when
  # `replace eq` fails inside a marked equation `# L # = R` because the
  # eq's LHS doesn't appear on the marked side, but it *would* match on
  # the unmarked side, suggest wrapping that side in `#...#`.
  other_side = _marked_equation_other_side(formula)
  if other_side is None:
    return ''
  other, other_label = other_side
  try:
    reset_num_rewrites()
    rewrite_aux(formula.location, other, eq, env)
  except Exception:
    return ''
  if get_num_rewrites() == 0:
    return ''
  return ('\nThe ' + other_label + ' does contain a match, but `replace` ' \
          'only rewrites inside the marked subterm. Inside an `equations` ' \
          'block, the left-hand side of each step is implicitly marked. ' \
          'To rewrite the ' + other_label + ' instead, wrap that side in `#...#`:\n' \
          '\t# ' + str(other) + ' #')


def _single_marked_subject(loc: Meta, formula: Formula, num_marks: int,
                           find_mark_where: str, multi_mark_where: str) -> Formula:
  # A formula handed to `expand`/`replace` carries at most one mark. Given its
  # already-computed mark count, return the marked subterm when there is exactly
  # one mark, the formula unchanged when there is none, and raise an internal
  # error otherwise. The `*_where` labels keep the (should-never-fire)
  # internal-error text specific to each caller.
  if num_marks == 0:
    return formula
  if num_marks == 1:
    try:
      find_mark(formula)
      internal_error(loc, 'in ' + find_mark_where + ', find_mark failed on formula:\n\t' \
                     + str(formula))
    except MarkException as ex:
      return ex.subject
  internal_error(loc, 'in ' + multi_mark_where + ', formula contains more than one mark:\n\t' \
                 + str(formula))


def _normal_form_hint(tactic: str, written: Formula, normal: Formula,
                      applies: Callable[[Formula], bool],
                      given: Proof | None, later: bool = False) -> str:
  # For the error of a step that does not apply to a formula as written
  # (the goal, or the formula of ``given``): what the formula simplifies
  # to, and whether the step applies there. ``later`` says that earlier
  # equations of the same `replace` (definitions of the same `expand`)
  # produced the formula.
  if str(written) == str(normal):
    return ''
  msg = '\nThis formula simplifies to\n\t' + str(normal)
  if is_true(normal):
    return msg + '\nso there is nothing left to ' + tactic \
        + (': end the step with a period instead.' if given is None else '.')
  try:
    if applies(normal) and later and tactic == 'expand':
      return msg + '\nwhere the expand does apply: ' \
          + ('end the `expand` before this name, write `simplify`,'
             ' and expand this name in a new `expand`.' if given is None
             else 'expand this name in a separate step, `expand ... in simplify in ...`.')
    if applies(normal) and later:
      return msg + '\nwhere this equation does apply: write `simplify with` in place of' \
          ' `replace`, which simplifies after each equation' \
          + (', or put this equation in its own `replace` after a `simplify`.'
             if given is None else '.')
    if applies(normal):
      return msg + '\nwhere the ' + tactic + ' does apply: write ' \
          + ('`simplify` before the `' + tactic + '`.' if given is None
             else '`' + tactic + ' ... in simplify in ' + str(given) + '`.')
  except UserError:
    pass
  return msg

def expand_definitions(loc: Meta, formula: Formula, defs: Sequence[Term],
                       env: Env, given: Proof | None = None) -> Formula:
  # Unfold in the formula as written and leave the result as written
  # (#1458): no auto rules, no arithmetic, no logical simplification.
  # ``formula`` is the goal, or the formula of ``given``.
  num_marks = count_marks(formula)
  new_formula = _single_marked_subject(loc, formula, num_marks,
                                       'expand_definitions', 'expand')
  if get_verbose():
      print('expand definitions to formula: ' + str(new_formula))
  for i, var in enumerate(defs):
    if not env.term_var_is_defined(var):
      user_error(loc, f"Expected a term or a type variable when attempting to expand {var}." +\
                 f"\n\tIf {var} is a theorem or a lemma, you might want to use 'replace'")
    var = var.reduce(env)
    # it's a bit strange that RecDef's can find there way into defs -Jeremy

    if isinstance(var, VarRef):
      # `var` may be either an OverloadedVar (multi-candidate) or a
      # ResolvedVar (single chosen name). Normalize to a candidate list.
      if isinstance(var, OverloadedVar):
        candidate_names = var.resolved_names
      else:
        candidate_names = [var.get_name()]

      reducible_names = []
      for var_name in candidate_names:
          if var_name in env.dict.keys():
              binding = env.dict[var_name]
              if binding.visibility == 'opaque' \
                 and binding.module != env.get_current_module():
                if len(candidate_names) == 1:
                    user_error(loc, 'Cannot expand opaque definition of '
                          + base_name(var_name))
              else:
                reducible_names.append(var_name)

      def unfold(frm: Formula) -> tuple[Formula, bool]:
        reduced = False
        for var_name in reducible_names:
          if get_verbose():
              print('trying to expand definition of ' + var_name)
          rvar = ResolvedVar(var.location, var.typeof, var_name)
          rhs = env.get_value_of_term_var(rvar)
          if rhs == None:
              # A `postulate fun` has no definition; when the name is
              # overloaded, expand the other candidates instead.
              if len(reducible_names) == 1:
                  user_error(loc, 'could not find definition of ' + str(rvar))
          else:
              reset_reduced_defs()
              if get_verbose():
                  print('definition subst ' + rvar.name + ' => ' + str(rhs))
              with reducing_as_written():
                  frm = cast(Formula, frm.substitute({rvar.name: rhs})).reduce(env)
              if rvar.name in get_reduced_defs():
                  reduced = True
                  if get_verbose():
                      print('expanded definition ' + var_name)
        return frm, reduced

      unfolded, reduced_one = unfold(new_formula)
      if not reduced_one:
          user_error(loc, 'could not find a place to expand definition of ' \
                + name2str(var.name) \
                + ' in:\n' + '\t' + str(new_formula) \
                + _normal_form_hint('expand', new_formula, new_formula.reduce(env),
                                    lambda normal: unfold(normal)[1], given,
                                    later=i > 0) \
                + expand_backward_mark_hint(formula, var, env))
      new_formula = unfolded
      if get_verbose():
          print('new_formula = ' + str(new_formula))

  if num_marks == 0:
      return check_formula(new_formula, env)
  else:
      return check_formula(replace_mark(formula, new_formula), env)

def apply_rewrites(loc: Meta, formula: Formula, eqns: Sequence[Formula],
                   env: Env, *, sources: Sequence[Proof] | None = None,
                   simplify: bool = False,
                   given: Proof | None = None) -> Formula:
  # `replace`: each equation rewrites the formula as written (the goal,
  # or the formula of ``given``), and the result stays as written (#1458).
  # `simplify with` (``simplify``): the formula and the equations are
  # normalized first, and the result is too.
  # ``sources``, if provided, are the proofs of ``eqns``, for the warning
  # about an equation that an auto rule already handles.
  num_marks = count_marks(formula)
  new_formula = _single_marked_subject(loc, formula, num_marks,
                                       'apply_rewrites', 'rewrite')
  if simplify:
      new_formula = new_formula.reduce(env)

  def _auto_handled(i: int) -> None:
    if sources is not None:
      warning(sources[i].location,
              "warning: `" + str(sources[i]) + "` is handled automatically by an"
              " auto rule — drop it from the " + ('simplify' if simplify else 'replace')
              + " list (it states: " + str(eqns[i]) + ")")

  for i, eq in enumerate(eqns):
    if simplify:
        eq = eq.reduce(env)
        if is_true(eq):
            _auto_handled(i)
            continue
    if not is_equation(eq) and is_equation(normal := eq.reduce(env)):
        eq = normal   # e.g. an equation behind a `define` or a `fun` call
    if not is_equation(eq):
        msg = 'in replace, expected an equation, not:\n\t' + str(eq) \
              + '\n\twhile replacing ' \
              + ', '.join([str(e) for e in eqns])
        match eq:
            case IfThen(_, _, p, Bool(_, _, False)):
                msg += '\n\n`replace` only rewrites with equations of the form `a = b`.' \
                       '\nSince this hypothesis is `not P`, try `simplify with` instead,' \
                       '\nwhich substitutes\n\t' + str(p) + '\nwith `false` in the goal.'
            case _:
                msg += '\n\n`replace` only rewrites with equations of the form `a = b`.' \
                       '\nFor other boolean hypotheses, use `simplify with` instead.'
        user_error(loc, msg)
    def rewritten(frm: Formula, eq: Formula = eq) -> Formula | None:
        reset_num_rewrites()
        with reducing_as_written(not simplify):
            frm = rewrite_aux(loc, frm, eq, env)
        return frm if get_num_rewrites() > 0 else None
    result = rewritten(new_formula)
    if result is None and not simplify and is_equation(normal_eq := eq.reduce(env)):
        # The equation is often an instance of a theorem, which nobody
        # wrote: `thm[n, 1]` says `f(1 + 1)` where the goal says `f(2)`.
        result = rewritten(new_formula, normal_eq)
    if result is None:
        # Only now group the arguments of an associative operator in
        # other ways, so that a rewrite that matched before is unchanged:
        # `sqrt(n * n)` in `sqrt(m * m * (m * m))` (#1480).
        with assoc_splits():
          result = rewritten(new_formula)
    if result is None:
        (lhs, rhs) = split_equation(loc, eq, env)
        shown = new_formula if num_marks == 0 \
            else replace_mark(formula, Mark(loc, None, new_formula))
        msg = '\ncould not find any matches for\n\t' + str(lhs) \
              + '\nin\n\t' + str(shown) \
              + '\nwhile trying to replace using the below equation, left to right\n\t' + str(eq)
        if not simplify and is_true(eq.reduce(env)):
            # Not in the formula as written, and nothing to do in the
            # normal form: skip it (#922).
            _auto_handled(i)
            continue
        if not simplify:
            msg += _normal_form_hint('replace', new_formula, new_formula.reduce(env),
                                     lambda normal: rewritten(normal) is not None,
                                     given, later=i > 0)
        user_error(loc, msg + replace_backward_mark_hint(formula, eq, env))
    new_formula = result.reduce(env) if simplify else result

  if num_marks == 0:
      return new_formula
  else:
      return replace_mark(formula, new_formula)
