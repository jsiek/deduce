"""``Mark``-driven rewriting machinery used by ``replace``/``rewrite``.

Scope: the primitives that locate ``Mark`` nodes inside a formula, swap
them out for a replacement, and drive the formula-matching used by
``rewrite`` proofs. Includes ``count_marks``/``find_mark``/``MarkException``,
the overloaded ``replace_mark`` family, ``remove_mark``, the equation
``rewrite_aux``/``try_rewrite``/``formula_match`` engine, ``auto_rewrites``,
and the small module-level state (``default_mark_LHS`` toggle,
``num_rewrites`` counter, ``call_arity``/``call_head_name`` helpers used
to drive the matcher).

Goes here:
  * a new rewriting heuristic or matching primitive
  * any helper that operates over the ``Mark`` placeholder, the auto-rewrite
    cache, or the rewrite counter

Does NOT go here:
  * the ``Mark`` AST node itself (``terms``)
  * the proof rules that invoke rewriting (``proofs``); their checker
    logic lives in ``proof_checker`` / ``checker_*``
"""

from __future__ import annotations

import copy
from collections.abc import Iterator
from contextlib import contextmanager
from typing import TYPE_CHECKING

from .core import *
from .terms import *
from .proofs import *
from .declarations import *
from .env import *
from .literals import *

if TYPE_CHECKING:
    from .ops import callable_name, flatten_assoc, flatten_assoc_list, is_associative

_FormulaMatchNode = Term | Type | SwitchCase | RecFun | GenRecFun

############# Marks for controlling rewriting and definitions ##################

default_mark_LHS = True

def set_default_mark_LHS(b: bool) -> None:
  global default_mark_LHS
  default_mark_LHS = b
  
def get_default_mark_LHS() -> bool:
  global default_mark_LHS
  return default_mark_LHS

@dataclass
class MarkException(BaseException):
    subject: Term

def count_marks(formula: AST) -> int:
  match formula:
    case Mark(_, _, subject):
      return 1 + count_marks(subject)
    case TermInst(_, _, subject, _, _):
      return count_marks(subject)
    case Var() | OverloadedVar() | ResolvedVar():
      return 0
    case Bool(_, _, _) | Numeral(_, _, _):
      return 0
    case And(_, _, args):
      return sum([count_marks(arg) for arg in args])
    case Or(_, _, args):
      return sum([count_marks(arg) for arg in args])
    case IfThen(_, _, prem, conc):
      return count_marks(prem) + count_marks(conc)
    case All(_, _, _, _, frm2):
      return count_marks(frm2)
    case Some(_, _, _, frm2):
      return count_marks(frm2)
    case Call(_, _, rator, args):
      return count_marks(rator) + sum([count_marks(arg) for arg in args])
    case Switch(_, _, subject, cases):
      ls : list[int] = [count_marks(c) for c in cases]
      return count_marks(subject) + sum(ls)
    case SwitchCase(_, _, body):
      return count_marks(body)
    case RecFun(_, _, _, _, _, cases):
      return 0
    case GenRecFun(_, _, _, _, _, _, _, body, _):
      return 0
    case Conditional(_, _, cond, thn, els):
      return count_marks(cond) + count_marks(thn) + count_marks(els)
    case Lambda(_, _, _, body):
      return count_marks(body)
    case Generic(_, _, _, body):
      return count_marks(body)
    case TAnnote(_, _, subject, _):
      return count_marks(subject)
    case TLet(_, _, _, rhs, body):
      return count_marks(rhs) + count_marks(body)
    case Hole(_, _):
      return 0
    case Omitted(_, _):
      return 0
    case ArrayGet(_, _, arr, ind):
      return count_marks(arr) + count_marks(ind)
    case ArraySet(_, _, arr, pos, val):
      return count_marks(arr) + count_marks(pos) + count_marks(val)
    case Array(_, _, elements):
      return sum([count_marks(elt) for elt in elements])
    case MakeArray(_, _, subject):
      return count_marks(subject)
    case ArrayLength(_, _, subject):
      return count_marks(subject)
    case _:
      internal_error(formula.location, 'in count_marks function, unhandled ' + str(formula))

def find_mark(formula: AST) -> None:
  match formula:
    case Mark(_, _, subject):
      raise MarkException(subject)
    case TermInst(_, _, subject, _, _):
      find_mark(subject)
    case Var() | OverloadedVar() | ResolvedVar():
      pass
    case Bool(_, _, _) | Numeral(_, _, _):
      pass
    case And(_, _, args):
      for and_arg in args:
          find_mark(and_arg)
    case Or(_, _, args):
      for or_arg in args:
          find_mark(or_arg)
    case IfThen(_, _, prem, conc):
      find_mark(prem)
      find_mark(conc)
    case All(_, _, _, _, frm2):
      find_mark(frm2)
    case Some(_, _, _, frm2):
      find_mark(frm2)
    case Call(_, _, rator, args):
      find_mark(rator)
      for call_arg in args:
          find_mark(call_arg)
    case Switch(_, _, subject, cases):
      find_mark(subject)
      for c in cases:
          find_mark(c)
    case SwitchCase(_, _, body):
      find_mark(body)
    case RecFun(_, _, _, _, _, cases):
      pass
    case GenRecFun(_, _, _, _, _, _, _, body, _):
      pass
    case Conditional(_, _, cond, thn, els):
      find_mark(cond)
      find_mark(thn)
      find_mark(els)
    case Lambda(_, _, _, body):
      find_mark(body)
    case Generic(_, _, _, body):
      find_mark(body)
    case TAnnote(_, _, subject, _):
      find_mark(subject)
    case TLet(_, _, _, rhs, body):
      find_mark(rhs)
      find_mark(body)
    case Hole(_, _):
      pass
    case Omitted(_, _):
      pass
    case ArrayGet(_, _, arr, ind):
      find_mark(arr)
      find_mark(ind)
    case ArraySet(_, _, arr, pos, val):
      find_mark(arr)
      find_mark(pos)
      find_mark(val)
    case Array(_, _, elements):
      for elt in elements:
          find_mark(elt)
    case MakeArray(_, _, subject):
      find_mark(subject)
    case ArrayLength(_, _, subject):
      find_mark(subject)
    case _:
      internal_error(formula.location, 'in find_mark function, unhandled ' + str(formula))

@overload
def replace_mark(formula: Formula, replacement: Formula) -> Formula: ...

@overload
def replace_mark(formula: Formula, replacement: Term) -> Formula: ...

@overload
def replace_mark(formula: Term, replacement: Formula) -> Term: ...

@overload
def replace_mark(formula: Term, replacement: Term) -> Term: ...

@overload
def replace_mark(formula: SwitchCase, replacement: Term) -> SwitchCase: ...

def replace_mark(formula: Term | SwitchCase, replacement: Term) -> Term | SwitchCase:
  match formula:
    case Mark(loc2, tyof, subject):
      return replacement
    case TermInst(loc2, tyof, subject, tyargs, inferred):
      return TermInst(loc2, tyof, replace_mark(subject, replacement), tyargs, inferred,
                      dicts=formula.dicts, models=formula.models)
    case Var() | OverloadedVar() | ResolvedVar():
      return formula
    case Bool(loc2, tyof, _) | Numeral(loc2, tyof, _):
      return formula
    case And(loc2, tyof, args):
      return And(loc2, tyof, [replace_mark(and_arg, replacement) \
                              for and_arg in args])
    case Or(loc2, tyof, args):
      return Or(loc2, tyof, [replace_mark(or_arg, replacement) \
                             for or_arg in args])
    case IfThen(loc2, tyof, prem, conc):
      return IfThen(loc2, tyof, replace_mark(prem, replacement),
                    replace_mark(conc, replacement))
    case All(loc2, tyof, var, pos, frm2):
      return All(loc2, tyof, var, pos, replace_mark(frm2, replacement))
    case Some(loc2, tyof, vars, frm2):
      return Some(loc2, tyof, vars, replace_mark(frm2, replacement))
    case Call(loc2, tyof, rator, args):
      return Call(loc2, tyof, replace_mark(rator, replacement),
                  [replace_mark(arg, replacement) for arg in args])
    case Switch(loc2, tyof, subject, cases):
      return Switch(loc2, tyof, replace_mark(subject, replacement),
                    [replace_mark(c, replacement) for c in cases])
    case SwitchCase(loc2, pat, body):
      return SwitchCase(loc2, pat, replace_mark(body, replacement))
    case RecFun(_, _, typarams, _, _, cases):
      return formula
    case GenRecFun(_, _, _, _, _, _, _, body, _):
      return formula
    case Conditional(loc2, tyof, cond, thn, els):
      return Conditional(loc2, tyof, replace_mark(cond, replacement),
                         replace_mark(thn, replacement),
                         replace_mark(els, replacement))
    case Lambda(loc2, tyof, vars, body):
      return Lambda(loc2, tyof, vars, replace_mark(body, replacement))
    case Generic(loc2, tyof, typarams, body):
      return Generic(loc2, tyof, typarams, replace_mark(body, replacement))
    case TAnnote(loc2, typof, subject, typ):
      return TAnnote(loc2, typof, replace_mark(subject, replacement), typ)
    case TLet(loc2, tyof, var, rhs, body):
      return TLet(loc2, tyof, var, replace_mark(rhs, replacement),
                  replace_mark(body, replacement))
    case Hole(loc2, tyof):
      return formula
    case Omitted(loc2, tyof):
      return formula
    case ArrayGet(loc2, tyof, arr, ind):
      return ArrayGet(loc2, tyof, replace_mark(arr, replacement), replace_mark(ind, replacement))
    case ArraySet(loc2, tyof, arr, pos, val):
      return ArraySet(loc2, tyof, replace_mark(arr, replacement),
                      replace_mark(pos, replacement),
                      replace_mark(val, replacement))
    case Array(loc2, tyof, elements):
      return Array(loc2, tyof,
                   [replace_mark(elt, replacement) for elt in elements])
    case MakeArray(loc2, tyof, subject):
      return MakeArray(loc2, tyof, replace_mark(subject, replacement))
    case ArrayLength(loc2, tyof, subject):
      return ArrayLength(loc2, tyof, replace_mark(subject, replacement))
    case _:
      internal_error(formula.location, 'in replace_mark function, unhandled ' + str(formula))

def remove_mark(formula: Formula) -> Formula:
  num_marks = count_marks(formula)
  if num_marks == 0:
      return formula
  else:
        try:
            find_mark(formula)
            loc:Meta = formula.location
            internal_error(loc, 'in remove_mark, find_mark failed on formula:\n\t' + str(formula))
        except MarkException as ex:
            return replace_mark(formula, ex.subject)

def _link_location(loc: Meta, rhs: Term, reason: Proof) -> Meta:
    """Span ``rhs by reason`` so each link of an ``equations`` chain has
    its own source range (the ``lhs`` of a ``...`` link is the previous
    link's ``rhs``, so it can't anchor the start)."""
    start, end = rhs.location, reason.location
    if start.empty or end.empty:
        return loc
    meta = copy.copy(start)
    meta.end_line, meta.end_column = end.end_line, end.end_column
    meta.end_pos = end.end_pos
    return meta

def build_equations_proof(loc: Meta, eqs: list[tuple[Term, Term, Proof]]) -> Proof:
    """Fold a list of ``(lhs, rhs, reason)`` equation steps into a single
    proof, right to left, via transitivity. Shared by both parsers."""
    result: Proof | None = None
    for (lhs, rhs, reason) in reversed(eqs):
        num_marks = count_marks(lhs) + count_marks(rhs)
        if num_marks == 0 and get_default_mark_LHS():
            new_lhs: Term = Mark(loc, None, lhs)
        else:
            new_lhs = lhs
        eq_proof = PAnnot(_link_location(loc, rhs, reason),
                          mkEqualVar(loc, new_lhs, rhs), reason)
        if result == None:
            result = eq_proof
        else:
            result = PTransitive(loc, eq_proof, result)
    assert result is not None  # the equations grammar yields >= 1 step
    return result

num_rewrites = 0
rewrite_debug: bool = False
# True while the premise of a conditional auto rule is checked: only the
# unconditional rules are used then.
checking_premise: bool = False

def reset_num_rewrites() -> None:
    global num_rewrites
    num_rewrites = 0

def inc_rewrites() -> None:
    global num_rewrites
    num_rewrites = 1 + num_rewrites

def get_num_rewrites() -> int:
    global num_rewrites
    return num_rewrites

def _as_rule(loc: Meta, equation: Formula | AutoRewriteRule,
             env: Env) -> AutoRewriteRule:
  if isinstance(equation, AutoRewriteRule):
    return equation
  lhs, rhs = split_equation(loc, equation, env)
  return AutoRewriteRule(equation, equation_vars(equation), [], lhs, rhs)

@overload
def rewrite_aux(loc: Meta, formula: Formula, equation: Formula | AutoRewriteRule, env: Env,
                depth: int = -1) -> Formula: ...

@overload
def rewrite_aux(loc: Meta, formula: Term, equation: Formula | AutoRewriteRule, env: Env,
                depth: int = -1) -> Term: ...

@overload
def rewrite_aux(loc: Meta, formula: SwitchCase, equation: Formula | AutoRewriteRule, env: Env,
                depth: int = -1) -> SwitchCase: ...

def rewrite_aux(loc: Meta, formula: Term | SwitchCase, equation: Formula | AutoRewriteRule,
                env: Env, depth: int = -1) -> Term | SwitchCase:
  if depth == 0:
      return formula
  try:
    rhs = try_rewrite(loc, formula, equation, env)
    inc_rewrites()
    return rhs
  except MatchFailed:
    if get_verbose():
      print('\tno match')
    pass
  match formula:
    case TermInst(loc2, tyof, subject, tyargs, inferred):
      return TermInst(loc2, tyof, rewrite_aux(loc, subject, equation, env, depth - 1),
                      tyargs, inferred, dicts=formula.dicts,
                      models=formula.models)
    case OverloadedVar() | ResolvedVar() | Var():
      return formula
    case Bool(loc2, tyof, _) | Numeral(loc2, tyof, _):
      return formula
    case And(loc2, tyof, args):
      return And(loc2, tyof, [rewrite_aux(loc, arg, equation, env, depth - 1) for arg in args])
    case Or(loc2, tyof, args):
      return Or(loc2, tyof, [rewrite_aux(loc, arg, equation, env, depth - 1) for arg in args])
    case IfThen(loc2, tyof, prem, conc):
      return IfThen(loc2, tyof, rewrite_aux(loc, prem, equation, env, depth - 1),
                    rewrite_aux(loc, conc, equation, env, depth - 1))
    case All(loc2, tyof, var, pos, frm2):
      return All(loc2, tyof, var, pos, rewrite_aux(loc, frm2, equation, env, depth - 1))
    case Some(loc2, tyof, vars, frm2):
      return Some(loc2, tyof, vars, rewrite_aux(loc, frm2, equation, env, depth - 1))
    case Call(loc2, tyof, rator, args):
      assoc_name = callable_name(rator)
      is_assoc = assoc_name is not None \
          and is_associative(loc2, assoc_name, formula.typeof, env)
      if get_verbose():
          print('is_assoc? ' + str(is_assoc))
      if is_assoc:
          assert assoc_name is not None
          args = flatten_assoc_list(assoc_name, args)
      before = get_num_rewrites()
      new_rator = rewrite_aux(loc, rator, equation, env, depth - 1)
      new_args = [rewrite_aux(loc, arg, equation, env, depth - 1) for arg in args]
      if rewrite_debug and get_verbose():
          print('while trying to rewrite ' + str(formula) + '\n\twith equation ' + str(equation))
          print('new_args: ' + ', '.join([str(arg) for arg in new_args]))
      lhs = _as_rule(loc, equation, env).lhs
      # Matching is up to associativity, so the window is as wide as the
      # left-hand side with its parentheses dropped.
      if is_assoc and isinstance(lhs, Call) and callable_name(lhs.rator) == assoc_name:
          assert assoc_name is not None
          arity = len(flatten_assoc_list(assoc_name, lhs.args))
      else:
          arity = call_arity(lhs)
      if get_verbose():
          print('lhs = ' + str(lhs) + '\n\tarity: ' + str(arity)) 
      if is_assoc and len(new_args) > arity and arity > 1:
        # try to rewrite each arity-number of adjacent terms
        i = 0
        output_terms = []
        while i + arity <= len(new_args):
            call_args = new_args[i : i + arity]
            tmp = Call(loc2, tyof, new_rator, call_args)
            old_num_rewrites = get_num_rewrites()
            try:
               new_tmp = rewrite_aux(loc, tmp, equation, env, depth)
            except MatchFailed:
               new_tmp = tmp
            new_num_rewrites = get_num_rewrites()
            if new_num_rewrites == old_num_rewrites:
                if get_verbose():
                    print('replace using: ' + str(equation) \
                          + '\n\tdid not match: ' + str(tmp))
                output_terms.append(new_args[i])
                i = i + 1
            else:
                assert assoc_name is not None
                flat_tmp = flatten_assoc(assoc_name, new_tmp)
                if get_verbose():
                    print('rewrote: ' + str(tmp) + '\n\tinto: ' \
                          + ', '.join([str(a) for a in flat_tmp]))
                output_terms += flat_tmp
                i = i + arity
        if i < len(new_args):
            output_terms += new_args[i:]
        if get_as_written() and get_num_rewrites() == before:
            return formula   # nothing replaced: keep the parentheses
        if len(output_terms) > 1:
            return Call(loc2, tyof, new_rator, output_terms)
        else:
            return output_terms[0]
      elif get_as_written() and get_num_rewrites() == before:
        return formula
      else:
        return Call(loc2, tyof, new_rator, new_args)
  
    case Switch(loc2, tyof, subject, cases):
      return Switch(loc2, tyof, rewrite_aux(loc, subject, equation, env, depth - 1),
                    [rewrite_aux(loc, c, equation, env, depth - 1) for c in cases])
    case SwitchCase(loc2, pat, body):
      return SwitchCase(loc2, pat, rewrite_aux(loc, body, equation, env, depth - 1))
    case RecFun(loc, _, typarams, _, _, cases):
      return formula
    case GenRecFun(_, _, _, _, _, _, _, body, _):
      return formula
    case Conditional(loc2, tyof, cond, thn, els):
      return Conditional(loc2, tyof, rewrite_aux(loc, cond, equation, env, depth - 1),
                         rewrite_aux(loc, thn, equation, env, depth - 1),
                         rewrite_aux(loc, els, equation, env, depth - 1))
    case Lambda(loc2, tyof, vars, body):
      return Lambda(loc2, tyof, vars, rewrite_aux(loc, body, equation, env, depth - 1))
  
    case Generic(loc2, tyof, typarams, body):
      return Generic(loc2, tyof, typarams, rewrite_aux(loc, body, equation, env, depth - 1))
  
    case TAnnote(loc2, tyof, subject, typ):
      return TAnnote(loc, tyof, rewrite_aux(loc, subject, equation, env, depth - 1), typ)

    case ArrayGet(loc2, tyof, arr, ind):
      return ArrayGet(loc, tyof, rewrite_aux(loc, arr, equation, env, depth - 1),
                      rewrite_aux(loc, ind, equation, env, depth - 1))

    case ArraySet(loc2, tyof, arr, pos, val):
      return ArraySet(loc, tyof,
                      rewrite_aux(loc, arr, equation, env, depth - 1),
                      rewrite_aux(loc, pos, equation, env, depth - 1),
                      rewrite_aux(loc, val, equation, env, depth - 1))

    case Array(loc2, tyof, elements):
      return Array(loc, tyof,
                   [rewrite_aux(loc, elt, equation, env, depth - 1)
                    for elt in elements])

    case MakeArray(loc2, tyof, subject):
      return MakeArray(loc, tyof,
                       rewrite_aux(loc, subject, equation, env, depth - 1))

    case ArrayLength(loc2, tyof, subject):
      return ArrayLength(loc, tyof,
                         rewrite_aux(loc, subject, equation, env, depth - 1))

    case TLet(loc2, tyof, var, rhs, body):
      return TLet(loc2, tyof, var, rewrite_aux(loc, rhs, equation, env, depth - 1),
                  rewrite_aux(loc, body, equation, env, depth - 1))
  
    case Hole(loc2, tyof):
      return formula

    case Omitted(loc2, tyof):
      return formula
  
    case Mark(loc, tyof, subject):
      return Mark(loc, tyof, rewrite_aux(loc, subject, equation, env, depth - 1))
  
    case _:
      internal_error(loc, 'internal error in rewrite function, unhandled ' + str(formula))

# The rewrites in progress, outermost first: each term with the rule
# that rewrote it, while the result is being reduced. If a rule
# rewrites a term again while reducing its own result, then the
# rewriting never stops (#1391).
rewriting: tuple[tuple[Term | SwitchCase, AutoRewriteRule], ...] = ()

def try_rewrite(
    loc: Meta,
    formula: Term | SwitchCase,
    equation: Formula | AutoRewriteRule,
    env: Env,
) -> Term:
  rule = _as_rule(loc, equation, env)
  if rewrite_debug and get_verbose():
      print('try rewrite? ' + str(formula) + '\n\twith equation ' + str(rule.equation))
  matching: dict[str, Term] = {}
  formula_match(loc, rule.variables, rule.lhs, formula, matching, Env(),
                outer_env=env)
  if rule.on_literals:
      for v in rule.variables:
          t = matching.get(cast(VarRef, v).get_name())
          if isinstance(t, Term) and not isinstance(v.typeof, TypeType) \
             and not is_literal(t, env):
              match_failed(loc, lambda: 'not a literal: ' + str(t))
  for premise in rule.premises:
      instantiated = premise.substitute(matching)
      if not premise_holds(cast(Formula, instantiated), env):
          if rewrite_debug and get_verbose():
              print('\tpremise did not normalize to true: ' + str(instantiated))
          match_failed(
            loc,
            lambda: 'conditional rewrite premise did not normalize to true: '
                    + str(instantiated),
          )
      if rewrite_debug and get_verbose():
          print('\tpremise normalized to true: ' + str(instantiated))
  # print('rewriting using: ' + str(equation) + '\n' \
  #       + '\t' + str(formula) \
  #       + '\t==> ' + str(rhs.substitute(matching)) + '\n')
  if rewrite_debug and get_verbose():
      print('\tmatched LHS, rewriting to the RHS: ' + str(rule.rhs.substitute(matching)))
  global rewriting
  outer = rewriting
  for i, (seen, r) in enumerate(outer):
      if r is rule and seen == formula:
          _report_loop(outer[i:])
  rewriting = outer + ((formula, rule),)
  try:
      rhs = cast(Term, rule.rhs.substitute(matching))
      return rhs if get_as_written() else rhs.reduce(env)
  finally:
      rewriting = outer

def _report_loop(cycle: tuple[tuple[Term | SwitchCase, AutoRewriteRule], ...]) -> None:
  loop_rules = list({id(r): r for (_, r) in cycle}.values())
  names = [base_name(str(r.name)) for r in loop_rules]
  # Rules from different modules can share a name: say where each is.
  def where(r: AutoRewriteRule, name: str) -> str:
    loc = r.equation.location
    if names.count(name) < 2 or loc.empty:
      return ''
    return ' (' + str(getattr(loc, 'filename')) + ':' + str(loc.line) + ')'
  rules = ', '.join('`' + n + '`' + where(r, n) for (r, n) in zip(loop_rules, names))
  autos = ', '.join('`auto ' + n + '`' + where(r, n) for (r, n) in zip(loop_rules, names))
  terms = '\nto\n'.join('\t' + str(t) for (t, _) in cycle)
  start = cycle[0][0]
  # A static error, not a user error, so that the sites that catch a
  # user error to try something else do not hide the loop.
  if len(loop_rules) == 1:
    msg = 'the auto rule ' + rules + ' loops: it rewrites\n'
    fix = 'Remove ' + autos
  else:
    msg = 'the auto rules ' + rules + ' loop: they rewrite\n'
    fix = 'Remove one of ' + autos
  static_error(start.location,
               msg + terms + '\nand then back to\n\t' + str(start)
               + '\nso the rewriting never stops. ' + fix
               + ' and use `replace` where you need the equation.')

def premise_holds(premise: Formula, env: Env) -> bool:
    # Rewriting the premise is not a rewrite of the term: without restoring
    # the count, a premise that fails after a few rewrites would look like
    # progress to the fixed-point loop of `auto_rewrites`, which never ends.
    global num_rewrites, checking_premise
    saved = (num_rewrites, checking_premise, get_reduce_all(), get_eval_all(),
             get_dont_reduce_opaque())
    checking_premise = True
    try:
        with reducing_as_written(False):
            # Evaluate opaque functions here even when the caller keeps them
            # folded, as `assert` and `evaluate` do: `4/3 = 2` needs `frac`
            # (#1541).
            set_dont_reduce_opaque(False)
            result = full_reduce(premise, env)
            if not isinstance(result, Bool):
                # Evaluation is stuck, as on a membership in a set, which is
                # a function: the auto rules may decide it, with the opaque
                # definitions they are about kept folded.
                set_reduce_all(True)
                set_eval_all(False)
                set_dont_reduce_opaque(True)
                result = premise.reduce(env)
    finally:
        num_rewrites, checking_premise = saved[0], saved[1]
        set_reduce_all(saved[2])
        set_eval_all(saved[3])
        set_dont_reduce_opaque(saved[4])
    return is_true(result)

def head_step(term: Term, env: Env) -> Term | None:
    """One step of normalization at the top of ``term``, with its parts
    left as written (#1458): a `define ...;` unfolded, the call of a
    `fun` performed, or an `auto` rule applied. None if no step applies."""
    match term:
      case TLet():
        return term.reduceLets(env)
      case Call(_, _, Lambda(_, _, vars, body), args) if len(vars) == len(args):
        return cast(Term, body.substitute({x: arg for ((x, _), arg) in zip(vars, args)}))
    for eq in env.get_auto_rewrites(call_head_name(term)):
        try:
            with reducing_as_written():
                rhs = try_rewrite(term.location, term, eq, env)
        except MatchFailed:
            continue
        if eq.name is not None:
            record_implicit_use(eq.name)
        return rhs
    return None

# Whether `formula_match` tries every way of grouping the arguments of
# an associative operator, not only the first (see `assoc_splits`).
_assoc_splits_on = False

@contextmanager
def assoc_splits() -> Iterator[None]:
  """Match the arguments of an associative operator in every grouping.
  `replace` retries with this only when no match was found otherwise,
  so a rewrite that matched before rewrites the same subterm (#1480)."""
  global _assoc_splits_on
  old = _assoc_splits_on
  _assoc_splits_on = True
  try:
    yield
  finally:
    _assoc_splits_on = old

def formula_match(
    loc: Meta,
    vars: list[Term],
    pattern_frm: _FormulaMatchNode,
    frm: _FormulaMatchNode,
    matching: dict[str, Term],
    env: Env,
    numeric_literals: bool = False,
    outer_env: Env | None = None,
) -> None:
  # ``env`` is used for the fallback reduction-based equality check and
  # is intentionally an empty ``Env()`` from ``try_rewrite`` so heavy
  # definitions don't fire during matching. ``outer_env`` is the real
  # caller env, threaded through only for environment-derived metadata
  # such as associativity lookups.
  if outer_env is None:
      outer_env = env
  if rewrite_debug and get_verbose():
    print("formula_match:\n\t" + str(pattern_frm) + "\n\t" + str(frm) + "\n")
    print("\tin  " + ','.join([str(x) for x in vars]))
    print("\twith " + ','.join([x + ' := ' + str(f) for (x,f) in matching.items()]))
  match (pattern_frm, frm):
    # The operations a type application passes for a where clause
    # (#1282) must match too: instances with different operations are
    # different functions.
    case (TermInst(_, _, _, _, _, dicts=d1), _) \
        if d1 and not (isinstance(frm, TermInst) and len(frm.dicts) == len(d1)):
      match_failed(loc, lambda: str(frm) + " does not match " + str(pattern_frm))
    case (_, TermInst(_, _, _, _, _, dicts=d2)) \
        if d2 and not isinstance(pattern_frm, TermInst):
      match_failed(loc, lambda: str(frm) + " does not match " + str(pattern_frm))
    case (TermInst(_, _, subject1, tyargs1, _),
          TermInst(_, _, subject2, tyargs2, _)) \
          if len(tyargs1) == len(tyargs2):
      try:
        matching2 = dict(matching)
        for (t1,t2) in zip(tyargs1, tyargs2):
          formula_match(loc, vars, t1, t2, matching2, env,
                        numeric_literals, outer_env=outer_env)
        for (u1, u2) in zip(pattern_frm.dicts, frm.dicts):
          formula_match(loc, vars, u1, u2, matching2, env,
                        numeric_literals, outer_env=outer_env)
        formula_match(loc, vars, subject1, subject2, matching2, env,
                      numeric_literals, outer_env=outer_env)
        matching.clear()
        matching.update(matching2)
      except MatchFailed:
        formula_match(loc, vars, subject1, frm, matching, env,
                      numeric_literals, outer_env=outer_env)

    case (TermInst(_, _, subject, _, _), _):
      formula_match(loc, vars, subject, frm, matching, env,
                    numeric_literals, outer_env=outer_env)

    case (_, TermInst(_, _, subject, _, _)):
      formula_match(loc, vars, pattern_frm, subject, matching, env,
                    numeric_literals, outer_env=outer_env)

    case _ if isinstance(pattern_frm, VarRef) and isinstance(frm, VarRef) \
              and pattern_frm.get_name() == frm.get_name():
      pass
    case _ if isinstance(pattern_frm, VarRef) and pattern_frm in vars:
      tyvar_name = pattern_frm.get_name()
      if tyvar_name in matching.keys():
        formula_match(loc, vars, matching[tyvar_name], frm, matching, env,
                      numeric_literals, outer_env=outer_env)
      else:
        # A type variable is bound to a type argument, such as `Set<UInt>`.
        if not isinstance(frm, (Term, Type)):
          match_failed(loc, lambda: "formula: " + str(frm) + "\n"
                       + "does not match expected term: " + str(pattern_frm))
        if get_verbose():
            print("formula_match, " + base_name(tyvar_name) + ' := ' + str(frm))
        matching[tyvar_name] = cast(Term, frm)
        # The type variables in the type of a term variable are bound by
        # the type of its match: `a:T` matched with `n:UInt` gives
        # `T := UInt`, so that a `some x:T` on the right-hand side is
        # instantiated too (#1477). A mismatch here leaves them unbound;
        # the match itself decides.
        declared = next((v.typeof for v in vars
                         if isinstance(v, VarRef) and v.get_name() == tyvar_name), None)
        names = {v.get_name() for v in vars if isinstance(v, VarRef)}
        # (A type is a `Type`, or a `VarRef` such as `T` or `UInt`.)
        if isinstance(frm, Term) and isinstance(declared, (Type, VarRef)) \
           and frm.typeof is not None and declared.free_vars() & names:
          by_type = dict(matching)
          try:
            formula_match(loc, vars, declared.substitute(matching), frm.typeof,
                          by_type, env, numeric_literals, outer_env=outer_env)
            matching.update(by_type)
          except MatchFailed:
            pass
        
    case (Call(_, _, goal_rator, goal_rands),
          Call(loc3, tyof3, rator, rands)):
      if rewrite_debug and get_verbose():
          print("matching Call with Call\n\trator pattern: " + str(goal_rator) + '\n'\
                + '\trator formula: ' + str(rator))
      formula_match(loc, vars, goal_rator, rator, matching, env,
                    numeric_literals, outer_env=outer_env)
      # If the operator is associative, flatten both arg lists so a
      # parenthesized pattern like ``(a * b) * c`` matches the
      # flattened formula ``a * b * c`` regardless of how the user
      # grouped sub-products. Without this, ``replace eq in h`` could
      # fail when the equation LHS hadn't been auto-flattened by reduce.
      op_name = callable_name(rator)
      if op_name is not None \
         and is_associative(loc3, op_name, tyof3, outer_env):
          goal_rands = flatten_assoc_list(op_name, goal_rands)
          rands = flatten_assoc_list(op_name, rands)
      if len(rands) >= len(goal_rands):
        # With an associative operator, more arguments than the pattern
        # has are grouped: each pattern argument matches a run of them.
        # By default each takes one and the last the rest. Under
        # `assoc_splits()` the other runs are tried too, in order, so that
        # `n * n` matches `m * m * (m * m)`, flattened to four factors,
        # with `n := m * m` (#1480).
        def match_runs(goal_rands: list[Term], rands: list[Term],
                       matching: dict[str, Term]) -> None:
          if len(goal_rands) == 1:
            rand = rands[0] if len(rands) == 1 else Call(loc3, tyof3, rator, rands)
            formula_match(loc, vars, goal_rands[0].substitute(matching), rand,
                          matching, env, numeric_literals, outer_env=outer_env)
            return
          error: MatchFailed | None = None
          longest = len(rands) - len(goal_rands) + 1 if _assoc_splits_on else 1
          for i in range(1, longest + 1):
            rand = rands[0] if i == 1 else Call(loc3, tyof3, rator, rands[:i])
            trial = dict(matching)
            try:
              formula_match(loc, vars, goal_rands[0].substitute(trial), rand,
                            trial, env, numeric_literals, outer_env=outer_env)
              match_runs(goal_rands[1:], rands[i:], trial)
            except MatchFailed as e:
              error = error or e
              continue
            matching.clear()
            matching.update(trial)
            return
          assert error is not None
          raise error
        if goal_rands:
          match_runs(goal_rands, rands, matching)
      else:
        match_failed(loc, lambda: "formula: " + str(frm) + "\n"
                     + "does not match expected formula: " + str(pattern_frm))
        
    case (And(_, _, goal_args),
          And(loc3, tyof3, args)):
      for (goal_arg, arg) in zip(goal_args, args):
          new_goal_arg = goal_arg.substitute(matching)
          formula_match(loc, vars, new_goal_arg, arg, matching, env,
                        numeric_literals, outer_env=outer_env)
    case (Or(_, _, goal_args),
          Or(loc3, tyof3, args)):
      for (goal_arg, arg) in zip(goal_args, args):
          new_goal_arg = goal_arg.substitute(matching)
          formula_match(loc, vars, new_goal_arg, arg, matching, env,
                        numeric_literals, outer_env=outer_env)
    case (IfThen(_, _, goal_prem, goal_conc),
          IfThen(loc3, tyof3, prem, conc)):
      formula_match(loc, vars, goal_prem, prem, matching, env,
                    numeric_literals, outer_env=outer_env)
      new_goal_conc = goal_conc.substitute(matching)
      formula_match(loc, vars, new_goal_conc, conc, matching, env,
                    numeric_literals, outer_env=outer_env)
    case (All(var=(x1, t1), body=body1, where=None),
          All(var=(x2, t2), body=body2, where=None)):
      # Match under the quantifier, so that `all x:T. x ∈ A ⇔ x ∈ B`
      # binds `A` and `B` (#1457): rename the formula's variable to the
      # pattern's, and refuse a binding that mentions it.
      formula_match(loc, vars, t1, t2, matching, env,
                    numeric_literals, outer_env=outer_env)
      renamed = body2.substitute({x2: ResolvedVar(frm.location, t2, x1)})
      formula_match(loc, vars, body1.substitute(matching), renamed, matching, env,
                    numeric_literals, outer_env=outer_env)
      if any(x1 in v.free_vars() for v in matching.values()):
        match_failed(loc, lambda: "formula: " + str(frm) + "\n"
                     + "does not match expected formula: " + str(pattern_frm)
                     + "\nbecause a pattern variable would refer to the bound "
                     + base_name(x1))
    case (TypeInst(typ=head1, arg_types=args1), TypeInst(typ=head2, arg_types=args2)) \
        if len(args1) == len(args2):
      for (t1, t2) in zip([head1] + args1, [head2] + args2):
        formula_match(loc, vars, t1.substitute(matching), t2, matching, env,
                      numeric_literals, outer_env=outer_env)
    case (FunctionType(type_params=[], param_types=ps1, return_type=r1, where=None),
          FunctionType(type_params=[], param_types=ps2, return_type=r2, where=None)) \
        if len(ps1) == len(ps2):
      for (t1, t2) in zip(ps1 + [r1], ps2 + [r2]):
        formula_match(loc, vars, t1.substitute(matching), t2, matching, env,
                      numeric_literals, outer_env=outer_env)
    # UNDER CONSTRUCTION
    case _:
      red_pattern = pattern_frm.reduce(env)
      red_frm = frm.reduce(env)
      if numeric_literals:
        matched = formulas_equal_modulo_numeric_literals(red_pattern, red_frm)
      else:
        matched = red_pattern == red_frm
      if not matched:
          match_failed(loc, lambda: "formula: " + str(red_frm) + "\n"
                       + "does not match expected formula: " + str(red_pattern))

def call_arity(call: Term) -> int:
    match call:
      case Call(_, _, _, args):
        return len(args)
      case _:
        return 1 #raise Exception('call_arity: not a call ' + str(call))

def call_head_name(term: Term) -> str | None:
    match term:
      case Call(_, _, rator, _):
          name = callable_name(rator)
          return base_name(name) if name is not None else None
      case _:
          return None
    
def eager_rewrite(term: Call, env: Env) -> Term | None:
    """``term`` rewritten before its arguments are reduced, by an auto rule
    whose left side takes an argument apart by a function that has auto
    rules of its own and that the argument, as written, is a call of:
    `B ∈ power_set(A)` on `{1} ∈ 𝒫({1, 2, 3, 4, 5, 6})`, before
    `power_set_insert` expands `𝒫` of the listed set into its 64 subsets
    (#1518). Not for an associative function such as `+`: its arguments
    are regrouped as they are reduced, and a rule for `x + y < x + z`
    would see them as written. The arguments of such a call are reduced
    first, so that `A` in `has_card(𝒫(A), 32)` unfolds to the set it is
    defined as (#1535). Not for a rule whose right side has a quantifier,
    which reduction cannot decide: `member_image_equal` would turn
    `2 ∈ {x + 1 | x ∈ {1, 5}}` into `some x. ...` before `image_insert`
    lists the image as `{2, 6}` (#1533). None if no such rule applies."""
    if get_as_written():
        return None
    def quantified(t: AST) -> bool:
        return isinstance(t, (Some, All)) or any(quantified(c) for c in t._children())
    def takes_apart(p: Term, a: Term) -> bool:
        if not (isinstance(p, Call) and isinstance(a, Call)):
            return False
        h = call_head_name(a)
        name = callable_name(a.rator)
        return h is not None and name is not None and call_head_name(p) == h \
            and env.has_auto_rewrites(h) \
            and not is_associative(a.location, name, a.typeof, env)
    reduced: dict[int, Term] = {}
    def inner_reduced(i: int, a: Call) -> Term:
        if i not in reduced:
            reduced[i] = Call(a.location, a.typeof, a.rator,
                              [x.reduce(env) for x in a.args])
        return reduced[i]
    for eq in env.get_auto_rewrites(call_head_name(term)):
        if eq.premises and checking_premise:
            continue
        lhs = eq.lhs
        if not (isinstance(lhs, Call) and len(lhs.args) == len(term.args)):
            continue
        apart = [takes_apart(p, a) for p, a in zip(lhs.args, term.args)]
        if not any(apart) or quantified(eq.rhs):
            continue
        args = [inner_reduced(i, cast(Call, a)) if apart[i] else a
                for i, a in enumerate(term.args)]
        current = get_num_rewrites()
        new = rewrite_aux(term.location,
                          Call(term.location, term.typeof, term.rator, args),
                          eq, env, 1)
        if current < get_num_rewrites():
            if eq.name is not None:
                record_implicit_use(eq.name)
            return new
    return None

def literal_member(term: Call, env: Env) -> Bool | None:
    """``term``, a call of Set's `∈` on a listed set whose comparisons with
    the element are each decided as `=` decides them, computed: what
    `member_insert_equal` and `empty_member_false` give, one comparison per
    listed element, as in `pair(1, 2) ∈ {pair(1, 1), pair(1, 2)}`. Deciding
    `has_card` of a listed set asks it of each element (#1519). None if a
    comparison is not decided, or ``term`` is not such a call."""
    rator = term.rator.subject if isinstance(term.rator, TermInst) else term.rator
    if not isinstance(rator, VarRef):
        return None
    binding = env.dict.get(rator.get_name())
    if not (isinstance(binding, TermBinding) and binding.module == 'Set'
            and base_name(rator.get_name()) == '∈' and len(term.args) == 2):
        return None
    x, rest = term.args
    found = False
    while not found and isinstance(rest, Call) and len(rest.args) == 2 \
          and call_head_name(rest) == 'insert':
        if rest.args[0] == x:
            found = True
        elif not constructor_conflict(rest.args[0], x, env):
            return None
        rest = rest.args[1]
    if not found and call_head_name(rest) != 'empty_set':
        return None
    for eq in env.get_auto_rewrites(call_head_name(term)):
        if eq.name is not None \
           and base_name(eq.name) in ('member_insert_equal', 'empty_member_false'):
            record_implicit_use(eq.name)
    return Bool(term.location, BoolType(term.location), found)

def auto_rewrites(term: Term, env: Env) -> Term:
    # Iterate until we can't rewrite anymore (to a fixed point)
    while not get_as_written():
        current = get_num_rewrites()
        # Grab all the equations that are applicable to the head constructor
        equations = env.get_auto_rewrites(call_head_name(term))
        # Rewrite using the first equation that matches
        for eq in equations:
            if eq.premises and checking_premise:
                continue
            # A call, such as `cnt(m_one(x))(x)`, matches only a call: not
            # the variables and literals that every reduction meets.
            if isinstance(eq.lhs, Call) and not isinstance(term, (Call, TermInst)):
                continue
            current_eq = get_num_rewrites()
            term = rewrite_aux(term.location, term, eq, env, 1)
            if current_eq < get_num_rewrites():
               if eq.name is not None:
                 record_implicit_use(eq.name)
               break
        if current == get_num_rewrites():
            break
    return term        
