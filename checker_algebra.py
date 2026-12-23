"""The `algebra` tactic: ring normalization (#1190) over the types that
model ``CommSemiring``, ``CommRing``, or ``Field`` (lib/Algebra.pf,
lib/Ring.pf), and linear arithmetic (#1189) over the types that model
``LinearArith`` (lib/Linear.pf).

The tactic is untrusted search; the checker's own instantiation and
reduction do the proof.

An equation whose sides are equal polynomials is proved by ring
normalization: read each side as an ``RExpr`` over atoms (the maximal
subterms that are not sums, products, constants, powers with a UInt
literal exponent, or, in a ring, differences and negations), instantiate
``ring_prove`` (in a ring) or ``semiring_prove`` at the goal's type,
evaluate its premise, that the normal forms are equal, to ``true``, and
reduce its conclusion to the goal, unfolding only the denotation of
lib/Ring.pf. In a field (#1322), an equation with inverses, quotients,
or fraction constants is proved by ``field_prove`` instead, whose
second premise, that the inverted factors are nonzero, reduces to side
conditions proved from the givens.

Otherwise, linear arithmetic:

1. Read the goal and the givens (with any ``with`` facts) as linear
   facts ``a ≤ b``, ``a < b``, ``a = b`` over the goal's type, writing
   each side as a ``Lin`` expression over atoms (the maximal subterms
   that are not sums, differences, negations, multiples by a constant,
   or constants).
2. Find a certificate by Fourier-Motzkin elimination: coefficients for
   the facts (and for ``0 < unit``, and the negated goal) whose
   combination is ``0 < 0``.
3. Instantiate ``lin_prove``, ``lin_disprove``, or ``lin_refute`` at the
   goal's type, the facts the certificate uses (and their atoms), and
   the certificate, and reduce it, unfolding only the definitions of
   lib/Linear.pf. The certificate
   check reduces to ``true``, and the facts and conclusion to the givens
   and the goal as the user wrote them; anything else is an error.

At the types that model ``DiscreteOrderedSemiring`` instead (UInt and
Int, #1458), the sides are polynomials (``RExpr``) whose monomials are
the unknowns, a strict ``a < b`` is read as ``a + 1 ≤ b``, and the
theorems are ``dlin_prove_le`` and its neighbors (``_check_discrete``).
An unknown `n ∸ m` comes with `m + (n ∸ m) = n` when `m ≤ n` follows
from the givens (``_monus_equations``).
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass
from fractions import Fraction
from math import gcd, lcm
from typing import Any, Callable, cast

from abstract_syntax import (
    DISCRETE_DEFS, LINEAR_DEFS, RING_DEFS, AST, AlgebraGoal, AllElim, AllElimTypes, And,
    AutoRewriteRule, Bool, Call, equation_vars, split_equation,
    ConceptRef, Env, Formula, FunctionType, IfThen, OverloadedVar, PVar, Proof,
    ResolvedVar, Term, TermBinding, TermInst, Type, Var, VarRef, base_name, full_reduce,
    get_dont_reduce_opaque, get_reduce_only, get_unfold_depth,
    isUInt, mkEqual, reducing_as_written,
    mkIntLit, mkNumeral, remove_mark, rewrite_aux,
    set_dont_reduce_opaque, set_reduce_only, set_unfold_depth, uintToInt,
)
from checker_concepts import find_model
from checker_types import type_synth_term
from error import UserError, user_error
from flags import record_implicit_use
from lark.tree import Meta

# A linear expression, mirroring `Lin` in lib/Linear.pf:
#   ('var', i)  ('const', q, term)  ('zero',)  ('add', a, b)  ('sub', a, b)
#   ('neg', a)  ('scale', q, term, a)
# where ``term`` is the user's Rat literal for ``q`` (None: build one).
Lin = tuple[Any, ...]

# A linear form: the coefficient of each atom, with UNIT for `unit`.
UNIT = -1
Form = dict[int, Fraction]


def _name(t: Term) -> str | None:
  if isinstance(t, TermInst):
    t = t.subject
  if isinstance(t, VarRef):
    return cast(str, base_name(t.get_name()))
  return None


def _call(t: Term) -> tuple[str, list[Term]] | None:
  if isinstance(t, Call) and (n := _name(t.rator)) is not None:
    return n, t.args
  return None


def _int_value(t: Term) -> int | None:
  """The value of a UInt or Int literal (such as `-2`, the negation of a
  UInt literal)."""
  if isUInt(t):
    return cast(int, uintToInt(t))
  match _call(t):
    case ('pos', [u]) if isUInt(u):
      return cast(int, uintToInt(u))
    case ('negsuc', [u]) if isUInt(u):
      return -cast(int, uintToInt(u)) - 1
    case ('-', [u]) if (v := _int_value(u)) is not None:
      return -v
  return None


def _literal(t: Term) -> Fraction | None:
  """The value of a rational, real, or angle literal: ``rat(n)``,
  ``frac(n, d)``, ``real(n)``, ``real(q)``, ``deg(n)``, or ``deg(q)``."""
  match _call(t):
    case ('rat', [n]):
      v = _int_value(n)
      return None if v is None else Fraction(v)
    case ('frac', [n, d]):
      a, b = _int_value(n), _int_value(d)
      if a is None or b is None:
        return None
      return Fraction(0) if b == 0 else Fraction(a, b)
    case ('real' | 'deg', [x]):
      v = _int_value(x)
      return Fraction(v) if v is not None else _literal(x)
  return None


def _is_rat(t: Term) -> bool:
  return isinstance(t.typeof, VarRef) and base_name(t.typeof.get_name()) == 'Rat'


def _uint_lit(t: Term) -> int | None:
  """The value of a UInt literal, as written or evaluated."""
  return cast(int, uintToInt(t)) if isUInt(t) else None


def _ring_const(t: Term) -> Lin | None:
  """``t`` as a constant of lib/Ring.pf, ``('const', n, lit)`` with ``lit``
  the UInt literal for ``n`` (or None to build one), possibly negated:
  ``2``, ``+2``, ``-2``, ``rat(+2)``, ``real(+2)``, or the ring's
  ``zero`` or ``one``."""
  if (v := _uint_lit(t)) is not None:
    return ('const', v, t)
  match _call(t):
    case ('pos', [u]) if (v := _uint_lit(u)) is not None:
      return ('const', v, u)
    case ('negsuc', [u]) if (v := _uint_lit(u)) is not None:
      return ('neg', ('const', v + 1, None))
    case ('-', [u]) if (v := _uint_lit(u)) is not None:
      # An Int literal such as `-2` written as the negation of a UInt
      # literal.
      return ('neg', ('const', v, u))
    case ('rat' | 'real', [i]) if (c := _call(i)) is not None \
        and c[0] in ('pos', 'negsuc', '-'):
      return _ring_const(i)
    case ('rat' | 'real', [u]) if (v := _uint_lit(u)) is not None:
      # A UInt literal in Rat or Real, as `rat(4)` where a mixed
      # equation `rat(n) = 4` has its sides made Rat (#1496).
      return ('const', v, u)
  match _name(t):
    case 'zero':
      return ('zero',)
    case 'one':
      return ('one',)
  return None


def _frac_literal(n: Term, d: Term) -> Lin | None:
  """The fraction constant ``frac(n, d)``, ``('frac', n, d)`` for Nat
  values, possibly negated, if ``n`` and ``d`` are literals and ``d`` is
  positive."""
  a, b = _int_value(n), _int_value(d)
  if a is None or b is None or b <= 0:
    return None
  return ('neg', ('frac', -a, b)) if a < 0 else ('frac', a, b)


class _Reifier:
  """Reads terms as ``Lin`` or ``RExpr`` expressions, numbering the
  atoms."""

  def __init__(self, subtract: bool = False, divide: bool = False,
               embed: bool = False) -> None:
    # In ``ring``: whether differences and negations (in a ring), and
    # inverses and quotients (in a field), are normalized, and whether
    # the embeddings `real` and `rat` are read through (``embedded``).
    self.subtract, self.divide, self.embed = subtract, divide, embed
    self.atoms: list[Term] = []

  def atom(self, t: Term) -> Lin:
    for i, a in enumerate(self.atoms):
      if a == t:
        return ('var', i)
    self.atoms.append(t)
    return ('var', len(self.atoms) - 1)

  def lin(self, t: Term) -> Lin:
    q = _literal(t)
    if q is not None:
      return ('const', q, t if _is_rat(t) else None)
    match _call(t):
      case ("+", [a, *bs]) if bs:
        # A sum may be flattened by associativity (as `replace` leaves it).
        e = self.lin(a)
        for b in bs:
          e = ('add', e, self.lin(b))
        return e
      case ("-", [a, b]):
        return ('sub', self.lin(a), self.lin(b))
      case ("-", [a]):
        return ('neg', self.lin(a))
      case ("*", [c, a, *bs]) if (q := _literal(c)) is not None:
        # In a flattened product `c * a * b`, the factor after `c` is
        # the product `a * b`.
        rest = a if not bs else Call(t.location, t.typeof,
                                     cast(Call, t).rator, [a, *bs])
        return ('scale', q, c if _is_rat(c) else None, self.lin(rest))
    return self.atom(t)

  def ring(self, t: Term) -> Lin:
    """``t`` as an ``RExpr`` of lib/Ring.pf: ('var', i), ('zero',),
    ('one',), ('const', n, lit), ('add', a, b), ('mul', a, b), ('pow', a,
    k, lit) for the UInt literal ``lit`` of value ``k``, in a ring (not a
    semiring) ('sub', a, b) and ('neg', a), and in a field ('inv', a) and
    ('div', a, b). Sums and products may be flattened by
    associativity."""
    if (c := _ring_const(t)) is not None and (self.subtract or c[0] != 'neg'):
      return c
    match _call(t):
      case ("+" | "*" as op, [a, *bs]) if bs:
        e = self.ring(a)
        for b in bs:
          e = ('add' if op == '+' else 'mul', e, self.ring(b))
        return e
      case ("-", [a, b]) if self.subtract:
        return ('sub', self.ring(a), self.ring(b))
      case ("-", [a]) if self.subtract:
        return ('neg', self.ring(a))
      case ('frac', [n, d]) if self.divide and (c := _frac_literal(n, d)):
        return c
      case ('real', [q]) if self.divide and (c := _call(q)) is not None \
          and c[0] == 'frac' and (f := _frac_literal(*c[1])):
        return f
      case ("/", [a, b]) if self.divide:
        return ('div', self.ring(a), self.ring(b))
      case ("inv", [a]) if self.divide:
        return ('inv', self.ring(a))
      case ("^", [a, k]) if isUInt(k) and uintToInt(k) <= _MAX_EXPONENT:
        e = ('pow', self.ring(a), uintToInt(k), k)
        if all(len(_poly(p, True)) <= _MAX_TERMS for p in _frac(e)):
          return e
      case ('real' | 'rat' | 'pos', [x]) if self.embed \
          and (through := self.embedded(t, x)) is not None:
        return through
    return self.atom(t)

  def embedded(self, t: Term, x: Term) -> Lin | None:
    """``t``, the embedding ``real(x)`` or ``rat(x)`` of a sum, product,
    or (from Int or Rat) difference or negation, or (from Rat) quotient
    or inverse, as that operation on the embeddings of its operands:
    `real(a * d + c * b)` is `real(a) * real(d) + real(c) * real(b)`
    (#1453). Reducing the instance's conclusion folds the embeddings
    back (by the auto rules of lib/RealLit.pf, such as
    `real(n) * real(m) = real(n * m)`), so it still matches the goal.
    Nothing folds a power `real(x) ^ 2`, so it stays an atom; but
    `int_pow_pos` folds `pos(x) ^ 2`, so `pos(x ^ 2)` is read through."""
    def emb(y: Term) -> Lin:
      return self.ring(Call(t.location, t.typeof, cast(Call, t).rator, [y]))
    ty = _name(x.typeof) if x.typeof is not None else None
    match _call(x):
      case ("+" | "*" as op, [a, *bs]) if bs and all(y.typeof == x.typeof for y in [a, *bs]):
        e = emb(a)
        for b in bs:
          e = ('add' if op == '+' else 'mul', e, emb(b))
        return e
      case ("-", [a, b]) if self.subtract and ty in ('Int', 'Rat') \
          and a.typeof == b.typeof == x.typeof:
        return ('sub', emb(a), emb(b))
      case ("-", [a]) if self.subtract and ty in ('Int', 'Rat') and a.typeof == x.typeof:
        return ('neg', emb(a))
      case ("/", [a, b]) if self.divide and ty == 'Rat' and a.typeof == b.typeof == x.typeof:
        return ('div', emb(a), emb(b))
      case ("inv", [a]) if self.divide and ty == 'Rat' and a.typeof == x.typeof:
        return ('inv', emb(a))
      case ("^", [a, k]) if _name(cast(Call, t).rator) == 'pos' \
          and a.typeof == x.typeof and isUInt(k) and uintToInt(k) <= _MAX_EXPONENT:
        # `pos(a ^ k)` is `pos(a) ^ k`, which `int_pow_pos` folds back (#1534).
        e = ('pow', emb(a), uintToInt(k), k)
        if len(_poly(e, True)) <= _MAX_TERMS:
          return e
    return None


# lib/Ring.pf multiplies out a power one factor at a time, so a power
# with a larger exponent, or whose expansion has more monomials, is left
# as an atom: checking `x ^ 200 * y = y * x ^ 200` takes 2.6 seconds,
# and `(x - y) ^ 20 = (y - x) ^ 20` (21 monomials) 7 seconds.
_MAX_EXPONENT = 256
_MAX_TERMS = 16

# The number types.
_NUMBERS = ('UInt', 'Int', 'Rat', 'Real')


# A polynomial: the coefficient of each monomial, a monomial being the
# exponents of the atoms (without trailing zeros), as in lib/Ring.pf.
Poly = dict[tuple[int, ...], Fraction]


def _poly(e: Lin, unsigned: bool = False) -> Poly:
  """The polynomial of ``e``; if ``unsigned``, with each `-` read as `+`,
  which bounds the monomials lib/Ring.pf computes along the way. Nothing
  cancels then, so a power stops expanding past ``_MAX_TERMS``."""
  match e:
    case ('var', i):
      return {(0,) * i + (1,): Fraction(1)}
    case ('zero',):
      return {}
    case ('one',):
      return {(): Fraction(1)}
    case ('const', c, _):
      return {(): Fraction(abs(c) if unsigned else c)} if c else {}
    case ('add', a, b):
      return _plus(_poly(a, unsigned), _poly(b, unsigned), 1)
    case ('sub', a, b):
      return _plus(_poly(a, unsigned), _poly(b, unsigned), 1 if unsigned else -1)
    case ('neg', a):
      return _plus({}, _poly(a, unsigned), 1 if unsigned else -1)
    case ('mul', a, b):
      return _times(_poly(a, unsigned), _poly(b, unsigned))
    case ('pow', a, k, _):
      pa = _poly(a, unsigned)
      out: Poly = {(): Fraction(1)}
      for _ in range(k):
        out = _times(pa, out)
        if unsigned and len(out) > _MAX_TERMS:
          break
      return out
  raise ValueError(e)


def _times(p: Poly, q: Poly) -> Poly:
  out: Poly = {}
  for (m, c), (n, d) in itertools.product(p.items(), q.items()):
    mn = tuple(i + j for i, j in itertools.zip_longest(m, n, fillvalue=0))
    out = _plus(out, {mn: c * d}, 1)
  return out


# The fraction of an expression, as `field_frac` of lib/Ring.pf computes
# it (the checker passes the side conditions, which lib/Ring.pf compares
# with `field_conds`, so the two must agree).
_ONE: Lin = ('one',)


def _fmul(a: Lin, b: Lin) -> Lin:
  return b if a == _ONE else a if b == _ONE else ('mul', a, b)


def _frac(e: Lin) -> tuple[Lin, Lin]:
  match e:
    case ('add' | 'sub' as op, a, b):
      (na, da), (nb, db) = _frac(a), _frac(b)
      return (op, _fmul(na, db), _fmul(nb, da)), _fmul(da, db)
    case ('neg', a):
      na, da = _frac(a)
      return ('neg', na), da
    case ('mul', a, b):
      (na, da), (nb, db) = _frac(a), _frac(b)
      return _fmul(na, nb), _fmul(da, db)
    case ('pow', a, k, t):
      na, da = _frac(a)
      return ('pow', na, k, t), ('pow', da, k, t)
    case ('inv', a):
      na, da = _frac(a)
      return da, na
    case ('div', a, b):
      (na, da), (nb, db) = _frac(a), _frac(b)
      return _fmul(na, db), _fmul(da, nb)
    case ('frac', n, d):
      return ('const', n, None), ('const', d, None)
  return e, _ONE


def _factors(e: Lin) -> list[Lin]:
  match e:
    case ('mul', a, b):
      return _factors(a) + _factors(b)
    case ('pow', a, k, _):
      return [] if k == 0 else _factors(a)
    case ('neg', a):
      return _factors(a)
  return [] if e == _ONE else [e]


def _conds(e: Lin) -> list[Lin]:
  """The expressions that must be nonzero, as `field_conds`."""
  match e:
    case ('inv', a):
      return _factors(_frac(a)[0]) + _conds(a)
    case ('div', a, b):
      return _factors(_frac(b)[0]) + _conds(a) + _conds(b)
    case ('frac', _, d):
      return [('const', d, None)]
    case (_, *args):
      return [c for a in args if isinstance(a, tuple) for c in _conds(a)]
  raise ValueError(e)


def _divides(e: Lin) -> bool:
  return e[0] in ('inv', 'div', 'frac') or any(isinstance(a, tuple) and _divides(a)
                                       for a in e[1:])


def _show_poly(p: Poly, atoms: list[Term]) -> str:
  out = ''
  for m in sorted(p, key=lambda m: (-sum(m), [-k for k in m])):
    factors = [str(atoms[i]) + ('^' + str(k) if k > 1 else '')
               for i, k in enumerate(m) if k]
    c = abs(p[m])
    term = '·'.join(([str(c)] if c != 1 or not factors else []) + factors)
    out += (' - ' if p[m] < 0 else ' + ') + term if out \
        else ('-' if p[m] < 0 else '') + term
  return out or '0'


def form(e: Lin) -> Form:
  """The linear form of ``e``."""
  match e:
    case ('var', i):
      return {i: Fraction(1)}
    case ('const', q, _):
      return {UNIT: q} if q else {}
    case ('zero',):
      return {}
    case ('add', a, b):
      return _plus(form(a), form(b), 1)
    case ('sub', a, b):
      return _plus(form(a), form(b), -1)
    case ('neg', a):
      return _plus({}, form(a), -1)
    case ('scale', q, _, a):
      return _plus({}, form(a), q)
  raise ValueError(e)


def _plus[K](f: dict[K, Fraction], g: dict[K, Fraction],
             c: Fraction | int) -> dict[K, Fraction]:
  out = dict(f)
  for (k, v) in g.items():
    out[k] = out.get(k, Fraction(0)) + c * v
    if out[k] == 0:
      del out[k]
  return out


################ Fourier-Motzkin ################

@dataclass
class _Row:
  # form ≥ 0, or form > 0 when strict; cert gives the coefficient of
  # each fact in the combination that derives it.
  form: dict[Any, Fraction]
  strict: bool
  cert: dict[int, Fraction]


MAX_ROWS = 4000


def certificate(facts: list[tuple[str, dict[Any, Fraction]]]) -> list[Fraction] | None:
  """Coefficients for ``facts``, each ``(rel, d)`` saying of the linear
  form ``d`` that ``0 ≤ d`` (le), ``0 < d`` (lt), or ``0 = d`` (eq),
  whose combination of the forms is zero, nonnegative for the
  inequalities and positive for some strict one; None if there are
  none."""
  rows: list[_Row] = []
  for i, (rel, d) in enumerate(facts):
    rows.append(_Row(d, rel == 'lt', {i: Fraction(1)}))
    if rel == 'eq':
      rows.append(_Row(_plus({}, d, -1), False, {i: Fraction(-1)}))
  while True:
    for r in rows:
      if not r.form and r.strict:
        return [r.cert.get(i, Fraction(0)) for i in range(len(facts))]
    rows = [r for r in rows if r.form]
    variables = {v for r in rows for v in r.form}
    if not variables:
      return None
    def cost(v: Any) -> int:
      pos = sum(1 for r in rows if r.form.get(v, 0) > 0)
      neg = sum(1 for r in rows if r.form.get(v, 0) < 0)
      return pos * neg - pos - neg
    v = min(variables, key=cost)
    pos = [r for r in rows if r.form.get(v, 0) > 0]
    neg = [r for r in rows if r.form.get(v, 0) < 0]
    rows = [r for r in rows if v not in r.form]
    for (p, n) in itertools.product(pos, neg):
      cp, cn = p.form[v], -n.form[v]
      rows.append(_Row(_plus(_plus({}, p.form, cn), n.form, cp),
                       p.strict or n.strict,
                       _plus(_plus({}, p.cert, cn), n.cert, cp)))
    if len(rows) > MAX_ROWS:
      return None


def _integral(cs: list[Fraction]) -> list[Fraction]:
  """``cs`` scaled to the smallest integers: Deduce's literals are unary,
  so large ones are slow and deep."""
  m = lcm(*(c.denominator for c in cs))
  d = gcd(*(int(c * m) for c in cs)) or 1
  return [c * m / d for c in cs]


################ Building the proof ################

class _Builder:
  def __init__(self, loc: Meta, names: dict[str, list[str]], env: Env):
    self.loc = loc
    self.names = names
    self.env = env

  def var(self, name: str) -> Term:
    if name not in self.names:
      user_error(self.loc, 'algebra needs ' + name
                 + ' from lib/Linear.pf; add `import Linear`')
    return OverloadedVar(self.loc, None, self.names[name])

  def call(self, name: str, *args: Term) -> Term:
    return Call(self.loc, None, self.var(name), list(args))

  def uint(self, n: int) -> Term:
    # A literal, as the goal's, so that the same auto rules for literals
    # apply to both: `+5 - +7` to `-2` (#1358), `real(+2 * +2)` to
    # `real(+4)` (#1379).
    return mkNumeral(self.loc, n)

  def _resolve(self, t: Term) -> Term:
    """Resolve the base names in a literal built by the parser's helpers."""
    if isinstance(t, (Var, ResolvedVar)) and t.get_name() in self.names:
      return self.var(t.get_name())
    if isinstance(t, Call):
      return t._map_children(self._resolve)
    return t

  def rat(self, q: Fraction) -> Term:
    num = self._resolve(mkIntLit(self.loc, abs(q.numerator),
                                 'PLUS' if q >= 0 else 'MINUS'))
    if q.denominator == 1:
      return self.call('rat', num)
    return self.call('frac', num, mkNumeral(self.loc, q.denominator))

  def lin(self, e: Lin) -> Term:
    match e:
      case ('var', i):
        return self.call('lvar', self.uint(i))
      case ('const', q, t):
        return self.call('lconst', t if t is not None else self.rat(q))
      case ('zero',):
        return self.var('lzero')
      case ('add', a, b):
        return self.call('ladd', self.lin(a), self.lin(b))
      case ('sub', a, b):
        return self.call('lsub', self.lin(a), self.lin(b))
      case ('neg', a):
        return self.call('lneg', self.lin(a))
      case ('scale', q, t, a):
        return self.call('lscale', t if t is not None else self.rat(q),
                         self.lin(a))
    raise ValueError(e)

  def rexpr(self, e: Lin) -> Term:
    match e:
      case ('var', i):
        return self.call('rvar', self.uint(i))
      case ('zero' | 'one' as c,):
        return self.var('r' + c)
      case ('const', n, t):
        # A literal, as written (or built), so that the auto rules for
        # literals take `- pos(3)` to the goal's `-3`, `negsuc(2)`, and
        # `- frac(+1, 3)` to `frac(-1, 3)`.
        return self.call('rconst', t if t is not None else self.uint(n))
      case ('pow', a, k, t):
        return self.call('rpow', self.rexpr(a), t if t is not None else self.uint(k))
      case ('frac', n, d):
        return self.call('rfrac', self.uint(n), self.uint(d))
      case (op, *args):
        return self.call('r' + op, *[self.rexpr(a) for a in args])
    raise ValueError(e)

  def fact(self, f: tuple[str, Lin, Lin]) -> Term:
    rel, a, b = f
    return self.call('lin_fact', self.var('lin_' + rel), self.lin(a), self.lin(b))

  def dfact(self, f: tuple[str, Lin, Lin]) -> Term:
    rel, a, b = f
    return self.call('dlin_' + rel, self.rexpr(a), self.rexpr(b))

  def list(self, items: list[Term]) -> Term:
    out = self.var('empty')
    for t in reversed(items):
      out = self.call('node', t, out)
    return out


################ The tactic ################

_RELS = {"≤": "le", "<": "lt", "=": "eq"}
_FLIPPED = {"≥": "le", ">": "lt"}


def _relation(frm: Formula) -> tuple[str, Term, Term] | None:
  """``frm`` as ``a R b`` with R one of le, lt, eq."""
  match _call(frm):
    case (op, [a, b]) if op in _RELS:
      return _RELS[op], a, b
    case (op, [a, b]) if op in _FLIPPED:
      return _FLIPPED[op], b, a
  return None


def _unmixed(frm: Formula, env: Env) -> Formula:
  """``frm`` simplified if it compares numbers of two types, as `1 < x`
  with `x : Rat`, so that both sides have the wider type (#1487); and
  with its operations on numbers of two types unfolded, as written, so
  that `n / 2` with `n : Int` is `rat(n) / rat(2)` (#1496). Those on
  numbers only are unfolded even if opaque, as UInt's `-` is, so that
  `k * k - 3 * k` is `pos(k * k) - pos(3 * k)` in the goal and the givens
  alike, and its `k` is read as `pos(k)` (#1542); not `(1/2) * x` on an
  angle, whose definition `algebra` does not read."""
  negated = _negation(frm)
  r = _relation(negated if negated is not None else frm)
  if r is not None and r[1].typeof != r[2].typeof:
    return frm.reduce(env)
  if (ops := _mixed_ops(frm)):
    numeric = [op for op in ops
               if all(str(t) in _NUMBERS for ty in [cast(FunctionType, op.typeof)]
                      for t in [*ty.param_types, ty.return_type])]
    with reducing_as_written():
      frm = _with_reduce(ops, frm, env)
      return _with_reduce(numeric, frm, env, opaque=True) if numeric else frm
  return frm


def _conjuncts(frm: Formula) -> list[Formula]:
  if isinstance(frm, And):
    return [c for a in frm.args for c in _conjuncts(a)]
  return [frm]


def _negation(frm: Formula) -> Formula | None:
  if isinstance(frm, IfThen) and isinstance(frm.conclusion, Bool) \
     and frm.conclusion.value is False:
    return frm.premise
  return None


def check_algebra(proof: AlgebraGoal, goal: Formula, env: Env,
                  check_proof: Callable[[Proof, Env], Formula],
                  merge: bool = True, monus: bool = True) -> None:
  try:
    _check_algebra(proof, goal, env, check_proof, merge, monus)
  except UserError as e:
    # `algebra` does not unfold a proof's `define`s (#1459 C8).
    names = set(goal.free_vars())
    for g in env.local_proofs():
      names |= g.free_vars()
    defined = sorted(base_name(x) for x in names
                     if (b := env.dict.get(x)) is not None
                     and isinstance(b, TermBinding) and b.local and b.defn is not None)
    if not defined:
      raise
    user_error(e.location, e.message_body
               + '\n' + ', '.join(defined)
               + (' is' if len(defined) == 1 else ' are') + ' defined in this proof, and'
               ' algebra does not look inside a define; to use its definition,'
               ' first write\n\texpand ' + ' | '.join(defined))


def _check_algebra(proof: AlgebraGoal, goal: Formula, env: Env,
                   check_proof: Callable[[Proof, Env], Formula],
                   merge: bool, monus: bool) -> None:
  """Prove ``goal``. If ``merge``, the linear mode first merges the atoms
  that are equal polynomials (``_atom_equations``); if ``monus``, it
  adds what it can prove about the unknowns `n ∸ m`
  (``_monus_equations``)."""
  loc = proof.location
  goal = remove_mark(goal)
  if isinstance(goal, Bool) and goal.value is True:
    # As an equation that the auto rules reduced, `x - x = real(+0)`
    # after `replace` (#1384).
    return
  ring_note = _check_ring(proof, goal, env, check_proof, merge)
  if ring_note is None:
    return
  goal = _unmixed(goal, env)
  negated = _negation(goal)
  target = _relation(negated if negated is not None else goal)
  is_false = isinstance(goal, Bool) and goal.value is False
  if target is None and not is_false:
    user_error(loc, 'algebra proves an equation or inequality (=, ≤, <, ≥,'
               ' >), its negation, or false, not\n\t' + str(goal))

  givens = env.local_proofs() + [check_proof(p, env) for p in proof.givens]
  available: list[Formula] = []
  for c in (_unmixed(c, env) for g in givens for c in _conjuncts(g)):
    if c not in available:  # as `h` and `with h`
      available.append(c)
  relations = [r for c in available if (r := _relation(c)) is not None]
  if target is not None:
    tys = [target[1].typeof]
  elif relations:
    # Refute at a type of the givens that `algebra` works at.
    tys = []
    for r in relations:
      if r[1].typeof not in tys:
        tys.append(r[1].typeof)
    tys = [t for t in tys if _linear_concept(proof, env, t)] or tys[:1]
  else:
    user_error(loc, 'algebra found no equations or inequalities among the'
               ' givens')
  error: UserError | None = None
  for ty in tys:
    assert ty is not None
    try:
      _check_linear(proof, goal, negated, target, available, relations, ty,
                    ring_note, env, check_proof, merge, monus)
      return
    except UserError as e:
      error = error or e
  assert error is not None
  # Only after the linear mode fails, so that its goals pay nothing.
  note = _check_combination(proof, goal, env, check_proof, available, ring_note)
  if note is None:
    return
  if note:
    user_error(loc, note)
  raise error


def _check_linear(proof: AlgebraGoal, goal: Formula, negated: Formula | None,
                  target: tuple[str, Term, Term] | None,
                  available: list[Formula], relations: list[tuple[str, Term, Term]],
                  ty: Type, ring_note: str, env: Env,
                  check_proof: Callable[[Proof, Env], Formula],
                  merge: bool, monus: bool) -> None:
  """Prove ``goal`` (``target``, its negation if ``negated``, or false)
  by linear arithmetic at ``ty`` from ``relations``, the relations among
  the givens ``available``."""
  loc = proof.location
  concept = _linear_concept(proof, env, ty)
  if concept is None:
    if ring_note:
      user_error(loc, 'algebra could not prove\n\t' + str(goal) + '\n' + ring_note)
    if 'LinearArith' not in proof.names:
      user_error(loc, 'algebra needs lib/Linear.pf; add `import Linear`')
    ring = 'CommSemiring (such as UInt, Int, Rat, and Real), ' \
        if target is not None and target[0] == 'eq' and negated is None else ''
    user_error(loc, 'algebra works at the types that model ' + ring
               + 'LinearArith (such as Rat, Real, and Angle)' + (',' if ring else '')
               + ' or DiscreteOrderedSemiring (such as UInt and Int), not ' + str(ty))
  sides = [s for (_, a, b) in ([target] if target else []) + relations
           if a.typeof == ty for s in (a, b)]
  if concept == 'DiscreteOrderedSemiring':
    if 'semiring_prove' not in proof.names:
      user_error(loc, 'algebra at ' + str(ty) + ' needs lib/Ring.pf; add `import Ring`')
    if monus:
      available = available + _monus_equations(proof, sides, env, check_proof)
    _check_discrete(proof, goal, negated, target, available,
                    [r for c in available if (r := _relation(c)) is not None
                     and r[1].typeof == ty], ty, ring_note, env, check_proof)
    return

  written = goal  # for the message, before the rewriting below
  if merge and (eqs := _atom_equations(proof, sides, env, check_proof)):
    # Rewrite the goal and the givens by the equations, as `replace`
    # would, and read them again. As written: reducing would fold
    # `real(+1) + real(a)` back to `real(+1 + a)` (#1528).
    with reducing_as_written():
      for eq in eqs:
        goal = rewrite_aux(loc, goal, eq, env)
        available = [rewrite_aux(loc, c, eq, env) for c in available]
    negated = _negation(goal)
    target = _relation(negated if negated is not None else goal)
    relations = [r for c in available if (r := _relation(c)) is not None]

  unit_fact = ('lt', ('zero',), ('const', Fraction(1), None))

  def certify(rels: list[tuple[str, Term, Term]]) \
      -> tuple[_Reifier, list[tuple[str, Lin, Lin]], tuple[str, Lin, Lin] | None,
               list[list[Fraction]]]:
    """Reify ``rels`` and the target, and find the certificates: one for
    each refutation, with a coefficient for the unit fact, then the
    target's (if any), then each of ``rels``'."""
    reifier = _Reifier()
    hyps = [(rel, reifier.lin(a), reifier.lin(b)) for (rel, a, b) in rels]

    def refute(extra: list[tuple[str, Lin, Lin]]) -> list[Fraction]:
      cert = certificate([(rel, _plus(form(b), form(a), -1))
                          for (rel, a, b) in [unit_fact] + extra + hyps])
      if cert is None:
        _fail(loc, written, [(r, _show(a, reifier.atoms), _show(b, reifier.atoms))
                          for (r, a, b) in hyps], ring_note)
      assert cert is not None
      return _integral(cert)

    if target is None:
      return reifier, hyps, None, [refute([])]
    rel, x, y = target
    g = (rel, reifier.lin(x), reifier.lin(y))
    if negated is not None:
      return reifier, hyps, g, [refute([g])]
    if rel == 'le':
      return reifier, hyps, g, [refute([('lt', g[2], g[1])])]
    if rel == 'lt':
      return reifier, hyps, g, [refute([('le', g[2], g[1])])]
    return reifier, hyps, g, [refute([('lt', g[1], g[2])]),
                              refute([('lt', g[2], g[1])])]

  # Build the instance from only the givens the certificates use, and
  # their atoms: reducing it costs per fact and per atom (#1363).
  rels = [r for r in relations if r[1].typeof == ty]
  reifier, hyps, g, certs = certify(rels)
  k = 0 if target is None else 1
  used = [r for i, r in enumerate(rels) if any(cs[1 + k + i] for cs in certs)]
  if len(used) < len(rels):
    reifier, hyps, g, certs = certify(used)

  b = _Builder(loc, proof.names, env)
  facts_list = b.list([b.fact(h) for h in hyps])
  cert_lists = [b.list([b.rat(c) for c in cs]) for cs in certs]
  if g is None:
    theorem, args = 'lin_refute', [facts_list] + cert_lists
  elif negated is not None:
    theorem, args = 'lin_disprove', [b.fact(g), facts_list] + cert_lists
  else:
    if len(cert_lists) == 1:
      cert_lists.append(b.list([]))
    theorem, args = 'lin_prove', [b.fact(g), facts_list] + cert_lists
  frm = _instance(proof, theorem, ty, [b.list(reifier.atoms)] + args, env,
                  check_proof)
  # The premise is the certificate's check, which is closed, so it
  # evaluates, and the facts, which must be givens (up to unfolding ≥
  # and >).
  assert isinstance(frm, IfThen) and isinstance(frm.premise, And)
  check, hold = frm.premise.args
  _check_closed(loc, check, env)
  ops = _scale_op(frm)
  facts = [f for c in available for f in _forms(c, env)]
  for p in _conjuncts(_reduce(loc, hold, proof.names, LINEAR_DEFS, ops, env)):
    if not (isinstance(p, Bool) and p.value is True) and p not in facts:
      user_error(loc, 'algebra: the certificate needs\n\t' + str(p)
                 + '\nwhich is not a given')
  concl = _reduce(loc, frm.conclusion, proof.names, LINEAR_DEFS, ops, env)
  if concl not in _forms(goal, env):
    user_error(loc, 'algebra proved\n\t' + str(concl)
               + '\ninstead of\n\t' + str(goal))


def _linear_concept(proof: AlgebraGoal, env: Env, ty: Type) -> str | None:
  """The concept that ``ty`` models whose theorems prove linear facts."""
  return next((c for c in ('LinearArith', 'DiscreteOrderedSemiring')
               if _has_model(proof, env, c, ty)), None)


def _monus_equations(proof: AlgebraGoal, sides: list[Term], env: Env,
                     check_proof: Callable[[Proof, Env], Formula]) -> list[Formula]:
  """For each unknown `n ∸ m` of ``sides`` such that `m ≤ n` follows
  from the givens by `algebra`, the equation `m + (n ∸ m) = n`
  (uint_monus_add_identity), as field mode proves that a denominator
  is nonzero. Proving `m ≤ n` does not use these equations: it would
  find the same unknown and try the same proof, without end."""
  if 'uint_monus_add_identity' not in proof.names:
    return []
  loc, name = proof.location, proof.names['uint_monus_add_identity'][0]
  reifier = _Reifier()
  for s in sides:
    reifier.ring(s)
  eqs: list[Formula] = []
  i = 0
  while i < len(reifier.atoms):
    match _call(reifier.atoms[i]):
      case ('∸', [n, m]):
        try:
          frm = check_proof(AllElim(loc, AllElim(loc, PVar(loc, name), n, (0, 1)),
                                    m, (0, 1)), env)
          if isinstance(frm, IfThen):
            check_algebra(proof, frm.premise, env, check_proof, monus=False)
            frm = frm.conclusion
          if (r := _relation(frm)) is not None:
            record_implicit_use(name)
            eqs.append(frm)
            # `n` and `m` may hold more such unknowns.
            reifier.ring(r[1])
            reifier.ring(r[2])
        except UserError:
          pass
    i += 1
  return eqs


# A fact of lib/Linear.pf over the integers: (rel, a, b) for the `RExpr`s
# ``a`` and ``b``, with rel one of le, lt, eq, and eq_rev (the equation
# `a = b`, used as `b ≤ a`).
DFact = tuple[str, Lin, Lin]


def _rexpr(p: Poly) -> Lin:
  """An ``RExpr`` whose polynomial is ``p`` (with coefficients in UInt)."""
  out: Lin | None = None
  for m, c in sorted(p.items()):
    t: Lin | None = None if c == 1 and m else ('const', int(c), None)
    for i, k in enumerate(m):
      if k:
        f: Lin = ('var', i) if k == 1 else ('pow', ('var', i), k, None)
        t = f if t is None else ('mul', t, f)
    assert t is not None
    out = t if out is None else ('add', out, t)
  return out or ('zero',)


def _rename(e: Lin, index: Callable[[int], int]) -> Lin:
  """``e`` with each atom ``i`` renumbered to ``index(i)``."""
  if e[0] == 'var':
    return ('var', index(e[1]))
  return tuple(_rename(a, index) if isinstance(a, tuple) else a for a in e)


def _gap(f: DFact) -> tuple[str, Poly]:
  """``f`` for ``certificate``: its right side minus its left, with a
  strict `a < b` read as `a + 1 ≤ b`."""
  rel, a, b = f
  d = _plus(_poly(b), _poly(a), -1)
  if rel == 'lt':
    d = _plus(d, {(): Fraction(1)}, -1)
  return ('eq' if rel == 'eq' else 'le', d)


def _check_discrete(proof: AlgebraGoal, goal: Formula, negated: Formula | None,
                    target: tuple[str, Term, Term] | None,
                    available: list[Formula], rels: list[tuple[str, Term, Term]],
                    ty: Type, ring_note: str, env: Env,
                    check_proof: Callable[[Proof, Env], Formula]) -> None:
  """Prove ``goal`` (``target``, its negation if ``negated``, or false)
  from ``rels``, the givens in ``available`` that are relations at
  ``ty``, a type that models DiscreteOrderedSemiring (#1458).

  The unknowns are the monomials of the sides, read as polynomials. A
  certificate is a UInt coefficient for each fact `lo ≤ hi` such that
  the sum of the `lo`s is the sum of the `hi`s plus one, as polynomials,
  which lib/Linear.pf checks with the normal forms of lib/Ring.pf."""
  loc = proof.location
  # Every UInt is at least 0.
  nonneg = str(ty) == 'UInt'
  # In a ring, `x - y`, `- x`, and `-2` are unknowns of the semiring
  # that the ring's identities relate to `x` and `y`.
  ring = 'ring_prove' in proof.names and _has_model(proof, env, 'CommRing', ty)

  def known(semi: _Reifier, facts: list[DFact]) -> list[DFact]:
    """What holds of the monomials of ``facts`` without a given."""
    monos = sorted({m for (_, a, b) in facts for e in (a, b)
                    for m in _poly(e) if m})
    out: list[DFact] = []
    if ring:
      signed = _Reifier(subtract=True)
      def index(j: int) -> int:
        return cast(int, semi.atom(signed.atoms[j])[1])
      for m in monos:
        # The monomial as a polynomial of the ring, over the atoms of
        # ``semi``: for `(x - y) * z`, `x * z - y * z`.
        e: Lin = ('one',)
        for i, n in enumerate(m):
          if n:
            e = ('mul', e, ('pow', _rename(signed.ring(semi.atoms[i]), index), n, None))
        p = _poly(e)
        if p != {m: Fraction(1)}:
          neg = {n: -c for n, c in p.items() if c < 0}
          lhs = _rexpr({m: Fraction(1)})
          out.append(('eq', ('add', lhs, _rexpr(neg)) if neg else lhs,
                      _rexpr({n: c for n, c in p.items() if c > 0})))
    if nonneg:
      out += [('le', ('zero',), _rexpr({m: Fraction(1)})) for m in monos]
    return out

  def certify(used: list[tuple[str, Term, Term]], embed: bool) \
      -> tuple[_Reifier, DFact | None, list[DFact], list[list[Fraction]]]:
    """Reify ``used`` and the target, and find the certificates: one for
    each refutation, with a coefficient for `0 < 1`, then the negated
    target's (if any), then each fact's, those of ``used`` last. If
    ``embed``, read `pos` through (#1528)."""
    semi = _Reifier(embed=embed)
    hyps: list[DFact] = [(rel, semi.ring(a), semi.ring(b)) for (rel, a, b) in used]
    g = None if target is None else \
        (target[0], semi.ring(target[1]), semi.ring(target[2]))
    facts = known(semi, hyps + ([g] if g else [])) + hyps

    def refute(extra: list[DFact]) -> list[Fraction]:
      cert = certificate([('lt', {(): Fraction(1)})]
                         + [_gap(f) for f in extra + facts])
      if cert is None:
        _fail(loc, goal, [(r, _show_poly(_poly(a), semi.atoms),
                           _show_poly(_poly(b), semi.atoms))
                          for (r, a, b) in hyps], ring_note)
      assert cert is not None
      return _integral(cert)

    if g is None:
      return semi, g, facts, [refute([])]
    rel, x, y = g
    if negated is not None:
      return semi, g, facts, [refute([g])]
    if rel == 'le':
      return semi, g, facts, [refute([('lt', y, x)])]
    if rel == 'lt':
      return semi, g, facts, [refute([('le', y, x)])]
    return semi, g, facts, [refute([('lt', x, y)]), refute([('lt', y, x)])]

  # Build the instance from only the givens the certificates use, and
  # their atoms, as the rational path does (#1363).
  try:
    embed = False
    semi, g, facts, certs = certify(rels, embed)
  except UserError:
    # Read `pos` through, as the ring mode does (#1528), if that reads
    # the facts differently: `pos(2 * k + 1)` as `2·pos(k) + 1`.
    sides = [s for (_, a, b) in rels + ([target] if target else []) for s in (a, b)]
    plain, through = _Reifier(), _Reifier(embed=True)
    for s in sides:
      plain.ring(s)
      through.ring(s)
    if through.atoms == plain.atoms:
      raise
    embed = True
    semi, g, facts, certs = certify(rels, embed)
  k = 0 if target is None else 1
  first = 1 + k + len(facts) - len(rels)
  used = [r for i, r in enumerate(rels) if any(cs[first + i] for cs in certs)]
  if len(used) < len(rels):
    semi, g, facts, certs = certify(used, embed)

  # Orient each equation by the sign of its coefficients, and drop the
  # facts that no certificate uses.
  oriented: list[tuple[DFact, list[Fraction]]] = []
  for i, f in enumerate(facts):
    cs = [c[1 + k + i] for c in certs]
    if any(c > 0 for c in cs):
      oriented.append((f, [max(c, Fraction(0)) for c in cs]))
    if any(c < 0 for c in cs):
      oriented.append((('eq_rev', f[1], f[2]), [max(-c, Fraction(0)) for c in cs]))
  b = _Builder(loc, proof.names, env)
  facts_list = b.list([b.dfact(f) for f, _ in oriented])
  # lib/Linear.pf's `0 ≤ 1` brings the difference of the sums, the
  # coefficient of `0 < 1`, down to one.
  cert_lists = [b.list([b.uint(int(c)) for c in
                        [cs[0] - 1] + [abs(cs[1])] * k + [o[1][n] for o in oriented]])
                for n, cs in enumerate(certs)]
  if g is None:
    theorem, args = 'dlin_refute', [facts_list] + cert_lists
  elif negated is not None:
    rev = g[0] == 'eq' and certs[0][1] < 0
    theorem, args = 'dlin_disprove', \
        [b.dfact(('eq_rev' if rev else g[0], g[1], g[2])), facts_list] + cert_lists
  else:
    theorem, args = 'dlin_prove_' + g[0], \
        [b.rexpr(g[1]), b.rexpr(g[2]), facts_list] + cert_lists
  frm = _instance(proof, theorem, ty, [b.list(semi.atoms)] + args, env,
                  check_proof)
  # The premise is the certificates' checks, which are closed, so they
  # evaluate, and the facts, each of which must be a given (up to
  # unfolding ≥ and >), reduce to `true` (as `0 ≤ x` at UInt), or be an
  # identity of the ring (as `(x - y) + y = x`).
  assert isinstance(frm, IfThen)
  *checks, hold = _conjuncts(frm.premise)
  for check in checks:
    _check_closed(loc, check, env)
  givens = [f for c in available for f in _forms(c, env)]
  for p in _conjuncts(_reduce(loc, hold, proof.names, DISCRETE_DEFS + RING_DEFS,
                              [], env)):
    if any(isinstance(q, Bool) and q.value is True for q in _forms(p, env)) \
       or any(_same(p, f) for f in givens) \
       or (embed and any(_same_folded(proof, p, f, env) for f in givens)):
      continue
    try:
      identity = ring and _check_ring(proof, p, env, check_proof, False) is None
    except UserError:
      identity = False
    if not identity:
      user_error(loc, 'algebra: the certificate needs\n\t' + str(p)
                 + '\nwhich is not a given')
  _check_conclusion(proof, frm.conclusion, goal, env, DISCRETE_DEFS + RING_DEFS)


def _atom_equations(proof: AlgebraGoal, sides: list[Term], env: Env,
                    check_proof: Callable[[Proof, Env], Formula]) -> list[Formula]:
  """Equations ``t = r`` between the distinct atoms of ``sides`` (read
  as ``Lin``) that are equal polynomials, such as `y * x = x * y`, each
  proved by ring normalization, ``r`` the shortest of its class. The
  longest ``t`` comes first, so that rewriting by one equation does not
  change the ``t`` of a later one. Proving an equation does not merge
  atoms again: with a quotient, its side conditions would find the same
  atoms and try the same equation, without end."""
  lin = _Reifier()
  for s in sides:
    lin.lin(s)
  if not lin.atoms:
    return []
  ring = _Reifier(subtract=True)
  classes: dict[frozenset[tuple[tuple[int, ...], Fraction]], list[Term]] = {}
  def key(t: Term) -> frozenset[tuple[tuple[int, ...], Fraction]]:
    return frozenset(_poly(ring.ring(t)).items())

  for t in lin.atoms:
    classes.setdefault(key(t), []).append(t)
  rep = {k: min(ts, key=lambda t: len(str(t))) for k, ts in classes.items()}
  pairs = [(t, rep[k]) for k, ts in classes.items() for t in ts
           if t is not rep[k]]
  bld = _Builder(proof.location, proof.names, env)
  for t in lin.atoms:
    # An embedding of a sum or product, such as `real(+1 + a)`, is the
    # sum or product of the embeddings, `real(+1) + real(a)`, which `lin`
    # reads (#1528).
    if (pushed := _pushed(t, proof.names)) is not None:
      try:
        pairs.append((t, type_synth_term(pushed, env, None, [])))
      except UserError:
        pass
      continue
    # A constant, such as `real(+5) ^ 2`, is the literal `real(+25)`
    # (#1379).
    k = key(t)
    if all(m == () for m, _ in k) and (lit := _int_literal(t, sum(
        (c for _, c in k), Fraction(0)), bld)) is not None:
      pairs.append((t, lit))
      continue
    # A product with one constant factor, such as `x * real(+4)` or
    # `real(+2) * x * y`, is that constant times the product of the
    # other factors, `real(+4) * x` and `real(+2) * (x * y)`, which
    # `lin` reads as multiples of the atoms `x` and `x * y` (#1375,
    # #1353).
    # A quotient by a constant, such as `x / real(+2)`,
    # `x * inv(real(+2))`, or `(x / real(+2)) / real(+3)`, is a
    # fraction constant times the other factors, `real(frac(+1, 2)) * x`
    # and `real(frac(+1, 6)) * x` (#1389).
    lits, dens, rest = _scale_parts(t)
    if dens:
      if not rest or any(not _literal(d) for d in dens):
        continue
      q = Fraction(1)
      for f in lits:
        q *= cast(Fraction, _literal(f))
      for d in dens:
        q /= cast(Fraction, _literal(d))
      mul = OverloadedVar(t.location, None, proof.names.get('*', []))
      scaled = Call(t.location, None, mul, [_fraction(q, dens[0], bld), _product(rest, mul)])
      try:
        pairs.append((t, type_synth_term(scaled, env, None, [])))
      except UserError:
        pass
      continue
    if len(lits) != 1 or not rest:
      continue
    op = cast(Call, t).rator
    r = rest[0] if len(rest) == 1 else Call(t.location, t.typeof, op, rest)
    r = rep.get(key(r), r)
    scaled = Call(t.location, t.typeof, op, [lits[0], r])
    if scaled != t:
      pairs.append((t, scaled))
  eqs = []
  for t, r in pairs:
    eq = mkEqual(proof.location, t, r)
    try:
      if _check_ring(proof, eq, env, check_proof, merge=False) is None:
        eqs.append(eq)
    except UserError:
      pass
  return sorted(eqs, key=lambda eq: -len(str(cast(Call, eq).args[0])))


def _pushed(t: Term, names: dict[str, list[str]]) -> Term | None:
  """``t``, the embedding `real`, `rat`, or `pos` of a sum or product of
  terms of one type, with the embedding pushed into the operands, at
  every level: `real(+1 + a * b)` is `real(+1) + real(a) * real(b)`."""
  match _call(t):
    case ('real' | 'rat' | 'pos', [x]) if (c := _call(x)) is not None \
        and c[0] in ('+', '*') and len(c[1]) >= 2 \
        and all(a.typeof == x.typeof for a in c[1]):
      op = OverloadedVar(t.location, None, names.get(c[0], []))
      args: list[Term] = []
      for a in c[1]:
        e = Call(t.location, t.typeof, cast(Call, t).rator, [a])
        args.append(_pushed(e, names) or e)
      r = args[0]
      for a in args[1:]:
        r = Call(t.location, None, op, [r, a])
      return r
  return None


def _int_literal(t: Term, q: Fraction, bld: _Builder) -> Term | None:
  """The literal for the integer ``q`` at the type of the literal
  `real(n)` or `rat(n)` in ``t``, with that literal's operator."""
  if q.denominator != 1:
    return None
  match _call(t):
    case ('real' | 'rat', [n]) if _int_value(n) is not None:
      c = cast(Call, t)
      return Call(c.location, c.typeof, c.rator, [bld._resolve(mkIntLit(
          c.location, abs(q.numerator), 'PLUS' if q >= 0 else 'MINUS'))])
  for s in t._children():
    if isinstance(s, Term) and (lit := _int_literal(s, q, bld)) is not None:
      return lit
  return None


def _scale_parts(t: Term) -> tuple[list[Term], list[Term], list[Term]]:
  """The constant factors, the constant divisors, and the other factors
  of ``t``, through products and quotients by constants."""
  if _literal(t) is not None:
    return [t], [], []
  if (d := _inverted(t)) is not None:
    return [], [d], []
  match _call(t):
    case ('*', args) if all(a.typeof == t.typeof for a in args):
      parts = [_scale_parts(a) for a in args]
      return ([f for p in parts for f in p[0]], [f for p in parts for f in p[1]],
              [f for p in parts for f in p[2]])
    case ('/', [a, d]) if _literal(d) is not None:
      lits, dens, rest = _scale_parts(a)
      return lits, dens + [d], rest
  return [], [], [t]


def _inverted(t: Term) -> Term | None:
  """``d`` if ``t`` is `inv(d)` for a constant ``d``."""
  match _call(t):
    case ('inv', [d]) if _literal(d) is not None:
      return d
  return None


def _fraction(q: Fraction, like: Term, bld: _Builder) -> Term:
  """The literal for ``q`` at the type of the constant ``like``:
  `real(frac(+1, 2))` for a real constant, `frac(+1, 2)` for a rational."""
  r = bld.rat(q)
  if (c := _call(like)) is not None and c[0] == 'real':
    return bld.call('real', cast(Call, r).args[0] if q.denominator == 1 else r)
  return r


def _product(fs: list[Term], mul: Term) -> Term:
  out = fs[0]
  for f in fs[1:]:
    out = Call(f.location, None, mul, [out, f])
  return out


def _check_ring(proof: AlgebraGoal, goal: Formula, env: Env,
                check_proof: Callable[[Proof, Env], Formula],
                merge: bool) -> str | None:
  """Prove ``goal`` by ring normalization, returning None. If it is not
  an equation at a type that models CommRing or CommSemiring, return '';
  if the sides are different polynomials, return their normal forms."""
  match _call(goal):
    case ('=', [lhs, rhs]):
      pass
    case _:
      return ''
  ty = lhs.typeof
  assert ty is not None
  if 'ring_prove' in proof.names and _has_model(proof, env, 'CommRing', ty):
    ring, theorem = True, 'ring_prove'
  elif 'semiring_prove' in proof.names and _has_model(proof, env, 'CommSemiring', ty):
    ring, theorem = False, 'semiring_prove'
  elif 'semiring_prove' not in proof.names \
      and _has_model(proof, env, 'CommSemiring', ty):
    # A ring type (its model is in lib/Algebra.pf) in a file that does
    # not import lib/Ring.pf, as one checked without the prelude (#1377).
    return 'ring normalization needs lib/Ring.pf; add `import Ring`'
  else:
    return ''
  field = ring and 'field_prove' in proof.names \
      and _has_model(proof, env, 'Field', ty)
  note: str | None = None
  error: UserError | None = None
  try:
    note = _normalize(proof, goal, env, check_proof, merge, ty, ring, field,
                      theorem, lhs, rhs, embed=False)
    if note is None:
      return None
  except UserError as e:
    error = e
  # Only if that fails, and if it reads the sides differently: read the
  # embeddings through (#1453).
  plain, through = _Reifier(ring, field), _Reifier(ring, field, embed=True)
  for side in (lhs, rhs):
    plain.ring(side)
    through.ring(side)
  if through.atoms != plain.atoms:
    try:
      if _normalize(proof, goal, env, check_proof, merge, ty, ring, field,
                    theorem, lhs, rhs, embed=True) is None:
        return None
    except UserError as e:
      # The sides are equal read this way, but a step after failed, such
      # as a side condition: that is the reason to report.
      error = e
  if error is not None:
    raise error
  return note


def _normalize(proof: AlgebraGoal, goal: Formula, env: Env,
               check_proof: Callable[[Proof, Env], Formula], merge: bool,
               ty: Type, ring: bool, field: bool, theorem: str,
               lhs: Term, rhs: Term, embed: bool) -> str | None:
  """``_check_ring`` with the reading of the sides fixed: whether
  differences (``ring``) and quotients (``field``) are normalized, and
  whether embeddings are read through (``embed``)."""
  reifier = _Reifier(ring, field, embed)
  a, b = reifier.ring(lhs), reifier.ring(rhs)
  if _divides(a) or _divides(b):
    return _check_field(proof, goal, env, check_proof, ty, reifier, a, b, merge)
  pa, pb = _poly(a), _poly(b)
  if pa != pb:
    monus = not ring and any((c := _call(t)) is not None and c[0] in ('-', '∸')
                             for t in reifier.atoms)
    return ('as polynomials, the two sides are\n\t'
            + _show_poly(pa, reifier.atoms) + '\nand\n\t'
            + _show_poly(pb, reifier.atoms)
            + ('\n(' + str(ty) + ' is a semiring, so subtraction is not'
               ' normalized)' if monus else ''))
  loc = proof.location
  bld = _Builder(loc, proof.names, env)
  frm = _instance(proof, theorem, ty,
                  [bld.list(reifier.atoms), bld.rexpr(a), bld.rexpr(b)],
                  env, check_proof)
  assert isinstance(frm, IfThen)
  _check_closed(loc, frm.premise, env)
  _check_conclusion(proof, frm.conclusion, goal, env)
  return None


################ Polynomial multiples of equations ################

# The highest degree of a multiplier, and the most unknown coefficients
# `_check_combination` solves for.
_MAX_DEGREE = 2
_MAX_UNKNOWNS = 400


def _check_combination(proof: AlgebraGoal, goal: Formula, env: Env,
                       check_proof: Callable[[Proof, Env], Formula],
                       available: list[Formula], ring_note: str) -> str | None:
  """Prove the equation ``goal`` `a = b` from the given equations `l = r`
  in ``available`` (#1459): find a polynomial ``c`` for each, of degree
  up to ``_MAX_DEGREE`` (with integer coefficients unless in a field),
  such that `a - b` is the sum of the `c * (l - r)`, as fractions in a
  field. Write each ``c`` as `p - n` with ``p`` and ``n`` free of
  negative coefficients, and instantiate ``ring_eq_combine`` (or
  ``dlin_eq_combine`` at UInt) of lib/Linear.pf once per given: from
  `l = r` and `(a + p * r) + n * l = (b + p * l) + n * r` it concludes
  `a = b`. The last premise is an identity, proved by ring
  normalization. Return None if proved, '' if the goal is not such an
  equation, or else why not."""
  match _call(goal):
    case ('=', [lhs, rhs]):
      pass
    case _:
      return ''
  ty = lhs.typeof
  assert ty is not None
  if str(ty) not in _NUMBERS:
    return ''
  if 'ring_prove' in proof.names and _has_model(proof, env, 'CommRing', ty):
    ring, theorem = True, 'ring_eq_combine'
  elif _has_model(proof, env, 'DiscreteOrderedSemiring', ty):
    ring, theorem = False, 'dlin_eq_combine'
  else:
    return ''
  if theorem not in proof.names or 'semiring_prove' not in proof.names:
    return ''
  givens = [(r[1], r[2]) for c in available
            if (r := _relation(c)) is not None and r[0] == 'eq' and r[1].typeof == ty]
  if not givens:
    return ''
  field = ring and 'field_prove' in proof.names and _has_model(proof, env, 'Field', ty)

  def search(reifier: _Reifier) -> tuple[list[int], list[tuple[int, ...]], list[Fraction] | None]:
    """The givens used, the monomials of the multipliers, and their
    coefficients (None if there are none), reading with ``reifier``."""
    def diff(x: Term, y: Term) -> tuple[Poly, Poly]:
      """The numerator and denominator of `x - y`."""
      ex, ey = reifier.ring(x), reifier.ring(y)
      (nx, dx), (ny, dy) = (_frac(ex), _frac(ey)) if field else ((ex, _ONE), (ey, _ONE))
      pdx, pdy = _poly(dx), _poly(dy)
      return _plus(_times(_poly(nx), pdy), _times(_poly(ny), pdx), -1), _times(pdx, pdy)

    gn, gd = diff(lhs, rhs)
    hs = [diff(l, r) for l, r in givens]
    # The givens that share an unknown with the goal, or with such a given.
    def unknowns(*ps: Poly) -> set[int]:
      return {i for p in ps for m in p for i, k in enumerate(m) if k}
    atoms = unknowns(gn, gd)
    used: list[int] = []
    grown = True
    while grown:
      grown = False
      for i, h in enumerate(hs):
        if i not in used and unknowns(*h) & atoms:
          used.append(i)
          atoms |= unknowns(*h)
          grown = True
    # Clear the denominators: `gn / gd = Σ c_i * hn_i / hd_i` holds if
    # `gn * Π hd = Σ c_i * hn_i * gd * Π_{j ≠ i} hd_j`.
    target = gn
    for i in used:
      target = _times(target, hs[i][1])
    ks = []
    for i in used:
      k = _times(hs[i][0], gd)
      for j in used:
        if j != i:
          k = _times(k, hs[j][1])
      ks.append(k)
    monos: list[tuple[int, ...]] = []
    for degree in range(_MAX_DEGREE + 1):
      monos = [_mono(c) for d in range(degree + 1)
               for c in itertools.combinations_with_replacement(sorted(atoms), d)]
      if len(used) * len(monos) > _MAX_UNKNOWNS:
        break
      solution = _solve([_times({m: Fraction(1)}, k) for k in ks for m in monos], target)
      if solution is not None and (field or all(q.denominator == 1 for q in solution)):
        return used, monos, solution
    return used, monos, None

  reifier = _Reifier(ring, field)
  used, monos, solution = search(reifier)
  if solution is None:
    # Read the embeddings through, as `_check_ring` does (#1504), if
    # that reads the terms differently: `real(+2 * y * w)` as
    # `2·real(y)·real(w)` (#1520).
    through = _Reifier(ring, field, embed=True)
    for t in [lhs, rhs] + [s for g in givens for s in g]:
      through.ring(t)
    if through.atoms != reifier.atoms:
      reifier = _Reifier(ring, field, embed=True)
      used, monos, solution = search(reifier)
  if solution is None:
    sym = '\n'.join('\t' + str(l) + ' = ' + str(r) for l, r in givens)
    return ('algebra could not prove\n\t' + str(goal)
            + '\nby multiplying the given equations by polynomials (of degree up to '
            + str(_MAX_DEGREE) + ') and adding them up:\n' + sym
            + ('\n' + ring_note if ring_note else ''))
  loc = proof.location
  bld = _Builder(loc, proof.names, env)

  def term(p: Poly) -> Term:
    """``p``, whose coefficients are positive, as a term of type ``ty``."""
    summands = []
    for m, q in sorted(p.items()) or [((), Fraction(0))]:
      fs = [reifier.atoms[i] for i, k in enumerate(m) for _ in range(k)]
      if q != 1 or not fs:
        fs = [_constant(q, str(ty), bld)] + fs
      summands.append(_product(fs, bld.var('*')))
    return _product(summands, bld.var('+'))

  cur = goal
  for n, i in enumerate(used):
    c = {m: q for m, q in zip(monos, solution[n * len(monos):(n + 1) * len(monos)]) if q}
    match _call(cur):
      case ('=', [a, b]) if c:
        pass
      case _:
        continue
    l, r = givens[i]
    frm = _instance(proof, theorem, ty,
                    [a, b, term({m: q for m, q in c.items() if q > 0}),
                     term({m: -q for m, q in c.items() if q < 0}), l, r], env, check_proof)
    assert isinstance(frm, IfThen)
    if not _same(frm.conclusion, cur):
      user_error(loc, 'algebra proved\n\t' + str(frm.conclusion)
                 + '\ninstead of\n\t' + str(cur))
    given, cur = _conjuncts(frm.premise)
    facts = [f for g in available for f in _forms(g, env)]
    if not any(_same(given, f) for f in facts):
      user_error(loc, 'algebra: the combination needs\n\t' + str(given)
                 + '\nwhich is not a given')
  if not (isinstance(cur, Bool) and cur.value is True) \
     and _check_ring(proof, cur, env, check_proof, False) is not None:
    user_error(loc, 'algebra: the combination of the givens is not an identity\n\t'
               + str(cur))
  return None


def _mono(atoms: tuple[int, ...]) -> tuple[int, ...]:
  """The monomial, without trailing zeros, of the product of ``atoms``."""
  m = [0] * (max(atoms) + 1 if atoms else 0)
  for i in atoms:
    m[i] += 1
  return tuple(m)


def _solve(cols: list[Poly], target: Poly) -> list[Fraction] | None:
  """Coefficients ``u`` such that the sum of `u[j] * cols[j]` is
  ``target``, by Gauss-Jordan elimination with each free unknown 0; None
  if there are none."""
  solved: list[tuple[int, dict[int, Fraction], Fraction]] = []
  for mono in {m for c in cols for m in c} | set(target):
    row = {j: c[mono] for j, c in enumerate(cols) if mono in c}
    rhs = target.get(mono, Fraction(0))
    for pc, prow, prhs in solved:
      if pc in row:
        f = row[pc]
        row, rhs = _plus(row, prow, -f), rhs - f * prhs
    if not row:
      if rhs:
        return None
      continue
    pc = min(row)
    f = row[pc]
    row, rhs = {j: v / f for j, v in row.items()}, rhs / f
    for n, (qc, qrow, qrhs) in enumerate(solved):
      if pc in qrow:
        g = qrow[pc]
        solved[n] = (qc, _plus(qrow, row, -g), qrhs - g * rhs)
    solved.append((pc, row, rhs))
  out = [Fraction(0)] * len(cols)
  for pc, _, rhs in solved:
    out[pc] = rhs
  return out


def _constant(q: Fraction, ty: str, bld: _Builder) -> Term:
  """The literal for ``q`` (not negative, and whole outside Rat and
  Real) at the type named ``ty``."""
  if ty == 'UInt':
    return bld.uint(int(q))
  if ty == 'Int':
    return bld._resolve(mkIntLit(bld.loc, int(q), 'PLUS'))
  r = bld.rat(q)
  return r if ty == 'Rat' else bld.call('real', cast(Call, r).args[0]
                                        if q.denominator == 1 else r)


def _check_field(proof: AlgebraGoal, goal: Formula, env: Env,
                 check_proof: Callable[[Proof, Env], Formula], ty: Type,
                 reifier: _Reifier, a: Lin, b: Lin, merge: bool) -> str | None:
  """Prove ``goal``, an equation ``a = b`` with inverses or quotients, by
  bringing each side to a fraction and comparing the cross products
  (``field_prove``). The side conditions, that the inverted factors are
  nonzero, must be givens or follow by `algebra`'s linear mode."""
  (na, da), (nb, db) = _frac(a), _frac(b)
  if _poly(('mul', na, db)) != _poly(('mul', nb, da)):
    return ('as fractions, the two sides are\n\t'
            + _show_frac(na, da, reifier.atoms) + '\nand\n\t'
            + _show_frac(nb, db, reifier.atoms))
  conds: list[Lin] = []
  for c in _conds(a) + _conds(b):
    if c not in conds:
      conds.append(c)
  loc = proof.location
  bld = _Builder(loc, proof.names, env)
  frm = _instance(proof, 'field_prove', ty,
                  [bld.list(reifier.atoms), bld.rexpr(a), bld.rexpr(b),
                   bld.list([bld.rexpr(c) for c in conds])],
                  env, check_proof)
  assert isinstance(frm, IfThen) and isinstance(frm.conclusion, IfThen)
  _check_closed(loc, frm.premise, env)
  side = _reduce(loc, frm.conclusion.premise, proof.names, RING_DEFS, [], env)
  unproved = [p for p in _conjuncts(side)
              if not (isinstance(p, Bool) and p.value is True)
              and not _side_condition(proof, p, env, check_proof, merge)]
  if unproved:
    user_error(loc, 'algebra needs the denominators to be nonzero, but could'
               ' not prove\n\t' + '\n\t'.join(str(p) for p in unproved)
               + '\nfrom the givens')
  _check_conclusion(proof, frm.conclusion.conclusion, goal, env)
  return None


def _side_condition(proof: AlgebraGoal, p: Formula, env: Env,
                    check_proof: Callable[[Proof, Env], Formula],
                    merge: bool) -> bool:
  """Whether ``p`` is a given (or a `with` fact), follows from them by
  `algebra` (its linear mode, as for `not (y = real(+0))` from
  `real(+0) < y`), or, for a constant, evaluates to `true` (as
  `not (real(+2) = real(+0))`)."""
  v = full_reduce(p, env)
  if isinstance(v, Bool) and v.value is True:
    return True
  givens = env.local_proofs() + [check_proof(g, env) for g in proof.givens]
  available = [f for g in givens for c in _conjuncts(g) for f in _forms(c, env)]
  if p in available:
    return True
  # A given `not (b = a)`.
  if (n := _negation(p)) is not None and (r := _relation(n)) is not None \
     and any((m := _negation(c)) is not None and _relation(m) == ('eq', r[2], r[1])
             for c in available):
    return True
  try:
    check_algebra(proof, p, env, check_proof, merge)
    return True
  except UserError:
    return False


def _check_closed(loc: Meta, premise: Formula, env: Env) -> None:
  """The premise, that the normal forms are equal (or that the linear
  certificate checks), is about closed expressions, so it evaluates
  (fast) to `true`."""
  premise = full_reduce(premise, env)
  if not (isinstance(premise, Bool) and premise.value is True):
    user_error(loc, 'algebra: the check did not evaluate to true\n\t'
               + str(premise))


def _check_conclusion(proof: AlgebraGoal, frm: Formula, goal: Formula,
                      env: Env, defs: tuple[str, ...] = RING_DEFS) -> None:
  frm = _reduce(proof.location, frm, proof.names, defs, [], env)
  # Compare with the goal as written first: reducing it may compute
  # with its literals in unary. A goal may also reduce to `true` (as
  # `inv(x ^ 0) = real(+1)`).
  if _same(frm, goal):
    return
  forms = _forms(goal, env)
  if (mixed := _mixed_ops(goal)):
    # The goal's Int operations on a UInt, `x - 3` and `- 3`, unfold to
    # the conclusion's `x - pos(3)` and `- pos(3)` (that is, `-3`).
    forms.append(_with_reduce(mixed, goal, env, opaque=True))
  if any(_same(frm, g) or (isinstance(g, Bool) and g.value is True) for g in forms):
    return
  if _same_folded(proof, frm, goal, env):
    return
  user_error(proof.location, 'algebra proved\n\t' + str(frm)
             + '\ninstead of\n\t' + str(goal))


# The theorems that fold an embedding read through `+` and `*` back, for
# the embeddings that have no auto rules to do it: `pos` (#1524), and
# `rat` and `real` of UInt (#1528), with the constants of Rat and Real,
# `rat(+1)` and `real(+1)`, as those of UInt, `rat(1)` and `real(1)`.
# Each with whether it is stated the other way, unfolding: `rat_uint_add`
# is `rat(m + n) = rat(m) + rat(n)`.
_FOLDS = (('add_pos_pos', False), ('mult_pos_pos', False), ('int_pow_pos', False),
          ('rat_uint_add', True), ('rat_uint_mult', True),
          ('real_uint_add', True), ('real_uint_mult', True),
          ('rat_uint_int', True), ('real_int_pos', False))


def _same_folded(proof: AlgebraGoal, frm: Formula, goal: Formula, env: Env) -> bool:
  """Whether ``frm`` is ``goal``, or ``goal`` is true, with the
  embeddings folded back on both (``_FOLDS``)."""
  rules: list[AutoRewriteRule] = []
  loc = proof.location
  for name, unfolding in _FOLDS:
    if name in proof.names:
      eq = env.get_formula_of_proof_var(PVar(loc, proof.names[name][0]))
      lhs, rhs = split_equation(loc, eq, env)
      rules.append(AutoRewriteRule(eq, equation_vars(eq), [], *((rhs, lhs) if unfolding else (lhs, rhs))))
  if not rules:
    return False

  def fold(t: Formula) -> Formula:
    # As written: reducing would turn `rat(1)` back into `rat(+1)`.
    with reducing_as_written():
      while True:
        new = t
        for rule in rules:
          new = rewrite_aux(loc, new, rule, env)
        if new == t:
          return t
        t = new

  folded, folded_goal = fold(frm), fold(goal)
  reduced_goal = folded_goal.reduce(env)
  if not (_same(folded, folded_goal) or _same(folded.reduce(env), reduced_goal)
          or (isinstance(reduced_goal, Bool) and reduced_goal.value is True)):
    return False
  # The proof uses the theorems, though the source doesn't name them
  # (for `--postulates`).
  for name, _ in _FOLDS:
    if name in proof.names:
      record_implicit_use(proof.names[name][0])
  return True


def _mixed_ops(t: AST) -> list[Term]:
  """The arithmetic operators in ``t`` whose parameters' types differ
  from their result's, such as lib/IntDefs.pf's `-` on (Int, UInt),
  defined as the Int operation on `pos(m)`."""
  ops: list[Term] = []
  if isinstance(t, Call) and isinstance(t.rator, ResolvedVar) \
     and base_name(t.rator.name) in ('+', '-', '*', '/') \
     and isinstance(ty := t.rator.typeof, FunctionType) \
     and any(p != ty.return_type for p in ty.param_types) \
     and t.rator not in ops:
    ops.append(t.rator)
  for c in t._children():
    ops += [op for op in _mixed_ops(c) if op not in ops]
  return ops


def _same(a: Term, b: Term) -> bool:
  """Whether ``a`` and ``b`` are equal, comparing UInt numerals by value:
  a numeral may be a literal or a binary UInt value."""
  if isUInt(a) and isUInt(b):
    return cast(int, uintToInt(a)) == cast(int, uintToInt(b))
  match a, b:
    case Call(_, _, r1, args1), Call(_, _, r2, args2):
      return len(args1) == len(args2) and _same(r1, r2) \
          and all(_same(x, y) for x, y in zip(args1, args2))
    case IfThen(_, _, p1, c1), IfThen(_, _, p2, c2):
      return _same(p1, p2) and _same(c1, c2)
  return bool(a == b)


def _show_frac(n: Lin, d: Lin, atoms: list[Term]) -> str:
  pn, pd = _show_poly(_poly(n), atoms), _show_poly(_poly(d), atoms)
  if pd == '1':
    return pn
  return ' / '.join('(' + s + ')' if ' ' in s else s for s in (pn, pd))


def _has_model(proof: AlgebraGoal, env: Env, concept: str, ty: Type) -> bool:
  if concept not in proof.names:
    return False
  try:
    find_model(env, ConceptRef(proof.location, proof.names[concept][0], [ty]),
               proof.models, proof.location)
    return True
  except UserError:
    return False


def _instance(proof: AlgebraGoal, theorem: str, ty: Type, args: list[Term],
              env: Env, check_proof: Callable[[Proof, Env], Formula]) -> Formula:
  """The formula of ``theorem`` instantiated at ``ty`` and ``args``."""
  loc = proof.location
  # The proof uses the theorem, though the source doesn't name it
  # (for `--postulates`).
  record_implicit_use(proof.names[theorem][0])
  inst: Proof = AllElimTypes(loc, PVar(loc, proof.names[theorem][0]), ty,
                             (0, 1), models=proof.models)
  for i, arg in enumerate(args):
    inst = AllElim(loc, inst, arg, (i, len(args)))
  return check_proof(inst, env)


def _reduce(loc: Meta, frm: Formula, names: dict[str, list[str]],
            def_names: tuple[str, ...], ops: list[Term], env: Env) -> Formula:
  """Unfold the definitions ``def_names`` and the operations ``ops`` in
  ``frm``."""
  defs: list[Term] = [ResolvedVar(loc, None, n)
                      for name in def_names for n in names.get(name, [])]
  defs += ops
  # Unfold recursive calls up to _UNFOLD_DEPTH deep in a pass: one call
  # per pass took a pass per fact and per atom, each over the whole
  # instance (#1363). Repeat to a fixed point, for the deeper calls.
  old = get_unfold_depth()
  set_unfold_depth(_UNFOLD_DEPTH)
  try:
    while True:
      new_frm = _with_reduce(defs, frm, env)
      if new_frm == frm:
        return frm
      frm = new_frm
  finally:
    set_unfold_depth(old)


# How many calls deep `_reduce` unfolds in a pass. Unbounded, a pass's
# Python recursion grows with the facts and atoms, and 72 chained facts
# went past the recursion limit.
_UNFOLD_DEPTH = 16


def _scale_op(frm: Term) -> list[Term]:
  """The `scale` operation passed for the where clause of a function of
  lib/Linear.pf (say, `lin_holds`) in ``frm``, to unfold it (say, Real's
  `real_scale` to `real(q) * x`)."""
  match frm:
    case Call(_, _, TermInst(_, _, subject, _, _, dicts=dicts), _) if dicts:
      funty = subject.typeof
      assert isinstance(funty, FunctionType) and funty.where is not None
      ops = funty.where.operations()
      i = next(i for i, wm in enumerate(ops) if base_name(wm.member) == 'scale')
      return [dicts[i]] if isinstance(dicts[i], VarRef) else []
    case Call(_, _, rator, args):
      return [v for a in [rator] + args for v in _scale_op(a)][:1]
    case And(_, _, args):
      return [v for a in args for v in _scale_op(a)][:1]
    case IfThen(_, _, premise, conclusion):
      return (_scale_op(premise) + _scale_op(conclusion))[:1]
  return []


def _forms(frm: Formula, env: Env) -> list[Formula]:
  """``frm``, reduced, and with ≥ and > unfolded to ≤ and <: the forms a
  premise or conclusion of the instance may take."""
  forms = [frm, frm.reduce(env)]
  match frm:
    case Call(_, _, rator, _) if _name(rator) in _FLIPPED:
      forms.append(_with_reduce([rator], frm, env))
  return forms


def _with_reduce(defs: list[Term], frm: Formula, env: Env,
                 opaque: bool = False) -> Formula:
  """``frm`` with ``defs`` unfolded, and if ``opaque``, even those that
  are opaque."""
  old_defs, old_opaque = get_reduce_only(), get_dont_reduce_opaque()
  set_reduce_only(old_defs + defs)
  set_dont_reduce_opaque(not opaque)
  try:
    return frm.reduce(env)
  finally:
    set_reduce_only(old_defs)
    set_dont_reduce_opaque(old_opaque)


def _show(e: Lin, atoms: list[Term]) -> str:
  match e:
    case ('var', i):
      return str(atoms[i])
    case ('const', q, _):
      return str(q)
    case ('zero',):
      return '0'
    case ('add', a, b):
      return '(' + _show(a, atoms) + ' + ' + _show(b, atoms) + ')'
    case ('sub', a, b):
      return '(' + _show(a, atoms) + ' - ' + _show(b, atoms) + ')'
    case ('neg', a):
      return '-' + _show(a, atoms)
    case ('scale', q, _, a):
      return str(q) + '·' + _show(a, atoms)
  return str(e)


def _fail(loc: Meta, goal: Formula, hyps: list[tuple[str, str, str]],
          ring_note: str) -> None:
  """Report that ``goal`` does not follow from ``hyps``, the givens as
  (relation, left side, right side)."""
  sym = {'le': '≤', 'lt': '<', 'eq': '='}
  lines = ['\t' + a + ' ' + sym[r] + ' ' + b for (r, a, b) in hyps]
  user_error(loc, 'algebra could not prove\n\t' + str(goal)
             + '\nby a linear combination of the givens'
             + (':\n' + '\n'.join(lines) if lines else ' (there are none)')
             + ('\n' + ring_note if ring_note else ''))
