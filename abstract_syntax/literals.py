"""Recognizers, builders, and conversions for built-in literal shapes.

Scope: the helpers that bridge between Python-level values and the
constructor stacks the language uses for its literals. Covers:
  * ``Nat`` (``zero``/``suc``): ``mkZero``, ``mkSuc``, ``intToNat``,
    ``isNat``/``isLitNat``, ``natToInt``, ``getZero``/``getSuc``.
  * ``UInt`` (``bzero``/``inc_dub``/``dub_inc``): ``mkBZero``,
    ``mkIncDub``, ``mkDubInc``, ``intToUInt``, ``isUInt``/``isLitUInt``,
    ``uintToInt``.
  * ``Int`` (``pos``/``neg`` over ``UInt``): ``mkPos``/``mkNeg``,
    ``mkIntLit``, ``isDeduceInt``, ``deduceIntToInt``.
  * Lists (``empty``/``node``): ``mkEmpty``/``mkNode``,
    ``listToNodeList``, ``isNodeList``, ``nodeListToList``,
    ``nodeListToString``.
  * Equation shape (``mkEqual``, ``split_equation``, ``is_equation``,
    ``equation_vars``) and small constructor-name predicates
    (``is_constructor``, ``constr_name``, ``constructor_conflict``).

Goes here:
  * a new literal form whose surface syntax desugars to a constructor
    stack (e.g. a new numeric encoding, a new collection literal)
  * an equality/literal-shape recognizer used by checker passes

Does NOT go here:
  * generic term/formula AST nodes (``terms``)
  * rewriting/marking machinery (``rewrite``)
"""

from __future__ import annotations

import math
import dataclasses
import re
from error import ParseError
from typing import TYPE_CHECKING

from .core import *
from .terms import *
from .proofs import *
from .declarations import *
from .env import *

if TYPE_CHECKING:
    from .ops import callable_name

# ---------------------
# Auxiliary Functions

@dataclass(frozen=True)
class AutoRewriteRule:
  equation: Formula
  variables: list[Term]
  premises: list[Formula]
  lhs: Term
  rhs: Term
  # Name of the theorem an `auto` declaration registered; None for a
  # rule built from an explicit equation (`replace eq`).
  name: str | None = None
  # Declared `auto R on literals`: each variable must match a literal.
  on_literals: bool = False
  
def mkEqual(loc: Meta, arg1: Term, arg2: Term) -> Formula:
  # Post-uniquify/post-typecheck constructor.  Callers in the proof
  # checker (e.g. transitivity, symmetry, extensionality) build new
  # goal formulas with this helper, and those goals are then compared
  # against already-uniquified terms without a fresh type-check pass,
  # so the rator must already be a ``ResolvedVar`` to match.
  #
  # The *parser* paths that build an ``equations``-block claim do NOT
  # use this helper -- they construct ``Call(Var('='), ...)`` directly
  # so the AST matches the ordinary infix-`=` parsing path and the
  # pretty-print/parse round-trip succeeds (issue #945).
  ret = Call(loc, None, ResolvedVar(loc, None, '='), [arg1, arg2])
  return cast(Formula, ret)

def mkEqualVar(loc: Meta, arg1: Term, arg2: Term) -> Formula:
  # Pre-uniquify constructor for parser use.  Matches the AST shape
  # the ordinary infix-`=` path produces (``Call(Var('='), ...)``) so
  # the two surface forms for ``a = b`` converge at parse time (see
  # issue #945).  Downstream phases narrow this to ``OverloadedVar``
  # / ``ResolvedVar`` the same way they do for every other operator.
  ret = Call(loc, None, Var(loc, None, '='), [arg1, arg2])
  return cast(Formula, ret)

def split_equation(loc: Meta, equation: Term, env: Env) -> tuple[Term, Term]:
  equation = reduce_lets(equation, env)
  match equation:
    case Call(_, _, rator, [L, R]) if isinstance(rator, VarRef) and rator.get_name() == '=':
      return (L, R)
    case All(_, _, _, _, body):
      return split_equation(loc, body, env)
    case _:
      internal_error(loc, 'expected an equality, not ' + str(equation))

def split_auto_rule(loc: Meta, equation: Formula, env: Env,
                    name: str | None = None) -> AutoRewriteRule:
  variables: list[Term] = []
  premises: list[Formula] = []
  body = cast(Formula, reduce_lets(equation, env))

  while isinstance(body, All):
    x, typ = body.var
    v = ResolvedVar(body.location, typ, x)
    variables.append(v)
    body = body.body

  if isinstance(body, IfThen):
    premises.extend(list_of_and(body.premise))
    body = body.conclusion

  match body:
    case Call(_, _, rator, [L, R]) if isinstance(rator, VarRef) and rator.get_name() == '=':
      return AutoRewriteRule(equation, variables, premises, L, R, name)
    case _:
      internal_error(
        loc,
        'an auto rule must be `lhs = rhs` or `if P then lhs = rhs`, '
        + 'optionally under `all` quantifiers; got: ' + str(equation),
      )

def equation_vars(formula: Formula) -> list[Term]:
  match formula:
    case Call(loc1, _, rator, [_, _]) if isinstance(rator, VarRef) and rator.get_name() == '=':
      return []
    case All(loc1, _, var, _, body):
      x, t = var
      v = ResolvedVar(loc1, None, x)
      v.typeof = t
      return [v] + equation_vars(body)
    case _:
      raise InternalError('equation_vars unhandled ' + str(formula))
      
def is_equation(formula: Formula) -> bool:
  match formula:
    case Call(_, _, rator, [_, _]) if isinstance(rator, VarRef) and rator.get_name() == '=':
      return True
    case All(_, _, _, _, body):
      return is_equation(body)
    case _:
      return False

def isUInt(t: Term) -> bool:
  # Value-type recognizer: only matches the *post-uniquify* shape.
  # Pre-uniquify, the UInt-literal path goes through ``isLitUInt`` /
  # ``mkUIntLit`` instead, so accepting plain ``Var`` here would let
  # ``Call.__str__`` collapse user-written ``pos(N)`` / ``negsuc(N)``
  # (via ``isDeduceInt``) into ``+N`` / ``-(N+1)`` — which then re-parses
  # to a unary-minus AST rather than the original constructor and breaks
  # the round-trip (see int1.pf).
  match t:
    case (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)) if _is_uint_ctor(n, 'bzero'):
      return True
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)), [arg]) \
      if _is_uint_ctor(n, 'inc_dub'):
        return isUInt(arg)
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)), [arg]) \
      if _is_uint_ctor(n, 'dub_inc'):
        return isUInt(arg)
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)), [arg]) \
      if base_name(n) == 'fromNat':
        return isNat(arg)
    case _:
      return False

# Unique names of the stdlib declarations that the checker builds or
# recognizes directly, keyed by (module, base name). Each is recorded
# when its module declares it (``register_library_name``), so a
# same-named declaration in another module is never mistaken for it:
#   UInt: the private ``Binary`` representation, its constructors and
#         the helper ``dub`` (lib/UIntDefs.pf);
#   Rat:  the constructors of ``Rat`` and of the private ``Pos``
#         (lib/RatDefs.pf, lib/RatPos.pf), which ``ratToStr`` renders.
_LIBRARY_DECLS = {
  'UInt': ('Binary', 'bzero', 'dub_inc', 'inc_dub', 'dub'),
  'Rat': ('rzero', 'rpos', 'rneg', 'pint', 'pfrac'),
}
library_names: dict[tuple[str, str], str] = {}

def register_library_name(module: str, name: str) -> None:
  if base_name(name) in _LIBRARY_DECLS.get(module, ()):
    library_names[(module, base_name(name))] = name

def _is_library_name(module: str, name: str) -> bool:
  return library_names.get((module, base_name(name))) == name

def _is_uint_ctor(name: str, ctor: str) -> bool:
  # Whether ``name`` is UInt's own ``Binary`` constructor ``ctor``, not
  # a same-named constructor of a user's union (#1254).
  return library_names.get(('UInt', ctor)) == name

def _uint_name(name: str, env: Env) -> str | None:
  # The unique name of UInt's ``name``, if it is in scope in ``env``.
  unique = library_names.get(('UInt', name))
  return unique if unique is not None and unique in env else None

def isBZero(t: Term) -> bool:
  match t:
    case (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)) if _is_uint_ctor(n, 'bzero'):
      return True
    case _:
      return False

def isDubInc(t: Term) -> bool:
  match t:
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)), [_]) \
      if _is_uint_ctor(n, 'dub_inc'):
        return True
    case _:
      return False

def isIncDub(t: Term) -> bool:
  match t:
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)), [_]) \
      if _is_uint_ctor(n, 'inc_dub'):
        return True
    case _:
      return False

def get_arg(t: Term) -> Term:
  match t:
    case Call(_, _, _, [arg]):
      return arg
    case _:
      raise InternalError('get_arg')
  
def mkBZero(loc: Meta, zname: str, ty: Type | None = None) -> ResolvedVar:
  return ResolvedVar(loc, ty, zname)

def mkIncDub(loc: Meta, arg: Term, cname: str,
             ty: Type | None = None) -> Call:
  return Call(loc, ty, ResolvedVar(loc, None, cname), [arg])

def mkDubInc(loc: Meta, arg: Term, cname: str,
             ty: Type | None = None) -> Call:
  return Call(loc, ty, ResolvedVar(loc, None, cname), [arg])

def isSuc(t: Term) -> bool:
  match t:
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)), [_]) \
         if base_name(n) == 'suc':
      return True
    case _:
      return False

def _array_index_predecessor(pos: Term, env: Env) -> Term | None:
    """Compute the predecessor of `pos` as an AST, for the index-shift
    rule in `ArrayGet.reduce` (#469).  Returns None when no decrement
    can be produced -- in which case the caller leaves the array access
    unreduced.

    Handles these positive-shape positions:
      * `1 + j` / `j + 1` (UInt) -> j  (the form produced by
        `induction UInt` / `case with i'. 1 + i'`)
      * `dub_inc(j)`      (UInt) -> `inc_dub(j)`
      * `inc_dub(j)`      (UInt) -> 2*j, computed via `_uint_double`
      * `suc(j)`          (Nat)  -> j
    """
    one_plus_arg = _try_match_one_plus(pos)
    if one_plus_arg is not None:
      return one_plus_arg
    loc = pos.location
    if isSuc(pos):
      return get_arg(pos)
    if isDubInc(pos):
      inc_dub_name = _uint_name('inc_dub', env)
      if inc_dub_name is None:
        return None
      return mkIncDub(loc, get_arg(pos), cname=inc_dub_name)
    if isIncDub(pos):
      return _uint_double(loc, get_arg(pos), env)
    return None

def _try_match_one_plus(t: Term) -> Term | None:
    """If `t` is `1 + x` or `x + 1` (a Call to `+` with a numeric `1`
    on either side), return the non-`1` argument.  Otherwise return None.
    """
    if not isinstance(t, Call) or len(t.args) != 2:
      return None
    name = callable_name(t.rator)
    if name is None or base_name(name) != '+':
      return None
    a, b = t.args
    if (isUInt(a) and uintToInt(a) == 1) \
       or (isNat(a) and natToInt(a) == 1):
      return b
    if (isUInt(b) and uintToInt(b) == 1) \
       or (isNat(b) and natToInt(b) == 1):
      return a
    return None

def _uint_double(loc: Meta, x: Term, env: Env) -> Term | None:
    """Return `2 * x` as a UInt AST.  Tries to reduce structurally
    (handling the three UInt constructor shapes); for a symbolic `x`
    falls back to a `Call` to the private library helper `dub` if it
    is reachable in `env`.  Returns None if neither path works.
    """
    if isBZero(x):
      bzero_name = _uint_name('bzero', env)
      if bzero_name is None:
        return None
      return mkBZero(loc, zname=bzero_name)
    if isDubInc(x):
      # 2 * dub_inc(k) = dub_inc(inc_dub(k))
      dub_inc_name = _uint_name('dub_inc', env)
      inc_dub_name = _uint_name('inc_dub', env)
      if dub_inc_name is None or inc_dub_name is None:
        return None
      return mkDubInc(loc, mkIncDub(loc, get_arg(x), cname=inc_dub_name),
                      cname=dub_inc_name)
    if isIncDub(x):
      # 2 * inc_dub(k) = dub_inc(2 * k)
      inner = _uint_double(loc, get_arg(x), env)
      if inner is None:
        return None
      dub_inc_name = _uint_name('dub_inc', env)
      if dub_inc_name is None:
        return None
      return mkDubInc(loc, inner, cname=dub_inc_name)
    dub_name = _uint_name('dub', env)
    if dub_name is None:
      return None
    return Call(loc, None, ResolvedVar(loc, None, dub_name), [x])

# Build the compact binary (``bzero``/``inc_dub``/``dub_inc``)
# representation of ``n``. Recursion depth and node count are both
# O(log n), via a direct odd/even decomposition:
#   n odd  ->  inc_dub((n-1)/2)   [ 1 + 2k ]
#   n even ->  dub_inc(n/2 - 1)   [ 2(1 + k) ]
# The parsers do not use this: a UInt literal stays ``fromNat(lit(n))``
# (with ``n`` a ``Numeral``), the shape the library's rules about
# literals are written against (#1025). Evaluation and `algebra` build
# the binary form from the private constructors' unique names.
def intToUInt(loc: Meta, n: int, bzero: str, dubinc: str, incdub: str,
              uint_ty: Type | None = None) -> Term:
    if n <= 0:
        return mkBZero(loc, bzero, uint_ty)
    elif n % 2 == 1:
        return mkIncDub(loc, intToUInt(loc, (n - 1) // 2, bzero, dubinc,
                                       incdub, uint_ty), cname=incdub)
    else:
        return mkDubInc(loc, intToUInt(loc, n // 2 - 1, bzero, dubinc,
                                       incdub, uint_ty), cname=dubinc)
    
def _resolved_or_var(loc: Meta, ty: Type | None, name: str) -> VarRef:
  # A ``ResolvedVar`` when ``name`` is already uniquified (contains a
  # '.'), otherwise a pre-uniquify ``Var``. Fast-arithmetic call sites
  # in the type checker pass uniquified names extracted from the
  # existing AST; parser call sites pass the bare source name.
  if '.' in name:
    return ResolvedVar(loc, ty, name)
  return NumeralVar(loc, ty, name)

@dataclass(eq=False)
class NumeralVar(Var):
  """A name the parser puts inside a numeral: `lit`, `suc`, `zero` or
  `fromNat`. If the file imports UInt, it may also mean the library's
  (see `numeral_names`), so `5` works in a file that can't see Nat,
  which is private to UInt (#1412)."""

  def _rebuild(self, typeof: Optional[Type]) -> NumeralVar:
    return NumeralVar(self.location, typeof, self.name)

  def uniquify(self, env: UniquifyEnv, ctx: UniquifyContext) -> OverloadedVar:  # type: ignore[override]
    names = numeral_names(self.name, env)
    if names is not None:
      return OverloadedVar(self.location, self.typeof, names)
    return super().uniquify(env, ctx)

def numeral_names(name: str, env: UniquifyEnv) -> list[str] | None:
  """The unique names of `name` (`lit`, `suc`, `zero` or `fromNat`) in a
  numeral: those in scope, plus the library's if the file imports UInt
  (`zero` in scope may be only the CommSemiring member)."""
  names = list(env.get(name, []))
  if '__module__UInt' in env or '__module__Nat' in env:
    lib = _library_names('UInt' if name == 'fromNat' else 'Nat').get(name, [])
    names += [n for n in lib if n not in names]
  return names or None

# For each module, its checked AST and the names a file of the module sees.
_library_names_cache: dict[str, tuple[object, UniquifyEnv]] = {}

def _library_names(module: str) -> UniquifyEnv:
  ast = get_uniquified_modules().get(module)
  if ast is None:
    return {}
  cached = _library_names_cache.get(module)
  if cached is not None and cached[0] is ast:
    return cached[1]
  names: UniquifyEnv = {'no overload': {}}
  outer = get_current_module()
  set_current_module(module)
  try:
    for stmt in ast:
      stmt.collect_exports(names, module)
  finally:
    set_current_module(outer)
  _library_names_cache[module] = (ast, names)
  return names

def mkZero(loc: Meta, zname: str | bool = 'zero',
           ty: Type | None = None) -> VarRef:
  return _resolved_or_var(loc, ty, str(zname))

def mkSuc(loc: Meta, arg: Term, sname: str | bool = 'suc',
          ty: Type | None = None) -> Call:
  return Call(loc, ty, _resolved_or_var(loc, None, str(sname)), [arg])

def intToNat(
    loc: Meta,
    n: int,
    zname: str | bool = 'zero',
    sname: str | bool = 'suc',
    ty: Type | None = None,
) -> Term:
  return mkNumeral(loc, ty, max(n, 0), _resolved_or_var(loc, None, str(sname)),
                   mkZero(loc, zname=zname, ty=ty))

def may_match_in_numeral(rule: AutoRewriteRule) -> bool:
  """Whether ``rule`` might apply to a part of a ``Numeral``, that is, to
  ``suc`` or ``suc^k(zero)``: true unless its left side has something
  other than ``suc``, ``zero``, a pattern variable, or a numeral (#1025).
  For example ``suc(n)`` might, but ``suc(lit(n))`` and ``i`` (in the
  equation ``i = 0``) can't."""
  def may(lhs: Term) -> bool:
    match lhs:
      case Numeral():
        return True
      case VarRef():
        return lhs in rule.variables \
          or base_name(lhs.get_name()) in ('suc', 'zero')
      case Call(_, _, VarRef() as rator, [arg]) \
          if base_name(rator.get_name()) == 'suc':
        return may(arg)
    return False
  return may(rule.lhs)

def isNat(t: Term) -> bool:
  # Value-type recognizer — see the comment on ``isUInt`` for why
  # plain ``Var`` is intentionally excluded.
  match t:
    case Numeral(suc=s, zero=z):
      return isinstance(s, (OverloadedVar, ResolvedVar)) and isNat(z)
    case (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)) if base_name(n) == 'zero':
      return True
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)), [arg]) \
         if base_name(n) == 'suc':
      return isNat(arg)
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)), [arg]) \
         if base_name(n) == 'lit':
      return isNat(arg)
    case _:
      return False

def isRawNat(t: Term) -> bool:
  # ``zero`` / ``suc(zero)`` / ... with no ``lit`` wrapping. Used by
  # ``isLitNat`` so that ``lit(ℕn)`` (which the parser desugars to
  # ``lit(lit(suc^n(zero)))``) is NOT collapsed to ``ℕn``: that
  # surface form has an extra ``lit`` wrapper the pretty-printer
  # must preserve so the AST round-trips.
  match t:
    case Numeral(zero=z):
      return isRawNat(z)
    case (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n) | Var(_, _, n)) if base_name(n) == 'zero':
      return True
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n) | Var(_, _, n)), [arg]) \
         if base_name(n) == 'suc':
      return isRawNat(arg)
    case _:
      return False

def isLitNat(t: Term) -> bool:
  match t:
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n) | Var(_, _, n)), [arg]) \
         if base_name(n) == 'lit':
      return isRawNat(arg)
    case _:
      return False

def isLitUInt(t: Term) -> bool:
  match t:
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n) | Var(_, _, n)), [arg]) \
         if base_name(n) == 'fromNat':
      return isLitNat(arg)
    case _:
      return False
  
def isInt(t: Term) -> bool:
  # Value-type recognizer — see the comment on ``isUInt`` for why
  # plain ``Var`` is intentionally excluded.
  match t:
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)), [arg]) \
      if base_name(n) == 'pos':
      return isUInt(arg)
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)), [arg]) \
      if base_name(n) == 'negsuc':
      return isUInt(arg)
    case _:
      return False

def getZero(t: Term) -> str | bool:
  match t:
    case Numeral(suc=s, zero=z) if isinstance(s, (OverloadedVar, ResolvedVar)):
      return getZero(z)
    case (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)) if base_name(n) == 'zero':
      return n
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)), [arg]) \
      if base_name(n) == 'suc':
      return getZero(arg)
    case _:
      return False

def getSuc(t: Term) -> str | bool:
  match t:
    case Numeral(suc=s) if isinstance(s, (OverloadedVar, ResolvedVar)):
      return s.get_name()
    case (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)) if base_name(n) == 'zero':
      return False
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)), [_]) \
      if base_name(n) == 'suc':
      return n
    case _:
      return False

def natToInt(t: Term) -> int:
  match t:
    case Numeral(value=v, zero=z):
      return v + natToInt(z)
    case (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n) | Var(_, _, n)) if base_name(n) == 'zero':
      return 0
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n) | Var(_, _, n)), [arg]) \
      if base_name(n) == 'suc':
      return 1 + natToInt(arg)
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n) | Var(_, _, n)), [arg]) \
      if base_name(n) == 'lit':
      return natToInt(arg)
    case _:
      raise InternalError('natToInt: not a Nat: ' + str(t))

def uintToInt(t: Term) -> int:
  match t:
    case (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)) if _is_uint_ctor(n, 'bzero'):
      return 0
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)), [arg]) \
      if _is_uint_ctor(n, 'dub_inc'):
      return 2 * (1 + uintToInt(arg))
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)), [arg]) \
      if _is_uint_ctor(n, 'inc_dub'):
      return 1 + 2 * uintToInt(arg)
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n) | Var(_, _, n)), [arg]) \
      if base_name(n) == 'fromNat':
      return natToInt(arg)
    case _:
      raise InternalError('uintToInt: not a uint ' + str(t))

def _extract_lit_nat_names(t: Term) -> tuple[str, str | None, str] | None:
  # If `t` is `lit(suc(suc(...zero)))`, return the uniquified
  # `(lit_name, suc_name_or_None, zero_name)` extracted from its nodes.
  # `suc_name` is None when the value is 0 (no `suc` in the AST).
  if not isLitNat(t):
    return None
  assert isinstance(t, Call) and isinstance(t.rator, VarRef)
  inner = t.args[0]
  zname = getZero(inner)
  if not isinstance(zname, str):
    return None
  sname = getSuc(inner)
  return (t.rator.get_name(),
          sname if isinstance(sname, str) else None,
          zname)

def try_fast_lit_nat_arith(loc: Meta, rator: Term, args: list[Term],
                           ty: Type | None, env: Env) -> Term | None:
  # Compute `op` on `lit`-wrapped Nat literals directly, bypassing the
  # step-by-step auto-rewrite rules (lit_suc_mult, lit_suc_add, etc.)
  # whose recursive unfolding is O(N^2) or worse for N-digit operands.
  # Returns the result as a literal Nat (or Bool for comparisons), or
  # None if the fast path does not apply.
  if len(args) < 2:
    return None
  if not isinstance(rator, (Var, OverloadedVar, ResolvedVar)):
    return None
  op = base_name(rator.get_name())
  if op not in ('+', '*', '^', '∸', '/', '%', 'gcd', '≤', '<'):
    return None
  # Only the stdlib's Nat functions may be computed natively: a user can
  # define a same-named function over their own `lit`/`suc`/`zero` shapes.
  binding = env.dict.get(rator.get_name())
  if not isinstance(binding, TermBinding) or binding.module != 'Nat':
    return None
  values: list[int] = []
  lit_name: str | None = None
  suc_name: str | None = None
  zero_name: str | None = None
  for arg in args:
    comp = _extract_lit_nat_names(arg)
    if comp is None:
      return None
    ln, sn, zn = comp
    values.append(natToInt(arg))
    if lit_name is None:
      lit_name = ln
    if suc_name is None:
      suc_name = sn
    if zero_name is None:
      zero_name = zn
  if lit_name is None or zero_name is None:
    return None
  if len(values) > 2 and op not in ('+', '*'):
    return None
  if op == '+':
    result_int = sum(values)
  elif op == '*':
    result_int = 1
    for v in values:
      result_int *= v
  elif op == '^':
    if values[1] > 4096:
      return None
    result_int = values[0] ** values[1]
  elif op == '∸':
    result_int = max(0, values[0] - values[1])
  elif op == '/':
    if values[1] == 0:
      return None
    result_int = values[0] // values[1]
  elif op == '%':
    if values[1] == 0:
      return None
    result_int = values[0] % values[1]
  elif op == 'gcd':
    # Agrees with the Euclidean `gcd` in lib/Nat.pf, including gcd(a, 0) = a.
    result_int = math.gcd(values[0], values[1])
  elif op == '≤':
    return Bool(loc, ty, values[0] <= values[1])
  elif op == '<':
    return Bool(loc, ty, values[0] < values[1])
  else:
    return None
  if result_int > 0 and suc_name is None:
    return None
  inner = intToNat(loc, result_int, zname=zero_name,
                   sname=suc_name or 'suc')
  return Call(loc, ty, _resolved_or_var(loc, None, lit_name), [inner])

def _is_uint_binary_type(ty: Type | VarRef | None, env: Env) -> bool:
  # Whether ``ty`` is the UInt library's ``Binary`` representation type
  # (a named type is a ``VarRef``). ``Binary`` is ``private`` to the UInt
  # module, so a user file cannot name it: a call whose result type is
  # this ``Binary`` is therefore a library UInt operation, which is what
  # lets the fast path tell the built-in UInt conversion/arithmetic apart
  # from a same-named user overload (e.g. ``fun fromNat(n:Nat) -> Nat``).
  binary_name = _uint_name('Binary', env)
  return binary_name is not None \
      and isinstance(ty, VarRef) \
      and ty.get_name() == binary_name

def _mk_uint_from_int(loc: Meta, n: int, ty: Type | None, env: Env) -> Term | None:
  # Build the compact ``Binary`` value for ``n`` using the environment's
  # uniquified constructor names, so the result is structurally identical
  # to what the opaque recursive reduction would produce.
  bz = _uint_name('bzero', env)
  di = _uint_name('dub_inc', env)
  idd = _uint_name('inc_dub', env)
  if bz is None or di is None or idd is None:
    return None
  return intToUInt(loc, n, bzero=bz, dubinc=di, incdub=idd, uint_ty=ty)

def try_fast_uint_arith(loc: Meta, rator: Term, args: list[Term],
                        ty: Type | None, env: Env) -> Term | None:
  # Full-evaluation (``assert``/``evaluate``) fast path for UInt.  A UInt
  # literal enters the evaluator as ``fromNat(<unary Nat of depth N>)``,
  # whose opaque unfolding is O(N); and the recursive ``Binary`` division
  # operator is O(N/M).  Both make ``assert`` on large literals take tens
  # of seconds (issue #1050).  Here we compute the result with Python ints
  # and emit the compact ``Binary`` value directly.  Returns None unless
  # every operand is a concrete UInt literal, so symbolic terms fall
  # through to normal reduction.  Only sound under ``eval_all``, where the
  # ``fromNat``/``Binary``-operator shape that proof automation keys on is
  # already being reduced away.
  #
  # To avoid hijacking a same-named user overload (issue #1050 review),
  # value-producing operations require the call's result type to be the
  # UInt library's private ``Binary`` -- unspoofable by user code -- so a
  # user ``fromNat : Nat -> Nat`` (or any op not returning UInt) is left
  # to normal reduction.  Comparisons return ``bool``, so they instead
  # rely on both operands being genuine UInt values (built from the
  # private UInt constructors), the same operand-type guard the Nat fast
  # path uses.
  if not isinstance(rator, (Var, OverloadedVar, ResolvedVar)):
    return None
  op = base_name(rator.get_name())
  if op == 'fromNat':
    if len(args) == 1 and isNat(args[0]) and _is_uint_binary_type(ty, env):
      return _mk_uint_from_int(loc, natToInt(args[0]), ty, env)
    return None
  if op not in ('+', '*', '∸', '/', '%', '<', '≤'):
    return None
  if len(args) != 2 or not (isUInt(args[0]) and isUInt(args[1])):
    return None
  a = uintToInt(args[0])
  b = uintToInt(args[1])
  if op == '<':
    return Bool(loc, ty, a < b)
  if op == '≤':
    return Bool(loc, ty, a <= b)
  if not _is_uint_binary_type(ty, env):
    return None
  if op == '+':
    result_int = a + b
  elif op == '*':
    result_int = a * b
  elif op == '∸':
    result_int = max(0, a - b)
  elif op == '/':
    # UInt division truncates and defines n / 0 = 0 (lib/UIntDiv.pf).
    result_int = a // b if b != 0 else 0
  else:  # '%' : n % m = n ∸ (n / m) * m, so n % 0 = n (lib/UIntDiv.pf).
    result_int = a % b if b != 0 else a
  return _mk_uint_from_int(loc, result_int, ty, env)

def _same_numeric_literal(t1: AST, t2: AST) -> bool:
  if not isinstance(t1, Term) or not isinstance(t2, Term):
    return False
  if isNat(t1) and isNat(t2):
    return natToInt(t1) == natToInt(t2)
  if isUInt(t1) and isUInt(t2):
    return uintToInt(t1) == uintToInt(t2)
  return False

def formulas_equal_modulo_numeric_literals(frm1: AST, frm2: AST) -> bool:
  if frm1 == frm2 or _same_numeric_literal(frm1, frm2):
    return True
  match (frm1, frm2):
    case (Numeral() as n1, Numeral() as n2):
      k = min(n1.value, n2.value)
      return formulas_equal_modulo_numeric_literals(n1.suc, n2.suc) \
          and formulas_equal_modulo_numeric_literals(_drop_sucs(n1, k),
                                                     _drop_sucs(n2, k))
    case (Call(_, _, rator1, args1), Call(_, _, rator2, args2)) \
         if len(args1) == len(args2):
      return formulas_equal_modulo_numeric_literals(rator1, rator2) \
          and all(formulas_equal_modulo_numeric_literals(arg1, arg2)
                  for (arg1, arg2) in zip(args1, args2))
    case (And(_, _, args1), And(_, _, args2)) if len(args1) == len(args2):
      return all(formulas_equal_modulo_numeric_literals(arg1, arg2)
                 for (arg1, arg2) in zip(args1, args2))
    case (Or(_, _, args1), Or(_, _, args2)) if len(args1) == len(args2):
      return all(formulas_equal_modulo_numeric_literals(arg1, arg2)
                 for (arg1, arg2) in zip(args1, args2))
    case (IfThen(_, _, prem1, conc1), IfThen(_, _, prem2, conc2)):
      return formulas_equal_modulo_numeric_literals(prem1, prem2) \
          and formulas_equal_modulo_numeric_literals(conc1, conc2)
    case (All(_, _, _, _, body1), All(_, _, _, _, body2)):
      return formulas_equal_modulo_numeric_literals(body1, body2)
    case (Some(_, _, vars1, body1), Some(_, _, vars2, body2)) \
         if len(vars1) == len(vars2):
      return formulas_equal_modulo_numeric_literals(body1, body2)
    case (TermInst(_, _, subject1, tyargs1, _, dicts=dicts1),
          TermInst(_, _, subject2, tyargs2, _, dicts=dicts2)) \
         if len(tyargs1) == len(tyargs2):
      # The operations passed for a where clause (#1282) must agree.
      return len(dicts1) == len(dicts2) \
          and all(d1 == d2 for (d1, d2) in zip(dicts1, dicts2)) \
          and formulas_equal_modulo_numeric_literals(subject1, subject2) \
          and all(formulas_equal_modulo_numeric_literals(tyarg1, tyarg2)
                  for (tyarg1, tyarg2) in zip(tyargs1, tyargs2))
    case (TermInst(_, _, subject, _, _, dicts=dicts1), _):
      return not dicts1 and formulas_equal_modulo_numeric_literals(subject, frm2)
    case (_, TermInst(_, _, subject, _, _, dicts=dicts2)):
      return not dicts2 and formulas_equal_modulo_numeric_literals(frm1, subject)
    case (TAnnote(_, _, subject1, _), _):
      return formulas_equal_modulo_numeric_literals(subject1, frm2)
    case (_, TAnnote(_, _, subject2, _)):
      return formulas_equal_modulo_numeric_literals(frm1, subject2)
    case _:
      return False

def check_nat_literal_size(loc: Meta, num: int) -> None:
    # Reject a Nat literal so large that computing with it would overflow
    # the recursion limit mid-check, with a located ``ParseError`` rather
    # than an opaque "maximum recursion depth exceeded" (issue #1021).
    from flags import MAX_NAT_LITERAL
    from error import ParseError
    if num > MAX_NAT_LITERAL:
        raise ParseError(
            loc,
            f'the Nat literal ℕ{num} is too large: Nat numbers are unary '
            f'(zero and suc), so Deduce supports Nat literals up to '
            f'ℕ{MAX_NAT_LITERAL}. For larger numbers, use UInt.',
        )

def _lit(loc: Meta, num: int) -> Term:
    # ``lit(ℕnum)``, the form of the parsers' Nat literals and the Nat
    # inside a UInt literal (below).
    return Call(loc, None, NumeralVar(loc, None, 'lit'), [intToNat(loc, num)])

def mkLitNat(loc: Meta, num: int) -> Term:
    check_nat_literal_size(loc, num)
    return _lit(loc, num)

def mkUIntLit(loc: Meta, num: int) -> Term:
    return Call(loc, None, NumeralVar(loc, None, 'fromNat'), [_lit(loc, num)])
  
def mkPos(loc: Meta, arg: Term) -> Term:
  return Call(loc, None, Var(loc, None, 'pos'), [arg])

def mkNeg(loc: Meta, arg: Term) -> Term:
  return Call(loc, None, Var(loc, None, 'negsuc'), [arg])

# The following is used in the parser.
def mkIntLit(loc: Meta, n: int, sign: str) -> Term:
  if sign == 'PLUS':
    return mkPos(loc, mkUIntLit(loc, n))
  else:
    return mkNeg(loc, mkUIntLit(loc, n - 1))

# Geometry notation (#1193). `∠ABC`, `m∠ABC` and `△ABC` are one token
# each (Deduce.lark) and stand for calls of these library functions; a
# call whose arguments are all point names prints back in that form.
# `90°` stands for `deg(+90)` and a non-negative `deg` literal prints so.
GEOMETRY_SIGILS = {'m∠': 'm_angle', '∠': 'angle', '△': 'tri'}
_POINT_NAME = re.compile(r"[^\W\d_λ₀₁₂₃₄₅₆₇₈₉][₀₁₂₃₄₅₆₇₈₉']*")

def mkGeometryFigure(loc: Meta, text: str) -> Term:
  sigil = 'm∠' if text.startswith('m∠') else text[0]
  fun = GEOMETRY_SIGILS[sigil]
  names = _POINT_NAME.findall(text[len(sigil):])
  if len(names) != 3:
    vertex = ', the vertex in the middle' if sigil != '△' else ''
    raise ParseError(loc, f'{sigil} needs three point names right after it, with no '
                     f'spaces{vertex}, as in {sigil}ABC, not\n\t{text}\n'
                     'Each name is one letter, maybe followed by primes or subscript '
                     f'digits; for other names write {fun}(P, Q, R).')
  return Call(loc, None, Var(loc, None, fun), [Var(loc, None, n) for n in names])

def mkDegrees(loc: Meta, text: str) -> Term:
  return Call(loc, None, Var(loc, None, 'deg'), [mkIntLit(loc, int(text[:-1]), 'PLUS')])

def geometryToStr(t: Call) -> str | None:
  name = callable_name(t.rator)
  if name is None:
    return None
  name = base_name(name)
  if name == 'deg' and len(t.args) == 1 and isDeduceInt(t.args[0]):
    n = deduceIntToInt(t.args[0])
    return n[1:] + '°' if n.startswith('+') else None
  for sigil, fun in GEOMETRY_SIGILS.items():
    if name == fun and len(t.args) == 3:
      names = [str(a) for a in t.args]
      if all(isinstance(a, VarRef) and _POINT_NAME.fullmatch(n)
             for a, n in zip(t.args, names)):
        return sigil + ''.join(names)
  return None

def isDeduceInt(t: Term) -> bool:
  match t:
    case Call(_, _, (Var(_, _, name) | OverloadedVar(_, _, [name, *_]) | ResolvedVar(_, _, name)), [arg]) if base_name(name) == 'pos':
      return isUInt(arg)
    case Call(_, _, (Var(_, _, name) | OverloadedVar(_, _, [name, *_]) | ResolvedVar(_, _, name)), [arg]) if base_name(name) == 'negsuc':
      return isUInt(arg)
    case _:
      return False

def deduceIntToInt(t: Term) -> str:
  match t:
    case Call(_, _, (Var(_, _, name) | OverloadedVar(_, _, [name, *_]) | ResolvedVar(_, _, name)), [arg]) if base_name(name) == 'pos':
      return '+' + str(uintToInt(arg))
    case Call(_, _, (Var(_, _, name) | OverloadedVar(_, _, [name, *_]) | ResolvedVar(_, _, name)), [arg]) if base_name(name) == 'negsuc':
      return '-' + str(1 + uintToInt(arg))
    case _:
      internal_error(t.location, 'deduceIntToInt: expected an int, not ' + str(t))

def _con_name(t: Term) -> str | None:
  match t:
    case (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)) \
      if _is_library_name('Rat', n):
      return base_name(n)
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)), _) \
      if _is_library_name('Rat', n):
      return base_name(n)
    case _:
      return None

def _pos_to_fraction(t: Term) -> tuple[int, int] | None:
  # The stdlib's private `Pos` (lib/RatPos.pf): pint(n) is 1 + n and
  # pfrac(q, y) is q + 1 / (1 + y).
  match t:
    case Call(_, _, _, [n]) if _con_name(t) == 'pint' and isUInt(n):
      return (1 + uintToInt(n), 1)
    case Call(_, _, _, [q, y]) if _con_name(t) == 'pfrac' and isUInt(q):
      frac = _pos_to_fraction(y)
      if frac is None:
        return None
      a, b = frac
      return (uintToInt(q) * (a + b) + b, a + b)
    case _:
      return None

def ratToStr(t: Term) -> str | None:
  # Render a concrete `Rat` value (lib/RatDefs.pf) as the source that
  # builds it: `rat(+n)` for integers, `frac(+n, d)` otherwise.
  name = _con_name(t)
  if name == 'rzero' and not isinstance(t, Call):
    return 'rat(+0)'
  if name not in ('rpos', 'rneg') or not isinstance(t, Call) or len(t.args) != 1:
    return None
  frac = _pos_to_fraction(t.args[0])
  if frac is None:
    return None
  n = ('+' if name == 'rpos' else '-') + str(frac[0])
  return 'rat(' + n + ')' if frac[1] == 1 else 'frac(' + n + ', ' + str(frac[1]) + ')'

def is_constructor(constr_name: str, env: Env) -> bool:
  return constr_name in env.constructors()

def is_literal(term: Term, env: Env) -> bool:
  """Whether `term` is a literal: a UInt or Nat numeral, a Boolean, or a
  constructor applied to literals, such as `+2`, `-3` (`negsuc(2)`) or
  `[1, 2]`. An opaque call or a postulated constant is not a literal,
  though nothing inside it is a variable: like a variable, it stands
  for a value the student cannot see."""
  match term:
    case Bool() | Numeral():
      return True
    case TermInst(_, _, subject, _, _):
      return is_literal(subject, env)
    case VarRef():
      return is_constructor(term.get_name(), env)
    case Call(_, _, rator, args) if isLitUInt(term) \
        or is_constr_term(rator, env):
      return isLitUInt(term) or all(is_literal(a, env) for a in args)
    case _:
      return False

def constructor_arity(constr_name: str | None, env: Env) -> int | None:
  """The number of parameters of the union constructor `constr_name`,
  or None if it is not a constructor."""
  for binding in env.dict.values():
    if isinstance(binding, TypeBinding) and isinstance(binding.defn, Union):
      for constr in binding.defn.alternatives:
        if constr.name == constr_name:
          return len(constr.parameters)
  return None

def _constr_name(rator: Term) -> str | None:
  match rator:
    case TermInst(_, _, subject, _, _):
      return _constr_name(subject)
    case VarRef():
      return rator.get_name()
    case _:
      return None

def is_function_value(term: Term, env: Env) -> bool:
  """A lambda, or a constructor not applied to all of its arguments."""
  if isinstance(term, (Lambda, Generic)):
    return True
  name = _constr_name(term.rator if isinstance(term, Call) else term)
  arity = constructor_arity(name, env)
  given = len(term.args) if isinstance(term, Call) else 0
  return arity is not None and given < arity

def first_non_value(term: Term, env: Env) -> Term | None:
  """The first part of `term` that is not built from constructors (and
  Booleans and arrays): a function, or a call that evaluation could not
  reduce. None when `term` is such a value. Two such values are equal
  exactly when they are syntactically equal, which is what `assert` and
  `print` rely on."""
  match term:
    case Bool() | Numeral():
      return None
    case TermInst(_, _, subject, _, _):
      return first_non_value(subject, env)
    case Array(_, _, elements):
      return next((bad for e in elements
                   if (bad := first_non_value(e, env)) is not None), None)
    case VarRef():
      # A constructor with parameters, referenced bare, is a function.
      return None if constructor_arity(term.get_name(), env) == 0 else term
    case Call(_, _, rator, args) \
        if constructor_arity(_constr_name(rator), env) == len(args):
      return next((bad for a in args
                   if (bad := first_non_value(a, env)) is not None), None)
    case _:
      return term

def hide_type_args(value: Term) -> Term:
  """`value` (as accepted by `first_non_value`) with every type
  instantiation marked inferred, so `print` shows `cons(false, nil)`
  whether evaluation produced `nil` or `@nil<bool>`, as the compiled
  program does (#1315). The instantiations stay, because printers such
  as `nodeListToString` recognize constructors by them."""
  match value:
    case TermInst(subject=subject, dicts=[]):
      return dataclasses.replace(value, subject=hide_type_args(subject), inferred=True)
    case Array(_, _, elements):
      return dataclasses.replace(value, elements=[hide_type_args(e) for e in elements])
    case Numeral():
      return value
    case Call(_, _, rator, args):
      return dataclasses.replace(value, rator=hide_type_args(rator),
                     args=[hide_type_args(a) for a in args])
    case _:
      return value

def is_constr_term(term: Term, env: Env) -> bool:
  if isinstance(term, VarRef):
    return is_constructor(term.get_name(), env)
  match term:
    case TermInst(_, _, body):
      return is_constr_term(body, env)
    case _:
      return False

def constr_name(term: Term) -> str:
  if isinstance(term, VarRef):
    return term.get_name()
  match term:
    case TermInst(_, _, body):
      return constr_name(body)
    case _:
      raise InternalError('constr_name unhandled ' + str(term))
    
def _drop_sucs(n: Numeral, k: int) -> Term:
  """``n`` with its outer ``k`` ``suc``s removed."""
  return mkNumeral(n.location, n.typeof, n.value - k, n.suc, n.zero)

def constructor_conflict(term1: Term, term2: Term, env: Env) -> bool:
  match (term1, term2):
    case (Numeral() as n1, Numeral() as n2) if n1.suc == n2.suc:
      # Remove the `suc`s they share at once, not one call per `suc`.
      k = min(n1.value, n2.value)
      return constructor_conflict(_drop_sucs(n1, k), _drop_sucs(n2, k), env)
    case (Call(_, _, rator1, rands1),
          Call(_, _, rator2, rands2)) if is_constr_term(rator1, env) and is_constr_term(rator2, env):
     if constr_name(rator1) != constr_name(rator2):
       return True
     else:
       return any([constructor_conflict(rand1, rand2, env) \
                   for (rand1, rand2) in zip(rands1, rands2)])
    case (Call(_, _, rator1, rands1), term2) if is_constr_term(rator1, env) and is_constr_term(term2, env):
      if constr_name(rator1) != constr_name(term2):
        return True
    case (term1, term2) if is_constr_term(term1, env) and is_constr_term(term2, env):
      if constr_name(term1) != constr_name(term2):
        return True
    case (term1, Call(_, _, rator2, rands2)) if is_constr_term(term1, env) and is_constr_term(rator2, env):
      if constr_name(term1) != constr_name(rator2):
        return True
    case (Bool(_, _, True), Bool(_, _, False)):
      return True
    case (Bool(_, _, False), Bool(_, _, True)):
      return True
  return False

def _is_named(node: object, base: str) -> bool:
  if isinstance(node, OverloadedVar):
    return base_name(node.resolved_names[0]) == base
  if isinstance(node, ResolvedVar):
    return base_name(node.name) == base
  return False

def isNodeList(t: Term) -> bool:
  match t:
    case TermInst(_, _, ctor, _, _) if _is_named(ctor, 'empty'):
      return True
    case Call(_, _, TermInst(_, _, ctor, _, _),
              [_, ls]) if _is_named(ctor, 'node'):
      return isNodeList(ls)
    case _:
      return False

def nodeListToList(t: Term) -> list[Term]:
  match t:
    case TermInst(_, _, ctor, _, _) if _is_named(ctor, 'empty'):
      return []
    case Call(_, _, TermInst(_, _, ctor, _, _),
              [arg, ls]) if _is_named(ctor, 'node'):
      return [arg] + nodeListToList(ls)
    case _:
      raise InternalError('nodeListToList: not a node list: ' + str(t))

def nodeListToString(t: Term) -> str | None:
  match t:
    case TermInst(_, _, ctor, _, _) if _is_named(ctor, 'empty'):
      return ''
    case Call(_, _, TermInst(_, _, ctor, _, _),
              [arg, ls]) if _is_named(ctor, 'node'):
      rest = nodeListToString(ls)
      return str(arg) + ', ' + rest if rest is not None else None
    case _:
      return None

def mkEmpty(loc: Meta) -> Term:
  return Var(loc, None, 'empty')

def mkNode(loc: Meta, arg: Term, ls: Term) -> Term:
  return Call(loc, None, Var(loc, None, 'node'), [arg, ls])

def listToNodeList(loc: Meta, lst: Sequence[Term]) -> Term:
  if len(lst) == 0:
    return mkEmpty(loc)
  else:
    return mkNode(loc, lst[0], listToNodeList(loc, lst[1:]))

