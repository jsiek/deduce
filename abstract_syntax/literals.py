"""Recognizers, builders, and conversions for built-in literal shapes.

Scope: the helpers that bridge between Python-level values and the
constructor stacks the language uses for its literals. Covers:
  * ``Nat`` (``zero``/``suc``): ``mkZero``, ``mkSuc``, ``intToNat``,
    ``isNat``/``isLitNat``, ``natToInt``, ``getZero``/``getSuc``.
  * ``UInt`` (``bzero``/``inc_dub``/``dub_inc``): ``mkBZero``,
    ``mkIncDub``, ``mkDubInc``, ``intToUInt``, ``isUInt``, ``uintToInt``,
    ``uint_lit_step``, ``try_uint_lit_arith``.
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
  # Value-type recognizer: a literal, or a value of UInt's private
  # ``Binary`` in the *post-uniquify* shape. Accepting plain ``Var`` would let
  # ``Call.__str__`` collapse user-written ``pos(N)`` / ``negsuc(N)``
  # (via ``isDeduceInt``) into ``+N`` / ``-(N+1)`` — which then re-parses
  # to a unary-minus AST rather than the original constructor and breaks
  # the round-trip (see int1.pf).
  match t:
    case Numeral():
      return True
    case (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)) if _is_uint_ctor(n, 'bzero'):
      return True
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)), [arg]) \
      if _is_uint_ctor(n, 'inc_dub'):
        return isUInt(arg)
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)), [arg]) \
      if _is_uint_ctor(n, 'dub_inc'):
        return isUInt(arg)
    case _:
      return False

# Unique names of the stdlib declarations that the checker builds or
# recognizes directly, keyed by (module, base name). Each is recorded
# when its module declares it (``register_library_name``), so a
# same-named declaration in another module is never mistaken for it:
#   UInt: the private ``Binary`` representation, its constructors and
#         the helper ``dub`` (lib/UIntDefs.pf);
#   Rat:  the constructors of ``Rat`` and of the private ``Pos``
#         (lib/RatDefs.pf, lib/RatPos.pf), and ``frac``, which
#         ``ratToStr`` renders.
_LIBRARY_DECLS = {
  'UInt': ('Binary', 'bzero', 'dub_inc', 'inc_dub', 'dub'),
  'Rat': ('rzero', 'rpos', 'rneg', 'pint', 'pfrac', 'frac'),
}
library_names: dict[tuple[str, str], str] = {}

# The number tower (#1487): UInt inside Int inside Rat inside Real. Each
# type is declared by the module of the same name, with the function
# that converts a narrower number into it. The conversion from a type S
# into T is recorded in ``library_names`` under (T, S).
NUMBER_TOWER = (('UInt', ''), ('Int', 'pos'), ('Rat', 'rat'), ('Real', 'real'))
_CONVERSIONS = {(t, c) for (t, c) in NUMBER_TOWER if c}

def register_library_name(module: str, name: str, typ: AST | None = None) -> None:
  if base_name(name) in _LIBRARY_DECLS.get(module, ()):
    library_names[(module, base_name(name))] = name
  if (module, base_name(name)) in _CONVERSIONS and isinstance(typ, FunctionType) \
     and len(typ.param_types) == 1 and (source := _tower_name(typ.param_types[0])):
    library_names[(module, source)] = name

def _tower_name(typ: AST | None) -> str | None:
  """The name of a type of the tower; `UInt` is the view of `Binary`."""
  if not isinstance(typ, VarRef):
    return None
  if typ.get_name() == library_names.get(('UInt', 'Binary')):
    return 'UInt'
  name = base_name(typ.get_name())
  return name if any(name == t for (t, _) in NUMBER_TOWER[1:]) else None

def tower_rank(typ: AST | None) -> int | None:
  """The place of a number type in the tower, narrowest first."""
  name = _tower_name(typ)
  return None if name is None else [t for (t, _) in NUMBER_TOWER].index(name)

def tower_conversion(narrow: AST | None, wide: AST | None, env: Env) -> str | None:
  """The unique name of the library function that converts a number of
  type ``narrow`` into ``wide``, if both are in the tower and it is in
  scope: `rat` from UInt to Rat."""
  i, j = tower_rank(narrow), tower_rank(wide)
  if i is None or j is None or i >= j:
    return None
  name = library_names.get((NUMBER_TOWER[j][0], NUMBER_TOWER[i][0]))
  if name is None or name not in env:
    return None
  funty = env.get_type_of_term_var(ResolvedVar(cast(VarRef, narrow).location, None, name))
  if isinstance(funty, FunctionType) and funty.param_types == [narrow] \
     and funty.return_type == wide:
    return name
  return None

def _is_library_name(module: str, name: str) -> bool:
  return library_names.get((module, base_name(name))) == name

def _is_uint_ctor(name: str, ctor: str) -> bool:
  # Whether ``name`` is UInt's own ``Binary`` constructor ``ctor``, not
  # a same-named constructor of a user's union (#1254).
  return library_names.get(('UInt', ctor)) == name

def uint_name(name: str, env: Env) -> str | None:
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
      inc_dub_name = uint_name('inc_dub', env)
      if inc_dub_name is None:
        return None
      return mkIncDub(loc, get_arg(pos), cname=inc_dub_name)
    if isIncDub(pos):
      return _uint_double(loc, get_arg(pos), env)
    return None

def match_uint_lit_plus(shape: Term, arg: Term) -> tuple[str, Term] | None:
    """Match ``arg`` against a shape `k + x`, where `k` is a UInt literal
    and `x` a variable, after literals have been combined: `5` gives
    `x := 5 ∸ k` and `n + y` gives `x := (n ∸ k) + y`, if `n ≥ k`. For
    example, `2 + d` matches `1 + m` with `m := 1 + d` (#1435)."""
    if not (isinstance(shape, Call) and len(shape.args) == 2
            and base_name(callable_name(shape.rator) or '') == '+'
            and isinstance(shape.args[0], Numeral)
            and isinstance(shape.args[1], VarRef)):
      return None
    k = shape.args[0].value
    x = shape.args[1].get_name()
    if isinstance(arg, Numeral) and arg.value >= k:
      return x, Numeral(arg.location, arg.typeof, arg.value - k)
    if isinstance(arg, Call) and len(arg.args) >= 2 \
       and base_name(callable_name(arg.rator) or '') == '+' \
       and isinstance(arg.args[0], Numeral) \
       and arg.args[0].value >= k:
      n = arg.args[0].value
      rest = arg.args[1:]
      if n > k:
        rest = [Numeral(arg.location, arg.args[0].typeof, n - k)] + rest
      if len(rest) == 1:
        return x, rest[0]
      return x, Call(arg.location, arg.typeof, arg.rator, rest)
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
      bzero_name = uint_name('bzero', env)
      if bzero_name is None:
        return None
      return mkBZero(loc, zname=bzero_name)
    if isDubInc(x):
      # 2 * dub_inc(k) = dub_inc(inc_dub(k))
      dub_inc_name = uint_name('dub_inc', env)
      inc_dub_name = uint_name('inc_dub', env)
      if dub_inc_name is None or inc_dub_name is None:
        return None
      return mkDubInc(loc, mkIncDub(loc, get_arg(x), cname=inc_dub_name),
                      cname=dub_inc_name)
    if isIncDub(x):
      # 2 * inc_dub(k) = dub_inc(2 * k)
      inner = _uint_double(loc, get_arg(x), env)
      if inner is None:
        return None
      dub_inc_name = uint_name('dub_inc', env)
      if dub_inc_name is None:
        return None
      return mkDubInc(loc, inner, cname=dub_inc_name)
    dub_name = uint_name('dub', env)
    if dub_name is None:
      return None
    return Call(loc, None, ResolvedVar(loc, None, dub_name), [x])

# Build the compact binary (``bzero``/``inc_dub``/``dub_inc``)
# representation of ``n``. Recursion depth and node count are both
# O(log n), via a direct odd/even decomposition:
#   n odd  ->  inc_dub((n-1)/2)   [ 1 + 2k ]
#   n even ->  dub_inc(n/2 - 1)   [ 2(1 + k) ]
# The parsers do not use this: a UInt literal is a ``Numeral``, which
# ``uint_lit_step`` takes apart one step at a time.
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
  return Var(loc, ty, name)

def uint_lit_step(lit: Numeral) -> Term:
  """`lit` as one constructor of UInt's private `Binary` applied to a
  smaller literal: `0` is `bzero`, `2k+1` is `inc_dub(k)` and `2k+2` is
  `dub_inc(k)`. A recursive function over `Binary` takes a literal apart
  this way, one step per call. `lit` itself if UInt is not loaded."""
  loc, ty, n = lit.location, lit.typeof, lit.value
  names = [library_names.get(('UInt', c)) for c in ('bzero', 'inc_dub', 'dub_inc')]
  bzero, inc_dub, dub_inc = names
  if bzero is None or inc_dub is None or dub_inc is None:
    return lit
  if n == 0:
    return ResolvedVar(loc, ty, bzero)
  ctor, k = (inc_dub, (n - 1) // 2) if n % 2 == 1 else (dub_inc, n // 2 - 1)
  return Call(loc, ty, ResolvedVar(loc, None, ctor), [Numeral(loc, ty, k)])

def fold_uint_value(t: Term) -> Term:
  """`t` as a literal if it is `bzero`, or `inc_dub` or `dub_inc` of a
  literal, the inverse of `uint_lit_step`, so that a value of UInt has
  one form: `inc_dub(2)` is `5`. Otherwise `t`."""
  match t:
    case (OverloadedVar(_, _, [n]) | ResolvedVar(_, _, n)) if _is_uint_ctor(n, 'bzero'):
      return Numeral(t.location, t.typeof, 0)
    case Call(_, _, (OverloadedVar(_, _, [n]) | ResolvedVar(_, _, n)), [Numeral(value=k)]) \
        if _is_uint_ctor(n, 'inc_dub'):
      return Numeral(t.location, t.typeof, 2 * k + 1)
    case Call(_, _, (OverloadedVar(_, _, [n]) | ResolvedVar(_, _, n)), [Numeral(value=k)]) \
        if _is_uint_ctor(n, 'dub_inc'):
      return Numeral(t.location, t.typeof, 2 * k + 2)
  return t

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
  ret: Term = mkZero(loc, zname=zname, ty=ty)
  for _ in range(n):
    ret = mkSuc(loc, ret, sname=sname, ty=ty)
  return ret

def isNat(t: Term) -> bool:
  # Value-type recognizer — see the comment on ``isUInt`` for why
  # plain ``Var`` is intentionally excluded.
  match t:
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
    case (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)) if base_name(n) == 'zero':
      return n
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)), [arg]) \
      if base_name(n) == 'suc':
      return getZero(arg)
    case _:
      return False

def getSuc(t: Term) -> str | bool:
  match t:
    case (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)) if base_name(n) == 'zero':
      return False
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)), [_]) \
      if base_name(n) == 'suc':
      return n
    case _:
      return False

def natToInt(t: Term) -> int:
  match t:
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
    case Numeral(value=v):
      return v
    case (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)) if _is_uint_ctor(n, 'bzero'):
      return 0
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)), [arg]) \
      if _is_uint_ctor(n, 'dub_inc'):
      return 2 * (1 + uintToInt(arg))
    case Call(_, _, (OverloadedVar(_, _, [n, *_]) | ResolvedVar(_, _, n)), [arg]) \
      if _is_uint_ctor(n, 'inc_dub'):
      return 1 + 2 * uintToInt(arg)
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
  if op not in ('+', '*', '^', '∸', '÷', '%', 'gcd', '≤', '<'):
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
  elif op == '÷':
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
  if result_int > 0 and suc_name is None or result_int > MAX_NAT_LITERAL:
    return None
  inner = intToNat(loc, result_int, zname=zero_name,
                   sname=suc_name or 'suc')
  return Call(loc, ty, _resolved_or_var(loc, None, lit_name), [inner])

# UInt's operations that the checker computes on literals (#1412), and
# what each gives. `n ÷ 0 = 0` and `n % 0 = n`, as in lib/UIntDiv.pf, and
# `gcd(a, 0) = a`. `^` only while the result has at most a million bits.
_UINT_LIT_OPS: dict[str, Callable[[int, int], int | bool | None]] = {
  '+': lambda a, b: a + b,
  '*': lambda a, b: a * b,
  '∸': lambda a, b: max(0, a - b),
  '÷': lambda a, b: a // b if b != 0 else 0,
  '%': lambda a, b: a % b if b != 0 else a,
  '^': lambda a, b: a ** b if a.bit_length() * b <= 10**6 else None,
  'gcd': math.gcd,
  '<': lambda a, b: a < b,
  '≤': lambda a, b: a <= b,
}

def try_uint_lit_arith(loc: Meta, rator: Term, args: list[Term],
                       ty: Type | None, env: Env) -> Term | list[Term] | None:
  """A call of UInt's `+`, `*`, `∸`, `÷`, `%`, `^`, `gcd`, `<` or `≤` on
  literals, computed: `2 + 3` is `5` and `2 < 3` is `true`. Of a sum or
  product of more than two terms, the arguments with each run of
  adjacent literals combined, as in `2 + 3 + x` to `[5, x]`. None if
  nothing is computed."""
  if not isinstance(rator, (Var, OverloadedVar, ResolvedVar)):
    return None
  op = _UINT_LIT_OPS.get(base_name(rator.get_name()))
  binding = env.dict.get(rator.get_name())
  if op is None or len(args) < 2 or not isinstance(binding, TermBinding) \
     or binding.module != 'UInt':
    return None
  if len(args) == 2:
    if not (isUInt(args[0]) and isUInt(args[1])):
      return None
    result = op(uintToInt(args[0]), uintToInt(args[1]))
    if result is None:
      return None
    if isinstance(result, bool):
      return Bool(loc, BoolType(loc), result)
    return Numeral(loc, ty, result)
  combined: list[Term] = []
  for arg in args:
    prev = combined[-1] if combined else None
    if prev is not None and isUInt(prev) and isUInt(arg):
      value = op(uintToInt(prev), uintToInt(arg))
      assert isinstance(value, int)
      combined[-1] = Numeral(loc, ty, value)
    else:
      combined.append(arg)
  if len(combined) == len(args):
    return None
  return combined[0] if len(combined) == 1 else combined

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
    if num > MAX_NAT_LITERAL:
        raise ParseError(
            loc,
            f'the Nat literal ℕ{num} is too large: Deduce supports Nat '
            f'literals up to ℕ{MAX_NAT_LITERAL}. Write the UInt literal '
            f'{num} instead.',
        )

def mkLitNat(loc: Meta, num: int) -> Term:
    # ``ℕnum`` is ``lit(suc^num(zero))``, with the names in scope.
    check_nat_literal_size(loc, num)
    return Call(loc, None, Var(loc, None, 'lit'), [intToNat(loc, num)])

def mkNumeral(loc: Meta, num: int) -> Numeral:
    return Numeral(loc, None, num)
  
def mkPos(loc: Meta, arg: Term) -> Term:
  return Call(loc, None, Var(loc, None, 'pos'), [arg])

def mkNeg(loc: Meta, arg: Term) -> Term:
  return Call(loc, None, Var(loc, None, 'negsuc'), [arg])

# The following is used in the parser.
def mkIntLit(loc: Meta, n: int, sign: str) -> Term:
  if sign == 'PLUS':
    return mkPos(loc, mkNumeral(loc, n))
  else:
    return mkNeg(loc, mkNumeral(loc, n - 1))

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

def mkDecimal(loc: Meta, text: str) -> Term:
  """The decimal `0.2`: the exact rational `frac(+1, 5)`, in lowest terms."""
  if text.count('.') != 1:
    raise ParseError(loc, text + ' is not a number: a decimal has one period, as in 0.25')
  whole, digits = text.split('.')
  n, d = int(whole + digits), 10 ** len(digits)
  g = math.gcd(n, d)
  return Call(loc, None, Var(loc, None, 'frac'),
              [mkIntLit(loc, n // g, 'PLUS'), mkNumeral(loc, d // g)])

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
  # Post-uniquify only (see `isUInt`): `pos(5)` as parsed prints as written.
  match t:
    case Call(_, _, (OverloadedVar(_, _, [name, *_]) | ResolvedVar(_, _, name)), [arg]) if base_name(name) == 'pos':
      return isUInt(arg)
    case Call(_, _, (OverloadedVar(_, _, [name, *_]) | ResolvedVar(_, _, name)), [arg]) if base_name(name) == 'negsuc':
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

def _int_literal_value(t: Term) -> int | None:
  """The value of the Int literal `+3` or `-3`, or of `- 3`, the negation
  of a UInt literal, as `-3` is parsed."""
  if isDeduceInt(t):
    return int(deduceIntToInt(t))
  match t:
    case Call(_, _, (OverloadedVar(_, _, [name, *_]) | ResolvedVar(_, _, name)), [arg]) \
        if base_name(name) == '-' and isUInt(arg):
      return -uintToInt(arg)
  return None

def ratFraction(t: Term) -> tuple[int, int] | None:
  """The numerator and denominator of a concrete fraction, which prints as
  `1/2` or `-1/2` (#1478): a `Rat` value whose denominator is not 1, or a
  call of the library's `frac` on literals, as in `frac(-1, 2)`. Pasted
  back, `-1/2` is `(-1) / 2`, the whole-number division that gives the
  same `Rat`."""
  match t:
    case Call(_, _, _, [n, d]) if _con_name(t) == 'frac' and isUInt(d) \
        and (v := _int_literal_value(n)) is not None:
      return (v, uintToInt(d))
  name = _con_name(t)
  if name in ('rpos', 'rneg') and isinstance(t, Call) and len(t.args) == 1:
    frac = _pos_to_fraction(t.args[0])
    if frac is not None and frac[1] != 1:
      return (frac[0] if name == 'rpos' else -frac[0], frac[1])
  return None

def _whole_rat_value(t: Term) -> int | None:
  """The value of a `Rat` value that is an integer."""
  name = _con_name(t)
  if name == 'rzero' and not isinstance(t, Call):
    return 0
  if name not in ('rpos', 'rneg') or not isinstance(t, Call) or len(t.args) != 1:
    return None
  whole = _pos_to_fraction(t.args[0])
  if whole is None or whole[1] != 1:
    return None
  return whole[0] if name == 'rpos' else -whole[0]

def ratToStr(t: Term) -> str | None:
  # Render a concrete `Rat` (lib/RatDefs.pf) as source that builds it:
  # `rat(+n)` for an integer, `n/d` for a fraction.
  if (frac := ratFraction(t)) is not None:
    return str(frac[0]) + '/' + str(frac[1])
  whole = _whole_rat_value(t)
  return None if whole is None else 'rat(' + ('-' if whole < 0 else '+') + str(abs(whole)) + ')'

def _is_conversion(rator: Term, wide: str) -> bool:
  """Whether ``rator`` is the library's conversion of a narrower number
  into the type ``wide`` of the tower, such as `rat` on a UInt."""
  name = callable_name(rator)
  return name is not None and any(library_names.get((wide, t)) == name
                                  for (t, _) in NUMBER_TOWER)

def isNumberConstant(t: Term) -> bool:
  """Whether ``t`` is a number literal of any type of the tower."""
  return isUInt(t) or _int_literal_value(t) is not None \
    or ratToStr(t) is not None or towerConstant(t) is not None

def towerConstant(t: Term) -> str | None:
  """A constant of type `Rat` or `Real` written with a narrower number, as
  that number would be written (#1487): `2` for `rat(+2)`, `rat(2)`, a
  whole `Rat` value, and `real(+2)`; `-2` for `rat(-2)`; `1/2` for
  `real(1/2)`. A mixing operator converts it back."""
  if (whole := _whole_rat_value(t)) is not None:
    return str(whole)
  match t:
    case Call(_, _, rator, [arg]) if _is_conversion(rator, 'Rat') \
        or _is_conversion(rator, 'Real'):
      if isUInt(arg):
        return str(uintToInt(arg))
      if (v := _int_literal_value(arg)) is not None:
        return str(v)
      if _is_conversion(rator, 'Real'):
        if (frac := ratFraction(arg)) is not None:
          return str(frac[0]) + '/' + str(frac[1])
        return towerConstant(arg)
  return None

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
    case Call(_, _, rator, args) if is_constr_term(rator, env):
      return all(is_literal(a, env) for a in args)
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
    
def constructor_conflict(term1: Term, term2: Term, env: Env) -> bool:
  if isUInt(term1) and isUInt(term2):
    return uintToInt(term1) != uintToInt(term2)
  if isinstance(term1, Numeral):
    term1 = uint_lit_step(term1)
  if isinstance(term2, Numeral):
    term2 = uint_lit_step(term2)
  match (term1, term2):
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

def mkSetLiteral(loc: Meta, elements: Sequence[Term]) -> Term:
  """The set literal `{x1, ..., xn}`: `insert(x1, ... insert(xn, ∅))`."""
  result: Term = Call(loc, None, Var(loc, None, 'empty_set'), [])
  for element in reversed(elements):
    result = Call(loc, None, Var(loc, None, 'insert'), [element, result])
  return result

SECOND_BAR_MESSAGE = ('inside braces, `|` belongs to set-builder notation and comes '
                      'once, after the first term, as in `{x ∈ A | x > 2}`; for a '
                      'union write `∪`, or put the `|` in parentheses')

def _generator(t: Term) -> tuple[str, Term] | None:
  """`x ∈ A`, with `x` a variable, as `(x, A)`."""
  match t:
    case Call(_, _, Var(_, _, '∈'), [Var(_, _, x), A]):
      return (x, A)
  return None

def mkSetBuilder(loc: Meta, head: Term, rest: Sequence[Term]) -> Term:
  """Set-builder notation (#1462): `{x ∈ A | P}` is `filter(A, fun x { P })`,
  `{e | x ∈ A}` is `image(A, fun x { e })`, and each earlier variable in
  `{e | x ∈ X, y ∈ Y}` adds a `union_of(X, fun x { ... })`."""
  def call(f: str, A: Term, x: str, body: Term) -> Term:
    return Call(loc, None, Var(loc, None, f), [A, Lambda(loc, None, [(x, None)], body)])
  if not rest:
    raise ParseError(loc, 'expected a condition or `x ∈ A` after `|`')
  member = _generator(head)
  if member and len(rest) == 1:
    return call('filter', member[1], member[0], rest[0])
  if member:
    raise ParseError(loc, 'expected one condition after `|` in '
                     + '`{x ∈ A | condition}`; join several with `and`')
  gens = [_generator(t) for t in rest]
  for (g, t) in zip(gens, rest):
    if g is None:
      raise ParseError(t.location, 'expected a variable and its set, as in '
                       + '`{2 * x | x ∈ A}`, not ' + str(t))
  (x, A) = cast(tuple[str, Term], gens[-1])
  result = call('image', A, x, head)
  for (x, A) in cast(list[tuple[str, Term]], reversed(gens[:-1])):
    result = call('union_of', A, x, result)
  return result

def setBuilderParts(t: Term) -> tuple[list[tuple[str, Term]], Term, bool] | None:
  """For a set that prints in set-builder notation (#1462), its variables
  with their sets, the condition or the term, and whether it is a filter:
  `filter(A, fun x { P })` is `{x ∈ A | P}`, and
  `union_of(X, fun x { image(Y, fun y { e }) })` is `{e | x ∈ X, y ∈ Y}`."""
  def bound(t: Term, name: str) -> tuple[tuple[str, Term], Term] | None:
    if _calls(t, name, 2):
      f = cast(Call, t).args[1]
      # A typed `fun x:T` stays a call, which keeps the type.
      if isinstance(f, Lambda) and len(f.vars) == 1 and f.vars[0][1] is None:
        return ((f.vars[0][0], cast(Call, t).args[0]), f.body)
    return None
  if (b := bound(t, 'filter')):
    return ([b[0]], b[1], True)
  gens = []
  while (b := bound(t, 'union_of')):
    gens.append(b[0])
    t = b[1]
  # `{x ∈ B | x ∈ A}` would be a filter, so a set of `x ∈ B` stays a call.
  if (b := bound(t, 'image')) and not (_calls(b[1], '∈', 2)
                                       and isinstance(cast(Call, b[1]).args[0], VarRef)):
    return (gens + [b[0]], b[1], False)
  return None

def _names(node: object, name: str) -> bool:
  return _is_named(node, name) or (isinstance(node, Var) and node.name == name)

def _calls(t: Term, name: str, arity: int) -> bool:
  if not (isinstance(t, Call) and len(t.args) == arity):
    return False
  return _names(t.rator.subject if isinstance(t.rator, TermInst) else t.rator, name)

def setLiteralElements(t: Term) -> list[Term] | None:
  """The elements of the set literal `t`, or None if `t` isn't one. The
  empty set isn't: it prints as itself."""
  elements = []
  while _calls(t, 'insert', 2):
    assert isinstance(t, Call)
    elements.append(t.args[0])
    t = t.args[1]
  return elements if elements and _calls(t, 'empty_set', 0) else None

# The escapes of character and string literals: `\n` is a newline.
_UNESCAPE = {'\\': '\\', "'": "'", '"': '"', 'n': '\n', 't': '\t'}

def _unescape(text: str) -> list[str]:
  """The characters of the body of a character or string literal."""
  chars = []
  i = 0
  while i < len(text):
    if text[i] == '\\':
      i += 1
      chars.append(_UNESCAPE[text[i]])
    else:
      chars.append(text[i])
    i += 1
  return chars

def _mkChar(loc: Meta, c: str) -> Term:
  return Call(loc, None, Var(loc, None, 'char'), [mkNumeral(loc, ord(c))])

def mkCharLiteral(loc: Meta, text: str) -> Term:
  """The character literal `'a'`: `char(97)`."""
  return _mkChar(loc, _unescape(text[1:-1])[0])

def mkStringLiteral(loc: Meta, text: str) -> Term:
  """The string literal `"ab"`: the list `['a', 'b']`. The empty string
  `""` is `@[]<Char>`, so its type is known where `[]` needs one."""
  chars = _unescape(text[1:-1])
  if not chars:
    return TermInst(loc, None, mkEmpty(loc), [cast(Type, Var(loc, None, 'Char'))], False)
  return listToNodeList(loc, [_mkChar(loc, c) for c in chars])

def isEmptyString(t: TermInst) -> bool:
  """Is `t` the empty string `""`, that is, `@[]<Char>`?"""
  return _names(t.subject, 'empty') and len(t.type_args) == 1 \
    and _names(t.type_args[0], 'Char')

def charLiteralBody(t: Term, quote: str) -> str | None:
  """How the character `t` is written inside the quotes `quote`, or None
  if `t` isn't `char(n)` for the code point `n` of a printable character."""
  if not (_calls(t, 'char', 1) and isinstance(t, Call) and isUInt(t.args[0])):
    return None
  n = uintToInt(t.args[0])
  c = chr(n) if n < 0x110000 else ''
  if c in ('\\', quote):
    return '\\' + c
  elif c == '\n':
    return '\\n'
  elif c == '\t':
    return '\\t'
  return c if c.isprintable() and c else None

def stringLiteralBody(elements: Sequence[Term]) -> str | None:
  """The text between the quotes of the string literal for a non-empty
  list of characters, or None if `elements` isn't one."""
  body = ''
  for element in elements:
    c = charLiteralBody(element, '"')
    if c is None:
      return None
    body += c
  return body or None

