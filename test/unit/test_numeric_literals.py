"""Unit tests for numeric-literal builders (issues #1021, #1025).

Covers the compact binary builder ``intToUInt`` (correctness and its
O(log n) depth), the unary chain that ``intToNat`` builds, and the
``check_nat_literal_size`` guard that turns an
oversized ``Nat`` literal into a clean located ``ParseError`` instead of
a mid-check recursion crash.
"""

from __future__ import annotations

import pytest
from lark.tree import Meta

import abstract_syntax as ast
from error import ParseError
from flags import MAX_NAT_LITERAL


def _uint_depth(term: object) -> int:
    """Nesting depth of a UInt constructor stack (bzero/inc_dub/dub_inc)."""
    depth = 0
    while isinstance(term, ast.Call):
        term = term.args[0]
        depth += 1
    return depth


@pytest.mark.parametrize(
    "n", [0, 1, 2, 3, 4, 5, 17, 255, 256, 1000, 1024, 4000, 10**6, 10**9]
)
def test_int_to_uint_round_trips(n: int, uint_names: tuple[str, str, str]) -> None:
    term = ast.intToUInt(Meta(), n, *uint_names)
    assert ast.uintToInt(term) == n


def test_int_to_uint_is_logarithmic_depth(uint_names: tuple[str, str, str]) -> None:
    # A unary builder would be depth == value; the binary builder is
    # O(log n), so a billion must nest well under a hundred deep.
    assert _uint_depth(ast.intToUInt(Meta(), 10**9, *uint_names)) < 64


def test_check_nat_literal_size_accepts_up_to_max() -> None:
    ast.check_nat_literal_size(Meta(), MAX_NAT_LITERAL)
    ast.check_nat_literal_size(Meta(), 0)


@pytest.mark.parametrize("n", [MAX_NAT_LITERAL + 1, 100000])
def test_check_nat_literal_size_rejects_oversized(n: int) -> None:
    with pytest.raises(ParseError, match="too large"):
        ast.check_nat_literal_size(Meta(), n)


def test_uint_literal_has_no_size_limit() -> None:
    assert ast.uintToInt(ast.mkNumeral(Meta(), 10**9)) == 10**9


def test_nat_literal_is_its_suc_chain() -> None:
    three = ast.intToNat(Meta(), 3)
    assert str(three) == 'suc(suc(suc(zero)))'
    assert ast.natToInt(three) == 3
    assert ast.intToNat(Meta(), 0) == ast.mkZero(Meta())
