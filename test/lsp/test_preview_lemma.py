"""Tests for ``lsp.query.preview_lemma_at``: the step
``insert_lemma_at`` would make at a hole, checked before it's made."""

from __future__ import annotations

import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT))

from lsp import query  # noqa: E402

PRELUDE = ("UInt", "List")

TRANS = """\
theorem t: all a:UInt, b:UInt, c:UInt. if a ≤ b and b ≤ c then a ≤ c
proof
  arbitrary a:UInt, b:UInt, c:UInt
  assume prem
  ?
end
"""

APPEND3 = """\
theorem t: all U:type, xs:List<U>, ys:List<U>, zs:List<U>.
  length(xs ++ ys ++ zs) = length(xs) + length(ys) + length(zs)
proof
  arbitrary U:type, xs:List<U>, ys:List<U>, zs:List<U>
  ?
end
"""


def _hole(content: str) -> query.Position:
    (pos,) = [
        query.Position(n, line.index("?") + 1)
        for n, line in enumerate(content.splitlines(), start=1)
        if "?" in line
    ]
    return pos


def _preview(tmp_path, content: str, name: str) -> query.LemmaPreview:
    preview = query.preview_lemma_at(
        str(tmp_path / "t.pf"), content, _hole(content), name, prelude=PRELUDE
    )
    assert preview is not None
    return preview


def test_apply_leaves_the_premise(tmp_path):
    p = _preview(tmp_path, TRANS, "uint_less_implies_less_equal")
    assert p.outcome == "ok"
    assert p.edit.new_text == "apply uint_less_implies_less_equal[a, c] to ?"
    assert [str(g) for g in p.goals] == ["a < c"]


def test_replace_leaves_a_hole_for_the_rest(tmp_path):
    p = _preview(tmp_path, APPEND3, "length_append")
    assert p.outcome == "ok"
    assert p.edit.new_text == "replace length_append\n  ?"
    assert [str(g) for g in p.goals] == [
        "length(xs) + length(ys ++ zs) = length(xs) + length(ys) + length(zs)"
    ]


def test_a_lemma_that_does_not_apply_is_an_error(tmp_path):
    p = _preview(tmp_path, TRANS, "length_append")
    assert p.outcome == "error" and p.message


def test_a_hole_the_check_never_reaches(tmp_path):
    broken = "theorem t: all n:UInt. n ≤ n + undefined_name\nproof\n  arbitrary n:UInt\n  ?\nend\n"
    p = _preview(tmp_path, broken, "uint_less_equal_refl")
    assert p.outcome == "error"
    assert p.message is not None and p.message.startswith("the check stops before this hole")


def test_other_holes_are_not_the_steps(tmp_path):
    two = APPEND3.replace("  ?\n", "  have h: true by ?\n  ?\n")
    pos = query.Position(6, 3)
    p = query.preview_lemma_at(str(tmp_path / "t.pf"), two, pos, "length_append", prelude=PRELUDE)
    assert p is not None and p.outcome == "ok"
    assert len(p.goals) == 1


def test_off_a_hole_or_unknown_name(tmp_path):
    path = str(tmp_path / "t.pf")
    assert query.preview_lemma_at(path, TRANS, query.Position(1, 1), "x", prelude=PRELUDE) is None
    assert query.preview_lemma_at(path, TRANS, _hole(TRANS), "no_such_lemma", prelude=PRELUDE) is None


def test_a_transitivity_lemma_takes_its_middle_term_from_the_givens(tmp_path):
    # `uint_less_trans`'s conclusion `x < z` leaves `y` open; the given
    # `a < b and b < c` supplies it.
    less = TRANS.replace("≤", "<")
    path = str(tmp_path / "t.pf")
    pos = _hole(less)
    tier = {m.name: m.unify_tier for m in query.available_lemmas_at(path, less, pos, prelude=PRELUDE)}
    assert tier["uint_less_trans"] == "premises_remain"
    p = _preview(tmp_path, less, "uint_less_trans")
    assert p.outcome == "ok"
    assert p.edit.new_text == "apply uint_less_trans[a, b, c] to ?, ?"
    assert [str(g) for g in p.goals] == ["a < b", "b < c"]


NESTED = """\
theorem t: all a:UInt, b:UInt, c:UInt, d:UInt. if a < b and b < c and c < d then a < d
proof
  arbitrary a:UInt, b:UInt, c:UInt, d:UInt
  assume H1: ((a < b) and (b < c) and (c < d))
  apply uint_less_trans[a, b, d] to ?, ?
end
"""


def test_a_step_inside_an_apply_is_braced(tmp_path):
    # Unbraced, `to conclude a < b by H1, ?` reads as `by (H1, ?)`.
    path = str(tmp_path / "t.pf")
    line = NESTED.splitlines()[4]
    first, second = (
        query.Position(5, i + 1) for i, ch in enumerate(line) if ch == "?"
    )
    fill = query.fill_from_given_at(path, NESTED, first, "H1", prelude=PRELUDE)
    assert fill is not None and fill.new_text == "{ conclude a < b by H1 }"
    p = query.preview_lemma_at(path, NESTED, second, "uint_less_trans", prelude=PRELUDE)
    assert p is not None and p.outcome == "ok"
    assert p.edit.new_text == "{ apply uint_less_trans[b, c, d] to ?, ? }"
    assert [str(g) for g in p.goals] == ["b < c", "c < d"]


SLOTS = """\
theorem t: all P:bool, Q:bool. if P and Q then Q and P
proof
  arbitrary P:bool, Q:bool
  assume H1: P and Q
  ?, ?
end
"""


def test_a_step_in_the_first_slot_of_a_pair_checks(tmp_path):
    # `(conclude Q by H1), ?` doesn't parse: a proof can't start with `(`.
    path = str(tmp_path / "t.pf")
    fill = query.fill_from_given_at(path, SLOTS, query.Position(5, 3), "H1", prelude=PRELUDE)
    assert fill is not None and fill.new_text == "{ conclude Q by H1 }"
    lines = SLOTS.splitlines()
    lines[4] = "  " + fill.new_text + lines[4][3:]
    errors = [d.message for d in query.check(path, "\n".join(lines), prelude=PRELUDE)
              if not d.message.startswith("incomplete proof")]
    assert errors == []


CASE_BLOCK = """\
theorem t: all U:type. all xs:List<U>, ys:List<U>. length(xs ++ ys) = length(xs) + length(ys)
proof
  arbitrary U:type
  induction List<U>
  case [] { ? }
  case node(t1, l2) assume IH1 { ? }
end
"""


def test_a_step_filling_a_block_alone_is_not_braced(tmp_path):
    # `case [] { ? }`: the ? is the whole block, so no extra braces.
    path = str(tmp_path / "t.pf")
    pos = query.Position(5, CASE_BLOCK.splitlines()[4].index("?") + 1)
    edit = query.refine_at(path, CASE_BLOCK, pos, prelude=PRELUDE)
    assert edit is not None and edit.new_text == "arbitrary ys:List<U>\n  ?"


def test_insert_lemma_matches_the_ranking_tier(tmp_path):
    # The ranking classifies with the type-checked formula; so must the step.
    path = str(tmp_path / "t.pf")
    pos = _hole(APPEND3)
    tier = {m.name: m.unify_tier for m in query.available_lemmas_at(path, APPEND3, pos, prelude=PRELUDE)}
    assert tier["length_append"] == "rewrite_subterm"
    edit = query.insert_lemma_at(path, APPEND3, pos, "length_append", prelude=PRELUDE)
    assert edit is not None and edit.new_text == "replace length_append"


AUTO = """\
union N { z  s(N) }
recursive dbl(N) -> N {
  dbl(z) = z
  dbl(s(n)) = s(s(dbl(n)))
}
postulate fun R : fn N, N -> bool
postulate dbl_z: dbl(z) = z
auto dbl_z
theorem t: R(z, z)
proof
  ?
end
"""


def test_preview_returns_the_warnings_about_the_step(capsys) -> None:
    """`replace` with an auto rule whose left-hand side is not in the goal
    as written draws a warning, which making the step would leave in the
    file: the preview says so, and prints nothing (#1242)."""
    preview = query.preview_lemma_at("t.pf", AUTO, _hole(AUTO), "dbl_z", prelude=())
    assert preview is not None and preview.outcome == "ok"
    assert preview.edit.new_text.startswith("replace dbl_z")
    [warning] = preview.warnings
    assert "`dbl_z` is handled automatically by an auto rule" in warning
    assert capsys.readouterr().out == ""
