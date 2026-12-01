"""The one-line form of a proof, `str(proof)`, parses back to the same
proof (#1402): a `by` block of several steps keeps its braces, and
`assume` does not put braces around its body."""
from pathlib import Path

import pytest

import rec_desc_parser
from abstract_syntax import Proof, Theorem


def _parse_proof(proof: str) -> Proof:
    rec_desc_parser.set_deduce_directory(str(Path.cwd()))
    rec_desc_parser.set_filename("<proof-str-test>")
    rec_desc_parser.init_parser()
    ast = rec_desc_parser.parse(
        "module Test\n"
        "theorem t: all P:bool, Q:bool. if P or Q then Q or P\n"
        f"proof\n{proof}\nend\n")
    return next(stmt for stmt in ast if isinstance(stmt, Theorem)).proof


@pytest.mark.parametrize("proof, printed", [
    ("arbitrary P:bool, Q:bool\n"
     "assume pq\n"
     "have qp_of_p: if P then Q or P by { assume p  p }\n"
     "cases pq\n"
     "case p { apply qp_of_p to p }\n"
     "case q { q }",
     "arbitrary P : bool, Q : bool assume pq "
     "have qp_of_p: if P then Q or P by { assume p p } "
     "cases pq case p { apply qp_of_p to p } case q { q }"),
    ("conclude if P then P by { assume p  p }",
     "conclude if P then P by { assume p p }"),
    ("apply { assume p  p } to ?",
     "apply { assume p p } to ?"),
])
def test_printed_proof_reparses(proof: str, printed: str) -> None:
    first = str(_parse_proof(proof))
    assert first == printed
    assert str(_parse_proof(first)) == first
