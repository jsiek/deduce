"""Render checked proofs as two-column proofs (`deduce.py --two-column`).

Each theorem becomes a Given / Prove header and a Statement | Reason
table (#1194). A `have label: P by reason`, or a row `N. P by reason`
of a two-column proof, is one row. A reason that begins with steps of
its own is a sub-proof: its steps are rows of a nested table, indented
under the row.

The header comes from the proof's `Given:` and `Prove:` when it has
them, otherwise from the theorem: Given is the premise of its `if`, and
Prove is the conclusion.
"""
from dataclasses import dataclass, field
from html import escape
from typing import Optional, Sequence

from abstract_syntax import (
    All, AllIntro, IfThen, ImpIntro, PAnnot, PLet, PRecall, Proof,
    Statement, Term, Theorem, base_name, is_row_label, row_number,
)


@dataclass
class Row:
  number: str
  statement: str
  reason: str
  steps: Optional['Table'] = None


@dataclass
class Table:
  given: list[str] = field(default_factory=list)
  prove: Optional[str] = None
  rows: list[Row] = field(default_factory=list)


def _one_line(x: object) -> str:
  return ' '.join(str(x).split())


def _table(proof: Optional[Proof]) -> tuple[Table, Optional[Proof]]:
  """The table for the steps at the front of ``proof``, and the proof
  that remains after them."""
  table = Table()
  while proof is not None:
    match proof:
      case ImpIntro(label=label, premise=premise, body=body):
        table.rows.append(Row('', 'assume ' + base_name(label)
                              + (': ' + _one_line(premise) if premise else ''), ''))
        proof = body
      case PLet(because=PRecall(facts=facts, header=True)):
        table.given = [_one_line(f) for f in facts]
        proof = proof.body
      case PAnnot(claim=claim, body=body) if table.prove is None and not table.rows:
        table.prove = _one_line(claim)
        proof = body
      case PLet(label=label, proved=frm, because=because):
        steps, rest = _table(because)
        number = (row_number(label) + '.') if is_row_label(label) else base_name(label) + ':'
        reason = 'the steps below' if rest is None else _one_line(rest)
        table.rows.append(Row(number, _one_line(frm), reason,
                              steps if steps.rows else None))
        proof = None if proof.concludes() else proof.body
      case _:
        break
  return table, proof


def theorem_table(thm: Theorem) -> Table:
  """The `arbitrary` and `assume` steps at the top of the proof belong
  to the header: each `assume` takes one premise of the goal into Given."""
  proof: Optional[Proof] = thm.proof
  goal: Term = thm.what
  given = []
  while isinstance(proof, (AllIntro, ImpIntro)):
    while isinstance(goal, All):
      goal = goal.body
    if isinstance(proof, ImpIntro) and isinstance(goal, IfThen):
      given.append(_one_line(goal.premise))
      goal = goal.conclusion
    proof = proof.body
  while isinstance(goal, All):
    goal = goal.body
  table, rest = _table(proof)
  if not table.given:
    table.given = given
  if table.prove is None:
    table.prove = _one_line(goal)
  if isinstance(rest, PAnnot):
    table.rows.append(Row('', _one_line(rest.claim), _one_line(rest.body)))
  elif rest is not None:
    table.rows.append(Row('', table.prove, _one_line(rest)))
  return table


def _flat_rows(table: Table, depth: int) -> list[tuple[int, Row]]:
  out = []
  for row in table.rows:
    out.append((depth, row))
    if row.steps is not None:
      out += _flat_rows(row.steps, depth + 1)
  return out


def _header(table: Table) -> list[str]:
  lines = []
  if table.given:
    lines.append('Given: ' + ', '.join(table.given))
  if table.prove is not None:
    lines.append('Prove: ' + table.prove)
  return lines


MAX_WIDTH = 56

def render_text(name: str, table: Table) -> str:
  rows = _flat_rows(table, 0)
  cells = [('  ' * d + (r.number + ' ' if r.number else '') + r.statement,
            r.reason) for (d, r) in rows]
  # A statement wider than MAX_WIDTH gets a line of its own.
  width = max([len('Statement')] + [len(s) for (s, _) in cells if len(s) <= MAX_WIDTH])
  lines = ['Theorem ' + name] + ['  ' + h for h in _header(table)]
  lines += ['', '  ' + 'Statement'.ljust(width) + ' | Reason',
            '  ' + '-' * width + '-+-' + '-' * len('Reason')]
  for (s, r) in cells:
    if len(s) > width:
      lines += ['  ' + s]
      s = ''
    lines += [('  ' + s.ljust(width) + ' | ' + r).rstrip()]
  return '\n'.join(lines) + '\n'


def render_html(name: str, table: Table) -> str:
  rows = ''.join(
    '<tr><td style="padding-left:' + str(1.5 * d) + 'em">'
    + escape((r.number + ' ' if r.number else '') + r.statement)
    + '</td><td>' + escape(r.reason) + '</td></tr>\n'
    for (d, r) in _flat_rows(table, 0))
  header = ''.join('<p>' + escape(h) + '</p>\n' for h in _header(table))
  return ('<div class="two-column-proof">\n<h4>Theorem ' + escape(name)
          + '</h4>\n' + header
          + '<table>\n<tr><th>Statement</th><th>Reason</th></tr>\n'
          + rows + '</table>\n</div>\n')


def render(ast: Sequence[Statement], html: bool = False) -> str:
  """The two-column proof of every theorem in ``ast``."""
  render_one = render_html if html else render_text
  return '\n'.join(render_one(base_name(s.name), theorem_table(s))
                   for s in ast if isinstance(s, Theorem))
