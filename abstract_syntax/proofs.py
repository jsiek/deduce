"""Concrete ``Proof`` AST nodes — every syntactic form usable in a proof.

Scope: dataclass nodes for every tactic and proof-term constructor parsed
out of a ``proof: ... end`` block. Examples: ``PVar``, ``PLet``, ``PRecall``,
``ModusPonens``, ``ImpIntro``, ``AllIntro``/``AllElim``, ``SomeIntro``/
``SomeElim``, ``PTuple``/``PAndElim``, ``Induction``/``RuleInduction``/
``RuleInversion``, ``SwitchProof``, ``EvaluateGoal``/``EvaluateFact``,
``SimplifyGoal``/``SimplifyFact``, ``ApplyDefsGoal``/``ApplyDefsFact``,
``RewriteGoal``/``RewriteFact``, ``PReflexive``/``PSymmetric``/
``PTransitive``, ``PInjective``/``PExtensionality``, ``PHole``/``PSorry``/
``PHelpUse``, ``Suffices``, ``Cases``.

Also houses the small AST helpers that exist only to support proof
structure: ``IndCase``, ``RuleInductionCase``, ``SwitchProofCase``, and
``extract_tuple``.

Goes here:
  * a new proof / tactic syntactic form (a new ``Proof`` subclass)
  * an auxiliary AST node that appears only inside a proof

Does NOT go here:
  * proof-checking logic — that lives in ``proof_checker`` / ``checker_*``
  * term/formula nodes (``terms``) or declarations (``declarations``)
"""

from __future__ import annotations

from contextlib import contextmanager
from typing import TYPE_CHECKING

from .core import *
from .terms import *

if TYPE_CHECKING:
    from .concepts import WhereClause
    from .declarations import find_private_lemma_definers, overwrite

################ Proofs ######################################
  
@dataclass
class PVar(Proof):
  name: str
  # For a theorem name that a where clause overloads: every candidate
  # label (``name`` is the first). The checker picks among them.
  overloads: List[str] = field(default_factory=list, kw_only=True)
  # The models in scope here, recorded by uniquify: a where theorem used
  # without its types is instantiated at the types they allow.
  models: List[str] = field(default_factory=list, kw_only=True)

  def __eq__(self, other: object) -> bool:
    if not isinstance(other, PVar):
      return False
    return self.name == other.name

  def pretty_print(self, indent: int, afterNewline: bool = False) -> str:
      return str(self)
  
  def __str__(self) -> str:
      return row_number(self.name) if is_row_label(self.name) else name2str(self.name)

  def uniquify(self, env: UniquifyEnv, ctx: UniquifyContext) -> PVar:
    if self.name not in env.keys() and is_row_label(self.name):
      user_error(self.location, "there is no row " + row_number(self.name) + " before this point")
    if self.name not in env.keys():
      hits = find_private_lemma_definers(self.name)
      if hits:
        def fmt_hit(h: tuple[str, str | None, int | None]) -> str:
          module, filename, line = h
          if filename is not None and line is not None:
            return "module " + module + " (" + filename + ":" + str(line) + ")"
          return "module " + module
        where = ', '.join(fmt_hit(h) for h in hits)
        msg = ("'" + self.name + "' is declared as a `lemma` in "
               + where + "; lemmas are module-private and not accessible"
               + " from other modules. To make it accessible here, change"
               + " `lemma` to `theorem` there.")
        user_error(self.location, msg)
      hint = did_you_mean_hint(self.name, env.keys())
      env_str = ('\n' + ', '.join(env.keys())) if get_verbose() else ''
      user_error(self.location,
                 "undefined proof variable " + self.name + hint + env_str)
    if not isinstance(env[self.name], list):
      user_error(self.location, "proof variable not bound to list " + self.name)
    candidates = env[self.name]
    overloads = candidates \
        if self.name in env.get(OVERLOADED_PROOFS_KEY, ()) else []
    return PVar(self.location, candidates[0], overloads=list(overloads),
                models=env.get(MODELS_KEY, []))
    
@dataclass
class PLet(Proof):
  doc_entry = 'have'
  label: str
  proved: Formula
  because: Proof
  body: Proof

  def _proved_str(self) -> str:
      proved = str(self.proved)
      return '(' + proved + ')' if isinstance(self.proved, TLet) else proved

  def _head(self) -> str:
      if is_row_label(self.label):
        return row_number(self.label) + '. ' + self._proved_str()
      return 'have ' + name2str(self.label) + ': ' + self._proved_str()

  def concludes(self) -> bool:
      """Whether this is the last row of a two-column proof, which
      concludes with itself."""
      return is_row_label(self.label) and self.body == PVar(self.location, self.label)

  def _rest(self) -> Optional[Proof]:
      return None if self.concludes() else self.body

  def _given(self) -> Optional[str]:
      """The `Given:` header of a two-column proof, if this is one."""
      if isinstance(self.because, PRecall) and self.because.header:
        return 'Given: ' + ', '.join(str(f) for f in self.because.facts)
      return None

  def pretty_print(self, indent: int, afterNewline: bool = False) -> str:
      given = self._given()
      if given is not None:
        return indent*' ' + given + '\n' + self.body.pretty_print(indent)
      return indent*' ' + self._head() + ' by {\n' \
          + self.because.pretty_print(indent+2) + '\n' \
          + indent*' ' + '}\n' \
          + maybe_pretty_print(self._rest(), indent)

  def __str__(self) -> str:
      given = self._given()
      if given is not None:
        return given + ' ' + str(self.body)
      rest = self._rest()
      return self._head() + ' by ' + _proof_arg_inline_str(self.because) \
        + (' ' + str(rest) if rest else '')

  def uniquify(self, env: UniquifyEnv, ctx: UniquifyContext) -> PLet:
    new_proved = self.proved.uniquify(env, ctx)
    with row_errors(self.label):
      new_because = self.because.uniquify(env, ctx)
    body_env = {x:y for (x,y) in env.items()}
    new_label = generate_name(self.label, ctx)
    overwrite(body_env, self.label, new_label, self.location)
    new_body = self.body.uniquify(body_env, ctx)
    return PLet(self.location, new_label, new_proved, new_because, new_body)

################ Two-column proofs (#1194) ###################

def is_row_label(label: str) -> bool:
  """Whether a `have` label is the number of a row of a two-column
  proof: `2`, or `2_1` for row 2.1."""
  return all(part.isdigit() for part in base_name(label).split('_'))

def row_number(label: str) -> str:
  """How the row with this label is written: `2.1` for label `2_1`."""
  return base_name(label).replace('_', '.')

@contextmanager
def row_errors(label: str) -> Iterator[None]:
  """Begin an error in the reason of row N with "row N: "."""
  try:
    yield
  except UserError as e:
    # An error in row 2.1 already says "row 2.1: ", inside row 2.
    if not is_row_label(label) \
       or e.message_body.startswith('row ' + row_number(label) + '.'):
      raise
    user_error(e.location, 'row ' + row_number(label) + ': ' + e.message_body)

def mkTwoColumn(given: Optional[Tuple[Meta, List[Formula]]],
                prove: Optional[Tuple[Meta, Formula]],
                rows: List[Tuple[Meta, str, Formula, Proof]]) -> Proof:
  """Desugar a two-column proof into `have`s:

    Given: G1, ..., Gn      have _: G1 and ... and Gn by recall G1, ..., Gn
    Prove: Q                conclude Q by {
    1. P1 by r1               have 1: P1 by r1
    ...                       ...
    k. Pk by rk               have k: Pk by rk
                              k }
  """
  last_loc, last, _, _ = rows[-1]
  proof: Proof = PVar(last_loc, last)
  for (loc, label, stmt, reason) in reversed(rows):
    proof = PLet(loc, label, stmt, reason, proof)
  if prove is not None:
    proof = PAnnot(prove[0], prove[1], proof, header=True)
  if given is not None:
    loc, facts = given
    stmt = facts[0] if len(facts) == 1 else And(loc, None, facts)
    proof = PLet(loc, '_', stmt, PRecall(loc, facts, header=True), proof)
  return proof

@contextmanager
def goal_errors(claim: str, goal: Formula) -> Iterator[None]:
  """Report that ``claim``, the `Prove:` or the last row of a two-column
  proof, does not imply the goal, in place of the details of why."""
  try:
    yield
  except UserError as e:
    user_error(e.location, claim + '\ndoes not imply the goal\n\t' + str(goal))

@dataclass
class PTLetNew(Proof):
  doc_entry = 'define-proof'
  var: str
  rhs : Term
  body: Proof

  def pretty_print(self, indent: int) -> str:
      return indent*' ' + 'define ' + name2str(self.var) + ' = ' + str(self.rhs) + '\n' \
          + self.body.pretty_print(indent)
  
  def __str__(self) -> str:
      return 'define ' + name2str(self.var) + ' = ' + str(self.rhs) + '\n' \
         + str(self.body)

  def uniquify(self, env: UniquifyEnv, ctx: UniquifyContext) -> PTLetNew:
    new_rhs = self.rhs.uniquify(env, ctx)
    body_env = {x:y for (x,y) in env.items()}
    new_var = generate_name(self.var, ctx)
    overwrite(body_env, self.var, new_var, self.location)
    new_body = self.body.uniquify(body_env, ctx)
    return PTLetNew(self.location, new_var, new_rhs, new_body)


@dataclass
class PRecall(Proof):
  doc_entry = 'recall'
  facts: List[Formula]
  # The `Given:` of a two-column proof.
  header: bool = field(default=False, kw_only=True)

  def __str__(self) -> str:
      return 'recall ' + ', '.join([str(f) for f in self.facts])


@dataclass
class PAnnot(Proof):
  doc_entry = 'conclude'
  claim: Formula
  body: Proof
  # The `Prove:` of a two-column proof.
  header: bool = field(default=False, kw_only=True)

  def pretty_print(self, indent: int) -> str:
      if self.header:
        return indent*' ' + 'Prove: ' + str(self.claim) + '\n' \
          + self.body.pretty_print(indent)
      return indent*' ' + 'conclude ' + str(self.claim) + ' by {\n' \
          + self.body.pretty_print(indent+2) + '\n' \
          + indent*' ' + '}\n'

  def __str__(self) -> str:
      if self.header:
        return 'Prove: ' + str(self.claim) + ' ' + str(self.body)
      return 'conclude ' + str(self.claim) + ' by ' + _proof_arg_inline_str(self.body)

@dataclass
class Suffices(Proof):
  doc_entry = 'suffices'
  claim: Formula
  reason: Proof
  body: Proof

  def pretty_print(self, indent: int) -> str:
      return indent*' ' + 'suffices ' + str(self.claim) + '  by {\n' \
          + self.reason.pretty_print(indent+2) + '\n' \
          + indent*' ' + '}\n' \
          + maybe_pretty_print(self.body, indent)

  def __str__(self) -> str:
    return 'suffices ' + str(self.claim) + '  by ' + _proof_arg_inline_str(self.reason) + '\n' + maybe_str(self.body)

@dataclass
class Cases(Proof):
  doc_entry = 'cases'
  subject: Proof
  cases: List[Tuple[str,Optional[Formula],Proof]]

  def _case_header(self, label: str, frm: Optional[Formula]) -> str:
    label_str = name2str(label)
    if frm is None:
      return 'case ' + label_str
    return 'case ' + label_str + ': ' + str(frm)

  def pretty_print(self, indent: int) -> str:
      lines = [indent*' ' + 'cases ' + self.subject.pretty_print(indent).strip()]
      for (label, frm, body) in self.cases:
          lines.append(
            indent*' ' + self._case_header(label, frm) + ' {\n'
            + body.pretty_print(indent+2) + '\n'
            + indent*' ' + '}'
          )
      return '\n'.join(lines) + '\n'

  def __str__(self) -> str:
      parts = ['cases ' + str(self.subject)]
      for (label, frm, body) in self.cases:
          parts.append(self._case_header(label, frm) + ' { ' + str(body) + ' }')
      return ' '.join(parts)

  def uniquify(self, env: UniquifyEnv, ctx: UniquifyContext) -> Cases:
    new_subject = self.subject.uniquify(env, ctx)
    new_cases = []
    for (label, formula, proof) in self.cases:
      body_env = {x:y for (x,y) in env.items()}
      new_formula = formula.uniquify(env, ctx) if formula else None
      new_label = generate_name(label, ctx)
      overwrite(body_env, label, new_label, self.location)
      new_proof = proof.uniquify(body_env, ctx)
      new_cases.append((new_label, new_formula, new_proof))
    return Cases(self.location, new_subject, new_cases)
      
@dataclass
class ModusPonens(Proof):
  doc_entry = 'apply-to'
  implication: Proof
  arg: Proof
  # Written `contradict p, q`, which checks as `apply (p, q) to (p, q)`.
  contradict: bool = False

  def pretty_print(self, indent: int) -> str:
      if self.contradict:
        return indent*' ' + 'contradict ' + _proof_arg_str(self.arg, indent)
      return indent*' ' + 'apply ' \
          + _proof_arg_str(self.implication, indent) \
          + ' to ' + _proof_arg_str(self.arg, indent)

  def __str__(self) -> str:
      if self.contradict:
        return 'contradict ' + _proof_arg_inline_str(self.arg)
      return 'apply ' + _proof_arg_inline_str(self.implication) \
        + ' to ' + _proof_arg_inline_str(self.arg)

def _proof_arg_str(proof: Proof, indent: int) -> str:
  if _proof_arg_needs_block(proof):
    body = proof.pretty_print(indent + 2).rstrip()
    return '{\n' + body + '\n' + indent*' ' + '}'
  return str(proof)

def _proof_arg_inline_str(proof: Proof) -> str:
  """One-line form of ``_proof_arg_str``: braces around a proof of more
  than one step, so that ``by { assume p  p }`` prints back as itself."""
  if _proof_arg_needs_block(proof):
    return '{ ' + str(proof) + ' }'
  return str(proof)

def _proof_arg_needs_block(proof: Proof) -> bool:
  from .concepts import PModel
  return isinstance(proof, (
    AllIntro,
    ImpIntro,
    SomeIntro,
    SomeElim,
    PLet,
    PTLetNew,
    PModel,
    PAnnot,
    Suffices,
    Cases,
    PInjective,
    PExtensionality,
    Induction,
    RuleInduction,
    RuleInversion,
    SwitchProof,
    ApplyDefsGoal,
    RewriteGoal,
  ))

@dataclass
class ImpIntro(Proof):
  doc_entry = 'assume'
  label: str
  premise: Optional[Formula]
  body: Proof

  def pretty_print(self, indent: int) -> str:
    return indent*' ' + 'assume ' + name2str(self.label) + \
      (': ' + str(self.premise) if self.premise else '') + '\n'\
      + maybe_pretty_print(self.body, indent)
  
  def __str__(self) -> str:
    return 'assume ' + name2str(self.label) + \
      (': ' + str(self.premise) if self.premise else '') + \
      (' ' + str(self.body) if self.body else '')

  def uniquify(self, env: UniquifyEnv, ctx: UniquifyContext) -> ImpIntro:
    new_premise = self.premise.uniquify(env, ctx) if self.premise else None
    body_env = copy_dict(env)
    new_label = generate_name(self.label, ctx)
    overwrite(body_env, self.label, new_label, self.location)
    new_body = self.body.uniquify(body_env, ctx)
    return ImpIntro(self.location, new_label, new_premise, new_body)

@dataclass
class ImpIntroAnd(Proof):
  """`assume l1: F1, ..., ln: Fn` for a goal `if F1 and ... and Fn then C`,
  where the goal's premise may still fold `definitions`. Generated for
  the cases of an induction theorem; it has no syntax."""
  doc_entry = 'assume'
  assumptions: List[Tuple[str, Formula]]
  definitions: List[Term]
  body: Proof

  def __str__(self) -> str:
    return 'assume ' + ', '.join(name2str(x) + ': ' + str(f)
                                 for (x, f) in self.assumptions) \
        + ' ' + str(self.body)

@dataclass
class AllIntro(Proof):
  doc_entry = 'arbitrary'
  var: Tuple[str,Type]
  # Position (s, e), where
  #  e : The number of vars in the all intro list
  #  s : The variable's index in the list, starting from the last var
  pos: Tuple[int, int]
  body: Proof
  # On the last variable of the list: the where clause, which binds the
  # members of its concepts in ``body`` (as F^G's ``Λt where ...``).
  where: Optional[WhereClause] = field(default=None, kw_only=True)

  def arbitrary_str(self) -> str:
    s, e = self.pos
    x, t = self.var
    res = ''
    if s + 1 == e:
      res += 'arbitrary '
    res += f"{name2str(x)} : {str(t)}"
    if self.where is not None:
      res += ' ' + str(self.where)
    if s != 0:
      res += ","
    return res

  def pretty_print(self, indent: int) -> str:
      return indent*' ' + self.arbitrary_str() + '\n' \
          + maybe_pretty_print(self.body, indent)
  
  def __str__(self) -> str:
    return self.arbitrary_str() + ' ' + maybe_str(self.body)

  def uniquify(self, env: UniquifyEnv, ctx: UniquifyContext) -> AllIntro:
    body_env = copy_dict(env)
    x, ty = self.var
    new_t = ty.uniquify(body_env, ctx)
    new_x = generate_name(x, ctx)
    overwrite(body_env, x, new_x, self.location)
    new_where = self.where.bind(body_env, ctx) if self.where else None
    new_body = self.body.uniquify(body_env, ctx)
    return AllIntro(self.location, (new_x, new_t), self.pos, new_body,
                    where=new_where)

  def set_body(self, new_body: Proof) -> None:
    if self.body:
      cast(AllIntro, self.body).set_body(new_body)
    else:
      self.body = new_body
    
def _postfix_base_str(p: Proof) -> str:
  """Printed form of ``p`` as the base of a postfix ``[...]`` / ``<...>``
  step. Wraps ``p`` in parens unless its printed form ends in a
  self-contained token that ``parse_proof_med`` treats as a single unit
  before applying the postfix. Names (``PVar``) and prior ``AllElim`` /
  ``AllElimTypes`` chains (which already end in ``]`` / ``>``) qualify.
  Anything whose printed form ends with a trailing ``parse_proof``
  -consumable sub-proof (``conjunct N of P``, ``apply I to A``, ``expand
  D in P``, ``replace E in P``, ``symmetric P``, ``transitive P Q``,
  ``evaluate in P``, ``simplify with G in P``, …) does NOT qualify:
  the postfix would nest inside that sub-proof instead of wrapping the
  original ``p``.
  """
  if isinstance(p, (PVar, AllElim, AllElimTypes)):
    return str(p)
  return '(' + str(p) + ')'


@dataclass
class AllElimTypes(Proof):
  doc_entry = 'instantiation-proof'
  univ: Proof
  arg: Type
  # Position (s, e), where
  #  e : The number of vars in the block
  #  s : The variable's index in the list, starting from the first var
  pos: Tuple[int, int]
  # The models in scope here, recorded by uniquify: instantiating a where
  # formula passes models from this lexical scope (#1264).
  models: List[str] = field(default_factory=list, kw_only=True)

  def uniquify(self, env: UniquifyEnv, ctx: UniquifyContext) -> AllElimTypes:
    return AllElimTypes(self.location, self.univ.uniquify(env, ctx),
                        self.arg.uniquify(env, ctx), self.pos,
                        models=list(env.get(MODELS_KEY, [])))

  def __str__(self) -> str:
    s, e = self.pos
    if s == 0:
      res = _postfix_base_str(self.univ) + f"<{self.arg}"
    else:
      res = str(self.univ) + f", {self.arg}"

    if s + 1 == e:
      res += ">"

    return res

@dataclass
class AllElim(Proof):
  doc_entry = 'instantiation-proof'
  univ: Proof
  arg: Term
  # Position (s, e), where
  #  e : The number of vars in the list
  #  s : The variable's index in the list, starting from the first var
  pos: Tuple[int, int]

  def __str__(self) -> str:
    s, e = self.pos
    if s == 0:
      res = _postfix_base_str(self.univ) + f"[{self.arg}"
    else:
      res = str(self.univ) + f", {self.arg}"

    if s + 1 == e:
      res += "]"

    return res

@dataclass
class SomeIntro(Proof):
  doc_entry = 'choose'
  witnesses: List[Term]
  body: Proof

  def pretty_print(self, indent: int) -> str:
    return indent*' ' + 'choose ' + ",".join([str(t) for t in self.witnesses]) + '\n' \
        + maybe_pretty_print(self.body, indent)

  def __str__(self) -> str:
    return 'choose ' + ",".join([str(t) for t in self.witnesses]) \
        + '; ' + maybe_str(self.body)

@dataclass
class SomeElim(Proof):
  doc_entry = 'obtain'
  witnesses: List[str]
  label: str
  prop: Optional[Formula]
  some: Proof
  body: Proof

  def pretty_print(self, indent: int) -> str:
    return indent*' ' + 'obtain ' + ",".join(name2str(w) for w in self.witnesses) \
      + ' where ' + name2str(self.label) \
      + (' : ' + str(self.prop) if self.prop else '') \
      + ' from ' + str(self.some)  + '\n'\
      + maybe_pretty_print(self.body, indent)

  def __str__(self) -> str:
    return 'obtain ' + ",".join(name2str(w) for w in self.witnesses) \
      + ' where ' + name2str(self.label) \
      + (' : ' + str(self.prop) if self.prop else '') \
      + ' from ' + str(self.some) \
      + '; ' + maybe_str(self.body)
  
  def uniquify(self, env: UniquifyEnv, ctx: UniquifyContext) -> SomeElim:
    new_some = self.some.uniquify(env, ctx)
    body_env = copy_dict(env)
    new_witnesses = []
    for x in self.witnesses:
      new_x = generate_name(x, ctx)
      new_witnesses.append(new_x)
      overwrite(body_env, x, new_x, self.location)
    new_label = generate_name(self.label, ctx)
    overwrite(body_env, self.label, new_label, self.location)
    new_prop = self.prop.uniquify(body_env, ctx) if self.prop else None
    new_body = self.body.uniquify(body_env, ctx)
    return SomeElim(self.location, new_witnesses, new_label,
                    new_prop, new_some, new_body)
    
@dataclass
class PTuple(Proof):
  doc_entry = 'comma'
  args: List[Proof]

  def __str__(self) -> str:
    return ', '.join(_proof_list_item_str(arg) for arg in self.args)

def extract_tuple(pf: Proof) -> List[Proof]:
    match pf:
      case PTuple(_, pfs):
        return pfs
      case _:
       return [pf]
   
@dataclass
class PAndElim(Proof):
  doc_entry = 'conjunct'
  which: int
  subject: Proof

  def __str__(self) -> str:
    return 'conjunct ' + str(self.which) + ' of ' + str(self.subject)

@dataclass
class PTrue(Proof):
  doc_entry = 'period'

  def __str__(self) -> str:
    return '.'

@dataclass
class PReflexive(Proof):
  doc_entry = 'reflexive'

  def __str__(self) -> str:
    return 'reflexive'

@dataclass
class PHole(Proof):
  doc_entry = 'question-mark'

  def __str__(self) -> str:
      return '?'

@dataclass
class PSorry(Proof):
  doc_entry = 'sorry'

  def __str__(self) -> str:
      return 'sorry'

@dataclass
class PHelpUse(Proof):
  doc_entry = 'help'
  proof : Proof

  def __str__(self) -> str:
      return 'help ' + str(self.proof)

@dataclass
class PSymmetric(Proof):
  doc_entry = 'symmetric'
  body: Proof

  def __str__(self) -> str:
    return 'symmetric ' + str(self.body)

@dataclass
class PTransitive(Proof):
  doc_entry = 'transitive'
  first: Proof
  second: Proof

  def __str__(self) -> str:
    return 'transitive ' + str(self.first) + ' ' + str(self.second)

@dataclass
class PInjective(Proof):
  doc_entry = 'injective'
  constr: Type
  body: Proof

  def pretty_print(self, indent: int) -> str:
    return indent*' ' + 'injective ' + str(self.constr) + '\n' \
        + maybe_pretty_print(self.body, indent)

  def __str__(self) -> str:
    return 'injective ' + str(self.constr) + '; ' + maybe_str(self.body)

@dataclass
class PExtensionality(Proof):
  doc_entry = 'extensionality'
  body: Proof

  def pretty_print(self, indent: int) -> str:
    return indent*' ' + 'extensionality\n' \
        + maybe_pretty_print(self.body, indent)

  def __str__(self) -> str:
    return 'extensionality\n' + maybe_str(self.body)

def uniquify_pattern_case(
    loc: Meta,
    pattern: Pattern,
    labeled_hyps: list[Tuple[str, Optional[Formula]]],
    body: Proof,
    env_map: UniquifyEnv,
    uniq_ctx: UniquifyContext,
) -> Tuple[Pattern, list[Tuple[str, Optional[Formula]]], Proof]:
  """Uniquify a `case <pattern> assume <labeled_hyps> { <body> }` block.

  Renames the pattern's bindings and the hypothesis/assumption labels to
  globally unique names, uniquifies each hypothesis formula and the body
  against the extended environment, and returns the rebuilt
  `(pattern, labeled_hyps, body)`. Shared by `IndCase.uniquify` (induction
  hypotheses) and `SwitchProofCase.uniquify` (switch assumptions).
  """
  body_env = copy_dict(env_map)

  new_params = [generate_name(x, uniq_ctx) for x in pattern.bindings()]
  for (old, new) in zip(pattern.bindings(), new_params):
    overwrite(body_env, old, new, loc)

  new_labels = [generate_name(x, uniq_ctx) for (x, _) in labeled_hyps]
  for ((old, _), new) in zip(labeled_hyps, new_labels):
    overwrite(body_env, old, new, loc)

  new_hyps: list[Tuple[str, Optional[Formula]]] = []
  for ((_, f), new_label) in zip(labeled_hyps, new_labels):
    new_f = f.uniquify(body_env, uniq_ctx) if f else None
    new_hyps.append((new_label, new_f))

  new_pat = pattern.with_bindings(new_params).uniquify(body_env, uniq_ctx)
  new_body = body.uniquify(body_env, uniq_ctx)
  return (new_pat, new_hyps, new_body)

@dataclass
class IndCase(AST):
  pattern: Pattern
  induction_hypotheses: list[Tuple[str,Formula]]
  body: Proof

  def _hyp_clause(self) -> str:
    if not self.induction_hypotheses:
      return ''
    return ' assume ' + ', '.join(
      x + ': ' + str(f) if f is not None else x
      for (x, f) in self.induction_hypotheses
    )

  def pretty_print(self, indent: int) -> str:
    return indent*' ' + 'case ' + str(self.pattern) \
      + self._hyp_clause() \
      + ' {\n' \
      + self.body.pretty_print(indent+2) \
      + indent*' ' + '}\n'

  def __str__(self) -> str:
    return 'case ' + str(self.pattern) \
      + self._hyp_clause() \
      + ' {' + str(self.body) + '}'

  def uniquify(self, env: object, ctx: object) -> IndCase:
    new_pat, new_hyps, new_body = uniquify_pattern_case(
        self.location, self.pattern,
        cast('list[Tuple[str, Optional[Formula]]]', self.induction_hypotheses),
        self.body, cast(UniquifyEnv, env), cast(UniquifyContext, ctx))
    return IndCase(self.location, new_pat,
                   cast('list[Tuple[str, Formula]]', new_hyps), new_body)

@dataclass
class Induction(Proof):
  doc_entry = 'induction'
  typ: Type
  cases: List[IndCase]
  # `induction T by thm`: the induction theorem, perhaps applied to
  # arguments. None means the one that `inductive T by ...` declares, or
  # structural induction on a union.
  thm: Optional[Proof] = None
  # `induction T and U ...`: the types after the first one, for an
  # induction that proves a statement about each type at once.
  joint: List[Type] = field(default_factory=list, kw_only=True)

  def _head(self) -> str:
    return 'induction ' + ' and '.join(str(t) for t in [self.typ] + self.joint) \
      + (' by ' + str(self.thm) if self.thm else '') + '\n'

  def pretty_print(self, indent: int) -> str:
    return indent*' ' + self._head() \
      + '\n'.join([c.pretty_print(indent) for c in self.cases])

  def __str__(self) -> str:
    return self._head() + '\n'.join([str(c) for c in self.cases])

def resolve_uniquify_name(loc: Meta, name: str, env_map: UniquifyEnv,
                          not_found_msg: str) -> str:
  """Resolve `name` to its canonical uniquified form via the uniquify env.

  Reports `not_found_msg` (which must already include `name`) plus a
  did-you-mean hint when `name` is absent. Shared by the rule-name lookups
  in `RuleInductionCase`/`RuleInduction`/`RuleInversion.uniquify`.
  """
  if name not in env_map.keys():
    user_error(loc, not_found_msg + did_you_mean_hint(name, env_map.keys()))
  resolved = env_map[name]
  if isinstance(resolved, list) and len(resolved) >= 1:
    return cast(str, resolved[0])
  return name

@dataclass
class RuleInductionCase(AST):
  # `case <rule_name> { <proof> }` from a `rule induction` block.
  # The body is a complete proof of the rule's M-augmented conjunct of
  # `<pred>_rule_induction`'s `rules_hyp` (the user's `arbitrary` and
  # `assume` happen inside the body).
  rule_name: str
  body: Proof

  def pretty_print(self, indent: int) -> str:
    return indent*' ' + 'case ' + name2str(self.rule_name) + ' {\n' \
        + self.body.pretty_print(indent+2) + '\n' + indent*' ' + '}'

  def __str__(self) -> str:
    return 'case ' + name2str(self.rule_name) + ' { ' \
        + str(self.body) + ' }'

  def uniquify(self, env: object, ctx: object) -> RuleInductionCase:
    env_map = cast(UniquifyEnv, env)
    uniq_ctx = cast(UniquifyContext, ctx)
    # Resolve the rule name against the env so we can match against the
    # uniquified rule names later. Wrong names are reported with a
    # did-you-mean message.
    new_rule_name = resolve_uniquify_name(
        self.location, self.rule_name, env_map,
        "no such rule '" + self.rule_name + "'")
    return RuleInductionCase(self.location, new_rule_name,
                             self.body.uniquify(env_map, uniq_ctx))

@dataclass
class RuleInduction(Proof):
  doc_entry = 'rule-induction'
  # `rule induction <pred> case <r1> { ... } ...`
  # Desugars to `apply <pred>_rule_induction[<motive>] to (<case_1>, ...,
  # <case_k>)`. The motive is inferred from the goal, which must have
  # the shape `all xs. if <pred>(xs) then Q(xs)`.
  hyp_name: str
  cases: List[RuleInductionCase]

  def pretty_print(self, indent: int) -> str:
    return indent*' ' + 'rule induction ' + name2str(self.hyp_name) + '\n' \
        + '\n'.join([c.pretty_print(indent) for c in self.cases])

  def __str__(self) -> str:
    return 'rule induction ' + name2str(self.hyp_name) + ' ' \
        + ' '.join([str(c) for c in self.cases])

  def uniquify(self, env: object, ctx: object) -> RuleInduction:
    env_map = cast(UniquifyEnv, env)
    uniq_ctx = cast(UniquifyContext, ctx)
    new_hyp_name = resolve_uniquify_name(
        self.location, self.hyp_name, env_map,
        "rule induction: no such predicate '" + self.hyp_name + "'")
    return RuleInduction(self.location, new_hyp_name,
                         [c.uniquify(env_map, uniq_ctx) for c in self.cases])

@dataclass
class RuleInversion(Proof):
  doc_entry = 'rule-inversion'
  # `rule inversion <pred> case <r1> { ... } ...`
  # Same shape as RuleInduction, but desugars to applying the
  # `<pred>_rule_inversion` theorem instead — the cases prove the
  # *non*-augmented rule conjuncts (no induction hypothesis).
  hyp_name: str
  cases: List[RuleInductionCase]

  def pretty_print(self, indent: int) -> str:
    return indent*' ' + 'rule inversion ' + name2str(self.hyp_name) + '\n' \
        + '\n'.join([c.pretty_print(indent) for c in self.cases])

  def __str__(self) -> str:
    return 'rule inversion ' + name2str(self.hyp_name) + ' ' \
        + ' '.join([str(c) for c in self.cases])

  def uniquify(self, env: object, ctx: object) -> RuleInversion:
    env_map = cast(UniquifyEnv, env)
    uniq_ctx = cast(UniquifyContext, ctx)
    new_hyp_name = resolve_uniquify_name(
        self.location, self.hyp_name, env_map,
        "rule inversion: no such predicate '" + self.hyp_name + "'")
    return RuleInversion(self.location, new_hyp_name,
                         [c.uniquify(env_map, uniq_ctx) for c in self.cases])

@dataclass
class SwitchProofCase(AST):
  pattern: Pattern
  # The parser stores ``None`` when the user wrote ``case … assume label {``
  # with no ``: formula``, so the annotation is widened to match the data.
  assumptions: list[Tuple[str, Optional[Formula]]]
  body: Proof

  def _assumes_str(self) -> str:
    if not self.assumptions:
      return ''
    parts = []
    for (label, formula) in self.assumptions:
      shown = name2str(label) if label else '_'
      if formula is not None:
        parts.append(shown + ': ' + str(formula))
      else:
        parts.append(shown)
    return ' assume ' + ', '.join(parts)

  def pretty_print(self, indent: int) -> str:
    return indent*' ' + 'case ' + str(self.pattern) + self._assumes_str() + '{\n' \
        + self.body.pretty_print(indent+2) \
        + indent*' ' + '}\n'

  def __str__(self) -> str:
    return 'case ' + str(self.pattern) + self._assumes_str() \
        + '{' + str(self.body) + '}'

  def uniquify(self, env: object, ctx: object) -> SwitchProofCase:
    new_pat, new_assumptions, new_body = uniquify_pattern_case(
        self.location, self.pattern, self.assumptions, self.body,
        cast(UniquifyEnv, env), cast(UniquifyContext, ctx))
    return SwitchProofCase(self.location, new_pat,
                           new_assumptions, new_body)

@dataclass
class SwitchProof(Proof):
  doc_entry = 'switch-proof'
  subject: Term
  cases: List[SwitchProofCase]

  def pretty_print(self, indent: int) -> str:
      return indent*' ' + 'switch ' + str(self.subject) + '{\n' \
          + '\n'.join([c.pretty_print(indent+2) for c in self.cases]) \
          + indent*' ' + '}\n'

  def __str__(self) -> str:
      return 'switch ' + str(self.subject) \
        + '{' + '\n'.join([str(c) for c in self.cases]) + '}'

@dataclass
class EvaluateGoal(Proof):
  doc_entry = 'evaluate'

  def __str__(self) -> str:
    return 'evaluate'

@dataclass
class EvaluateFact(Proof):
  doc_entry = 'evaluate-in'
  subject: Proof

  def __str__(self) -> str:
    return 'evaluate in ' + str(self.subject)

def _proof_tail_is_term_greedy(p: Proof) -> bool:
  """Whether the printed form of ``p`` can greedily consume a following
  ``,`` / ``|`` separator or ``in`` keyword at parse time.

  Two mechanisms produce this. ``PRecall``'s trailing
  ``parse_nonempty_term_list`` swallows outer commas across ``recall``
  items, and the embedded ``parse_term`` happily reads ``in`` (a
  compare-level operator) and ``|`` (an add-level operator aliased to
  ``∪``). The remaining shapes end with a trailing sub-proof that the
  parser reads with ``parse_proof()`` — whose ``parse_finishing_proof``
  layer loops on COMMA to build ``PTuple``s — so ``foo, bar`` gets
  folded into that inner sub-proof instead of the outer proof list.
  ``apply I to A, B`` reparsing as one ``ModusPonens`` whose arg is a
  ``PTuple``, and ``conjunct 0 of prem, X`` reparsing as one
  ``PAndElim`` whose subject is a ``PTuple``, are both instances.

  Any proof shape that just prepends a keyword to a sub-proof inherits
  the same greediness when that sub-proof is itself greedy, so recurse
  through the trailing sub-proof.
  """
  while True:
    if isinstance(p, (
        PRecall,
        ModusPonens,
        PAndElim,
        PAnnot,
        EvaluateFact,
        ApplyDefsFact,
        SimplifyFact,
        RewriteFact,
    )):
      return True
    if isinstance(p, PSymmetric):
      p = p.body
    elif isinstance(p, PTransitive):
      p = p.second
    elif isinstance(p, PHelpUse):
      p = p.proof
    else:
      # A tactic followed by the rest of the proof, such as `replace e .`
      # or `arbitrary x:T P`, reads that rest with ``parse_proof()``
      # (`assume` braces it).
      return not isinstance(p, ImpIntro) and isinstance(getattr(p, 'body', None), Proof)


def _proof_list_item_str(p: Proof) -> str:
  """String form of a proof when it appears as an element of a
  ``,``- or ``|``-separated proof list, or just before a context-
  introducing keyword such as the ``in`` of ``replace ... in ...``.
  Wraps proofs whose printed form is term-greedy in parens so
  ``LPAR proof RPAR`` fences the outer separator. The wrapping is a
  no-op for the parser, so the canonical AST is unaffected.
  """
  if _proof_tail_is_term_greedy(p):
    return '(' + str(p) + ')'
  return str(p)


@dataclass
class SimplifyGoal(Proof):
  doc_entry = 'simplify'
  body: Proof
  givens: List[Proof]

  def _head(self) -> str:
      head = 'simplify'
      if self.givens:
        head += ' with ' + ' | '.join(
            _proof_list_item_str(p) for p in self.givens)
      return head

  def pretty_print(self, indent: int) -> str:
      return indent*' ' + self._head() + '\n' \
        + maybe_pretty_print(self.body, indent)

  def __str__(self) -> str:
      return self._head() + '\n' + str(self.body)


# The definitions of lib/Linear.pf that checking a certificate unfolds.
LINEAR_DEFS = (
  'lin_get', 'lin_denote', 'lin_vadd', 'lin_vscale', 'lin_vunit',
  'lin_coeffs', 'lin_all_zero', 'lin_holds', 'lin_all_hold', 'lin_diff',
  'lin_combine', 'lin_sign_ok', 'lin_strict_pos', 'lin_signs_ok',
  'lin_some_strict', 'lin_unit_fact', 'lin_check', 'lin_check_goal',
)
# The definitions of lib/Ring.pf that reducing a ring identity's
# conclusion, and a field identity's side conditions, unfolds (its
# premise is evaluated).
RING_DEFS = ('ring_get', 'ring_tail', 'ring_sdenote', 'ring_denote',
             'field_denote', 'field_nonzero')
# The definitions of lib/Linear.pf that, with those of lib/Ring.pf,
# reducing the facts and conclusion of a certificate over the integers
# unfolds.
DISCRETE_DEFS = ('dlin_holds', 'dlin_all_hold')
# The names the `algebra` tactic builds its certificates from (lib/Linear.pf
# and lib/Ring.pf, whose are mostly private and looked up in their
# scopes, and the literals of Int, Rat, and Real), `*`, for a
# quotient by a constant as a multiple (#1389), and `+` and `*`, for
# the polynomial multiples of the given equations (#1459).
ALGEBRA_NAMES = (
  'LinearArith', 'lin_prove', 'lin_disprove', 'lin_refute',
  'lvar', 'lconst', 'lzero', 'ladd', 'lsub', 'lneg', 'lscale',
  'lin_fact', 'lin_le', 'lin_lt', 'lin_eq', 'node', 'empty',
  'DiscreteOrderedSemiring', 'dlin_refute', 'dlin_disprove', 'dlin_prove_le',
  'dlin_prove_lt', 'dlin_prove_eq', 'dlin_le', 'dlin_lt', 'dlin_eq',
  'dlin_eq_rev', 'uint_monus_add_identity',
  'pos', 'negsuc', 'rat', 'frac', 'real', '*',
  'CommRing', 'CommSemiring', 'Field', 'ring_prove', 'semiring_prove',
  'field_prove', 'rvar', 'rzero', 'rone', 'rconst', 'radd', 'rsub', 'rneg',
  'rmul', 'rpow', 'rinv', 'rdiv', 'rfrac',
  'ring_eq_combine', 'dlin_eq_combine', '+',
  # To fold `pos`, and `rat` and `real` of UInt, back after reading them
  # through `+` and `*` (#1524, #1528).
  'add_pos_pos', 'mult_pos_pos', 'int_pow_pos', 'rat_uint_add', 'rat_uint_mult',
  'real_uint_add', 'real_uint_mult', 'rat_uint_int', 'real_int_pos',
) + LINEAR_DEFS + RING_DEFS + DISCRETE_DEFS

@dataclass
class AlgebraGoal(Proof):
  """`algebra` and `algebra with p1 | ... | pn`: prove a linear equation or
  inequality from the givens and the ``givens`` (#1189)."""
  doc_entry = 'algebra'
  givens: List[Proof]
  # Recorded by uniquify: the unique names of ``ALGEBRA_NAMES``, and the
  # models in scope.
  names: dict[str, list[str]] = field(default_factory=dict, kw_only=True)
  models: List[str] = field(default_factory=list, kw_only=True)

  def __str__(self) -> str:
    if not self.givens:
      return 'algebra'
    return 'algebra with ' + ' | '.join(
        _proof_list_item_str(p) for p in self.givens)

  def uniquify(self, env: UniquifyEnv, ctx: UniquifyContext) -> AlgebraGoal:
    from .declarations import module_scope
    names = {n: env[n] for n in ALGEBRA_NAMES if n in env}
    # Most certificate names of lib/Linear.pf and lib/Ring.pf are private
    # to them: found in the module's own scope, wherever a public name of
    # it is in scope, so a user's own `lvar` does not stand in for Linear's.
    for public, module in (('LinearArith', 'Linear'), ('semiring_prove', 'Ring')):
      if public in env:
        scope = module_scope(module)
        names |= {n: scope[n] for n in ALGEBRA_NAMES if n in scope}
    return AlgebraGoal(self.location,
                       [p.uniquify(env, ctx) for p in self.givens],
                       names=names,
                       models=list(env.get(MODELS_KEY, [])))


@dataclass
class SimplifyFact(Proof):
  doc_entry = 'simplify'
  subject: Proof
  givens: List[Proof]

  def __str__(self) -> str:
    head = 'simplify'
    if self.givens:
      head += ' with ' + ' | '.join(
          _proof_list_item_str(p) for p in self.givens)
    return head + ' in ' + str(self.subject)

@dataclass
class ApplyDefsGoal(Proof):
  doc_entry = 'expand'
  definitions: List[Term]
  body: Proof

  def pretty_print(self, indent: int) -> str:
      return indent*' ' + 'expand ' \
        + ' | '.join([str(d) for d in self.definitions]) + '\n' \
        + maybe_pretty_print(self.body, indent)

  def __str__(self) -> str:
      return 'expand ' + ' | '.join([str(d) for d in self.definitions]) \
        + ' ' + str(self.body)

@dataclass
class ApplyDefsFact(Proof):
  doc_entry = 'expand-in'
  definitions: List[Term]
  subject: Proof

  def __str__(self) -> str:
      return 'expand ' + ' | '.join([str(d) for d in self.definitions]) \
        + ' in ' + str(self.subject)

@dataclass
class RewriteGoal(Proof):
  doc_entry = 'replace'
  equations: List[Proof]
  body: Proof

  def pretty_print(self, indent: int) -> str:
      return indent*' ' + 'replace ' \
        + ' | '.join(_proof_list_item_str(eqn) for eqn in self.equations) \
        + '\n' + maybe_pretty_print(self.body, indent)

  def __str__(self) -> str:
      return 'replace ' \
        + '|'.join(_proof_list_item_str(eqn) for eqn in self.equations) \
        + '\n' + str(self.body)

@dataclass
class RewriteFact(Proof):
  doc_entry = 'replace-in'
  subject: Proof
  equations: List[Proof]

  def __str__(self) -> str:
      return 'replace ' \
        + ' | '.join(_proof_list_item_str(eqn) for eqn in self.equations) \
        + ' in ' + str(self.subject)
