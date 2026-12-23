"""Protocol-neutral query API for the Deduce LSP/MCP servers.

This module is the contract between the Deduce pipeline (``lsp.library``)
and the protocol-specific adapters (``lsp.mcp_server`` from Step 7,
``lsp.lsp_server`` from Step 9). It MUST NOT import ``pygls``, ``mcp``,
or any other protocol library; both adapters translate to/from these
types at their own boundary.

The function signatures here are load-bearing. Per
``docs/lsp-plan.md``, changes to ``__all__`` or to any signature in
this module require an explicit justification in the PR description --
the adapters are very thin and their wire-format mappings depend on
the shapes here.

Implementations are deferred to Steps 3-5; Step 2 only locks the
surface, and every function below raises ``NotImplementedError`` when
called.

Position convention
-------------------
Positions are 1-indexed: line and column both start at 1. This matches
the locations Deduce already prints in error messages and the lark
``Meta`` objects produced by both parsers, so MCP callers see line
numbers identical to ``deduce.py``'s output. The LSP adapter converts
to LSP's 0-indexed convention at the wire boundary -- a single
subtraction per coordinate.

Range convention
----------------
Ranges are inclusive-start, exclusive-end -- the same convention as
lark Meta and LSP. ``end`` points one position past the last covered
character.

Path convention
---------------
``path`` is a string filesystem path (absolute or relative to the
working directory). Adapters that receive URIs convert to plain paths
before calling. The pipeline uses ``path`` for import resolution and
in user-visible error messages.
"""

import contextlib
import re
import traceback as _traceback
from dataclasses import dataclass, field
from enum import Enum
from lark.tree import Meta
from typing import (
    TYPE_CHECKING, Any, Callable, Iterator, Optional, Sequence, Union, cast,
)

if TYPE_CHECKING:
    # Type-only imports.  The runtime body keeps its lazy ``from
    # abstract_syntax import ...`` pattern so this module stays free of
    # any pipeline import at module-load time (the protocol-neutral
    # boundary the docstring guarantees); these names exist only for
    # annotations and never execute.
    from abstract_syntax import (
        AST, All, And, Auto, Env, Formula, IfThen, Import, Or,
        ProofBinding, ResolvedVar, Some, Statement, Term, Type, WhereClause,
    )
    from abstract_syntax import Union as UnionDecl
    from error import WarningRecord
    from checker_proofs import StepRecord
    from lsp.library import CheckResult


__all__ = [
    # Enums
    "Severity",
    "SymbolKind",
    # Data types
    "Position",
    "Range",
    "Location",
    "Diagnostic",
    "TermTree",
    "Given",
    "Goal",
    "SymbolInfo",
    "WorkspaceEdit",
    "CompletionCandidate",
    "UnsupportedRefineShape",
    "LemmaInfo",
    "LemmaMatch",
    "HoleContext",
    "ValidationResult",
    "RewritePreview",
    "ExpandPreview",
    "AutoRule",
    "StepUse",
    "ProofStep",
    "OutlineTheorem",
    "ProofOutline",
    "SubtermPreview",
    "LemmaPreview",
    "InstantiationVar",
    "GoalBinder",
    # Query functions
    "check",
    "goal_at",
    "definition_of",
    "list_symbols",
    "completions_at",
    "refine_at",
    "case_split_at",
    "splittable_vars_at",
    "induction_skeleton_at",
    "goal_binders_at",
    "arbitrary_at",
    "induction_at",
    "eliminate_at",
    "eliminable_vars_at",
    "instantiation_vars_at",
    "instantiate_at",
    "fill_from_given_at",
    "matching_givens_at",
    "preview_conclude_at",
    "apply_at",
    "hole_context_at",
    "available_lemmas_at",
    "insert_lemma_at",
    "preview_lemma_at",
    "validate_proof_at",
    "preview_replace_at",
    "preview_expand_at",
    "auto_rules_at",
    "proof_outline",
    "preview_replace_at_subterm",
    "preview_expand_at_subterm",
    "lemmas_for_subterm",
]

# TODO: remove the _call_untyped function.
def _call_untyped(fn: Callable[..., Any], *args: Any, **kwargs: Any) -> Any:
    # Any: dynamic-dispatch boundary into lazily-imported pipeline
    # helpers (set_reduce_all, instantiate, collect_all_if_then,
    # formula_match, split_equation, apply_rewrites, expand_definitions,
    # ...). The call site casts the result to the concrete type it
    # expects; the variadic signature can't express that per-callee.
    return fn(*args, **kwargs)


class Severity(Enum):
    """Diagnostic severity level.

    Adapters map this to their wire-format equivalents:
    LSP uses integer ``DiagnosticSeverity`` (Error=1, Warning=2,
    Information=3, Hint=4); MCP exposes the string ``value``.
    """

    ERROR = "error"
    WARNING = "warning"
    INFO = "info"
    HINT = "hint"


class SymbolKind(Enum):
    """Kind of top-level Deduce declaration."""

    THEOREM = "theorem"
    LEMMA = "lemma"
    FUNCTION = "function"
    DEFINE = "define"
    UNION = "union"
    PREDICATE = "predicate"
    POSTULATE = "postulate"
    IMPORT = "import"
    OBJECT = "object"
    PROC = "proc"
    OBSERVER = "observer"
    RESOURCE = "resource"
    OTHER = "other"


@dataclass(frozen=True)
class Position:
    """A 1-indexed (line, column) position in a source file."""

    line: int
    column: int


@dataclass(frozen=True)
class Range:
    """An inclusive-start, exclusive-end range in a source file.

    ``start`` and ``end`` refer to positions in the same file.
    """

    start: Position
    end: Position


@dataclass(frozen=True)
class Location:
    """A range tagged with the source file it lives in."""

    path: str
    range: Range


@dataclass(frozen=True)
class Diagnostic:
    """A single problem found while checking a file."""

    severity: Severity
    range: Range
    message: str
    # Optional short error code (e.g. ``"incomplete-proof"``). Reserved
    # so adapters can plumb it through; the checker does not yet emit
    # codes.
    code: Optional[str] = None
    # Structured goal payload for incomplete-proof diagnostics. Protocol
    # adapters can expose this alongside the compact diagnostic message
    # without forcing callers to re-run ``goal_at`` for each hole.
    goal: Optional["Goal"] = None


@dataclass(frozen=True)
class TermTree:
    """A term, formula, type or pattern as Deduce prints it, with its
    structure: ``parts`` interleaves literal text with the trees of the
    subterms that appear in it, so concatenating the parts (``str()``)
    gives exactly what Deduce's printer produces.

    ``kind`` is the AST class (``"Call"``, ``"All"``, ``"Mark"``,
    ``"TermInst"``, ...), except that every variable reference, and
    every operator, is ``"Var"``, or ``"Constructor"`` when it names a
    union's constructor (in proof-outline goals, which know the
    environment). Children come in printed order: a
    call's callee before its arguments, an infix operator between them.
    A subterm's *path* is the list of indices among the tree-valued
    parts from the root down: in ``x + suc(y)`` the ``+`` node has path
    ``[1]``, ``suc(y)`` has ``[2]`` and its ``y`` has ``[2, 1]``.
    Subterms the printer does not show verbatim (the numeral ``2`` for
    ``suc(suc(zero))``, the tail of a ``[a, b]`` list) stay inside
    their parent's text, and an instantiation with inferred type
    arguments is just its subject's node.
    """

    kind: str
    parts: tuple[Union[str, "TermTree"], ...]
    # The AST node this tree was built from, for resolving a path back
    # to a subterm (:func:`_subterm_at`); not part of equality or JSON.
    ast: object = field(default=None, compare=False, repr=False)

    def __str__(self) -> str:
        return "".join(str(p) for p in self.parts)

    # Any: JSON value (nested str / dict / list).
    def to_json(self) -> dict[str, Any]:
        """``{"kind": str, "parts": [str | tree]}``: the wire form used
        by the LSP server and the hole-fill sidecar."""
        return {
            "kind": self.kind,
            "parts": [p if isinstance(p, str) else p.to_json() for p in self.parts],
        }


@dataclass(frozen=True)
class Given:
    """A bound hypothesis available at a proof point.

    ``label`` is ``None`` for anonymous givens (premises without an
    explicit label). ``formula`` is a :class:`TermTree`, which renders
    with ``str()`` as Deduce's printer would.

    ``formula_normalized`` is the post-auto-reduction form -- the shape
    the proof checker actually compares against. ``None`` when it
    coincides with ``formula`` (no auto rule fired), or when the
    structured AST/env wasn't available to compute it.
    """

    label: Optional[str]
    formula: TermTree
    formula_normalized: Optional[TermTree] = None


@dataclass(frozen=True)
class Goal:
    """The proof obligation visible at a source position.

    Returned by :func:`goal_at`. ``formula`` is the goal's
    :class:`TermTree`. ``givens`` is a tuple (not list) so ``Goal`` stays hashable.
    ``range`` is the source range the goal corresponds to -- typically
    where the cursor or hole sits.

    ``formula_normalized`` is the post-auto-reduction form of the goal
    -- the shape the proof checker compares against when matching a
    candidate proof body. ``None`` when it coincides with ``formula``
    (no auto rule fired), or when the structured AST/env wasn't
    available to compute it. See issue #421.
    """

    formula: TermTree
    givens: tuple[Given, ...]
    range: Range
    formula_normalized: Optional[TermTree] = None


@dataclass(frozen=True)
class WorkspaceEdit:
    """A single textual edit to apply to a file.

    Adapters map this to their wire-format equivalents:

    - LSP wraps it in ``WorkspaceEdit`` / ``TextDocumentEdit`` /
      ``TextEdit`` and exposes it via ``textDocument/codeAction``.
    - MCP returns the dict ``{path, range, new_text}`` as a tool
      result; the agent applies it through its own edit tooling.

    The semantics are "replace ``range`` with ``new_text``". Multi-
    file edits and file creates/renames aren't represented here --
    the Phase-4 refactoring operations in this module all return a
    single-file, single-range edit, so a flat shape is enough.
    """

    path: str
    range: Range
    new_text: str


# Stable list of goal shapes that ``refine_at`` knows a template for.
# Surfaced on ``UnsupportedRefineShape`` so callers don't have to
# re-read the docstring to find out which shapes are covered.
REFINE_SUPPORTED_SHAPES: tuple[str, ...] = (
    "true",
    "_ and _",
    "if _ then _",
    "all _. _",
    "some _. _",
    "reducible _ = _",
    "_ = _, _ ≤ _, _ < _, _ ≥ _, or _ > _ over a type that models LinearArith",
)


# Deduce keywords surfaced by :func:`completions_at`.  Mirrors
# ``deduce-mode--keywords`` in editor/emacs/deduce-mode.el and the
# keyword categories in editor/vscode/syntaxes/deduce.tmLanguage.json
# (kept in sync by hand for now; a generator off ``Deduce.lark`` would
# eventually replace the three copies).  Categorisation feeds the
# LSP-side ``CompletionItemKind`` mapping: ``keyword`` -> Keyword,
# ``constant`` -> Constant, ``type`` -> Class.
COMPLETION_KEYWORDS: tuple[str, ...] = (
    # declaration / structure
    "theorem", "lemma", "postulate", "define", "recursive", "recfun",
    "union", "inductive", "decreasing", "predicate", "relation", "import", "export",
    "module", "auto", "assert", "print", "operator", "associative",
    "terminates", "measure", "trace", "generic", "fun", "λ",
    # visibility
    "public", "private", "opaque",
    # module-import filters
    "using", "hiding",
    # proof structure
    "proof", "end", "case", "cases", "with", "where",
    # tactics
    "arbitrary", "assume", "suppose", "have", "show", "obtain", "from", "for",
    "induction", "rule", "inversion", "switch", "replace", "expand",
    "algebra", "evaluate", "simplify", "equations", "recall", "reflexive", "symmetric",
    "transitive", "injective", "extensionality", "apply", "to", "conclude",
    "conjunct", "contradict", "suffices", "choose", "help", "by", "of",
    # logical / control
    "if", "then", "else", "all", "some", "in",
    "not", "and", "or", "iff",
    # built-in operators / forms
    "fn", "array",
)

COMPLETION_CONSTANT_KEYWORDS: tuple[str, ...] = ("true", "false")
COMPLETION_TYPE_KEYWORDS: tuple[str, ...] = ("bool", "type")


@dataclass(frozen=True)
class CompletionCandidate:
    """A single completion candidate returned by :func:`completions_at`.

    ``label`` is the user-visible text the client filters against.

    ``kind`` is a string tag from a stable vocabulary:

    - ``"keyword"`` (e.g. ``theorem``, ``arbitrary``, ``proof``)
    - ``"constant"`` (``true``, ``false``)
    - ``"type"`` (``bool``, ``type``)
    - ``"theorem"`` / ``"lemma"`` / ``"postulate"``
    - ``"define"`` / ``"function"`` (a ``recursive`` / ``recfun``)
    - ``"union"`` / ``"constructor"``
    - ``"predicate"`` / ``"rule"``
    - ``"label"`` (a local proof binding -- ``assume H: P``,
      ``obtain ... where ... from H``, hypotheses from ``cases``, ...)
    - ``"variable"`` (a local term binding -- ``arbitrary x:T``,
      pattern-bound names inside ``switch`` / ``case`` blocks, ...)

    Adapters map this to their wire format: the LSP server translates
    to ``CompletionItemKind``; MCP would surface the string directly.

    ``detail`` is an optional one-line signature (e.g. ``"plus_zero:
    all n:Nat. n + 0 = n"``) shown alongside the label in the picker
    UI.  ``None`` when no signature is known.

    ``priority`` is a sort hint: smaller floats the candidate to the
    top of the picker.  ``0`` is reserved for hole-aware matches (a
    label whose formula equals or implies the goal at the hole the
    cursor sits on); ``1`` is the default for everything else.  The
    LSP adapter encodes ``priority`` as the ``sortText`` field, so
    matches sort lexicographically before the rest.
    """

    label: str
    kind: str
    detail: Optional[str] = None
    priority: int = 1


@dataclass(frozen=True)
class UnsupportedRefineShape:
    """Reason returned by :func:`refine_at` when the cursor sits on a
    real hole but no template matches the goal's shape.

    Distinguishes "there's nothing to refine" (``refine_at`` returns
    ``None``) from "there's a goal but no template applies"
    (``refine_at`` returns this). ``goal`` is the rendered goal text;
    ``supported_shapes`` enumerates the shapes ``refine_at`` does
    cover, so the caller can decide what to try next without
    re-reading the docstring.
    """

    outcome: str
    goal: str
    supported_shapes: tuple[str, ...]


@dataclass(frozen=True)
class SymbolInfo:
    """A top-level declaration in a source file.

    ``signature`` is rendered text suitable for editor hover or LSP
    ``SignatureInformation``; ``None`` when not applicable (e.g. for
    imports).
    """

    name: str
    kind: SymbolKind
    location: Location
    signature: Optional[str] = None


@dataclass(frozen=True)
class LemmaInfo:
    """A theorem, lemma, or postulate visible from a hole site.

    Returned (in tuples) inside :class:`HoleContext`. ``signature`` is
    rendered text -- the same one-line form :func:`list_symbols`
    produces -- so the hole-fill sidecar can drop it into a model
    prompt without re-rendering the AST. ``kind`` distinguishes
    public theorems from module-private lemmas and from postulates.
    """

    name: str
    kind: SymbolKind
    signature: str


@dataclass(frozen=True)
class LemmaMatch:
    """A lemma surfaced by :func:`available_lemmas_at`, with ranking.

    Like :class:`LemmaInfo` but adds the ``module`` of origin (the
    file's stem for the user file, the module name for prelude
    lemmas) and a ``relevance`` score in ``[0.0, 1.0]`` -- ``1.0``
    is the best match in the result set.

    ``kind`` is restricted to ``THEOREM``, ``LEMMA``, or ``POSTULATE``;
    other declaration kinds aren't returned.

    ``unify_tier`` classifies how the lemma's conclusion relates to
    the goal AST at the hole (issue #690):

    - ``"full"`` -- conclusion unifies with the goal and every premise
      is discharged by a local given;
    - ``"premises_remain"`` -- conclusion unifies but some premises
      become fresh subgoals;
    - ``"rewrite_subterm"`` -- the conclusion is an equation whose
      LHS (or RHS) unifies with a subterm of the goal -- a candidate
      for ``replace``;
    - ``"disjunctive_split"`` -- the conclusion is a disjunction
      (optionally existentially quantified) one of whose equation
      disjuncts matches a goal subterm -- a candidate for case analysis
      (``cases``);
    - ``None`` -- no unification path was found, or the structured
      goal/env wasn't available (e.g. browse mode, parse error).

    ``discharged_premises`` lists ``(premise_text, given_label)`` pairs
    for the ``"full"`` tier: the editor uses these to splice the right
    ``conclude ... by name(...)`` argument list. Empty for other
    tiers.
    """

    name: str
    kind: SymbolKind
    signature: str
    module: Optional[str]
    relevance: float
    unify_tier: Optional[str] = None
    discharged_premises: tuple[tuple[str, str], ...] = ()


@dataclass(frozen=True)
class HoleContext:
    """The proof obligation, hypotheses, and lemmas-in-scope at a hole.

    Returned by :func:`hole_context_at` for the ``?`` token at the
    cursor. The shape extends :class:`Goal` with a list of theorems
    visible from the hole site (for the hole-fill sidecar's prompt)
    and a stable fingerprint over goal and givens so async callers
    can detect that the context has changed by the time they want
    to apply a generated proof.

    ``hole_range`` covers the ``?`` token itself (1-char span);
    ``goal`` and ``givens`` echo :class:`Goal`'s shape; the
    ``lemmas_in_scope`` tuple is empty when ``include_lemmas=False``
    was passed to :func:`hole_context_at`. ``fingerprint`` is a
    hex SHA-256 over a canonical rendering of goal + givens; lemmas
    are deliberately excluded from the fingerprint so that adding a
    new lemma between request and response doesn't invalidate an
    otherwise valid generated proof.
    """

    hole_range: Range
    goal: TermTree
    givens: tuple[Given, ...]
    lemmas_in_scope: tuple[LemmaInfo, ...]
    fingerprint: str


@dataclass(frozen=True)
class RewritePreview:
    """Outcome of previewing a ``replace <equation>`` rewrite at a hole.

    Returned by :func:`preview_replace_at`. ``outcome`` is one of:

    - ``"ok"`` -- the rewrite would succeed; ``before`` and ``after``
      are the rendered goal text before and after the rewrite.
    - ``"no_match"`` -- the equation's LHS does not occur in the
      current goal (or an auto-rule has already canonicalized it
      away); ``reason`` is a human-readable explanation.
    - ``"not_an_equation"`` -- the named binding's formula is not an
      ``=``; ``formula`` is the rendered formula text.
    - ``"unbound"`` -- no proof binding by that name is in scope at
      the hole; ``name`` echoes the input.

    Fields not relevant to the chosen ``outcome`` are ``None``.
    """

    outcome: str
    before: Optional[str] = None
    after: Optional[str] = None
    reason: Optional[str] = None
    formula: Optional[str] = None
    name: Optional[str] = None


@dataclass(frozen=True)
class ExpandPreview:
    """Outcome of previewing an ``expand <names>`` unfolding at a hole.

    Returned by :func:`preview_expand_at`. ``outcome`` is one of:

    - ``"ok"`` -- every name unfolded at least once; ``before`` and
      ``after`` are the rendered goal text before and after.
    - ``"no_match"`` -- a name is in scope and expandable but its
      definition has no place to apply in the current goal (often an
      auto-rule canonicalized the call away); ``name`` is the first
      name that produced no change.
    - ``"opaque"`` -- the named binding exists but is opaque from the
      file under check (private/abstracted); ``name`` is that name.
    - ``"unknown"`` -- no term/type binding by that name is in scope;
      ``name`` is that name.

    Fields not relevant to the chosen ``outcome`` are ``None``.
    """

    outcome: str
    before: Optional[str] = None
    after: Optional[str] = None
    name: Optional[str] = None


@dataclass(frozen=True)
class ValidationResult:
    """Outcome of splicing a candidate proof into a hole and rechecking.

    Returned by :func:`validate_proof_at`. ``ok`` is ``True`` iff the
    spliced source checks. ``error`` carries the checker's message
    (location + body, the same text ``deduce.py`` would print) on
    failure; ``None`` when ``ok`` is ``True``.

    Callers that want a structured error -- a location plus the
    diagnostic body -- should use :func:`check` on the spliced source
    instead. For the hole-fill sidecar a plain string is enough; the
    LLM doesn't need a parsed range.
    """

    ok: bool
    error: Optional[str] = None


@dataclass(frozen=True)
class AutoRule:
    """An ``auto`` rewrite rule visible at a source position.

    Returned (in tuples) by :func:`auto_rules_at`. ``name`` is the
    user-visible identifier of the theorem the rule was declared from
    (i.e. ``base_name`` of the uniquified name). ``equation`` is the
    theorem's formula (``None`` if it could not be found), so callers
    can see what shape the auto-rewriter will rewrite, and
    ``premises`` are the conditions of a conditional rule. ``module``
    is the module that
    declared the ``auto`` statement (the file stem for prelude
    modules and for the user file itself), useful to disambiguate
    rules with the same base name from different modules.
    """

    name: str
    equation: Optional[TermTree]
    module: str
    premises: tuple[TermTree, ...] = ()


@dataclass(frozen=True)
class StepUse:
    """A name a proof step relies on, for short reason summaries such
    as "IH" or "def. of length". ``kind`` is ``"given"`` (a local
    hypothesis), ``"lemma"`` (a theorem, lemma or postulate) or
    ``"definition"`` (a name the step ``expand``s)."""

    name: str
    kind: str


@dataclass(frozen=True)
class ProofStep:
    """Annotations for one proof node, returned by :func:`proof_outline`.

    ``kind`` is the proof node's class name (``"PLet"`` for ``have``,
    ``"PAnnot"`` for ``conclude`` and each ``equations`` link,
    ``"RewriteGoal"`` for ``replace``, ...). ``range`` is the node's
    source range; an ``equations`` link spans ``rhs by reason``.

    ``goal`` is the goal before the step, ``None`` for nodes that are
    only synthesized (e.g. the reason of a ``have``). ``formula`` is
    what the step establishes: the claim of a ``have`` / ``conclude`` /
    ``equations`` link, the residual goal after ``replace`` / ``expand``
    / ``simplify``, or the formula a synthesized proof proves.

    ``status`` is ``"ok"``, ``"error"`` or ``"incomplete"`` (a ``?`` or
    ``sorry``). It reflects only diagnostics whose innermost enclosing
    step is this one, so a ``have`` whose continuation fails stays
    ``"ok"``.

    ``detail`` holds what a textbook-style rendering needs beyond the
    formulas, keyed by ``kind`` (empty for other kinds). Its terms,
    formulas, types and patterns are trees (:class:`TermTree`):

    - ``AllIntro``: ``vars``, ``[{name, type}]`` for the whole
      ``arbitrary`` list.
    - ``ImpIntro``: ``label`` and ``premise`` (from the goal if unwritten).
    - ``Induction``: ``variable`` (the goal's first ``all`` binder) and
      ``cases``; ``SwitchProof``: ``subject`` and ``cases``. Each case
      is ``{pattern, hypotheses, range}``, ``range`` (a :class:`Range`)
      covering the whole case, so it contains the case's steps.
    - ``Cases``: ``cases``, each ``{label, formula, range}``, ``range``
      running from the arm's proof to the next arm's; ``claim``, the
      ``or`` formula it splits, and when that's a given (``cases H2``)
      its ``label``.
    - ``PAnnot`` proving an equation: ``lhs`` and ``rhs``.
    - ``PLet``: ``label``. ``Suffices``: ``claim``.
    - ``PTLetNew`` (``define`` in a proof): ``name`` and ``term``.
    - ``SomeIntro`` (``choose``): ``witnesses``.
    """

    kind: str
    range: Range
    goal: Optional[TermTree]
    formula: Optional[TermTree]
    givens: tuple[Given, ...]
    uses: tuple[StepUse, ...]
    status: str
    # Any: JSON payload whose shape depends on ``kind`` (see above).
    detail: dict[str, Any]


@dataclass(frozen=True)
class OutlineTheorem:
    """A theorem or lemma of the file, for :func:`proof_outline` views
    that typeset a ``Theorem.`` header before its proof's steps."""

    name: str
    formula: TermTree
    lemma: bool
    range: Range


@dataclass(frozen=True)
class ProofOutline:
    """Result of :func:`proof_outline`: the steps of every proof in the
    file in source order, the file's theorems, and the diagnostics of
    the same check."""

    steps: tuple[ProofStep, ...]
    diagnostics: tuple[Diagnostic, ...]
    theorems: tuple[OutlineTheorem, ...]


# ---------------------------------------------------------------------------
# Query functions
# ---------------------------------------------------------------------------
#
# Each query takes both ``path`` and ``content``. Passing ``content``
# explicitly means the LSP adapter can ship unsaved buffer contents
# without writing to a temp file, while the MCP adapter just reads from
# disk before calling. ``path`` is still required because import
# resolution and error messages depend on it.


def check(
    path: str, content: str, prelude: Sequence[str] = (),
    parser: Optional[str] = None,
) -> list[Diagnostic]:
    """Run the full Deduce pipeline on ``content`` (treated as if it
    were the contents of ``path``) and return all diagnostics found.

    An empty list means the file is valid. With Step 11 (multi-error
    collection) this returns one ``Diagnostic`` per top-level
    statement that fails, plus one per ``?`` hole — so editors paint
    every error and incomplete proof in the buffer instead of just
    the first.

    Recovery boundary is the top-level statement, so an error inside
    one theorem doesn't suppress the diagnostic for an unrelated
    theorem later in the file. Cascading errors (a downstream stmt
    that depended on a broken decl) are reported too: usually they
    point at a real follow-on problem the user wants to see, and
    suppressing them risks hiding errors.

    A parse / uniquify failure still short-circuits the run — the
    pipeline can't produce a partial AST in those cases, so the result
    is always one diagnostic for the parse error.

    ``prelude`` is the list of module names auto-imported in front of
    the file (matching ``deduce.py``'s ``--no-stdlib`` flag: empty by
    default; the MCP / LSP server passes the standard library here).

    ``parser`` selects which parser checks the user file: ``None``
    (default) uses whatever ``flags.recursive_descent`` selects --
    matches CLI behaviour. ``"recursive-descent"`` and ``"lalr"``
    force that specific parser, bypassing the AST cache so the
    requested parser actually runs. The prelude is served from its
    existing snapshot regardless (parser-equivalent by CI).
    """
    # Imported here, not at module top, so this module stays free of
    # any pipeline import while it is just a stub at module-load time.
    # That keeps the protocol-neutral boundary cheap to enforce.
    from lsp.library import check_file

    # A fresh check is the newest word on every document's holes: a
    # module they import may have changed (see ``_hole_checks``).
    _hole_checks.clear()
    return _diagnostics_of(check_file(
        path, content=content, prelude=prelude,
        collect_errors=True, parser=parser,
    ))


def _diagnostics_of(result: "CheckResult") -> list[Diagnostic]:
    """Every error and warning of a ``collect_errors=True`` check."""
    diagnostics: list[Diagnostic] = []
    if not result.ok:
        if result.errors:
            diagnostics.extend(
                _diagnostic_from_exception(exc, str_fallback=str(exc))
                for exc in result.errors
            )
        else:
            # Fallback: parse/uniquify failure (raised before
            # check_deduce ever ran, so the sink stayed empty).
            diagnostics.append(
                _diagnostic_from_exception(
                    result.exception, str_fallback=result.error_message,
                )
            )
    # Warnings — style hints, "unfinished proof" from ``sorry``, etc.
    # Surfaced with ``Severity.WARNING`` alongside errors so the
    # MCP/LSP diagnostic list matches what ``deduce.py`` prints. See
    # issue #991.
    diagnostics.extend(_diagnostic_from_warning(w) for w in result.warnings)
    return diagnostics


def _diagnostic_from_exception(
    exc: Optional[BaseException], str_fallback: Optional[str]
) -> Diagnostic:
    """Build a Diagnostic from an exception raised by the pipeline.

    Reads ``exc.location`` and ``exc.message_body`` if present
    (attached by ``error.py`` for all error/incomplete/static/match/
    parse errors). When the exception is unstructured -- a Python
    exception that escaped the checker without being wrapped as a
    Deduce error, almost always a bug in Deduce itself -- the
    diagnostic message includes the formatted traceback so the user
    reporting the bug knows which frame raised, instead of seeing a
    bare ``name 'X' is not defined`` at the sentinel position.

    For ``IncompleteProof``, the message is replaced with a clean
    ``Goal: ... \\n Givens: ...`` block formatted to match
    :func:`goal_at`'s output (2-space indent, no advice text). The
    raw checker message includes "Advice:" sections that are useful
    in CLI output but noisy as an editor diagnostic. Detection: the
    PHole site stashes ``formula`` and ``env`` on the exception
    (Step 15 plumbing); presence of ``formula`` is the signal that
    we have an IncompleteProof shaped for this re-render.
    """
    sentinel = Range(Position(1, 1), Position(1, 1))

    if exc is None:
        # Should not happen in practice; defensive fallback.
        return Diagnostic(Severity.ERROR, sentinel, str_fallback or "unknown error")

    location = getattr(exc, "location", None)
    if location is not None and not getattr(location, "empty", True):
        rng = Range(
            start=Position(location.line, location.column),
            end=Position(location.end_line, location.end_column),
        )
    else:
        rng = sentinel

    formula = getattr(exc, "formula", None)
    body: str
    goal: Optional[Goal] = None
    if formula is not None:
        body = _format_incomplete_proof_message(formula)
        goal = _goal_from_exception(exc, rng)
    else:
        msg = getattr(exc, "message_body", None)
        body = msg if msg is not None else _format_unstructured_exception(exc, str_fallback)

    return Diagnostic(
        severity=Severity.ERROR, range=rng, message=body, goal=goal
    )


def _diagnostic_from_warning(warning: "WarningRecord") -> Diagnostic:
    """Build a ``Severity.WARNING`` Diagnostic from a captured warning.

    Uses the same range-from-location logic as
    :func:`_diagnostic_from_exception`. Warnings without an attached
    location (rare, only from callers that pass an empty ``Meta``)
    collapse to the file-start sentinel range.
    """
    sentinel = Range(Position(1, 1), Position(1, 1))
    location = warning.location
    if location is not None and not getattr(location, "empty", True):
        rng = Range(
            start=Position(location.line, location.column),
            end=Position(location.end_line, location.end_column),
        )
    else:
        rng = sentinel
    return Diagnostic(
        severity=Severity.WARNING, range=rng, message=warning.message_body,
    )


def _format_unstructured_exception(
    exc: BaseException, str_fallback: Optional[str]
) -> str:
    """Format an unstructured exception with its traceback.

    The pipeline catches ``Diagnostic`` subclasses (``UserError``,
    ``IncompleteProof``, ``StaticError``) and decorates them with
    ``location`` / ``message_body``. Anything else -- ``NameError``,
    ``AttributeError``, an unexpected ``KeyError``, etc. -- is a bug
    in Deduce. Without the traceback the user only sees ``str(exc)``
    pinned to line 1, column 1, which is useless for filing a report.
    """
    msg = str_fallback if str_fallback is not None else str(exc)
    tb = exc.__traceback__
    if tb is not None:
        formatted = "".join(_traceback.format_exception(type(exc), exc, tb))
        return f"internal error in Deduce: {msg}\n\n{formatted}"
    return f"internal error in Deduce: {msg}"


def _format_incomplete_proof_message(formula: "Formula") -> str:
    """Render an ``IncompleteProof`` as a one-line diagnostic.

    LSP diagnostic messages land in space-constrained UI: the echo
    area, the mode-line, the underline tooltip. Multi-line text
    truncates badly (often to just the first line). A goal/givens
    *display* belongs in :func:`goal_at`'s ``*Deduce Goal*`` buffer
    instead -- the editor binding (`C-c C-g`) is one keystroke away
    and gets the full structured view.

    The diagnostic itself just signals "this `?` needs filling, and
    here's what type of thing": the literal phrase ``incomplete
    proof`` (matching the CLI prefix for continuity) plus the goal
    formula. Givens are deliberately omitted -- they'd push the
    line past one screen width on most proofs, and the user has
    `C-c C-g` for them.
    """
    return f"incomplete proof; goal: {formula}"


def goal_at(
    path: str, content: str, pos: Position, prelude: Sequence[str] = ()
) -> Optional[Goal]:
    """Return the proof obligation visible at ``pos``.

    Returns ``None`` when there is no active proof at that position --
    e.g. the cursor is outside any ``proof ... end`` block, or the file
    does not parse.

    When the cursor sits on or immediately adjacent to a ``?`` already
    present in the source, that hole IS the goal site and we run
    ``check`` on the original content -- the existing ``?`` raises
    ``IncompleteProof`` and we read the goal off the exception. The
    returned ``Goal.range`` covers exactly the ``?`` token (1-char
    span), matching what :func:`refine_at` and :func:`case_split_at`
    return.

    Otherwise we insert a synthetic ``?`` at the cursor (truncating
    forward to the enclosing block end) and capture the goal text the
    checker prints when it reaches that hole. The returned
    ``Goal.range`` is then a degenerate range at the cursor.

    ``prelude`` matches the meaning in :func:`check`.
    """

    # Cursor on (or just past) an existing `?`?  Don't insert a
    # second one -- `_insert_hole` would emit `?\n?` which the parser
    # rejects (issue #341).
    existing_hole = _find_hole_at(content, pos)
    if existing_hole is not None:
        modified = content
        goal_range = existing_hole
        target = (existing_hole.start.line, existing_hole.start.column)
    else:
        inserted = _insert_hole(content, pos)
        if inserted is None:
            return None
        modified, hole_pos = inserted
        goal_range = Range(start=pos, end=pos)
        target = (hole_pos.line, hole_pos.column)

    result = _check_at_target(
        path, modified, target, prelude, remember=existing_hole is not None
    )
    if result.ok:
        # No PHole was hit -- the surrounding proof was already complete
        # without needing the inserted ?. Nothing to report.
        return None

    return _goal_from_exception(result.exception, goal_range)


def _insert_hole(content: str, pos: Position) -> Optional[tuple[str, Position]]:
    """Modify ``content`` so that the proof at ``pos`` halts on a ``?``.

    Strategy: find the byte offset for ``pos``, then scan forward
    tracking ``{``/``}`` depth. Truncate at whichever comes first:
    the closer of the enclosing case block (a ``}`` that would make
    the depth negative) or the proof body's ``end`` keyword (matched
    only at depth 0). Replace the dropped span with ``\\n?\\n`` so
    the parser sees a complete proof terminating at the hole.

    The depth tracker is what makes this work inside nested ``case``
    blocks: a naive "next ``end``" search would consume the case's
    own closing ``}`` and leave the parser with an unbalanced brace.

    Returns ``None`` when ``pos`` is out of range. Otherwise returns a
    tuple ``(modified, hole_pos)`` where ``hole_pos`` is the 1-indexed
    ``Position`` of the inserted ``?`` in ``modified`` -- callers use
    this to target that specific hole when running the proof checker.
    If no closer is found we append ``?`` at the cursor and leave the
    rest -- the parser may still error, in which case ``goal_at``
    returns ``None``.
    """
    offset = _line_col_to_offset(content, pos)
    if offset is None:
        return None

    before = content[:offset]
    after = content[offset:]
    cut = _find_block_end(after)
    if cut is None:
        modified = before + "\n?\n" + after
    else:
        modified = before + "\n?\n" + after[cut:]
    # The inserted `?` sits at offset len(before) + 1 (after the
    # leading "\n") in `modified`.
    line, col = _offset_to_line_col(modified, len(before) + 1)
    return (modified, Position(line=line, column=col))


@contextlib.contextmanager
def _target_hole(loc: tuple[int, int]) -> Iterator[None]:
    """Tell the proof checker to raise IncompleteProof only at ``loc``.

    ``loc`` is a (line, column) tuple matching the hole's lark
    ``Meta`` location. While the context is active, every other ``?``
    the checker encounters is treated as a successful proof of its
    goal, so the checker can keep going and reach the targeted hole
    in a multi-hole file. See ``flags.target_hole_location`` and the
    ``PHole`` arm of ``check_proof_of`` in ``proof_checker.py``.
    """
    import flags

    prev = flags.get_target_hole_location()
    flags.set_target_hole_location(loc)
    try:
        yield
    finally:
        flags.set_target_hole_location(prev)


def _find_block_end(s: str) -> Optional[int]:
    """Return the offset in ``s`` where the enclosing proof block closes.

    Tracks ``{``/``}`` depth from the start of ``s``. Stops at:
    - The first ``}`` that would make depth go negative (the closer
      of the block that encloses the cursor).
    - The first ``\\bend\\b`` keyword at depth 0 (the proof body
      terminator).

    Returns ``None`` if neither is found before EOF.
    """
    depth = 0
    i = 0
    n = len(s)
    while i < n:
        c = s[i]
        if c == "{":
            depth += 1
            i += 1
        elif c == "}":
            if depth == 0:
                return i
            depth -= 1
            i += 1
        elif depth == 0:
            m = _END_RE.match(s, i)
            if m:
                return m.start()
            i += 1
        else:
            i += 1
    return None


def _line_col_to_offset(content: str, pos: Position) -> Optional[int]:
    """Convert a 1-indexed (line, column) to a 0-indexed byte offset.

    Returns ``None`` when the position is past the end of the file.
    Columns past the end of a line clamp to the line's length.
    """
    if pos.line < 1 or pos.column < 1:
        return None
    lines = content.splitlines(keepends=True)
    if pos.line > len(lines):
        return None
    line_start = sum(len(line) for line in lines[: pos.line - 1])
    line = lines[pos.line - 1]
    # splitlines(keepends=True) keeps the trailing newline; clamp the
    # column to the line length minus that newline so we don't insert
    # past it.
    visible_len = len(line.rstrip("\r\n"))
    col = min(pos.column - 1, visible_len)
    return line_start + col


_END_RE = re.compile(r"\bend\b")
_IDENT_START_RE = r"[^\W\dλ₀₁₂₃₄₅₆₇₈₉]"
_IDENT_CONTINUE_RE = r"(?:[^\Wλ]|[₀₁₂₃₄₅₆₇₈₉!?'])*"
_HOLE_TOKEN_RE = re.compile(
    rf"(?<![^\Wλ])(?<![₀₁₂₃₄₅₆₇₈₉!?'])"
    rf"\?(?:{_IDENT_START_RE}{_IDENT_CONTINUE_RE})?"
)


def _goal_from_exception(
    exc: Optional[BaseException], goal_range: Range
) -> Optional[Goal]:
    """Parse an ``IncompleteProof`` message into a ``Goal``.

    The pipeline raises ``IncompleteProof`` from ``incomplete_error``
    with a message body of the form::

        incomplete proof
        Goal:
        \\t<formula>
        [<advice text -- may or may not start with "Advice:">]
        [Givens:
        \\t<label>: <formula>[,
        \\t<label>: <formula>]*]

    Formula AST objects always render to a single line, so we take the
    first non-blank line after ``Goal:`` as the formula and stop. The
    advice that follows is intentionally discarded -- callers that want
    advice can read ``Diagnostic.message`` from ``check`` instead.

    ``goal_range`` is the source range to attach to the returned
    :class:`Goal` -- typically the 1-char span of an existing ``?``
    token, or a degenerate range at the cursor when ``goal_at``
    inserted a synthetic hole.

    Returns ``None`` when the message doesn't match (e.g. the exception
    is something other than the goal-bearing PHole, like a parse error
    triggered by the inserted ``?`` ending up in a bad spot).
    """
    formula = getattr(exc, "formula", None)
    env = getattr(exc, "env", None)
    if formula is None or env is None:
        return None
    return Goal(
        formula=_term_tree(formula),
        givens=_givens(env, normalize=True),
        range=goal_range,
        formula_normalized=_normalized_tree(formula, env),
    )


def _givens(env: "Env", normalize: bool) -> tuple[Given, ...]:
    """The local givens of ``env``, most recent first, as the checker's
    ``Givens:`` list shows them. With ``normalize``, each also carries
    its auto-reduced form when that differs."""
    from abstract_syntax import ProofBinding, name2str

    return tuple(
        Given(
            name2str(name),
            _term_tree(b.formula),
            _normalized_tree(b.formula, env) if normalize else None,
        )
        for name, b in reversed(env.dict.items())
        if isinstance(b, ProofBinding) and b.local
    )


def _normalized_tree(
    formula: "Formula", env: "Env"
) -> Optional[TermTree]:
    """The auto-reduced form of ``formula`` (the shape the checker
    compares against), or ``None`` when reduction leaves it unchanged
    or fails."""
    try:
        reduced = formula.reduce(env)
    except Exception:
        return None
    return None if str(reduced) == str(formula) else _term_tree(reduced)


def _term_tree(
    node: "AST", constructors: frozenset[str] = frozenset()
) -> TermTree:
    """The :class:`TermTree` of ``node``: its printed text, with each
    child (see :func:`_tree_children`) placed at the first match of its
    own printed text, scanning left to right. A child whose text does
    not appear (or appears only inside an identifier) stays part of the
    parent's text. A reference to a name in ``constructors`` is a
    ``"Constructor"``."""
    from abstract_syntax import TermInst, VarRef

    # An instantiation that prints as its subject (inferred type
    # arguments) is invisible: its tree is the subject's, though it
    # stands for the instantiation (so a callee is still its call's
    # ``rator``).
    if isinstance(node, TermInst) and str(node) == str(node.subject):
        subject = _term_tree(node.subject, constructors)
        return TermTree(subject.kind, subject.parts, node)
    text = str(node)
    parts: list[Union[str, TermTree]] = []
    pos = 0
    for child in _tree_children(node):
        child_text = str(child)
        start = _token_find(text, child_text, pos)
        if start is None:
            continue
        if start > pos:
            parts.append(text[pos:start])
        parts.append(
            child if isinstance(child, TermTree)
            else _term_tree(child, constructors)
        )
        pos = start + len(child_text)
    if pos < len(text) or not parts:
        parts.append(text[pos:])
    # Variable references come in several internal classes
    # (``ResolvedVar``, ``OverloadedVar``, ...); clients just see "Var".
    if isinstance(node, VarRef):
        kind = "Constructor" if node.get_name() in constructors else "Var"
    else:
        kind = type(node).__name__
    return TermTree(kind, tuple(parts), node)


def _tree_children(node: "AST") -> Iterator[Union["AST", TermTree]]:
    """``node``'s children in printed order: its AST children in field
    order, looking inside lists and tuples, except that a call prints as
    ``f(a, b)`` (callee, then arguments) or with an operator before or
    between its arguments (``- a``, ``a + b``). An operator is a "Var"
    node of its displayed name, built here because the operator's own
    ``str()`` can differ (``operator +``)."""
    from dataclasses import fields

    from abstract_syntax import (
        AST, Call, is_infix_operator, is_prefix_operator,
        operator_display_name,
    )

    if isinstance(node, Call):
        op = None
        if is_infix_operator(node.rator) and len(node.args) >= 2 \
                or is_prefix_operator(node.rator) and len(node.args) == 1:
            op = TermTree("Var", (operator_display_name(node.rator),), node.rator)
        if op is None:
            yield node.rator
        for i, arg in enumerate(node.args):
            if op is not None and (i > 0 or len(node.args) == 1):
                yield op
            yield arg
        return

    def walk(value: object) -> Iterator["AST"]:
        if isinstance(value, AST):
            yield value
        elif isinstance(value, (list, tuple)):
            for v in value:
                yield from walk(v)

    for f in fields(node):
        if f.name not in ("location", "typeof"):
            yield from walk(getattr(node, f.name))


def _token_find(text: str, sub: str, pos: int) -> Optional[int]:
    """First index >= ``pos`` of ``sub`` in ``text`` that does not cut
    through an identifier (so the type ``Nat`` is not found inside the
    name ``Nat2``)."""
    def ident(c: str) -> bool:
        return c != "" and (c.isalnum() or c in "_'")

    if not sub:
        return None
    i = text.find(sub, pos)
    while i >= 0:
        before = text[i - 1] if i > 0 else ""
        after = text[i + len(sub)] if i + len(sub) < len(text) else ""
        if not (ident(sub[0]) and ident(before)) and not (
            ident(sub[-1]) and ident(after)
        ):
            return i
        i = text.find(sub, i + 1)
    return None


def definition_of(
    path: str, content: str, pos: Position, prelude: Sequence[str] = ()
) -> Optional[Location]:
    """Return the source location of the symbol under ``pos``.

    Walks the post-typecheck AST returned by ``check_file``, finds the
    ``Var`` whose source range contains ``pos``, takes its first
    (i.e. type-resolved) entry from ``resolved_names``, and looks up
    the matching declaration.  Cross-file references are followed
    through ``Import.ast`` (see :func:`_find_declaration`), so F12 on
    a name imported from the prelude or a user import resolves to the
    declaration site in that file.

    The returned ``Location``'s ``path`` is taken from the matched
    declaration's ``Meta.filename`` — for same-file matches this is
    ``path``; for cross-file matches it's the imported module's source
    path (e.g. ``lib/NatDefs.pf``).  Callers that turn this back into
    an LSP URI (the LSP server's ``on_definition``) need to be ready
    for a different file than the request URI.

    Returns ``None`` when there is no resolvable symbol at ``pos``
    (whitespace, keyword, unparseable region) or when the declaration
    can't be found anywhere reachable from the file's import graph.

    ``prelude`` matches the meaning in :func:`check`.
    """

    result = _check_file(path, content, prelude)
    if result.ast is None:
        return None

    target_name = _find_reference_at(result.ast, pos, path)
    if target_name is None:
        return None

    decl_meta = _find_declaration(result.ast, target_name)
    if decl_meta is None:
        return None

    # Prefer the meta's recorded source file when available: for
    # cross-file matches this is the imported module's path.  Falling
    # back to the request path keeps the behaviour consistent for
    # synthetic AST nodes whose meta lacks ``filename`` (e.g. test
    # fixtures built without a parser pass).
    resolved_path = getattr(decl_meta, "filename", None) or path
    return Location(path=resolved_path, range=_range_from_meta(decl_meta))


def list_symbols(
    path: str, content: str, prelude: Sequence[str] = ()
) -> list[SymbolInfo]:
    """Return all top-level declarations in ``content``.

    Used for editor outline views and the MCP ``list_symbols`` tool.
    Includes theorems, lemmas, functions, defines, unions, predicates,
    postulates, postulates, and imports; does not descend into nested
    definitions inside proofs. Uses the post-typecheck AST so signature
    text reflects type-checked formulas.

    ``prelude`` matches the meaning in :func:`check`. Symbols that
    come from prelude imports are *not* included in the result --
    only declarations in ``content`` itself.
    """

    from abstract_syntax import Import as _ImportNode

    result = _check_file(path, content, prelude)
    if result.ast is None:
        return []

    prelude_set = set(prelude)
    out: list[SymbolInfo] = []
    for stmt in result.ast:
        # Skip the auto-prepended prelude imports -- the user didn't
        # write them, so they shouldn't show up in the outline.
        if isinstance(stmt, _ImportNode) and stmt.name in prelude_set:
            continue
        info = _symbol_info_for(stmt, path)
        if info is not None:
            out.append(info)
    return out


def completions_at(
    path: str, content: str, pos: Position, prelude: Sequence[str] = (),
) -> tuple[CompletionCandidate, ...]:
    """Return completion candidates visible at ``pos``.

    Candidate set:

    1. Deduce keywords (always included): the static lists
       :data:`COMPLETION_KEYWORDS`, :data:`COMPLETION_CONSTANT_KEYWORDS`,
       :data:`COMPLETION_TYPE_KEYWORDS`.  Clients filter against the
       prefix the user is typing, so we always return the full set;
       the cost is fixed and cheap.
    2. Top-level names declared in ``content`` itself -- theorems,
       lemmas, postulates, defines, recursive functions, unions (plus
       their constructors), predicates (plus their introduction rules).
    3. Top-level names reachable through ``Import.ast`` -- the
       user-written imports plus the auto-prepended prelude.  Walks
       transitively so e.g. ``import Nat`` surfaces ``suc``, ``zero``,
       ``+``, ``length``, ... reached through Nat's barrel chain to
       NatDefs / NatAdd / ... .  Diamond imports are guarded by a
       visited-module set.

    Local bindings carried in the env at ``pos`` are surfaced too --
    proof labels (``assume H: P``) and term variables (``arbitrary
    x:T``) and anything else the proof checker has put into scope by
    the time the cursor's enclosing proof statement runs.  We get the
    env by inserting a synthetic ``?`` at the cursor (stripping any
    partial identifier the user is typing first) and reading
    ``IncompleteProof.env``.

    Hole-aware priority: when the cursor sits on (or immediately past)
    an existing ``?`` and the check returns both an env and a goal,
    any local label whose formula equals or implies the goal is
    emitted with ``priority=0``.  Everything else stays at the default
    ``priority=1``.  The LSP adapter encodes this in ``sortText`` so
    matching labels float to the top of the picker -- user pressing
    ``Ctrl+Space`` on a ``?`` sees the proof terms that can plausibly
    close it first.

    ``prelude`` matches the meaning in :func:`check`.

    Returns at minimum the keyword / constant / type set when nothing
    else parses -- those alone still beat the client's word-based
    fallback while the user is mid-edit.
    """
    out: list[CompletionCandidate] = []
    seen_labels: set[str] = set()

    def _add(cand: CompletionCandidate) -> None:
        if cand.label in seen_labels:
            return
        seen_labels.add(cand.label)
        out.append(cand)

    for kw in COMPLETION_KEYWORDS:
        _add(CompletionCandidate(label=kw, kind="keyword"))
    for kw in COMPLETION_CONSTANT_KEYWORDS:
        _add(CompletionCandidate(label=kw, kind="constant"))
    for kw in COMPLETION_TYPE_KEYWORDS:
        _add(CompletionCandidate(label=kw, kind="type"))

    # Top-level names first.  The env walk below dedups against
    # ``seen_labels``, so any name already surfaced as a constructor /
    # theorem / function / ... isn't re-emitted as a generic
    # ``variable`` -- the AST walk's kind is more specific.
    result = _check_file(path, content, prelude)
    if result.ast is not None:
        for cand in _collect_completion_names_from_ast(result.ast):
            _add(cand)

    env, goal = _completion_env_and_goal(path, content, pos, prelude)

    if env is not None:
        matching: set[str] = set()
        if goal is not None:
            try:
                matching = set(_matching_given_names(goal, env))
            except Exception:
                # Implication checks can raise on partially-populated
                # env state.  Treat any failure as "no boost" rather
                # than dropping local-binding candidates altogether.
                matching = set()
        for cand in _local_completion_candidates(env, seen=seen_labels):
            if cand.label in matching:
                cand = _bump_priority(cand, 0)
            _add(cand)

    return tuple(out)


def _completion_env_and_goal(
    path: str, content: str, pos: Position, prelude: Sequence[str],
) -> tuple[Optional["Env"], Optional["Formula"]]:
    """Return ``(env, goal)`` visible at ``pos``, or ``(None, None)``.

    Two paths:

    - Cursor on an existing ``?``: run :func:`check_file` on the
      original content with the hole targeted, read both fields off
      the ``IncompleteProof`` exception.
    - Anywhere else: scan backward over identifier characters to find
      the start of any partial identifier the user is typing, strip
      it, insert a synthetic ``?`` at the adjusted position, run
      :func:`check_file` against the modified content.  ``goal`` is
      returned alongside the env even though callers usually only
      care about it in the existing-hole case -- the synthetic-hole
      branch sets it to whatever goal happens to be visible at that
      point, which is fine for the matching-given priority boost.
    """

    existing = _find_hole_at(content, pos)
    if existing is not None:
        target = (existing.start.line, existing.start.column)
        result = _check_at_target(path, content, target, prelude)
        if result.ok:
            return (None, None)
        exc = result.exception
        return (getattr(exc, "env", None), getattr(exc, "formula", None))

    stripped = _strip_partial_word(content, pos)
    if stripped is None:
        return (None, None)
    adjusted_content, adjusted_pos = stripped
    inserted = _insert_hole(adjusted_content, adjusted_pos)
    if inserted is None:
        return (None, None)
    modified, hole_pos = inserted
    target = (hole_pos.line, hole_pos.column)
    result = _check_at_target(path, modified, target, prelude, remember=False)
    if result.ok:
        return (None, None)
    exc = result.exception
    return (getattr(exc, "env", None), getattr(exc, "formula", None))


def _is_completion_ident_char(c: str) -> bool:
    """True iff ``c`` is a continuation character of a Deduce
    identifier.  Mirrors the ``wordPattern`` in
    ``editor/vscode/language-configuration.json``: ASCII alphanumerics,
    underscore, prime, bang, query, and Unicode subscript digits
    ``₀-₉``.
    """
    if c.isalnum():
        return True
    if c in ("_", "'", "!", "?"):
        return True
    if "₀" <= c <= "₉":
        return True
    return False


def _strip_partial_word(
    content: str, pos: Position
) -> Optional[tuple[str, Position]]:
    """Return ``(content with partial word at pos removed, adjusted_pos)``.

    Scans backward from the cursor over identifier characters and
    drops them from the buffer, returning the adjusted ``Position``
    of the word's start.  When the cursor isn't sitting just after an
    identifier (blank line, between tokens) returns ``(content, pos)``
    unchanged.  ``None`` when ``pos`` is out of range.
    """
    offset = _line_col_to_offset(content, pos)
    if offset is None:
        return None
    word_start = offset
    while word_start > 0 and _is_completion_ident_char(content[word_start - 1]):
        word_start -= 1
    if word_start == offset:
        return (content, pos)
    stripped = content[:word_start] + content[offset:]
    prefix = content[:word_start]
    line_no = prefix.count("\n") + 1
    last_nl = prefix.rfind("\n")
    col = word_start - (last_nl + 1) + 1 if last_nl >= 0 else word_start + 1
    return (stripped, Position(line=line_no, column=col))


def _local_completion_candidates(
    env: "Env", seen: set[str]
) -> Iterator[CompletionCandidate]:
    """Yield :class:`CompletionCandidate` items for in-scope bindings
    in ``env`` whose base name isn't already in ``seen``.

    Walks ``env.dict`` for ``ProofBinding`` (kind ``"label"``) and
    ``TermBinding`` (kind ``"variable"``).  The ``local`` flag on
    ``TermBinding`` is *module visibility*, not lexical scope, so we
    can't use it to distinguish hypothesis-bound names like the ``n``
    from ``arbitrary n:Nat`` from imported top-level decls.  Instead we
    let the AST walker run first and pass its ``seen`` set in, so
    every top-level name (theorem / define / union / constructor /
    function / predicate / rule / imported lemma) is already in
    ``seen`` by the time we get here -- the env walk only contributes
    *new* names, which by elimination are lexically local.

    ``ProofBinding`` has a real lexical-scope marker (the existing
    ``local`` flag, set by ``declare_local_proof_var``); we use it as
    an extra correctness check, though in practice dedup against
    ``seen`` would catch the same cases.
    """
    from abstract_syntax import ProofBinding, TermBinding, base_name

    for unique_name, binding in env.dict.items():
        name = base_name(unique_name)
        if name in seen:
            continue
        if isinstance(binding, ProofBinding):
            if not binding.local:
                continue
            yield CompletionCandidate(
                label=name,
                kind="label",
                detail=f"{name}: {binding.formula}",
            )
        elif isinstance(binding, TermBinding):
            type_str = str(binding.typ) if binding.typ is not None else ""
            yield CompletionCandidate(
                label=name,
                kind="variable",
                detail=f"{name}: {type_str}" if type_str else None,
            )


def _bump_priority(cand: CompletionCandidate, priority: int) -> CompletionCandidate:
    """Return a copy of ``cand`` with ``priority`` overridden.
    ``CompletionCandidate`` is frozen, so we can't mutate in place.
    """
    return CompletionCandidate(
        label=cand.label,
        kind=cand.kind,
        detail=cand.detail,
        priority=priority,
    )


def _collect_completion_names_from_ast(
    ast_nodes: Sequence["Statement"],
    _seen: Optional[set[str]] = None,
) -> Iterator[CompletionCandidate]:
    """Yield a :class:`CompletionCandidate` per named top-level decl.

    Walks the user file's top-level statements plus ``Import.ast``
    chains (mirror of the descent used in :func:`_find_declaration`).
    Constructors inside ``Union.alternatives`` and introduction rules
    inside ``Predicate.rules`` are yielded as their own candidates so
    e.g. ``suc`` shows up alongside ``Nat`` in the completion list.

    ``_seen`` is the visited-module set used to break diamond imports;
    callers should leave it ``None``.
    """
    from abstract_syntax import (
        Define,
        GenRecFun,
        Import,
        Postulate,
        Predicate,
        RecFun,
        Theorem,
        Union,
        base_name,
    )

    if _seen is None:
        _seen = set()

    for stmt in ast_nodes:
        if isinstance(stmt, Theorem):
            label = base_name(stmt.name)
            yield CompletionCandidate(
                label=label,
                kind="lemma" if stmt.isLemma else "theorem",
                detail=f"{label}: {stmt.what}",
            )
        elif isinstance(stmt, Postulate):
            label = base_name(stmt.name)
            yield CompletionCandidate(
                label=label,
                kind="postulate",
                detail=f"{label}: {stmt.what}",
            )
        elif isinstance(stmt, Define):
            label = base_name(stmt.name)
            detail = f"define {label}: {stmt.typ}" if stmt.typ is not None else None
            yield CompletionCandidate(label=label, kind="define", detail=detail)
        elif isinstance(stmt, RecFun):
            label = base_name(stmt.name)
            yield CompletionCandidate(label=label, kind="function")
        elif isinstance(stmt, GenRecFun):
            # ``recfun'' -- the polymorphic-recursion form.  Same
            # surface as ``recursive''/`RecFun' for completion purposes
            # (it's a callable with a name); the AST class is
            # different to track type-parameter bookkeeping.
            label = base_name(stmt.name)
            yield CompletionCandidate(label=label, kind="function")
        elif isinstance(stmt, Union):
            yield CompletionCandidate(label=base_name(stmt.name), kind="union")
            for cons in stmt.alternatives:
                yield CompletionCandidate(
                    label=base_name(cons.name), kind="constructor"
                )
        elif isinstance(stmt, Predicate):
            yield CompletionCandidate(label=base_name(stmt.name), kind="predicate")
            for rule in stmt.rules:
                yield CompletionCandidate(label=base_name(rule.name), kind="rule")
        elif isinstance(stmt, Import) and stmt.ast:
            if stmt.name in _seen:
                continue
            _seen.add(stmt.name)
            yield from _collect_completion_names_from_ast(stmt.ast, _seen=_seen)


# ---------------------------------------------------------------------------
# Internals shared by definition_of and list_symbols
# ---------------------------------------------------------------------------


def _range_from_meta(meta: Meta) -> Range:
    """Convert a lark ``Meta`` (or compatible duck) to a ``Range``."""
    return Range(
        start=Position(line=meta.line, column=meta.column),
        end=Position(line=meta.end_line, column=meta.end_column),
    )


def _meta_contains(meta: Meta, pos: Position) -> bool:
    """Test whether 1-indexed ``pos`` falls inside the ``meta`` range.

    The range is inclusive-start, exclusive-end (matches lark's
    convention and the documented Range semantics).
    """
    if getattr(meta, "empty", True):
        return False
    after_start = (meta.line, meta.column) <= (pos.line, pos.column)
    before_end = (pos.line, pos.column) < (meta.end_line, meta.end_column)
    return after_start and before_end


def _find_reference_at(
    ast_nodes: Sequence["Statement"], pos: Position, path: str
) -> Optional[str]:
    """Locate the smallest reference node whose range contains ``pos``.

    Recognises term references (``Var``, with overload resolution via
    ``resolved_names[0]``) and proof references (``PVar``, whose
    ``name`` is already the chosen uniquified name post-uniquify).
    "Smallest" means the deepest match in the AST -- inner refs take
    precedence over enclosing constructs that happen to share a range.

    Only considers nodes whose ``location.filename`` matches ``path``.
    The post-typecheck AST is threaded with references back into
    imported library files (constructors, types, overload candidates),
    and those nodes carry the *library* file's line/column. Without
    this filter, a cursor in the user's file can spuriously match a
    library node whose range happens to overlap the same coordinates.

    Returns the resolved (uniquified) name, or ``None`` when no
    reference node contains ``pos``. The ``base_name`` of the return
    value is the user-visible identifier; the suffix is what
    ``_find_declaration`` matches against.
    """
    # Late import: lsp/query.py is the protocol-neutral surface, so we
    # don't pull in abstract_syntax until a query actually runs.
    from abstract_syntax import AST, PVar, VarRef

    best: list[Optional[str]] = [None]
    best_span: list[Optional[int]] = [None]

    def visit(node: "AST") -> None:
        if isinstance(node, VarRef):
            resolved = node.get_name()
        elif isinstance(node, PVar):
            resolved = node.name
        else:
            return
        meta = getattr(node, "location", None)
        if meta is None or not _meta_contains(meta, pos):
            return
        if not _meta_in_file(meta, path):
            return
        span = _meta_span(meta)
        if best_span[0] is None or span < best_span[0]:
            best_span[0] = span
            best[0] = resolved

    for top in ast_nodes:
        _walk_ast(top, visit, ast_class=AST)

    return best[0]


def _meta_in_file(meta: Meta, path: str) -> bool:
    """True iff ``meta``'s source file is ``path``.

    Compares the ``filename`` attribute the parsers stash on each
    ``Meta`` against ``path``. We accept a match when either the raw
    strings are equal or the resolved absolute paths agree, so a
    relative ``path`` from the caller still matches an absolute
    ``meta.filename`` from the parser (and vice versa). When neither
    side has a filename, fall back to permissive behaviour -- the
    pre-prelude code path didn't filter at all.
    """
    import os

    fname = getattr(meta, "filename", None)
    if not isinstance(fname, str) or fname == "???":
        # No reliable file info on this node. Don't reject -- some
        # synthetic nodes never get a filename, and rejecting them
        # outright would regress same-file lookups.
        return True
    if fname == path:
        return True
    try:
        return os.path.realpath(fname) == os.path.realpath(path)
    except (OSError, ValueError):
        return False


def _meta_span(meta: Meta) -> int:
    """Crude size measure for a ``Meta``; smaller wins ties in tree
    descent so inner nodes outrank enclosing ones."""
    line = int(meta.line)
    end_line = int(meta.end_line)
    column = int(meta.column)
    end_column = int(meta.end_column)
    if line == end_line:
        return end_column - column
    # Multi-line ranges are larger than any single-line range. Use a
    # huge per-line cost so we never pick a multi-line Var over a
    # single-line one that contains the cursor.
    return 10_000 * (end_line - line) + end_column


def _find_declaration(
    ast_nodes: Sequence["Statement"], target_name: str,
    _seen: Optional[set[str]] = None,
) -> Optional[Meta]:
    """Find a declaration whose uniquified ``name`` field equals
    ``target_name``.  Returns its ``Meta`` location, or ``None``.

    Walks top-level statements first, then descends into:

    - ``Union.alternatives`` — each ``Constructor`` carries its own
      uniquified name + ``Meta``, so F12 on ``suc`` from a
      ``case suc(n')`` pattern or a ``suc(n+m)`` expression resolves
      to the constructor's declaration line inside the ``union``
      block.
    - ``Predicate.rules`` — each introduction ``Rule`` likewise carries
      a uniquified name + ``Meta``, so F12 on a rule label inside a
      ``rule`` invocation jumps to the rule's declaration inside the
      ``predicate``/``relation`` block.
    - ``Import.ast`` — each ``Import`` (both user-written and prelude-
      injected) stashes the imported module's processed AST on the node
      itself.  Walking it gives us cross-file F12: a reference to a
      name declared in an imported module resolves to that file's
      Meta (whose ``filename`` field points at the source file).  The
      walk is transitive — ``Nat`` is a "barrel" module that imports
      ``NatDefs``, ``Base``, etc., so reaching the actual constructor
      declaration requires descending through the chain.

    ``_seen`` tracks already-visited module names so a diamond import
    (A → B, A → C, both → D) doesn't double-walk D's AST.  It's a
    private recursion parameter; callers should leave it ``None``.
    """
    from abstract_syntax import (
        Define,
        GenRecFun,
        Import,
        Postulate,
        PostulateFun,
        PostulateType,
        Predicate,
        RecFun,
        Theorem,
        Union,
    )

    if _seen is None:
        _seen = set()

    # ``GenRecFun'' (the ``recfun'' keyword -- polymorphic recursion)
    # uses a different AST class than ``RecFun'' (``recursive'') but
    # is structurally the same for F12 purposes: top-level name +
    # location.  Without it here, F12 on ``gcd'' / ``div_alt'' /
    # other ``recfun'' declarations returned None.
    decl_types = (Theorem, Postulate, PostulateType, PostulateFun, Define,
                  RecFun, GenRecFun, Union, Predicate)
    for stmt in ast_nodes:
        if isinstance(stmt, decl_types) and getattr(stmt, "name", None) == target_name:
            return cast(Meta, stmt.location)
        if isinstance(stmt, Union):
            for cons in stmt.alternatives:
                if getattr(cons, "name", None) == target_name:
                    return cast(Meta, cons.location)
        elif isinstance(stmt, Predicate):
            for rule in stmt.rules:
                if getattr(rule, "name", None) == target_name:
                    return cast(Meta, rule.location)
        elif isinstance(stmt, Import) and stmt.ast:
            if stmt.name in _seen:
                continue
            _seen.add(stmt.name)
            found = _find_declaration(stmt.ast, target_name, _seen)
            if found is not None:
                return found
    return None


def _walk_ast(
    node: "AST",
    visit: Callable[["AST"], None],
    ast_class: type["AST"],
    seen: Optional[set[int]] = None,
) -> None:
    """Recursively visit every AST descendant of ``node``.

    Uses dataclass reflection so we don't have to enumerate every
    concrete class. The ``seen`` set guards against shared sub-trees
    (e.g. the env reused across statements after type checking).
    """
    if seen is None:
        seen = set()
    nid = id(node)
    if nid in seen:
        return
    seen.add(nid)
    visit(node)

    from dataclasses import fields, is_dataclass

    if not is_dataclass(node):
        return
    for f in fields(node):
        value = getattr(node, f.name, None)
        if isinstance(value, ast_class):
            _walk_ast(value, visit, ast_class, seen)
        elif isinstance(value, (list, tuple)):
            for item in value:
                if isinstance(item, ast_class):
                    _walk_ast(item, visit, ast_class, seen)


def _symbol_info_for(stmt: "Statement", path: str) -> Optional[SymbolInfo]:
    """Build a ``SymbolInfo`` for a top-level statement, or ``None``
    if the node isn't a kind we surface (e.g. ``Auto``)."""
    from abstract_syntax import (
        Auto,
        Define,
        GenRecFun,
        Import,
        ObjectDecl,
        ObserverDecl,
        Postulate,
        Predicate,
        ProcDecl,
        RecFun,
        ResourceDecl,
        Theorem,
        Union,
        base_name,
    )

    location = Location(path=path, range=_range_from_meta(stmt.location))

    if isinstance(stmt, Theorem):
        kind = SymbolKind.LEMMA if stmt.isLemma else SymbolKind.THEOREM
        signature = f"{base_name(stmt.name)}: {stmt.what}"
    elif isinstance(stmt, Postulate):
        kind = SymbolKind.POSTULATE
        signature = f"{base_name(stmt.name)}: {stmt.what}"
    elif isinstance(stmt, Define):
        kind = SymbolKind.DEFINE
        ty_text = f": {stmt.typ}" if stmt.typ is not None else ""
        signature = f"define {base_name(stmt.name)}{ty_text}"
    elif isinstance(stmt, RecFun):
        kind = SymbolKind.FUNCTION
        params = ", ".join(str(p) for p in stmt.own_params())
        typarams = (
            f"<{', '.join(stmt.type_params)}>" if stmt.type_params else ""
        )
        where = f" {stmt.where} " if stmt.where else ""
        signature = (
            f"function {base_name(stmt.name)}{typarams}{where}({params}) -> {stmt.returns}"
        )
    elif isinstance(stmt, GenRecFun):
        # ``recfun'' -- the polymorphic-recursion form.  Same surface
        # as ``RecFun'' but parameter list is a list of (name, type)
        # tuples rather than parsed ``Param'' nodes.
        kind = SymbolKind.FUNCTION
        params = ", ".join(f"{base_name(n)}: {t}" for (n, t) in stmt.own_vars())
        typarams = (
            f"<{', '.join(stmt.type_params)}>" if stmt.type_params else ""
        )
        where = f" {stmt.where} " if stmt.where else ""
        signature = (
            f"function {base_name(stmt.name)}{typarams}{where}({params}) -> {stmt.returns}"
        )
    elif isinstance(stmt, Union):
        kind = SymbolKind.UNION
        typarams = (
            f"<{', '.join(stmt.type_params)}>" if stmt.type_params else ""
        )
        signature = f"union {base_name(stmt.name)}{typarams}"
    elif isinstance(stmt, Predicate):
        kind = SymbolKind.PREDICATE
        signature = f"{stmt.original_keyword} {base_name(stmt.name)}: {stmt.signature}"
    elif isinstance(stmt, Import):
        kind = SymbolKind.IMPORT
        signature = f"import {stmt.name}"
    elif isinstance(stmt, ObjectDecl):
        kind = SymbolKind.OBJECT
        typarams = (
            f"<{', '.join(base_name(t) for t in stmt.type_params)}>"
            if stmt.type_params else ""
        )
        signature = f"object {base_name(stmt.name)}{typarams}"
    elif isinstance(stmt, ProcDecl):
        kind = SymbolKind.PROC
        typarams = (
            f"<{', '.join(base_name(t) for t in stmt.type_params)}>"
            if stmt.type_params else ""
        )
        params = ", ".join(str(p) for p in stmt.params)
        ret = f" -> {stmt.return_type}" if stmt.return_type is not None else ""
        signature = f"proc {base_name(stmt.name)}{typarams}({params}){ret}"
    elif isinstance(stmt, ObserverDecl):
        kind = SymbolKind.OBSERVER
        typarams = (
            f"<{', '.join(base_name(t) for t in stmt.type_params)}>"
            if stmt.type_params else ""
        )
        params = ", ".join(str(p) for p in stmt.params)
        signature = (
            f"observer {base_name(stmt.name)}{typarams}({params}) -> {stmt.return_type}"
        )
    elif isinstance(stmt, ResourceDecl):
        kind = SymbolKind.RESOURCE
        typarams = (
            f"<{', '.join(base_name(t) for t in stmt.type_params)}>"
            if stmt.type_params else ""
        )
        params = ", ".join(str(p) for p in stmt.params)
        signature = f"resource {base_name(stmt.name)}{typarams}({params})"
    elif isinstance(stmt, Auto):
        # Auto declares an auto-rewrite rule and doesn't introduce a
        # named symbol of its own; skip it from the outline.
        return None
    else:
        return None

    return SymbolInfo(
        name=base_name(stmt.name) if hasattr(stmt, "name") else "",
        kind=kind,
        location=location,
        signature=signature,
    )


# ---------------------------------------------------------------------------
# refine_at -- Phase 4 / Step 15: hole refine
# ---------------------------------------------------------------------------
#
# Given a cursor on a `?` token, return a WorkspaceEdit that replaces
# the hole with a tactic skeleton chosen from the goal's shape. The
# adapters expose this as a code action (LSP) and as an MCP tool.
#
# Mechanism: the source already has a `?`, so re-running ``check_file``
# raises ``IncompleteProof`` at that hole. ``proof_checker.py`` stashes
# the goal AST and the type-checking env on the exception
# (``incomplete_error(..., formula=, env=)``), which we read here to
# select the template -- string-based shape detection isn't expressive
# enough for the reducible-equality case (``e1.reduce(env) ==
# e2.reduce(env)``).
#
# Multi-hole files: ``_target_hole`` (above) tells the checker to skip
# every ``?`` whose location doesn't match the cursor's hole, so the
# goal/env we read here is the one at the cursor specifically -- not
# whichever hole happens to come first in source order.


def refine_at(
    path: str, content: str, pos: Position, prelude: Sequence[str] = ()
) -> Union[WorkspaceEdit, UnsupportedRefineShape, None]:
    """Propose a refinement template for the hole at ``pos``.

    The cursor must sit on (or immediately adjacent to) a ``?`` token
    in the source. The template is selected based on the goal's shape:

    - ``true`` -> ``.``
    - ``P and Q [and R...]`` -> ``?, ?[, ?...]``
    - ``if P then Q`` -> ``assume H: P\\n?``
    - ``all x:T. body`` -> ``arbitrary x:T\\n?`` (one quantifier per
      invocation; nested quantifiers are refined in further steps)
    - ``some x:T. body`` -> ``choose ?\\n?``
    - reducible ``e1 = e2`` -> ``reflexive``
    - otherwise ``e1 R e2`` with R one of ``=``, ``≤``, ``<``, ``≥``, ``>``
      over a type that models ``LinearArith``, or ``e1 = e2`` over one
      that models ``CommSemiring`` -> ``algebra``

    Returns:

    - :class:`WorkspaceEdit` when a template applies.
    - :class:`UnsupportedRefineShape` when the cursor is on a real
      hole with a goal but the goal's shape isn't in the table above.
      The shape list is surfaced so the caller can decide what to try
      next without re-reading the docstring.
    - ``None`` when the cursor isn't on a ``?`` or the file has no
      incomplete proof at that hole.

    ``prelude`` matches the meaning in :func:`check`.
    """
    hole_range = _find_hole_at(content, pos)
    if hole_range is None:
        return None

    target = (hole_range.start.line, hole_range.start.column)
    result = _check_at_target(path, content, target, prelude)
    if result.ok:
        return None

    exc = result.exception
    formula = getattr(exc, "formula", None)
    env = getattr(exc, "env", None)
    if formula is None:
        return None

    template = _refine_template(formula, env)
    if template is None:
        return UnsupportedRefineShape(
            outcome="unsupported_shape",
            goal=str(formula),
            supported_shapes=REFINE_SUPPORTED_SHAPES,
        )

    return WorkspaceEdit(
        path=path, range=hole_range,
        new_text=_hole_text(content, hole_range, template),
    )


def _find_hole_at(content: str, pos: Position) -> Optional[Range]:
    """Return the source range of a ``?`` / ``?name`` token at ``pos``.

    The cursor may sit anywhere inside the token or just after it.
    When the cursor isn't on a token but the line contains one or more
    ``?`` tokens, snap to the closest one on that line -- a near-miss
    cursor shouldn't flip goal-driven MCP tools into browse mode
    (issue #903).  Returns ``None`` when no hole token is on the cursor
    or on the cursor's line.
    """
    offset = _line_col_to_offset(content, pos)
    if offset is None:
        return None
    same_line: list[tuple[int, int]] = []
    for match in _HOLE_TOKEN_RE.finditer(content):
        if match.start() <= offset <= match.end():
            return _range_for_offsets(content, match.start(), match.end())
        start_line, _ = _offset_to_line_col(content, match.start())
        if start_line == pos.line:
            same_line.append((match.start(), match.end()))
    if not same_line:
        return None
    start, end = min(same_line, key=lambda se: abs(se[0] - offset))
    return _range_for_offsets(content, start, end)


def _range_for_offsets(content: str, start: int, end: int) -> Range:
    """Return a 1-indexed Range for ``content[start:end]``."""
    start_line, start_col = _offset_to_line_col(content, start)
    end_line, end_col = _offset_to_line_col(content, end)
    return Range(
        start=Position(line=start_line, column=start_col),
        end=Position(line=end_line, column=end_col),
    )


def _char_range_at(content: str, offset: int) -> Range:
    """Return the 1-indexed Range covering exactly the character at ``offset``."""
    line, col = _offset_to_line_col(content, offset)
    return Range(
        start=Position(line=line, column=col),
        end=Position(line=line, column=col + 1),
    )


def _line_indent_at(content: str, pos: Position) -> str:
    """Return the leading whitespace of the source line containing ``pos``.

    "Whitespace" here means spaces and tabs only -- newlines aren't
    counted. Used to re-indent multi-line refactor templates so the
    inserted text matches the surrounding proof body's indentation
    instead of starting subsequent lines at column 0.
    """
    offset = _line_col_to_offset(content, pos)
    if offset is None:
        return ""
    line_start = content.rfind("\n", 0, offset) + 1
    indent_end = line_start
    while indent_end < len(content) and content[indent_end] in " \t":
        indent_end += 1
    return content[line_start:indent_end]


def _indent_continuation(template: str, indent: str) -> str:
    """Prefix every newline-introduced line in ``template`` with ``indent``.

    The first line is left alone -- it gets the indentation of the
    line containing the ``?`` it replaces, since the WorkspaceEdit
    inserts at that column. The continuation lines, by contrast, would
    naturally land at column 0 without this prefix; that's the bug
    issue #333 is about.

    No-op when ``indent`` is empty or the template has no newlines.
    """
    if not indent or "\n" not in template:
        return template
    return template.replace("\n", "\n" + indent)


def _hole_text(content: str, hole: Range, template: str) -> str:
    """``template`` as the text to put in place of the ``?`` at
    ``hole``: continuation lines indented like the hole's line, and, when
    the ``?`` is part of a larger step (an argument of ``apply ... to ?,
    ?``, a slot of ``?, ?``), in braces unless it is a single word, so
    that it stays one argument (``to conclude P by h, ?`` would read as
    ``by (h, ?)``). Not parentheses: a proof in parentheses at the start
    of a line, as in ``(conclude Q by h), ?``, doesn't parse."""
    template = _indent_continuation(template, _line_indent_at(content, hole.start))
    if _inside_step(content, hole) and re.search(r"[\s,]", template):
        return f"{{ {template} }}"
    return template


def _inside_step(content: str, hole: Range) -> bool:
    """Whether the ``?`` at ``hole`` is part of a larger step: there is
    other text on its line, besides the braces of a block it fills alone
    (``case [] { ? }``)."""
    start = _line_col_to_offset(content, hole.start)
    end = _line_col_to_offset(content, hole.end)
    if start is None or end is None:
        return False
    line_start = content.rfind("\n", 0, start) + 1
    line_end = content.find("\n", end)
    before = content[line_start:start].rstrip()
    after = (content[end:] if line_end < 0 else content[end:line_end]).lstrip()
    if before.endswith("{") and after.startswith("}"):
        return False
    return bool(before.strip() or after)


def _offset_to_line_col(content: str, offset: int) -> tuple[int, int]:
    """Inverse of ``_line_col_to_offset``: 0-indexed offset to 1-indexed (line, col)."""
    line = 1
    line_start = 0
    for i in range(offset):
        if content[i] == "\n":
            line += 1
            line_start = i + 1
    return (line, offset - line_start + 1)


def _refine_template(formula: "Formula", env: Optional["Env"]) -> Optional[str]:
    """Select a refinement template based on the goal AST.

    Imports the AST node classes lazily so this module's import-time
    cost stays minimal -- the same pattern the rest of ``query.py``
    uses for pipeline-level imports.
    """
    from abstract_syntax import (
        All, And, Bool, Call, IfThen, ModelBinding, Some, VarRef, base_name,
    )

    match formula:
        case Bool(_, _, True):
            return "."
        case And(_, _, args):
            return ", ".join(["?"] * len(args))
        case IfThen(_, _, prem, _conc):
            label = _fresh_assume_label(env)
            return f"assume {label}: {prem}\n?"
        case All(_, _, (x, ty), _, _body):
            return _arbitrary_steps([(f"{base_name(x)}:{ty}", formula.where)]) + "?"
        case Some(_, _, vars, _body):
            choices = ", ".join("?" for _ in vars)
            return f"choose {choices}\n?"
        # Match the operator at any stage of name resolution (`Var',
        # `OverloadedVar', or `ResolvedVar' all subclass `VarRef').
        # Mirrors the dispatch in `proof_checker.py' `PReflexive' after
        # the Var/ResolvedVar split (PR #330).
        case Call(_, _, rator, [lhs, rhs]) if (
            isinstance(rator, VarRef)
            and base_name(rator.get_name()) in ("=", "≤", "<", "≥", ">")
            and env is not None
        ):
            if rator.get_name() == "=":
                try:
                    if lhs.reduce(env) == rhs.reduce(env):
                        return "reflexive"
                except Exception:
                    # If reduction fails (e.g. a malformed env after a
                    # mid-check error), don't crash the editor request --
                    # just report "no template".
                    return None
            # A linear goal over a type that models LinearArith (#1189),
            # or an equation over one that models CommSemiring (#1190):
            # the goals `algebra` works on, provided lib/Linear.pf (whose
            # theorems are private, so its concept stands for it) or the
            # theorem it instantiates from lib/Ring.pf is in scope.
            names = {base_name(k) for k in env.dict}
            concepts = {c for c, thm in (("LinearArith", "LinearArith"),
                                         ("CommSemiring", "semiring_prove"))
                        if thm in names
                        and (c == "LinearArith" or rator.get_name() == "=")}
            if any(isinstance(b, ModelBinding)
                   and base_name(b.model.concept.concept) in concepts
                   and b.model.concept.type_args == [lhs.typeof]
                   for b in env.dict.values()):
                return "algebra"
            return None
    return None


def _fresh_assume_label(env: Optional["Env"]) -> str:
    """Return the lowest ``H<N>`` (N >= 1) not already bound in ``env``.

    Successive ``assume H1: ...``, ``assume H2: ...`` invocations
    keep climbing rather than collide -- otherwise repeatedly
    refining nested implications produces several ``assume H: ...``
    lines in a row, which Deduce accepts (with a warning) but
    confuses any subsequent proof step that names the hypothesis.

    Checks against the *base* names in ``env.dict`` so we look at
    pre-uniquification source-level identifiers, not the post-
    uniquify ``foo.42`` form. Falls back to ``"H1"`` when ``env``
    is None (the `IfThen` case is reachable today only via the
    `IncompleteProof` exception, so ``env`` is always non-None in
    practice; the guard is for defensive composition).
    """
    if env is None:
        return "H1"
    from abstract_syntax import base_name
    used_bases = {base_name(k) for k in env.dict.keys()}
    n = 1
    while f"H{n}" in used_bases:
        n += 1
    return f"H{n}"


# ---------------------------------------------------------------------------
# case_split_at -- Phase 4 / Step 16: case split on a named variable
# ---------------------------------------------------------------------------
#
# UX shape: cursor on a `?`, *plus* an explicit ``variable`` argument
# (the name of the in-scope variable to split on). The replacement
# target is the `?` the cursor sits on; the variable arg drives the
# template choice. This separation is what lets the editor binding
# read the variable name from the user (with completion against
# `splittable_vars_at`) before issuing the request -- the cursor's
# role is unambiguous.
#
# Mechanism: same trick as ``refine_at`` -- the cursor's `?` is what
# raises ``IncompleteProof``, and ``incomplete_error`` stashes the
# proof env on the exception (Step 15 plumbing). We read that env to
# look up ``variable``'s binding and render the case skeleton against
# ``Union.alternatives`` or ``Or.args``.


def case_split_at(
    path: str, content: str, pos: Position,
    variable: str,
    prelude: Sequence[str] = (),
) -> Optional[WorkspaceEdit]:
    """Generate a case-split skeleton for ``variable`` at the hole at ``pos``.

    The cursor must sit on (or immediately adjacent to) a ``?`` token;
    that ``?`` is the replacement target. The ``variable`` argument
    names an in-scope binding to split on:

    - a *term variable* whose type is a ``Union`` (or an instance of
      a parameterised union like ``List<T>``) -- yields a ``switch``
      skeleton with one ``case Cons(p1, ..., pN) { ? }`` per
      constructor.
    - a *proof variable* whose formula is ``Or(...)`` -- yields a
      ``cases`` skeleton with one ``case <fresh>: <disjunct> { ? }``
      per disjunct.

    Returns ``None`` when:

    - the cursor isn't on a ``?``,
    - the file has no incomplete proof at the cursor,
    - ``variable`` isn't bound at the hole,
    - or the binding's shape isn't a union / disjunction.

    For client-side completion of valid ``variable`` choices at a
    given cursor position, see :func:`splittable_vars_at`.
    """
    hole_range = _find_hole_at(content, pos)
    if hole_range is None:
        return None

    target = (hole_range.start.line, hole_range.start.column)
    result = _check_at_target(path, content, target, prelude)
    if result.ok:
        return None

    exc = result.exception
    env = getattr(exc, "env", None)
    if env is None:
        return None

    template = _case_split_template(variable, env)
    if template is None:
        return None

    return WorkspaceEdit(
        path=path, range=hole_range,
        new_text=_hole_text(content, hole_range, template),
    )


def splittable_vars_at(
    path: str, content: str, pos: Position, prelude: Sequence[str] = ()
) -> tuple[str, ...]:
    """Return base names of in-scope variables that case-split can target.

    Computes the env at the ``?`` token the cursor is on (via the
    same ``IncompleteProof``-based mechanism as ``case_split_at``),
    then walks the env for bindings whose shape supports a case
    split: term variables of ``Union`` type and proof variables of
    ``Or`` formulas.

    Used by editor clients to populate completion candidates when the
    user types ``C-c C-c`` and is prompted for a variable name.
    Returns an empty tuple when the cursor isn't on a ``?`` or no
    splittable variable is in scope. Names are deduplicated and
    sorted.
    """
    hole_range = _find_hole_at(content, pos)
    if hole_range is None:
        return ()

    target = (hole_range.start.line, hole_range.start.column)
    result = _check_at_target(path, content, target, prelude)
    if result.ok:
        return ()

    exc = result.exception
    env = getattr(exc, "env", None)
    if env is None:
        return ()

    return _splittable_vars(env)


def _splittable_vars(env: "Env") -> tuple[str, ...]:
    """Names of bindings whose ``case_split`` would succeed.

    Excludes constructor names: the env stores each union's
    constructor as a TermBinding of the union's type, structurally
    indistinguishable from a local variable like ``arbitrary x:N``.
    Splitting on a constructor name would just produce a redundant
    skeleton (``switch z { case z {...} case s(...) {...} }``), so
    we filter the constructor set out by walking every Union in the
    env up front.
    """
    from abstract_syntax import (
        Or, ProofBinding, TermBinding, TypeBinding, Union, VarRef, base_name,
        get_type_name,
    )

    # Collect constructor names from every union in scope.
    constructor_names = set()
    for unique, binding in env.dict.items():
        if isinstance(binding, TypeBinding) and isinstance(binding.defn, Union):
            for alt in binding.defn.alternatives:
                constructor_names.add(base_name(alt.name))

    seen = set()
    for unique in env.dict.keys():
        bname = base_name(unique)
        if bname in seen or bname in constructor_names:
            continue
        binding = env.dict[unique]
        if isinstance(binding, ProofBinding):
            if isinstance(binding.formula, Or):
                seen.add(bname)
        elif isinstance(binding, TermBinding):
            ty = binding.typ
            if ty is None:
                continue
            try:
                type_var = get_type_name(ty)
            except Exception:
                continue
            # Match any name-resolution stage: pre-uniquify ``Var',
            # post-uniquify ``OverloadedVar', or post-typecheck
            # ``ResolvedVar' -- all subclass ``VarRef'.  Pre-#330
            # this used ``isinstance(type_var, Var)' which only
            # caught the pre-uniquify form and silently dropped the
            # rest.
            if not isinstance(type_var, VarRef):
                continue
            type_binding = env.dict.get(type_var.get_name())
            if (
                isinstance(type_binding, TypeBinding)
                and isinstance(type_binding.defn, Union)
            ):
                seen.add(bname)
    return tuple(sorted(seen))


def _case_split_template(name: str, env: "Env") -> Optional[str]:
    """Render a switch/cases skeleton for the variable named ``name``.

    Looks up ``name`` in ``env`` by base name (the dict is keyed by
    post-uniquify names like ``foo.42``; the user types the source
    name ``foo``). Dispatches on the binding's kind:

    - ``ProofBinding`` whose formula is ``Or(...)`` -> ``cases``
    - ``TermBinding`` whose type resolves to a ``Union`` -> ``switch``

    Returns ``None`` for any other shape (built-in atom, function,
    non-disjunctive proof, etc.).
    """
    from abstract_syntax import (
        Or, ProofBinding, TermBinding, TypeBinding, Union, VarRef,
        get_type_name,
    )

    binding = _lookup(name, env)
    if binding is None:
        return None

    if isinstance(binding, ProofBinding):
        if isinstance(binding.formula, Or):
            return _cases_template(name, binding.formula, env)
        return None

    if isinstance(binding, TermBinding):
        # The variable's type may be a VarRef (named type), a TypeInst
        # (parameterised), or built-in (BoolType etc.). Walk to the
        # underlying type definition. ``VarRef'' covers pre-uniquify
        # ``Var'', post-uniquify ``OverloadedVar'', and post-typecheck
        # ``ResolvedVar'' (issue: PR #330 split these classes).
        ty = binding.typ
        if ty is None:
            return None
        try:
            type_var = get_type_name(ty)
        except Exception:
            return None
        if not isinstance(type_var, VarRef):
            return None
        type_binding = env.dict.get(type_var.get_name())
        if not isinstance(type_binding, TypeBinding):
            return None
        defn = type_binding.defn
        if isinstance(defn, Union):
            return _switch_template(name, defn, env)
        return None

    return None


def _cases_template(var_name: str, formula: "Or", env: "Env") -> str:
    """Render a ``cases <var> ...`` block for an ``Or`` formula.

    Each disjunct gets a fresh per-branch label so successive
    refinements inside the cases stay collision-free. The labels
    follow the same ``H<N>`` convention ``_fresh_assume_label`` uses.
    """
    from abstract_syntax import base_name
    used = {base_name(k) for k in env.dict.keys()}

    def fresh() -> str:
        n = 1
        while f"h{n}" in used:
            n += 1
        used.add(f"h{n}")
        return f"h{n}"

    args = formula.args
    case_lines = [
        f"  case {fresh()}: {arg} {{ ? }}" for arg in args
    ]
    return f"cases {var_name}\n" + "\n".join(case_lines)


def _switch_template(var_name: str, union_def: "UnionDecl", env: "Env") -> str:
    """Render a ``switch <var> { ... }`` block for a ``Union`` type.

    Each constructor's parameters get fresh names against the
    *enclosing* env -- but not against names introduced by *other*
    cases, since each ``case Cons(...) { ... }`` opens its own scope.
    Cases are emitted in the declaration order of
    ``union_def.alternatives``.
    """
    from abstract_syntax import base_name

    env_used = {base_name(k) for k in env.dict.keys()}

    case_lines: list[str] = []
    for alt in union_def.alternatives:
        cons_name = base_name(alt.name)
        # Reset per-case: each case body opens a new scope, so
        # naming conflicts only matter against the enclosing env
        # plus the other params of *this* case.
        used = set(env_used)
        params: list[str] = []
        # Use the first letter of each param's type as the name stem,
        # mirroring proof_advice/gen_custom_induction_advice.
        for i, p_ty in enumerate(alt.parameters):
            stem = _type_first_letter(p_ty)
            candidate = f"{stem}{i + 1}"
            n = 0
            while candidate in used:
                n += 1
                candidate = f"{stem}{i + 1}_{n}"
            used.add(candidate)
            params.append(candidate)
        if params:
            case_lines.append(
                f"  case {cons_name}({', '.join(params)}) {{ ? }}"
            )
        else:
            case_lines.append(f"  case {cons_name} {{ ? }}")
    return f"switch {var_name} {{\n" + "\n".join(case_lines) + "\n}"


def _type_first_letter(ty: "Type") -> str:
    """First letter of a type's printed form, lowercased.

    Mirrors the naming convention in ``proof_advice``: a parameter of
    type ``Nat`` becomes ``n1``, ``n2``, ...; ``List<T>`` -> ``l1``,
    etc. Falls back to ``"x"`` for types whose printer output starts
    with something non-alphabetic.
    """
    s = str(ty)
    for c in s:
        if c.isalpha():
            return c.lower()
    return "x"


# ---------------------------------------------------------------------------
# induction_skeleton_at -- Phase 4 / Step 17: induction over the goal
# ---------------------------------------------------------------------------
#
# Distinct from Step 16 (case split) in three ways:
#
# - It operates on the *goal* (an `all x:T. P(x)` quantifier) rather
#   than a named variable.  No `variable' parameter; the cursor on a
#   `?' is the only input.
# - The skeleton uses Deduce's `induction' keyword instead of `switch'
#   / `cases'.
# - For recursive constructor parameters (those of the union's own
#   type), each case gets `assume IH<N>: <body>[var := param]'
#   bindings -- the inductive hypothesis(es).
#
# Reuses the Step 15 plumbing: the cursor's `?' raises
# ``IncompleteProof'' and we read the goal AST + env off the
# exception.  Same single-theorem caveat as the rest of Phase 4.


def induction_skeleton_at(
    path: str, content: str, pos: Position, prelude: Sequence[str] = ()
) -> Optional[WorkspaceEdit]:
    """Generate an ``induction T`` skeleton for the goal at ``pos``.

    The cursor must sit on (or immediately adjacent to) a ``?`` token
    whose goal has the shape ``all x:T. P(x)`` where ``T`` is a Union
    with at least two alternatives.  The skeleton emits one
    ``case <Cons>(<params>) [assume IH<N>: ...] { ? }`` per
    constructor, in declaration order.  Recursive parameters (those
    of type ``T``) introduce ``IH<N>`` bindings whose formula is the
    goal body with the inducted variable substituted.

    Returns ``None`` when:

    - the cursor isn't on a ``?``,
    - the file doesn't reach an incomplete proof there,
    - the goal isn't a single ``all`` over a Union, or
    - the union has fewer than 2 alternatives (no induction to do).
    """
    hole_range = _find_hole_at(content, pos)
    if hole_range is None:
        return None

    target = (hole_range.start.line, hole_range.start.column)
    result = _check_at_target(path, content, target, prelude)
    if result.ok:
        return None

    exc = result.exception
    formula = getattr(exc, "formula", None)
    env = getattr(exc, "env", None)
    if formula is None or env is None:
        return None

    template = _induction_template(formula, env)
    if template is None:
        return None

    return WorkspaceEdit(
        path=path, range=hole_range,
        new_text=_hole_text(content, hole_range, template),
    )


@dataclass(frozen=True)
class GoalBinder:
    """A variable the goal at a hole binds up front (see
    :func:`goal_binders_at`): its name and type, and whether
    :func:`induction_at` can induct on it."""

    name: str
    type: str
    induction: bool


def goal_binders_at(
    path: str, content: str, pos: Position, prelude: Sequence[str] = ()
) -> tuple[GoalBinder, ...]:
    """The variables the goal at the hole at ``pos`` binds in its leading
    ``all``s, outermost first. Each can be made arbitrary
    (:func:`arbitrary_at`); one whose type is a union of two or more
    alternatives can be inducted on (:func:`induction_at`). Empty off a
    hole."""
    from abstract_syntax import base_name

    at = _hole_goal(path, content, pos, prelude)
    if at is None:
        return ()
    _, formula, env = at
    return tuple(
        GoalBinder(base_name(node.var[0]), str(node.var[1]), _induction_template(node, env) is not None)
        for node in _leading_alls(formula)
    )


def arbitrary_at(
    path: str, content: str, pos: Position, variable: str,
    prelude: Sequence[str] = (),
) -> Optional[WorkspaceEdit]:
    """``arbitrary`` for the variables the goal at the hole at ``pos``
    binds up front, up to and including ``variable``, then a ``?`` for
    what's left. ``None`` off a hole or when the goal doesn't bind
    ``variable`` up front."""
    from abstract_syntax import base_name

    found = _up_to(path, content, pos, variable, prelude)
    if found is None:
        return None
    hole_range, before, node, _ = found
    x, ty = node.var
    step = _arbitrary_steps(before + [(f"{base_name(x)}:{ty}", node.where)]) + "?"
    return WorkspaceEdit(path=path, range=hole_range, new_text=_hole_text(content, hole_range, step))


def induction_at(
    path: str, content: str, pos: Position, variable: str,
    prelude: Sequence[str] = (),
) -> Optional[WorkspaceEdit]:
    """``induction`` on ``variable``, one of the variables the goal at the
    hole at ``pos`` binds up front, after ``arbitrary`` for the ones bound
    before it: in ``all U:type, xs:List<U>. P``, inducting on ``xs``
    writes ``arbitrary U:type`` then the ``induction List<U>`` skeleton
    (:func:`induction_skeleton_at`). ``None`` off a hole, or when the goal
    doesn't bind ``variable`` up front or it can't be inducted on."""
    found = _up_to(path, content, pos, variable, prelude)
    if found is None:
        return None
    hole_range, before, node, env = found
    template = _induction_template(node, env)
    if template is None:
        return None
    return WorkspaceEdit(path=path, range=hole_range,
                         new_text=_hole_text(content, hole_range, _arbitrary_steps(before) + template))


def _arbitrary_steps(binders: list[tuple[str, Optional["WhereClause"]]]) -> str:
    """``arbitrary`` steps, each line ending in a newline, for ``binders``
    (``x:T`` with the where clause on it, if any): a where clause ends its
    step, since it comes after the last variable it constrains."""
    steps, group = "", []
    for binder, where in binders:
        group.append(binder)
        if where is not None:
            steps += f"arbitrary {', '.join(group)} {where}\n"
            group = []
    return steps + (f"arbitrary {', '.join(group)}\n" if group else "")


def _up_to(
    path: str, content: str, pos: Position, variable: str, prelude: Sequence[str]
) -> Optional[tuple[Range, list[tuple[str, Optional["WhereClause"]]], "All", "Env"]]:
    """The hole at ``pos``, the variables its goal binds up front before
    ``variable`` (as ``x:T``, with the where clause on each), the goal's
    ``all`` for ``variable`` (as it is once those are arbitrary) and the
    env; ``None`` off a hole or when the goal doesn't bind ``variable`` up
    front."""
    from abstract_syntax import base_name

    at = _hole_goal(path, content, pos, prelude)
    if at is None:
        return None
    hole_range, formula, env = at
    before: list[tuple[str, Optional["WhereClause"]]] = []
    for node in _leading_alls(formula):
        x, ty = node.var
        if base_name(x) == variable:
            return hole_range, before, node, env
        before.append((f"{base_name(x)}:{ty}", node.where))
    return None


def _hole_goal(
    path: str, content: str, pos: Position, prelude: Sequence[str]
) -> Optional[tuple[Range, "Formula", "Env"]]:
    """The hole at ``pos``, with its goal and env, if there is one."""
    from abstract_syntax import remove_mark

    hole_range = _find_hole_at(content, pos)
    if hole_range is None:
        return None
    exc = _check_at_hole(path, content, hole_range, prelude)
    formula = getattr(exc, "formula", None)
    env = getattr(exc, "env", None)
    if formula is None or env is None:
        return None
    return hole_range, remove_mark(formula), env


def _leading_alls(formula: "Formula") -> Iterator["All"]:
    """The ``all`` nodes ``formula`` starts with, one per variable, outermost
    first: ``all x, y. all z. P`` gives those of ``x``, ``y`` and ``z``.
    Each is the goal left after ``arbitrary`` for the ones before it: like
    the checker, re-head a block (``update_all_head``) when its first
    variable goes, so it still prints as ``all y. …``."""
    from abstract_syntax import All, where_body
    from proof_checker import update_all_head

    while isinstance(formula, All):
        yield formula
        s, _ = formula.pos
        formula = update_all_head(formula.body) if s != 0 else where_body(formula)


def _induction_template(formula: "Formula", env: "Env") -> Optional[str]:
    """Render an induction skeleton for ``formula``: ``induction T`` if
    it is ``all x:T. P(x)`` with T a multi-alternative union, and
    ``induction T1 and ... and Tn`` if it is ``(all x1:T1. P1) and ...``
    with each Ti a union. When plain induction on T gives no hypothesis
    for some part, as for ``Expr`` declared together with ``Stmt`` or a
    union nested in ``List<RTree>``, the skeleton proves the formula with
    one for each of the other types, ``?`` for now, then takes its first
    conjunct (#1489)."""
    from abstract_syntax import All, And, base_name
    from proof_checker import induction_types, union_of

    alls = formula.args if isinstance(formula, And) else [formula]
    if not all(isinstance(a, All) for a in alls):
        return None
    typs = [a.var[1] for a in alls]
    unions = [union_of(t, env) for t in typs]
    if any(u is None for u in unions):
        return None
    listed, missing = induction_types(typs, env)
    if missing is None:
        if len(alls) == 1 and len(unions[0].alternatives) < 2:
            # `induction' on a union with one alternative would just be
            # a no-op / direct proof.
            return None
        return _render_induction(alls, listed, env)
    if len(alls) > 1:
        return None
    env_used = {base_name(k) for k in env.dict.keys()}
    goals = [str(alls[0])] + [
        f"all {_fresh(_type_first_letter(t), env_used)}:{t}. ?" for t in listed[1:]]
    label = _fresh("joint", env_used)
    induction = _render_induction(alls, listed, env).replace("\n", "\n  ")
    return (f"have {label}: " + " and ".join(f"({g})" for g in goals)
            + f" by {{\n  {induction}\n}}\nconjunct 0 of {label}")


def _fresh(stem: str, used: set[str]) -> str:
    """``stem``, or ``stem`` with a number, not in ``used`` (then added)."""
    name, n = stem, 1
    while name in used:
        n += 1
        name = f"{stem}{n}"
    used.add(name)
    return name


def _render_induction(alls: list["All"], typs: list["Type"], env: "Env") -> str:
    """Build the ``induction T1 and ...\\n  case ... { ? }\\n  ...`` text
    for the types ``typs``, of which the first are those of the ``all``
    formulas ``alls``: a part whose type is one of those gets the
    induction hypothesis with its formula, one whose type is another of
    ``typs`` a bare label."""
    from abstract_syntax import ResolvedVar, TypeInst, base_name
    # `update_all_head' and `union_of' live in proof_checker; they're
    # pipeline-side helpers, not protocol-specific, so the
    # protocol-neutrality guard in this module's docstring isn't
    # broken by importing them.
    from proof_checker import union_of, update_all_head

    env_used = {base_name(k) for k in env.dict.keys()}

    case_lines: list[str] = []
    for typ in typs:
        union_def = union_of(typ, env)
        args = typ.arg_types if isinstance(typ, TypeInst) else []
        for alt in union_def.alternatives:
            cons_name = base_name(alt.name)
            used = set(env_used)
            params: list[tuple[str, Type]] = []  # (name, type) pairs for this case
            for i, (p_ty, inst_ty) in enumerate(zip(
                    alt.parameters,
                    alt.instantiate_parameters(union_def.type_params, args))):
                stem = _type_first_letter(p_ty)
                candidate = f"{stem}{i + 1}"
                n = 0
                while candidate in used:
                    n += 1
                    candidate = f"{stem}{i + 1}_{n}"
                used.add(candidate)
                params.append((candidate, inst_ty))

            if params:
                line = (
                    f"  case {cons_name}("
                    + ", ".join(p for p, _ in params)
                    + ")"
                )
            else:
                line = f"  case {cons_name}"

            # Parts of a listed type -> IH bindings.
            ih_clauses: list[str] = []
            for (p, p_ty) in params:
                if p_ty not in typs:
                    continue
                label = f"IH{len(ih_clauses) + 1}"
                goal = next((a for a in alls if a.var[1] == p_ty), None)
                if goal is None:
                    ih_clauses.append(label)
                    continue
                ih_var = ResolvedVar(p_ty.location, p_ty, p)
                ih_body = update_all_head(goal.body.substitute({goal.var[0]: ih_var}))
                ih_clauses.append(f"{label}: {ih_body}")
            if ih_clauses:
                line += " assume " + ", ".join(ih_clauses)

            line += " { ? }"
            case_lines.append(line)

    return "induction " + " and ".join(str(t) for t in typs) + "\n" \
        + "\n".join(case_lines)


# ---------------------------------------------------------------------------
# eliminate_at -- Phase 4 / Step 18: use-fact / hypothesis elimination
# ---------------------------------------------------------------------------
#
# Dual to Step 15 (refine).  Step 15 picks a template based on the
# *goal* shape (introduction); Step 18 picks based on a named
# *hypothesis* shape (elimination).
#
# UX shape: cursor on a `?', plus an explicit ``label'' argument
# naming the in-scope proof binding to use.  Same wire/transport
# pattern as Step 16 (case split): the editor binding fetches
# candidate labels via ``eliminable_vars_at'' and prompts via
# ``completing-read'' before issuing ``deduce/eliminateAt''.
#
# Templates by hypothesis shape (mirrors ``proof_use_advice'' in
# proof_checker.py):
#
# - ``H: true''         -> None ("the `true' fact is useless")
# - ``H: false''        -> ``H'' (discharges any goal)
# - ``H: P and Q''      -> ``have h1: P by conjunct 0 of H\nhave
#                            h2: Q by conjunct 1 of H\n?''
# - ``H: P or Q''       -> ``cases H\n  case h1: P { ? }\n
#                            case h2: Q { ? }''
# - ``H: if P then Q''  -> ``have h: Q by apply H to ?\n?'', or
#                            ``apply H to ?'' when Q is the goal
# - ``H: all x:T. P''   -> ``H[?, ?, ...]'' (or ``H<?, ?, ...>''
#                            for type-arg quantifiers)
# - ``H: some x:T. P''  -> ``obtain x1, ... where h: <body[subst]>
#                            from H\n?''
# - ``H: e1 = e2''      -> ``replace H\n?''


def eliminate_at(
    path: str, content: str, pos: Position,
    label: str,
    prelude: Sequence[str] = (),
) -> Optional[WorkspaceEdit]:
    """Generate a tactic that uses ``label'' to derive a new fact
    or to discharge the goal at the hole at ``pos``.

    The cursor must sit on (or immediately adjacent to) a ``?`` token;
    that ``?`` is the replacement target. ``label`` names an in-scope
    proof binding (a hypothesis introduced by ``assume`` or a
    theorem/lemma reference). The template is chosen from the
    binding's formula shape -- see the table at the top of this
    section.

    Returns ``None`` when:

    - the cursor isn't on a ``?``,
    - the file has no incomplete proof at the cursor,
    - ``label`` isn't bound at the hole, or
    - the binding's shape isn't in the supported template table
      (e.g. ``H: true`` -- usability nil).

    For client-side completion of valid ``label`` choices, see
    :func:`eliminable_vars_at`.
    """
    from abstract_syntax import IfThen, remove_mark

    hole_range = _find_hole_at(content, pos)
    if hole_range is None:
        return None

    exc = _check_at_hole(path, content, hole_range, prelude)
    if exc is None:
        return None
    env = getattr(exc, "env", None)
    if env is None:
        return None

    template = _eliminate_template(label, env)
    if template is None:
        return None
    binding = _lookup(label, env)
    goal = getattr(exc, "formula", None)
    if (isinstance(getattr(binding, "formula", None), IfThen) and goal is not None
            and remove_mark(goal) == binding.formula.conclusion):
        # It concludes the goal: `apply` proves it, leaving the premise.
        template = f"apply {label} to {_premise_args(binding.formula.premise, iter(()))}"
    elif template == f"replace {label}\n?":
        # When the rewrite proves the goal, end it with `.`: the checker
        # never reaches a `?` after a step that leaves `true`.
        tried = _try_step(path, content, hole_range, f"replace {label}", prelude)
        if isinstance(tried, tuple) and str(tried[1]) == "true":
            template = f"replace {label}."

    return WorkspaceEdit(
        path=path, range=hole_range,
        new_text=_hole_text(content, hole_range, template),
    )


def eliminable_vars_at(
    path: str, content: str, pos: Position, prelude: Sequence[str] = ()
) -> tuple[str, ...]:
    """Return base names of in-scope proof bindings that
    ``eliminate_at'' can target.

    Used by editor clients to populate completion candidates for the
    ``Eliminate on:'' prompt.  Includes labels for local hypotheses
    (introduced by ``assume''/``suppose''/``have'') whose formula
    matches one of the supported template shapes.  ``true''-shaped
    facts are filtered out (no useful template) but everything else
    is included; the client gets a wider candidate list at the cost
    of the rare "Eliminate produced no edit" round-trip.

    Empty when the cursor isn't on a ``?`` or no eliminable binding
    is in scope.  Names are sorted and deduplicated.
    """
    hole_range = _find_hole_at(content, pos)
    if hole_range is None:
        return ()

    exc = _check_at_hole(path, content, hole_range, prelude)
    if exc is None:
        return ()
    env = getattr(exc, "env", None)
    if env is None:
        return ()

    return _eliminable_vars(env)


def _eliminable_vars(env: "Env") -> tuple[str, ...]:
    """Names of local proof bindings whose ``eliminate'' would
    produce a meaningful edit."""
    from abstract_syntax import (
        Bool, ProofBinding, base_name,
    )

    seen = set()
    for unique, binding in env.dict.items():
        bname = base_name(unique)
        if bname in seen:
            continue
        if not isinstance(binding, ProofBinding):
            continue
        if not binding.local:
            # Skip theorem references: they're not what users mean
            # when they say "eliminate <label>".  Theorems are
            # invoked by name without completion in any case.
            continue
        formula = binding.formula
        # `true' is the one shape we filter out -- there's no
        # useful template for "use the `true' fact".
        if isinstance(formula, Bool) and formula.value is True:
            continue
        if _eliminate_template_for_formula(formula, binding_name=bname,
                                           env=env, dry_run=True) is None:
            continue
        seen.add(bname)
    return tuple(sorted(seen))


def _eliminate_template(label: str, env: "Env") -> Optional[str]:
    """Look up ``label'' in ``env'' and dispatch to the appropriate
    template.

    Returns ``None'' when the label isn't bound, isn't a proof
    binding, or its formula's shape isn't in the supported table.
    """
    from abstract_syntax import ProofBinding

    binding = _lookup(label, env)
    if not isinstance(binding, ProofBinding):
        return None
    return _eliminate_template_for_formula(
        binding.formula, binding_name=label, env=env, dry_run=False,
    )


def _eliminate_template_for_formula(
    formula: "Formula", binding_name: str, env: "Env", dry_run: bool
) -> Optional[str]:
    """Pick a template for ``formula''.

    ``binding_name'' is the user-facing name of the hypothesis (e.g.
    ``H1''); it appears in the rendered template.  ``dry_run'' is
    set by ``_eliminable_vars'' to detect "is there a template?"
    without paying the rendering cost; in that mode we just return
    a non-None sentinel string when the shape is supported.
    """
    from abstract_syntax import (
        All, And, Bool, Call, IfThen, Or, Some, VarRef,
    )

    if isinstance(formula, Bool):
        if formula.value is True:
            return None
        # `false' discharges any goal: replace ? with the label.
        return binding_name

    if isinstance(formula, And):
        if dry_run:
            return "and"
        return _eliminate_and(binding_name, formula, env)

    if isinstance(formula, Or):
        if dry_run:
            return "or"
        return _eliminate_or(binding_name, formula, env)

    if isinstance(formula, IfThen):
        if dry_run:
            return "if"
        return _eliminate_ifthen(binding_name, formula, env)

    if isinstance(formula, All):
        if dry_run:
            return "all"
        return _eliminate_all(binding_name, formula, env)

    if isinstance(formula, Some):
        if dry_run:
            return "some"
        return _eliminate_some(binding_name, formula, env)

    if (
        isinstance(formula, Call)
        and isinstance(formula.rator, VarRef)
        and formula.rator.get_name() == "="
        and len(formula.args) == 2
    ):
        if dry_run:
            return "eq"
        return f"replace {binding_name}\n?"

    return None


def _fresh_h_labels(env: "Env", count: int) -> list[str]:
    """Generate ``count`` fresh ``H<N>``-style labels not in env."""
    from abstract_syntax import base_name
    used = {base_name(k) for k in env.dict.keys()}
    out: list[str] = []
    n = 1
    for _ in range(count):
        while f"H{n}" in used:
            n += 1
        out.append(f"H{n}")
        used.add(f"H{n}")
        n += 1
    return out


def _eliminate_and(label: str, formula: "And", env: "Env") -> str:
    """``have h1: P by conjunct 0 of H\\nhave h2: Q by conjunct 1
    of H\\n?'' (``conjunct`` counts from 0)."""
    labels = _fresh_h_labels(env, len(formula.args))
    lines = [
        f"have {h}: {arg} by conjunct {i} of {label}"
        for i, (h, arg) in enumerate(zip(labels, formula.args))
    ]
    lines.append("?")
    return "\n".join(lines)


def _eliminate_or(label: str, formula: "Or", env: "Env") -> str:
    """``cases H\\n  case h1: P { ? }\\n  case h2: Q { ? } ...''"""
    from abstract_syntax import base_name

    used = {base_name(k) for k in env.dict.keys()}

    def fresh_lower() -> str:
        n = 1
        while f"h{n}" in used:
            n += 1
        used.add(f"h{n}")
        return f"h{n}"

    case_lines = [
        f"  case {fresh_lower()}: {arg} {{ ? }}" for arg in formula.args
    ]
    return f"cases {label}\n" + "\n".join(case_lines)


def _eliminate_ifthen(label: str, formula: "IfThen", env: "Env") -> str:
    """``have h: Q by apply H to ?\\n?'' with one ``?'' per conjunct of
    the premise."""
    h = _fresh_h_labels(env, 1)[0]
    args = _premise_args(formula.premise, iter(()))
    return f"have {h}: {formula.conclusion} by apply {label} to {args}\n?"


def _eliminate_all(label: str, formula: "All", env: "Env") -> str:
    """``H[?, ?, ...]'' (term args) or ``H<?, ?, ...>'' (type args).

    Handles a single all-block: ``all x:T1, y:T2. P'' yields
    ``H[?, ?]''.  Separate blocks (``all x:T1. all y:T2. P'')
    instantiate one at a time -- the user can chain.
    """
    from abstract_syntax import TypeType

    vars_in_block = _block_vars(formula)
    if not vars_in_block:
        return f"{label}[?]"

    has_type_param = any(isinstance(ty, TypeType) for _, ty in vars_in_block)
    open_b, close_b = ("<", ">") if has_type_param else ("[", "]")
    placeholders = ", ".join(["?"] * len(vars_in_block))
    return f"{label}{open_b}{placeholders}{close_b}"


@dataclass(frozen=True)
class InstantiationVar:
    """A variable of an ``all`` given's first block (see
    :func:`instantiation_vars_at`): its name, its type, and values worth
    suggesting for it."""

    name: str
    type: str
    suggestions: tuple[str, ...]


def instantiation_vars_at(
    path: str, content: str, pos: Position, label: str,
    prelude: Sequence[str] = (),
) -> tuple[InstantiationVar, ...]:
    """The variables to give values for, to use the ``all`` given
    ``label`` at the hole at ``pos`` (:func:`instantiate_at`). Each
    comes with suggestions: the goal's subterms of its type that are in
    scope at the hole, shortest first, then the variables in scope of
    its type.

    Empty off a hole, when ``label`` isn't a local ``all`` given, or
    when its first block binds a type (``all T:type``)."""
    from abstract_syntax import Term, TermBinding, TypeType, base_name, remove_mark

    hole_range = _find_hole_at(content, pos)
    if hole_range is None:
        return ()
    exc = _check_at_hole(path, content, hole_range, prelude)
    env = getattr(exc, "env", None)
    goal = getattr(exc, "formula", None)
    binding = None if env is None else _local_proof_binding(label, env)
    if env is None or binding is None:
        return ()
    block = _block_vars(binding.formula)
    if not block or any(isinstance(ty, TypeType) for _, ty in block):
        return ()

    def subterms(tree: TermTree) -> Iterator[TermTree]:
        yield tree
        for part in tree.parts:
            if isinstance(part, TermTree):
                yield from subterms(part)

    found = [] if goal is None else [
        (str(node), node.ast) for node in subterms(_term_tree(remove_mark(goal)))
        if isinstance(node.ast, Term) and node.ast.typeof is not None
        and node.ast.free_vars() <= env.dict.keys()
    ]
    result = []
    for x, ty in block:
        suggestions: list[str] = []
        # Shorter subterms first: `ys` is likelier than `l2 ++ ys`.
        for text in sorted((text for text, term in found if term.typeof == ty), key=len) + [
            base_name(k) for k, b in env.dict.items()
            if isinstance(b, TermBinding) and b.local and b.typ == ty
        ]:
            if text not in suggestions:
                suggestions.append(text)
        result.append(InstantiationVar(base_name(x), str(ty), tuple(suggestions)))
    return tuple(result)


def instantiate_at(
    path: str, content: str, pos: Position, label: str,
    values: Sequence[str], prelude: Sequence[str] = (),
) -> Union[WorkspaceEdit, str, None]:
    """Use the ``all`` given ``label`` at the hole at ``pos`` with
    ``values`` for the variables of its first block: the edit putting
    ``have H: <formula> by label[values]`` before the ``?``, or the
    checker's message when the values don't check. ``None`` off a hole
    or when ``label`` isn't a local given.

    The formula is the checker's: ``have H: ? by label[values]`` is
    checked in place of the hole, and a ``have`` whose formula is ``?``
    proves what its reason does."""
    hole_range = _find_hole_at(content, pos)
    if hole_range is None:
        return None
    exc = _check_at_hole(path, content, hole_range, prelude)
    env = getattr(exc, "env", None)
    if env is None or _local_proof_binding(label, env) is None:
        return None
    h = _fresh_h_labels(env, 1)[0]
    reason = f"{label}[{', '.join(values)}]"
    start = _line_col_to_offset(content, hole_range.start)
    end = _line_col_to_offset(content, hole_range.end)
    assert start is not None and end is not None
    trial = _hole_text(content, hole_range, f"have {h}: ? by {reason}\n?")
    trial_content = content[:start] + trial + content[end:]
    records, result = _recorded_check(path, trial_content, prelude)
    first, last = (_offset_to_line_col(trial_content, start),
                   _offset_to_line_col(trial_content, start + len(trial)))

    def inserted(meta: object) -> bool:
        at = (getattr(meta, "line", 0), getattr(meta, "column", 0))
        return first <= at <= last

    # The `have` is the first step in the inserted text (a `{` may
    # come before it); an error there is about the values.
    haves = [r for r in records.values()
             if type(r.proof).__name__ == "PLet" and _meta_in_file(r.proof.location, path)
             and inserted(r.proof.location)]
    have = min(haves, key=lambda r: _meta_order(r.proof.location), default=None)
    errors = [e for e in result.errors or ()
              if type(e).__name__ != "IncompleteProof" and inserted(getattr(e, "location", None))]
    if errors:
        return getattr(errors[0], "message_body", None) or str(errors[0])
    if have is None or have.formula is None:
        return "the values don't check"
    return WorkspaceEdit(
        path=path, range=hole_range,
        new_text=_hole_text(content, hole_range, f"have {h}: {have.formula} by {reason}\n?"),
    )


def _lookup(name: str, env: "Env", kind: type = object) -> Any:
    """The binding (of ``kind``) that ``name`` refers to in ``env``: the
    newest with that base name, since a binding hides the ones declared
    before it (``env.dict`` is in declaration order). ``None`` if none."""
    from abstract_syntax import base_name

    return next((b for k, b in reversed(env.dict.items())
                 if base_name(k) == name and isinstance(b, kind)), None)


def _local_proof_binding(label: str, env: "Env") -> Optional["ProofBinding"]:
    """The local given ``label`` in ``env``, if any."""
    from abstract_syntax import ProofBinding

    binding = _lookup(label, env)
    return binding if isinstance(binding, ProofBinding) and binding.local else None


def _block_vars(formula: "Formula") -> list[tuple[str, "Type"]]:
    """The variables of ``formula``'s first ``all`` block, which one
    ``H[...]`` instantiates."""
    from abstract_syntax import All

    vars_in_block: list[tuple[str, Type]] = []
    cur: "Formula" = formula
    while isinstance(cur, All):
        x, ty = cur.var
        vars_in_block.append((x, ty))
        s, e = cur.pos
        if s == 0:
            # Last var in this block; following body is no longer an
            # All-of-the-same-block.
            break
        cur = cur.body
    return vars_in_block


def _eliminate_some(label: str, formula: "Some", env: "Env") -> str:
    """``obtain x1, ... where h: <body[subst]> from H\\n?''"""
    from abstract_syntax import ResolvedVar, base_name

    used = {base_name(k) for k in env.dict.keys()}
    fresh_witnesses: list[str] = []
    sub: dict[str, "Term"] = {}
    for (x, ty) in formula.vars:
        stem = _type_first_letter(ty)
        n = 1
        while f"{stem}{n}" in used:
            n += 1
        candidate = f"{stem}{n}"
        used.add(candidate)
        fresh_witnesses.append(candidate)
        sub[x] = ResolvedVar(ty.location, ty, candidate)

    new_body = formula.body.substitute(sub)

    h = None
    n = 1
    while f"H{n}" in used:
        n += 1
    h = f"H{n}"
    used.add(h)

    return (
        f"obtain {', '.join(fresh_witnesses)} where "
        f"{h}: {new_body} from {label}\n?"
    )


# ---------------------------------------------------------------------------
# fill_from_given_at -- issue #353: fill a hole with a matching given
# ---------------------------------------------------------------------------
#
# Sibling of ``eliminate_at''.  Where ``eliminate_at'' picks a template
# from the *shape* of a named hypothesis, ``fill_from_given_at'' picks
# by formula *equality*: the chosen given's formula must equal the goal,
# and the replacement is just ``conclude <goal> by <label>'' -- the same
# advice ``proof_advice'' in proof_checker.py emits when an exact match
# is in scope.
#
# The proof checker already does this matching internally (see
# proof_checker.py around line 893: it walks env.dict for ProofBindings
# whose formula equals the goal and offers a `conclude ... by ...'
# completion).  The LSP just surfaces it as an editor command.
#
# UX shape mirrors ``eliminate_at'': the editor binding fetches
# candidate labels via ``matching_givens_at'' and prompts via
# ``completing-read'' before issuing ``deduce/fillFromGivenAt''.


def fill_from_given_at(
    path: str, content: str, pos: Position,
    label: str,
    prelude: Sequence[str] = (),
) -> Optional[WorkspaceEdit]:
    """Fill the hole at ``pos`` with a proof drawn from ``label``.

    The cursor must sit on (or immediately adjacent to) a ``?`` token;
    that ``?`` is the replacement target.  ``label`` names an in-scope
    local proof binding whose formula equals (or implies) the goal at
    the hole.

    Template shape depends on the match kind:

    - **Exact** (``binding.formula == goal``): replaces ``?`` with just
      ``<label>``.  A bare proof term is valid in both statement and
      term positions, so this is the only shape that's safe inside a
      conjunction slot ``pf1, pf2``, the body of ``have ... by``, etc.
    - **Implies-only** (the binding's formula strictly implies the goal
      via ``check_implies``): replaces ``?`` with ``conclude <goal> by
      <label>``.  Statement-level shape; the verbose form lets the
      proof checker run its auto-rule normalisation.

    Returns ``None`` when:

    - the cursor isn't on a ``?``,
    - the file has no incomplete proof at the cursor,
    - ``label`` isn't bound at the hole,
    - the bound formula neither equals nor implies the goal, or
    - the bound formula isn't local (theorems are referred to by name
      directly, not via this command).

    For client-side completion of valid ``label`` choices, see
    :func:`matching_givens_at`.
    """
    hole_range = _find_hole_at(content, pos)
    if hole_range is None:
        return None

    exc = _check_at_hole(path, content, hole_range, prelude)
    if exc is None:
        return None
    env = getattr(exc, "env", None)
    goal = getattr(exc, "formula", None)
    if env is None or goal is None:
        return None

    template = _fill_from_given_template(label, goal, env)
    if template is None:
        return None

    return WorkspaceEdit(
        path=path, range=hole_range,
        new_text=_hole_text(content, hole_range, template),
    )


def matching_givens_at(
    path: str, content: str, pos: Position, prelude: Sequence[str] = ()
) -> tuple[str, ...]:
    """Return base names of in-scope local proof bindings whose
    formula equals the goal at the hole at ``pos``.

    Used by editor clients to populate completion candidates for the
    ``Fill from given:'' prompt.  Empty when the cursor isn't on a
    ``?``, the goal AST isn't available, or no local binding matches.
    Names are sorted and deduplicated.
    """
    hole_range = _find_hole_at(content, pos)
    if hole_range is None:
        return ()

    exc = _check_at_hole(path, content, hole_range, prelude)
    if exc is None:
        return ()
    env = getattr(exc, "env", None)
    goal = getattr(exc, "formula", None)
    if env is None or goal is None:
        return ()

    return _matching_given_names(goal, env)


def _implies(frm1: "Formula", frm2: "Formula") -> bool:
    """Side-effect-free wrapper around ``proof_checker.check_implies``.

    ``check_implies`` raises ``UserError`` (or ``MatchFailed``) on failure
    and prints when ``--verbose`` is set. Here we silence verbose
    temporarily and treat any exception as a negative answer, so this
    function can be used as a predicate inside candidate filters.
    """
    import flags
    from proof_checker import check_implies

    saved = flags.verbose
    flags.verbose = False
    try:
        check_implies(frm1.location, frm1, frm2)
        return True
    except Exception:
        return False
    finally:
        flags.verbose = saved


def _matching_given_names(goal: "Formula", env: "Env") -> tuple[str, ...]:
    """Names of local proof bindings that discharge ``goal``.

    Exact equality matches come first (alphabetical), followed by
    implies-only matches (alphabetical) -- the latter where the given's
    formula strictly implies the goal via ``proof_checker.check_implies``
    (handles ``Or`` introduction, ``And`` elimination, ``IfThen``
    covariance, ``All`` instantiation; see issue #361).
    """
    from abstract_syntax import ProofBinding, base_name

    exact: set[str] = set()
    implies: set[str] = set()
    for unique, binding in env.dict.items():
        if not isinstance(binding, ProofBinding):
            continue
        if not binding.local:
            continue
        name = base_name(unique)
        if binding.formula == goal:
            exact.add(name)
            implies.discard(name)
            continue
        if name in exact:
            continue
        if _implies(binding.formula, goal):
            implies.add(name)
    return tuple(sorted(exact)) + tuple(sorted(implies))


def _fill_from_given_template(label: str, goal: "Formula", env: "Env") -> Optional[str]:
    """Return a proof of ``goal`` using ``label`` when ``label`` names
    a local proof binding in ``env`` whose formula equals or implies
    ``goal``.

    Two template shapes:

    - **Exact match** (``binding.formula == goal``): returns just the
      bare label.  A bare proof term works as a proof in *both*
      statement position (top of a proof body, after ``assume``, ...)
      and term position (the slots of a conjunction ``pf1, pf2``, the
      body of ``have ... by``, an argument to ``apply``, ...).
      ``conclude <goal> by <label>`` would be syntactically rejected
      in term positions (``conclude`` is statement-level only), so the
      bare label is the only universally safe shape.
    - **Implies-only match** (``binding.formula`` strictly implies the
      goal via ``check_implies``; e.g. ``Or`` introduction, ``And``
      elimination): returns ``conclude <goal> by <label>``.  The
      verbose form lets the proof checker run its auto-rule
      normalisation, which a bare label wouldn't trigger.  This shape
      stays statement-level; users hitting it in a term position will
      need to wrap or restructure.  In practice exact matches dominate
      (the whole point of fill-from-given is that the formulas match),
      so the term-position breakage is mostly hypothetical.

    Returns ``None`` when the label isn't bound, isn't a local proof
    binding, or its formula neither equals nor implies the goal. The
    base-name match (rather than unique-name) mirrors
    :func:`_eliminate_template`. Implication checks use
    ``proof_checker.check_implies`` -- the same routine ``conclude ... by
    ...`` runs at proof-check time -- so any accepted label produces a
    template the proof checker will validate.
    """
    binding = _local_proof_binding(label, env)
    if binding is None:
        return None
    if binding.formula == goal:
        return label
    if _implies(binding.formula, goal):
        return f"conclude {goal} by {label}"
    return None


# ---------------------------------------------------------------------------
# preview_conclude_at -- issue #420: like ``fill_from_given_at`` but
# matches modulo auto-rule normalization.
# ---------------------------------------------------------------------------
#
# ``fill_from_given_at`` / ``matching_givens_at`` compare ``binding.formula``
# against the goal under ``check_implies`` directly. The proof checker's
# catch-all branch of ``check_proof_of`` (proof_checker.py, ~line 1870) does
# more: it calls ``.reduce(env)`` on both sides first, which applies the
# active ``auto`` rewrite rules. So the checker accepts a label whose
# formula becomes the goal *after* auto fires, but ``matching_givens_at``
# reports no match. Concrete example from PR #413: given
# ``mult_le: 2^a * 1 ≤ 2^a * 2^(b - a)`` and goal ``2^a ≤ 2^a * 2^(b - a)``,
# the goal and given differ by ``uint_mult_one: n * 1 = n`` (an auto rule),
# so they are equal post-reduce but unequal pre-reduce.
#
# ``preview_conclude_at`` reproduces the checker's reduce-then-implies
# step as a read-only preview, so an agent can confirm "this label
# discharges the goal once auto fires" before committing the edit.


def preview_conclude_at(
    path: str, content: str, pos: Position,
    label: str,
    prelude: Sequence[str] = (),
    # Any: MCP tool-result payload -- a discriminated dict whose value
    # types vary by ``outcome`` (str fields, ``label``, etc.); the
    # adapter serializes it straight to JSON.
) -> Optional[dict[str, Any]]:
    """Preview ``conclude <goal> by <label>`` modulo auto-rule
    normalization.

    The cursor must sit on (or immediately adjacent to) a ``?`` token.
    ``label`` names an in-scope local proof binding. Both the binding's
    formula and the goal are reduced via ``.reduce(env)`` -- which
    applies any active ``auto`` rewrites -- and then
    ``proof_checker.check_implies`` decides whether the (reduced)
    binding discharges the (reduced) goal. This mirrors the catch-all
    branch of the proof checker, so any label this preview reports as
    ``discharges`` would also validate when used as the proof body of
    a ``conclude ... by ...``.

    Returns ``None`` when the cursor isn't on a ``?`` or the file has
    no incomplete proof at that hole. Otherwise returns a dict whose
    ``outcome`` field discriminates:

    - ``{"outcome": "discharges", "goal_normalized": TermTree,
       "given_normalized": TermTree}`` -- the label's formula
       (post-reduce) implies the goal (post-reduce).

    - ``{"outcome": "no_match", "goal_normalized": TermTree,
       "given_normalized": TermTree, "reason": "<msg>"}`` -- the label
       is bound but its formula does not discharge the goal, even
       modulo auto.

    - ``{"outcome": "unbound", "label": "<name>"}`` -- ``label`` isn't
       bound at the hole.

    - ``{"outcome": "not_local", "label": "<name>"}`` -- ``label``
       refers to a non-local proof binding (a theorem reference).
       Theorem references are invoked by name in proof position
       directly, not via ``conclude ... by ...`` -- matching the
       filter already in :func:`fill_from_given_at`.
    """
    from abstract_syntax import ProofBinding

    hole_range = _find_hole_at(content, pos)
    if hole_range is None:
        return None

    exc = _check_at_hole(path, content, hole_range, prelude)
    if exc is None:
        return None
    env = getattr(exc, "env", None)
    goal = getattr(exc, "formula", None)
    if env is None or goal is None:
        return None

    binding = _lookup(label, env)
    if not isinstance(binding, ProofBinding):
        return {"outcome": "unbound", "label": label}
    if not binding.local:
        return {"outcome": "not_local", "label": label}

    from abstract_syntax import remove_mark

    given_red = binding.formula.reduce(env)
    goal_red = remove_mark(goal).reduce(env)

    if given_red == goal_red or _implies(given_red, goal_red):
        return {
            "outcome": "discharges",
            "goal_normalized": _term_tree(goal_red),
            "given_normalized": _term_tree(given_red),
        }

    return {
        "outcome": "no_match",
        "goal_normalized": _term_tree(goal_red),
        "given_normalized": _term_tree(given_red),
        "reason": (
            f"{label}: {given_red} does not imply {goal_red} "
            "(checked modulo auto-rule normalization)"
        ),
    }


# ---------------------------------------------------------------------------
# apply_at -- issue #402: forward `apply` preview tool
# ---------------------------------------------------------------------------
#
# Sibling to ``eliminate_at`` / ``fill_from_given_at``: simulates
# ``apply <theorem>[<args>] to ?`` against the goal at the cursor's
# hole and reports whether the apply would succeed, what conclusion it
# produces, and what premises the user would still have to discharge.
#
# Strategy: do the matching manually rather than splicing ``apply ...
# to ?`` and reading the result. Splicing looked simpler but suffers
# from a short-circuit in ``proof_checker.ModusPonens``: the inner
# ``?`` raises ``IncompleteProof`` *before* the apply's conclusion is
# compared with the outer goal, so a mismatched conclusion looks like
# success. Manual matching reproduces what the checker would do
# (``collect_all_if_then`` + ``formula_match``) and gives us full
# visibility into both the conclusion match and the premise.
#
# When ``args`` is non-empty, we splice ``define`` statements at the
# hole so the proof checker parses and type-checks the user-supplied
# arg expressions in the right scope (the variables ``arbitrary``-
# bound by the surrounding proof have to be visible). We then read the
# resulting term ASTs out of ``env`` and feed them to ``instantiate``.


def apply_at(
    path: str, content: str, pos: Position,
    theorem: str,
    args: Optional[Sequence[str]] = None,
    prelude: Sequence[str] = (),
    # Any: MCP tool-result payload -- a discriminated dict keyed on
    # ``outcome`` with heterogeneous values (rendered formulas, the
    # ``remaining_premises`` list, int counts); serialized to JSON.
) -> Optional[dict[str, Any]]:
    """Preview ``apply <theorem>[<args>] to ?`` at the cursor's hole.

    The cursor must sit on (or immediately adjacent to) a ``?`` token.
    ``theorem`` names an in-scope hypothesis, theorem, lemma, or
    postulate. ``args`` is the optional list of explicit term arguments
    instantiating the theorem's outermost ``all`` quantifiers --
    matching the ``theorem[arg, arg, ...]`` syntax. Each entry is the
    rendered text of a term (parsed in the scope at the hole, so
    ``arbitrary``-bound variables are visible).

    Returns ``None`` when the cursor isn't on a ``?`` or when the
    surrounding file fails to reach an ``IncompleteProof`` at the
    targeted hole (e.g. earlier parse / type errors). Otherwise returns
    a dict whose ``outcome`` field discriminates the shape:

    - ``{"outcome": "ok", "conclusion": TermTree,
       "remaining_premises": [TermTree, ...]}``
       The apply would succeed; ``conclusion`` is the goal at the hole
       (which the apply matched), and ``remaining_premises`` is the
       ordered list of obligations the user still has to prove. A
       conjunctive premise is split on top-level ``and`` so the list
       maps to what the user would put after ``to``.

    - ``{"outcome": "unifies_against", "goal": TermTree | None,
       "reason": "<message>"}``
       The conclusion did not match the goal, or instantiation could
       not deduce the all-bound variables. ``goal`` is ``None`` when
       ``args`` do not parse, since the check then stops before the
       hole.

    - ``{"outcome": "unbound", "theorem": "<name>"}``
       ``theorem`` is not in scope at the hole.

    - ``{"outcome": "arity_mismatch", "expected": N, "got": M}``
       Too many ``[args]`` were supplied for the theorem's outer
       quantifiers (``expected`` is the maximum acceptable count;
       ``got`` is ``len(args)``). Also returned without ``expected`` /
       ``got`` when ``theorem`` is not an implication at all.
    """
    hole_range = _find_hole_at(content, pos)
    if hole_range is None:
        return None

    from error import IncompleteProof

    # Splice ``define`` statements at the hole so user-supplied arg
    # expressions are parsed and type-checked in the surrounding
    # proof's scope. Without args we just check the file as-is.
    if args:
        run_path, run_content, target = _splice_apply_args(
            path, content, hole_range, args
        )
    else:
        run_path = path
        run_content = content
        target = (hole_range.start.line, hole_range.start.column)

    result = _check_at_target(
        run_path, run_content, target, prelude, remember=not args
    )
    if result.ok:
        return None

    exc = result.exception
    if not isinstance(exc, IncompleteProof):
        # Splicing a malformed arg expression can produce a UserError
        # at the synthetic ``define`` line. Surface it as a parse-of-
        # arg error rather than pretending the apply itself failed.
        if args:
            msg = getattr(exc, "message_body", None) or str(exc) or ""
            return {
                "outcome": "unifies_against",
                "goal": None,  # the check never reached the hole
                "reason": "could not parse args: " + msg.strip(),
            }
        return None
    goal = getattr(exc, "formula", None)
    env = getattr(exc, "env", None)
    if goal is None or env is None:
        return None

    # When ``args`` were spliced via ``define _apply_at_arg_N = <arg>``,
    # the goal printed by the checker is in terms of the synthetic
    # alias instead of the user's original term (e.g. ``_apply_at_arg_0``
    # in place of ``Q``). Render the goal with full reduction so the
    # user-visible string is unaffected by the splice.
    from abstract_syntax import set_reduce_all
    if args:
        _call_untyped(set_reduce_all, True)
        try:
            goal_for_display = goal.reduce(env)
        finally:
            _call_untyped(set_reduce_all, False)
    else:
        goal_for_display = goal

    from abstract_syntax import ProofBinding, TermBinding
    found = _lookup(theorem, env)
    if not isinstance(found, ProofBinding):
        return {"outcome": "unbound", "theorem": theorem}
    formula = found.formula

    # Resolve and apply each user-supplied arg by instantiating the
    # outermost ``All``-quantifier on the theorem formula.
    if args:
        from proof_checker import instantiate
        from abstract_syntax import All
        for i, raw_arg in enumerate(args):
            arg_key = _APPLY_AT_ARG_PREFIX + str(i)
            binding = _lookup(arg_key, env)
            if binding is None:
                return {
                    "outcome": "unifies_against",
                    "goal": _term_tree(goal_for_display),
                    "reason": "could not parse arg #" + str(i + 1)
                              + ": " + raw_arg,
                }
            if not isinstance(binding, TermBinding) or binding.defn is None:
                return {
                    "outcome": "unifies_against",
                    "goal": _term_tree(goal_for_display),
                    "reason": "arg #" + str(i + 1) + " is not a term: "
                              + raw_arg,
                }
            if not isinstance(formula, All):
                already_consumed = i
                return {
                    "outcome": "arity_mismatch",
                    "expected": already_consumed,
                    "got": len(args),
                }
            formula = _call_untyped(instantiate, formula.location, formula, binding.defn)

    return _apply_match_manual(formula, goal, env, goal_for_display)


_APPLY_AT_ARG_PREFIX = "_apply_at_arg_"


def _splice_apply_args(
    path: str, content: str, hole_range: Range, args: Sequence[str]
) -> tuple[str, str, tuple[int, int]]:
    """Splice ``define _apply_at_arg_N = <arg_N>`` statements before
    the hole and return ``(path, modified_content, target_pos)``.

    The new ``?`` ends up on the line after the last define so the
    surrounding proof body's indentation isn't disturbed.
    """
    start_off = _line_col_to_offset(content, hole_range.start)
    end_off = _line_col_to_offset(content, hole_range.end)
    assert start_off is not None and end_off is not None
    indent = _line_indent_at(content, hole_range.start)

    define_lines = "".join(
        f"define {_APPLY_AT_ARG_PREFIX}{i} = {raw}\n{indent}"
        for i, raw in enumerate(args)
    )
    splice_text = define_lines + "?"
    spliced = content[:start_off] + splice_text + content[end_off:]

    new_offset = start_off + len(splice_text) - 1
    new_line, new_col = _offset_to_line_col(spliced, new_offset)
    return path, spliced, (new_line, new_col)


def _apply_match_manual(
    formula: "Formula", goal: "Formula", env: "Env", shown_goal: "Formula"
    # Any: MCP tool-result payload -- discriminated dict (see apply_at).
) -> dict[str, Any]:
    """Compute the result of ``apply <formula> to ?`` against ``goal``.

    Mirrors what ``ModusPonens`` does in ``proof_checker``:

    - ``if P then C``: ``C`` must reduce to the goal; ``P`` is the
      premise the user still has to prove.
    - ``all xs. <body>``: collect outer ``all``-quantifiers and the
      ``(prem, conc)`` pairs of the body via ``collect_all_if_then``,
      then ``formula_match`` each conclusion against the goal to
      deduce the all-bound variables; substitute those back into the
      premise.
    - anything else: ``arity_mismatch`` -- the theorem isn't an
      implication.

    Reductions happen with ``reduce_all`` enabled so the synthetic
    ``define _apply_at_arg_N = <arg>`` bindings the splice introduces
    fold back to their definitions before the comparison.
    """
    from abstract_syntax import All, IfThen, formula_match, set_reduce_all
    from error import MatchFailed
    from proof_checker import collect_all_if_then

    location = formula.location

    _call_untyped(set_reduce_all, True)
    try:
        if isinstance(formula, IfThen):
            if formula.conclusion.reduce(env) == goal.reduce(env):
                premise = formula.premise.reduce(env)
                return {
                    "outcome": "ok",
                    "conclusion": _term_tree(shown_goal),
                    "remaining_premises": _split_premise_on_and(premise),
                }
            return {
                "outcome": "unifies_against",
                "goal": _term_tree(shown_goal),
                "reason": (
                    "the proved formula\n\t" + str(formula.conclusion)
                    + "\ndoes not match the goal\n\t" + str(shown_goal)
                ),
            }

        if isinstance(formula, All):
            try:
                vars, imps = _call_untyped(collect_all_if_then, location, formula, env)
            except Exception as e:
                msg = getattr(e, "message_body", None) or str(e) or ""
                return {
                    "outcome": "arity_mismatch",
                    "reason": msg.strip() if msg else (
                        "expected an if-then formula under "
                        "the all-quantifiers, not " + str(formula)
                    ),
                }
            reasons = []
            for prem, conc in imps:
                matching: dict[str, "Term"] = {}
                try:
                    _call_untyped(
                        formula_match,
                        location,
                        vars,
                        conc,
                        goal,
                        matching,
                        env,
                        numeric_literals=True,
                    )
                except MatchFailed as e:
                    reasons.append(str(e))
                    continue
                unmatched = [v for v in vars if v.name not in matching]
                if unmatched:
                    reasons.append(
                        "could not deduce instantiations for "
                        + ", ".join(str(v) for v in unmatched)
                    )
                    continue
                premise = prem.substitute(matching).reduce(env)
                return {
                    "outcome": "ok",
                    "conclusion": _term_tree(shown_goal),
                    "remaining_premises": _split_premise_on_and(premise),
                }
            return {
                "outcome": "unifies_against",
                "goal": _term_tree(shown_goal),
                "reason": (
                    "\n".join(reasons) if reasons
                    else "no quantified implication conclusion matched the goal"
                ),
            }

        return {
            "outcome": "arity_mismatch",
            "reason": "expected an if-then formula, not " + str(formula),
        }
    finally:
        _call_untyped(set_reduce_all, False)


def _split_premise_on_and(formula: "Formula") -> list[TermTree]:
    """If ``formula`` is a top-level conjunction, render each conjunct
    separately so the result maps to what the user would put after
    ``to`` (Deduce desugars ``to A, B`` into a tuple proof of an
    ``And``). Otherwise return a singleton list."""
    from abstract_syntax import And

    if isinstance(formula, And):
        return [_term_tree(arg) for arg in formula.args]
    return [_term_tree(formula)]


# ---------------------------------------------------------------------------
# hole_context_at -- Phase 5 / Step 1: rich context for the hole-fill sidecar
# ---------------------------------------------------------------------------
#
# Sibling to ``goal_at``: returns goal + givens for the cursor's hole,
# plus a list of theorems/lemmas/postulates visible at that hole (so
# the hole-fill sidecar can include them in the model prompt) and a
# stable fingerprint over goal+givens (so async callers can detect
# that the context has changed by the time a generated proof comes
# back). See docs/hole-fill-plan.md.


def hole_context_at(
    path: str,
    content: str,
    pos: Position,
    prelude: Sequence[str] = (),
    include_lemmas: bool = True,
) -> Optional[HoleContext]:
    """Return rich context for the ``?`` hole at ``pos``.

    Unlike :func:`goal_at`, this function does **not** synthesise a
    hole when the cursor is not on one; it returns ``None`` instead.
    The hole-fill sidecar only ever fires on an existing ``?``.

    The cursor must sit on (or one column past) a ``?`` token; uses
    the same per-cursor hole targeting machinery as :func:`refine_at`.
    Returns ``None`` when:

    - the cursor is not on a ``?``,
    - the file does not parse,
    - the targeted hole isn't reached by the checker (e.g. an earlier
      error short-circuits before ever hitting it),
    - the surfaced exception is not an ``IncompleteProof``-shaped one.

    ``include_lemmas`` toggles the lemma list. When ``False``, the
    returned ``HoleContext`` has ``lemmas_in_scope=()``. The lemma
    list is computed from the user's file (top-level theorems,
    lemmas, and postulates from ``content``) plus all prelude
    modules' uniquified ASTs -- not strictly scope-aware (a theorem
    defined later in the file is still surfaced), but a good
    approximation for the hole-fill prompt.

    The fingerprint is hex SHA-256 over ``goal + "\\n" + sorted
    "label: formula" lines``. Lemmas are deliberately excluded so
    that adding a new lemma between request and response doesn't
    invalidate an otherwise valid generated proof.
    """
    hole_range = _find_hole_at(content, pos)
    if hole_range is None:
        return None

    target = (hole_range.start.line, hole_range.start.column)
    result = _check_at_target(path, content, target, prelude)
    if result.ok:
        return None

    goal = _goal_from_exception(result.exception, hole_range)
    if goal is None:
        return None

    if include_lemmas:
        lemmas = _collect_lemmas_in_scope(result.ast, prelude)
    else:
        lemmas = ()

    fingerprint = _hole_fingerprint(goal)
    return HoleContext(
        hole_range=hole_range,
        goal=goal.formula,
        givens=goal.givens,
        lemmas_in_scope=lemmas,
        fingerprint=fingerprint,
    )


def _collect_lemmas_in_scope(
    ast_nodes: Optional[Sequence["Statement"]], prelude: Sequence[str]
) -> tuple[LemmaInfo, ...]:
    """Build the ``lemmas_in_scope`` tuple for :class:`HoleContext`.

    Walks two sources of top-level declarations:

    - ``ast_nodes`` -- the user file's post-typecheck AST. Skips the
      auto-prepended prelude ``Import`` nodes (they're not real
      declarations, just pointers). All declarations from the user's
      file are surfaced (including private ``lemma``s and
      private-visibility declarations) since they are in scope at
      the hole.
    - ``get_uniquified_modules()`` -- the post-uniquify ASTs of every
      module imported into the pipeline. We pull from each module
      named in ``prelude``, applying the same visibility filter as
      ``print_theorems_statement`` (only public declarations -- the
      same set that ends up in ``.thm`` files).

    Surfaces theorems, postulates, ``auto`` rules, and the full
    pretty-printed source of functions / defines / unions /
    predicates -- the same content the .thm files carry. The model
    sees, for each function, its full pattern-matching body, which
    is what teaches it how to ``expand`` calls correctly.

    Order is: user-file declarations first (in source order), then
    prelude declarations (grouped by module name in ``prelude`` order,
    in source order within each module). Duplicates are not deduped.
    """
    from abstract_syntax import (
        Import as _ImportNode,
        get_uniquified_modules,
    )

    out: list[LemmaInfo] = []

    if ast_nodes is not None:
        prelude_set = set(prelude)
        for stmt in ast_nodes:
            if isinstance(stmt, _ImportNode) and stmt.name in prelude_set:
                continue
            info = _lemma_info_for(stmt, public_only=False)
            if info is not None:
                out.append(info)

    if prelude:
        modules = get_uniquified_modules()
        for module_name in prelude:
            module_ast = modules.get(module_name)
            if module_ast is None:
                continue
            for stmt in module_ast:
                info = _lemma_info_for(stmt, public_only=True)
                if info is not None:
                    out.append(info)

    return tuple(out)


def _lemma_info_for(stmt: "Statement", public_only: bool = False) -> Optional[LemmaInfo]:
    """Build a :class:`LemmaInfo` from a top-level statement, or
    ``None`` if the node isn't surfaced (``Import``, etc.).

    The ``signature`` field carries the pretty-printed declaration
    in the same format as ``.thm`` files (see
    ``abstract_syntax.print_theorems_statement``):

      - Theorems / lemmas / postulates: ``name: formula``
      - Auto rules: ``auto NAME``
      - Functions / defines / unions / predicates: full
        ``pretty_print(0)`` source, including the body

    Multi-line for declarations with bodies; that's by design --
    the model needs to see the function body to know how
    ``expand fn`` will rewrite a call.

    When ``public_only`` is set, private theorems (``lemma``) and
    private-visibility declarations are skipped, matching what
    ``print_theorems`` writes to ``.thm``. The user's own file
    bypasses this filter (everything in the file is in scope).
    """
    from abstract_syntax import (
        Auto,
        Define,
        Postulate,
        Predicate,
        RecFun,
        Theorem,
        Union,
        base_name,
    )

    if isinstance(stmt, Theorem):
        if public_only and stmt.isLemma:
            return None
        kind = SymbolKind.LEMMA if stmt.isLemma else SymbolKind.THEOREM
        name = base_name(stmt.name)
        signature = f"{name}: {stmt.what}"
    elif isinstance(stmt, Postulate):
        kind = SymbolKind.POSTULATE
        name = base_name(stmt.name)
        signature = f"{name}: {stmt.what}"
    elif isinstance(stmt, Auto):
        kind = SymbolKind.OTHER  # no dedicated SymbolKind value for ``auto``
        # ``Auto.name`` is a ``Term`` (typically a ``Var``/``PVar``),
        # not a string -- ``base_name`` would crash on it.  ``str()``
        # gives the rendered identifier, which is what
        # ``print_theorems_statement`` writes to ``.thm`` too.
        name = str(stmt.name)
        signature = f"auto {name}"
    elif isinstance(stmt, (RecFun, Define, Union, Predicate)):
        # Allowlist of declaration kinds we surface.  ``Import`` is
        # also a ``Declaration`` subclass but isn't a definition
        # itself; ``GenRecFun`` is a niche generic-recursion form
        # that ``print_theorems_statement`` doesn't currently emit.
        if public_only and getattr(stmt, "visibility", "public") == "private":
            return None
        if isinstance(stmt, RecFun):
            kind = SymbolKind.FUNCTION
        elif isinstance(stmt, Define):
            kind = SymbolKind.DEFINE
        elif isinstance(stmt, Union):
            kind = SymbolKind.UNION
        else:
            kind = SymbolKind.PREDICATE
        name = base_name(str(stmt.name)) if getattr(stmt, "name", None) else ""
        signature = cast(str, _call_untyped(stmt.pretty_print, 0)).rstrip("\n")
    else:
        return None

    return LemmaInfo(
        name=name,
        kind=kind,
        signature=signature,
    )


def available_lemmas_at(
    path: str,
    content: str,
    pos: Position,
    query: Optional[str] = None,
    prelude: Sequence[str] = (),
    limit: int = 50,
) -> tuple[LemmaMatch, ...]:
    """Return ranked lemmas visible at ``pos``, best matches first.

    Driven by zero, one, or both of two signals:

    - The cursor sits on a ``?`` token: the goal at that hole defines
      the shape we're searching for.  ``available_lemmas_at`` extracts
      the goal text and uses its head operator and operator/function
      tokens for ranking.
    - ``query`` is given: a substring (matched against the rendered
      lemma signature) or a goal-shape pattern containing ``_``
      placeholders (each ``_`` matches any run of characters).

    When both are given they combine -- a lemma that matches the goal
    *and* the query ranks above one that matches only one.  When
    neither is given (off-hole exploration), every in-scope lemma is
    surfaced, ranked by module proximity (user-file first) then by
    name -- useful for "what's available here?" browsing without
    inserting a synthetic ``?``.

    The result is a tuple of :class:`LemmaMatch` ordered by descending
    ``relevance``; ties broken by name.  ``relevance`` is normalised
    so the best match in the set is ``1.0`` and others scale linearly.
    Only theorems, lemmas, and postulates are surfaced.

    The lemma set covers everything in scope at the cursor: the
    user-file's own declarations, the modules it explicitly
    ``import``s (transitively, through public imports), and any
    module named in ``prelude``.  Returns ``()`` only when the file
    produces no candidates at all, or when a given ``query`` matches
    nothing.
    """
    return _available_lemmas(path, content, pos, query, prelude, limit, None)


def _available_lemmas(
    path: str,
    content: str,
    pos: Position,
    query: Optional[str],
    prelude: Sequence[str],
    limit: int,
    subterm: Optional[Sequence[int]],
) -> tuple[LemmaMatch, ...]:
    """:func:`available_lemmas_at`; with ``subterm``, ranked against
    that subterm of the hole's goal (see :func:`lemmas_for_subterm`)."""

    hole_range = _find_hole_at(content, pos)
    goal_text: Optional[str] = None
    goal_ast: Optional["Formula"] = None
    env: Optional["Env"] = None
    if hole_range is not None:
        target = (hole_range.start.line, hole_range.start.column)
        result = _check_at_target(path, content, target, prelude)
        if not result.ok:
            goal = _goal_from_exception(result.exception, hole_range)
            if goal is not None:
                goal_text = str(goal.formula)
            exc = result.exception
            goal_ast = getattr(exc, "formula", None)
            env = getattr(exc, "env", None)
            if subterm is not None and goal_ast is not None:
                found = _subterm_at(_term_tree(goal_ast), subterm)
                if found is None:
                    return ()
                goal_text, goal_ast = str(found[0]), cast("Formula", found[0].ast)
        ast_nodes = result.ast
    else:
        if subterm is not None:
            return ()
        result = _check_file(path, content, prelude)
        ast_nodes = result.ast

    # A proof can't cite the theorem it's proving -- circularity --
    # so drop the enclosing theorem from candidates before ranking.
    # Applies in browse mode too: surfacing the theorem currently
    # being edited as a top recommendation reproduces the visible
    # weirdness from issue #903 (the user-file theorem ranks at 1.0
    # alongside browse-mode "alphabetical soup").
    exclude = _enclosing_theorem_name(ast_nodes, pos)
    candidates = _collect_lemma_candidates(
        path, ast_nodes, prelude, exclude_name=exclude
    )
    if not candidates:
        return ()

    given_pairs = _collect_local_givens(env)
    typed_by_name = _typed_formula_index(env)
    ranked = _rank_lemmas(
        candidates,
        goal_text,
        query,
        _module_for_path(path),
        goal_ast=goal_ast,
        env=env,
        given_pairs=given_pairs,
        typed_formula_by_name=typed_by_name,
    )
    if not ranked:
        return ()

    if limit > 0:
        ranked = ranked[:limit]
    return tuple(ranked)


def insert_lemma_at(
    path: str,
    content: str,
    pos: Position,
    name: str,
    prelude: Sequence[str] = (),
) -> Optional[WorkspaceEdit]:
    """Return a tier-aware ``WorkspaceEdit`` that references ``name`` at
    ``pos``.

    Template shape depends on how the lemma's conclusion relates to the
    current goal at the hole at ``pos`` -- the same tier classifier
    :func:`available_lemmas_at` uses to rank candidates (see
    :class:`LemmaMatch`). The four shapes:

    - **full** (conclusion unifies, every premise discharged by a local
      given): replaces ``?`` with ``conclude <goal> by apply <name> to
      <p1>, ..., <pN>`` -- or just ``conclude <goal> by <name>`` when
      the lemma has no premises.
    - **premises_remain** (conclusion unifies, some premises stay open):
      replaces ``?`` with ``apply <name> to ?`` -- one fresh ``?`` for
      the user to fill.
    - **rewrite_subterm** (equation lemma whose LHS/RHS matches a goal
      subterm): replaces ``?`` with ``replace <name>``.
    - **disjunctive_split** (disjunction lemma, optionally existential,
      one of whose equation disjuncts matches a goal subterm): replaces
      ``?`` with ``cases <name>``.
    - **none** (no tier match, or cursor not on a hole, or browse mode):
      inserts the bare ``<name>`` at ``pos`` (zero-width edit when not
      on a hole, otherwise replacing the ``?``).

    Tier is recomputed server-side from the current buffer, so callers
    don't have to round-trip it through the prior
    :func:`available_lemmas_at` response -- a buffer that changed
    between picker and insertion still produces a sensible template.

    Returns ``None`` when ``name`` is not in scope as a theorem, lemma,
    or postulate at ``pos``.
    """

    hole_range = _find_hole_at(content, pos)
    goal_text: Optional[str] = None
    goal_ast: Optional["Formula"] = None
    env: Optional["Env"] = None

    if hole_range is not None:
        target = (hole_range.start.line, hole_range.start.column)
        result = _check_at_target(path, content, target, prelude)
        if not result.ok:
            exc = result.exception
            goal = _goal_from_exception(exc, hole_range)
            if goal is not None:
                goal_text = str(goal.formula)
            goal_ast = getattr(exc, "formula", None)
            env = getattr(exc, "env", None)
        ast_nodes = result.ast
    else:
        result = _check_file(path, content, prelude)
        ast_nodes = result.ast

    candidates = _collect_lemma_candidates(path, ast_nodes, prelude)
    target_formula: Optional["Formula"] = None
    for info, formula, _module in candidates:
        if info.name == name:
            target_formula = formula
            break
    if target_formula is None:
        return None

    tier: Optional[str] = None
    discharged: tuple[tuple[str, str], ...] = ()
    instantiations: tuple[str, ...] = ()
    if goal_ast is not None and env is not None:
        # Classify with the type-checked formula, as the ranking does
        # (see ``_typed_formula_index``), so the step matches its tier.
        target_formula = _typed_formula_index(env).get(name, target_formula)
        given_pairs = _collect_local_givens(env)
        _score, tier, discharged, instantiations = _unify_score(
            target_formula, goal_ast, env, given_pairs
        )

    template = _insert_lemma_template(
        name, target_formula, tier, discharged, goal_text, instantiations
    )

    if hole_range is None:
        zero_range = Range(start=pos, end=pos)
        return WorkspaceEdit(path=path, range=zero_range, new_text=template)

    return WorkspaceEdit(
        path=path, range=hole_range,
        new_text=_hole_text(content, hole_range, template),
    )


@dataclass(frozen=True)
class LemmaPreview:
    """Result of :func:`preview_lemma_at`: what the step
    :func:`insert_lemma_at` makes at a hole would do.

    ``outcome`` is ``"ok"``, with ``goals`` the goals of the ``?``s the
    step leaves, in source order (none when it proves the goal), or
    ``"error"``, with the checker's ``message``. ``edit`` is the step
    either way. ``warnings`` are the checker's warnings about the step,
    which making it would leave in the file (#1242)."""

    outcome: str
    edit: WorkspaceEdit
    goals: tuple[TermTree, ...] = ()
    message: Optional[str] = None
    warnings: tuple[str, ...] = ()


def preview_lemma_at(
    path: str,
    content: str,
    pos: Position,
    name: str,
    prelude: Sequence[str] = (),
) -> Optional[LemmaPreview]:
    """Check the step :func:`insert_lemma_at` would put at the hole at
    ``pos`` before it's made: one check of the file with the step in
    place of the ``?``. ``None`` when ``pos`` isn't on a hole or
    ``name`` isn't in scope there."""
    from error import IncompleteProof
    from lsp.library import check_file

    hole = _find_hole_at(content, pos)
    if hole is None:
        return None
    edit = insert_lemma_at(path, content, pos, name, prelude=prelude)
    if edit is None:
        return None

    def message(exc: BaseException) -> str:
        return getattr(exc, "message_body", None) or str(exc)

    # A check that stops before the hole says nothing about the step.
    before = _check_at_hole(path, content, hole, prelude)
    if not isinstance(before, IncompleteProof):
        return LemmaPreview(
            "error", edit,
            message="the check stops before this hole"
            + ("" if before is None else ": " + message(before)),
        )
    start = _line_col_to_offset(content, edit.range.start)
    end = _line_col_to_offset(content, edit.range.end)
    assert start is not None and end is not None
    spliced = content[:start] + edit.new_text + content[end:]
    first = (edit.range.start.line, edit.range.start.column)
    last = _offset_to_line_col(spliced, start + len(edit.new_text))
    result = check_file(path, content=spliced, prelude=prelude, collect_errors=True)
    statement = next(
        (loc for loc in (getattr(s, "location", None) for s in result.ast or ())
         if loc is not None and not getattr(loc, "empty", True)
         and (loc.line, loc.column) <= first <= (loc.end_line, loc.end_column)),
        None,
    )
    def in_statement(loc: Optional[Meta]) -> bool:
        return statement is None or loc is None or getattr(loc, "empty", False) or (
            (statement.line, statement.column) <= (loc.line, loc.column)
            <= (statement.end_line, statement.end_column)
        )

    goals = []
    unfinished: Optional["Formula"] = None
    # What the step raised: the holes it leaves, a goal it leaves open
    # (reported at the end of the proof), and any error in its theorem,
    # which reached the hole before. Other holes, and errors in other
    # statements, are not its doing.
    for exc in result.errors or ():
        loc = getattr(exc, "location", None)
        if not isinstance(exc, IncompleteProof):
            if in_statement(loc):
                return LemmaPreview("error", edit, message=message(exc))
            continue
        formula = getattr(exc, "formula", None)
        if loc is None or formula is None or not in_statement(loc):
            continue
        if first <= (loc.line, loc.column) < last:
            goals.append(_term_tree(formula))
        elif spliced[_line_col_to_offset(spliced, Position(loc.line, loc.column)) or 0] != "?":
            unfinished = formula
    if unfinished is not None:
        # Leave a hole for what remains, as the subterm previews do
        # (inside the step's parentheses, if it has them).
        hole_line = f"\n{_line_indent_at(content, hole.start)}?"
        text = edit.new_text
        wrapped = _inside_step(content, hole) and text.startswith("(")
        text = f"{text[:-1]}{hole_line})" if wrapped else text + hole_line
        edit = WorkspaceEdit(path, edit.range, text)
        goals.append(_term_tree(unfinished))
    warnings = tuple(
        w.message_body for w in result.warnings
        if first <= (w.location.line, w.location.column) < last
    )
    return LemmaPreview("ok", edit, tuple(goals), warnings=warnings)


def _insert_lemma_template(
    name: str,
    formula: "Formula",
    tier: Optional[str],
    discharged: tuple[tuple[str, str], ...],
    goal_text: Optional[str],
    instantiations: tuple[str, ...] = (),
) -> str:
    """Pick the tactic-shape template for ``insert_lemma_at`` (issue #690).

    The tier picks the surrounding shape; ``discharged`` supplies the
    given labels for the ``full`` case; ``formula`` gives the premise
    structure, so ``premises_remain`` gets one ``?`` per premise (see
    :func:`_apply_template`).

    ``instantiations`` (issue #734) supplies the explicit ``[t1, ..., tN]``
    forall-instantiation suffix: when the unifier resolved every
    all-bound variable of the lemma, the splice writes
    ``name[t1, ..., tN]`` instead of bare ``name`` so the resulting
    ``apply ... to ?`` (or ``conclude``) elaborates with the right
    inner subgoal. Empty tuple ``()`` means either no forall to
    instantiate, or the unifier didn't resolve all vars. The
    ``rewrite_subterm`` (``replace``) tier is the exception: it always
    drops the suffix so the rewrite engine pattern-matches (issue #734).
    """
    name_inst = f"{name}[{', '.join(instantiations)}]" if instantiations else name
    if tier == "full":
        proof = _apply_template(
            name_inst, formula, [label for _, label in discharged]
        )
        if goal_text is not None:
            return f"conclude {goal_text} by {proof}"
        return proof
    if tier == "premises_remain":
        return _apply_template(name_inst, formula)
    if tier == "rewrite_subterm":
        # No instantiation suffix: ``replace`` pattern-matches the
        # equation across the goal, so a fixed ``[t1, ..., tN]`` splice
        # would only narrow the rewrite to one instance (issue #734).
        return f"replace {name}"
    if tier == "disjunctive_split":
        return f"cases {name_inst}"
    return name


def _apply_template(
    name: str, formula: "Formula", labels: Sequence[str] = ()
) -> str:
    """``apply`` ``name`` (a proof of ``formula``) to one argument per
    premise, so the user needn't remember the lemma's arity.

    Each ``if`` level takes its conjuncts comma-separated (``apply name
    to a, b``); curried ``if``s nest (``apply (apply name to a) to b``).
    Arguments come from ``labels`` in premise order, then ``?``. With no
    premises the result is bare ``name``.
    """
    from abstract_syntax import All, IfThen

    f = formula
    while isinstance(f, All):
        f = f.body
    args = iter(labels)
    proof = head = name
    while isinstance(f, IfThen):
        proof = f"apply {head} to {_premise_args(f.premise, args)}"
        head = f"({proof})"
        f = f.conclusion
    return proof


def _premise_args(premise: "Formula", args: Iterator[str]) -> str:
    """The ``to`` arguments for ``premise``: one per top-level conjunct,
    taken from ``args`` and then ``?``."""
    from abstract_syntax import And

    n = len(premise.args) if isinstance(premise, And) else 1
    return ", ".join(next(args, "?") for _ in range(n))


def _module_for_path(path: str) -> str:
    """Module name for the file at ``path`` -- the path's stem."""
    from pathlib import Path

    return Path(path).stem


def _enclosing_theorem_name(
    ast_nodes: Optional[Sequence["Statement"]], pos: Position
) -> Optional[str]:
    """Return the base name of the user-file ``Theorem`` whose body
    encloses ``pos``, or ``None`` when ``pos`` isn't inside one.

    Theorems don't nest at the top level, so the enclosing one is the
    last ``Theorem`` whose start ``location`` is strictly before
    ``pos`` and which has no later top-level statement starting at or
    before ``pos``. The intent is to skip the theorem currently being
    proved when surfacing lemmas at one of its holes -- the proof
    can't refer to itself. The strict comparison handles the edge
    case where ``pos`` sits exactly on the ``theorem`` keyword: the
    cursor isn't yet inside the proof body.
    """
    if ast_nodes is None:
        return None
    from abstract_syntax import Theorem, base_name

    enclosing: Optional[str] = None
    for stmt in ast_nodes:
        loc = getattr(stmt, "location", None)
        if loc is None or getattr(loc, "empty", True):
            continue
        if not _meta_at_or_before(loc, pos):
            # ``ast_nodes`` is in source order; no later sibling can be
            # at-or-before ``pos`` either.
            break
        if isinstance(stmt, Theorem) and _meta_strictly_before(loc, pos):
            enclosing = base_name(stmt.name)
        else:
            # Either a non-Theorem starts at-or-before pos (an earlier
            # Theorem closed before it, so pos is outside that
            # Theorem), or a Theorem starts exactly at pos (we're on
            # its ``theorem`` keyword, not yet inside its body).
            # Either way, reset.
            enclosing = None
    return enclosing


def _collect_lemma_candidates(
    path: str,
    ast_nodes: Optional[Sequence["Statement"]],
    prelude: Sequence[str],
    exclude_name: Optional[str] = None,
) -> tuple[tuple[LemmaInfo, "Formula", str], ...]:
    """Build the ranking input: theorems/lemmas/postulates with their
    formula AST and module of origin.

    Returns a tuple of ``(LemmaInfo, formula_ast, module)`` triples,
    drawn from:

    - The user file: one entry per ``Theorem``/``Postulate`` in source
      order, including private ones (everything in the file is in
      scope at a hole there).
    - Each module the user file explicitly ``import``s, and the
      transitive closure of those modules' public imports (matching
      what ``Import.collect_exports`` propagates): public theorems
      and postulates only, filtered through the import's
      ``using``/``hiding`` clause.
    - Each module named in ``prelude`` (public theorems/postulates
      only, matching ``print_theorems``' visibility filter).

    When ``exclude_name`` is set, any theorem/postulate with that
    base name is dropped from the user-file slice -- used to keep
    the theorem currently being proved out of the picker at one of
    its own holes.
    """
    from abstract_syntax import Import as _ImportNode, Postulate, Theorem

    out: list[tuple[LemmaInfo, "Formula", str]] = []
    seen_names: set[str] = set()
    seen_modules: set[str] = set()
    user_module = _module_for_path(path)
    # Prelude modules are collected separately, below.
    skip = set(prelude) | {user_module}

    if ast_nodes is not None:
        for stmt in ast_nodes:
            if isinstance(stmt, _ImportNode):
                if stmt.name in skip or stmt.name in seen_modules:
                    continue
                seen_modules.add(stmt.name)
                _collect_module_lemmas(out, seen_names, seen_modules, skip,
                                       stmt.ast, stmt.name, stmt)
                continue
            if not isinstance(stmt, (Theorem, Postulate)):
                continue
            info = _lemma_info_for(stmt, public_only=False)
            if info is None:
                continue
            if info.name in seen_names:
                continue
            if exclude_name is not None and info.name == exclude_name:
                continue
            seen_names.add(info.name)
            out.append((info, stmt.what, user_module))

    if prelude:
        out.extend(c for c in _prelude_lemma_candidates(prelude, user_module)
                   if c[0].name not in seen_names)
    return tuple(out)


def _collect_module_lemmas(
    out: list[tuple[LemmaInfo, "Formula", str]],
    seen_names: set[str],
    seen_modules: set[str],
    skip: set[str],
    module_ast: Optional[Sequence["Statement"]],
    module_name: str,
    importer: Optional["Import"],
) -> None:
    """Append the public theorems and postulates of ``module_ast`` to
    ``out``, following its public imports except those named in
    ``skip``, for :func:`_collect_lemma_candidates`."""
    from abstract_syntax import Import as _ImportNode, Postulate, Theorem

    if module_ast is None:
        return
    for stmt in module_ast:
        if importer is not None and not importer._filter_admits(stmt):
            continue
        if isinstance(stmt, (Theorem, Postulate)):
            info = _lemma_info_for(stmt, public_only=True)
            if info is not None and info.name not in seen_names:
                seen_names.add(info.name)
                out.append((info, stmt.what, module_name))
        elif isinstance(stmt, _ImportNode) and stmt.visibility == "public":
            if stmt.name in seen_modules or stmt.name in skip:
                continue
            seen_modules.add(stmt.name)
            _collect_module_lemmas(out, seen_names, seen_modules, skip,
                                   stmt.ast, stmt.name, stmt)


# The prelude's lemma candidates and each one's ``_formula_symbols``,
# which every lemma query used to rebuild (#1256): a single entry,
# ``(key, module ASTs, candidates, {id(formula): (formula, symbols)})``.
# It is reused while the uniquified prelude modules are the same
# objects, so restoring or reloading the post-prelude state rebuilds it.
_prelude_lemmas: Optional[tuple[
    tuple[object, ...],
    tuple[object, ...],
    tuple[tuple[LemmaInfo, "Formula", str], ...],
    dict[int, tuple["Formula", frozenset[str]]],
]] = None


def _prelude_lemma_candidates(
    prelude: Sequence[str], user_module: str,
) -> tuple[tuple[LemmaInfo, "Formula", str], ...]:
    """The public theorems and postulates of the ``prelude`` modules
    (matching ``print_theorems``' visibility filter), cached."""
    global _prelude_lemmas
    from abstract_syntax import get_uniquified_modules
    from flags import get_unique_names, get_verbose

    # The signatures are rendered text, so the display flags are part
    # of the key.
    key = (tuple(prelude), user_module, get_unique_names(), get_verbose())
    modules = get_uniquified_modules()
    asts = tuple(modules.get(m) for m in prelude)
    cached = _prelude_lemmas
    if cached is not None and cached[0] == key \
       and all(a is b for a, b in zip(cached[1], asts)):
        return cached[2]

    out: list[tuple[LemmaInfo, "Formula", str]] = []
    seen_names: set[str] = set()
    seen_modules: set[str] = set()
    skip = set(prelude) | {user_module}
    for module_name, module_ast in zip(prelude, asts):
        if module_name in seen_modules or module_ast is None:
            continue
        seen_modules.add(module_name)
        _collect_module_lemmas(out, seen_names, seen_modules, skip,
                               module_ast, module_name, None)
    candidates = tuple(out)
    symbols = {id(f): (f, _formula_symbols(f)) for _, f, _ in candidates}
    _prelude_lemmas = (key, asts, candidates, symbols)
    return candidates


def _cached_formula_symbols(formula: "Formula") -> frozenset[str]:
    """:func:`_formula_symbols`, from the prelude cache when ``formula``
    is a prelude lemma's."""
    if _prelude_lemmas is not None:
        hit = _prelude_lemmas[3].get(id(formula))
        if hit is not None and hit[0] is formula:
            return hit[1]
    return _formula_symbols(formula)


# Operator-like rator names whose appearance in a goal we can extract
# from rendered text.  Order is the precedence order used by Deduce's
# pretty printer (coarsely): the lowest-precedence operator that
# appears at depth 0 in a formula's text is its head.
_GOAL_HEAD_OPERATORS = (
    " iff ",
    " or ",
    " and ",
    " = ",
    " ≠ ",
    " ≤ ",
    " ≥ ",
    " < ",
    " > ",
    " + ",
    " - ",
    " * ",
    " ÷ ",
    " / ",
    " % ",
)


# Tokens that are language keywords / type names rather than the
# function/operator names we want to count for symbol overlap.
_GOAL_TOKEN_STOPWORDS = frozenset({
    "all", "some", "if", "then", "else", "and", "or", "not",
    "iff", "true", "false", "fun", "switch", "case", "where",
    "obtain", "from", "by", "have", "suppose", "assume",
    "lemma", "theorem", "proof", "end", "of", "in",
})


def _strip_outer_parens(text: str) -> str:
    """Strip a single pair of outer parens iff they are balanced and
    wrap the entire expression."""
    s = text.strip()
    while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
        depth = 0
        inner_min = 1
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i < len(s) - 1:
                    inner_min = 0
                    break
        if inner_min == 0:
            break
        s = s[1:-1].strip()
    return s


def _strip_outer_quantifiers(text: str) -> str:
    """Repeatedly strip leading ``all <bindings>. `` and ``if <p> then ``
    prefixes from rendered goal text, returning the conclusion body.

    Stops as soon as neither prefix matches.  Paren-aware: an ``all``
    or ``if`` inside parens at depth >0 is not a candidate."""
    s = _strip_outer_parens(text)

    while True:
        prev = s
        # all <bindings>. body
        if s.startswith("all "):
            dot = _find_top_level(s, ".")
            if dot is not None:
                s = s[dot + 1:].lstrip()
                s = _strip_outer_parens(s)
                continue
        # if <prem> then <conc>
        if s.startswith("if "):
            then_pos = _find_top_level(s, " then ")
            if then_pos is not None:
                s = s[then_pos + len(" then "):].lstrip()
                s = _strip_outer_parens(s)
                continue
        if s == prev:
            break
    return s


def _find_top_level(s: str, needle: str) -> Optional[int]:
    """Return the offset of ``needle`` at paren-depth 0 in ``s``, or
    ``None``.  Used to strip top-level binders from rendered goals."""
    depth = 0
    for i, ch in enumerate(s):
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif depth == 0 and s.startswith(needle, i):
            return i
    return None


def _goal_head_symbol(text: Optional[str]) -> Optional[str]:
    """Best-effort extraction of the head operator from rendered goal
    text.  Returns the operator with surrounding spaces stripped (e.g.
    ``"="``, ``"≤"``, ``"and"``), or ``None`` when no recognised
    operator appears at depth 0.

    For function-call goals (e.g. ``less(x, y)``), returns the
    function name."""
    if not text:
        return None
    s = _strip_outer_quantifiers(text)
    if not s:
        return None

    # Bare bool literal or identifier with nothing else: that's the head.
    for op in _GOAL_HEAD_OPERATORS:
        if _find_top_level(s, op) is not None:
            return op.strip()

    # Function call: ``name(...)`` at the top level.
    m = re.match(r"\s*([A-Za-z_][A-Za-z0-9_]*)\s*\(", s)
    if m:
        return m.group(1)

    # Negation prefix.
    if s.startswith("not "):
        return "not"

    return None


_TOKEN_RE = re.compile(
    r"[A-Za-z_][A-Za-z0-9_]*|[+\-*/%<>=≤≥≠÷]|and|or|iff|not"
)


def _goal_tokens(text: Optional[str]) -> frozenset[str]:
    """Operator and function-name tokens appearing in rendered goal
    text, with stopwords (binders, language keywords) and short
    identifiers (1 char) filtered out."""
    if not text:
        return frozenset()
    tokens = set()
    for raw in _TOKEN_RE.findall(text):
        if raw in _GOAL_TOKEN_STOPWORDS:
            continue
        if raw.isalpha() and len(raw) == 1:
            # Skip bare ``x``/``y``/``n``/``P``/``Q`` -- almost always
            # bound variables or schematic placeholders, not symbols
            # that distinguish lemmas.
            continue
        if raw.isdigit():
            continue
        tokens.add(raw)
    return frozenset(tokens)


def _formula_head_symbol(formula: "Formula") -> Optional[str]:
    """Head operator of a lemma's formula (peeling outer ``All`` and
    ``IfThen``).  Returns the rator's base name for a ``Call``, or a
    string token for non-Call shapes (``and``/``or``/``not``/etc.).
    Returns ``None`` for unsupported shapes."""
    from abstract_syntax import (
        All, And, Bool, Call, IfThen, Or, TermInst, VarRef, base_name,
    )

    f = formula
    while True:
        if isinstance(f, All):
            f = f.body
        elif isinstance(f, IfThen):
            f = f.conclusion
        else:
            break

    if isinstance(f, Call):
        rator = f.rator
        if isinstance(rator, TermInst):
            inner = getattr(rator, "subject", None)
            if isinstance(inner, VarRef):
                return cast(str, base_name(cast(str, inner.get_name())))
        if isinstance(rator, VarRef):
            return cast(str, base_name(cast(str, rator.get_name())))
        return None
    if isinstance(f, And):
        return "and"
    if isinstance(f, Or):
        return "or"
    if isinstance(f, Bool):
        return "true" if f.value else "false"
    return None


def _formula_symbols(formula: "Formula") -> frozenset[str]:
    """Set of all rator names appearing in ``formula`` (recursively).

    Drives the symbol-overlap signal in lemma ranking.  Bound
    variables introduced by ``All``/``Some`` are excluded -- only the
    uniquified rator names of ``Call`` nodes count.  Names are
    returned as their ``base_name`` so they line up with the
    user-visible operator/function names used in goal text."""
    from abstract_syntax import (
        AST, And, Bool, Call, IfThen, Or, TermInst, VarRef, base_name,
    )

    out: set[str] = set()

    def visit(node: "AST") -> None:
        if isinstance(node, Call):
            rator = node.rator
            if isinstance(rator, TermInst):
                inner = getattr(rator, "subject", None)
                if isinstance(inner, VarRef):
                    out.add(base_name(inner.get_name()))
            elif isinstance(rator, VarRef):
                out.add(base_name(rator.get_name()))
        elif isinstance(node, And):
            out.add("and")
        elif isinstance(node, Or):
            out.add("or")
        elif isinstance(node, IfThen):
            # IfThen is logical implication; we don't add ``then`` or
            # ``if`` to the symbol set -- the head match handles it.
            pass
        elif isinstance(node, Bool):
            out.add("true" if node.value else "false")

    _walk_ast(formula, visit, ast_class=AST)
    return frozenset(out)


def _compile_shape_regex(chunk: str) -> Optional[re.Pattern[str]]:
    """Compile one goal-shape fragment to a regex. Each ``_`` becomes
    ``.+?`` and other characters are matched literally with whitespace
    flexibility (any run of whitespace matches any other run)."""
    parts = []
    for piece in chunk.split("_"):
        if not piece:
            parts.append("")
            continue
        # Collapse runs of whitespace in the literal, then split on
        # them so we can re-emit ``\s+`` between literal pieces.
        words = piece.split()
        if not words:
            parts.append(r"\s*")
            continue
        prefix = r"\s*" if piece[:1].isspace() else ""
        suffix = r"\s*" if piece[-1:].isspace() else ""
        parts.append(prefix + r"\s+".join(re.escape(w) for w in words) + suffix)
    body = ".+?".join(parts)
    try:
        return re.compile(body)
    except re.error:
        return None


def _query_patterns(query: Optional[str]) -> Optional[list[re.Pattern[str]]]:
    """Return goal-shape regexes if ``query`` is a pattern (contains
    ``_``), else ``None`` (the caller then treats it as a substring).

    A top-level ``or`` in the query splits it into disjunct fragments;
    a candidate signature matches when *every* fragment is found in it
    (in any position). This lets a disjunction query such as
    ``max(_, _) = _ or max(_, _) = _`` find a lemma whose conclusion is
    a parenthesized disjunction ``(max(x, y) = x) or (max(x, y) = y)`` --
    each disjunct is searched independently, so the parentheses around
    each equation no longer defeat a single whitespace-flexible regex
    (issue #869)."""
    if not query or "_" not in query:
        return None
    fragments = re.split(r"\s+or\s+", query.strip())
    patterns = [p for p in (_compile_shape_regex(f) for f in fragments) if p]
    return patterns or None


def _query_matches(patterns: list[re.Pattern[str]], text: str) -> bool:
    """True when every goal-shape fragment is found in ``text``."""
    return all(p.search(text) for p in patterns)


# Score per unify tier (issue #690). Tier names match what's emitted
# on ``LemmaMatch.unify_tier`` and what the LSP ``deduce/insertLemma``
# request branches on when choosing a tactic shape.
_UNIFY_TIER_SCORE: dict[str, float] = {
    "full": 1.0,
    "premises_remain": 0.7,
    "rewrite_subterm": 0.4,
    "disjunctive_split": 0.4,
}


def _collect_local_givens(env: Optional["Env"]) -> tuple[tuple[str, "Formula"], ...]:
    """``(label, formula_ast)`` for local proof bindings in ``env``.

    Mirrors how :func:`_matching_given_names` walks ``env.dict``, but
    returns the formula AST too so the unify scorer can match a
    lemma's substituted premise against each given. ``label`` is the
    user-visible base name; duplicates collapse to the first hit so
    later phases can look up by label as a dict.
    """
    if env is None:
        return ()
    from abstract_syntax import ProofBinding, base_name

    seen: set[str] = set()
    out: list[tuple[str, Formula]] = []
    try:
        items = env.dict.items()
    except AttributeError:
        return ()
    for unique, binding in items:
        if not isinstance(binding, ProofBinding):
            continue
        if not binding.local:
            continue
        name = base_name(unique)
        if name in seen:
            continue
        seen.add(name)
        out.append((name, binding.formula))
    return tuple(out)


def _peel_quantified_implication(
    formula: Optional["Formula"],
) -> Optional[tuple[list["ResolvedVar"], list["Formula"], "Formula"]]:
    """Peel outer ``All`` and ``IfThen`` to ``(vars, premises, conc)``.

    Returns the list of all-bound variables (as :class:`VarRef`), the
    list of premise formulas (flattening top-level ``And``), and the
    final conclusion. ``None`` when the formula's shape is one the
    unifier can't handle (the matcher itself is recursive over the
    conclusion -- we only need the *outer* structure here).
    """
    from abstract_syntax import All, And, IfThen, ResolvedVar

    f = formula
    if f is None:
        return None

    vars: list["ResolvedVar"] = []
    while isinstance(f, All):
        name, ty = f.var
        vars.append(ResolvedVar(f.location, ty, name))
        f = f.body

    premises: list["Formula"] = []
    while isinstance(f, IfThen):
        prem = f.premise
        if isinstance(prem, And):
            premises.extend(prem.args)
        else:
            premises.append(prem)
        f = f.conclusion

    return vars, premises, f


def _formulas_match_modulo_env(
    frm1: "Formula", frm2: "Formula", env: Optional["Env"]
) -> bool:
    """Best-effort equality of two formulas under ``env`` reduction.

    Used to ask "does this substituted premise match a given?".
    Wraps a comparison that first tries identity, then auto-reduces
    both sides; on any internal exception falls back to identity so
    a ranker bug never crashes ``available_lemmas_at``.
    """
    if frm1 is frm2:
        return True
    try:
        if frm1 == frm2:
            return True
    except Exception:
        pass
    if env is None:
        return False
    try:
        return bool(frm1.reduce(env) == frm2.reduce(env))
    except Exception:
        return False


def _iter_subterms(node: "AST") -> list["AST"]:
    """Yield ``node`` and every AST descendant (depth-first).

    Used by the ``rewrite_subterm`` tier: walk the goal's subterms
    looking for one that the equation's LHS (or RHS) can match.
    Shared-subtree guard via :func:`_walk_ast` keeps this O(n).
    """
    from abstract_syntax import AST

    out: list[AST] = []
    _walk_ast(node, out.append, ast_class=AST)
    return out


def _matching_respects_var_types(
    vars: list["ResolvedVar"],
    matching: dict[str, "Term"],
) -> bool:
    """True when matched substitutions are consistent with the declared
    types of the lemma's ``all``-bound (or existential) variables.

    ``formula_match`` is deliberately permissive about types -- it lets
    a ``y:Nat`` pattern bind to a list-typed goal term so the matcher
    can be reused by ``apply_at`` (which surfaces a "you instantiated y
    at the wrong type" error after the fact). For ranking, that
    permissiveness produces vacuous matches: on a list-reverse goal,
    ``iff_equal: all P:bool, Q:bool. if P ⇔ Q then P = Q`` and the
    ``X_injective`` family all conclude with a bare ``=`` and bind P/Q
    to the list-typed sides, even though the binders' declared types
    have no relationship to the goal's. Without a type check those
    lemmas score ``premises_remain`` and crowd out the lemma users
    actually need (issue #896).

    We compare each matched term's ``typeof`` against the variable's
    declared ``typ`` after substituting earlier-matched type variables.
    A mismatch between two concrete types is rejected; if either side
    still has free type-variable references (the matcher chose not to
    bind a particular type-var) we stay permissive.
    """
    from abstract_syntax import TypeType
    try:
        for v in vars:
            if v.name not in matching:
                continue
            expected = getattr(v, "typeof", None)
            if expected is None:
                continue
            try:
                expected = expected.substitute(matching)
            except Exception:
                continue
            # Type-binders carry a Type as their match, not a Term;
            # there's no ``.typeof`` to compare against.
            if isinstance(expected, TypeType):
                continue
            matched = matching[v.name]
            actual = getattr(matched, "typeof", None)
            if actual is None:
                continue
            try:
                if expected == actual:
                    continue
            except Exception:
                continue
            # Permissive only when the substituted expected still
            # references one of the lemma's own pattern variables
            # (the matcher chose not to bind that type-var). A free
            # name that comes from the global environment -- a bare
            # type-name like ``Nat`` -- is effectively a constant
            # and a mismatch against it is real.
            try:
                free = expected.free_vars()
            except Exception:
                continue
            lemma_var_names = {v.name for v in vars}
            if free & lemma_var_names:
                continue
            return False
        return True
    except Exception:
        return True


def _typed_formula_index(env: Optional["Env"]) -> dict[str, "Formula"]:
    """Build a one-shot ``base_name -> typed_formula`` index over the
    proof bindings in ``env``.

    The formula stored on :class:`abstract_syntax.declarations.Theorem`
    and :class:`Postulate` is the parsed, pre-typecheck AST -- bound
    variables and operators are still :class:`OverloadedVar` carrying
    a list of candidate resolved names. The matcher's
    ``get_name()`` returns only the first candidate, which produces
    both false positives (an unrelated lemma whose first overload
    happens to alias the goal's resolved operator -- e.g.
    ``add_commute_uint_int : all x:UInt, y:Int. x + y = y + x``
    against a ``UInt + UInt`` goal) and false negatives (a
    right-type lemma whose first overload doesn't alias the goal --
    e.g. ``uint_add_commute`` when its first candidate is the
    inherited Nat ``+``).

    The proof environment, by contrast, stores the post-typecheck
    formula -- overloads have been resolved to single names and
    variable types pinned to a single overload candidate during the
    prelude's check pass. Using that formula for unification (issue
    #690) fixes both classes of bug at once.

    Theorem names are forbidden from being overloaded (see
    :meth:`Postulate.uniquify`), so a base-name lookup uniquely
    identifies the binding.

    Building this index once per request -- instead of scanning
    ``env.dict`` per lemma in the ranker -- saves a quadratic walk
    over an env that holds ~2000 entries when the full stdlib is in
    scope.
    """
    if env is None or not hasattr(env, "dict"):
        return {}
    from abstract_syntax import ProofBinding, base_name

    out: dict[str, "Formula"] = {}
    for key, binding in env.dict.items():
        if not isinstance(binding, ProofBinding):
            continue
        # First entry wins -- the env may have shadowed re-bindings,
        # but theorem names can't be overloaded so this is at most
        # one real entry per base name anyway.
        out.setdefault(base_name(key), binding.formula)
    return out


def _render_instantiations(
    vars: Sequence["ResolvedVar"], matching: dict[str, "Term"]
) -> tuple[str, ...]:
    """Render ``matching[v.name]`` for each ``v`` in ``vars``.

    Returns the rendered terms in declaration order so the caller can
    emit ``name[t1, ..., tN]``. Returns ``()`` if any var is missing
    from ``matching`` or any rendering raises -- a partial
    instantiation suffix would be ill-formed.
    """
    out: list[str] = []
    for v in vars:
        if v.name not in matching:
            return ()
        try:
            out.append(str(matching[v.name]))
        except Exception:
            return ()
    return tuple(out)


def _vacuous_match(
    formula: Optional["Formula"], goal_ast: Optional["Formula"], env: Optional["Env"]
) -> bool:
    """Whether the lemma ``formula`` fits ``goal_ast`` only vacuously: its
    conclusion is just its own variables under at most one operator
    (``x = y``, ``x < y``), so it fits any goal of that shape, and the
    goal alone fixes all of them, so nothing else (no given) bears on
    it. ``fromNat_injective: … then x = y`` on any equation between Nats
    is; ``less_trans``, whose middle variable the givens supply, isn't."""
    from abstract_syntax import Call, Env, VarRef, formula_match

    peeled = _peel_quantified_implication(formula) if formula is not None else None
    if peeled is None or goal_ast is None or env is None:
        return False
    vars, _, conc = peeled
    names = {v.name for v in vars}
    parts = conc.args if isinstance(conc, Call) and isinstance(conc.rator, VarRef) else [conc]
    if not all(isinstance(p, VarRef) and p.get_name() in names for p in parts):
        return False
    matching: dict[str, "Term"] = {}
    try:
        formula_match(getattr(formula, "location", None), vars, conc, goal_ast, matching, Env(), outer_env=env)
    except Exception:
        return False
    return all(v.name in matching for v in vars)


def _unify_score(
    formula: Optional["Formula"],
    goal_ast: Optional["Formula"],
    env: Optional["Env"],
    given_pairs: tuple[tuple[str, "Formula"], ...],
) -> tuple[
    float,
    Optional[str],
    tuple[tuple[str, str], ...],
    tuple[str, ...],
]:
    """Score how well ``formula``'s conclusion unifies with ``goal_ast``.

    Three-tier classifier (see :class:`LemmaMatch` for the meaning of
    each tier):

    - ``"full"`` -- conclusion unifies, every premise discharged by a
      given. Score ``1.0``.
    - ``"premises_remain"`` -- conclusion unifies, some premises stay
      open. Score ``0.7``.
    - ``"rewrite_subterm"`` -- conclusion is an equation whose LHS
      (or RHS) unifies with a subterm of the goal. Score ``0.4``.
    - ``"disjunctive_split"`` -- conclusion is a disjunction (optionally
      under an existential) and one disjunct is an equation matching a
      goal subterm -- a case-analysis lemma. Score ``0.4``.
    - falls back to ``(0.0, None, (), ())`` on no match, missing AST/
      env, or any internal exception in the unifier.

    Returns ``(score, tier, discharged_premises, instantiations)``.
    ``discharged_premises`` is a tuple of ``(premise_text, given_label)``
    pairs filled in for the ``"full"`` tier (empty otherwise).
    ``instantiations`` is the rendered substitution for the lemma's
    outermost ``all``-bound variables, in declaration order, so
    callers can emit ``name[t1, ..., tN]`` splices (issue #734).
    Empty when no tier matched or the lemma had no forall to peel.

    The implementation reuses :func:`formula_match` from
    ``abstract_syntax.rewrite`` -- the same first-order matcher
    ``apply_at`` uses to deduce all-bound instantiations against a
    goal. Wrapped in a broad ``except`` because this is a ranking
    heuristic: a failed unification must never crash the caller.
    """
    if goal_ast is None or env is None or formula is None:
        return (0.0, None, (), ())

    from abstract_syntax import Env, formula_match
    from error import MatchFailed

    peeled = _peel_quantified_implication(formula)
    if peeled is None:
        return (0.0, None, (), ())
    vars, premises, conc = peeled

    location = getattr(formula, "location", None)

    # Tier 1/2: try to unify the conclusion against the goal.
    matching: dict[str, "Term"] = {}
    conc_matched = False
    try:
        # Match in an empty env, as the rewriter does (``try_rewrite``):
        # it's what `replace` and `apply` would see, and unfolding
        # definitions on every mismatch made ranking take seconds.
        formula_match(location, vars, conc, goal_ast, matching, Env(), outer_env=env)
        if any(v.name not in matching for v in vars):
            _match_premises_with_givens(vars, premises, given_pairs, matching, location, env)
        unmatched = [v for v in vars if v.name not in matching]
        if not unmatched and _matching_respects_var_types(vars, matching):
            conc_matched = True
    except MatchFailed:
        pass
    except Exception:
        pass

    if conc_matched:
        instantiations = _render_instantiations(vars, matching)
        if not premises:
            return (_UNIFY_TIER_SCORE["full"], "full", (), instantiations)

        discharged: list[tuple[str, str]] = []
        all_discharged = True
        for prem in premises:
            try:
                instantiated = prem.substitute(matching)
            except Exception:
                all_discharged = False
                break
            label = None
            for given_label, given_frm in given_pairs:
                if _formulas_match_modulo_env(instantiated, given_frm, env):
                    label = given_label
                    break
            if label is None:
                all_discharged = False
                break
            discharged.append((str(instantiated), label))

        if all_discharged:
            return (
                _UNIFY_TIER_SCORE["full"],
                "full",
                tuple(discharged),
                instantiations,
            )
        return (
            _UNIFY_TIER_SCORE["premises_remain"],
            "premises_remain",
            (),
            instantiations,
        )

    # Tier 3: equation conclusion -> try LHS/RHS against goal subterms.
    insts = _equation_subterm_match(conc, vars, goal_ast, env, location)
    if insts is not None:
        return (
            _UNIFY_TIER_SCORE["rewrite_subterm"],
            "rewrite_subterm",
            (),
            insts,
        )

    # Tier 4: disjunction (or existential) of equations -> a case-analysis
    # lemma like `(max(x,y) = x) or (max(x,y) = y)`. Its whole conclusion
    # never unifies with a goal, and a single equation side is what users
    # reach for when they *don't* know the proof structure, so surface it
    # whenever any disjunct's equation matches a goal subterm (issue #869).
    disj_insts = _disjunctive_subterm_match(conc, vars, goal_ast, env, location)
    if disj_insts is not None:
        return (
            _UNIFY_TIER_SCORE["disjunctive_split"],
            "disjunctive_split",
            (),
            disj_insts,
        )

    return (0.0, None, (), ())


def _match_premises_with_givens(
    vars: list["ResolvedVar"],
    premises: list["Formula"],
    given_pairs: tuple[tuple[str, "Formula"], ...],
    matching: dict[str, "Term"],
    location: object,
    env: "Env",
) -> None:
    """Bind, in ``matching``, the variables a lemma's conclusion leaves
    open (the ``y`` of ``x ≤ y and y ≤ z`` in a transitivity lemma) by
    matching each of its premises with a given, or with a conjunct of
    one. A premise that matches no given binds nothing."""
    from abstract_syntax import And, Env, formula_match
    from error import MatchFailed

    facts = [
        part
        for _, given in given_pairs
        for part in (given.args if isinstance(given, And) else [given])
    ]
    for premise in premises:
        for fact in facts:
            trial = dict(matching)
            try:
                formula_match(location, vars, premise, fact, trial, Env(), outer_env=env)
            except MatchFailed:
                continue
            except Exception:
                continue
            matching.update(trial)
            break


def _equation_subterm_match(
    conc: "Formula",
    vars: list["ResolvedVar"],
    goal_ast: "Formula",
    env: "Env",
    location: object,
) -> Optional[tuple[str, ...]]:
    """If ``conc`` is an equation whose LHS or RHS unifies with a subterm
    of ``goal_ast``, return the rendered instantiations (the
    ``rewrite_subterm`` match). ``None`` when ``conc`` isn't an equation
    or no side matches. Wrapped broadly: a ranking heuristic must never
    crash the caller."""
    from abstract_syntax import Call, Env, Type, VarRef, formula_match
    from error import MatchFailed

    if not (
        isinstance(conc, Call)
        and isinstance(conc.rator, VarRef)
        and conc.rator.get_name() == "="
        and len(conc.args) == 2
    ):
        return None
    try:
        lhs, rhs = conc.args
        subterms = _iter_subterms(goal_ast)
        for side in (lhs, rhs):
            # Skip a side that's a bare forall-var: ``formula_match``
            # binds it to the first subterm visited and reports
            # success regardless of the equation's shape, which makes
            # every ``X = bare_var`` lemma look like a ``rewrite_subterm``
            # match for every goal. The structured side (if any) is
            # what tells us a ``replace lemma`` could actually fire;
            # if neither side has structure, the lemma isn't a useful
            # rewrite to surface (issue #896).
            if isinstance(side, VarRef) and side in vars:
                continue
            # Matching a call against a name or a type falls through to
            # ``formula_match``'s last case, which compares the two after
            # reducing them in an empty ``Env``, where a name or type
            # reduces to itself. Reduce the side once here instead of
            # once per subterm (#1256).
            side_red = side.reduce(Env()) if isinstance(side, Call) else None
            for sub in subterms:
                if side_red is not None and isinstance(sub, (VarRef, Type)) \
                   and side_red != sub:
                    continue
                sub_matching: dict[str, "Term"] = {}
                try:
                    formula_match(
                        location, vars, side, sub, sub_matching, Env(),
                        outer_env=env,
                    )
                except MatchFailed:
                    continue
                except Exception:
                    continue
                if [v for v in vars if v.name not in sub_matching]:
                    continue
                if not _matching_respects_var_types(vars, sub_matching):
                    continue
                return _render_instantiations(vars, sub_matching)
    except Exception:
        pass
    return None


def _disjunctive_subterm_match(
    conc: "Formula",
    vars: list["ResolvedVar"],
    goal_ast: "Formula",
    env: "Env",
    location: object,
) -> Optional[tuple[str, ...]]:
    """If ``conc`` is a disjunction (optionally under an existential) and
    one disjunct is an equation matching a goal subterm, return that
    disjunct's instantiations, else ``None``. Existential binders are
    treated as additional pattern variables, mirroring the all-bound
    ones from :func:`_peel_quantified_implication`."""
    from abstract_syntax import Or, ResolvedVar, Some

    node = conc
    all_vars = list(vars)
    if isinstance(node, Some):
        for name, ty in node.vars:
            all_vars.append(ResolvedVar(node.location, ty, name))
        node = node.body
    if not isinstance(node, Or):
        return None
    for disjunct in node.args:
        insts = _equation_subterm_match(disjunct, all_vars, goal_ast, env, location)
        if insts is not None:
            return insts
    return None


def _rank_lemmas(
    candidates: tuple[tuple[LemmaInfo, "Formula", str], ...],
    goal_text: Optional[str],
    query: Optional[str],
    user_module: str,
    goal_ast: Optional["Formula"] = None,
    env: Optional["Env"] = None,
    given_pairs: tuple[tuple[str, "Formula"], ...] = (),
    typed_formula_by_name: Optional[dict[str, "Formula"]] = None,
) -> list[LemmaMatch]:
    """Score and sort candidate lemmas.

    ``candidates`` is the tuple from :func:`_collect_lemma_candidates`.
    Returns a list of :class:`LemmaMatch` with normalised relevance
    in ``[0.0, 1.0]``; only candidates with a strictly positive raw
    score are included.

    Six signals contribute to the score:

    1. ``8.0 * unify_score`` -- first-order match of the conclusion
       against the goal AST, with credit for premises discharged by
       a local given (issue #690). Dominates the textual signals so
       that a lemma whose conclusion actually unifies outranks one
       that only shares a head symbol.
    2. ``4.0 * head_score`` -- rendered head-operator match (the
       string-level signal from issue #403; used as a fallback when
       the goal AST isn't available).
    3. ``2.0 * overlap`` -- fraction of goal tokens that appear in
       the lemma's formula symbols.
    4. ``1.0 * proximity`` -- ``1`` if the lemma comes from the
       user's own file, ``0`` otherwise.
    5. ``2.0 * substring_score`` -- query substring against name (1)
       or signature (0.5).
    6. ``3.0 * pattern_score`` -- query goal-shape pattern (``_``
       placeholders) against the rendered signature.

    When neither a goal nor a query is given, runs in *browse mode*:
    every candidate is surfaced, ranked only by module proximity
    (user-file lemmas first) then alphabetically. This is what makes
    off-hole exploration usable -- an agent can ask "what's in scope
    here?" without inserting a synthetic hole.
    """
    goal_head = _goal_head_symbol(goal_text)
    goal_syms = _goal_tokens(goal_text)
    patterns = _query_patterns(query)
    query_substr = (query or "").strip().lower()
    has_substring_query = bool(query_substr) and patterns is None
    browse_mode = goal_text is None and not query
    has_unify_signal = goal_ast is not None and env is not None

    raw_scores: list[
        tuple[float, LemmaInfo, str, Optional[str], tuple[tuple[str, str], ...]]
    ] = []

    # First pass: compute every cheap signal (proximity, head, overlap,
    # substring, pattern) for each candidate.  ``_unify_score`` is the
    # only expensive scorer -- it walks the lemma's conclusion against
    # the goal AST, applying ``auto_rewrites`` at every subterm, and
    # costs ~10ms per lemma on the typical stdlib (Bug 1 of #690: with
    # ~600 lemmas in scope this added up to ~6s before the picker
    # appeared).  Deferring the unifier to a top-K subset of cheap-
    # ranked candidates trims that to ~1s while keeping the lemmas
    # that actually unify (which always share head/operator tokens
    # with the goal) in the considered set.
    prelim: list[
        tuple[float, LemmaInfo, "Formula", str, float]
    ] = []  # (cheap_raw, info, formula, module, proximity-marker)
    for info, formula, module in candidates:
        proximity = 1.0 if module == user_module else 0.0

        sig_lower = info.signature.lower()
        name_lower = info.name.lower()

        substring_score = 0.0
        if has_substring_query:
            if query_substr in name_lower:
                substring_score = 1.0
            elif query_substr in sig_lower:
                substring_score = 0.5

        pattern_score = 0.0
        if patterns is not None and _query_matches(patterns, info.signature):
            pattern_score = 1.0

        # When the user typed a goal-shape pattern or substring, only
        # surface lemmas that match it. Run this cheap filter before
        # walking formula ASTs; query-only MCP calls otherwise pay the
        # recursive symbol extraction cost for every in-scope theorem.
        if has_substring_query and substring_score == 0.0:
            continue
        if patterns is not None and pattern_score == 0.0:
            continue

        if browse_mode:
            # Surface every candidate; ranking is proximity then name.
            # Use a fixed baseline so out-of-module candidates aren't
            # dropped by the ``raw <= 0`` filter below.
            raw_scores.append((1.0 + proximity, info, module, None, ()))
            continue

        if goal_head is not None:
            head = _formula_head_symbol(formula)
            head_score = 1.0 if head == goal_head else 0.0
        else:
            head_score = 0.0

        if goal_syms:
            symbols = _cached_formula_symbols(formula)
            shared = goal_syms & symbols
            overlap = len(shared) / len(goal_syms)
            # Jaccard breaks ties between lemmas with the same overlap
            # by preferring those whose formula has no symbols outside
            # the goal -- ``uint_add_commute`` ({+, =}) outranks
            # ``uint_minus_add`` ({+, -, =}) on a ``+ = +`` goal because
            # the latter is "noisier". Important once UNIFY_TOP_K cuts
            # off the tail: without this, dozens of equation lemmas
            # tied at overlap=1.0 elbowed the real match out of the
            # window (issue #690 Bug 1).
            denom = len(goal_syms | symbols)
            specificity = len(shared) / denom if denom else 0.0
        else:
            overlap = 0.0
            specificity = 0.0

        cheap_raw = (
            4.0 * head_score
            + 2.0 * overlap
            + 1.5 * specificity
            + 1.0 * proximity
            + 2.0 * substring_score
            + 3.0 * pattern_score
        )

        # Skip candidates with no positive cheap signal: a lemma whose
        # conclusion head differs from the goal, shares no operator
        # tokens with it, lives in another module, and matches no
        # query has zero chance of being relevant.  Running the
        # unifier on it would be pure waste.
        if cheap_raw <= 0.0:
            continue

        prelim.append((cheap_raw, info, formula, module, proximity))

    # Second pass: run the unifier only on the K cheapest-ranked
    # survivors.  K is intentionally a few multiples of the LSP
    # default ``limit`` (50) -- a lemma that would unify but ranks
    # outside the top 150 by textual signals is exotic, and the
    # latency win (≈6s -> ≈1s on stdlib-sized preludes) outweighs
    # the rare miss.  When a future request needs a bigger window,
    # widen this constant rather than the per-candidate cost.
    prelim.sort(key=lambda t: (-t[0], t[1].name))
    UNIFY_TOP_K = 50
    for idx, (cheap_raw, info, formula, module, _proximity) in enumerate(
        prelim
    ):
        if has_unify_signal and idx < UNIFY_TOP_K:
            # Prefer the env-resolved typed formula over the parsed
            # one when available: the latter still has OverloadedVar
            # candidate lists for both operators and variable types,
            # and the matcher's first-candidate-only comparison
            # produces both false-positive and false-negative full
            # tiers depending on lexical order (issue #690 Bug 2/3).
            typed_formula = (
                typed_formula_by_name.get(info.name)
                if typed_formula_by_name is not None
                else None
            )
            unify_input = typed_formula if typed_formula is not None else formula
            unify_score, unify_tier, discharged, _insts = _unify_score(
                unify_input, goal_ast, env, given_pairs
            )
            if unify_tier == "premises_remain" and _vacuous_match(unify_input, goal_ast, env):
                # It says nothing about this goal, so it isn't suggested
                # as fitting it (it can still be picked by name).
                unify_score, unify_tier = 0.0, None
        else:
            unify_score, unify_tier, discharged = 0.0, None, ()

        raw = 8.0 * unify_score + cheap_raw
        raw_scores.append((raw, info, module, unify_tier, discharged))

    if not raw_scores:
        return []

    max_raw = max(r for r, _, _, _, _ in raw_scores)
    if max_raw <= 0.0:
        return []

    raw_scores.sort(key=lambda t: (-t[0], t[1].name))
    matches = []
    seen_names: set[str] = set()
    for raw, info, module, unify_tier, discharged in raw_scores:
        if info.name in seen_names:
            continue
        seen_names.add(info.name)
        matches.append(
            LemmaMatch(
                name=info.name,
                kind=info.kind,
                signature=info.signature,
                module=module,
                relevance=raw / max_raw,
                unify_tier=unify_tier,
                discharged_premises=discharged,
            )
        )
    return matches


def _hole_fingerprint(goal: Goal) -> str:
    """Hex SHA-256 over a canonical rendering of goal + givens.

    Givens are sorted alphabetically by ``"label: formula"`` so the
    fingerprint doesn't depend on the order Deduce happens to print
    them in -- adding/removing an unrelated hypothesis stays detected,
    but reshuffling doesn't trigger a spurious mismatch.
    """
    import hashlib

    given_lines = sorted(
        f"{g.label or ''}: {g.formula}" for g in goal.givens
    )
    canonical = f"{goal.formula}\n" + "\n".join(given_lines)
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


# ---------------------------------------------------------------------------
# validate_proof_at -- Phase 5 / Step 3: splice-and-recheck for the sidecar
# ---------------------------------------------------------------------------
#
# The Claude hole-fill sidecar calls this once per proof candidate it
# generates. v0 just splices and re-runs check_file; the prelude is
# already cached across calls (lsp.library snapshot machinery), so
# the warm cost is roughly parse + uniquify + check of the user's
# file. Once the in-flight incremental-checking work lands, this
# function is the single call site to swap to the cheap path -- the
# signature is shaped to survive that change.


def validate_proof_at(
    path: str,
    content: str,
    hole_range: Range,
    proof_text: str,
    prelude: Sequence[str] = (),
) -> ValidationResult:
    """Splice ``proof_text`` into ``content`` at ``hole_range`` and
    return whether the resulting file checks.

    ``hole_range`` must cover exactly the ``?`` token at the hole;
    the function rejects any range whose source slice is not the
    one-character string ``"?"``. That catches stale ranges from
    async callers (the sidecar's hole moved while Claude was
    thinking) cleanly, rather than splicing in a random location.

    Returns ``ValidationResult(ok=True)`` on success; on failure,
    ``ok=False`` with ``error`` set to the checker's message
    (the same string ``deduce.py`` would print, location prefix
    included). The sidecar truncates this before sending it back
    to the model.

    ``prelude`` matches the meaning in :func:`check`.
    """
    start_off = _line_col_to_offset(content, hole_range.start)
    end_off = _line_col_to_offset(content, hole_range.end)
    if start_off is None or end_off is None:
        return ValidationResult(
            ok=False, error="hole range out of bounds for content"
        )
    if start_off >= end_off:
        return ValidationResult(ok=False, error="hole range is empty")
    if content[start_off:end_off] != "?":
        return ValidationResult(
            ok=False,
            error="hole range does not cover a `?` token",
        )

    spliced = content[:start_off] + proof_text + content[end_off:]


    result = _check_file(path, spliced, prelude)
    if result.ok:
        return ValidationResult(ok=True, error=None)
    return ValidationResult(ok=False, error=result.error_message)


# ---------------------------------------------------------------------------
# preview_replace_at / preview_expand_at -- issue #401: rewrite previews
# ---------------------------------------------------------------------------
#
# Pure read-only previews of what ``replace <equation>`` or ``expand
# <names>`` would do to the current goal. The mechanism mirrors the
# Phase 4 query helpers: target the cursor's `?`, run the pipeline so
# `incomplete_error` stashes the goal AST and env on the exception,
# then call into the same ``apply_rewrites`` / ``expand_definitions``
# helpers that the proof checker uses for the real tactic. Failure
# modes (no match, opaque, unbound) are returned as structured
# outcomes rather than raised, so the agent can decide what to do
# without round-tripping through `check_file`.


_REPLACE_SYMMETRIC_PREFIX = "symmetric "


def preview_replace_at(
    path: str,
    content: str,
    pos: Position,
    equation: str,
    prelude: Sequence[str] = (),
) -> Optional[RewritePreview]:
    """Preview the result of ``replace <equation>`` at the hole at ``pos``.

    The cursor must sit on (or immediately adjacent to) a ``?`` token.
    ``equation`` is the *name* of an in-scope theorem, lemma, or local
    hypothesis whose formula is an equation, optionally prefixed with
    ``"symmetric "`` for a right-to-left rewrite.

    Returns ``None`` when the cursor isn't on a ``?`` or the file has
    no incomplete proof there. Otherwise returns a :class:`RewritePreview`
    with one of four outcomes; see that class's docstring.

    The preview rewrites the goal as written and leaves the result as
    written, as the proof checker does for ``replace`` (#1458): ``before``
    is the goal the student sees.
    """
    hole_range = _find_hole_at(content, pos)
    if hole_range is None:
        return None

    target = (hole_range.start.line, hole_range.start.column)
    result = _check_at_target(path, content, target, prelude)
    if result.ok:
        return None

    exc = result.exception
    env = getattr(exc, "env", None)
    formula = getattr(exc, "formula", None)
    if env is None or formula is None:
        return None

    raw = equation.strip()
    is_symmetric = raw.startswith(_REPLACE_SYMMETRIC_PREFIX)
    name = raw[len(_REPLACE_SYMMETRIC_PREFIX):].strip() if is_symmetric else raw

    return _preview_replace(
        name=name,
        is_symmetric=is_symmetric,
        original_input=equation,
        formula=formula,
        env=env,
        loc=getattr(exc, "location", None),
    )


def _preview_replace(
    name: str,
    is_symmetric: bool,
    original_input: str,
    formula: "Formula",
    env: "Env",
    loc: Optional[Meta],
) -> RewritePreview:
    """Look up ``name`` and apply the rewrite (or report a structured
    failure). ``loc`` is the hole's source location, used for the
    diagnostic-shaped exceptions raised by ``apply_rewrites``."""
    from abstract_syntax import (
        ProofBinding, is_equation, mkEqual, split_equation,
    )

    binding = _lookup(name, env, ProofBinding)
    if binding is None:
        return RewritePreview(outcome="unbound", name=original_input)

    eq_formula = binding.formula
    if not cast(bool, _call_untyped(is_equation, eq_formula)):
        return RewritePreview(
            outcome="not_an_equation",
            formula=str(eq_formula),
        )

    if is_symmetric:
        # Mirror PSymmetric: split off the (a,b) pair (descends through
        # any outer Alls) and swap. PSymmetric's behavior on quantified
        # equations drops the quantifier; preview_replace mirrors that
        # so the preview matches what the real tactic would do.
        try:
            (lhs, rhs) = _call_untyped(split_equation, loc, eq_formula, env)
        except Exception:
            return RewritePreview(
                outcome="not_an_equation",
                formula=str(eq_formula),
            )
        eq_formula = _call_untyped(mkEqual, loc, rhs, lhs)

    from error import UserError
    from proof_checker import apply_rewrites

    try:
        after = _call_untyped(apply_rewrites, loc, formula, [eq_formula], env)
    except UserError as exc:
        msg = getattr(exc, "message_body", None) or str(exc)
        if "could not find any matches" in msg:
            try:
                (lhs, _rhs) = _call_untyped(split_equation, loc, eq_formula, env)
                reason = (
                    f"LHS '{lhs}' does not occur in the current goal as written"
                )
            except Exception:
                reason = "no matches for the equation in the current goal as written"
            if "write `simplify` before" in msg:
                reason += "; it does after `simplify`"
            elif "nothing left to replace" in msg:
                reason += "; the goal simplifies to `true`"
        else:
            reason = msg
        return RewritePreview(outcome="no_match", reason=reason)

    if after is formula:
        # ``apply_rewrites`` skipped the equation: an auto rule already
        # collapses it to `true` and it does not occur in the goal as
        # written.
        return RewritePreview(
            outcome="no_match",
            reason=(
                "this equation is handled automatically -- "
                "no `replace` needed"
            ),
        )

    return RewritePreview(
        outcome="ok",
        before=str(formula),
        after=str(after),
    )


def preview_expand_at(
    path: str,
    content: str,
    pos: Position,
    names: Sequence[str],
    prelude: Sequence[str] = (),
) -> Optional[ExpandPreview]:
    """Preview the result of ``expand <names>`` at the hole at ``pos``.

    The cursor must sit on (or immediately adjacent to) a ``?`` token.
    ``names`` is a list of definition names to unfold, matching the
    ``expand X | Y | Z`` syntax (each name in turn is substituted into
    the goal and reduced).

    Returns ``None`` when the cursor isn't on a ``?`` or the file has
    no incomplete proof there. Otherwise returns an :class:`ExpandPreview`
    with one of four outcomes; see that class's docstring.

    Names are resolved in order: the first name that fails (unknown,
    opaque, or no match) determines the failure outcome. If every name
    expands at least once, the result is ``ok``.
    """
    hole_range = _find_hole_at(content, pos)
    if hole_range is None:
        return None

    target = (hole_range.start.line, hole_range.start.column)
    result = _check_at_target(path, content, target, prelude)
    if result.ok:
        return None

    exc = result.exception
    env = getattr(exc, "env", None)
    formula = getattr(exc, "formula", None)
    if env is None or formula is None:
        return None

    return _preview_expand(
        list(names),
        formula=formula,
        env=env,
        loc=getattr(exc, "location", None),
    )


def _preview_expand(
    names: list[str], formula: "Formula", env: "Env", loc: Optional[Meta]
) -> ExpandPreview:
    """Resolve each name then call ``expand_definitions`` with the
    constructed var list. Pre-checks unknown / all-opaque names so the
    failure is reported as a structured outcome instead of an exception."""
    from abstract_syntax import (
        OverloadedVar, TermBinding, TypeBinding, base_name,
    )

    defs = []
    for name in names:
        candidates = [k for k in env.dict if base_name(k) == name]
        # Skip non-term/type bindings (proof labels can't be expanded).
        defn_candidates = [
            k for k in candidates
            if isinstance(env.dict[k], (TermBinding, TypeBinding))
        ]
        if not defn_candidates:
            return ExpandPreview(outcome="unknown", name=name)
        current_module = env.get_current_module()
        non_opaque = [
            k for k in defn_candidates
            if not (
                env.dict[k].visibility == "opaque"
                and env.dict[k].module != current_module
            )
        ]
        if not non_opaque:
            return ExpandPreview(outcome="opaque", name=name)
        defs.append(OverloadedVar(loc, None, non_opaque))

    from error import UserError
    from proof_checker import expand_definitions

    try:
        after = _call_untyped(expand_definitions, loc, formula, defs, env)
    except UserError as exc:
        msg = getattr(exc, "message_body", None) or str(exc)
        # Find which name failed by parsing the message: messages from
        # ``expand_definitions`` echo the failing identifier.
        failing = None
        for name in names:
            if name in msg:
                failing = name
                break
        return ExpandPreview(outcome="no_match", name=failing or names[0])

    return ExpandPreview(
        outcome="ok",
        before=str(formula),
        after=str(after),
    )


# ---------------------------------------------------------------------------
# auto_rules_at -- list `auto` rewrite rules in scope at a position
# ---------------------------------------------------------------------------
#
# Issue #404: when Deduce warns that a `replace` equation is "handled
# automatically by an auto rule" or a goal silently simplifies before
# a tactic can fire, the user wants to know which `auto` declaration
# is responsible without grepping the prelude.  This function returns
# every `auto` rule visible at the cursor in declaration order -- the
# same order ``auto_rewrites`` (in ``abstract_syntax``) tries them
# when several heads match.


def auto_rules_at(
    path: str,
    content: str,
    pos: Position,
    prelude: Sequence[str] = (),
) -> tuple[AutoRule, ...]:
    """Return the ``auto`` rewrite rules in scope at ``pos``.

    The returned tuple lists rules in *declaration order* -- the same
    order the auto-rewriter applies them when multiple equations
    share a head constructor.  Sources are walked in this order:

    1. Every module currently cached in ``get_uniquified_modules()``
       (the prelude transitively, plus any module the user file
       imports), each module's ``Auto`` statements in source order.
       Modules are visited in the alphabetical iteration order of
       the cache, which is stable for a given prelude key.
    2. The user's file itself, ``Auto`` statements in source order,
       restricted to those whose location is at or before ``pos``.

    Each entry's ``equation`` is the rendered formula of the theorem
    the rule references; if the theorem can't be located in any
    walked AST (rare -- e.g. a private lemma in a module we can
    only see through a filtered import), ``equation`` is ``""``.

    ``prelude`` matches the meaning in :func:`check`.  Returns ``()``
    when the file fails to parse before any prelude is loaded.
    """
    from abstract_syntax import (
        Auto,
        Postulate,
        Theorem,
        get_uniquified_modules,
    )
    from pathlib import Path as _Path

    # Run the pipeline once. We don't bail on errors -- partial
    # results are still useful (and the prelude state is loaded by
    # ``_prepare_state`` before the user file is even parsed).
    result = _check_file(path, content, prelude)

    user_module = _Path(path).stem
    cached_modules = get_uniquified_modules()

    # Build a lookup ``unique_name -> formula_text`` so each Auto
    # can resolve its referenced theorem.  Walk every module we
    # know about, then the user file's own AST (which overrides any
    # cached entry that happens to share a unique name -- shouldn't
    # happen in practice, but the cache could be slightly stale).
    formula_by_name: dict[str, "Formula"] = {}
    for module_name, module_ast in cached_modules.items():
        if module_name == user_module:
            continue
        for stmt in module_ast:
            if isinstance(stmt, (Theorem, Postulate)):
                formula_by_name[stmt.name] = stmt.what
    if result.ast is not None:
        for stmt in result.ast:
            if isinstance(stmt, (Theorem, Postulate)):
                formula_by_name[stmt.name] = stmt.what

    rules: list[AutoRule] = []

    for module_name in sorted(cached_modules.keys()):
        if module_name == user_module:
            continue
        module_ast = cached_modules[module_name]
        for stmt in module_ast:
            if isinstance(stmt, Auto):
                rules.append(_auto_rule_from_stmt(stmt, module_name, formula_by_name))

    if result.ast is not None:
        for stmt in result.ast:
            if isinstance(stmt, Auto) and _meta_at_or_before(stmt.location, pos):
                rules.append(_auto_rule_from_stmt(stmt, user_module, formula_by_name))

    return tuple(rules)


def _meta_at_or_before(meta: Meta, pos: Position) -> bool:
    """True iff ``meta`` starts at or before 1-indexed ``pos``.

    Empty/missing meta counts as "before" so we don't drop a rule
    just because the parser elided its location info.
    """
    if getattr(meta, "empty", True):
        return True
    if meta.line < pos.line:
        return True
    if meta.line == pos.line and meta.column <= pos.column:
        return True
    return False


def _meta_strictly_before(meta: Meta, pos: Position) -> bool:
    """True iff ``meta`` starts strictly before 1-indexed ``pos``.

    Same convention as :func:`_meta_at_or_before` for empty meta
    (treated as "before"), but rejects ``pos == meta.start`` so a
    cursor exactly on the statement's keyword isn't counted as
    "inside" it.
    """
    if getattr(meta, "empty", True):
        return True
    if meta.line < pos.line:
        return True
    if meta.line == pos.line and meta.column < pos.column:
        return True
    return False


def _auto_rule_from_stmt(
    stmt: "Auto", module_name: str, formula_by_name: dict[str, "Formula"]
) -> "AutoRule":
    """Render an ``Auto`` AST node into an :class:`AutoRule`.

    ``Auto.name`` is a ``PVar`` (or compatible proof reference) whose
    ``.name`` field holds the uniquified identifier after
    ``uniquify``.  ``base_name`` strips the suffix to recover what
    the user wrote.  ``formula_by_name`` is the lookup built in
    :func:`auto_rules_at`.
    """
    from abstract_syntax import Env, base_name, split_auto_rule

    unique = getattr(stmt.name, "name", None)
    if unique is None:
        # Best effort: render whatever Term is here (shouldn't happen
        # in practice -- the parsers always emit a PVar).
        return AutoRule(name=str(stmt.name), equation=None, module=module_name)
    formula = formula_by_name.get(unique)
    if formula is None:
        return AutoRule(name=base_name(unique), equation=None, module=module_name)
    rule = split_auto_rule(stmt.location, formula, Env())
    return AutoRule(
        name=base_name(unique),
        equation=_term_tree(formula),
        module=module_name,
        premises=tuple(_term_tree(prem) for prem in rule.premises),
    )


def _recorded_check(
    path: str, content: str, prelude: Sequence[str]
) -> tuple[dict[tuple[object, ...], "StepRecord"], "CheckResult"]:
    """Check ``content`` with the proof-outline recorder on, collecting
    errors: the step records, by location, and the result."""
    import flags
    from lsp.library import _check_file_lock, check_file

    records: dict[tuple[object, ...], "StepRecord"] = {}
    # Hold the check lock while the recorder is installed, so a
    # concurrent check can neither write into it nor reset it.
    with _check_file_lock:
        flags.set_proof_outline(records)
        try:
            result = check_file(
                path, content=content, prelude=prelude, collect_errors=True,
            )
        finally:
            flags.set_proof_outline(None)
    return records, result


def proof_outline(
    path: str, content: str, prelude: Sequence[str] = ()
) -> ProofOutline:
    """Annotate every proof step in ``content`` from a single check.

    Where :func:`goal_at` re-checks the enclosing theorem once per
    position, this runs the checker once with the proof-outline
    recorder on (``flags.proof_outline``), so a view of a *k*-step
    proof costs one check rather than *k*. Errors are collected rather
    than raised, so steps before (and independent of) an error are
    still annotated. ``prelude`` matches the meaning in :func:`check`.
    """
    from error import IncompleteProof
    from lsp.library import CheckResult

    records, result = _recorded_check(path, content, prelude)

    # This check reached every hole, so the step queries at a hole
    # (:func:`_check_at_target`) needn't check again. It replaces what
    # earlier checks found, here and in other documents: a module they
    # import may have changed.
    _hole_checks.clear()
    holes = _hole_checks_for(path, content, prelude)
    for exc in result.errors or ():
        loc = getattr(exc, "location", None)
        if isinstance(exc, IncompleteProof) and loc is not None:
            holes[(loc.line, loc.column)] = CheckResult(
                ok=False, error_message=str(exc), error_traceback=None,
                exception=exc, module_name=result.module_name, ast=result.ast,
            )

    mine = sorted(
        (r for r in records.values() if _meta_in_file(r.proof.location, path)),
        key=lambda r: _meta_order(r.proof.location),
    )
    status = ["ok"] * len(mine)
    for exc in result.errors or ():
        i = _innermost_step(mine, getattr(exc, "location", None))
        if i is not None and status[i] != "error":
            status[i] = (
                "incomplete" if isinstance(exc, IncompleteProof) else "error"
            )
    from abstract_syntax import PSorry, TypeBinding, Union

    # Environments only grow through a file, so the last step's has
    # every constructor a goal can mention.
    constructors = frozenset(
        c.name
        for b in (mine[-1].env.dict.values() if mine else ())
        if isinstance(b, TypeBinding) and isinstance(b.defn, Union)
        for c in b.defn.alternatives
    )
    steps = tuple(
        ProofStep(
            kind=type(r.proof).__name__,
            range=_range_from_meta(r.proof.location),
            goal=None if r.goal is None else _term_tree(r.goal, constructors),
            formula=(
                None if r.formula is None
                else _term_tree(r.formula, constructors)
            ),
            givens=_givens(r.env, normalize=False),
            uses=_step_uses(r.proof, r.env),
            status="incomplete" if isinstance(r.proof, PSorry) else st,
            detail=_step_detail(r, records),
        )
        for r, st in zip(mine, status)
    )
    return ProofOutline(
        steps, tuple(_diagnostics_of(result)), _outline_theorems(result.ast, path)
    )


def _outline_theorems(
    ast: Optional[Sequence["Statement"]], path: str
) -> tuple[OutlineTheorem, ...]:
    from abstract_syntax import Theorem, base_name

    return tuple(
        OutlineTheorem(
            base_name(s.name), _term_tree(s.what), s.isLemma,
            _range_from_meta(s.location),
        )
        for s in ast or ()
        if isinstance(s, Theorem) and _meta_in_file(s.location, path)
    )


# Any: JSON payload whose shape depends on the step kind (see ProofStep).
def _step_detail(
    rec: "StepRecord", records: dict[tuple[object, ...], "StepRecord"]
) -> dict[str, Any]:
    """The ``detail`` of a :class:`ProofStep` (see its docstring), given
    every record of the check (``records``)."""
    from abstract_syntax import (
        All, AllIntro, Call, Cases, IfThen, ImpIntro, Induction, PAnnot, PLet,
        PTLetNew, PVar, SomeIntro, Suffices, SwitchProof, VarRef, base_name,
    )
    from checker_proofs import step_key

    proof = rec.proof

    def case_range(case: "AST") -> Range:
        return _range_from_meta(case.location)

    match proof:
        case AllIntro():
            # `arbitrary x, y` desugars into nested AllIntros sharing one
            # location; the record holds the outermost.
            vars = []
            node: object = proof
            where = _meta_order(proof.location)
            while isinstance(node, AllIntro) and _meta_order(node.location) == where:
                name, ty = node.var
                vars.append({"name": base_name(name), "type": _term_tree(ty)})
                node = node.body
            return {"vars": vars}
        case ImpIntro(label=label, premise=premise):
            # `assume h` without a formula assumes the goal's premise.
            if premise is None and isinstance(rec.goal, IfThen):
                premise = rec.goal.premise
            return {
                "label": base_name(label),
                "premise": None if premise is None else _term_tree(premise),
            }
        case Induction(cases=cases):
            goal = rec.goal
            return {
                "variable": base_name(goal.var[0]) if isinstance(goal, All) else None,
                "cases": [
                    {
                        "pattern": _term_tree(c.pattern),
                        "hypotheses": [base_name(x) for x, _ in c.induction_hypotheses],
                        "range": case_range(c),
                    }
                    for c in cases
                ],
            }
        case SwitchProof(subject=subject, cases=cases):
            return {
                "subject": _term_tree(subject),
                "cases": [
                    {
                        "pattern": _term_tree(c.pattern),
                        # Unnamed assumptions (written `_`, or none) are anonymous.
                        "hypotheses": [
                            base_name(x) for x, _ in c.assumptions
                            if x and base_name(x) != "_"
                        ],
                        "range": case_range(c),
                    }
                    for c in cases
                ],
            }
        case Cases(subject=subject, cases=cases):
            # An arm is a bare tuple with no location of its own, so it
            # spans from its proof to the next arm's (or the end).
            starts = [
                Position(body.location.line, body.location.column)
                for _, _, body in cases
            ]
            ends = starts[1:] + [
                Position(proof.location.end_line, proof.location.end_column)
            ]
            # The checker recorded the subject, whatever proof it is, with
            # the `or` formula it proves.
            split = records.get(step_key(subject))
            return {
                **({"label": base_name(subject.name)} if isinstance(subject, PVar) else {}),
                **({"claim": _term_tree(split.formula)}
                   if split is not None and split.formula is not None else {}),
                "cases": [
                    {
                        "label": base_name(label),
                        "formula": None if frm is None else _term_tree(frm),
                        "range": Range(start=start, end=end),
                    }
                    for (label, frm, _), start, end in zip(cases, starts, ends)
                ],
            }
        case PAnnot():
            match rec.formula:
                case Call(rator=VarRef() as rator, args=[lhs, rhs]) if rator.get_name() == "=":
                    return {"lhs": _term_tree(lhs), "rhs": _term_tree(rhs)}
            return {}
        case PLet(label=label):
            return {"label": base_name(label)}
        case Suffices(claim=claim):
            return {"claim": _term_tree(claim)}
        case PTLetNew(var=var, rhs=rhs):
            return {"name": base_name(var), "term": _term_tree(rhs)}
        case SomeIntro(witnesses=witnesses):
            return {"witnesses": [_term_tree(w) for w in witnesses]}
    return {}


def _meta_order(meta: Meta) -> tuple[int, int, int, int]:
    """Sort key: source order, enclosing nodes before nested ones."""
    return (meta.line, meta.column, -meta.end_line, -meta.end_column)


def _innermost_step(
    records: Sequence["StepRecord"], loc: Optional[Meta]
) -> Optional[int]:
    """Index of the smallest recorded step whose range contains
    ``loc``'s range, or ``None``."""
    if loc is None or getattr(loc, "empty", True):
        return None
    start = (loc.line, loc.column)
    end = (loc.end_line, loc.end_column)
    best: Optional[int] = None
    for i, r in enumerate(records):
        m = r.proof.location
        if (m.line, m.column) <= start and end <= (m.end_line, m.end_column):
            if best is None or _meta_order(m) > _meta_order(
                records[best].proof.location
            ):
                best = i
    return best


# Fields holding the proof that *continues* after a step (the rest of
# the proof, or its case arms) rather than the step's own reason.
# ``body`` of ``conclude`` / ``symmetric`` / ``injective`` /
# ``extensionality`` is the reason, so it stays in.
_CONTINUATION_FIELDS = frozenset({"body", "cases"})
_REASON_BODY_KINDS = frozenset(
    {"PAnnot", "PSymmetric", "PInjective", "PExtensionality"}
)


def _step_uses(proof: "AST", env: "Env") -> tuple[StepUse, ...]:
    """Givens, lemmas and expanded definitions that ``proof`` cites in
    its own reason (not in the proof that continues after it)."""
    from dataclasses import fields, is_dataclass

    from abstract_syntax import (
        ApplyDefsFact, ApplyDefsGoal, Proof, ProofBinding, PVar, base_name,
    )

    uses: dict[StepUse, None] = {}

    def visit(node: object) -> None:
        if isinstance(node, (list, tuple)):
            for x in node:
                visit(x)
            return
        if isinstance(node, PVar):
            binding = env.dict.get(node.name)
            if isinstance(binding, ProofBinding):
                kind = "given" if binding.local else "lemma"
                uses[StepUse(base_name(node.name), kind)] = None
            return
        if isinstance(node, (ApplyDefsGoal, ApplyDefsFact)):
            for d in node.definitions:
                uses[StepUse(str(d), "definition")] = None
        if not isinstance(node, Proof) or not is_dataclass(node):
            return
        skip = (
            set() if type(node).__name__ in _REASON_BODY_KINDS
            else _CONTINUATION_FIELDS
        )
        for f in fields(node):
            if f.name not in skip:
                visit(getattr(node, f.name))

    visit(proof)
    return tuple(uses)


# ---------------------------------------------------------------------------
# Subterm-addressed steps (issue #1219)
# ---------------------------------------------------------------------------
#
# The hole-based actions above act on a whole goal. A textbook-style view
# acts on one subterm of it ("rewrite *this* with IH"), named by its path
# in the goal's :class:`TermTree`. Deduce restricts `replace` / `expand`
# to a subterm with `#…#` marks in the goal, so the step restates the goal
# with the mark (`show …`) -- but only when the plain step would also
# touch other occurrences, keeping the source free of marks otherwise.
# The mark goes into the goal's text at the span the path names.


def preview_replace_at_subterm(
    path: str,
    content: str,
    pos: Position,
    subterm: Sequence[int],
    equation: str,
    prelude: Sequence[str] = (),
) -> Optional["SubtermPreview"]:
    """Preview ``replace <equation>`` applied only to the subterm at
    path ``subterm`` of the goal at the hole at ``pos``.

    ``equation`` is any proof of an equation, as written after
    ``replace`` (``IH``, ``IH[ys]``, ``symmetric uint_add_commute``).
    Returns ``None`` when ``pos`` is not on a ``?`` with a goal.
    """
    return _subterm_step(
        path, content, pos, subterm, f"replace {equation.strip()}", prelude
    )


def preview_expand_at_subterm(
    path: str,
    content: str,
    pos: Position,
    subterm: Sequence[int],
    names: Sequence[str],
    prelude: Sequence[str] = (),
) -> Optional["SubtermPreview"]:
    """Preview ``expand <names>`` applied only to the subterm at path
    ``subterm`` of the goal at the hole at ``pos``. ``names`` are the
    definitions to unfold, as in ``expand X | Y``. Returns ``None`` when
    ``pos`` is not on a ``?`` with a goal."""
    return _subterm_step(
        path, content, pos, subterm, "expand " + " | ".join(names), prelude
    )


def lemmas_for_subterm(
    path: str,
    content: str,
    pos: Position,
    subterm: Sequence[int],
    query: Optional[str] = None,
    prelude: Sequence[str] = (),
    limit: int = 50,
) -> tuple[LemmaMatch, ...]:
    """:func:`available_lemmas_at`, ranked against the subterm at path
    ``subterm`` of the goal at the hole at ``pos`` instead of the whole
    goal: equations that rewrite it rank as ``rewrite_subterm``, and for
    a formula subterm (one side of an ``and``, say) lemmas that prove it
    rank as ``full``. Returns ``()`` when there is no such subterm."""
    return _available_lemmas(path, content, pos, query, prelude, limit, subterm)


@dataclass(frozen=True)
class SubtermPreview:
    """Result of :func:`preview_replace_at_subterm` and
    :func:`preview_expand_at_subterm`.

    ``outcome`` is one of:

    - ``"ok"``: ``goal`` is the goal after the step, and ``edit``
      replaces the hole with the step followed by a new ``?`` (or ``.``
      when the step proves the goal). The step is the plain tactic when
      that already leaves only the chosen subterm changed, and otherwise
      ``show`` with the goal marked ``#…#`` at the subterm, then the
      tactic.
    - ``"invalid_path"``: the path names no subterm of the goal, or
      names a call's callee or operator; ``message`` says which.
    - ``"error"``: the step does not check; ``message`` is the checker's.

    ``warnings`` are the checker's warnings about the step (an ``expand``
    clause with nothing left to unfold, say), which applying ``edit``
    would leave in the file (#1242).
    """

    outcome: str
    goal: Optional[TermTree] = None
    edit: Optional[WorkspaceEdit] = None
    message: Optional[str] = None
    warnings: tuple[str, ...] = ()


def _subterm_step(
    path: str,
    content: str,
    pos: Position,
    subterm: Sequence[int],
    tactic: str,
    prelude: Sequence[str],
) -> Optional[SubtermPreview]:
    from abstract_syntax import Bool, Call, Term

    hole = _find_hole_at(content, pos)
    if hole is None:
        return None
    exc = _check_at_hole(path, content, hole, prelude)
    formula = getattr(exc, "formula", None)
    if formula is None:
        return None
    tree = _term_tree(formula)
    found = _subterm_at(tree, subterm)
    parent = _subterm_at(tree, subterm[:-1]) if subterm else None
    if found is None or not isinstance(found[0].ast, Term):
        return SubtermPreview(
            "invalid_path", message=f"the goal has no term at path {list(subterm)}"
        )
    target, start = found
    if parent is not None and isinstance(parent[0].ast, Call) \
            and target.ast is parent[0].ast.rator:
        return SubtermPreview(
            "invalid_path",
            message=f"`{target}` is the function of a call; choose the call `{parent[0]}`",
        )

    if subterm:
        # Mark the occurrence in the goal's text: the path names exactly
        # one, even when the AST shares a node between several.
        text, end = str(tree), start + len(str(target))
        goal_marked = f"{text[:start]}#{text[start:end]}#{text[end:]}"
        marked = _try_step(path, content, hole, f"show {goal_marked}\n{tactic}", prelude)
        if isinstance(marked, str):
            return SubtermPreview("error", message=marked)
        plain = _try_step(path, content, hole, tactic, prelude)
        text, goal, warnings = (
            plain if not isinstance(plain, str) and plain[1] == marked[1] else marked
        )
    else:
        # The whole goal: marking all of it would change nothing. An
        # `expand` right after another joins it (`expand A | B`), so a
        # run of expansions stays one step.
        joined: Union[str, tuple[str, TermTree, tuple[str, ...]], None] = None
        before = _expand_before(content, hole) if tactic.startswith("expand ") else None
        if before is not None:
            span, names = before
            indent = " " * (span.start.column - 1)
            joined = _try_text(path, content, span,
                               f"{tactic.replace('expand ', f'expand {names} | ', 1)}\n{indent}?", prelude)
        whole: Union[str, tuple[str, TermTree, tuple[str, ...]]]
        if isinstance(joined, tuple):
            hole, whole = span, joined
        else:
            whole = _try_step(path, content, hole, tactic, prelude)
        if isinstance(whole, str):
            return SubtermPreview("error", message=whole)
        text, goal, warnings = whole
    if isinstance(goal.ast, Bool) and goal.ast.value:
        # The step proves the goal: end it with `.` rather than a `?`
        # (the last one, which may be inside the step's parentheses).
        i = text.rindex("?")
        text = text[:i].rstrip() + "." + text[i + 1:]
    return SubtermPreview(
        "ok", goal=goal, edit=WorkspaceEdit(path, hole, text), warnings=warnings
    )


def _check_at_hole(
    path: str, content: str, hole: Range, prelude: Sequence[str],
) -> Optional[BaseException]:
    """Check ``content`` stopping at the hole at ``hole`` (other holes
    count as proved); the exception, or ``None`` if the check passed."""
    result = _check_at_target(
        path, content, (hole.start.line, hole.start.column), prelude
    )
    return None if result.ok else result.exception


# What checking a document raised at each of its holes: by document
# (path, text, prelude), then by the hole's (line, column). Every step
# query at a hole needs the goal and givens there, which takes a check
# of the whole file; this lets the queries share one, and
# :func:`proof_outline` (run after each edit) fills in every hole from
# its own check. The key doesn't capture the modules a document
# imports, so the checks the server runs when any document is opened,
# changed or saved (:func:`check`, :func:`proof_outline`) start it
# afresh. Only the latest few documents are kept.
_hole_checks: dict[
    tuple[str, str, tuple[str, ...]], dict[tuple[int, int], "CheckResult"]
] = {}
_HOLE_CHECK_DOCUMENTS = 4


def _hole_checks_for(
    path: str, content: str, prelude: Sequence[str]
) -> dict[tuple[int, int], "CheckResult"]:
    key = (path, content, tuple(prelude))
    holes = _hole_checks.pop(key, {})
    _hole_checks[key] = holes
    while len(_hole_checks) > _HOLE_CHECK_DOCUMENTS:
        del _hole_checks[next(iter(_hole_checks))]
    return holes


def _check_at_target(
    path: str, content: str, target: tuple[int, int], prelude: Sequence[str],
    remember: bool = True,
) -> "CheckResult":
    """``check_file`` stopping at the hole at ``target`` (other holes
    count as proved), shared through ``_hole_checks``. Pass
    ``remember=False`` for a one-off text (a step spliced in to preview
    it), so it doesn't push the document's own checks out. The warnings
    the check emits are in the result's ``warnings``, not printed."""
    from lsp.library import _check_file_lock

    holes = _hole_checks_for(path, content, prelude) if remember else {}
    if target not in holes:
        # Hold the check lock while the target is set, so a concurrent
        # check neither sees it nor resets it.
        with _check_file_lock, _target_hole(target):
            holes[target] = _check_file(path, content, prelude)
    return holes[target]


def _check_file(path: str, content: str, prelude: Sequence[str]) -> "CheckResult":
    """``check_file`` of ``content`` stopping at the first error, with
    the warnings it emits in the result's ``warnings`` instead of
    printed: the LSP and MCP servers speak their protocols on stdout
    (#1242)."""
    from error import WarningRecord, set_active_warning_sink
    from lsp.library import _check_file_lock, check_file

    warnings: list[WarningRecord] = []
    # Hold the check lock while the sink is installed, so a concurrent
    # check can neither write into it nor reset it.
    with _check_file_lock:
        previous = set_active_warning_sink(warnings)
        try:
            result = check_file(path, content=content, prelude=prelude)
        finally:
            set_active_warning_sink(previous)
    result.warnings = warnings
    return result


def _try_step(
    path: str, content: str, hole: Range, step: str, prelude: Sequence[str]
) -> Union[str, tuple[str, TermTree, tuple[str, ...]]]:
    """Replace the hole with ``step`` and a new ``?`` and check: the
    replacement text, the new goal and the warnings about the step, or
    the checker's message when the step fails. (A step that already
    proves the goal leaves ``true``.)"""
    return _try_text(path, content, hole, _hole_text(content, hole, step + "\n?"), prelude)


def _try_text(
    path: str, content: str, span: Range, text: str, prelude: Sequence[str]
) -> Union[str, tuple[str, TermTree, tuple[str, ...]]]:
    """Replace ``span`` with ``text``, which ends in a ``?``, and check:
    ``text``, the goal at that ``?`` and the warnings about ``text``, or
    the checker's message."""
    from error import IncompleteProof

    start = _line_col_to_offset(content, span.start)
    end = _line_col_to_offset(content, span.end)
    assert start is not None and end is not None
    new_content = content[:start] + text + content[end:]
    line, col = _offset_to_line_col(new_content, start + text.rindex("?"))
    result = _check_at_target(path, new_content, (line, col), prelude, remember=False)
    exc = None if result.ok else result.exception

    def in_step(loc: Optional[Meta]) -> bool:
        return loc is not None and (span.start.line, span.start.column) \
            <= (loc.line, loc.column) <= (line, col)

    loc = getattr(exc, "location", None)
    formula = getattr(exc, "formula", None)
    if isinstance(exc, IncompleteProof) and formula is not None and in_step(loc):
        warnings = tuple(w.message_body for w in result.warnings if in_step(w.location))
        return text, _term_tree(formula), warnings
    if exc is None:
        return "the step did not reach the hole"
    return getattr(exc, "message_body", None) or str(exc)


def _expand_before(content: str, hole: Range) -> Optional[tuple[Range, str]]:
    """When the ``?`` at ``hole`` is alone on its line and the line before
    it is ``expand <names>`` at the same indentation, the span from that
    ``expand`` to the ``?`` and the names: a second ``expand`` there can
    join it (``expand A | B``)."""
    lines = content.split("\n")
    row = hole.start.line - 1
    if row < 1 or lines[row].strip() != "?":
        return None
    previous = lines[row - 1]
    indent = len(lines[row]) - len(lines[row].lstrip())
    match = re.fullmatch(r"( *)expand ([^.{}]+?)\s*", previous)
    if match is None or len(match.group(1)) != indent:
        return None
    span = Range(Position(row, indent + 1), hole.end)
    return span, match.group(2)


def _subterm_at(
    tree: TermTree, path: Sequence[int]
) -> Optional[tuple[TermTree, int]]:
    """The node of ``tree`` at ``path`` (see :class:`TermTree`) and the
    offset of its text in ``str(tree)``."""
    offset = 0
    for i in path:
        children = [p for p in tree.parts if isinstance(p, TermTree)]
        if not 0 <= i < len(children):
            return None
        for part in tree.parts:
            if part is children[i]:
                break
            offset += len(str(part))
        tree = children[i]
    return tree, offset

