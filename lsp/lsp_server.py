"""LSP adapter for the Deduce query API (Phase 2 / Step 9).

Wraps the four ``lsp.query`` functions in standard Language Server
Protocol features, plus a custom ``deduce/goalAt`` request for proof
goals (LSP has no built-in for "what proof obligation is at this
cursor"). Document content is taken from pygls's open-buffer
workspace, so the queries see unsaved edits.

Run directly to start the stdio server::

    python3 -m lsp.lsp_server

Wire it into VS Code by pointing an LSP client at that command --
the existing ``deduce-mode`` extensions could grow a client
configuration that does so. See :mod:`lsp.mcp_server` for the MCP
sibling that exposes the same query helpers as tools.

Coordinate conventions
----------------------

LSP uses 0-indexed lines and 0-indexed UTF-16 characters; ``lsp.query``
uses 1-indexed lines and 1-indexed columns to match Deduce's existing
error messages. The translation is a simple ``+1`` / ``-1`` per
coordinate, performed at the boundary in the helpers below.

The LSP boundary stays protocol-specific: the only consumer of
``pygls`` and ``lsprotocol`` lives here. The query API itself is
unchanged.

Threads
-------

Every check and request runs on one ``lsp.worker.Worker`` thread, in the
order they arrive, so pygls's I/O loop keeps reading messages while one
runs (#1218). A new version of a document supersedes its check: a queued
check is dropped and a running one interrupted, so a burst of edits ends
in one completed check, of the final text. ``$/cancelRequest`` drops a
queued request or interrupts a running one. Results are sent from the
I/O loop. See ``docs/knowledge-base/lsp-concurrency.md`` for the rules
this relies on.
"""

from __future__ import annotations

import asyncio
import os
import sys
from collections.abc import Mapping
from concurrent.futures import CancelledError, Future
from pathlib import Path
from typing import Callable, Optional, TypeVar, cast

T = TypeVar("T")
F = TypeVar("F", bound=Callable[..., object])


# ---------------------------------------------------------------------------
# Bootstrap: configure the Deduce environment once at import.
# Mirrors lsp.mcp_server -- see that module's docstring for the
# DEDUCE_ROOT / DEDUCE_NO_STDLIB knobs.
# ---------------------------------------------------------------------------


def _resolve_deduce_root() -> Path:
    env_root = os.environ.get("DEDUCE_ROOT")
    if env_root:
        return Path(env_root).resolve()
    return Path(__file__).resolve().parent.parent


_DEDUCE_ROOT = _resolve_deduce_root()
_LIB_DIR = _DEDUCE_ROOT / "lib"
_TEST_IMPORTS_DIR = _DEDUCE_ROOT / "test" / "test-imports"

_PSEUDO_ENTRY = str(_DEDUCE_ROOT / "deduce.py")
sys.argv = [_PSEUDO_ENTRY] + sys.argv[1:]

if str(_DEDUCE_ROOT) not in sys.path:
    sys.path.insert(0, str(_DEDUCE_ROOT))

from abstract_syntax import (  # noqa: E402
    add_import_directory,
    init_import_directories,
)
from flags import RECURSION_LIMIT, set_quiet_mode  # noqa: E402

sys.setrecursionlimit(RECURSION_LIMIT)
set_quiet_mode(True)
init_import_directories()
add_import_directory(str(_LIB_DIR))
if _TEST_IMPORTS_DIR.is_dir():
    add_import_directory(str(_TEST_IMPORTS_DIR))


def _default_prelude() -> tuple[str, ...]:
    if os.environ.get("DEDUCE_NO_STDLIB") == "1":
        return ()
    if not _LIB_DIR.is_dir():
        return ()
    from abstract_syntax import stdlib_prelude
    return tuple(stdlib_prelude(str(_LIB_DIR)))


_PRELUDE = _default_prelude()


def _path_is_in_lib(path: str) -> bool:
    """True iff ``path`` lives inside the standard library directory.

    Files inside ``lib/`` are themselves part of the prelude, so when
    we check one we must NOT auto-prepend the prelude -- otherwise
    the file gets imported twice (once via the prelude, once as the
    user file) and every theorem in it triggers
    ``theorem names may not be overloaded``.
    """
    try:
        Path(path).resolve().relative_to(_LIB_DIR.resolve())
    except (OSError, ValueError):
        return False
    return True


def _prelude_for(path: str) -> tuple[str, ...]:
    """Return the prelude appropriate for checking ``path``.

    Mirrors ``deduce.py``'s ``check_in_prelude`` logic: empty prelude
    for files that are themselves part of the standard library, the
    full default prelude otherwise.
    """
    return () if _path_is_in_lib(path) else _PRELUDE


# ---------------------------------------------------------------------------
# Server definition
# ---------------------------------------------------------------------------


from lsprotocol import types as lsp_types  # noqa: E402
from pygls.lsp.server import LanguageServer  # noqa: E402

from pygls.exceptions import JsonRpcRequestCancelled  # noqa: E402

from lsp import query as _query  # noqa: E402
from lsp.library import reset_scoped_state, update_workspace_folders  # noqa: E402
from lsp.worker import CheckCancelled, CheckSuperseded, Worker  # noqa: E402


SERVER_NAME = "deduce-lsp"
SERVER_VERSION = "0.1.0"

# Custom request method name for "what's the goal at this cursor".
# LSP has no built-in for this; downstream clients can issue a
# raw request with this method.
GOAL_AT_REQUEST = "deduce/goalAt"

# Custom requests for Step 16 (case split). ``deduce/caseSplitAt``
# carries the user-supplied variable name in its params, which
# ``textDocument/codeAction`` can't do; ``deduce/splittableVarsAt``
# returns the candidate variable names so editor clients can offer
# completion before prompting.
CASE_SPLIT_REQUEST = "deduce/caseSplitAt"
SPLITTABLE_VARS_REQUEST = "deduce/splittableVarsAt"

# Custom requests for Step 18 (eliminate / use-fact).  Same shape as
# the case-split pair: the editor fetches candidate labels via
# ``deduce/eliminableVarsAt`` for completion, then issues
# ``deduce/eliminateAt`` with the user's chosen label.
ELIMINATE_REQUEST = "deduce/eliminateAt"
ELIMINABLE_VARS_REQUEST = "deduce/eliminableVarsAt"

# Using an `all` given with values for its variables: the editor asks
# for the variables (with suggested values) via
# ``deduce/instantiationVarsAt``, then issues ``deduce/instantiateAt``.
INSTANTIATION_VARS_REQUEST = "deduce/instantiationVarsAt"
INSTANTIATE_REQUEST = "deduce/instantiateAt"

# The variables the goal binds up front (``deduce/goalBindersAt``): make
# one arbitrary (``deduce/arbitraryAt``) or induct on it
# (``deduce/inductionAt``; the Induction code action takes the first),
# after ``arbitrary`` for those before it.
GOAL_BINDERS_REQUEST = "deduce/goalBindersAt"
ARBITRARY_REQUEST = "deduce/arbitraryAt"
INDUCTION_REQUEST = "deduce/inductionAt"

# Custom requests for issue #353 (fill hole with a given).  Same shape
# as the eliminate pair: the editor fetches matching-given labels via
# ``deduce/matchingGivensAt`` for completion, then issues
# ``deduce/fillFromGivenAt`` with the user's chosen label.
FILL_FROM_GIVEN_REQUEST = "deduce/fillFromGivenAt"
MATCHING_GIVENS_REQUEST = "deduce/matchingGivensAt"

# Custom requests for issue #690 (lemma search at a hole).  Same shape
# as the eliminate / fill-from-given pair: the editor fetches ranked
# lemma candidates via ``deduce/availableLemmasAt`` for the picker,
# then issues ``deduce/insertLemma`` with the user's chosen name.
# Tier-aware insertion (``conclude ... by``, ``apply ... to``,
# ``replace``, bare name) is recomputed server-side from the buffer
# state so the client doesn't have to round-trip the tier.
AVAILABLE_LEMMAS_REQUEST = "deduce/availableLemmasAt"
INSERT_LEMMA_REQUEST = "deduce/insertLemma"
PREVIEW_LEMMA_REQUEST = "deduce/previewLemmaAt"

# Custom request for the Claude hole-fill sidecar (hole-fill-plan
# Phase 1 / Step 2). Returns goal + givens + lemmas-in-scope +
# fingerprint for the ``?`` token at the cursor. Sibling to
# ``deduce/goalAt``; richer payload, doesn't disturb that contract.
HOLE_CONTEXT_AT_REQUEST = "deduce/holeContextAt"

# Custom request for the Claude hole-fill sidecar (hole-fill-plan
# Phase 1 / Step 4). Splices a candidate proof into the open buffer
# at a hole range and runs the checker, returning {ok, error}. The
# sidecar calls this on each candidate Claude generates.
VALIDATE_PROOF_REQUEST = "deduce/validateProof"

# Per-step proof annotations from one check (issue #1214). The same
# method name serves as a request (for one document) and as a
# notification the server pushes after each check, next to the
# diagnostics. The notification is opt-in through the
# ``{"proofOutline": true}`` initialization option, since recording an
# outline bypasses the per-statement proof cache.
PROOF_OUTLINE = "deduce/proofOutline"

# Subterm-addressed steps (issue #1219): act on the subterm at a path in
# the goal's formula tree (see ``lsp.query.TermTree``) at a hole.
PREVIEW_REPLACE_AT_SUBTERM_REQUEST = "deduce/previewReplaceAtSubterm"
PREVIEW_EXPAND_AT_SUBTERM_REQUEST = "deduce/previewExpandAtSubterm"
LEMMAS_FOR_SUBTERM_REQUEST = "deduce/lemmasForSubterm"

# Previews that were MCP-only (issue #1216). Whole-goal replace / expand
# previews are the subterm requests above with ``"subterm": []``.
PREVIEW_CONCLUDE_AT_REQUEST = "deduce/previewConcludeAt"
APPLY_AT_REQUEST = "deduce/applyAt"
AUTO_RULES_AT_REQUEST = "deduce/autoRulesAt"
_push_proof_outline = False

server = LanguageServer(
    SERVER_NAME,
    SERVER_VERSION,
    text_document_sync_kind=lsp_types.TextDocumentSyncKind.Full,
)

# Resetting the scoped pipeline state before each job means a job that
# was interrupted in the middle of restoring it can't leak it (#1218).
_worker = Worker(prepare=reset_scoped_state)


def interrupt() -> bool:
    """Interrupt the check or request in progress, if any (the iPad app's
    Stop button). Returns whether there was one."""
    return _worker.interrupt()


async def _on_worker(fn: Callable[..., T], *args: object,
                     key: Optional[object] = None) -> T:
    """``fn(*args)`` on the worker. Cancelling the awaiting task (as pygls
    does on ``$/cancelRequest``) drops or interrupts the job."""
    future: Future[T] = _worker.submit(fn, *args, key=key)
    try:
        return await asyncio.wrap_future(future)
    except asyncio.CancelledError:
        _worker.cancel(future)
        raise


def _feature(method: str, options: object = None) -> Callable[[F], F]:
    """Register a request handler with pygls to run on the worker. The
    handler itself stays a plain function, which the tests call."""
    def decorator(fn: F) -> F:
        async def handler(ls: LanguageServer, params: object) -> object:
            try:
                return await _on_worker(fn, ls, params)
            except CheckCancelled:
                raise JsonRpcRequestCancelled("interrupted") from None
        server.feature(method, options)(handler)
        return fn
    return decorator


# --- Position / Range translation (LSP <-> query) -------------------------


def _query_pos_from_lsp(pos: lsp_types.Position) -> _query.Position:
    """LSP is 0-indexed line/character; query API is 1-indexed."""
    return _query.Position(line=pos.line + 1, column=pos.character + 1)


def _query_range_from_lsp(rng: lsp_types.Range) -> _query.Range:
    """Inverse of :func:`_lsp_range_from_query`: LSP-shaped Range to
    query-shaped Range, 0->1 indexed."""
    return _query.Range(
        start=_query_pos_from_lsp(rng.start),
        end=_query_pos_from_lsp(rng.end),
    )


def _lsp_range_from_query(rng: _query.Range) -> lsp_types.Range:
    return lsp_types.Range(
        start=lsp_types.Position(
            line=max(rng.start.line - 1, 0),
            character=max(rng.start.column - 1, 0),
        ),
        end=lsp_types.Position(
            line=max(rng.end.line - 1, 0),
            character=max(rng.end.column - 1, 0),
        ),
    )


def _severity_to_lsp(sev: _query.Severity) -> lsp_types.DiagnosticSeverity:
    return {
        _query.Severity.ERROR: lsp_types.DiagnosticSeverity.Error,
        _query.Severity.WARNING: lsp_types.DiagnosticSeverity.Warning,
        _query.Severity.INFO: lsp_types.DiagnosticSeverity.Information,
        _query.Severity.HINT: lsp_types.DiagnosticSeverity.Hint,
    }[sev]


_SYMBOL_KIND_MAP: dict[_query.SymbolKind, lsp_types.SymbolKind] = {
    _query.SymbolKind.THEOREM: lsp_types.SymbolKind.Function,
    _query.SymbolKind.LEMMA: lsp_types.SymbolKind.Function,
    _query.SymbolKind.FUNCTION: lsp_types.SymbolKind.Function,
    _query.SymbolKind.DEFINE: lsp_types.SymbolKind.Constant,
    _query.SymbolKind.UNION: lsp_types.SymbolKind.Enum,
    _query.SymbolKind.PREDICATE: lsp_types.SymbolKind.Function,
    _query.SymbolKind.POSTULATE: lsp_types.SymbolKind.Function,
    _query.SymbolKind.IMPORT: lsp_types.SymbolKind.Module,
    _query.SymbolKind.OBJECT: lsp_types.SymbolKind.Class,
    _query.SymbolKind.PROC: lsp_types.SymbolKind.Method,
    _query.SymbolKind.OBSERVER: lsp_types.SymbolKind.Function,
    _query.SymbolKind.RESOURCE: lsp_types.SymbolKind.Struct,
    _query.SymbolKind.OTHER: lsp_types.SymbolKind.Variable,
}


# --- Helpers --------------------------------------------------------------


def _path_from_uri(uri: str) -> str:
    """Extract a filesystem path from an LSP ``file://`` URI."""
    if uri.startswith("file://"):
        from urllib.parse import unquote, urlparse

        parsed = urlparse(uri)
        return unquote(parsed.path)
    return uri


def _uri_from_path(path: str) -> str:
    """Inverse of :func:`_path_from_uri`: build an LSP ``file://`` URI
    from a (possibly relative) filesystem path.  Used by the
    ``textDocument/definition`` handler when a match lives in an
    imported module rather than the request URI's file."""
    return Path(os.path.abspath(path)).as_uri()


def _document_content(ls: LanguageServer, uri: str) -> Optional[str]:
    """Read open-buffer contents from pygls's workspace."""
    try:
        doc = ls.workspace.get_text_document(uri)
    except KeyError:
        return None
    source: object = doc.source
    return source if isinstance(source, str) else None


def _check_document(
    path: str, content: str,
) -> tuple[list[_query.Diagnostic], Optional[_query.ProofOutline]]:
    """The diagnostics (and, when pushed, the outline) of one version of
    a document. Runs on the worker."""
    if _push_proof_outline:
        outline = _query.proof_outline(path, content, prelude=_prelude_for(path))
        return list(outline.diagnostics), outline
    return _query.check(path, content, prelude=_prelude_for(path)), None


# The newest check of each open document: its text and its job.
_checks: dict[str, tuple[str, Future[object]]] = {}


async def _publish_diagnostics(ls: LanguageServer, uri: str) -> None:
    """Check the document's current text on the worker and publish the
    result, unless a newer version supersedes the check first."""
    content = _document_content(ls, uri)
    if content is None:
        return
    current = _checks.get(uri)
    if current is not None and current[0] == content and not current[1].done():
        return  # already being checked, e.g. a save after the last edit
    path = _path_from_uri(uri)
    future = _worker.submit(_check_document, path, content, key=uri)
    _checks[uri] = (content, future)
    try:
        diags, outline = await asyncio.wrap_future(future)
    except CancelledError:
        return  # dropped from the queue for a newer version
    except CheckSuperseded:
        ls.window_log_message(lsp_types.LogMessageParams(
            type=lsp_types.MessageType.Info, message="check superseded: " + uri))
        return
    except CheckCancelled:
        # The iPad app watches for this message.
        ls.window_log_message(lsp_types.LogMessageParams(
            type=lsp_types.MessageType.Info, message="check cancelled: " + uri))
        return
    finally:
        # A newer version or a didClose may have replaced this check
        # after it finished but before this coroutine resumed.
        current_check = _checks.get(uri, (None, None))[1] is future
        if current_check:
            del _checks[uri]
    if not current_check:
        return
    # pygls 2.x exposes the publish-diagnostics notification as
    # ``text_document_publish_diagnostics(params)``. The pre-2.x
    # ``publish_diagnostics(uri, list)`` shape was removed; calling
    # it raises ``AttributeError: 'LanguageServer' object has no
    # attribute 'publish_diagnostics'`` at runtime, which is what
    # eglot users hit on first connect.
    ls.text_document_publish_diagnostics(
        lsp_types.PublishDiagnosticsParams(
            uri=uri,
            diagnostics=[
                lsp_types.Diagnostic(
                    range=_lsp_range_from_query(d.range),
                    severity=_severity_to_lsp(d.severity),
                    message=d.message,
                    source=SERVER_NAME,
                    code=d.code,
                )
                for d in diags
            ],
        )
    )
    if outline is not None:
        ls.protocol.notify(PROOF_OUTLINE, _proof_outline_payload(uri, outline))


def _proof_outline_payload(
    uri: str, outline: _query.ProofOutline
) -> dict[str, object]:
    return {
        "uri": uri,
        "steps": [
            {
                "kind": st.kind,
                "range": _range_payload_from_query(st.range),
                "goal": _json(st.goal),
                "formula": _json(st.formula),
                "givens": _givens_payload(st.givens),
                "uses": [{"name": u.name, "kind": u.kind} for u in st.uses],
                "status": st.status,
                "detail": _json(st.detail),
            }
            for st in outline.steps
        ],
        "theorems": [
            {
                "name": th.name,
                "formula": _json(th.formula),
                "lemma": th.lemma,
                "range": _range_payload_from_query(th.range),
            }
            for th in outline.theorems
        ],
    }


def _json(value: object) -> object:
    """``value`` for the wire: a :class:`~lsp.query.TermTree` becomes
    ``{"kind": str, "parts": [str | tree]}`` (its text is the
    concatenation of the parts), a query ``Range`` a 0-indexed LSP
    range; dicts and lists are converted inside."""
    if isinstance(value, _query.TermTree):
        return value.to_json()
    if isinstance(value, _query.Range):
        return _range_payload_from_query(value)
    if isinstance(value, dict):
        return {k: _json(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [_json(v) for v in value]
    return value


def _givens_payload(givens: tuple[_query.Given, ...]) -> object:
    return [{"label": g.label, "formula": _json(g.formula)} for g in givens]


def _update_workspace_folders(added: list[str], removed: list[str]) -> None:
    """Add and remove workspace folders (see
    ``library.update_workspace_folders``). Runs on the worker, which
    owns the checker's configuration."""
    update_workspace_folders(added, removed)
    # Hole checks made before the change may have failed an import.
    _query._hole_checks.clear()


@server.feature(lsp_types.INITIALIZE)
async def on_initialize(
    ls: LanguageServer, params: lsp_types.InitializeParams
) -> None:
    """Read the ``proofOutline`` initialization option, and register the
    workspace folders (or the root, when there are none), where imports
    resolve first for the files they hold."""
    global _push_proof_outline
    _push_proof_outline = _field_as_bool(
        params.initialization_options, "proofOutline", False
    )
    if params.workspace_folders:
        uris = [f.uri for f in params.workspace_folders]
    else:
        uris = [params.root_uri] if params.root_uri else []
    await _on_worker(_update_workspace_folders, [_path_from_uri(u) for u in uris], [])


@server.feature(lsp_types.WORKSPACE_DID_CHANGE_WORKSPACE_FOLDERS)
async def on_did_change_workspace_folders(
    ls: LanguageServer, params: lsp_types.DidChangeWorkspaceFoldersParams
) -> None:
    """Update the workspace folders, then re-check the open documents,
    whose imports may resolve differently now."""
    await _on_worker(
        _update_workspace_folders,
        [_path_from_uri(f.uri) for f in params.event.added],
        [_path_from_uri(f.uri) for f in params.event.removed],
    )
    for uri in list(ls.workspace.text_documents):
        await _publish_diagnostics(ls, uri)


# --- Document sync features ----------------------------------------------


@server.feature(lsp_types.TEXT_DOCUMENT_DID_OPEN)
async def on_did_open(
    ls: LanguageServer, params: lsp_types.DidOpenTextDocumentParams
) -> None:
    """Run diagnostics when a file is opened."""
    await _publish_diagnostics(ls, params.text_document.uri)


@server.feature(lsp_types.TEXT_DOCUMENT_DID_SAVE)
async def on_did_save(
    ls: LanguageServer, params: lsp_types.DidSaveTextDocumentParams
) -> None:
    """Re-run diagnostics on save."""
    await _publish_diagnostics(ls, params.text_document.uri)


@server.feature(lsp_types.TEXT_DOCUMENT_DID_CHANGE)
async def on_did_change(
    ls: LanguageServer, params: lsp_types.DidChangeTextDocumentParams
) -> None:
    """Re-publish diagnostics so the underline tracks the buffer.

    pygls updates the workspace document content automatically before
    invoking this handler.  We then re-run ``check`` and republish so
    the editor's flymake/diagnostic underline moves to the new
    location of any ``?`` (or clears if the proof is now complete) --
    otherwise the underline stays pinned to the pre-edit `?` position
    and the user can't tell at a glance which hole still needs work.

    Each didChange supersedes the document's previous check (see
    "Threads" above), so a burst of edits costs one completed check.
    """
    await _publish_diagnostics(ls, params.text_document.uri)


@server.feature(lsp_types.TEXT_DOCUMENT_DID_CLOSE)
def on_did_close(
    ls: LanguageServer, params: lsp_types.DidCloseTextDocumentParams
) -> None:
    """Clear diagnostics (and the outline) when the editor closes the
    buffer, and drop its check."""
    uri = params.text_document.uri
    current = _checks.pop(uri, None)
    if current is not None:
        _worker.cancel(current[1])
    ls.text_document_publish_diagnostics(
        lsp_types.PublishDiagnosticsParams(uri=uri, diagnostics=[])
    )
    if _push_proof_outline:
        ls.protocol.notify(PROOF_OUTLINE, {"uri": uri, "steps": [], "theorems": []})


# --- Query features ------------------------------------------------------


@_feature(lsp_types.TEXT_DOCUMENT_DEFINITION)
def on_definition(
    ls: LanguageServer, params: lsp_types.DefinitionParams
) -> Optional[lsp_types.Location]:
    """Resolve a reference to its definition.

    ``definition_of`` follows imports, so the matched declaration may
    live in a different file from the request URI.  When that happens
    we build a fresh ``file://`` URI from the matched ``Location``'s
    ``path``; same-file matches reuse the incoming URI verbatim to
    avoid unnecessary path normalisation round-trips.
    """
    uri = params.text_document.uri
    content = _document_content(ls, uri)
    if content is None:
        return None
    path = _path_from_uri(uri)
    pos = _query_pos_from_lsp(params.position)
    loc = _query.definition_of(path, content, pos, prelude=_prelude_for(path))
    if loc is None:
        return None
    if os.path.abspath(loc.path) == os.path.abspath(path):
        target_uri = uri
    else:
        target_uri = _uri_from_path(loc.path)
    return lsp_types.Location(
        uri=target_uri,
        range=_lsp_range_from_query(loc.range),
    )


@_feature(lsp_types.TEXT_DOCUMENT_DOCUMENT_SYMBOL)
def on_document_symbol(
    ls: LanguageServer, params: lsp_types.DocumentSymbolParams
) -> list[lsp_types.DocumentSymbol]:
    """Outline view: one entry per top-level declaration."""
    uri = params.text_document.uri
    content = _document_content(ls, uri)
    if content is None:
        return []
    path = _path_from_uri(uri)
    syms = _query.list_symbols(path, content, prelude=_prelude_for(path))
    return [
        lsp_types.DocumentSymbol(
            name=s.name,
            kind=_SYMBOL_KIND_MAP.get(s.kind, lsp_types.SymbolKind.Variable),
            range=_lsp_range_from_query(s.location.range),
            # ``selection_range`` is what the editor highlights when
            # navigating to the symbol. We don't have a separate "name
            # range" today, so reuse the full declaration range.
            selection_range=_lsp_range_from_query(s.location.range),
            detail=s.signature,
        )
        for s in syms
    ]


# Map ``CompletionCandidate.kind`` strings to LSP ``CompletionItemKind``
# enum values.  Defaults to ``Text`` for anything not in the table so
# unknown kinds don't crash the client.
_COMPLETION_KIND_MAP = {
    "keyword": lsp_types.CompletionItemKind.Keyword,
    "constant": lsp_types.CompletionItemKind.Constant,
    "type": lsp_types.CompletionItemKind.Class,
    "theorem": lsp_types.CompletionItemKind.Function,
    "lemma": lsp_types.CompletionItemKind.Function,
    "postulate": lsp_types.CompletionItemKind.Function,
    "predicate": lsp_types.CompletionItemKind.Function,
    "function": lsp_types.CompletionItemKind.Function,
    "rule": lsp_types.CompletionItemKind.Function,
    "define": lsp_types.CompletionItemKind.Variable,
    "union": lsp_types.CompletionItemKind.Class,
    "constructor": lsp_types.CompletionItemKind.Constructor,
    "label": lsp_types.CompletionItemKind.Variable,
    "variable": lsp_types.CompletionItemKind.Variable,
}


@_feature(
    lsp_types.TEXT_DOCUMENT_COMPLETION,
    lsp_types.CompletionOptions(),
)
def on_completion(
    ls: LanguageServer, params: lsp_types.CompletionParams
) -> Optional[lsp_types.CompletionList]:
    """In-buffer completion.  Returns keywords + every top-level name
    reachable from the file (own declarations + transitive imports) +
    in-scope local bindings (proof labels and term variables visible
    at the cursor), letting the client filter by the typed prefix.

    When the cursor sits on an existing ``?`` and a goal is visible,
    labels whose formula equals or implies the goal sort first via
    ``sortText`` (priority 0); everything else sorts at priority 1.
    """
    uri = params.text_document.uri
    content = _document_content(ls, uri)
    if content is None:
        return None
    path = _path_from_uri(uri)
    pos = _query_pos_from_lsp(params.position)
    candidates = _query.completions_at(
        path, content, pos, prelude=_prelude_for(path)
    )
    items = [
        lsp_types.CompletionItem(
            label=c.label,
            kind=_COMPLETION_KIND_MAP.get(c.kind, lsp_types.CompletionItemKind.Text),
            detail=c.detail,
            # Encode the query-side priority as the LSP ``sortText''
            # field.  Clients sort lexicographically by it, so priority
            # 0 (matching-goal labels) come before priority 1 (everyone
            # else).  Appending the label keeps within-priority order
            # alphabetical.
            sort_text=f"{c.priority}{c.label}",
        )
        for c in candidates
    ]
    # ``is_incomplete=False`` tells the client our candidate set is
    # complete for this position -- it can cache and filter locally
    # rather than re-issuing ``textDocument/completion`` on every
    # keystroke.
    return lsp_types.CompletionList(is_incomplete=False, items=items)


def _get_field(obj: object | None, name: str) -> object | None:
    """Read a named field from a custom-request param value.

    pygls 2.x converts the JSON params for *known* LSP methods into
    typed dataclasses, but for custom methods (like ``deduce/goalAt'')
    it produces a generic ``LSPObject`` whose JSON keys become
    Python attributes.  Older pygls / direct test invocations may
    pass a plain ``dict`` instead.  Handle both shapes."""
    if obj is None:
        return None
    if isinstance(obj, Mapping):
        return obj.get(name)
    return cast(object | None, getattr(obj, name, None))


def _field_as_str(obj: object | None, name: str) -> Optional[str]:
    value = _get_field(obj, name)
    return value if isinstance(value, str) else None


def _field_as_int(obj: object | None, name: str) -> int:
    value = _get_field(obj, name)
    if isinstance(value, int):
        return value
    if isinstance(value, str):
        try:
            return int(value)
        except ValueError:
            return 0
    return 0


def _field_as_bool(obj: object | None, name: str, default: bool) -> bool:
    value = _get_field(obj, name)
    return value if isinstance(value, bool) else default


def _position_from_param(pos_obj: object | None) -> lsp_types.Position:
    return lsp_types.Position(
        line=_field_as_int(pos_obj, "line"),
        character=_field_as_int(pos_obj, "character"),
    )


def _range_payload_from_query(rng: _query.Range) -> dict[str, object]:
    return {
        "start": {
            "line": max(rng.start.line - 1, 0),
            "character": max(rng.start.column - 1, 0),
        },
        "end": {
            "line": max(rng.end.line - 1, 0),
            "character": max(rng.end.column - 1, 0),
        },
    }


def _workspace_edit_payload(
    uri: str, edit: _query.WorkspaceEdit
) -> dict[str, object]:
    return {
        "changes": {
            uri: [
                {
                    "range": _range_payload_from_query(edit.range),
                    "newText": edit.new_text,
                }
            ]
        }
    }


@_feature(
    lsp_types.TEXT_DOCUMENT_CODE_ACTION,
    lsp_types.CodeActionOptions(
        code_action_kinds=[lsp_types.CodeActionKind.RefactorRewrite],
    ),
)
def on_code_action(
    ls: LanguageServer, params: lsp_types.CodeActionParams
) -> list[lsp_types.CodeAction]:
    """Surface Phase-4 structured edits as refactor.rewrite actions.

    Today's actions:

    - **Refine hole** (Step 15) -- offered when the cursor sits on a
      ``?`` whose goal has a recognised shape.
    - **Induction** (Step 17) -- offered when the cursor sits on a
      ``?`` whose goal is ``all x:T. P(x)`` with T a Union of two
      or more constructors.

    Step 16 (case split) takes a user-supplied variable name, which
    ``textDocument/codeAction`` can't carry, so it lives behind the
    custom ``deduce/caseSplitAt`` request instead. The Emacs binding
    prompts for the variable (with completion against
    ``deduce/splittableVarsAt``) before issuing the request.
    """
    uri = params.text_document.uri
    content = _document_content(ls, uri)
    if content is None:
        return []
    path = _path_from_uri(uri)
    pos = _query_pos_from_lsp(params.range.start)
    prelude = _prelude_for(path)

    actions: list[lsp_types.CodeAction] = []

    refine_edit = _query.refine_at(path, content, pos, prelude=prelude)
    if isinstance(refine_edit, _query.WorkspaceEdit):
        actions.append(
            _code_action_from_edit(uri, "Refine hole", refine_edit)
        )

    induction_edit = _query.induction_skeleton_at(
        path, content, pos, prelude=prelude
    )
    if induction_edit is not None:
        actions.append(
            _code_action_from_edit(uri, "Induction", induction_edit)
        )

    return actions


def _code_action_from_edit(
    uri: str, title: str, edit: _query.WorkspaceEdit
) -> lsp_types.CodeAction:
    """Wrap a query-API ``WorkspaceEdit`` as an LSP ``CodeAction``."""
    text_edit = lsp_types.TextEdit(
        range=_lsp_range_from_query(edit.range),
        new_text=edit.new_text,
    )
    workspace_edit = lsp_types.WorkspaceEdit(changes={uri: [text_edit]})
    return lsp_types.CodeAction(
        title=title,
        kind=lsp_types.CodeActionKind.RefactorRewrite,
        edit=workspace_edit,
    )


@_feature(GOAL_AT_REQUEST)
def on_goal_at(
    ls: LanguageServer, params: object
) -> Optional[dict[str, object]]:
    """Custom request: return the proof goal at a cursor position.

    Params: ``{"textDocument": {"uri": "..."}, "position": {"line":
    int, "character": int}}`` (LSP-shaped position; 0-indexed).

    Result: ``{"formula": Tree, "givens": [{"label": str | None,
    "formula": Tree}], "range": Range}`` or ``null``, where ``Tree`` is
    ``{"kind": str, "parts": [str | Tree]}`` (see :func:`_json`).
    """
    text_doc = _get_field(params, "textDocument")
    pos_obj = _get_field(params, "position")
    uri = _field_as_str(text_doc, "uri")
    if not uri:
        return None
    content = _document_content(ls, uri)
    if content is None:
        return None
    pos = _query_pos_from_lsp(
        _position_from_param(pos_obj)
    )
    path = _path_from_uri(uri)
    goal = _query.goal_at(path, content, pos, prelude=_prelude_for(path))
    if goal is None:
        return None
    return {
        "formula": _json(goal.formula),
        "givens": _givens_payload(goal.givens),
        "range": _range_payload_from_query(goal.range),
    }


@_feature(PROOF_OUTLINE)
def on_proof_outline(
    ls: LanguageServer, params: object
) -> Optional[dict[str, object]]:
    """Custom request: per-step annotations for a whole document.

    Params: ``{"textDocument": {"uri": "..."}}``.

    Result: ``{"uri": str, "steps": [{"kind": str, "range": Range,
    "goal": Tree | None, "formula": Tree | None, "givens": [{"label":
    str | None, "formula": Tree}], "uses": [{"name": str, "kind":
    "given" | "lemma" | "definition"}], "status": "ok" | "error" |
    "incomplete"}]}`` or ``null``. See :class:`lsp.query.ProofStep`.
    """
    uri = _field_as_str(_get_field(params, "textDocument"), "uri")
    if not uri:
        return None
    content = _document_content(ls, uri)
    if content is None:
        return None
    path = _path_from_uri(uri)
    outline = _query.proof_outline(path, content, prelude=_prelude_for(path))
    return _proof_outline_payload(uri, outline)


@_feature(HOLE_CONTEXT_AT_REQUEST)
def on_hole_context_at(
    ls: LanguageServer, params: object
) -> Optional[dict[str, object]]:
    """Custom request: return rich context for the ``?`` at a cursor.

    Sibling to ``deduce/goalAt``; the hole-fill sidecar uses this to
    pick up the goal + givens + lemmas in scope before asking Claude
    for a proof, plus a fingerprint to detect that the hole moved or
    its statement changed before the answer comes back.

    Params: ``{"textDocument": {"uri": "..."}, "position": {"line":
    int, "character": int}, "includeLemmas": bool?}``. ``includeLemmas``
    defaults to ``True``.

    Result: ``{"holeRange": Range, "goal": Tree, "givens":
    [{"label": str | None, "formula": Tree}], "lemmasInScope":
    [{"name": str, "kind": str, "signature": str}], "fingerprint":
    str}`` or ``null``.
    """
    text_doc = _get_field(params, "textDocument")
    pos_obj = _get_field(params, "position")
    uri = _field_as_str(text_doc, "uri")
    if not uri:
        return None
    content = _document_content(ls, uri)
    if content is None:
        return None
    pos = _query_pos_from_lsp(
        _position_from_param(pos_obj)
    )
    include_lemmas = _field_as_bool(params, "includeLemmas", True)
    path = _path_from_uri(uri)
    ctx = _query.hole_context_at(
        path,
        content,
        pos,
        prelude=_prelude_for(path),
        include_lemmas=include_lemmas,
    )
    if ctx is None:
        return None
    return {
        "holeRange": _range_payload_from_query(ctx.hole_range),
        "goal": _json(ctx.goal),
        "givens": _givens_payload(ctx.givens),
        "lemmasInScope": [
            {
                "name": lemma.name,
                "kind": lemma.kind.value,
                "signature": lemma.signature,
            }
            for lemma in ctx.lemmas_in_scope
        ],
        "fingerprint": ctx.fingerprint,
    }


@_feature(VALIDATE_PROOF_REQUEST)
def on_validate_proof(
    ls: LanguageServer, params: object
) -> dict[str, object]:
    """Custom request: splice a proof into the open buffer at a hole
    range and report whether the resulting file checks.

    Wraps :func:`lsp.query.validate_proof_at`. The sidecar uses this
    on each candidate Claude generates; first valid wins.

    Params: ``{"textDocument": {"uri": "..."}, "holeRange": Range,
    "proofText": str}``. ``holeRange`` is LSP-shaped (0-indexed) and
    must cover exactly the ``?`` token at the hole.

    Result: ``{"ok": bool, "error": str | None}``. Unlike
    ``deduce/holeContextAt`` and ``deduce/goalAt``, this never
    returns ``null`` -- callers always get a structured outcome,
    even on malformed params (``ok=False`` with a helpful
    ``error``), so the sidecar has no separate "request failed"
    path to reason about.
    """
    text_doc = _get_field(params, "textDocument")
    uri = _field_as_str(text_doc, "uri")
    if not uri:
        return {"ok": False, "error": "missing textDocument.uri"}
    content = _document_content(ls, uri)
    if content is None:
        return {"ok": False, "error": f"no open document for {uri}"}

    range_obj = _get_field(params, "holeRange")
    if range_obj is None:
        return {"ok": False, "error": "missing holeRange"}
    start_obj = _get_field(range_obj, "start")
    end_obj = _get_field(range_obj, "end")
    if start_obj is None or end_obj is None:
        return {"ok": False, "error": "holeRange missing start/end"}
    hole_range = _query_range_from_lsp(
        lsp_types.Range(
            start=_position_from_param(start_obj),
            end=_position_from_param(end_obj),
        )
    )

    proof_text = _get_field(params, "proofText")
    if proof_text is None:
        return {"ok": False, "error": "missing proofText"}

    path = _path_from_uri(uri)
    result = _query.validate_proof_at(
        path, content, hole_range, str(proof_text), prelude=_prelude_for(path)
    )
    return {"ok": result.ok, "error": result.error}


@_feature(SPLITTABLE_VARS_REQUEST)
def on_splittable_vars_at(ls: LanguageServer, params: object) -> list[str]:
    """Custom request: return variables at the cursor's hole that
    case-split can target.

    Params: ``{"textDocument": {"uri": "..."}, "position": {"line":
    int, "character": int}}``. Editor clients call this to populate
    completion candidates when prompting for the variable name.

    Result: a list of base names (sorted, deduplicated). Empty when
    the cursor isn't on a ``?`` or no splittable variable is in
    scope.
    """
    text_doc = _get_field(params, "textDocument")
    pos_obj = _get_field(params, "position")
    uri = _field_as_str(text_doc, "uri")
    if not uri:
        return []
    content = _document_content(ls, uri)
    if content is None:
        return []
    pos = _query_pos_from_lsp(
        _position_from_param(pos_obj)
    )
    path = _path_from_uri(uri)
    return list(
        _query.splittable_vars_at(path, content, pos, prelude=_prelude_for(path))
    )


@_feature(CASE_SPLIT_REQUEST)
def on_case_split_at(
    ls: LanguageServer, params: object
) -> Optional[dict[str, object]]:
    """Custom request: return a WorkspaceEdit that case-splits the
    cursor's hole on a named variable.

    Params: ``{"textDocument": {"uri": "..."}, "position": {"line":
    int, "character": int}, "variable": str}``. The cursor must sit
    on a ``?``; the ``variable`` arg names which in-scope binding to
    split on.

    Result: ``{"changes": {<uri>: [{"range": Range, "newText":
    str}]}}`` (an LSP-shaped WorkspaceEdit) or ``null`` when the
    cursor isn't on a hole, the variable isn't in scope, or its
    shape isn't a Union / Or.
    """
    text_doc = _get_field(params, "textDocument")
    pos_obj = _get_field(params, "position")
    uri = _field_as_str(text_doc, "uri")
    variable = _field_as_str(params, "variable")
    if not uri or not variable:
        return None
    content = _document_content(ls, uri)
    if content is None:
        return None
    pos = _query_pos_from_lsp(
        _position_from_param(pos_obj)
    )
    path = _path_from_uri(uri)
    edit = _query.case_split_at(
        path, content, pos, str(variable), prelude=_prelude_for(path)
    )
    if edit is None:
        return None
    # Shape-shift to the LSP wire format: an LSP WorkspaceEdit with
    # `changes: {uri: [TextEdit]}`. Mirrors what the codeAction
    # handler emits for refine.
    return _workspace_edit_payload(uri, edit)


@_feature(ELIMINABLE_VARS_REQUEST)
def on_eliminable_vars_at(ls: LanguageServer, params: object) -> list[str]:
    """Custom request: return labels of in-scope hypotheses that
    ``eliminate`` can target.

    Params: ``{"textDocument": {"uri": "..."}, "position": {"line":
    int, "character": int}}``.  Editor clients call this to populate
    completion candidates when prompting for the hypothesis label.

    Result: a list of base names (sorted, deduplicated).  Empty when
    the cursor isn't on a ``?`` or no eliminable hypothesis is in
    scope.
    """
    text_doc = _get_field(params, "textDocument")
    pos_obj = _get_field(params, "position")
    uri = _field_as_str(text_doc, "uri")
    if not uri:
        return []
    content = _document_content(ls, uri)
    if content is None:
        return []
    pos = _query_pos_from_lsp(
        _position_from_param(pos_obj)
    )
    path = _path_from_uri(uri)
    return list(
        _query.eliminable_vars_at(path, content, pos, prelude=_prelude_for(path))
    )


@_feature(ELIMINATE_REQUEST)
def on_eliminate_at(
    ls: LanguageServer, params: object
) -> Optional[dict[str, object]]:
    """Custom request: return a WorkspaceEdit that uses the named
    hypothesis at the cursor's hole.

    Params: ``{"textDocument": {"uri": "..."}, "position": {"line":
    int, "character": int}, "label": str}``.  The cursor must sit on
    a ``?``; the ``label`` arg names which in-scope hypothesis to
    use.

    Result: ``{"changes": {<uri>: [{"range": Range, "newText":
    str}]}}`` (an LSP-shaped WorkspaceEdit) or ``null`` when the
    cursor isn't on a hole, the label isn't bound, or its formula's
    shape isn't in the supported template table (e.g. ``true``).
    """
    text_doc = _get_field(params, "textDocument")
    pos_obj = _get_field(params, "position")
    uri = _field_as_str(text_doc, "uri")
    label = _field_as_str(params, "label")
    if not uri or not label:
        return None
    content = _document_content(ls, uri)
    if content is None:
        return None
    pos = _query_pos_from_lsp(
        _position_from_param(pos_obj)
    )
    path = _path_from_uri(uri)
    edit = _query.eliminate_at(
        path, content, pos, str(label), prelude=_prelude_for(path)
    )
    if edit is None:
        return None
    return _workspace_edit_payload(uri, edit)


@_feature(INSTANTIATION_VARS_REQUEST)
def on_instantiation_vars_at(ls: LanguageServer, params: object) -> list[dict[str, object]]:
    """Custom request: the variables to give values for, to use the
    ``all`` given ``label`` at the hole.

    Params: ``{"textDocument", "position" (on a ``?``), "label": str}``.
    Result: ``[{"name": str, "type": str, "suggestions": [str]}]``, empty
    off a hole or when ``label`` isn't a local ``all`` given. See
    :func:`lsp.query.instantiation_vars_at`.
    """
    at = _at_position(ls, params)
    label = _field_as_str(params, "label")
    if at is None or not label:
        return []
    path, content, pos = at
    return [
        {"name": v.name, "type": v.type, "suggestions": list(v.suggestions)}
        for v in _query.instantiation_vars_at(path, content, pos, label, prelude=_prelude_for(path))
    ]


@_feature(INSTANTIATE_REQUEST)
def on_instantiate_at(ls: LanguageServer, params: object) -> Optional[dict[str, object]]:
    """Custom request: use the ``all`` given ``label`` at the hole with
    ``values`` for its variables.

    Params: ``{"textDocument", "position" (on a ``?``), "label": str,
    "values": [str]}``. Result: ``{"edit": WorkspaceEdit}`` putting
    ``have H: <formula> by label[values]`` before the ``?``, or
    ``{"message": str}`` when the values don't check; ``null`` off a hole
    or when ``label`` isn't a local given. See
    :func:`lsp.query.instantiate_at`.
    """
    uri = _field_as_str(_get_field(params, "textDocument"), "uri")
    at = _at_position(ls, params)
    label = _field_as_str(params, "label")
    values = _get_field(params, "values")
    if not uri or at is None or not label or not isinstance(values, list) \
            or not all(isinstance(v, str) for v in values):
        return None
    path, content, pos = at
    result = _query.instantiate_at(path, content, pos, label, values, prelude=_prelude_for(path))
    if result is None:
        return None
    if isinstance(result, str):
        return {"message": result}
    return {"edit": _workspace_edit_payload(uri, result)}


@_feature(GOAL_BINDERS_REQUEST)
def on_goal_binders_at(ls: LanguageServer, params: object) -> list[dict[str, object]]:
    """Custom request: the variables the goal at the hole binds up front.

    Params: ``{"textDocument", "position" (on a ``?``)}``. Result:
    ``[{"name": str, "type": str, "induction": bool}]``, outermost first;
    empty off a hole. See :func:`lsp.query.goal_binders_at`.
    """
    at = _at_position(ls, params)
    if at is None:
        return []
    path, content, pos = at
    return [
        {"name": b.name, "type": b.type, "induction": b.induction}
        for b in _query.goal_binders_at(path, content, pos, prelude=_prelude_for(path))
    ]


def _variable_step(
    ls: LanguageServer, params: object,
    step: Callable[..., Optional[_query.WorkspaceEdit]],
) -> Optional[dict[str, object]]:
    """The WorkspaceEdit ``step`` makes for ``params["variable"]`` at the
    hole, or ``None``."""
    uri = _field_as_str(_get_field(params, "textDocument"), "uri")
    at = _at_position(ls, params)
    variable = _field_as_str(params, "variable")
    if not uri or at is None or not variable:
        return None
    path, content, pos = at
    edit = step(path, content, pos, variable, prelude=_prelude_for(path))
    return None if edit is None else _workspace_edit_payload(uri, edit)


@_feature(ARBITRARY_REQUEST)
def on_arbitrary_at(ls: LanguageServer, params: object) -> Optional[dict[str, object]]:
    """Custom request: ``arbitrary`` for the variables the goal at the hole
    binds up front, up to and including ``variable``.

    Params: ``{"textDocument", "position" (on a ``?``), "variable": str}``.
    Result: a WorkspaceEdit, or ``null`` when the goal doesn't bind
    ``variable`` up front. See :func:`lsp.query.arbitrary_at`.
    """
    return _variable_step(ls, params, _query.arbitrary_at)


@_feature(INDUCTION_REQUEST)
def on_induction_at(ls: LanguageServer, params: object) -> Optional[dict[str, object]]:
    """Custom request: induction on ``variable`` at the hole, after
    ``arbitrary`` for the variables the goal binds before it.

    Params: ``{"textDocument", "position" (on a ``?``), "variable": str}``.
    Result: a WorkspaceEdit, or ``null`` when the goal doesn't bind
    ``variable`` up front or it can't be inducted on. See
    :func:`lsp.query.induction_at`.
    """
    return _variable_step(ls, params, _query.induction_at)


@_feature(MATCHING_GIVENS_REQUEST)
def on_matching_givens_at(ls: LanguageServer, params: object) -> list[str]:
    """Custom request: return labels of in-scope local proof
    bindings whose formula equals the goal at the cursor's hole.

    Params: ``{"textDocument": {"uri": "..."}, "position": {"line":
    int, "character": int}}``.  Editor clients call this to populate
    completion candidates when prompting for the hypothesis label.

    Result: a list of base names (sorted, deduplicated).  Empty when
    the cursor isn't on a ``?`` or no local binding matches the goal.
    """
    text_doc = _get_field(params, "textDocument")
    pos_obj = _get_field(params, "position")
    uri = _field_as_str(text_doc, "uri")
    if not uri:
        return []
    content = _document_content(ls, uri)
    if content is None:
        return []
    pos = _query_pos_from_lsp(
        _position_from_param(pos_obj)
    )
    path = _path_from_uri(uri)
    return list(
        _query.matching_givens_at(path, content, pos, prelude=_prelude_for(path))
    )


@_feature(FILL_FROM_GIVEN_REQUEST)
def on_fill_from_given_at(
    ls: LanguageServer, params: object
) -> Optional[dict[str, object]]:
    """Custom request: return a WorkspaceEdit that fills the cursor's
    hole with ``conclude <goal> by <label>``.

    Params: ``{"textDocument": {"uri": "..."}, "position": {"line":
    int, "character": int}, "label": str}``.  The cursor must sit on
    a ``?``; the ``label`` arg names which in-scope local hypothesis
    to use.

    Result: ``{"changes": {<uri>: [{"range": Range, "newText":
    str}]}}`` (an LSP-shaped WorkspaceEdit) or ``null`` when the
    cursor isn't on a hole, the label isn't bound, or the bound
    formula doesn't match the goal.
    """
    text_doc = _get_field(params, "textDocument")
    pos_obj = _get_field(params, "position")
    uri = _field_as_str(text_doc, "uri")
    label = _field_as_str(params, "label")
    if not uri or not label:
        return None
    content = _document_content(ls, uri)
    if content is None:
        return None
    pos = _query_pos_from_lsp(
        _position_from_param(pos_obj)
    )
    path = _path_from_uri(uri)
    edit = _query.fill_from_given_at(
        path, content, pos, str(label), prelude=_prelude_for(path)
    )
    if edit is None:
        return None
    return _workspace_edit_payload(uri, edit)


def _lemma_match_payload(m: _query.LemmaMatch) -> dict[str, object]:
    """Render a :class:`LemmaMatch` for the LSP wire.

    Mirrors the MCP shape produced by :func:`lsp.mcp_server._to_serializable`
    so editor clients see the same field names whether they came in
    via MCP or LSP: ``kind`` and ``unify_tier`` are the enum/string
    values, ``discharged_premises`` is a list of ``[premise,
    by_given]`` pairs.
    """
    return {
        "name": m.name,
        "kind": m.kind.value,
        "signature": m.signature,
        "module": m.module,
        "relevance": m.relevance,
        "unify_tier": m.unify_tier,
        "discharged_premises": [
            [premise, by_given] for premise, by_given in m.discharged_premises
        ],
    }


@_feature(AVAILABLE_LEMMAS_REQUEST)
def on_available_lemmas_at(
    ls: LanguageServer, params: object
) -> list[dict[str, object]]:
    """Custom request: return ranked lemmas relevant at the cursor.

    Params: ``{"textDocument": {"uri": "..."}, "position": {"line":
    int, "character": int}, "query": str?, "limit": int?}``.  Cursor
    on a ``?`` drives ranking by goal shape (unify tier first, then
    head/symbol/module heuristics); ``query`` filters by substring or
    goal-shape pattern with ``_`` placeholders; off-hole with no
    query is browse mode -- everything in scope, ranked by module
    proximity.

    Result: a list of ``{"name", "kind", "signature", "module",
    "relevance", "unify_tier", "discharged_premises"}`` dicts ordered
    best-first.  ``unify_tier`` is one of ``"full"``,
    ``"premises_remain"``, ``"rewrite_subterm"``, or ``null``;
    ``discharged_premises`` is a list of ``[premise_text, given_label]``
    pairs (non-empty only for the ``"full"`` tier).  Empty list when
    nothing is in scope or the ``query`` matches nothing.
    """
    text_doc = _get_field(params, "textDocument")
    pos_obj = _get_field(params, "position")
    uri = _field_as_str(text_doc, "uri")
    if not uri:
        return []
    content = _document_content(ls, uri)
    if content is None:
        return []
    pos = _query_pos_from_lsp(
        _position_from_param(pos_obj)
    )
    path = _path_from_uri(uri)
    query = _field_as_str(params, "query")
    limit_obj = _get_field(params, "limit")
    limit = limit_obj if isinstance(limit_obj, int) else 50
    matches = _query.available_lemmas_at(
        path, content, pos,
        query=query,
        prelude=_prelude_for(path),
        limit=limit,
    )
    return [_lemma_match_payload(m) for m in matches]


def _subterm_params(
    ls: LanguageServer, params: object
) -> Optional[tuple[str, str, str, _query.Position, list[int]]]:
    """``(uri, path, content, position, subterm)`` from the params of a
    subterm request, or ``None`` when they are incomplete."""
    uri = _field_as_str(_get_field(params, "textDocument"), "uri")
    subterm = _get_field(params, "subterm")
    if not uri or not isinstance(subterm, list) or not all(
        isinstance(i, int) for i in subterm
    ):
        return None
    content = _document_content(ls, uri)
    if content is None:
        return None
    pos = _query_pos_from_lsp(_position_from_param(_get_field(params, "position")))
    return uri, _path_from_uri(uri), content, pos, subterm


def _subterm_preview_payload(
    uri: str, preview: Optional[_query.SubtermPreview]
) -> Optional[dict[str, object]]:
    if preview is None:
        return None
    return {
        "outcome": preview.outcome,
        "goal": _json(preview.goal),
        "edit": None if preview.edit is None
        else _workspace_edit_payload(uri, preview.edit),
        "message": preview.message,
        "warnings": list(preview.warnings),
    }


@_feature(PREVIEW_REPLACE_AT_SUBTERM_REQUEST)
def on_preview_replace_at_subterm(
    ls: LanguageServer, params: object
) -> Optional[dict[str, object]]:
    """Custom request: ``replace`` applied to one subterm of the goal.

    Params: ``{"textDocument": {"uri"}, "position": Position (on a
    ``?``), "subterm": [int] (a path in the goal's formula tree),
    "equation": str (as written after ``replace``)}``.

    Result: ``{"outcome": "ok" | "invalid_path" | "error", "goal":
    Tree | null, "edit": WorkspaceEdit | null, "message": str | null,
    "warnings": [str]}`` or ``null`` off a hole. See
    :class:`lsp.query.SubtermPreview`.
    """
    parsed = _subterm_params(ls, params)
    equation = _field_as_str(params, "equation")
    if parsed is None or not equation:
        return None
    uri, path, content, pos, subterm = parsed
    return _subterm_preview_payload(uri, _query.preview_replace_at_subterm(
        path, content, pos, subterm, equation, prelude=_prelude_for(path)
    ))


@_feature(PREVIEW_EXPAND_AT_SUBTERM_REQUEST)
def on_preview_expand_at_subterm(
    ls: LanguageServer, params: object
) -> Optional[dict[str, object]]:
    """Custom request: ``expand`` applied to one subterm of the goal.

    Params: as ``deduce/previewReplaceAtSubterm``, with ``"names":
    [str]`` (the definitions to unfold) instead of ``"equation"``.
    Result: as ``deduce/previewReplaceAtSubterm``.
    """
    parsed = _subterm_params(ls, params)
    names = _get_field(params, "names")
    if parsed is None or not isinstance(names, list) or not names \
            or not all(isinstance(n, str) for n in names):
        return None
    uri, path, content, pos, subterm = parsed
    return _subterm_preview_payload(uri, _query.preview_expand_at_subterm(
        path, content, pos, subterm, names, prelude=_prelude_for(path)
    ))


@_feature(LEMMAS_FOR_SUBTERM_REQUEST)
def on_lemmas_for_subterm(
    ls: LanguageServer, params: object
) -> list[dict[str, object]]:
    """Custom request: ``deduce/availableLemmasAt`` ranked against one
    subterm of the goal. Params: as ``deduce/availableLemmasAt`` plus
    ``"subterm": [int]``. Result: as ``deduce/availableLemmasAt``."""
    parsed = _subterm_params(ls, params)
    if parsed is None:
        return []
    _, path, content, pos, subterm = parsed
    limit_obj = _get_field(params, "limit")
    matches = _query.lemmas_for_subterm(
        path, content, pos, subterm,
        query=_field_as_str(params, "query"),
        prelude=_prelude_for(path),
        limit=limit_obj if isinstance(limit_obj, int) else 50,
    )
    return [_lemma_match_payload(m) for m in matches]


def _at_position(
    ls: LanguageServer, params: object
) -> Optional[tuple[str, str, _query.Position]]:
    """``(path, content, position)`` from ``{"textDocument": {"uri"},
    "position"}`` params, or ``None`` when the document is unknown."""
    uri = _field_as_str(_get_field(params, "textDocument"), "uri")
    if not uri:
        return None
    content = _document_content(ls, uri)
    if content is None:
        return None
    pos = _query_pos_from_lsp(_position_from_param(_get_field(params, "position")))
    return _path_from_uri(uri), content, pos


@_feature(PREVIEW_CONCLUDE_AT_REQUEST)
def on_preview_conclude_at(ls: LanguageServer, params: object) -> object:
    """Custom request: would ``conclude <goal> by <label>`` prove the
    goal at the hole, modulo ``auto`` rules?

    Params: ``{"textDocument": {"uri"}, "position": Position (on a
    ``?``), "label": str}``. Result: ``{"outcome": "discharges" |
    "no_match" | "unbound" | "not_local", ...}`` with the normalized
    goal and given as trees, or ``null`` off a hole. See
    :func:`lsp.query.preview_conclude_at`.
    """
    at = _at_position(ls, params)
    label = _field_as_str(params, "label")
    if at is None or not label:
        return None
    path, content, pos = at
    return _json(_query.preview_conclude_at(
        path, content, pos, label, prelude=_prelude_for(path)
    ))


@_feature(APPLY_AT_REQUEST)
def on_apply_at(ls: LanguageServer, params: object) -> object:
    """Custom request: preview ``apply <theorem>[<args>] to ?`` at the
    hole.

    Params: ``{"textDocument": {"uri"}, "position": Position (on a
    ``?``), "theorem": str, "args": [str]?}``. Result: ``{"outcome":
    "ok" | "unifies_against" | "arity_mismatch" | ..., ...}`` with
    formulas as trees, or ``null`` off a hole. See
    :func:`lsp.query.apply_at`.
    """
    at = _at_position(ls, params)
    theorem = _field_as_str(params, "theorem")
    args = _get_field(params, "args")
    if at is None or not theorem or (
        args is not None
        and not (isinstance(args, list) and all(isinstance(a, str) for a in args))
    ):
        return None
    path, content, pos = at
    return _json(_query.apply_at(
        path, content, pos, theorem, args=args, prelude=_prelude_for(path)
    ))


@_feature(AUTO_RULES_AT_REQUEST)
def on_auto_rules_at(ls: LanguageServer, params: object) -> list[object]:
    """Custom request: the ``auto`` rewrite rules in scope at a position.

    Params: ``{"textDocument": {"uri"}, "position": Position}``.
    Result: ``[{"name": str, "equation": Tree | null, "module": str,
    "premises": [Tree]}]`` in the order the rewriter tries them.
    """
    at = _at_position(ls, params)
    if at is None:
        return []
    path, content, pos = at
    return [
        {
            "name": rule.name,
            "equation": _json(rule.equation),
            "module": rule.module,
            "premises": _json(rule.premises),
        }
        for rule in _query.auto_rules_at(path, content, pos, prelude=_prelude_for(path))
    ]


@_feature(INSERT_LEMMA_REQUEST)
def on_insert_lemma(
    ls: LanguageServer, params: object
) -> Optional[dict[str, object]]:
    """Custom request: return a tier-aware WorkspaceEdit that splices a
    reference to the named lemma at the cursor.

    Params: ``{"textDocument": {"uri": "..."}, "position": {"line":
    int, "character": int}, "name": str}``.  ``name`` must be in scope
    as a theorem, lemma, or postulate at ``position``.

    Result: ``{"changes": {<uri>: [{"range": Range, "newText":
    str}]}}`` (an LSP-shaped WorkspaceEdit) or ``null`` when ``name``
    isn't in scope at the cursor.

    Tier is recomputed server-side; see :func:`lsp.query.insert_lemma_at`
    for the four template shapes.
    """
    text_doc = _get_field(params, "textDocument")
    pos_obj = _get_field(params, "position")
    uri = _field_as_str(text_doc, "uri")
    name = _field_as_str(params, "name")
    if not uri or not name:
        return None
    content = _document_content(ls, uri)
    if content is None:
        return None
    pos = _query_pos_from_lsp(
        _position_from_param(pos_obj)
    )
    path = _path_from_uri(uri)
    edit = _query.insert_lemma_at(
        path, content, pos, str(name), prelude=_prelude_for(path)
    )
    if edit is None:
        return None
    return _workspace_edit_payload(uri, edit)


@_feature(PREVIEW_LEMMA_REQUEST)
def on_preview_lemma_at(
    ls: LanguageServer, params: object
) -> Optional[dict[str, object]]:
    """Custom request: check the step ``deduce/insertLemma`` would make
    at a hole, before it's made.

    Params: as ``deduce/insertLemma``, with ``position`` on a ``?``.

    Result: ``{"outcome": "ok" | "error", "goals": [Tree] (what the
    step leaves to prove; empty when it proves the goal), "edit":
    WorkspaceEdit (the step), "message": str | null, "warnings": [str]
    (the checker's warnings about the step)}``, or ``null`` off
    a hole or when ``name`` isn't in scope. See
    :class:`lsp.query.LemmaPreview`.
    """
    uri = _field_as_str(_get_field(params, "textDocument"), "uri")
    at = _at_position(ls, params)
    name = _field_as_str(params, "name")
    if not uri or at is None or not name:
        return None
    path, content, pos = at
    preview = _query.preview_lemma_at(
        path, content, pos, name, prelude=_prelude_for(path)
    )
    if preview is None:
        return None
    return {
        "outcome": preview.outcome,
        "goals": [_json(g) for g in preview.goals],
        "edit": _workspace_edit_payload(uri, preview.edit),
        "message": preview.message,
        "warnings": list(preview.warnings),
    }


# --- Entry point ---------------------------------------------------------


def main() -> None:
    """Run the server over stdio. Used as the ``__main__`` entry."""
    from lsp.library import default_snapshot_dir, set_snapshot_dir

    # Load the post-prelude state from disk instead of re-checking the
    # stdlib in every new server process (issue #1217).
    set_snapshot_dir(default_snapshot_dir())
    server.start_io()


if __name__ == "__main__":
    main()
