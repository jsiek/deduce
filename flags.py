from enum import Enum
import os
from pathlib import Path
from typing import TYPE_CHECKING, Callable, Optional

if TYPE_CHECKING:
  from checker_proofs import StepRecord
  from lsp.debugger import Debugger

class VerboseLevel(Enum):
  NONE = 0
  CURR_ONLY = 1
  FULL = 2

# Python recursion limit used by every Deduce entry point (CLI, test
# harness, LSP/DAP/MCP servers); keep it in one place so the bound is
# consistent across entry points (issue #1021). Computing with a ``Nat``
# recurses once per ``suc``, so this bounds how large a ``Nat`` Deduce
# can compute with. CPython 3.12 raises a clean ``RecursionError``
# rather than crashing when the C stack is exhausted, so raising this
# is safe from segfaults.
RECURSION_LIMIT: int = 40000

# Largest ``Nat`` literal (``ℕ1000``) Deduce accepts, and the largest
# ``Nat`` that the checker computes directly. A ``Nat`` literal is the
# chain ``suc(…(zero))``, and walking it recurses once per ``suc``;
# ``ℕ4000`` already exceeds ``RECURSION_LIMIT`` (#1432). Rejecting larger
# ``Nat`` literals at parse time gives a located error instead (issue
# #1021). ``UInt`` and ``Int`` literals have no such limit: they are
# stored as their number.
MAX_NAT_LITERAL: int = 1000

# flag for displaying uniquified names

unique_names: bool = False

def set_unique_names(b: bool) -> None:
  global unique_names
  unique_names = b

def get_unique_names() -> bool:
  global unique_names
  return unique_names

# flag for verbose trace
#
# `verbose` carries two value shapes: the literal `False` sentinel
# (used as the off-state and as the falsy value returned by
# `get_verbose` when the level is `NONE`) and a `VerboseLevel`. Callers
# rely on both: `if get_verbose():` for truthiness, and
# `if get_verbose() == VerboseLevel.CURR_ONLY:` for level checks.

verbose: bool | VerboseLevel = False

def set_verbose(b: bool | VerboseLevel) -> None:
  global verbose
  verbose = b

def get_verbose() -> bool | VerboseLevel:
  global verbose
  if verbose == VerboseLevel.NONE:
    return False
  return verbose

def print_verbose(msg_thunk: Callable[[], str]) -> None:
  if get_verbose():
    print(msg_thunk())

# flag for expect fail

expect_fail_flag: bool = False

def expect_fail() -> bool:
  return expect_fail_flag

def set_expect_fail(b: bool) -> None:
  global expect_fail_flag
  expect_fail_flag = b

# flag for expect static_fail

expect_static_fail_flag: bool = False

def expect_static_fail() -> bool:
  return expect_static_fail_flag

def set_expect_static_fail(b: bool) -> None:
  global expect_static_fail_flag
  expect_static_fail_flag = b

# flag for import directories

# Searched in the order added. A directory already present under another
# spelling (e.g. `lib` and its absolute path) is not added again, so the
# file an import resolves to, and the path errors print, do not change
# between runs (#1246).
import_directories: list[str] = []

def init_import_directories() -> None:
  add_import_directory(".")
  lib_config_path = Path(os.path.expanduser("~/.config/deduce/libraries"))
  if lib_config_path.exists() and lib_config_path.is_file():
    with open(lib_config_path, 'r') as lib_config_file:
      for line in lib_config_file:
        add_import_directory(line.strip())


def get_import_directories() -> list[str]:
  if (get_verbose()):
    print("import directories: ", import_directories)
  return import_directories


def add_import_directory(dir: str) -> None:
  real = os.path.realpath(dir)
  if all(os.path.realpath(d) != real for d in import_directories):
    import_directories.append(dir)

# The LSP workspace folder that holds the file being checked, if any
# (#1225). Its imports resolve there first, ahead of the import
# directories, and never in another workspace's folder. Set by
# ``lsp.library.check_file`` for each check.
workspace_folder: Optional[str] = None

def get_workspace_folder() -> Optional[str]:
  return workspace_folder

def set_workspace_folder(folder: Optional[str]) -> None:
  global workspace_folder
  workspace_folder = folder

# The standard-library modules that every file outside `lib/` imports
# automatically, whether it is checked itself or reached through an
# `import` (#1459). Set by ``lsp.library.check_file`` from the prelude of
# each check, so it is empty under `--no-stdlib` and for files in `lib/`.
import_prelude: tuple[str, ...] = ()

def get_import_prelude() -> tuple[str, ...]:
  return import_prelude

def set_import_prelude(prelude: tuple[str, ...]) -> None:
  global import_prelude
  import_prelude = prelude

# flag for recursive descent parser

recursive_descent: bool = True

def get_recursive_descent() -> bool:
  global recursive_descent
  return recursive_descent


def set_recursive_descent(b: bool) -> None:
  global recursive_descent
  recursive_descent = b

# flag for experimental imperative syntax

experimental_imperative: bool = False

def get_experimental_imperative() -> bool:
  global experimental_imperative
  return experimental_imperative

def set_experimental_imperative(b: bool) -> None:
  global experimental_imperative
  experimental_imperative = b

# flag for quiet mode (primarily for testing errors)

quiet_mode: bool = False

def get_quiet_mode() -> bool:
  global quiet_mode
  return quiet_mode

def set_quiet_mode(b: bool) -> None:
  global quiet_mode
  quiet_mode = b

# flag for checking to see if we need to re-deduce imported files

check_imports: bool = True

def get_check_imports() -> bool:
  global check_imports
  return check_imports

def set_check_imports(b: bool) -> None:
  global check_imports
  check_imports = b

# `deduce.py --no-check-proofs`: don't check the proofs of the given
# file either, as when compiling a library whose proofs are checked
# elsewhere.

check_proofs: bool = True

def get_check_proofs() -> bool:
  return check_proofs

def set_check_proofs(b: bool) -> None:
  global check_proofs
  check_proofs = b

# Self-checks of the checker's own passes, such as
# `check_post_uniquify_invariants`. They walk every module, prelude
# included, so they are too slow for every run (#1387); the test harness
# `test-deduce.py` turns them on.

check_invariants: bool = False

def get_check_invariants() -> bool:
  return check_invariants

def set_check_invariants(b: bool) -> None:
  global check_invariants
  check_invariants = b

# flag for LSP-targeted hole queries: when set to (line, column), the
# proof checker treats every `?` hole at a different location as a
# successful proof of its goal, and only raises IncompleteProof at the
# hole matching this location. None (the default) preserves the
# raise-on-first-hole behavior used by the CLI.

target_hole_location: Optional[tuple[int, int]] = None

def get_target_hole_location() -> Optional[tuple[int, int]]:
  global target_hole_location
  return target_hole_location

def set_target_hole_location(loc: Optional[tuple[int, int]]) -> None:
  global target_hole_location
  target_hole_location = loc

# active debugger session (Phase 5 / Step 21).  ``None`` in non-debug
# runs; the hook callbacks in ``proof_checker.check_proofs`` and
# ``abstract_syntax.do_function_call`` / ``Call.reduce`` short-circuit
# on ``None`` so debugger-disabled runs pay only one attribute load
# per hook site.  Set by ``lsp.library.check_file`` for the duration
# of one call (paired ``set_debugger(d)`` / ``set_debugger(None)`` in
# a try/finally).
#
# The Debugger import is type-only to avoid an import cycle: flags.py
# sits at the bottom of the import stack and lsp.debugger imports from it.

debugger: Optional["Debugger"] = None

def get_debugger() -> Optional["Debugger"]:
  global debugger
  return debugger

def set_debugger(d: Optional["Debugger"]) -> None:
  global debugger
  debugger = d

# Per-step proof annotations for ``lsp.query.proof_outline`` (#1214).
# ``None`` outside an outline run; otherwise ``check_proof_of`` and
# ``check_proof`` record each proof node they visit here, keyed by its
# source range (see ``checker_proofs.record_step``), and ``check_deduce``
# bypasses its per-statement cache so every proof is visited.

proof_outline: Optional[dict[tuple[object, ...], "StepRecord"]] = None

def get_proof_outline() -> Optional[dict[tuple[object, ...], "StepRecord"]]:
  return proof_outline

def set_proof_outline(
    steps: Optional[dict[tuple[object, ...], "StepRecord"]]) -> None:
  global proof_outline
  proof_outline = steps

# Display-only aliases mapping a view's source-type name to the view's
# public name. Populated when a `view` declaration is processed
# (`Env.declare_view`). Consulted by `name2str` so a private source
# type like `Binary` is shown as `UInt` in printed types and goals.

view_source_aliases: dict[str, str] = {}

def register_view_source_alias(source_name: str, view_name: str) -> None:
  global view_source_aliases
  view_source_aliases[source_name] = view_name

def lookup_view_source_alias(name: str) -> Optional[str]:
  global view_source_aliases
  return view_source_aliases.get(name)

# Nested counter that suppresses view-source aliasing in `name2str`.
# Bumped by `ViewDecl.pretty_print` so the view's own declaration
# still names its underlying source type instead of self-referentially
# rendering as the view name.

_suppress_view_alias_depth: int = 0

def push_suppress_view_alias() -> None:
  global _suppress_view_alias_depth
  _suppress_view_alias_depth += 1

def pop_suppress_view_alias() -> None:
  global _suppress_view_alias_depth
  _suppress_view_alias_depth -= 1

def view_aliasing_suppressed() -> bool:
  return _suppress_view_alias_depth > 0

# Postulate report (`deduce.py --postulates`).  When enabled, every
# imported module is re-checked even if its `.thm` file is up to date,
# and while each top-level statement is checked, `implicit_uses`
# collects the names of theorems it uses without naming them: auto
# rules that fire, the proofs behind `associative` declarations, and
# `inductive` principles.
postulate_report: bool = False

def get_postulate_report() -> bool:
  return postulate_report

def set_postulate_report(b: bool) -> None:
  global postulate_report
  postulate_report = b

implicit_uses: set[str] | None = None

def record_implicit_use(name: str) -> None:
  if implicit_uses is not None:
    implicit_uses.add(name)

def swap_implicit_uses(uses: set[str] | None) -> set[str] | None:
  """Install `uses` as the recording set and return the previous one."""
  global implicit_uses
  old = implicit_uses
  implicit_uses = uses
  return old
