"""Concrete top-level ``Statement`` nodes — the declarations of a module.

Scope: every dataclass node that can appear at the top level of a ``.pf``
file, together with the bookkeeping that supports them across imports.
This covers the ``Declaration`` family (``Theorem``, ``Postulate``,
``Predicate``, ``Union``, ``TypeAlias``, ``ObjectDecl``, ``ObserverDecl``,
``ResourceDecl``,
``RecFun``, ``GenRecFun``, ``ViewDecl``, ``Define``,
``Import``) and the non-``Declaration``
statements (``Auto``, ``Inductive``, ``Module``, ``Export``,
``Associative``, ``Trace``, ``Assert``, ``Print``). Their AST helpers
(``Constructor``, ``Rule``, ``FunCase``) also live here because they only
make sense as parts of these declarations.

Module-level state for cross-module bookkeeping lives here too:
``uniquified_modules`` (the registry of already-checked modules consulted
by ``Import``), ``find_private_lemma_definers``, ``find_file`` (the
import-path resolver), ``get_predicate_decl``, and helpers like
``extend``/``overwrite`` for inserting into name environments.

Goes here:
  * a new top-level statement form
  * helpers/registries scoped to one declaration kind, or to whole-module
    import bookkeeping

Does NOT go here:
  * the immutable proof-checker ``Env`` and ``Binding`` types (``env``)
  * proof-checking logic — that lives in ``proof_checker`` / ``checker_*``
"""

from __future__ import annotations

import hashlib
import re
from contextlib import contextmanager
from dataclasses import fields, replace
from typing import TYPE_CHECKING, ClassVar, Iterator, Sequence

from .core import *
from .terms import *
from .proofs import *
from flags import get_import_prelude, set_import_prelude

if TYPE_CHECKING:
    from .env import Env
    from .ops import uniquify_deduce
    from .concepts import ConceptMember, ConceptRef, WhereClause, where_params

@dataclass
class Declaration(Statement):
  name: str
  visibility: str = field(default='public', kw_only=True)

  def key(self) -> str:
      if is_operator_name(self.name):
          return 'operator ' + name2str(self.name)
      else:
          return name2str(self.name)

  def print_theorems_statement(self, f: TextIO) -> None:
      # A `.thm` file shows the module's public interface: nothing for a
      # private declaration, and only the signature of an opaque one,
      # whose definition other modules cannot use.
      if self.visibility == 'private':
        return
      signature = self.opaque_signature() if self.visibility == 'opaque' else None
      print(signature if signature is not None else self.pretty_print(0), file=f)

  def opaque_signature(self) -> str | None:
      # Overridden by the declarations that can be opaque.
      return None

  def visibility_prefix(self) -> str:
      # Source-level visibility keywords that prefix a declaration head.
      # `default` is the historical "no keyword written" sentinel and
      # `public` is its concrete spelling once normalised — neither emits
      # a prefix. Lemma/private theorems handle their own surface form.
      if self.visibility in ('private', 'opaque'):
        return self.visibility + ' '
      return ''

  def _skip_export(self, importing_module: str) -> bool:
    # A private declaration is visible only within its own module.
    return self.visibility == 'private' \
        and importing_module != get_current_module()

  # Function-like declarations (`Define`, `RecFun`, ...) permit several
  # definitions sharing a base name, so they accumulate overloads via
  # `extend`; other declarations just overwrite their single name.
  _exports_overload: ClassVar[bool] = False

  def collect_exports(self, export_env: UniquifyEnv, importing_module: str) -> None:
    # Default: export this declaration's single name. Subclasses that
    # export additional names (constructors, rules) or use a different
    # visibility rule override this.
    if self._skip_export(importing_module):
      return
    if self._exports_overload:
      extend(export_env, base_name(self.name), self.name, self.location)
    else:
      export_env[base_name(self.name)] = [self.name]

  def reduce(self, env: object) -> Self:
    # A declaration is not a reducible term: reducing or substituting into
    # one yields the declaration unchanged. (The recursive `AST` default is
    # only meaningful for terms; declarations that live in the runtime
    # environment as values -- `RecFun`, `GenRecFun` -- rely
    # on this.)
    return self

  def substitute(self, sub: object) -> Self:
    return self

################ Statements ######################################

## Updates the environment with a name, creating overloads
def extend(env: UniquifyEnv, name: str, new_name: str, loc: Meta) -> None:
  if name in env['no overload']:
    ty = env['no overload'][name]
    user_error(loc, f"Cannot overload {ty} names. {name} is already defined as a {ty}")

  if name in env.keys():
      if not new_name in env[name]:
          env[name].append(new_name)
  else:
    env[name] = [new_name]

# The uniquify environment's entry for the names that the first function
# of a mutually recursive group declares for the others (`RecFun.uniquify`).
# No identifier contains a space.
_MUTUAL = ' mutual'

## Overwrites a value in the environment, with a warning
def overwrite(env: UniquifyEnv, name: str, new_name: str, loc: Meta,
              warn: bool = True) -> None:
  if name in env['no overload']:
    ty = env['no overload'][name]
    user_error(loc, f"Cannot overload {ty} names. {name} is already defined as a {ty}")

  if warn and base_name(name) != "_" and name in env.keys():
    warning(loc, f"WARNING: {name} is already defined")
  env[name] = [new_name]

@dataclass
class FrameExpr(AST):
  def pretty_print(self, indent: int) -> str:
      return indent*' ' + str(self)

@dataclass
class FrameTerm(FrameExpr):
  subject: Term

  def __str__(self) -> str:
    return str(self.subject)

@dataclass
class FrameFootprint(FrameExpr):
  subject: Term

  def __str__(self) -> str:
    return 'footprint(' + str(self.subject) + ')'

@dataclass
class FrameEmpty(FrameExpr):

  def __str__(self) -> str:
    return '{}'

################ Imperative procedure bodies ####################
#
# Parser/AST only (experimental imperative layer, issue #854 Phase 1d).
# These nodes represent the statements inside a `proc` body. They are
# rejected before proof checking -- there is no assignment semantics,
# frame checking, or loop verification here. All expression subparts are
# ordinary `Term`/`Formula` ASTs.

def _pretty_block(stmts: List['ImpStmt'], indent: int) -> str:
  # Render a `{ ... }` imperative block. Whitespace is cosmetic -- the
  # lexer ignores it -- so the point is only to reparse identically.
  if not stmts:
    return '{\n' + indent * ' ' + '}'
  lines = '\n'.join(s.pretty_print(indent + 2) for s in stmts)
  return '{\n' + lines + '\n' + indent * ' ' + '}'

@dataclass
class PostconditionRef(Proof):
  # A qualified call-postcondition reference such as `h.valid_post`, used
  # inside a proof clause (`by h.valid_post`). `subject` is a prior call
  # label (`call f(..) as h`) and `field` names one of the callee's
  # labelled postconditions. Parser/AST only: the names are not resolved
  # here -- tying `subject` to its call label and `field` to a labelled
  # postcondition is a later verifier phase. The default `_map_children`
  # uniquify leaves both (plain string) fields untouched.
  subject: str
  field: str

  def pretty_print(self, indent: int) -> str:
    return base_name(self.subject) + '.' + base_name(self.field)

  def __str__(self) -> str:
    return base_name(self.subject) + '.' + base_name(self.field)

@dataclass
class ImpStmt(AST):
  def pretty_print(self, indent: int) -> str:
    return indent * ' ' + str(self)

@dataclass
class LValueVar(AST):
  name: str

  def __str__(self) -> str:
    return base_name(self.name)

@dataclass
class LValueIndex(AST):
  array: str
  index: Term

  def __str__(self) -> str:
    return base_name(self.array) + '[' + str(self.index) + ']'

@dataclass
class LValueField(AST):
  subject: str
  field: str

  def __str__(self) -> str:
    return base_name(self.subject) + '.' + base_name(self.field)

@dataclass
class ImpCallExpr(AST):
  # A `call f(args)` used as the right-hand side of a `var`/assignment,
  # optionally introducing a call label with `as h`. Distinct from the
  # `ImpCall` statement form: this one produces a value.
  call: Term
  label: Optional[str] = None

  def __str__(self) -> str:
    result = 'call ' + str(self.call)
    if self.label is not None:
      result += ' as ' + base_name(self.label)
    return result

@dataclass
class ImpAlloc(AST):
  # A `new Obj<T..>(args)` allocation used as the right-hand side of a
  # `var`/assignment inside a `proc` body (Phase 1l, issue #1107). Parsed as
  # inert syntax: no object allocation, `Ref<T>` checking, field visibility,
  # or constructor arity checking (those are Phase 3). The pure-term `new`
  # stays rejected -- allocation is only reachable directly after `:=`.
  object_name: str
  type_args: List[Type]
  args: List[Term]

  def __str__(self) -> str:
    result = 'new ' + base_name(self.object_name)
    if self.type_args:
      result += '<' + ', '.join(str(t) for t in self.type_args) + '>'
    return result + '(' + ', '.join(str(a) for a in self.args) + ')'

@dataclass
class ImpVar(ImpStmt):
  name: str
  type_annot: Optional[Type]
  rhs: Term | ImpCallExpr | ImpAlloc
  ghost: bool = False

  def __str__(self) -> str:
    prefix = 'ghost var ' if self.ghost else 'var '
    annot = ': ' + str(self.type_annot) if self.type_annot is not None else ''
    return prefix + base_name(self.name) + annot + ' := ' + str(self.rhs)

@dataclass
class ImpAssign(ImpStmt):
  lhs: LValueVar | LValueIndex | LValueField
  rhs: Term | ImpCallExpr | ImpAlloc

  def __str__(self) -> str:
    return str(self.lhs) + ' := ' + str(self.rhs)

@dataclass
class ImpIf(ImpStmt):
  cond: Term
  then_body: List['ImpStmt']
  else_body: Optional[List['ImpStmt']] = None

  def pretty_print(self, indent: int) -> str:
    pad = indent * ' '
    result = pad + 'if ' + str(self.cond) + ' ' \
        + _pretty_block(self.then_body, indent)
    if self.else_body is not None:
      result += ' else ' + _pretty_block(self.else_body, indent)
    return result

  def __str__(self) -> str:
    return self.pretty_print(0)

@dataclass
class ImpWhile(ImpStmt):
  cond: Term
  invariants: List[Term]
  modifies: List[FrameExpr]
  decreases: Optional[Term]
  body: List['ImpStmt']
  established: Optional[Proof] = None
  preserved: Optional[Proof] = None
  decreases_proof: Optional[Proof] = None

  def pretty_print(self, indent: int) -> str:
    pad = indent * ' '
    spec_pad = (indent + 2) * ' '
    lines = [pad + 'while ' + str(self.cond)]
    for inv in self.invariants:
      lines.append(spec_pad + 'invariant ' + str(inv))
    if self.modifies:
      lines.append(spec_pad + 'modifies '
                   + ', '.join(str(f) for f in self.modifies))
    if self.established is not None:
      lines.append(spec_pad + 'established by ' + str(self.established))
    if self.preserved is not None:
      lines.append(spec_pad + 'preserved by ' + str(self.preserved))
    if self.decreases is not None:
      decreases_line = spec_pad + 'decreases ' + str(self.decreases)
      if self.decreases_proof is not None:
        decreases_line += ' by ' + str(self.decreases_proof)
      lines.append(decreases_line)
    header = '\n'.join(lines)
    return header + '\n' + pad + _pretty_block(self.body, indent)

  def __str__(self) -> str:
    return self.pretty_print(0)

@dataclass
class ImpAssert(ImpStmt):
  formula: Term
  proof: Optional[Proof] = None

  def __str__(self) -> str:
    result = 'assert ' + str(self.formula)
    if self.proof is not None:
      result += ' by ' + str(self.proof)
    return result

@dataclass
class ImpAssume(ImpStmt):
  formula: Term

  def __str__(self) -> str:
    return 'assume ' + str(self.formula)

@dataclass
class ImpCall(ImpStmt):
  call: Term
  label: Optional[str] = None
  proof: Optional[Proof] = None

  def __str__(self) -> str:
    result = 'call ' + str(self.call)
    if self.label is not None:
      result += ' as ' + base_name(self.label)
    if self.proof is not None:
      result += ' by ' + str(self.proof)
    return result

@dataclass
class ImpReturn(ImpStmt):
  value: Term

  def __str__(self) -> str:
    return 'return ' + str(self.value)

def _resolve_local(name: str, env: UniquifyEnv) -> str:
  # Resolve an assignment-target name to its unique binding when one is in
  # scope. Assignment targets are plain strings (not `Var` nodes), so this
  # is best-effort: field names and not-yet-supported globals stay as-is.
  names = env.get(name)
  return names[0] if names else name

def _uniquify_lvalue(lv: LValueVar | LValueIndex | LValueField,
                     env: UniquifyEnv,
                     ctx: UniquifyContext) -> LValueVar | LValueIndex | LValueField:
  if isinstance(lv, LValueIndex):
    return LValueIndex(lv.location, _resolve_local(lv.array, env),
                       lv.index.uniquify(env, ctx))
  if isinstance(lv, LValueField):
    return LValueField(lv.location, _resolve_local(lv.subject, env), lv.field)
  return LValueVar(lv.location, _resolve_local(lv.name, env))

def _uniquify_imp_rhs(rhs: Term | ImpCallExpr | ImpAlloc, env: UniquifyEnv,
                      ctx: UniquifyContext) -> Term | ImpCallExpr | ImpAlloc:
  # A `var`/assignment right-hand side is an ordinary term, a `call f(..) as h`
  # expression, or a `new Obj<T..>(args)` allocation. For the call form,
  # resolve the call term's subparts but leave the label as-is (see the
  # proof-clause note in `ProcDecl.uniquify`). For the allocation form,
  # resolve the type and term arguments but leave the object name as-is
  # (object resolution is a later verifier phase).
  if isinstance(rhs, ImpCallExpr):
    return ImpCallExpr(rhs.location, rhs.call.uniquify(env, ctx), rhs.label)
  if isinstance(rhs, ImpAlloc):
    return ImpAlloc(rhs.location, rhs.object_name,
                    [t.uniquify(env, ctx) for t in rhs.type_args],
                    [a.uniquify(env, ctx) for a in rhs.args])
  return rhs.uniquify(env, ctx)

def _uniquify_imp_proof(proof: Optional[Proof], env: UniquifyEnv,
                        ctx: UniquifyContext) -> Optional[Proof]:
  # A `by` proof clause. Uniquify it so its embedded term/type subparts are
  # resolved (no pre-uniquify `Var` may survive). Bare proof-slot labels
  # resolve because `ProcDecl.uniquify` pre-binds the out-of-line proof-block
  # labels; `PostconditionRef` (`h.valid_post`) carries plain-string names
  # that the default walker leaves alone -- tying them to a call label is a
  # later verifier phase.
  return proof.uniquify(env, ctx) if proof is not None else None

def _uniquify_imp_stmt(s: ImpStmt, env: UniquifyEnv,
                       ctx: UniquifyContext, declared: set[str]) -> ImpStmt:
  # `env` is the enclosing block's environment; a `var` declaration mutates
  # it so later statements in the same block see the binding. Nested blocks
  # receive a copy so their locals do not leak outward. `declared` names the
  # vars bound *in this block*, so redeclaring a name in the same block warns
  # while shadowing an outer-block binding (a distinct alpha-renamed local)
  # does not.
  if isinstance(s, ImpVar):
    new_rhs = _uniquify_imp_rhs(s.rhs, env, ctx)
    new_type = (s.type_annot.uniquify(env, ctx)
                if s.type_annot is not None else None)
    new_name = generate_name(s.name, ctx)
    overwrite(env, s.name, new_name, s.location, warn=s.name in declared)
    declared.add(s.name)
    return ImpVar(s.location, new_name, new_type, new_rhs, s.ghost)
  if isinstance(s, ImpAssign):
    return ImpAssign(s.location, _uniquify_lvalue(s.lhs, env, ctx),
                     _uniquify_imp_rhs(s.rhs, env, ctx))
  if isinstance(s, ImpIf):
    new_cond = s.cond.uniquify(env, ctx)
    then_body = _uniquify_imp_block(s.then_body, copy_dict(env), ctx)
    else_body = (_uniquify_imp_block(s.else_body, copy_dict(env), ctx)
                 if s.else_body is not None else None)
    return ImpIf(s.location, new_cond, then_body, else_body)
  if isinstance(s, ImpWhile):
    new_cond = s.cond.uniquify(env, ctx)
    new_invariants = [inv.uniquify(env, ctx) for inv in s.invariants]
    new_modifies = [f.uniquify(env, ctx) for f in s.modifies]
    new_decreases = (s.decreases.uniquify(env, ctx)
                     if s.decreases is not None else None)
    body = _uniquify_imp_block(s.body, copy_dict(env), ctx)
    return ImpWhile(s.location, new_cond, new_invariants, new_modifies,
                    new_decreases, body,
                    _uniquify_imp_proof(s.established, env, ctx),
                    _uniquify_imp_proof(s.preserved, env, ctx),
                    _uniquify_imp_proof(s.decreases_proof, env, ctx))
  if isinstance(s, ImpAssert):
    return ImpAssert(s.location, s.formula.uniquify(env, ctx),
                     _uniquify_imp_proof(s.proof, env, ctx))
  if isinstance(s, ImpAssume):
    return ImpAssume(s.location, s.formula.uniquify(env, ctx))
  if isinstance(s, ImpCall):
    return ImpCall(s.location, s.call.uniquify(env, ctx), s.label,
                   _uniquify_imp_proof(s.proof, env, ctx))
  if isinstance(s, ImpReturn):
    return ImpReturn(s.location, s.value.uniquify(env, ctx))
  return s

def _uniquify_imp_block(stmts: List[ImpStmt], env: UniquifyEnv,
                        ctx: UniquifyContext) -> List[ImpStmt]:
  # A fresh `declared` set per block: names bound in an enclosing block are
  # inherited via `env` but do not count as same-block redeclarations here.
  declared: set[str] = set()
  return [_uniquify_imp_stmt(s, env, ctx, declared) for s in stmts]

@dataclass
class ProcParam(AST):
  name: str
  typ: Type
  ghost: bool = False

  def __str__(self) -> str:
    prefix = 'ghost ' if self.ghost else ''
    return prefix + base_name(self.name) + ': ' + str(self.typ)

@dataclass
class ProcSpec(AST):
  keyword: str
  value: Term | List[FrameExpr]
  label: Optional[str] = None

  def __str__(self) -> str:
    if isinstance(self.value, list):
      value = ', '.join(str(t) for t in self.value)
    else:
      value = str(self.value)
    label = ''
    if self.label is not None:
      label = base_name(self.label) + ': '
    return self.keyword + ' ' + label + value

  def pretty_print(self, indent: int) -> str:
    return indent * ' ' + str(self)

@dataclass
class ProcProofEntry(AST):
  # One `label { proof }` entry of a procedure's out-of-line `proof ... end`
  # block. The label is the proof-slot name cited by a `by label` clause
  # somewhere in the procedure; the proof is an ordinary Deduce proof.
  label: str
  proof: Proof

  def pretty_print(self, indent: int) -> str:
    pad = indent * ' '
    return pad + base_name(self.label) + ' {\n' \
      + self.proof.pretty_print(indent + 2) + '\n' + pad + '}'

  def __str__(self) -> str:
    return self.pretty_print(0)


def _decl_signature_header(visibility_prefix: str, keyword: str, name: str,
                           type_params: List[str],
                           params: List[ProcParam]) -> str:
  """Format the shared ``<vis> keyword name<T..>(params)`` head of a
  procedure/observer/resource declaration. Callers append whatever follows
  (return type, specs, reads clauses, or body)."""
  if get_verbose():
    shown_name = name
    typarams = type_params
  else:
    shown_name = base_name(name)
    typarams = [base_name(t) for t in type_params]
  header = visibility_prefix + keyword + ' ' + shown_name
  if typarams:
    header += '<' + ','.join(typarams) + '>'
  header += '(' + ', '.join(str(p) for p in params) + ')'
  return header


def _uniquify_decl_params(params: List[ProcParam], body_env: UniquifyEnv,
                          uniq_ctx: UniquifyContext) -> List[ProcParam]:
  """Alpha-rename a procedure/observer/resource parameter list into
  ``body_env``, returning the freshly-named parameters."""
  new_params: List[ProcParam] = []
  for param in params:
    new_typ = param.typ.uniquify(body_env, uniq_ctx)
    new_param_name = generate_name(param.name, uniq_ctx)
    overwrite(body_env, param.name, new_param_name, param.location)
    new_params.append(ProcParam(param.location, new_param_name,
                                new_typ, param.ghost))
  return new_params


def _indent_multiline(text: str, indent: int) -> str:
  """Indent every line of ``text`` by ``indent`` spaces, trimming trailing
  whitespace and terminating with a single newline."""
  return indent * ' ' + text.replace('\n', '\n' + indent * ' ').rstrip() + '\n'


@dataclass
class ProcDecl(Declaration):
  type_params: List[str]
  params: List[ProcParam]
  return_type: Optional[Type]
  specs: List[ProcSpec]
  body: List[ImpStmt] = field(default_factory=list)
  proof_block: List[ProcProofEntry] = field(default_factory=list)
  # The uniquified name bound to `result` inside postconditions. Filled in by
  # `uniquify` for procedures with a return type (None otherwise), so the
  # signature type-checker knows which name to give the declared return type.
  result_name: Optional[str] = None

  def __str__(self) -> str:
    return self.pretty_print(0)

  def pretty_print(self, indent: int) -> str:
    pad = indent * ' '
    header = pad + _decl_signature_header(self.visibility_prefix(), 'proc',
                                          self.name, self.type_params,
                                          self.params)
    if self.return_type is not None:
      header += ' -> ' + str(self.return_type)
    if self.specs:
      header += '\n' + '\n'.join(spec.pretty_print(indent + 2)
                                 for spec in self.specs)
    result = header + '\n' + pad + _pretty_block(self.body, indent)
    if self.proof_block:
      entries = '\n'.join(entry.pretty_print(indent + 2)
                          for entry in self.proof_block)
      result += '\n' + pad + 'proof\n' + entries + '\n' + pad + 'end'
    return result

  def uniquify(self, env: object, ctx: object) -> ProcDecl:
    env_map = cast(UniquifyEnv, env)
    uniq_ctx = cast(UniquifyContext, ctx)
    if self.name in env_map.keys():
      user_error(self.location,
                 "proc names may not be overloaded: " + base_name(self.name))
    new_name = generate_name(self.name, uniq_ctx)
    overwrite(env_map, self.name, new_name, self.location)
    env_map['no overload'][self.name] = 'proc'

    proc_env, new_type_params = uniquify_type_params(
        env_map, self.type_params, uniq_ctx, self.location, overwrite)

    new_params = []
    seen_params: set[str] = set()
    for param in self.params:
      if base_name(param.name) in seen_params:
        user_error(param.location,
                   "duplicate proc parameter name: " + base_name(param.name))
      seen_params.add(base_name(param.name))
      new_typ = param.typ.uniquify(proc_env, uniq_ctx)
      new_param_name = generate_name(param.name, uniq_ctx)
      overwrite(proc_env, param.name, new_param_name, param.location)
      new_params.append(ProcParam(param.location, new_param_name,
                                  new_typ, param.ghost))

    new_return_type = (
        self.return_type.uniquify(proc_env, uniq_ctx)
        if self.return_type is not None
        else None
    )
    new_result_name = None
    if new_return_type is not None:
      new_result_name = generate_name('result', uniq_ctx)
      overwrite(proc_env, 'result', new_result_name, self.location)
    new_specs = [spec.uniquify(proc_env, uniq_ctx) for spec in self.specs]
    # Uniquify resolves the body's term subparts (so no pre-uniquify `Var`
    # nodes leak past this pass) and alpha-renames local `var` bindings, but
    # there is no assignment semantics, frame checking, or loop verification
    # here. A bare `by name` resolves to a proof slot when this block declares
    # one of that name (pre-bound below), otherwise to a theorem; proof-slot
    # goal generation and discharge are `verify_proc`'s job (Phase 2n, #1123).
    # Tying `h.valid_post` to a call label is a later verifier phase (#854).
    body_env = copy_dict(proc_env)
    # Pre-bind each out-of-line `proof ... end` slot label so a bare `by <slot>`
    # clause in the body resolves to it (Phase 2n, #1123). A slot label may not
    # repeat within one block. A slot may shadow any other in-scope name here;
    # binding it directly (not via `overwrite`) is deliberate -- a slot that
    # shadows an in-scope theorem is ambiguous, but `verify_proc` makes that
    # call against the typed proof environment, which reaches imported theorems
    # that uniquify's `no overload` set (local declarations only) would miss.
    seen_slots: dict[str, Meta] = {}
    for entry in self.proof_block:
      if entry.label in seen_slots:
        user_error(entry.location,
                   "duplicate proof-slot label '" + base_name(entry.label)
                   + "' in this proc's `proof ... end` block")
      seen_slots[entry.label] = entry.location
    new_labels = [generate_name(entry.label, uniq_ctx)
                  for entry in self.proof_block]
    for entry, new_label in zip(self.proof_block, new_labels):
      body_env[entry.label] = [new_label]
    new_body = _uniquify_imp_block(self.body, copy_dict(body_env), uniq_ctx)
    new_proof_block = [
        ProcProofEntry(entry.location, new_label,
                       entry.proof.uniquify(copy_dict(body_env), uniq_ctx))
        for entry, new_label in zip(self.proof_block, new_labels)
    ]
    return ProcDecl(self.location, new_name, new_type_params, new_params,
                    new_return_type, new_specs, new_body, new_proof_block,
                    new_result_name, visibility=self.visibility)

@dataclass
class Postulate(Declaration):
  what: Formula

  def key(self) -> str:
      return self.name

  def print_theorems_statement(self, f: TextIO) -> None:
      print('postulate ' + base_name(self.name) + ': ' + str(self.what) + '\n', file=f)
  
  def __str__(self) -> str:
    return self.visibility_prefix() + 'postulate ' + self.name \
      + ': ' + str(self.what) + '\n\n'

  def uniquify(self, env: object, ctx: object) -> Postulate:
    env_map = cast(UniquifyEnv, env)
    uniq_ctx = cast(UniquifyContext, ctx)
    if self.name in env_map.keys():
      user_error(self.location, "theorem names may not be overloaded")
    new_what = self.what.uniquify(env_map, uniq_ctx)
    new_name = generate_name(self.name, uniq_ctx)
    overwrite(env_map, self.name, new_name, self.location)
    env_map['no overload'][self.name] = 'theorem'
    return Postulate(self.location, new_name, new_what,
                     visibility=self.visibility)

  def collect_exports(self, export_env: UniquifyEnv, importing_module: str) -> None:
    if self.visibility != 'private' or importing_module == get_current_module():
      export_env[base_name(self.name)] = [self.name]

@dataclass
class PostulateType(Declaration):
  """`postulate type T`: an abstract type with no constructors.

  Unlike an empty `union`, nothing is known about its values, so it
  cannot be eliminated by `switch` or `induction`."""

  def uniquify(self, env: object, ctx: object) -> PostulateType:
    env_map = cast(UniquifyEnv, env)
    uniq_ctx = cast(UniquifyContext, ctx)
    if self.name in env_map.keys():
      user_error(self.location, "type names may not be overloaded")
    new_name = generate_name(self.name, uniq_ctx)
    env_map[self.name] = [new_name]
    env_map['no overload'][self.name] = 'postulated type'
    return PostulateType(self.location, new_name, visibility=self.visibility)

  def pretty_print(self, indent: int, afterNewline: bool = False) -> str:
    return indent*' ' + self.visibility_prefix() + 'postulate type ' \
        + base_name(self.name) + '\n'

  def __str__(self) -> str:
    return self.name if get_verbose() else base_name(self.name)

@dataclass
class PostulateFun(Declaration):
  """`postulate fun f : T`: a constant (or function) of type `T` with no
  definition. Like a `fun`, it may overload other names."""
  typ: Type

  def uniquify(self, env: object, ctx: object) -> PostulateFun:
    env_map = cast(UniquifyEnv, env)
    uniq_ctx = cast(UniquifyContext, ctx)
    new_typ = self.typ.uniquify(env_map, uniq_ctx)
    new_name = generate_name(self.name, uniq_ctx)
    extend(env_map, self.name, new_name, self.location)
    return PostulateFun(self.location, new_name, new_typ,
                        visibility=self.visibility)

  _exports_overload = True

  def pretty_print(self, indent: int, afterNewline: bool = False) -> str:
    return indent*' ' + self.visibility_prefix() + 'postulate fun ' \
        + complete_name(self.name) + ' : ' + str(self.typ) + '\n'

  def __str__(self) -> str:
    return self.pretty_print(0)

@dataclass
class Theorem(Declaration):
  what: Formula
  proof: Proof
  isLemma: bool = False   # TODO: remove this, use visibility

  def key(self) -> str:
      return self.name

  def print_theorems_statement(self, f: TextIO) -> None:
      print(base_name(self.name) + ': ' + str(self.what) + '\n', file=f)
  
  def __str__(self) -> str:
    return self.visibility_prefix() \
      + ('lemma ' if self.isLemma else 'theorem ') \
      + self.name + ': ' + str(self.what) \
      + '\nproof\n' + self.proof.pretty_print(2) + '\nend\n'

  def uniquify(self, env: object, ctx: object) -> Theorem:
    env_map = cast(UniquifyEnv, env)
    uniq_ctx = cast(UniquifyContext, ctx)
    if self.name in env_map.keys():
      user_error(self.location, "theorem names may not be overloaded: " + base_name(self.name))
    new_what = self.what.uniquify(env_map, uniq_ctx)
    new_proof = self.proof.uniquify(env_map, uniq_ctx)
    new_name = generate_name(self.name, uniq_ctx)
    overwrite(env_map, self.name, new_name, self.location)
    env_map['no overload'][self.name] = 'theorem'
    return Theorem(self.location, new_name, new_what, new_proof, self.isLemma,
                   visibility=self.visibility)

  def collect_exports(self, export_env: UniquifyEnv, importing_module: str) -> None:
    if importing_module == get_current_module() or not self.isLemma:
      export_env[base_name(self.name)] = [self.name]
    
@dataclass
class Constructor(AST):
  name: str
  parameters: List[Type]

  def pretty_print(self, indent: int) -> str:
      return indent*' ' + str(self)
  
  def uniquify(  # type: ignore[override]
      self,
      env: object,
      body_env: object,
      ctx: object,
  ) -> Constructor:
    env_map = cast(UniquifyEnv, env)
    body_env_map = cast(UniquifyEnv, body_env)
    uniq_ctx = cast(UniquifyContext, ctx)
    new_params = [ty.uniquify(body_env_map, uniq_ctx) for ty in self.parameters]
    new_name = generate_name(self.name, uniq_ctx)
    extend(env_map, self.name, new_name, self.location)
    return Constructor(self.location, new_name, new_params)

  def instantiate_parameters(
      self, typarams: List[str], type_args: List[Type]
  ) -> List[Type]:
    """Apply the union's `typarams → type_args` substitution to this
    constructor's field types. If `typarams` is empty, returns the parameters
    unchanged."""
    if not typarams:
      return list(self.parameters)
    sub: dict[str, Type] = {T: ty for (T, ty) in zip(typarams, type_args)}
    return [p.substitute(sub) for p in self.parameters]

  def __str__(self) -> str:
    if get_verbose():
      name = self.name
    else:
      name = base_name(self.name)
    if len(self.parameters) > 0:
      return name + '(' + ', '.join([str(ty) for ty in self.parameters]) + ')'
    else:
      return name
  
      
@dataclass
class Rule(AST):
  # An introduction rule of a `predicate` / `relation` declaration.
  # The formula is whatever the user wrote on the right of `name :`.
  # Validation (must be a quantified implication or a bare conclusion of
  # the form `pred(args)`) happens later, with diagnostics that quote
  # `original_keyword` and the rule's name.
  name: str
  formula: Formula

  def uniquify(  # type: ignore[override]
      self,
      env: object,
      body_env: object,
      ctx: object,
  ) -> Rule:
    env_map = cast(UniquifyEnv, env)
    body_env_map = cast(UniquifyEnv, body_env)
    uniq_ctx = cast(UniquifyContext, ctx)
    new_formula = self.formula.uniquify(body_env_map, uniq_ctx)
    if self.name in env_map.keys():
      user_error(self.location,
                 "rule names may not be overloaded: " + base_name(self.name))
    new_name = generate_name(self.name, uniq_ctx)
    overwrite(env_map, self.name, new_name, self.location)
    env_map['no overload'][self.name] = 'rule'
    return Rule(self.location, new_name, new_formula)

  def __str__(self) -> str:
    return base_name(self.name) + ' : ' + str(self.formula)

  def pretty_print(self, indent: int) -> str:
    return indent*' ' + base_name(self.name) + ' : ' + str(self.formula)


@dataclass
class Predicate(Declaration):
  # An inductively defined predicate or relation. `original_keyword` is
  # 'predicate' or 'relation' — kept on the AST so error messages echo the
  # form the user actually wrote.
  type_params: List[str]
  signature: Type
  rules: List[Rule]
  original_keyword: str = 'predicate'
  # Names of the auto-generated `<pred>_rule_induction` and
  # `<pred>_rule_inversion` theorems. Populated by `Predicate.uniquify`
  # so the proof checker can find them when desugaring `rule induction`
  # / `rule inversion` proofs. `None` on a pre-uniquify Predicate.
  rule_induction_name: Optional[str] = None
  rule_inversion_name: Optional[str] = None
  # The Predicate's impredicative-encoding translation (Define + one
  # Postulate per rule), populated by `process_declaration`'s Predicate
  # arm after it threads the synthesised decls through the pipeline.
  # `None` on a Predicate that hasn't been processed yet.
  translated_ast: Optional[List["Statement"]] = None

  def uniquify(self, env: object, ctx: object) -> Predicate:
    env_map = cast(UniquifyEnv, env)
    uniq_ctx = cast(UniquifyContext, ctx)
    if self.name in env_map.keys():
      user_error(self.location,
                 self.original_keyword + " names may not be overloaded: " \
                 + base_name(self.name))
    new_name = generate_name(self.name, uniq_ctx)
    env_map[self.name] = [new_name]
    env_map['no overload'][self.name] = self.original_keyword
    base_pred = base_name(self.name)

    # Pre-register the synthesised `<pred>_rule_induction` theorem name so
    # user code referencing it gets resolved correctly during uniquify.
    # The translation pass in proof_checker.py reads `rule_induction_name`
    # off the AST and emits a Theorem with that exact uniquified name.
    rule_ind_base = base_pred + '_rule_induction'
    if rule_ind_base in env_map.keys():
      user_error(self.location,
                 "name '" + rule_ind_base + "' is already defined; the "
                 + self.original_keyword + " '" + base_pred
                 + "' would auto-generate a theorem with that name")
    rule_ind_unique = generate_name(rule_ind_base, uniq_ctx)
    env_map[rule_ind_base] = [rule_ind_unique]
    env_map['no overload'][rule_ind_base] = 'theorem'
    # Same treatment for the inversion principle.
    rule_inv_base = base_pred + '_rule_inversion'
    if rule_inv_base in env_map.keys():
        user_error(self.location,
                   "name '" + rule_inv_base + "' is already defined; the "
                   + self.original_keyword + " '" + base_pred
                   + "' would auto-generate a theorem with that name")
    rule_inv_unique = generate_name(rule_inv_base, uniq_ctx)
    env_map[rule_inv_base] = [rule_inv_unique]
    env_map['no overload'][rule_inv_base] = 'theorem'

    body_env, new_type_params = uniquify_type_params(
        env_map, self.type_params, uniq_ctx, self.location, extend)

    new_signature = self.signature.uniquify(body_env, uniq_ctx)
    new_rules = [rule.uniquify(env_map, body_env, uniq_ctx) for rule in self.rules]

    new_pred = Predicate(self.location, new_name, new_type_params,
                         new_signature, new_rules,
                         self.original_keyword,
                         rule_induction_name=rule_ind_unique,
                         rule_inversion_name=rule_inv_unique,
                         visibility=self.visibility)
    # Register a back-pointer keyed by the predicate's uniquified name so
    # the proof checker can recover this AST node (specifically
    # `rule_induction_name` / `rule_inversion_name` and the rule list)
    # when desugaring a `rule induction` / `rule inversion` proof.
    _predicate_decls_by_unique_name[new_name] = new_pred
    return new_pred

  def collect_exports(self, export_env: UniquifyEnv, importing_module: str) -> None:
    super().collect_exports(export_env, importing_module)
    if self._skip_export(importing_module):
      return
    for rule in self.rules:
      extend(export_env, base_name(rule.name), rule.name, self.location)
    if self.rule_induction_name is not None:
      extend(export_env, base_name(self.rule_induction_name),
             self.rule_induction_name, self.location)

  def __str__(self) -> str:
    if get_verbose():
      shown_name = self.name
    else:
      shown_name = complete_name(self.name)
    header = self.visibility_prefix() + self.original_keyword + ' ' + shown_name
    if self.type_params:
      header += '<' + ','.join([base_name(t) for t in self.type_params]) + '>'
    body = '\n'.join('  ' + str(r) for r in self.rules)
    return header + ' : ' + str(self.signature) + ' {\n' + body + '\n}'

  def pretty_print(self, indent: int) -> str:
    return indent*' ' + str(self)


@dataclass
class Union(Declaration):
  type_params: List[str]
  alternatives: List[Constructor]
  param_polarities: Optional[List[str]] = None
  # The names of the unions of a group that mention each other
  # (`union A ... and B ...`), the first one first; empty for a union on
  # its own. Each member is a statement of its own.
  mutual: List[str] = field(default_factory=list, kw_only=True)

  def uniquify(self, env: object, ctx: object) -> Union:
    env_map = cast(UniquifyEnv, env)
    uniq_ctx = cast(UniquifyContext, ctx)
    if self.mutual and self.mutual[0] != self.name:
      # The first member of the group declared this one's name.
      pending = env_map[_MUTUAL]
      new_name, mutual = pending.pop(self.name)
      if not pending:
        del env_map[_MUTUAL]
    else:
      if len(set(self.mutual)) != len(self.mutual):
        user_error(self.location, 'the unions of a group need different'
                   ' names, not ' + ', '.join(self.mutual))
      # Each member may mention every member of the group.
      mutual = [generate_name(u, uniq_ctx) for u in self.mutual] \
        or [generate_name(self.name, uniq_ctx)]
      for (u, new_u) in zip(self.mutual or [self.name], mutual):
        if u in env_map.keys():
          user_error(self.location, "union names may not be overloaded")
        env_map[u] = [new_u]
        env_map['no overload'][u] = 'union'
      new_name = mutual[0]
      if self.mutual:
        env_map[_MUTUAL] = {u: (new_u, mutual)
                            for (u, new_u) in zip(self.mutual[1:], mutual[1:])}
      else:
        mutual = []

    body_env, new_type_params = uniquify_type_params(
        env_map, self.type_params, uniq_ctx, self.location, extend)

    new_alts = [con.uniquify(env_map, body_env, uniq_ctx)
                for con in self.alternatives]
    return Union(self.location, new_name, new_type_params, new_alts,
                 visibility=self.visibility, mutual=mutual)

  def collect_exports(self, export_env: UniquifyEnv, importing_module: str) -> None:
    super().collect_exports(export_env, importing_module)
    if self._skip_export(importing_module):
      return
    if not self.visibility == 'opaque' or (importing_module == get_current_module()):
      for con in self.alternatives:
        extend(export_env, base_name(con.name), con.name, self.location)

  def _header(self) -> str:
      return self.visibility_prefix() + 'union ' + base_name(self.name) \
          + ('<' + ','.join([base_name(t) for t in self.type_params]) + '>' if len(self.type_params) > 0 \
             else '')

  def opaque_signature(self) -> str | None:
      return self._header() + '\n'

  def pretty_print(self, indent: int, afterNewline: bool = False) -> str:
      header = self._header()
      if self.mutual and self.mutual[0] != self.name:
        header = 'and ' + header[len(self.visibility_prefix() + 'union '):]
      ret = header + ' {\n' \
                   + '\n'.join([c.pretty_print(indent+2) for c in self.alternatives]) + '\n'\
                   + indent*' ' + '}\n'

      return indent*' ' + ret

  def print_theorems_statement(self, f: TextIO) -> None:
    # A `.thm` file is sorted by name, so each member of a group of
    # unions is shown on its own.
    Declaration.print_theorems_statement(replace(self, mutual=[]), f)

  def __str__(self) -> str:
    if get_verbose():
      return 'union ' + self.name + '<' + ','.join(self.type_params) + '> {' \
        + ' '.join([str(c) for c in self.alternatives]) + '}'
    else:
      return base_name(self.name)


@dataclass
class TypeAlias(Declaration):
  type_params: List[str]
  body: Type

  def uniquify(self, env: object, ctx: object) -> TypeAlias:
    env_map = cast(UniquifyEnv, env)
    uniq_ctx = cast(UniquifyContext, ctx)
    if self.name in env_map.keys():
      user_error(self.location, "type names may not be overloaded")
    new_name = generate_name(self.name, uniq_ctx)
    env_map[self.name] = [new_name]
    env_map['no overload'][self.name] = 'type alias'

    body_env, new_type_params = uniquify_type_params(
        env_map, self.type_params, uniq_ctx, self.location, extend)

    return TypeAlias(self.location, new_name, new_type_params,
                     self.body.uniquify(body_env, uniq_ctx),
                     visibility=self.visibility)

  def pretty_print(self, indent: int, afterNewline: bool = False) -> str:
    header = self.visibility_prefix() + 'type ' + base_name(self.name) \
        + ('<' + ','.join([base_name(t) for t in self.type_params]) + '>' if self.type_params else '')
    return indent*' ' + header + ' = ' + str(self.body) + '\n'

  def __str__(self) -> str:
    if get_verbose():
      shown_name = self.name
      params = '<' + ','.join(self.type_params) + '>' if self.type_params else ''
      return 'type ' + shown_name + params + ' = ' + str(self.body)
    return base_name(self.name)


@dataclass
class ObjectField(AST):
  name: str
  typ: Type
  ghost: bool = False

  def uniquify(
      self,
      env: object,
      ctx: object,
  ) -> ObjectField:
    env_map = cast(UniquifyEnv, env)
    uniq_ctx = cast(UniquifyContext, ctx)
    return ObjectField(self.location, self.name,
                       self.typ.uniquify(env_map, uniq_ctx), self.ghost)

  def pretty_print(self, indent: int) -> str:
    return indent * ' ' + ('ghost ' if self.ghost else '') \
      + 'var ' + base_name(self.name) + ' : ' + str(self.typ)

  def __str__(self) -> str:
    return self.pretty_print(0)


@dataclass
class ObjectDecl(Declaration):
  type_params: List[str]
  fields: Optional[List[ObjectField]] = None

  def uniquify(self, env: object, ctx: object) -> ObjectDecl:
    env_map = cast(UniquifyEnv, env)
    uniq_ctx = cast(UniquifyContext, ctx)
    if self.name in env_map.keys():
      user_error(self.location, "object names may not be overloaded")
    new_name = generate_name(self.name, uniq_ctx)
    env_map[self.name] = [new_name]
    env_map['no overload'][self.name] = 'object'

    body_env, new_type_params = uniquify_type_params(
        env_map, self.type_params, uniq_ctx, self.location, extend)
    new_fields = None if self.fields is None \
      else [field.uniquify(body_env, uniq_ctx) for field in self.fields]
    return ObjectDecl(self.location, new_name, new_type_params, new_fields,
                      visibility=self.visibility)

  def pretty_print(self, indent: int, afterNewline: bool = False) -> str:
    header = self.visibility_prefix() + 'object ' + base_name(self.name) \
        + ('<' + ','.join([base_name(t) for t in self.type_params]) + '>' if self.type_params else '')
    if self.fields is None:
      return indent * ' ' + header + '\n'
    if len(self.fields) == 0:
      return indent * ' ' + header + ' {}\n'
    body = '\n'.join([field.pretty_print(indent + 2)
                      for field in self.fields])
    return indent * ' ' + header + ' {\n' + body + '\n' \
      + indent * ' ' + '}\n'

  def __str__(self) -> str:
    if get_verbose():
      params = '<' + ','.join(self.type_params) + '>' if self.type_params else ''
      return 'object ' + self.name + params
    return base_name(self.name)


@dataclass
class ObserverDecl(Declaration):
  type_params: List[str]
  params: List[ProcParam]
  return_type: Type
  reads: List[List[FrameExpr]]
  body: Optional[Term] = None

  def uniquify(self, env: object, ctx: object) -> ObserverDecl:
    env_map = cast(UniquifyEnv, env)
    uniq_ctx = cast(UniquifyContext, ctx)
    if self.name in env_map.keys():
      user_error(self.location,
                 "observer names may not be overloaded: "
                 + base_name(self.name))
    new_name = generate_name(self.name, uniq_ctx)
    overwrite(env_map, self.name, new_name, self.location)
    env_map['no overload'][self.name] = 'observer'

    body_env, new_type_params = uniquify_type_params(
        env_map, self.type_params, uniq_ctx, self.location, overwrite)

    new_params = _uniquify_decl_params(self.params, body_env, uniq_ctx)

    new_return_type = self.return_type.uniquify(body_env, uniq_ctx)
    new_reads = [
      [frame.uniquify(body_env, uniq_ctx) for frame in clause]
      for clause in self.reads
    ]
    new_body = (self.body.uniquify(body_env, uniq_ctx)
                if self.body is not None else None)
    return ObserverDecl(self.location, new_name, new_type_params,
                        new_params, new_return_type, new_reads,
                        new_body, visibility=self.visibility)

  def __str__(self) -> str:
    header = _decl_signature_header(self.visibility_prefix(), 'observer',
                                    self.name, self.type_params, self.params)
    header += ' -> ' + str(self.return_type)
    lines = [header]
    for clause in self.reads:
      lines.append('  reads ' + ', '.join(str(f) for f in clause))
    s = '\n'.join(lines)
    if self.body is not None:
      s += '\n{\n  ' + str(self.body) + '\n}'
    return s

  def pretty_print(self, indent: int, afterNewline: bool = False) -> str:
    return _indent_multiline(str(self), indent)


@dataclass
class ResourceDecl(Declaration):
  # Separation-logic resource declaration (experimental imperative layer,
  # issue #854 Phase 1h). Parser/AST only: it is rejected before proof
  # checking, so there is no ownership accounting or resource-aware proof
  # rule here. The optional body is an ordinary `Term` that may use the
  # resource formula connectives `emp`, `**`, and `|->`.
  type_params: List[str]
  params: List[ProcParam]
  body: Optional[Term] = None

  def uniquify(self, env: object, ctx: object) -> ResourceDecl:
    env_map = cast(UniquifyEnv, env)
    uniq_ctx = cast(UniquifyContext, ctx)
    if self.name in env_map.keys():
      user_error(self.location,
                 "resource names may not be overloaded: "
                 + base_name(self.name))
    new_name = generate_name(self.name, uniq_ctx)
    overwrite(env_map, self.name, new_name, self.location)
    env_map['no overload'][self.name] = 'resource'

    body_env, new_type_params = uniquify_type_params(
        env_map, self.type_params, uniq_ctx, self.location, overwrite)

    new_params = _uniquify_decl_params(self.params, body_env, uniq_ctx)

    new_body = (self.body.uniquify(body_env, uniq_ctx)
                if self.body is not None else None)
    return ResourceDecl(self.location, new_name, new_type_params,
                        new_params, new_body, visibility=self.visibility)

  def __str__(self) -> str:
    header = _decl_signature_header(self.visibility_prefix(), 'resource',
                                    self.name, self.type_params, self.params)
    if self.body is not None:
      header += ' {\n  ' + str(self.body) + '\n}'
    return header

  def pretty_print(self, indent: int, afterNewline: bool = False) -> str:
    return _indent_multiline(str(self), indent)


@dataclass
class FunCase(AST):
  rator: Term
  pattern: Pattern
  parameters: List[str]
  body: Term

  def pretty_print(self, indent: int) -> str:
      return indent*' ' + str(self.rator) + '(' + str(self.pattern) \
          + (', ' + ', '.join([base_name(p) for p in self.parameters]) if len(self.parameters) > 0 else '') \
          + ') = ' + self.body.pretty_print(indent+2)
  
  def __str__(self) -> str:
      return str(self.rator) + '(' + str(self.pattern) + ',' + ",".join(self.parameters) \
          + ') = ' + str(self.body)

  def uniquify(  # type: ignore[override]
      self,
      env: object,
      fun_name: str,
      ctx: object,
  ) -> FunCase:
    env_map = cast(UniquifyEnv, env)
    uniq_ctx = cast(UniquifyContext, ctx)
    rator = cast(Var, self.rator)
    if rator.name != fun_name:
        user_error(self.rator.location, 'expected function name "' + fun_name + \
                   '", not "' + str(rator.name) + '"')
    new_rator = self.rator.uniquify(env_map, uniq_ctx)
    new_pat = self.pattern.uniquify(env_map, uniq_ctx)
    body_env = copy_dict(env_map)

    match new_pat:
      case PatternCons(_, _, parameters):
        new_pat_params = [generate_name(x, uniq_ctx) for x in parameters]
        for (old, new) in zip(parameters, new_pat_params):
          overwrite(body_env, old, new, self.location)
        new_pat = new_pat.with_bindings(new_pat_params)
      case PatternBool(_, _):
        pass

    new_params = [generate_name(x, uniq_ctx) for x in self.parameters]
    for (old, new) in zip(self.parameters, new_params):
      overwrite(body_env, old, new, self.location)

    new_body = self.body.uniquify(body_env, uniq_ctx)
    return FunCase(self.location, new_rator, new_pat, new_params, new_body)


def funcdecl_ref_eq(decl: RecFun | GenRecFun, other: object) -> bool | None:
  """Name-based equality of a function declaration against the reference
  forms that can point at it. Shared by ``RecFun`` and ``GenRecFun``.
  Returns ``None`` when ``other`` is not one of those forms, leaving the
  same-kind comparison to the caller (which keeps ``RecFun`` and
  ``GenRecFun`` from comparing equal to each other)."""
  if isinstance(other, ResolvedVar):
    return decl.name == other.name
  elif isinstance(other, OverloadedVar):
    return decl.name == other.resolved_names[0]
  elif isinstance(other, Var):
    return decl.name == other.name
  elif isinstance(other, TermInst):
    return decl == other.subject
  return None


@dataclass
class RecFun(Declaration):
  type_params: List[str]
  params: List[Type]
  returns: Type
  cases: List[FunCase]
  # A where clause on the type parameters (#1282). Uniquify passes the
  # operations of its refinement closure as extra parameters, after
  # ``params`` (F^G's dictionary passing).
  where: Optional[WhereClause] = field(default=None, kw_only=True)
  # The names of the functions of a mutually recursive group
  # (`recursive f ... and g ...`), the first one first; empty for a
  # function on its own. Each member is a statement of its own.
  mutual: List[str] = field(default_factory=list, kw_only=True)

  def uniquify(self, env: object, ctx: object) -> RecFun:
    env_map = cast(UniquifyEnv, env)
    uniq_ctx = cast(UniquifyContext, ctx)
    old_name = self.name
    if self.mutual and self.mutual[0] != self.name:
      # The first member of the group declared this one's name.
      pending = env_map[_MUTUAL]
      new_name, mutual = pending.pop(self.name)
      if not pending:
        del env_map[_MUTUAL]
    else:
      new_name = generate_name(self.name, uniq_ctx)
      extend(env_map, self.name, new_name, self.location)
      mutual = []
      if self.mutual:
        if len(set(self.mutual)) != len(self.mutual):
          user_error(self.location, 'the functions of a mutually recursive'
                     ' group need different names, not ' + ', '.join(self.mutual))
        # Each body may call every member of the group.
        mutual = [new_name] + [generate_name(g, uniq_ctx)
                               for g in self.mutual[1:]]
        for (g, new_g) in zip(self.mutual[1:], mutual[1:]):
          extend(env_map, g, new_g, self.location)
        env_map[_MUTUAL] = {g: (new_g, mutual)
                            for (g, new_g) in zip(self.mutual[1:], mutual[1:])}

    body_env, new_type_params = uniquify_type_params(
        env_map, self.type_params, uniq_ctx, self.location, extend)
    where = self.where.bind(body_env, uniq_ctx) if self.where else None

    new_params = [ty.uniquify(body_env, uniq_ctx) for ty in self.params]
    new_returns = self.returns.uniquify(body_env, uniq_ctx)
    new_cases = [c.uniquify(body_env, old_name, uniq_ctx) for c in self.cases]
    if where is not None:
      ops = where_params(where)
      new_params += [ty for (_, ty) in ops]
      for c in new_cases:
        c.parameters = c.parameters + [x for (x, _) in ops]

    return RecFun(self.location, new_name, new_type_params,
                  new_params, new_returns, new_cases,
                  visibility=self.visibility, where=where, mutual=mutual)

  _exports_overload = True

  def __str__(self) -> str:
    if get_verbose():
      return '`' + name2str(self.name)
    else:
      return name2str(self.name)
    
  def to_string(self) -> str:
    return 'recursive ' + self.name + '<' + ','.join([name2str(t) for t in self.type_params]) + '>' \
      + '(' + ','.join([str(ty) for ty in self.params]) + ')' \
      + ' -> ' + str(self.returns) + '{\n' \
      + '\n'.join([str(c) for c in self.cases]) \
      + '\n}'

  def _hidden(self) -> int:
    """How many of ``params`` are the operations of the where clause
    (added by uniquify)."""
    return len(self.where.operations()) if self.where else 0

  def own_params(self) -> List[Type]:
    """``params`` without the operations of the where clause."""
    return self.params[:len(self.params) - self._hidden()]

  def _header(self) -> str:
    params = self.own_params()
    return complete_name(self.name) \
        + ('<' + ','.join([name2str(t) for t in self.type_params]) + '>' \
           if len(self.type_params) > 0 else '') \
      + (' ' + str(self.where) + ' ' if self.where else '') \
      + '(' + ','.join([str(ty) for ty in params]) + ')' \
      + ' -> ' + str(self.returns)

  def opaque_signature(self) -> str | None:
    return self.visibility_prefix() + 'recursive ' + self._header() + '\n'

  def pretty_print(self, indent: int, afterNewline: bool = False) -> str:
    header = self._header()
    k = self._hidden()
    cases = [FunCase(c.location, c.rator, c.pattern,
                     c.parameters[:len(c.parameters) - k], c.body)
             for c in self.cases]
    keyword = 'and ' if self.mutual and self.mutual[0] != self.name \
      else self.visibility_prefix() + 'recursive '
    ret = keyword + header + '{\n' \
      + '\n'.join([c.pretty_print(indent+2) for c in cases]) + '\n' \
      + '}\n'

    return indent*' ' + ret

  def print_theorems_statement(self, f: TextIO) -> None:
    # A `.thm` file is sorted by name, so each member of a group of
    # mutually recursive functions is shown on its own.
    Declaration.print_theorems_statement(replace(self, mutual=[]), f)

  def __eq__(self, other: object) -> bool:
    res = funcdecl_ref_eq(self, other)
    if res is not None:
      return res
    return isinstance(other, RecFun) and self.name == other.name

def pretty_print_function_header(
    name: str,
    type_params: Sequence[str],
    params: Sequence[tuple[str, Type | None]],
) -> str:
    return 'fun ' + complete_name(name) \
        + ('<' + ', '.join([base_name(t) for t in type_params]) + '>' \
           if len(type_params) > 0 else '') \
        + '(' + ', '.join([x + ':' + str(t) if t else x \
                           for (x,t) in params]) + ')\n'

def pretty_print_function(
    name: str,
    type_params: list[str],
    params: list[tuple[str, Type | None]],
    body: Term,
    where: Optional[WhereClause] = None,
) -> str:
    return 'fun ' + complete_name(name) \
        + ('<' + ', '.join([base_name(t) for t in type_params]) + '>' \
           if len(type_params) > 0 else '') \
        + (' ' + str(where) + ' ' if where else '') \
        + '(' + ', '.join([x + ':' + str(t) if t else x \
                           for (x,t) in params]) + ')' \
        + " {\n" + body.pretty_print(2, True) + "\n}\n"

@dataclass
class GenRecFun(Declaration):
  type_params: List[str]
  vars: List[Tuple[str,Type]]
  returns: Type
  measure: Term
  measure_ty: Type
  body: Term
  terminates: Proof
  # A `recursive` function over a view (#1435): the view's name, and for
  # each case of the body's `switch`, the value of the source type the
  # case stands for, `out(C(xs))`. The view's `inductive` theorem, not a
  # measure, shows that it terminates, and `expand` unfolds a call whose
  # argument matches one of these shapes.
  view: Optional[str] = field(default=None, kw_only=True)
  view_shapes: List[Term] = field(default_factory=list, kw_only=True)
  # `@WellFounded<measure_ty>.<`, recorded by ``uniquify`` with the
  # models in scope: the termination conditions compare the measure with
  # the `<` of the model of WellFounded at the measure's type, whose
  # theorem proves that `<` is well-founded (#1308).
  less: Optional[ConceptMember] = field(default=None, kw_only=True)
  # A where clause on the type parameters (#1298), as for `RecFun`
  # (#1282): uniquify adds the operations of its refinement closure to
  # ``vars``, after the function's own parameters. The `terminates`
  # proof is in the clause's scope.
  where: Optional[WhereClause] = field(default=None, kw_only=True)

  def uniquify(self, env: object, ctx: object) -> GenRecFun:
    env_map = cast(UniquifyEnv, env)
    uniq_ctx = cast(UniquifyContext, ctx)
    new_name = generate_name(self.name, uniq_ctx)
    extend(env_map, self.name, new_name, self.location)

    body_env, new_type_params = uniquify_type_params(
        env_map, self.type_params, uniq_ctx, self.location, extend)
    where = self.where.bind(body_env, uniq_ctx) if self.where else None
    terminates_env = copy_dict(body_env)

    new_returns = self.returns.uniquify(body_env, uniq_ctx)

    new_var_types = cast(
      List[Type],
      [t.uniquify(body_env, uniq_ctx) if t else None
       for (_, t) in self.vars],
    )
    new_vars = [(generate_name(x, uniq_ctx), nt)
                for ((x, _), nt) in zip(self.vars, new_var_types)]
    for ((old, _), (new, _)) in zip(self.vars, new_vars):
      overwrite(body_env, old, new, self.location)

    new_measure = self.measure.uniquify(body_env, uniq_ctx)
    new_measure_ty = self.measure_ty.uniquify(body_env, uniq_ctx)
    if 'WellFounded' not in body_env:
      static_error(self.location, 'a recfun needs the concept WellFounded'
                   + ' (lib/WellFounded.pf) in scope: its measure decreases'
                   + ' along the `<` of a model of WellFounded')
    less = ConceptMember(self.location, None,
                         ConceptRef(self.location, 'WellFounded',
                                    [self.measure_ty]).uniquify(body_env, uniq_ctx),
                         '<', models=list(body_env.get(MODELS_KEY, [])))
    new_terminates = self.terminates.uniquify(terminates_env, uniq_ctx)
    new_body = self.body.uniquify(body_env, uniq_ctx)
    if where is not None:
      new_vars += where_params(where)

    return GenRecFun(self.location, new_name, new_type_params,
                     new_vars, new_returns, new_measure,
                     new_measure_ty, new_body, new_terminates,
                     visibility=self.visibility, less=less, where=where)
    
  _exports_overload = True

  def __str__(self) -> str:
    if get_verbose():
      return self.to_string()
    else:
      return self.name if get_unique_names() else base_name(self.name)
    
  def to_string(self) -> str:
    return 'recfun ' + self.name + '<' + ','.join(self.type_params) + '>' \
        + (' ' + str(self.where) + ' ' if self.where else '') \
        + '(' + ', '.join([x + ':' + str(t) if t else x\
                           for (x,t) in self.own_vars()]) + ')' \
        + ' -> ' + str(self.returns) + '\n' \
        + '\tmeasure ' + str(self.measure) \
        + ' {\n' + str(self.body) + '\n}\n' \
        + 'terminates {\n' + str(self.terminates) + '\n}\n'

  def own_vars(self) -> List[Tuple[str, Type]]:
    """``vars`` without the operations of the where clause (added by
    uniquify)."""
    k = len(self.where.operations()) if self.where else 0
    return self.vars[:len(self.vars) - k]

  def _header(self) -> str:
    return complete_name(self.name) \
        + ('<' + ','.join([name2str(t) for t in self.type_params]) + '>' \
           if len(self.type_params) > 0 else '') \
      + (' ' + str(self.where) + ' ' if self.where else '') \
      + '(' + ', '.join([base_name(x) + ':' + str(t) if t else x for (x,t) in self.own_vars()])\
      + ') -> ' + str(self.returns)

  def opaque_signature(self) -> str | None:
    return self.visibility_prefix() + 'recfun ' + self._header() + '\n'

  def pretty_print(self, indent: int, afterNewline: bool = False) -> str:
    pad = indent * ' '
    header = self._header() \
      + '\n' + pad + '  measure ' + str(self.measure) \
      + ' of ' + str(self.measure_ty)

    terminates_str = self.terminates.pretty_print(indent + 2)
    if not terminates_str.startswith('\n'):
      terminates_str = '\n' + terminates_str
    if not terminates_str.endswith('\n'):
      terminates_str = terminates_str + '\n'

    ret = self.visibility_prefix() + 'recfun ' + header + '\n' \
      + pad + '{' + self.body.pretty_print(indent + 2) + '\n' + pad + '}\n' \
      + pad + 'terminates {' + terminates_str + pad + '}\n'

    return pad + ret


  def __eq__(self, other: object) -> bool:
    res = funcdecl_ref_eq(self, other)
    if res is not None:
      return res
    return isinstance(other, GenRecFun) and self.name == other.name

@dataclass
class ViewDecl(Declaration):
  type_params: List[str]
  source: Type
  target: Type
  into: str
  out: str
  roundtrip: str
  inverse: str | None = None

  def uniquify(self, env: object, ctx: object) -> ViewDecl:
    env = cast(UniquifyEnv, env)
    ctx = cast(UniquifyContext, ctx)
    if self.name in env.keys():
      user_error(self.location, "view names may not be overloaded")
    new_name = generate_name(self.name, ctx)
    env[self.name] = [new_name]
    env['no overload'][self.name] = 'view'

    body_env, new_type_params = uniquify_type_params(
        env, self.type_params, ctx, self.location, extend)

    def resolve_name(name: str, kind: str) -> str:
      if name not in env.keys():
        user_error(self.location, "undefined " + kind + " " + name)
      if len(env[name]) != 1:
        user_error(self.location, kind + " names may not be overloaded: "
                   + name)
      return cast(str, env[name][0])

    new_source = self.source.uniquify(body_env, ctx)
    new_target = self.target.uniquify(body_env, ctx)
    new_into = resolve_name(self.into, "view function")
    new_out = resolve_name(self.out, "view function")
    new_roundtrip = resolve_name(self.roundtrip, "proof")
    new_inverse = None if self.inverse is None \
      else resolve_name(self.inverse, "proof")
    return ViewDecl(self.location, new_name, new_type_params,
                    new_source, new_target, new_into, new_out,
                    new_roundtrip, new_inverse, visibility=self.visibility)

  _exports_overload = True

  def print_theorems_statement(self, f: TextIO) -> None:
    # Other modules see only the view's name: its source, functions and
    # proofs are how its module implements it.
    print(self.pretty_print(0).split(' {')[0] + '\n', file=f)

  def __str__(self) -> str:
    return self.name if get_unique_names() else base_name(self.name)

  def pretty_print(self, indent: int) -> str:
    header = complete_name(self.name) \
      + ('<' + ','.join([name2str(t) for t in self.type_params]) + '>' \
         if len(self.type_params) > 0 else '')
    # The view's own declaration names its underlying source type
    # (e.g. `source Binary`); suppress the source→view-name alias so
    # that line doesn't self-referentially print as `source UInt`.
    push_suppress_view_alias()
    try:
      source_str = str(self.source)
      target_str = str(self.target)
    finally:
      pop_suppress_view_alias()
    ret = self.visibility_prefix() + 'view ' + header + ' {\n' \
      + '  source ' + source_str + '\n' \
      + '  target ' + target_str + '\n' \
      + '  into ' + base_name(self.into) + '\n' \
      + '  out ' + base_name(self.out) + '\n' \
      + '  roundtrip ' + base_name(self.roundtrip) + '\n' \
      + ('' if self.inverse is None
         else '  inverse ' + base_name(self.inverse) + '\n') \
      + '}\n'
    return indent*' ' + ret

@dataclass
class Define(Declaration):
  typ: Optional[Type]
  body: Term
  # The unique names visible under the same base name where this define
  # appears, recorded by ``uniquify``: the checker allows only a function
  # to share its name with them (#1250).
  overloads: List[str] = field(default_factory=list, kw_only=True)

  def _can_use_fun_form(self) -> bool:
    # The `fun name(params) { body }` shape drops `self.typ`, so it
    # only round-trips when the user wrote no type annotation. Same
    # logic for the `fun name<T>(...)` (Generic) variant.
    if self.typ is not None:
      return False
    if isinstance(self.body, Lambda):
      return True
    if isinstance(self.body, Generic) and isinstance(self.body.body, Lambda):
      return True
    return False

  def opaque_signature(self) -> str | None:
    return self.visibility_prefix() + 'define ' + complete_name(self.name) \
        + (' : ' + str(self.typ) if self.typ else '') + '\n'

  def __str__(self) -> str:
    prefix = self.visibility_prefix()
    if self._can_use_fun_form() and isinstance(self.body, Lambda):
        params = [(base_name(x), t) for (x,t) in self.body.vars]
        return prefix + pretty_print_function(self.name,[],params, self.body.body)
    elif self._can_use_fun_form() and isinstance(self.body, Generic):
        assert isinstance(self.body.body, Lambda)
        typarams = self.body.type_params
        where = self.body.where
        k = len(where.operations()) if where else 0
        vars = self.body.body.vars
        params = [(base_name(x), t) for (x,t) in vars[:len(vars) - k]]
        return prefix + pretty_print_function(self.name, typarams, params,
                                              self.body.body.body, where)
    else:
        return prefix + 'define ' + complete_name(self.name) \
            + (' : ' + str(self.typ) if self.typ else '') \
            + ' = ' + self.body.pretty_print(4, False) + '\n'

  def uniquify(self, env: object, ctx: object) -> Define:
    env = cast(UniquifyEnv, env)
    ctx = cast(UniquifyContext, ctx)
    new_typ = self.typ.uniquify(env, ctx) if self.typ else None
    new_body = self.body.uniquify(env, ctx)

    overloads = list(env.get(self.name, []))
    new_name = generate_name(self.name, ctx)
    extend(env, self.name, new_name, self.location)
    return Define(self.location, new_name, new_typ, new_body,
                  visibility=self.visibility, overloads=overloads)

  _exports_overload = True

uniquified_modules: "dict[str, List[Statement]]" = {}

def get_uniquified_modules() -> "dict[str, List[Statement]]":
  global uniquified_modules
  return uniquified_modules

def module_scope(module: str) -> UniquifyEnv:
  """The names that `module`'s own declarations give a file of `module`,
  private ones included: the scope the `algebra` tactic finds the
  certificate theorems of lib/Linear.pf and lib/Ring.pf in."""
  scope: UniquifyEnv = {'no overload': {}}
  saved = get_current_module()
  set_current_module(module)
  try:
    for stmt in uniquified_modules.get(module, []):
      if not isinstance(stmt, Import):
        stmt.collect_exports(scope, module)
  finally:
    set_current_module(saved)
  return scope

# For each module in `uniquified_modules` that `Import.uniquify` read
# from its file, a digest of what its uniquified body is made from: its
# source, the scope its names were made in (see `generate_name`), and
# its imports' digests. So equal digests mean equal bodies. A module
# added by `add_uniquified_module` has none, and an import of it is
# hashed by walking its body.
module_digests: "dict[str, int]" = {}

def _module_digest(src: str, scope: str,
                   ast: "List[Statement]") -> Optional[int]:
  h = hashlib.sha256(src.encode())
  h.update(b'\0' + scope.encode())
  for s in ast:
    if isinstance(s, Import):
      if s.digest is None:
        return None
      h.update(f'\0{s.name}\0{s.digest}'.encode())
  return int.from_bytes(h.digest()[:8], 'big')

def add_uniquified_module(module_name: str, ast: "List[Statement]") -> None:
  global uniquified_modules
  uniquified_modules[module_name] = ast
  module_digests.pop(module_name, None)

def find_private_lemma_definers(name: str) -> list[tuple[str, str | None, int | None]]:
  """Return a list of (module, filename, line) tuples for every private
  `lemma` whose base name matches `name`. Used by `PVar.uniquify` to give
  a more specific error than "undefined proof variable" when a lookup
  fails because the matching definition was filtered out by
  `Theorem.collect_exports` (lemmas are module-private).

  The `module` field is the module declared by the file (one module can
  span several files — e.g., `lib/Nat.pf` and `lib/NatMult.pf` both
  declare `module Nat`); falls back to the import key for files with no
  `module` declaration. `filename` and `line` come from the `lemma`'s
  source location and may be `None` if the location is empty."""
  global uniquified_modules
  hits: list[tuple[str, str | None, int | None]] = []
  modules = cast(dict[str, List[Statement] | None], uniquified_modules)
  for import_key, ast in modules.items():
    if ast is None:
      continue
    declared_module = None
    matching_loc = None
    for stmt in ast:
      if isinstance(stmt, Module) and declared_module is None:
        declared_module = stmt.name
      if isinstance(stmt, Theorem) and stmt.isLemma \
         and base_name(stmt.name) == name and matching_loc is None:
        matching_loc = stmt.location
    if matching_loc is not None:
      reported = declared_module if declared_module is not None else import_key
      filename = cast(str | None, getattr(matching_loc, "filename", None)) \
        if not matching_loc.empty else None
      line = cast(int | None, getattr(matching_loc, "line", None)) \
        if not matching_loc.empty else None
      hits.append((reported, filename, line))
  return hits


@dataclass
class Assert(Statement):
  formula : Term

  def __str__(self) -> str:
    return 'assert ' + str(self.formula)

  def collect_exports(self, export_env: UniquifyEnv, importing_module: str) -> None:
    pass

@dataclass
class Print(Statement):
  term : Term

  def __str__(self) -> str:
    return 'print ' + str(self.term)

  def collect_exports(self, export_env: UniquifyEnv, importing_module: str) -> None:
    pass


# For each file being uniquified, innermost last: the unique names it
# can see that a program in another module cannot -- private names of
# its own module and the names of a private submodule. A public
# declaration must not mention them (#1412, #1414). Replaced, never
# mutated, so the LSP worker can reset it (see `_SCOPED_STATE`).
hidden_names_stack: tuple[set[str], ...] = ()

@contextmanager
def hidden_names() -> Iterator[set[str]]:
  """The hidden names of the file uniquified within this block."""
  global hidden_names_stack
  names: set[str] = set()
  saved = hidden_names_stack
  hidden_names_stack = saved + (names,)
  try:
    yield names
  finally:
    hidden_names_stack = saved

# No module has this name, since it contains a space.
_FOREIGN = ' foreign'

def _exported_names(stmts: Sequence[Statement], module: str, importing_module: str) -> set[str]:
  """The unique names `stmts`, the body of a file of `module`, export to
  a file of `importing_module`."""
  saved = get_current_module()
  set_current_module(module)
  probe: UniquifyEnv = {'no overload': {}}
  for s in stmts:
    s.collect_exports(probe, importing_module)
  set_current_module(saved)
  return {n for k, v in probe.items() if k != 'no overload' and isinstance(v, list)
          for n in v if isinstance(n, str)}

def _interface(stmt: Statement) -> tuple[str, list[object]]:
  """What a program that imports `stmt` sees of it: a description and
  the parts of `stmt` that may not mention hidden names. Bodies and
  proofs are not part of it."""
  match stmt:
    case Theorem() if not stmt.isLemma:
      return 'statement', [stmt.what]
    case Postulate():
      return 'statement', [stmt.what]
    case PostulateFun():
      return 'type', [stmt.typ]
    case Union() if stmt.visibility != 'opaque':
      return 'constructors', [c.parameters for c in stmt.alternatives]
    case TypeAlias():
      return 'definition', [stmt.body]
    case RecFun():
      return 'type', [stmt.params, stmt.returns]
    case GenRecFun():
      return 'type', [[t for _, t in stmt.vars], stmt.returns]
    case Define():
      body = stmt.body.body if isinstance(stmt.body, Generic) else stmt.body
      params = [t for _, t in body.vars] if isinstance(body, Lambda) else []
      return 'type', [stmt.typ, params]
    case Predicate():
      return 'type', [stmt.signature]
  return '', []

def _mentioned(value: object, hidden: set[str]) -> list[str]:
  """The hidden names that `value` refers to. An overloaded name counts
  only if every candidate is hidden. A loop, not recursion, since a
  large literal makes a deep term."""
  found = []
  pending = [value]
  while pending:
    v = pending.pop()
    if isinstance(v, OverloadedVar):
      if all(n in hidden for n in v.resolved_names):
        found.append(v.resolved_names[0])
    elif isinstance(v, ResolvedVar):
      if v.name in hidden:
        found.append(v.name)
    elif isinstance(v, (list, tuple)):
      pending.extend(reversed(v))
    elif isinstance(v, AST):
      pending.extend(getattr(v, f.name) for f in reversed(fields(v))
                     if f.name not in ('location', 'typeof'))
  return found

def _views(ast: Sequence[Statement], module: str) -> list[ViewDecl]:
  """The views declared in `ast` or in the files of `module` it imports."""
  views = []
  for s in ast:
    if isinstance(s, ViewDecl):
      views.append(s)
    elif isinstance(s, Import) and s.ast is not None \
         and next((d.name for d in s.ast if isinstance(d, Module)), None) == module:
      views += _views(s.ast, module)
  return views

def check_interfaces(ast: Sequence[Statement], module: str, hidden: set[str]) -> None:
  """Report a declaration that a program in another module can use but
  whose statement or type mentions a name that it cannot (#1414). The
  source of a view is not hidden: a program sees it as the view, as it
  sees UInt's private `Binary` as `UInt`. Also report an `export` of a
  private name."""
  stmts = [s for s in ast if not isinstance(s, Export)]
  hidden = hidden | (_exported_names(stmts, module, module)
                     - _exported_names(stmts, module, _FOREIGN))
  for stmt in ast:
    if isinstance(stmt, Export) and any(n in hidden for n in stmt.resolved_names):
      user_error(stmt.location, f'{stmt.name} is private, so it cannot be exported.')
  hidden -= set(_mentioned([v.source for v in _views(ast, module)], hidden))
  public = _exported_names(ast, module, _FOREIGN)
  for stmt in ast:
    name = getattr(stmt, 'name', None)
    if not isinstance(name, str) or name not in public:
      continue
    part, values = _interface(stmt)
    names = list(dict.fromkeys(base_name(n) for n in _mentioned(values, hidden)))
    if names:
      user_error(stmt.location,
                 f'{base_name(name)} can be used outside module {module}, '
                 f'but its {part} mentions {", ".join(names)}, which cannot be used there. '
                 f'Make {base_name(name)} private (a lemma, for a theorem), '
                 f'or make what it mentions public.')

_MODULE_LINE = re.compile(r'^(private\s+)?module\s+(\w+)', re.M)

def stdlib_prelude(lib_dir: str) -> list[str]:
  """The files of ``lib_dir`` that a program may import, and so the
  prelude: each file that is its module's entry point (its name is the
  module's name, or it declares no module), except the entry of a
  private submodule (#1412)."""
  prelude = []
  for file in sorted(os.listdir(lib_dir)):
    if file.endswith('.pf'):
      with open(os.path.join(lib_dir, file), encoding='utf-8') as f:
        m = _MODULE_LINE.search(f.read())
      if m is None or (m.group(2) == file[:-3] and not m.group(1)):
        prelude.append(file[:-3])
  return prelude

LIB_DIR = os.path.realpath(os.path.join(os.path.dirname(__file__), '..', 'lib'))

def in_lib(filename: str) -> bool:
  return os.path.dirname(os.path.realpath(filename)) == LIB_DIR

def prelude_imports(prelude: Sequence[str], ast: Sequence[Statement]) -> list[Import]:
  """The private imports of the standard library that go in front of
  ``ast``. A module the file imports with `using` or `hiding` is left
  out, so that its filter decides which names come in (#365)."""
  filtered = {s.name for s in ast if isinstance(s, Import)
              and (s.using is not None or s.hiding is not None)}
  return [Import(Meta(), name, visibility='private')  # type: ignore[no-untyped-call, unused-ignore]
          for name in prelude if name not in filtered]

# The modules whose import is being processed, outermost first, to
# report an import cycle instead of recursing forever.
modules_being_imported: tuple[str, ...] = ()

@contextmanager
def importing(name: str) -> Iterator[None]:
  """While the module `name` is uniquified, an import of it is a cycle."""
  global modules_being_imported
  saved = modules_being_imported
  modules_being_imported = saved + (name,)
  try:
    yield
  finally:
    modules_being_imported = saved

def find_file(loc: Meta, name: str) -> str:
  """The file of module ``name``: first in the folder of the file that
  imports it, then in the workspace folder and the import directories.
  A module found both next to the importer and elsewhere is an error,
  so that a student's `Set.pf` does not silently replace the library's
  (#1459)."""
  importer = getattr(loc, 'filename', None)
  local = None
  if not loc.empty and importer and os.path.isfile(importer):
    candidate = os.path.join(os.path.dirname(importer), name + '.pf')
    if os.path.isfile(candidate):
      local = candidate
  folder = get_workspace_folder()
  other = next((f for dir in ([folder] if folder else []) + get_import_directories()
                if os.path.isfile(f := os.path.join(dir, name + '.pf'))), None)
  if local is not None:
    if other is not None and not in_lib(local) \
       and os.path.realpath(other) != os.path.realpath(local):
      user_error(loc, 'two files could be imported as ' + name + ':\n\t'
                 + local + '\nnext to this file, and\n\t' + other
                 + '\nRename one of them.')
    return local
  if other is not None:
    return other
  user_error(loc, 'could not find a file for import: ' + name)

def greatest_lower_bound(vis1: str, vis2: str) -> str:
    if vis1 == 'public':
        return vis2
    elif vis1 == 'private' or vis1 == 'default':
        return 'private'
    else:
        raise InternalError('in greatest_lower_bound: unknown visibility: ' + vis1)

def _stmt_primary_name(stmt: Statement) -> str | None:
  # The user-visible name to match against an import's using/hiding list,
  # or None for statements that don't export a name.
  name = getattr(stmt, 'name', None)
  if isinstance(name, str):
    return base_name(name)
  return None

@dataclass
class Import(Declaration):
  # `ast` is the parsed module body (a list of top-level Statements),
  # not a single AST node. The dataclass field is annotated as such so
  # downstream consumers (lower.py, the proof-checker's Import-arm
  # process_declaration loop) get the right narrowing.
  ast: Optional[List["Statement"]] = None
  using:  Optional[List[str]] = None    # whitelist; None means no whitelist
  hiding: Optional[List[str]] = None    # blacklist; None means no blacklist
  # Stands for `ast` in the checker's cache keys, so hashing an import
  # need not walk the module (#1387). See `module_digests`.
  digest: Optional[int] = None

  def _filter_clause_str(self) -> str:
    # Operator names are stored bare (`≲`), but the parser only accepts
    # them in a using/hiding list behind the `operator` keyword, so print
    # them with `complete_name` to keep the clause reparseable.
    if self.using is not None:
      return ' using ' + ' | '.join(complete_name(n) for n in self.using)
    if self.hiding is not None:
      return ' hiding ' + ' | '.join(complete_name(n) for n in self.hiding)
    return ''

  def __str__(self) -> str:
    prefix = 'public ' if self.visibility == 'public' else ''
    return prefix + 'import ' + self.name + self._filter_clause_str()

  def pretty_print(self, indent: int) -> str:
    return indent*' '  + str(self) + '\n'

  def _filter_admits(self, stmt: Statement) -> bool:
    using = self.using
    hiding = self.hiding
    if using is None and hiding is None:
      return True
    name = _stmt_primary_name(stmt)
    if name is None:
      return True
    if using is not None:
      return name in using
    return name not in cast(List[str], hiding)

  def _validate_filter(self, new_ast: List[Statement],
                       importing_module: str) -> None:
    if self.using is None and self.hiding is None:
      return
    # Build the set of names actually exported to the importing module by
    # replaying collect_exports over the module body. A statement's primary
    # name counts only when that statement contributes at least one visible
    # name to the importer, so private (non-exported) declarations are
    # rejected the same way an unknown name is. `module`/`import` statements
    # thread the current-module context exactly as the real export loop does,
    # so we restore it before returning.
    saved_module = get_current_module()
    exported: set[str] = set()
    for s in new_ast:
      name = _stmt_primary_name(s)
      probe: UniquifyEnv = {'no overload': {}}
      s.collect_exports(probe, importing_module)
      if name is not None and any(
          k != 'no overload' and not k.startswith('__module__') for k in probe):
        exported.add(name)
    set_current_module(saved_module)
    requested = self.using if self.using is not None else self.hiding
    assert requested is not None
    for name in requested:
      if name not in exported:
        clause = 'using' if self.using is not None else 'hiding'
        user_error(self.location,
                   "import " + clause + ": '" + name
                   + "' is not exported by module '" + self.name + "'")

  def _check_access(self, new_ast: List[Statement], importing_module: str) -> None:
    """A file of module M whose name is not M is internal to M, and only
    files of M may import it. The entry of `private module M in P` may be
    imported only by files of M or P, and not publicly (#1412).

    An import from within M, or from P, also records the names it brings
    in that a program outside the importer's module cannot use."""
    decl = next((s for s in new_ast if isinstance(s, Module)), None)
    if decl is None:
      return
    if importing_module != decl.name:
      if self.name != decl.name:
        user_error(self.location, f'{self.name} is internal to module {decl.name}; '
                   f'import {decl.name} instead.')
      if decl.parent is None:
        return
      if importing_module != decl.parent:
        user_error(self.location, f'{decl.name} is private to module {decl.parent}; '
                   f'import {decl.parent} instead.')
      if self.visibility == 'public':
        user_error(self.location, f'{decl.name} is private to module {decl.parent}, '
                   'so a file of that module may not import it publicly.')
    if hidden_names_stack:
      admitted = [s for s in new_ast if self._filter_admits(s)]
      names = _exported_names(admitted, decl.name, importing_module)
      if importing_module == decl.name:
        names -= _exported_names(admitted, decl.name, _FOREIGN)
      hidden_names_stack[-1].update(names)

  def uniquify(self, env: object, ctx: object) -> Import:
    env = cast(UniquifyEnv, env)
    ctx = cast(UniquifyContext, ctx)
    importing_module = get_current_module()
    set_current_module(self.name)
    if get_verbose():
      print('uniquify import ' + self.name + ' ==> ' + importing_module + '\n')
    old_verbose = get_verbose()
    if get_verbose() == VerboseLevel.CURR_ONLY:
      set_verbose(VerboseLevel.NONE)

    # Restore the module/verbose globals even if an error (e.g. a bad
    # using/hiding filter) aborts the import, so a later top-level check
    # sharing this process does not inherit a stale current module.
    try:
      global uniquified_modules
      if self.name in modules_being_imported:
        cycle = modules_being_imported[modules_being_imported.index(self.name):]
        user_error(self.location, 'import cycle: '
                   + ' imports '.join(cycle + (self.name,)))
      elif self.name in uniquified_modules.keys():
        if not self.location.empty:
          find_file(self.location, self.name)  # reports a name collision
        new_ast = uniquified_modules[self.name]
      else:
        filename = find_file(self.location, self.name)
        file = open(filename, 'r', encoding="utf-8")
        src = file.read()
        file.close()
        if get_recursive_descent():
          from rec_desc_parser import get_filename, set_filename, parse
        else:
          from parser import get_filename, set_filename, parse
        old_filename = get_filename()
        set_filename(filename)
        parsed_ast = parse(src, trace=False)
        set_filename(old_filename)
        # A file outside lib/ gets the standard library even when it is
        # imported rather than checked itself (#1459). A prelude module
        # imports the others it needs, as the files in lib/ do, and so
        # do the files it imports.
        prelude = get_import_prelude()
        no_prelude = self.name in prelude or in_lib(filename)
        if not no_prelude:
          parsed_ast = prelude_imports(prelude, parsed_ast) + parsed_ast
        with importing(self.name):
          set_import_prelude(() if no_prelude else prelude)
          try:
            new_ast = uniquify_deduce(parsed_ast, ctx)
          finally:
            set_import_prelude(prelude)
        uniquified_modules[self.name] = new_ast
        digest = _module_digest(src, ctx.scope, new_ast)
        if digest is not None:
          module_digests[self.name] = digest

      self._check_access(new_ast, importing_module)
      env['__module__' + self.name] = None
      if get_verbose():
          print('collecting exports from ' + self.name + ' for import to ' + importing_module + '\n')
      self._validate_filter(new_ast, importing_module)
      for stmt in new_ast:
        if self._filter_admits(stmt):
          stmt.collect_exports(env, importing_module)
      if get_verbose():
        print('\tuniquify finished import ' + self.name)
    finally:
      set_verbose(old_verbose)
      set_current_module(importing_module)
    return Import(self.location, self.name, new_ast,
                  visibility=self.visibility,
                  using=self.using, hiding=self.hiding,
                  digest=module_digests.get(self.name))

  def collect_exports(self, export_env: UniquifyEnv, importing_module: str) -> None:
    module_name = '__module__' + self.name
    if self.visibility == 'public' and not (module_name in export_env.keys()):
      # Restore the module whose exports are being collected, not the
      # importer's: the declarations after this import still belong to
      # it, so its private ones must not be exported.
      outer_module = get_current_module()
      set_current_module(self.name)
      export_env[module_name] = None
      for stmt in cast(List[Statement], self.ast):
        if self._filter_admits(stmt):
          stmt.collect_exports(export_env, importing_module)
      set_current_module(outer_module)

@dataclass
class Auto(Statement):
  name: Term
  # `auto R on literals`: the rule fires only when each of its
  # variables matches a literal (see `is_literal`).
  on_literals: bool = False

  def key(self) -> str:
      return str(self.name)

  def print_theorems_statement(self, f: TextIO) -> None:
      print(str(self) + '\n', file=f)

  def __str__(self) -> str:
    return 'auto ' + str(self.name) + (' on literals' if self.on_literals else '')

  def collect_exports(self, export_env: UniquifyEnv, importing_module: str) -> None:
    pass

@dataclass
class Inductive(Statement):
  typ: Type
  thm_name: Term

  def __str__(self) -> str:
    return 'inductive ' + str(self.typ) + ' by ' + str(self.thm_name)

  def collect_exports(self, export_env: UniquifyEnv, importing_module: str) -> None:
    pass

@dataclass
class Decreasing(Statement):
  """`decreasing V by thm`: thm shows that a `recursive` function over
  view V terminates (#1435)."""
  view: Type
  thm_name: Term

  def __str__(self) -> str:
    return 'decreasing ' + str(self.view) + ' by ' + str(self.thm_name)

  def collect_exports(self, export_env: UniquifyEnv, importing_module: str) -> None:
    pass


@dataclass
class Module(Statement):
  name: str
  # `private module Nat in UInt`: only files of module UInt (or of Nat)
  # may import Nat (#1412).
  parent: Optional[str] = None

  def __str__(self) -> str:
    if self.parent is None:
      return 'module ' + self.name
    return 'private module ' + self.name + ' in ' + self.parent

  def pretty_print(self, indent: int) -> str:
      return indent*' ' + str(self) + '\n'

  def uniquify(self, env: UniquifyEnv, ctx: UniquifyContext) -> Module:
      set_current_module(self.name)
      return Module(self.location, self.name, self.parent)

  def collect_exports(self, export_env: UniquifyEnv, importing_module: str) -> None:
      set_current_module(self.name)

@dataclass
class Export(Statement):
  name: str
  resolved_names: list[str] = field(default_factory=list)

  def pretty_print(self, indent: int) -> str:
      return indent*' ' + 'export ' + self.name + '\n'
  
  def uniquify(self, env: UniquifyEnv, ctx: UniquifyContext) -> Export:
      return Export(self.location, self.name, env[self.name])

  def collect_exports(self, export_env: UniquifyEnv, importing_module: str) -> None:
      for x in self.resolved_names:
          extend(export_env, base_name(x), x, self.location)
      
@dataclass
class Associative(Statement):
  type_params: List[str]
  op: Term
  typeof: Type

  def __str__(self) -> str:
    op_name = complete_name(self.op.get_name()) if isinstance(self.op, VarRef) else str(self.op)
    type_params = ' <' + ','.join(self.type_params) + '>' if len(self.type_params) > 0 else ''
    return 'associative ' + op_name + type_params + ' in ' + str(self.typeof)

  def uniquify(self, env: UniquifyEnv, ctx: UniquifyContext) -> Associative:
    new_op = self.op.uniquify(env, ctx)
    body_env, new_type_params = uniquify_type_params(
        env, self.type_params, ctx, self.location, overwrite)
    new_typeof = self.typeof.uniquify(body_env, ctx)
    return Associative(self.location, new_type_params, new_op, new_typeof)

  def collect_exports(self, export_env: UniquifyEnv, importing_module: str) -> None:
    opname = cast(VarRef, self.op).get_name()
    full_name = '__associative_' + opname
    base = base_name(opname)
    full_base_name = '__associative_' + base
    export_env[full_base_name] = [full_name]

@dataclass
class Trace(Statement):
  rec_fun: Var

  def __str__(self) -> str:
    return 'trace ' + str(self.rec_fun)

  def reduce(self, env: Env) -> None:  # type: ignore[override]
    # Side-effecting: drives the runtime trace flag via `Var.reduce`'s
    # env-lookup path. Returns None on purpose; the default
    # `_map_children`-based `reduce` would build a fresh Trace node,
    # which is not what callers want here.
    reduce_rec_fun = cast(Callable[[Env], object], self.rec_fun.reduce)
    reduce_rec_fun(env)

  def collect_exports(self, export_env: UniquifyEnv, importing_module: str) -> None:
    pass


################################################################################

# Back-pointers from a predicate's uniquified name to its Predicate AST
# node. Populated during Predicate.uniquify and read by the proof checker
# when desugaring `rule induction`. Persisted across check_deduce
# invocations because uniquify happens once per file.
_predicate_decls_by_unique_name: dict[str, Predicate] = {}

def get_predicate_decl(unique_name:str) -> Predicate | None:
  return _predicate_decls_by_unique_name.get(unique_name)
