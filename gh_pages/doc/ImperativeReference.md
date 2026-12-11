# Experimental Imperative Reference

This page documents Deduce's imperative-verification surface. The
design is described in
[docs/imperative-verification-plan.md](https://github.com/jsiek/deduce/blob/main/docs/imperative-verification-plan.md)
and tracked by [issue #854](https://github.com/jsiek/deduce/issues/854).

**Status:** Phase 1 (parser/AST + declaration plumbing). The grammar
entries below are recognized by both parsers and the pretty-printer
round-trips them. `proc`, `observer`, `object`, and `resource`
declarations are currently *accepted* — they are threaded through
imports/exports and LSP symbols, and public `proc`/`observer` contracts
additionally go through the exported-contract visibility check — but
their bodies and specifications are **not verified**. The imperative
verifier itself does not exist yet, so a file containing these
declarations reports `is valid` without any correctness guarantee.
Verification lands in later phases.

Most of the surface lives behind the `--experimental-imperative`
flag. The exceptions are noted per-section.

## Contents

- [Frame Expression](#frame-expression)
- [Mutable Array Type](#mutable-array-type)
- [Object (Statement)](#object-statement)
- [Observer (Statement)](#observer-statement)
- [Procedure (Statement)](#procedure-statement)
- [Resource (Statement)](#resource-statement)
- [Resource Formulas](#resource-formulas)

## Frame Expression

```deduce-grammar
frame_expr ::= "{" "}"
frame_expr ::= "footprint" "(" term ")"
frame_expr ::= term
frame_list ::= frame_expr
frame_list ::= frame_expr "," frame_list
```

A frame expression denotes a set of heap locations referenced by the
`reads` and `modifies` clauses of a [Procedure](#procedure-statement)
or the `reads` clause of an [Observer](#observer-statement). The empty
set is written `{}`, `footprint(e)` names the ghost footprint owned
by `e`, `e.f` names one mutable object field, and a bare term `e`
names every cell of a mutable structure. A frame list is a
comma-separated union.

## Mutable Array Type

The mutable-array type `[T]!` is defined in the main
[Type](./Reference.md#type) grammar. It is parser-only today and
requires `--experimental-imperative`.

## Object (Statement)

```deduce-grammar
statement ::= visibility "object" IDENT type_params_opt object_body_opt
object_body_opt ::= ε
object_body_opt ::= "{" object_field_list "}"
object_field_list ::= ε
object_field_list ::= object_field object_field_list
object_field ::= "var" identifier ":" type
object_field ::= "ghost" "var" identifier ":" type
```

An `object` declaration introduces a heap-allocated type with a fixed
set of fields. Each field is introduced by `var`, optionally preceded
by `ghost` to mark a specification-only field. The body braces may be
omitted to declare a bodyless object.

```{.deduce^#object_example}
object Empty

object Cell<T> {
  var value : T
  ghost var Repr : bool
}
```

Field-level visibility is determined by the enclosing object: an
`opaque object` hides its fields outside the defining module;
otherwise fields follow the object's visibility.

Object declarations parse without `--experimental-imperative`, but
mutation, allocation, and field reads/writes still have no runtime or
proof semantics — those land with the verifier in later phases.

## Observer (Statement)

```deduce-grammar
statement ::= visibility "observer" identifier type_params_opt "(" proc_param_list ")" "->" type observer_reads_list observer_body_opt
observer_reads_list ::= ε
observer_reads_list ::= observer_reads observer_reads_list
observer_reads ::= "reads" frame_list
observer_body_opt ::= ε
observer_body_opt ::= "{" term "}"
```

An `observer` is a pure specification function over mutable state. It
may read the heap through its [Frame Expression](#frame-expression)
`reads` clauses but cannot mutate it. Repeated `reads` clauses union
their frames. The optional body, when present, is an ordinary Deduce
term computing the observer's result.

```deduce
observer sorted(a: [UInt]!) -> bool
  reads a
{
  all i:UInt, j:UInt.
    i < j and j < length(a) -> a[i] <= a[j]
}
```

Observer declarations require `--experimental-imperative`. They are
accepted but not verified: the observer body is parsed and the
declaration participates in module visibility and LSP symbols, but no
proof semantics are attached until the imperative verifier exists.

## Procedure (Statement)

```deduce-grammar
statement ::= visibility "proc" identifier type_params_opt "(" proc_param_list ")" proc_return_opt proc_spec_list imp_block proc_proof_opt
proc_param_list ::= ε
proc_param_list ::= proc_param
proc_param_list ::= proc_param "," proc_param_list
proc_param ::= identifier ":" type
proc_param ::= "ghost" identifier ":" type
proc_return_opt ::= ε
proc_return_opt ::= "->" type
proc_spec_list ::= ε
proc_spec_list ::= proc_spec proc_spec_list
proc_spec ::= "requires" term
proc_spec ::= "ensures" identifier ":" term
proc_spec ::= "ensures" term
proc_spec ::= "reads" frame_list
proc_spec ::= "modifies" frame_list
proc_spec ::= "decreases" term
```

A `proc` declares an imperative procedure. Parameters may be marked
`ghost` to indicate they exist only for specification. The optional
`-> type` annotates the procedure's return type. Specification clauses
may be repeated and are interpreted as conjunction for `requires` and
`ensures`, and union for `reads` and `modifies`. An `ensures` clause
may carry a label so that callers can cite the postcondition by name.

```deduce
proc swap(a: [UInt]!, i: UInt, j: UInt)
  requires i < length(a)
  requires j < length(a)
  modifies a[i], a[j]
  ensures a[i] = old(a[j])
  ensures a[j] = old(a[i])
{
  var tmp : UInt := a[i]
  a[i] := a[j]
  a[j] := tmp
}
```

Procedure declarations require `--experimental-imperative`. They are
accepted but not verified: a procedure body is parsed and the
declaration participates in module visibility and LSP symbols, but its
body and contract are not yet type-checked or verified against the
verification goals until the imperative verifier exists. Frame clauses
use the [Frame Expression](#frame-expression) grammar.

## Procedure Body (Statement Block)

```deduce-grammar
imp_block ::= "{" imp_stmt_list "}"
imp_stmt_list ::= ε
imp_stmt_list ::= imp_stmt imp_stmt_list
imp_stmt ::= "var" identifier ":" type ":=" imp_rhs
imp_stmt ::= "var" identifier ":=" imp_rhs
imp_stmt ::= "ghost" "var" identifier ":" type ":=" imp_rhs
imp_stmt ::= "ghost" "var" identifier ":=" imp_rhs
imp_stmt ::= imp_lvalue ":=" imp_rhs
imp_stmt ::= "if" term imp_block "else" imp_block
imp_stmt ::= "if" term imp_block
imp_stmt ::= "while" term loop_spec_list imp_block
imp_stmt ::= "assert" term
imp_stmt ::= "assert" term "by" imp_proof
imp_stmt ::= "assume" term
imp_stmt ::= "call" term
imp_stmt ::= "call" term "as" identifier
imp_stmt ::= "call" term "by" imp_proof
imp_stmt ::= "call" term "as" identifier "by" imp_proof
imp_stmt ::= "return" term
imp_rhs ::= term
imp_rhs ::= "call" term
imp_rhs ::= "call" term "as" identifier
imp_lvalue ::= identifier
imp_lvalue ::= identifier "[" term "]"
imp_lvalue ::= identifier FIELDACCESS
imp_proof ::= IDENT FIELDACCESS
imp_proof ::= proof
loop_spec_list ::= ε
loop_spec_list ::= loop_spec loop_spec_list
loop_spec ::= "invariant" term
loop_spec ::= "modifies" frame_list
loop_spec ::= "established" "by" imp_proof
loop_spec ::= "preserved" "by" imp_proof
loop_spec ::= "decreases" term
loop_spec ::= "decreases" term "by" imp_proof
```

A procedure body is a brace-delimited sequence of imperative
statements. Local variables are introduced with `var` (or `ghost var`
for specification-only values) and an optional type annotation. An
assignment target is a local variable, a mutable array cell `a[i]`, or a
field `p.f`. An imperative `if` uses braces rather than the `then`/`else`
of the pure `if` term, so pure conditional terms are unaffected inside a
procedure body. A `while` loop carries repeated `invariant`, `modifies`,
`established by`, `preserved by`, and `decreases` annotations before its
body. The `assert`, `assume`, `call`, and `return` statements take an
ordinary term or formula.

### Proof clauses, proof slots, and call labels

Verification points may carry an explicit proof after `by`: `assert P by
p`, `call f(args) by p`, and a loop's `established by p`, `preserved by
q`, and `decreases d by r`. A proof clause (`imp_proof`) is either an
ordinary Deduce proof expression — which also covers a bare proof-slot
label such as `loop_init` — or a qualified call-postcondition reference
such as `h.valid_post`.

A `call` may bind a call label with `as h`, exposing the callee's
labelled postconditions as `h.<label>` facts for later proof clauses. A
call used as a `var`/assignment right-hand side (`var x := call f(args)
as h`) may bind a label the same way.

Long proofs move out of line into a procedure's optional `proof ... end`
block, one `label { proof }` entry per proof slot named by a `by label`
clause:

```deduce-grammar
statement ::= visibility "proc" identifier type_params_opt "(" proc_param_list ")" proc_return_opt proc_spec_list imp_block proc_proof_opt
proc_proof_opt ::= ε
proc_proof_opt ::= "proof" proc_proof_entry_list "end"
proc_proof_entry_list ::= proc_proof_entry
proc_proof_entry_list ::= proc_proof_entry proc_proof_entry_list
proc_proof_entry ::= identifier "{" proof "}"
```

For a procedure the verifier fully models (Phase 2n, issue #1123), each
`by <slot>` clause is matched to exactly one entry, and that entry's proof
is checked against the very goal and givens the inline form would see at the
`by` clause -- not at the end of the procedure, so a fact established later
in the body is not in scope for an earlier slot. A slot label may not repeat
within a block, nor share a name with an in-scope theorem (a bare
`by <label>` would then be ambiguous), and every entry must be cited by some
`by` clause -- a duplicate, ambiguous, or unused slot is rejected. Proof-slot
labels are local to their procedure and are not module exports.

Tying `h.valid_post` to a call label still lands with call verification in a
later phase.

## Allocation (Term)

```deduce-grammar
atomic_term ::= "new" IDENT new_type_args "(" term_list ")"
new_type_args ::= ε
new_type_args ::= "<" type_list ">"
```

`new Obj<T..>(args)` allocates a fresh instance of an
[object](#object-statement) type `Obj`, passing the constructor arguments
`args`. The optional angle-bracket type arguments instantiate a generic
object's type parameters; unlike a procedure/object binding list these are
*types*, so a compound argument such as `new Node<List<T>>(...)` parses.

Allocation is only valid as the right-hand side of a `var`/assignment inside a
procedure body (for example `var c := new Cell<UInt>(0)`); the `new` keyword in
any other, pure-term position is a parse error. It requires
`--experimental-imperative` and, like the other imperative forms, is currently
accepted but not verified.

## Resource (Statement)

```deduce-grammar
statement ::= visibility "resource" identifier type_params_opt "(" proc_param_list ")" resource_body_opt
resource_body_opt ::= ε
resource_body_opt ::= "{" term "}"
```

A `resource` declares a named separation-logic predicate over mutable
state. Its parameters reuse the [Procedure](#procedure-statement)
parameter grammar. The optional body, when present, is a
[resource formula](#resource-formulas) describing the heap ownership the
resource stands for; a bodyless resource is an abstract predicate whose
definition is supplied elsewhere.

```deduce
resource list_seg(p: Node, q: Node)
{
  p = q ** emp
  or (p ≠ q ** p |-> q ** list_seg(q, q))
}
```

Resource declarations require `--experimental-imperative`. They are
accepted but not verified: the resource body is parsed and the
declaration participates in module visibility and LSP symbols, but the
separation-logic connectives it contains have no proof rules until the
resource tier of the verifier exists.

## Resource Formulas

```deduce-grammar
atomic_term ::= "emp"
sep_term ::= sep_term "**" pointsto_term
sep_term ::= pointsto_term
pointsto_term ::= equality_term "|->" equality_term
pointsto_term ::= equality_term
```

Resource formulas extend the ordinary term grammar with three
separation-logic connectives, gated behind `--experimental-imperative`:

- `emp` is the empty resource — a heap owning no locations.
- `p ** q` is the *separating conjunction*: the heap splits into two
  disjoint parts, one satisfying `p` and the other `q`. It is
  left-associative, looser than `|->` but tighter than `and`/`or`.
- `a |-> b` is the *points-to* assertion: a heap owning exactly the
  single cell at address `a`, holding value `b`. It is non-associative,
  so `a |-> b |-> c` must be parenthesized. A field-access address such
  as `p.f` is an ordinary atomic term, so it needs no extra syntax on
  the left of `|->`.

These connectives parse into ordinary `Term` nodes; they have no proof
rules or runtime meaning yet.

<!--
```{.deduce^file=ImperativeReference.pf}
<<object_example>>
```
-->

