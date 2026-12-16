# Tactics Cheat Sheet

A dense reference for the proof-language constructs in Deduce — every tactic with a one-line meaning, plus the syntactic pitfalls that catch beginners.

This page complements two other documents:

- The [Cheat Sheet](./CheatSheet.md) — strategy advice keyed by the *shape of the goal* ("if my goal is `P and Q`, what do I do?").
- The [Reference](./Reference.md) — every construct and standard-library name, grouped by kind (language forms, types, functions, theorems, …), each construct with a page of its own.

If a name on this page is unfamiliar, follow the link in the Reference column for the long-form description.

## Top-level statement forms

| Form | Meaning |
| --- | --- |
| `theorem name: P proof ... end` | A named proof of `P`. **Visible across module boundaries.** |
| `lemma name: P proof ... end` | A named proof of `P`. **Module-private** — references from another module fail with "undefined proof variable". |
| `postulate name: P` | Assume `P` without proof. `python deduce.py --postulates file.pf` lists the postulates a file depends on. |
| `postulate type T` / `postulate fun f : T` | Declare an abstract type, or a constant or function with no definition. |
| `auto name` | Register an equation `name : LHS = RHS` as an automatic rewrite. It is used whenever Deduce simplifies a formula: by `simplify`, a period, `evaluate`, and when a proof is compared with the goal. |
| `associative operator* in T` | Register `*` as associative for `T`: `replace` matches up to its parentheses, and simplifying drops them. |
| `view V { source S target T into f out g roundtrip thm inverse inv }` | Declare a checked pattern-matching view. `thm` must prove `f(g(v)) = v`; optional `inv` names `g(f(x)) = x`. |
| `recursive f(V, A) -> R { f(C(args), y) = ... }` | If `V` is a view, define a terminating recursive function by matching on `V`'s target constructors. |
| `recursive f(T) -> R { ... } and g(U) -> S { ... }` | Mutually recursive functions: each body may call `f` and `g` on a part of its pattern, as `leaves(rnode(ts)) = leaves_all(ts)` for a tree whose children are a `List<RTree>`. |
| `union A { ... } and B { ... }` | Unions that mention each other (a union may otherwise mention only itself and the types above it), as `union Expr { num(UInt)  block(Stmt) } and Stmt { skip  eval(Expr) }`. Functions on them form a group (`recursive f(A) ... and g(B) ...`); proofs use `induction A and B`. |

## Proof structure

| Form | Effect on the goal |
| --- | --- |
| `arbitrary x:T, y:T` | Introduce universal variables: `∀x:T,y:T. P` becomes `P`. |
| `arbitrary T:type where { C<T> }` | Introduce a type with a [where clause](./Reference.md#where-clause): the operations of `C` (and the concepts it refines) are in scope at `T`, and its theorems are givens. Use the theorem at a type with `thm<Bool>`, which needs a model of `C<Bool>` in scope. The clause must repeat the goal's, including same-type constraints (`where { Container<C>, @Container<C>.Elem = bool }`). An associated type is written `@Container<C>.Elem` and is a type of its own unless a constraint says otherwise; `thm<τ>` checks the constraints at the models' types. |
| `assume name: P`&nbsp;/&nbsp;`suppose name: P` | Discharge an antecedent: `if P then Q` becomes `Q`, with `name : P` in scope. The two keywords are synonyms. |
| `have name: P by proof` | Add `name : P` to scope without changing the goal. |
| `show P` | Restate the current goal verbatim (must already match — useful for documenting where you are). |
| `suffices Q by reason` | Replace the goal with `Q`, where `reason` is a proof of `Q → original_goal`. Often `Q` is the goal *after* a `replace` or `expand` you want to make explicit. |
| `conclude P by proof` | Discharge the goal `P` with `proof`. Like `have` but the formula must equal the current goal. |
| `Given: G` `Prove: Q` `1. P by proof` `2. ...` | A [two-column proof](./Reference.md#two-column-proof): rows are `have`s labelled `1`, `2`, ...; a reason cites row 1 as `1`; the last row must prove the goal (or a formula that implies it). Rows inside the reason of row 2 are numbered `2.1.`, `2.2.`, ... and cited as `2.1`. `Given:` (checked like `recall`) and `Prove:` (checked like `conclude`) are optional. |

## Equality tactics

| Form | Effect |
| --- | --- |
| `.` (period) | **Closes the goal** trivially: definitional equality, reflexivity, or `true`. |
| `evaluate` | **Closes the goal** by expanding every (non-opaque) definition on both sides; fails if the result is not `true`. It is a terminal tactic — cannot be followed by `replace`/`expand`/etc. For the transforming variant, see `evaluate in p` below. |
| `expand f \| g` | Unfold the definitions of `f` and `g` in the goal as written; the result stays as written (no `auto` rules, no arithmetic). If a name has no place to unfold as written, it is an error: write `simplify` first. |
| `replace eq` | Rewrite the **goal** as written, left-to-right, using `eq : LHS = RHS`; the result stays as written. If `LHS` does not occur as written, it is an error: write `simplify` first. |
| `replace eq in p` | Rewrite within proof `p`'s formula and return a new proof of the rewritten formula. |
| `evaluate in p` | Given a proof `p : P`, return a proof of `P` with every (non-opaque) definition expanded. The transforming counterpart of `evaluate`. |
| `replace eq1 \| eq2 \| ...` | Apply rewrites in sequence, with no simplification between them. |
| `simplify` / `simplify in p` | Simplify the goal (or the formula of `p`): `auto` rules, arithmetic on literals, `if true then A else B`, dropping parentheses of associative operators and of nested `and`/`or`. The rest of the proof follows it. |
| `algebra` / `algebra with p1 \| p2` | **Closes the goal** when it is an equation whose sides are equal as polynomials (`(x + y) ^ (2:UInt) = x ^ (2:UInt) + 2 * x * y + y * y`, with powers whose exponent is a `UInt` literal), over `UInt`, `Int`, `Rat`, `Real`, or any type that models `CommSemiring` (with `-` normalized at the types that model `CommRing`: `Int`, `Rat`, `Real`; `∸` is an unknown), or as fractions (`x / y * y = x`, with `/`, `inv`, and `1/2` at the types that model `Field`: `Rat`, `Real`; each inverted factor must be nonzero by a given, a `with` fact, or linear arithmetic from them); or when it is a linear equation or inequality (`=`, `≤`, `<`, `≥`, `>`), its negation, or `false`, that follows by adding up constant multiples of the givens (and of `p1`, `p2`), over `Rat`, `Real`, and `Angle` (types that model `LinearArith`), and over `UInt` and `Int` (types that model `DiscreteOrderedSemiring`), where `a < b` also means `a + 1 ≤ b` and every `UInt` is at least `0` (`3 < k` from `k = 9 + x`). In the linear case `x * y` and other non-linear subterms are opaque unknowns, but those equal as polynomials (`x * y` and `y * x`) are the same unknown. Over `UInt` and `Int` it is not complete (no case splits or divisibility: `+2 * x = +1` is not refuted), and `x ∸ y` is an unknown unless `y ≤ x` follows from the givens. An equation goal may also follow from the given equations multiplied by polynomials of degree up to 2, over `UInt`, `Int`, `Rat`, `Real` (`phi * phi = phi + 1` after `expand phi` by `algebra with sqrt5_sq`, where `sqrt5_sq: sqrt(real(+5)) * sqrt(real(+5)) = 5`; integer coefficients at `UInt` and `Int`). A goal that the auto rules reduced to `true` (as `x - x = 0` after `replace`) is closed too. See [Algebra](./Reference.md#algebra). |
| `simplify with h1 \| h2` | Simplify the goal, then rewrite with each fact and simplify after it. `h : a = b` rewrites left-to-right like `replace`; `h : not P` substitutes `P` with `false`; any other `h : P` substitutes `P` with `true`. Use it where a later equation of a `replace` chain applies only after simplifying, and in the `case false` arm of a boolean `switch`, where `replace` rejects the `not P` hypothesis. |
| `symmetric p` | If `p : a = b`, returns a proof of `b = a`; if `p : all x. a = b`, of `all x. b = a`. |
| `transitive p1 p2` | `p1 : a = b` together with `p2 : b = c` gives a proof of `a = c`; for `all x. a = b` and `all y. b = c`, of `all x. a = c`. |
| `equations a = b by r1   ... = c by r2   ... = d by r3` | Equational chain — a readable form of nested `transitive`. Inside each step, `expand`/`replace` target the **LHS** by default; wrap a subterm of the RHS in `#...#` to retarget there. |

## Applying lemmas

| Form | Meaning |
| --- | --- |
| `lemma<T1, T2>` | Instantiate the leading type `∀` variables (when the leading `∀` binds types). |
| `lemma[t1, t2]` | Instantiate the leading term `∀` variables. Produces a proof term. |
| `lemma<T>[t1, t2]` | Combined: instantiate type variables, then term variables. |
| `apply lemma to p` | Modus ponens: given `lemma : if P then Q` and `p : P`, returns a proof of `Q`. |
| `apply lemma to p1, p2` | Same, when the antecedent is `P1 and P2` — the comma builds the conjunction. |
| `apply lemma[t] to p` | Combined instantiation and modus ponens. |
| `recall P` | Refer to an in-scope hypothesis by its formula `P` instead of by label. |

## Case analysis and quantifier elimination

| Form | Use |
| --- | --- |
| `switch x { case ctor(args) { ... } ... }` | Pattern-match on a value of a union type. |
| `switch x { case ctor(args) assume eq { ... } }` | Same, with `eq : x = ctor(args)` available in the branch. |
| `cases p case name: Pi { ... } ...` | Disjunction elimination on `p : P1 or P2 or ...`. |
| `induction T case ctor(args) assume IH { ... }` | Structural induction over the union type `T`. |
| `induction T and U case ...` | Proves `(all x:T. P) and (all y:U. Q)`: the cases for `T`'s constructors, then `U`'s; a part of type `T` gets `P` for it, one of type `U` gets `Q`. For mutually recursive functions, such as on `RTree` and `List<RTree>`; take `conjunct 0 of` the theorem for `T` alone. The list must be complete: plain `induction Expr` is an error when `Expr` is declared together with `Stmt` (`union Expr ... and Stmt ...`), and plain `induction RTree` is an error when a constructor holds a `List<RTree>`; the error shows the joint induction to write. Use `switch` for case analysis alone. |
| `induction T by thm[args] case with xs. t assume H, IH { ... }` | Induction by the theorem `thm`, one case per premise: `induction UInt by uint_k_induction[2]` starts at 2 (goal `all n:UInt. if 2 ≤ n then ...`, cases `case 2` and `case with k. 1 + k assume k2, IH`), and `induction UInt by uint_strong_induction` has the single case `case with n. n assume IH`, where `IH : all i:UInt. if i < n then ...`. The assumptions are already stated in terms of the goal: no `define P` or `expand P`. |
| `obtain x where eq: P from p` | Existential elimination: `p : ∃x. P` introduces a fresh `x` together with `eq : P`. |

## Connective introductions

| Goal shape | How to prove |
| --- | --- |
| `P and Q` | Comma: `(proof_of_P, proof_of_Q)`. |
| `P or Q` | Provide a proof of `P` (or of `Q`); the coercion is implicit. `conclude A or B by proof_of_A` works. |
| `if P then Q` | `assume name: P` then prove `Q`. |
| `not P` | `assume name: P` then prove `false`. |
| `false` | `contradict p, np` where `p : P` and `np : not P`. |
| `∀x:T. P` | `arbitrary x:T` then prove `P`. |
| `∀T:type where { C<T> }. P` | `arbitrary T:type where { C<T> }` then prove `P`. |
| `∃x:T. P` | `choose t` (or `choose t1, t2` for nested existentials) then prove `P[x:=t]`. |

## Destructuring conjunctions

| Form | Meaning |
| --- | --- |
| `conjunct 0 of p` | First conjunct of `p : A and B and C ...` (zero-indexed). |
| `conjunct 1 of p` | Second, etc. |

Use these when `apply lemma to p` doesn't typecheck because `p` is a wider conjunction than the lemma's antecedent expects.

## Common pitfalls

1. **The goal stays as written; `auto` rules apply on demand.** `expand`, `replace`, `suffices`, `switch`, `induction`, `define` and `apply`-`to` leave formulas as written, so after `expand operator ⊆` on `A ⊆ A` you can write `arbitrary x:UInt`, `assume h`, `h`, although the goal simplifies to `true`. `expand` and `replace` act only on the formula as written: if they do not apply there it is an error, which shows what the formula simplifies to and says to write `simplify` first if the step applies there. A step that needs a shape (`cases` an `or`, `conjunct` an `and`, `obtain` a `some`, `arbitrary` an `all`, `assume` an `if`, `symmetric` an equation, ...) first tries the formula as written; otherwise it simplifies at the top only until the shape appears, so the parts stay as written: with `h: a ∈ (A - E) ∪ D`, `cases h` has the cases `a ∈ A - E` and `a ∈ D`. A period, `evaluate`, and the check that a proof matches the goal always simplify. The `?` proof prints the goal as written and what it simplifies to.

2. **`lemma` is private.** A `lemma` in another module is not in scope here, even though it is in `lib/`. Promote it to `theorem` or move the call site into the same module.

3. **`replace` only rewrites left-to-right.** To rewrite `RHS → LHS`, use `replace symmetric eq` — or restate the goal so the equation matches its natural direction.

4. **`replace eq` vs `replace eq in p`.** Without `in`, the rewrite applies to the *goal*. With `in p`, it applies inside the formula carried by proof term `p` and produces a new proof term.

5. **Building vs. destructuring conjunctions.** `apply X to A, B` *constructs* the conjunction `A and B` from two separate proofs — no parentheses needed. To go the other way (decompose a hypothesis already of shape `A and B`), use `conjunct 0/1 of`.

6. **Views need their law before use.** A `view` declaration checks the supplied `roundtrip` theorem exactly. For a target type `T`, prove `all v:T. into(out(v)) = v` before the `view` declaration; for generic views, quantify type parameters first. If the declaration includes `inverse inv`, `inv` names the reverse law `all x:Source. out(into(x)) = x`.

7. **Inside `equations`, `expand`/`replace` only touch the LHS.** Each step's left-hand side is implicitly marked as the target; the right-hand side is invisible to `expand`/`replace`. The fix is to wrap the part of the RHS you want to transform in hash marks: `... = # f(x) + y # by expand f.`. The error message "could not find a place to expand definition of `f` in: ..." with the RHS shown is usually this — see [Equations](./Reference.md#equations) for the full rule. Outside `equations`, `expand f` unfolds every call of `f` in the goal; to unfold only one, mark it: `suffices #f(2 + k)# = f(1 + k) + f(k) by .` and then `expand f` leaves the right side alone (see [Mark](./Reference.md#mark)).

8. **`switch P` on a boolean introduces asymmetric assumptions.** `case true assume h { ... }` makes `h : P` available; `case false assume h { ... }` makes `h : not P` available. `simplify with h` works in both branches (it substitutes `P` with `true` or `false` and reduces). If `P` is itself an equation `a = b`, you may also use `replace h` in the `case true` branch; for any other boolean (a predicate call, `≤`, etc.), `replace h` fails with "expected an equation" and you should use `simplify with h`. Also: the introduced formula is `P` (resp. `not P`), not `P = true` (resp. `P = false`) — annotating `assume h: P = true` will fail to match the expected assumption.

9. **`switch n` on `UInt` accepts the public view constructors.** Even though `UInt`'s representation is private, `switch n { case zero { ... } case suc(m) { ... } }` is accepted directly and behaves like a `switch` on a union: each case body sees the goal with `n` substituted by `0` or `1 + m`. Caveats: the subject must be a variable (use `define n = <expr>` first otherwise); the case-style equation hypothesis (`assume eq: n = 0`) is not bound on this path — use `cases uint_zero_or_add_one[n]` (`all x:UInt. x = 0 or (some x':UInt. x = 1 + x')`) when you need the equation as a labelled fact. The IH from the supporting induction theorem is auto-suppressed; use `induction UInt` if you actually want it.

10. **`induction UInt` uses bijective-view constructors.** Write `case zero { ... }` / `case suc(m) assume IH { ... }` when UInt's inverse-backed view is in scope; the registered `uint_induction` theorem supplies the recursive IH behind that public view syntax.

11. **`expand operator ≅` unfolds every `≅` in the formula.** In the geometry library, `≅` is one overloaded operator for segments, angles, and triangles, so expanding it in `if seg(A, B) ≅ seg(D, E) then △ABC ≅ △DEF` unfolds the triangle in the conclusion too. Expand in a single fact instead (`expand operator ≅ in h`). One expand unfolds one level: `△ABC ≅ △DEF` becomes six `≅` facts about its sides and angles, and `expand operator ≅ | operator ≅` goes down to lengths and measures. `∠ABC`, `m∠ABC`, `△ABC`, and `90°` are notation for `angle(A, B, C)`, `m_angle(A, B, C)`, `tri(A, B, C)`, and `deg(+90)` (see [Geometry Notation](./Reference.md#geometry-notation)).

12. **A line that starts with `4.` is a row.** In a two-column proof, each row starts its own line with its number and a period (no space). So do not start a line with a number followed by `.` inside a term or proof: when `recall x = 1.` is split after `=`, the next line `1.` reads as a row. Elsewhere `replace 3.` and `recall x = 1.` mean what they always did. `Given:` and `Prove:` restate the givens and goal exactly: after `assume given` for `if A and B then ...`, write `Given: A and B`, not `Given: A, B`.

13. **Parentheses around a nested `and` / `or` count.** `P or (Q or R)` has two alternatives as written: `cases h` takes two cases (`P`, `Q or R`) or three (`P`, `Q`, `R`), and a case that states its formula may cover several alternatives in a row (`case qr: Q or R { ... }` for `h: P or Q or R`). More cases than alternatives is an error. Likewise `conjunct 1 of h` for `h: P and (Q and R)` is `Q and R` (`conjunct 2 of h` is `R`), and `pq, r` proves `(P and Q) and R`. So with `prem: (A and B) and (C and D)`, name the halves (`have ab: A and B by conjunct 0 of prem`) instead of counting to 3.

14. **`/` is exact division; whole-number division is `÷` (typed `./.`).** `7 / 2` is the `Rat` `7/2`, while `7 ÷ 2 = 3` and `7 % 2 = 1`. So `n / 2` in a function that returns a `UInt` is a type error, which says to write `n ÷ 2`. Numbers mix, and the answer is the wider kind (`UInt` inside `Int` inside `Rat` inside `Real`): with `x : Rat`, write `x / 2`, `x + 1`, `x < 1`, `x = 0`, not `x / rat(2)`. A mixed operation simplifies to the conversion (`x / 2` to `x / rat(2)`, `n + i` to `pos(n) + i`) so the `Rat` theorems and `algebra` apply, and a whole-number `x / y` simplifies to `rat(x) / rat(y)`. A literal keeps one type, so a definition, a function argument, a list element, or an `if` branch of type `Rat` needs `rat(2)`, not `2`. A concrete rational prints as `1/2`, `-1/2`, or `rat(+3)` for a whole value standing alone, and as a plain `3` next to a variable (`x - y = 0`); the printed goal can be pasted back: `x * (1/2)` and `-1/2` (that is, `(-1) / 2`) are the same values.

15. **A theorem about one union of a group needs one about each.** For `union Expr { ... block(Stmt) } and Stmt { ... eval(Expr) }`, plain `induction Expr` is an error, since `block(s)` would get no hypothesis for `s`. State `(all e:Expr. P) and (all s:Stmt. Q)`, prove it by `induction Expr and Stmt`, and take `conjunct 0 of` it for `Expr` alone. The same holds for a union nested in another type, as `rnode(List<RTree>)`: `induction RTree and List<RTree>`. The error message shows the formula and the induction to write.

16. **A `(` at the start of a line is never the start of a call.** So after `choose 0, 0`, a proof `(., .)` on the next line is a proof, not the call `0(., .)`. Put the `(` of a call on the line of the function: `f(x,` and then `y)` on the next line is fine, but `f` and then `(x, y)` on the next line is a parse error.

## Working tips

- **Read the failure message carefully.** It prints the *current* goal at the point of failure — which earlier steps (`expand`, `replace`, `simplify`, `suffices`) may have changed from what you literally wrote.
- **When stuck on syntax, search the standard library.** `grep` for the lemma you want to invoke, or for a similar tactic, in `lib/*.pf` and copy the working pattern.
- **`?` as a proof** prints the current goal and a suggested next step. A cheap way to inspect the proof state mid-construction.
- **`help L`** on a hypothesis label `L` prints what it can be used for.
- **Both parsers must agree.** When changing parsing or AST, run with both `--recursive-descent` (default) and `--lalr`.
