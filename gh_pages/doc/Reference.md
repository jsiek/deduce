# Reference

<!--
Note to maintainers:
This file is not a web page of its own. gh_pages/scripts/reference_pages.py
turns each `## Title {#id}` entry into the page pages/ref/<id>.html and
lists the entries, with every public name of the standard library, on the
Reference's front page, pages/reference.html. Keep each entry's id when
renaming its title: error messages and other pages link to it.

Document the language here, in alphabetical order. A function or operator
of the standard library is documented by the `//` comment above its
definition in lib/, which the front page shows.

Grammar blocks marked `deduce-grammar` are checked against `Deduce.lark`
by CI. Unmarked grammar blocks may intentionally use a simplified
presentation while they are migrated to the strict check.
-->

## Algebra (Proof) {#algebra}

```deduce-grammar
conclusion ::= "algebra" optional_proof_list
```

The proof `algebra` proves an equation whose two sides are equal as
polynomials, a linear equation or inequality that follows from the
givens, or an equation that follows from the given equations
multiplied by polynomials. It also proves a goal that Deduce's automatic rewriting has
already reduced to `true`, such as `x - x = real(+0)` after `replace`.

**Polynomial identities.** If the goal is an equation `a = b` and the
two sides are equal after multiplying out, collecting like terms, and
adding up integer constants, `algebra` proves it. No givens are used.

```
theorem square_sum: all x:Real, y:Real.
  (x + y) * (x + y) = x * x + real(+2) * x * y + y * y
proof
  arbitrary x:Real, y:Real
  algebra
end
```

The sides may use `+`, `*`, powers `x ^ k` whose exponent `k` is a
`UInt` literal, such as `x ^ (2:UInt)`, and integer constants: literals
such as `2`, `+2`, `-2`, `rat(+2)`, and `real(+2)`, and the semiring's
`zero` and `one`. In a ring they may also use `-` (subtraction and
negation), and in a field, `/`, `inv`, and fraction constants (see
below). Any other subterm, such as `f(x)` or a power with a variable
exponent `x ^ n`, is treated as an unknown of its own. So is a power whose expansion is large (an exponent above
256 or more than 16 monomials), such as `(x + y) ^ (30:UInt)`.

This works at the types that model the concept `CommSemiring`
(lib/Algebra.pf), a commutative semiring with a map `from_uint` that
reads constants and a power `^` with a `UInt` exponent: `UInt`, `Int`,
`Rat`, `Real`,
and, inside a proof under `where { CommSemiring<T> }`, the type `T`.
At the types that also model `CommRing` (`Int`, `Rat`, `Real`),
subtraction and negation are normalized too. In a semiring such as
`UInt`, `x ∸ y` is an unknown, so `algebra` proves
`(x ∸ y) * (x + y) = x * (x ∸ y) + (x ∸ y) * y` but not
`(x + y) ∸ y = x`.

```
theorem uint_square_sum: all x:UInt, y:UInt.
  (x + y) * (x + y) = x * x + 2 * x * y + y * y
proof
  arbitrary x:UInt, y:UInt
  algebra
end
```

The proof is checked: `algebra` instantiates the theorem
`semiring_prove` or `ring_prove` of lib/Ring.pf, whose premise, that
the two sides have the same normal form, Deduce evaluates. When the
sides differ, `algebra` shows the two normal forms.

**Field identities.** At the types that model the concept `Field`
(`Rat`, `Real`, and, under `where { Field<T> }`, the type `T`), the
sides may also use `x / y`, `inv(x)`, and fraction constants such as
`1/2` and `real(1/2)`; at `Rat`, a whole-number `n / 2` is the fraction
it stands for. `algebra` brings each side to a
single fraction and compares the cross products. This needs the
denominators to be nonzero: for each factor `d` that is inverted,
`algebra` proves `not (d = zero)` from the givens (and any `with`
facts), directly or by the linear arithmetic below, as `not (y =
real(+0))` from `real(+0) < y`, or `not (real(+2) = real(+0))`. If it
cannot, it lists the conditions it could not prove.

```
theorem div_mult_cancel: all x:Real, y:Real.
  if not (y = real(+0)) then x / y * y = x
proof
  arbitrary x:Real, y:Real
  assume hy
  algebra
end
```

The theorem `field_prove` of lib/Ring.pf checks the proof: its
premises are that the cross products have the same normal form, which
Deduce evaluates, and that the inverted factors are nonzero.

**Linear arithmetic.** Otherwise, `algebra` proves a linear equation
or inequality from the givens: a goal `a = b`, `a ≤ b`, `a < b`, `a ≥ b`, or `a > b`, its
negation (such as `not (a = b)`), or `false`. It combines the givens
that are equations and inequalities (`=`, `≤`, `<`, `≥`, `>`, also
inside `and`) at the goal's type, multiplying each by a constant and
adding them up, as in "add the two equations and subtract". The
optional `with p1 | ... | pn` adds the facts proved by `p1` through
`pn`.

```
theorem supplements_equal: all a:Rat, b:Rat, c:Rat.
  if a + b = rat(+180) and b + c = rat(+180) then a = c
proof
  arbitrary a:Rat, b:Rat, c:Rat
  assume h
  algebra
end
```

The sides of the goal and the givens may use `+`, `-` (subtraction
and negation), constants (`rat(+180)`, `1/2`, `real(+2)`,
`deg(+90)`), multiplication by a constant (`rat(+2) * x` or
`x * rat(+2)`), and, at `Rat` and `Real`, division by a nonzero
constant (`x / real(+2)` or `x * inv(real(+2))`, read as
`real(1/2) * x`). Any other
subterm, such as `x * y` or `f(x)`, is treated as an unknown of its
own. Two such subterms that are equal as polynomials, such as
`x * y` and `y * x`, are the same unknown (at the types that model
`CommRing`, such as `Rat` and `Real`), so `algebra` proves `y * x ≤ z` from
`x * y ≤ z`. It does not use facts about `≠`, `or`, or `all`.

This works at the types that model the concept `LinearArith`
(lib/Linear.pf): `Rat`, `Real`, the angle measures `Angle`
(lib/Angle.pf), and any other ordered vector space over the rationals
(for `UInt` and `Int`, see below). Its proof is checked: the tactic finds the
coefficients, and Deduce checks them by instantiating the theorems
`lin_prove`, `lin_disprove`, and `lin_refute` of lib/Linear.pf at the
goal's type. When there are no such coefficients, `algebra` lists the
givens it used.

**Linear arithmetic over `UInt` and `Int`.** The same goals are proved
at `UInt` and `Int`, from the same kinds of givens.

```
theorem lower_bound: all k:UInt, x:UInt. if k = 9 + x then 3 < k
proof
  arbitrary k:UInt, x:UInt
  assume e
  algebra
end
```

Here `algebra` also uses two facts about whole numbers: `a < b` means
`a + 1 ≤ b`, and every `UInt` is at least `0`. So it proves
`x + 1 ≤ y` from `x < y`, and `x = y` from `x + 1 = y + 1`.

The sides are read as polynomials, as for polynomial identities above,
and each product of unknowns, such as `k * k`, is an unknown of its
own: `algebra` proves `2 * k + 1 < k * k` from `5 * k ≤ k * k` and
`5 ≤ k`. It does not multiply two givens together, so a nonlinear fact
such as `5 * k ≤ k * k` must be given, with `with` if it is not among
the givens.

At `Int`, the sides may use `-` (subtraction and negation) and negative
constants. At `UInt`, `x ∸ y` is an unknown. If `y ≤ x` follows from
the givens (by `algebra` itself, without the facts about other `∸`
terms), then `algebra` also uses `y + (x ∸ y) = x`, so it proves
`(x ∸ y) + y = x` from `y ≤ x`.

`algebra` is not a complete procedure for the integers: it adds up
multiples of the givens, and does not split into cases or reason about
divisibility. It does not prove `false` from `+2 * x = +1`.

This works at the types that model the concept
`DiscreteOrderedSemiring` (lib/Linear.pf): a `CommSemiring` with a
total order in which `x < y` gives `x + one ≤ y`. `UInt` and `Int`
model it, and inside a proof under
`where { DiscreteOrderedSemiring<T> }`, so does the type `T`. The
proof is checked by the theorems `dlin_prove_le`, `dlin_prove_lt`,
`dlin_prove_eq`, `dlin_disprove`, and `dlin_refute` of lib/Linear.pf:
`algebra` gives each fact `lo ≤ hi` a `UInt` coefficient, and Deduce
checks that the sum of the `lo`s is the sum of the `hi`s plus one, as
polynomials.

**Multiplying given equations by polynomials.** If the goal is an
equation and the linear arithmetic above does not prove it, `algebra`
also multiplies each given equation `l = r` by a polynomial `c` in the
unknowns, of degree up to 2, and adds them up: it proves `a = b` if
`a - b` is the sum of the `c * (l - r)` as polynomials (as fractions,
at `Rat` and `Real`). For example, with `s` for `sqrt(real(+5))`, the
two sides of `golden_sq` below differ by `(s * s - 5) / 4`, a quarter
of the given, and those of `golden_cube` by `(s + 3) / 8` times it.

```{.deduce^#algebra_nonlinear_example}
define golden : Real = (real(+1) + sqrt(real(+5))) / real(+2)
postulate sqrt5_sq: sqrt(real(+5)) * sqrt(real(+5)) = real(+5)

theorem golden_sq: golden * golden = golden + real(+1)
proof
  expand golden
  algebra with sqrt5_sq
end

theorem golden_cube: golden * golden * golden = real(+2) * golden + real(+1)
proof
  expand golden
  algebra with sqrt5_sq
end
```

This works at `UInt`, `Int`, `Rat`, and `Real`. At `UInt` and `Int`
the multipliers must have integer coefficients. It does not use
inequalities here, and it does not multiply givens together. When no multipliers work, `algebra` lists the given
equations and shows the two sides of the goal multiplied out.

The proof is checked: for each given it uses, `algebra` instantiates
the theorem `ring_eq_combine` (or `dlin_eq_combine` at `UInt`) of
lib/Linear.pf, which says that if `l = r` and
`(a + p * r) + n * l = (b + p * l) + n * r` then `a = b`, where `p - n`
is the multiplier. The last premise is an identity, proved by ring
normalization as above.

## All (Universal Quantifier) {#all}

```deduce-grammar
atomic_term ::= "all" type_annotation_list "." term
atomic_term ::= "all" type_annotation_list "where" "{" where_constraints "}" "." term
```

A formula of the form `all x1:T1,...,xn:Tn. P` is true
when `P` is true for all possible choices of `x1`...`xn`.

The second form quantifies over types that model some concepts; see
[Where Clause](#where-clause).

To prove an `all` formula, use `arbitrary` (see entry for
[Arbitrary](#arbitrary)) or `induction` (see entry
for [Induction](#induction)). Induction is only allowed when the `all`
has a single variable, as in `all x:T. P`, and the type `T` must be a
union type.

```{.deduce^#all_example_bool}
theorem all_example_bool: all P:bool. P = true or P = false
proof
  arbitrary P:bool
  switch P {
    case true { . }
    case false { . }
  }
end
```

```{.deduce^#all_example_intro}
theorem all_example_intro: all x:UInt,y:UInt,z:UInt. x + y + z = z + y + x
proof
  arbitrary x:UInt, y:UInt, z:UInt
  equations
    x + y + z = y + x + z by replace uint_add_commute[x,y].
          ... = z + y + x by uint_add_commute[y+x,z]
end
```

A proof of `all x1:T1,...,xn:Tn. P` can be used to prove the
formula `P` where the `x1,...,xn` have been replaced by 
terms of your choice. Use square brackets to enclose your
comma-delimited choices.

```{.deduce^#all_example_elim}
theorem all_example_elim: 1 + 2 + 3 = 3 + 2 + 1
proof
  all_example_intro[1, 2, 3]
end
```

## And (logical conjunction) {#and}

```deduce-grammar
logical_term ::= logical_term "and" sep_term
```

The formula `P and Q` is true when both `P` and `Q` are true.

Example:

```{.deduce^#and_example} 
assert true and true
assert not (true and false)
assert not (false and true)
assert not (false and false)
```

Use comma to combine a proof of `P` and a proof of `Q` into a proof of
`P and Q`.

```{.deduce^#and_example_intro}
define A1 = (1 = 0 + 1)
define B1 = (0 = 0 + 0)

theorem and_example_intro: A1 and B1
proof
  have A1_true: A1 by expand A1.
  have B1_true: B1 by expand B1.
  conclude A1 and B1 by A1_true, B1_true
end
```

A chain `P and Q and R` is one formula with three parts. Parentheses
around an `and` inside an `and` are part of the formula: `(P and Q) and R`
has two parts, `P and Q` and `R`, and Deduce prints it with the
parentheses. The two formulas are equal, and when Deduce
[simplifies](#simplify) a formula it drops such parentheses.

The proofs separated by commas follow the formula as written. For
`(P and Q) and R`, write `pq, r` where `pq` proves `P and Q`. You may
also give one proof for each part without the parentheses, `p, q, r`.
In the other direction, a proof may cover several parts of a chain in
a row: `pq, r` also proves `P and Q and R`.

```{.deduce^#and_example_nested}
theorem and_example_nested: all P:bool, Q:bool, R:bool.
  if P and Q and R then (P and Q) and R
proof
  arbitrary P:bool, Q:bool, R:bool
  assume prem: P and Q and R
  have pq: P and Q by conjunct 0 of prem, conjunct 1 of prem
  have r: R by conjunct 2 of prem
  conclude (P and Q) and R by pq, r
end
```

A proof of `P and Q` can be used implicitly to prove `P` and to prove `Q`.

```{.deduce^#and_example_elim}
theorem and_example_elim: all P:bool, Q:bool. if P and Q then Q and P
proof
  arbitrary P:bool, Q:bool
  assume prem: P and Q
  have p: P         by prem   // P and Q  used to prove  P
  have q: Q         by prem   // P and Q  used to prove  Q
  conclude Q and P  by p, q
end
```


## Apply-To Proof (Modus Ponens) {#apply-to}

```deduce-grammar
conclusion ::= "apply" proof "to" proof
```

The proof `(apply X to Y)` proves formula `Q`
so long as 
* `X` proves `(if P then Q)`,
* `Y` proves `P`.

Example:

```{.deduce^#apply_to_example}
theorem apply_to_example: all P:bool, Q:bool, R:bool.
  if (if P then Q) and (if Q then R) and P
  then R
proof
  arbitrary P:bool, Q:bool, R:bool
  assume prem: (if P then Q) and (if Q then R) and P
  have pq: if P then Q  by prem
  have p: P             by prem
  have q: Q             by apply pq to p
  have qr: if Q then R  by prem
  conclude R            by apply qr to q
end
```

## Arbitrary (Forall Introduction) {#arbitrary}

```deduce-grammar
proof_stmt ::= "arbitrary" type_annotation_list
proof_stmt ::= "arbitrary" type_annotation_list "where" "{" where_constraints "}"
```

Use `arbitrary` to prove an `all` formula. A proof of the form

```
arbitrary x1:T1, ..., xn:Tn
X
```

is a proof of `all x1:T1, ..., xn:Tn. P` so long as
* `X` is a proof of `P`.
The variables `x1`, ..., `xn` may appear in the formula `P` and the proof `X`.

The second form proves an `all` formula with a where clause; see
[Where Clause](#where-clause).

Example:

```{.deduce^#arbitrary_example}
theorem arbitrary_example: all x:UInt,y:UInt. if x = y then y = x
proof
  arbitrary x:UInt,y:UInt
  conclude if x = y then y = x by {
    assume: x = y
    symmetric (recall x = y)
  }
end
```

## Assert (Statement) {#assert}

```deduce-grammar
statement ::= "assert" term
```

The `assert` statement evaluates a term and reports an error if the
result is `false`. For example, the following `assert` does nothing
because the term evaluates to `true`.

```{.deduce^#assert_example}
assert (if true then 7 else 5+6) = 7
```

`assert` is for checking concrete computations on data built from
constructors, such as Booleans, numbers, lists, and other unions. Both
sides of an equation must evaluate to such data. Otherwise (for a
function, a value containing one such as a `Set`, or a use of a
`postulate fun`) `assert` tries the auto rules, as the
[`evaluate`](#evaluate) proof does, and reports an error if they don't
reduce the term to `true` or `false`. The auto rules of `Set.pf` decide
facts about [sets that list their elements](#set-term):

```{.deduce^#assert_set_example}
assert {1, 2, 3, 4, 5} - {0, 2, 4} = {5, 3, 1}
assert {2, 4} ⊆ {0, 2, 4}
```

To establish other facts, prove a theorem.


## Associative (Statement) {#associative}

```deduce-grammar
statement ::= "associative" identifier type_params_opt "in" type
```

The `associative` statement tells Deduce that a binary operator is
associative at a type, so that Deduce ignores how uses of the operator
are grouped: from then on, `join(join(a, b), c)` and
`join(a, join(b, c))` are the same term.

A theorem that proves associativity, in the form
`all x:T, y:T, z:T. op(op(x, y), z) = op(x, op(y, z))`, must already
be in scope. Otherwise Deduce reports `Could not find a proof of` that
formula.

```{.deduce^#associative_example}
union Path {
  stay
  step(UInt, Path)
}

recursive join(Path, Path) -> Path {
  join(stay, q) = q
  join(step(n, p), q) = step(n, join(p, q))
}

theorem join_assoc: all p:Path, q:Path, r:Path.
  join(join(p, q), r) = join(p, join(q, r))
proof
  induction Path
  case stay { arbitrary q:Path, r:Path  expand join. }
  case step(n, p') assume IH {
    arbitrary q:Path, r:Path
    expand join
    replace IH.
  }
end

associative join in Path

theorem join_regroup: all a:Path, b:Path, c:Path, d:Path.
  join(join(a, b), join(c, d)) = join(a, join(join(b, c), d))
proof
  .
end
```

For a generic operator, give the type parameters after the operator,
as in `associative operator++ <T> in List<T>`. The standard library
declares `+` and `*` associative on `UInt`, `Int`, `Rat`, and `Real`,
as well as `++` on `List<T>`, `∪` on `Set<T>`, and `⨄` on
`MultiSet<T>`. So, for example, `(xs ++ ys) ++ zs` and
`xs ++ (ys ++ zs)` are the same term.


## Assume {#assume}

```deduce-grammar
proof_stmt ::= "assume" identifier
proof_stmt ::= "assume" identifier ":" term
proof_stmt ::= "assume" ":" term
proof_stmt ::= "suppose" identifier
proof_stmt ::= "suppose" identifier ":" term
proof_stmt ::= "suppose" ":" term
```

A proof of the form

```
assume label: P
X
```

is a proof of the formula `if P then Q`
so long as
* `X` is a proof of `Q`.
The proof `X` may use the given `label` as a proof of `P`
and it may also refer to the proof of `P` by writing `recall P`.

```{.deduce^#assume_example}
theorem assume_example: all x:UInt,y:UInt. if (x = y) then (1 + x = 1 + y)
proof
  arbitrary x:UInt,y:UInt
  assume prem: x = y
  conclude 1 + x = 1 + y  by replace prem.
end
```

## Assumption and Assumption List {#assumption}

```deduce-grammar
assumption_list ::= ε
assumption_list ::= identifier
assumption_list ::= identifier ":" term
assumption_list ::= ":" term
assumption_list ::= identifier "," assumption_list
assumption_list ::= identifier ":" term "," assumption_list
assumption_list ::= ":" term "," assumption_list
```

See the entry for [Assume](#assume) to see how assumptions are used.

## At Symbol `@` {#at-symbol}

See the entry for [Instantiation](#instantiation-term).

## Auto `auto` (Automatic Reduction) {#auto}

```deduce-grammar
statement ::= "auto" atomic_proof (identifier identifier)?
```

To tell Deduce to automatically apply an equation, left to right, use
the `auto` statement with the name of the theorem. For example, in
`UInt.pf` we prove that zero multiplied by anything is zero and follow
this `theorem` with an `auto` statement to register it for automatic
reduction.

```
theorem uint_zero_mult: all n:UInt. 0 * n = 0
proof
  ...
end

auto uint_zero_mult
```

From here on, anytime Deduce sees a term containing a `0` multiplied by
something, Deduce replaces it with `0`.

An `auto` theorem may also have premises:

```
theorem reduce_when_small: all x:UInt. if x < 5 then f(x) = 0
```

Deduce uses such a conditional equation only when each premise, after
substituting the matched terms, reduces to `true` using the unconditional
`auto` rules already in scope. Conditional `auto` rules are not used
while checking those premises.

An `auto` statement may end with the words `on literals`. Deduce then
uses the equation only when each of the theorem's variables, other than
its type parameters, matches a literal. For example,
`Int.pf` proves that adding two nonnegative integers adds their
magnitudes, and uses the equation only to compute with literals:

```
theorem lit_add_pos_pos: all x:UInt, y:UInt.
  pos(x) + pos(y) = pos(x + y)

auto lit_add_pos_pos on literals
```

So `+2 + +3` reduces to `+5`, but `pos(x) + +2` stays as it is.

A literal is a number such as `2`, `true` or `false`, or a
constructor applied to literals, such as `+2` (`pos(2)`), `-3`
(`negsuc(2)`) or `[1, 2]`. A call to an opaque function, or a constant
declared with `postulate`, is not a literal, though it contains no
variables: like a variable, it stands for a value that Deduce cannot see.

Some care is needed when selecting equations for use with `auto`.  For
example, we do **not** register the `uint_mult_commute` theorem with
`auto` because that would cause Deduce to go into an infinite loop:
it would rewrite `x * y` to `y * x` and then back to `x * y`, forever.

```
theorem uint_mult_commute: all m:UInt, n:UInt.
  m * n = n * m
```

If an `auto` rule (or a group of them) rewrites a term back to itself
like this, Deduce stops with an error that names the rules and shows
the terms in the loop.

## Biconditional (if and only if) {#biconditional}

```deduce-grammar
iff_term ::= iff_term "⇔" logical_term
iff_term ::= iff_term "<=>" logical_term
iff_term ::= iff_term "iff" logical_term
```

The biconditional formula `P ⇔ Q` is syntactic sugar for
`(if P then Q) and (if Q then P)`.

## Big-O (Asymptotic Notation) {#big-o}

```deduce-grammar
comparison_term ::= comparison_term "≲" additive_term
comparison_term ::= comparison_term "≈" additive_term
```

`BigO.pf` defines asymptotic notation for cost functions, that is,
functions of type `fn UInt -> UInt`.

| Notation | ASCII | Means |
|----------|-------|-------|
| `f ≲ g` | `f <~ g` | `some n0:UInt, c:UInt. all n:UInt. if n0 ≤ n then f(n) ≤ c * g(n)` (that is, `f` is in O(`g`)) |
| `f ≈ g` | `f ~~ g` | `f ≲ g and g ≲ f` |
| `f + g`, `f * g` | | the pointwise sum and product |
| `k * g` | | `g` scaled by the constant `k:UInt` |
| `log(f)` | | the pointwise logarithm |

The common classes are named `O_1`, `O_log`, `O_sqrt`, `O_n`,
`O_n_log_n`, `O_n_sqrt_n`, `O_n2`, `O_n3`, and `O_2pow_n`. Cost
functions take values in `UInt`, so `O_sqrt` uses the integer square
root `sqrt(n)` and `O_log` the integer logarithm `log(n)` (see
[Unsigned Integer](#unsigned-integer)). Logarithms to different bases
are equivalent (`bigo_log_base_change`): if `2 ≤ a` and `2 ≤ b` then
`(fun n:UInt { log(a, n) }) ≈ (fun n:UInt { log(b, n) })`.

To prove `f ≲ g`, expand `≲` and choose the threshold and the constant.
A textbook that writes the threshold as `n > N` states the same thing
(`bigo_iff_strict_threshold`): `f ≲ g` if and only if
`some N:UInt, c:UInt. all n:UInt. if N < n then f(n) ≤ c * g(n)`.

```{.deduce^#bigo_example}
theorem double_le_n: (fun n:UInt { 2 * n }) ≲ (fun n:UInt { n })
proof
  expand operator ≲
  choose 0, 2
  arbitrary n:UInt
  assume _
  uint_less_equal_refl
end
```

## Bool (Type) {#bool}

```deduce-grammar
type ::= "bool"
```

The type `bool` classifies the values `true` and `false`.
A *formula* is a term of type `bool`.

## Braces (Proof) {#braces}

```deduce-grammar
atomic_proof ::= "{" proof "}"
```

A proof may be surrounded in curly braces.

## Call (Term) {#call}

```deduce-grammar
atomic_term ::= atomic_term "(" term_list ")"
```

A term of the form `t0(t1, ..., tn)` calls the function indicated by
term `t0` on the arguments `t1`,...,`tn`. The `(` must be on the line
where `t0` ends: a `(` at the start of a line starts something new, so a
proof `(., .)` on the line after `choose 0, 0` is not the call `0(., .)`.

```{.deduce^#call_example}
assert length(list_example) = 3
```

## Cases (Disjunction Elimination) {#cases}

```deduce-grammar
conclusion ::= "cases" proof case_list
case_list ::= ε
case_list ::= case case_list
case ::= "case" identifier "{" proof_or_hole "}"
case ::= "case" identifier ":" term "{" proof_or_hole "}"
case ::= "case" ":" term "{" proof_or_hole "}"
```

In Deduce, you can use an `or` fact by doing case analysis with the
`cases` statement. There is one `case` for each alternative of the
`or`, in the same order.

In the following example, we prove that `x ≤ y or y < x`
from the trichotomy law: `x < y or x = y or y < x`.

```
have tri: x < y or x = y or y < x by uint_trichotomy[x][y]
cases tri
case x_l_y: x < y {
  have x_le_y: x ≤ y by apply uint_less_implies_less_equal[x][y] to x_l_y
  conclude x ≤ y or y < x by x_le_y
}
case x_eq_y: x = y {
  have x_le_y: x ≤ y by
      suffices y ≤ y  by replace x_eq_y.
      uint_less_equal_refl[y]
  conclude x ≤ y or y < x by x_le_y
}
case y_l_x: y < x {
  conclude x ≤ y or y < x by y_l_x
}
```

The alternatives are the parts of the `or` as it is written. With
`h: P or (Q or R)`, the statement `cases h` takes two cases, one for
`P` and one for `Q or R`. It also takes three cases, for `P`, `Q`, and
`R`: if the number of cases does not fit the formula as written,
Deduce drops the parentheses around the nested `or`.

A case that states its formula may cover several alternatives in a
row: its formula is then the `or` of those alternatives. A case
without a formula covers exactly one alternative.

```{.deduce^#cases_group_example}
theorem cases_group_example: all P:bool, Q:bool, R:bool.
  if P or Q or R then (R or Q) or P
proof
  arbitrary P:bool, Q:bool, R:bool
  assume h: P or Q or R
  cases h
  case p { p }
  case qr: Q or R {
    cases qr
    case q { q }
    case r { r }
  }
end
```

The formula of a case is compared with the alternatives up to
[simplification](#simplify), and the case assumes the formula as you
wrote it. If the cases do not cover the alternatives, in order, or
if there are more cases than alternatives, Deduce reports an error
that lists the alternatives.

If the fact is not an `or` as written, `cases` simplifies it at the
top only, until an `or` appears, so the alternatives stay as written.
For example, with `h: a ∈ (A - E) ∪ D` the alternatives are
`a ∈ A - E` and `a ∈ D`.

```{.deduce^#cases_union_example}
theorem cases_union_example: all A:Set<UInt>, E:Set<UInt>, D:Set<UInt>, a:UInt.
  if a ∈ (A - E) ∪ D then a ∈ A or a ∈ D
proof
  arbitrary A:Set<UInt>, E:Set<UInt>, D:Set<UInt>, a:UInt
  assume h: a ∈ (A - E) ∪ D
  cases h
  case aAE: a ∈ A - E {
    conclude a ∈ A or a ∈ D by conjunct 0 of aAE
  }
  case aD: a ∈ D { aD }
end
```


## Character (Term) {#character-term}

```deduce-grammar
atomic_term ::= CHAR
```

A character literal is one character between single quotes, as in
`'a'`. Deduce treats it as syntactic sugar for `char(n)`, where `n` is
the character's Unicode code point, so `'a'` is `char(97)`. The escapes
are `'\\'` (backslash), `'\''` (single quote), `'\"'` (double quote),
`'\n'` (newline), and `'\t'` (tab).

Deduce prints `char(97)` back as `'a'`. A `char(n)` whose `n` is not
the code point of a printable character prints as `char(n)`.

```{.deduce^#character_term_example}
assert 'a' = char(97)
assert 'a' < 'k'

theorem character_term_example: 'a' < 'k' and not ('k' ≤ 'a')
proof
  .
end
```

An [identifier](#identifier) may contain `'` but not start with it, so
`x'` is an identifier and `f(x', 'a')` applies `f` to the variable `x'`
and the character `'a'`.

## Character (Type) {#character-type}

The `Char` type represents a character by its Unicode code point and
is defined in `String.pf` as follows.

```
union Char {
  char(UInt)
}
```

`char_code(c)` is the code point of `c`. Characters are ordered by code
point with `<`, `≤`, `>`, and `≥`, which puts the lowercase letters in
alphabetical order, and likewise the uppercase letters and the digits.
Auto rules compute these comparisons on [character
literals](#character-term). `is_digit(c)` says whether `c` is one of
`'0'` through `'9'`, and `digit_value(c)` is the number that a digit
stands for.

```{.deduce^#character_type_example}
assert char_code('A') = 65
assert is_digit('7') and digit_value('7') = 7
assert not is_digit('x')
```


## Choose (Proof) {#choose}

```deduce-grammar
proof_stmt ::= "choose" term_list
```

A proof of the form

```
choose e1,...,en
X
```

is a proof of the formula `some x1,...xn. P`
if `X` is a proof of formula `P` where the `x`'s replaced by the `e`'s.

Example:

```{.deduce^#choose_example}
theorem choose_example: some x:UInt. 6 = 2 * x
proof
  choose 3
  conclude 6 = 2 * 3   by .
end
```

Because `choose` is a keyword, it cannot be the name of a function. The
binomial coefficient "n choose k" is `binomial(n, k)` in `Counting.pf`.

## Comma (Logical And Introduction) {#comma}

```deduce-grammar
proof ::= conclusion "," proof
```

See the entry for [And](#and).

## Concept (Statement) {#concept}

```deduce-grammar
statement ::= visibility "concept" IDENT "<" identifier_list ">" "{" concept_member_list "}"
concept_member_list ::= ε
concept_member_list ::= concept_member concept_member_list
concept_member ::= "refines" concept_ref
concept_member ::= "require" concept_ref
concept_member ::= "type" IDENT
concept_member ::= "fun" identifier ":" type
concept_member ::= "theorem" IDENT ":" term
concept_member ::= type "=" type
concept_ref ::= IDENT "<" type_list ">"
```

A concept describes an interface that types can satisfy: some
operations (`fun`), the theorems they must obey (`theorem`), and
other concepts it includes (`refines`). A type satisfies a concept
when there is a [model](#model-statement) of the concept at that type.
Theorems can then be proved once for every type that satisfies a
concept, using a [where clause](#where-clause).

```
concept Monoid<T> {
  fun operator+ : fn (T, T) -> T
  fun zero : T
  theorem add_zero: all x:T. x + zero = x
  theorem zero_add: all x:T. zero + x = x
}

concept CommMonoid<T> {
  refines Monoid<T>
  theorem add_commute: all x:T, y:T. x + y = y + x
}
```

The theorems of a concept may use the operations of the concepts it
refines, as `add_commute` uses `+`.

`require C<τ>` means the same as `refines C<τ>`. It reads better for a
requirement on a type other than the concept's own parameter, as in
`require Semi<Pair<T, T>>`.

A `type Elem` member declares an associated type. Inside the concept it
is used like a type parameter; each model defines it, and outside the
concept it is written `@C<τ>.Elem`, which stands for the type that the
model of `C<τ>` in scope gives it:

```
concept Container<C> {
  type Elem
  fun get : fn C -> Elem
}

model Container<Pair<bool, bool>> {
  type Elem = bool
  fun get = fun p:Pair<bool,bool> { first(p) }
}

define t : @Container<Pair<bool, bool>>.Elem = true
```

An `opaque` model still exports its associated types.

In the scope of a where clause, an associated type is a type variable
of its own: in

```
theorem get_put_twice: all C:type where { Container<C> }.
  all x:@Container<C>.Elem. get(put(get(put(x)))) = x
```

`@Container<C>.Elem` is a type that nothing more is known about, and
using the theorem at `Pair<bool, bool>` makes it `bool`. A
[same-type constraint](#where-clause) can say more. The same holds in
the where clause of a function or a parameterized model; at a call, the
models determine the associated types:

```
fun elem<C> where { Container<C> } (c:C) { get(c) }

define b : bool = elem(pair(true, false))   // Elem of Container<Pair<bool,bool>>
```

A concept that refines one with associated types can use them
directly: inside `concept Seq<C> { refines Container<C> ... }`, `Elem`
is `@Container<C>.Elem`, and so is `@Seq<C>.Elem` outside it.

A concept can require a concept of one of its associated types:

```
concept Bag<C> {
  type Elem
  require Eq<Elem>
  fun pick : fn C -> Elem
}
```

A model of `Bag<τ>` with `type Elem = σ` needs a model of `Eq<σ>`, and
a where clause `where { Bag<C> }` also assumes `Eq<@Bag<C>.Elem>`. A
where clause's own constraints can mention its instances' associated
types too, as in `where { Iter<I>, Less<@Iter<I>.Elem> }`.

A member `σ = τ` is a same-type requirement: inside the concept the two
types are one, a where clause on the concept assumes it, and each model
must satisfy it.

```
concept VertexList<G> {
  refines Graph<G>
  type VIter
  require Iter<VIter>
  @Iter<VIter>.Elem = Vertex
  fun vertices : fn G -> VIter
  theorem first_vertex: all g:G. deref(vertices(g)) = some_vertex(g)
}
```

`deref(vertices(g))` is an `@Iter<VIter>.Elem` and `some_vertex(g)` a
`Vertex` (of `Graph<G>`), so without the requirement `first_vertex`
would not type check. A model of `VertexList<bool>` whose `VIter` has
`Elem = bool` needs the model of `Graph<bool>` to have `Vertex = bool`.

Concepts, models, and where clauses follow System F<sup>G</sup>
(Siek and Lumsdaine, *Essential Language Support for Generic
Programming*, PLDI 2005), with theorems as concept members.

## Conclude (Proof) {#conclude}

```deduce-grammar
conclusion ::= "conclude" term reason
```

This proof statement is useful when you wish to emphasize the end of a
proof by stating the formula that is being proved.

A proof of the form

```
conclude P by X
```

is a proof of formula `P` so long as
* `X` is a proof of `P`.

Example:

```{.deduce^#conclude_example}
theorem conclude_example: 1 + 1 = 2
proof
  conclude 1 + 1 = 2 by evaluate
end
```

## Conclusion (Proof) {#conclusion}

The last statement in a proof (the `conclusion` symbol in the grammar)
must be one of the following:

* [Algebra](#algebra)
* [Cases](#cases)
* [Comma (Logical-And Introduction)](#comma)
* [Conclude](#conclude)
* [Conjunct](#conjunct)
* [Contradict](#contradict)
* [Expand-In](#expand-in)
* [Equations](#equations)
* [Evaluate](#evaluate)
* [Evaluate-In](#evaluate-in)
* [Help](#help)
* [Identifier](#identifier)
* [Induction](#induction)
* [Instantiation](#instantiation-proof)
* [Period](#period)
* [Question Mark](#question-mark)
* [Recall](#recall)
* [Sorry](#sorry)
* [Switch](#switch-proof)
* [Symmetric](#symmetric)
* [Transitive](#transitive)

## Conjunct {#conjunct}

```deduce-grammar
conclusion ::= "conjunct" number "of" conclusion
```

A proof of the form

```
conjunct n of X
```

is a proof of `Pn` so long as
* `X` is a proof of `P0 and ... and Pk` and
* 0 ≤ n ≤ k.

The parts are counted in the formula as written: with
`h: P and (Q and R)`, the proof `conjunct 1 of h` proves `Q and R`.
A number past the written parts counts the parts without the
parentheses (`P`, `Q`, `R`), so `conjunct 2 of h` proves `R`.
If `X` does not prove an `and` as written, `conjunct` simplifies the
formula at the top only, until an `and` appears.

`X` does not extend past a comma: `conjunct 0 of h, r` is
`(conjunct 0 of h), r`.

Example:

```{.deduce^#conjunct_example}
theorem conjunct_example: all P:bool, Q:bool. if P and Q then Q and P
proof
  arbitrary P:bool, Q:bool
  assume prem: P and Q
  have p: P         by conjunct 0 of prem
  have q: Q         by conjunct 1 of prem
  conclude Q and P  by p, q
end
```

## Contradict (Proof) {#contradict}

```deduce-grammar
conclusion ::= "contradict" proof
```

* The `contradict` proof expects a proof of a contradiction, such as `P and not P`.
* The result of `contradict` is a proof of `false`.

```{.deduce^#contradict_example}
theorem contradict_example: all P:bool, Q:bool. if P and not P then Q
proof
  arbitrary P:bool, Q:bool
  assume prem
  have p: P by prem
  have np: not P by prem
  conclude Q by contradict p, np
end
```


## Contradiction {#contradiction}

During a proof, one sometimes encounters assumptions that contradict
each other. In these situations, you can prove `false` and from that,
anything else (the Principle of Explosion). Here are two ways to prove
`false` from contradictions.

(1) If you have a proof of an equality with different constructors
on the left and right-hand side, such as

```
have X: empty = node(3, empty) by ...
```

or

```
have X: 0 = 1 by ...
```

then you can implicitly use `X` to prove `false`:

```
conclude false by X
```

(2) If you have a proof of `P` and a proof of `not P`,
then you can prove `false` using [`contradict`](#contradict).

```
have X: P by ...
have Y: not P by ...
conclude false by contradict Y, X
```

```{.deduce^#contradiction_example}
theorem contra_example: if length([1,2]) = length([1]) then length([1,2]) = length([2])
proof
  assume len_12_1: length([1,2]) = length([1])
  have: false by expand 3* length in len_12_1
  conclude length([1,2]) = length([2]) by recall false
end
```

## Decreasing (Statement) {#decreasing}

```deduce-grammar
statement ::= "decreasing" type "by" atomic_proof
```

A `recursive` function over a [view](#view) calls itself on the fields
of `into(x)` that have the view's source type. The statement
`decreasing V by thm` names the theorem that shows such recursion over
view `V` terminates. For a view with source `S`, the theorem must be

```
all P:fn S -> bool.
  if (all x:S. if (all ys. if into(x) = C(ys) then P(y)) and ... then P(x))
  then all x:S. P(x)
```

with one `all ys` case for each field `y` of type `S` of each
constructor `C` of the view's target. With P(x) = "the function
terminates on x", the theorem shows that the function terminates on
every x. If a view has no `decreasing` statement, Deduce rejects a
`recursive` function over it, and the error message shows the theorem
to prove.

For example, the UInt library proves the following and declares
`decreasing UInt by uint_view_induction`, which allows the definition
of `double` below.

```
lemma uint_view_induction: all P:fn UInt -> bool.
  if (all x:UInt. if (all p:UInt. if uint_view(x) = suc(p) then P(p))
                  then P(x))
  then all n:UInt. P(n)
```

```{.deduce^#decreasing_example}
recursive double(UInt) -> UInt {
  double(zero) = 0
  double(suc(n)) = 2 + double(n)
}

assert double(3) = 6
```

See [View](#view) for a complete example that declares a view and its
`decreasing` theorem.

## Define (Statement) {#define-statement}

```deduce-grammar
definition ::= visibility "define" identifier "=" term
definition ::= visibility "define" identifier ":" type "=" term
```

The `define` feature of Deduce associates a name with a value.  For
example, the following definitions associate the name `five` with the
natural number `5`, and the name `six` with the natural number `6`.

```{.deduce^#define_example}
define five = 2 + 3
define six : UInt = 1 + five
```

Optionally, the type can be specified after the name, following a
colon.  In the above, `six` holds an unsigned integer, so its type is `UInt`.

## Define (Term) {#define-term}

```deduce-grammar
atomic_term ::= "define" identifier "=" term ";" term
```

This associates a name with a term for use in the term after the semicolon.

```{.deduce^#define_term_example}
assert 5 = (define x = 3; 2 + x)
```

## Define (Proof) {#define-proof}

```deduce-grammar
proof_stmt ::= "define" identifier "=" term
```

This associates a name with a term for use in the following proof.
(Note: there is no semicolon after the term when using `define` in a proof.)

```{.deduce^#define_proof_example}
theorem define_proof_example: all x:UInt. 2 * (x + x + x) = (x + x + x) + (x + x + x)
proof
  arbitrary x:UInt
  define y = x + x + x
  show 2 * y = y + y
  uint_two_mult
end
```

The `define` replaces the term with the name in the goal and in the
givens, as above, where the goal becomes `2 * y = y + y`. After the
`define`, write the name instead of the term. Deduce does not unfold
the name automatically, so a formula that spells out `x + x + x`
does not match one that says `y`. To unfold the name, use `expand y`
on the goal, or `expand y in` a given. To fold the term into the
name, prove the equation `have y_def: y = x + x + x by expand y.` and
use `replace symmetric y_def` on the goal, or `replace symmetric y_def
in` a given.

## Expand (Proof) {#expand}

```deduce-grammar
proof_stmt ::= "expand" identifier_list_bar
```

In the current goal formula, expand the occurrences of the specified
names with their definitions. If a definition is recursive, only one
expansion is performed per time the definition's name is mentioned in
the list. If one of the specified names does not appear in the goal
formula, Deduce signals an error.

```{.deduce^#expand_example}
theorem length_list2: length([0,1]) = 2
proof
  expand length
  show 1 + length([1]) = 2
  expand 2*length
  show 1 + (1 + 0) = 2
  .
end
```

`expand` does only the step you ask for. It unfolds the definitions in
the goal as written and leaves the result as written, without
[simplifying](#simplify) it: no [auto](#auto) rule is applied and no
arithmetic is done. So the steps that a definition calls for can be
written out, even when Deduce could have skipped them. In the next
example the goal after `expand` is `all x:UInt. if x ∈ A then x ∈ A`.
A period would prove it, because a period simplifies the goal (here
to `true`), but so do the three explicit steps.

```{.deduce^#expand_as_written_example}
theorem expand_as_written_example: all A:Set<UInt>. A ⊆ A
proof
  arbitrary A:Set<UInt>
  expand operator ⊆
  show all x:UInt. if x ∈ A then x ∈ A
  arbitrary x:UInt
  assume x_in_A
  x_in_A
end
```

Unfolding performs the call: a `switch` in the definition whose
subject is a constructor is taken, and so is an `if` whose condition
simplifies to `true` or `false`. A call that cannot take a step, such
as `length(xs)` where `xs` is a variable, stays as it is. If a name has no place to unfold in the
goal as written, Deduce reports an error. The error shows what the
goal simplifies to, and says so if the name can be unfolded there: in
that case write [`simplify`](#simplify) before the `expand`. There is
no simplification between the names of one `expand a | b` either.

## Expand-In (Proof) {#expand-in}

```deduce-grammar
conclusion ::= "expand" identifier_list_bar "in" proof
```

In the formula of the given proof, expand the occurrences of the
specified names with their definitions, resulting in the formula that
is proved by this `expand`-`in` statement.  If a definition is
recursive, only one expansion is performed per time the definition's
name is mentioned in the list. If one of the specified names does not
appear in the formula, Deduce signals an error.

In the example below, we write `expand length in A` to
transform the formula
```
length(node(x, ls')) = 0
```
to
```
1 + length(ls') = 0
```

```{.deduce^#expand_in_example}
theorem expand_in_example: all ls:List<UInt>. if length(ls) = 0 then ls = []
proof
  arbitrary ls:List<UInt>
  switch ls {
    case [] {
      .
    }
    case node(x, ls') {
      assume A: length(node(x, ls')) = 0
      have B: 1 + length(ls') = 0  by expand length in A
      conclude false by B
    }
  }
end
```

## Export (Statement) {#export}

```deduce-grammar
statement ::= "export" IDENT
```

The statement `export f` passes the imported name `f` on to every file
that imports the current one. Use it to re-export a few names from a
private import; to re-export everything from a module, use a `public`
import instead (see [Import](#import)). A `private` name, or a name from
a private module, cannot be exported.

For example, suppose `Shapes.pf` defines `triangle_sides`, and
`Reexport.pf` is

```
import Shapes

export triangle_sides
```

Then a file that imports `Reexport` can use `triangle_sides`. Without
the `export`, it would get the error `undefined variable:
triangle_sides`.

## Equal {#equal}

```deduce-grammar
equality_term ::= equality_term "=" comparison_term
```

The formula `a = b` is true when the left-hand side and right-hand are
the same. The two sides must have the same type, except that numbers of
two types may be compared: the narrower side is converted to the wider
type (see [Mixing Numbers](#numbers-mix)), so with `x : Rat` and
`n : UInt`, `x = 0` means `x = rat(0)` and `x = n` means `x = rat(n)`.

```{.deduce^#equal_mixed_example}
assert 1/2 + 1/2 = 1
assert 4/2 = 2
```

(In Deduce, there is no distinction between identity and deep equality
as there is in Java because there is no concept of identity in
Deduce.)

## Equations {#equations}

```deduce-grammar
conclusion ::= "equations" equation equation_list
```

```deduce-grammar
equation ::= equation_side "=" equation_side reason
half_equation ::= "..." "=" equation_side reason
equation_list ::= half_equation
equation_list ::= half_equation equation_list
equation_list ::= "$" equation equation_list
```

Combining a sequence of equations using `transitive` is quite common,
so Deduce provides `equations` to streamline this process.  After the
first equation, the left-hand side of each equation is written as
`...` because it is just a repetition of the right-hand side of the
previous equation.

Each `equation_side` may use the logical connectives `and`, `or`, and
`iff` without parentheses (for example, `P or Q = Q or P`); the `=`
that separates the two sides of a step still binds the whole step
together, even though the `=` operator normally binds more tightly than
those connectives.

When using `replace` or `expand` for one of the reasoning steps in
`equations`, the transformation is, by default, applied to the
left-hand side of the equation (and not the right-hand side). However,
if you would like to apply a transformation to the right-hand side,
use hash marks (`#`) around the region of the right-hand side that you
want to change.

Example:

```{.deduce^#equations_example}
theorem equations_example: all x:UInt, y:UInt, z:UInt.
  x + y + z = z + y + x
proof
  arbitrary x:UInt, y:UInt, z:UInt
  equations
    x + y + z = x + z + y      by replace uint_add_commute[y].
          ... = #z + x# + y    by replace uint_add_commute.
          ... = z + y + x      by replace uint_add_commute[x].
end
```

In the following example, the hash marks tell Deduce to `expand` the
definition of `length` in the right-hand side of the second equation.

```{.deduce^#equations_expand_example}
theorem equations_expand_example: all x:UInt, y:UInt, xs:List<UInt>.
  length(node(x, xs)) = length(node(y, xs))
proof
  arbitrary x:UInt, y:UInt, xs:List<UInt>
  equations
    length(node(x,xs)) = 1 + length(xs)         by expand length.
                   ... = # length(node(y,xs)) # by expand length.
end
```


## Evaluate (Proof) {#evaluate}

```deduce-grammar
conclusion ::= "evaluate"
```

The `evaluate` proof method simplifies the goal formula by expanding
all definitions (except for opaque ones). It succeeds if the formula is
simplified to `true`.

## Evaluate-In (Proof) {#evaluate-in}

```deduce-grammar
conclusion ::= "evaluate" "in" proof
```

The `evaluate`-`in` proof method simplifies the formula of the given
proof by expanding all definitions (except for opaque ones), producing
a proof of the simplified formula.

## Extensionality {#extensionality}

```deduce-grammar
proof_stmt ::= "extensionality"
```

To prove that two functions are equal, it is sufficient to prove that
they always produce equal outputs given equal inputs.

```{.deduce^#extensionality_example}
define inc = fun x:UInt { x + 1 }
define add_one = fun x:UInt { 1 + x }

theorem extensionality_example: inc = add_one
proof
  extensionality
  arbitrary x:UInt
  show inc(x) = add_one(x)
  expand inc | add_one
  uint_add_commute
end
```


## False {#false}

```deduce-grammar
atomic_term ::= "false"
```

One can prove `false` when there are assumptions that contradict
each other, such as `x = 0` and `x = 1`, or `not P` and `P`.

A proof of `false` can be used to prove anything else!
(This is known as the Principle of Explosion.)

See the entry for [Contradiction](#contradiction) for an example
of both proving `false` and using `false` to prove something else.


## Formula {#formula}

A formula is any term of type `bool`.

```
formula ::= term
```

## Function (Term) {#function-term}

```deduce-grammar
atomic_term ::= "fun" type_params_opt ne_variable_list "{" term "}"
atomic_term ::= "λ" type_params_opt ne_variable_list "{" term "}"
```

Functions are created with a `fun` expression.  Their syntax starts with
`fun`, followed by parameter names and their types, then the body of the
function enclosed in braces.  For example, the following defines a
function for computing the area of a rectangle.

```{.deduce^#function_term_example}
define area = fun h:UInt, w:UInt { h * w }
```

To call a function, apply it to the appropriate number and type of
arguments.

```{.deduce^#print_area}
print area(3, 4)
```

The output is `12`.

To add type parameters to a function (to make it generic), see
[Generic Function](#generic-function).

## Function (Statement) {#function-statement}

```deduce-grammar
statement ::= visibility "fun" identifier type_params_opt "(" variable_list ")" "{" term "}"
statement ::= visibility "fun" identifier "<" identifier_list ">" "where" "{" where_constraints "}" "(" variable_list ")" "{" term "}"
```

The `fun` statement is for defining a function (non-recursive).
The function statement begins with its [visibility](#visibility),
then the `fun` keyword, followed by 
the type parameters enclosed in `<` and `>` (if generic),
then the parameter list enclosed in `(` and `)`, and finally
the body of the function enclosed in `{` and `}`.
A generic function may have a [where clause](#where-clause) after its
type parameters.

```{.deduce^#fun_interchange_example}
fun interchange(p : Pair<UInt,UInt>) {
  pair(second(p), first(p))
}

assert interchange(pair(1,2)) = pair(2,1)
```

## Function Type {#function-type}

```deduce-grammar
type ::= "fn" type_params_opt type_list "->" type
type ::= "fn" type_params_opt "(" type "," type_list ")" "->" type
type ::= "fn" "<" identifier_list ">" "where" "{" where_constraints "}" type_list "->" type
type ::= "fn" "<" identifier_list ">" "where" "{" where_constraints "}" "(" type "," type_list ")" "->" type
```

A function type classifies a function. This includes both recursive
functions (`recursive`) and non-recursive functions (`fun` or `λ`).
If the function is generic, its function type includes type parameters
enclosed in `<` and `>`, and the [where clause](#where-clause) of the
function, if it has one, as in `fn <T> where { Monoid<T> } List<T> -> T`.

Multi-argument parameter lists may be written bare (`fn A, B -> C`) or
wrapped in parentheses (`fn (A, B) -> C`); both forms are equivalent.
The parenthesized spelling matches the parameter syntax used in
function declarations such as `recursive partition<T>(List<T>, fn (T)->bool) -> ...`.
A single-argument paren type (`fn (A) -> B`) was already accepted via
the existing parenthesized atomic type and continues to mean a unary
function from `A` to `B`.

## Generic (Formula) {#generic-formula}

```deduce-grammar
atomic_term ::= "<" identifier_list ">" term
```

This parametrizes a formula by a list of type parameters.  For
example, the following formula states that if the length of a list is
0, then the list must be empty. The type parameter `<T>` means that
this formula applies to lists with any element type.

```
<T> all xs:List<T>. if length(xs) = 0 then xs = empty
```


## Generic (Term) {#generic-term}

```deduce-grammar
atomic_term ::= "generic" identifier_list "{" term "}"
atomic_term ::= "generic" identifier_list "where" "{" where_constraints "}" "{" term "}"
```

A term of the form

```
generic T1, ..., Tn { X }
```

produces a generic function with type parameters 
`T1`, ..., `Tn`, if term `X` produces a function
(e.g., using `fun`). It may have a [where clause](#where-clause) after
the type parameters, as in `generic T where { Monoid<T> } { fun x:T { x + x } }`.

For example, the following defines function composition, in the same
way that `Maps.pf` defines the operator `∘`.

```{.deduce^#generic_example}
define compose = generic T,U,V { fun g:fn U->V, f:fn T->U {
                   fun x:T { g(f(x)) } } }
```

Generic recursive functions can be defined using the `recursive`
statement (see [Recursive Function](#recursive-function)).

## Generic Function (Term) {#generic-function}

```deduce-grammar
atomic_term ::= "fun" type_params_opt ne_variable_list "{" term "}"
atomic_term ::= "λ" type_params_opt ne_variable_list "{" term "}"
```

To make a [Function](#function-term) generic, add type parameters surrounded
by `<` and `>`. For example, the following function declares two
type parameters with the syntax `<T, U>`.

```{.deduce^#generic_fun_example}
define swap = fun<T, U> p:Pair<T,U> { pair(second(p), first(p)) }

assert first(swap(pair(1,2))) = 2
assert second(swap(pair(1,2))) = 1
```

## Geometry Notation {#geometry-notation}

```deduce-grammar
atomic_term ::= ANGLE_FIGURE
atomic_term ::= ANGLE_MEASURE
atomic_term ::= TRIANGLE_FIGURE
atomic_term ::= DEGREES
comparison_term ::= comparison_term _CONGRUENT additive_term
comparison_term ::= comparison_term _CONGRUENT_ASCII additive_term
comparison_term ::= comparison_term _SIMILAR additive_term
comparison_term ::= comparison_term _SIMILAR_ASCII additive_term
comparison_term ::= comparison_term _PARALLEL additive_term
comparison_term ::= comparison_term _PARALLEL_ASCII additive_term
comparison_term ::= comparison_term _PERPENDICULAR additive_term
comparison_term ::= comparison_term _PERPENDICULAR_ASCII additive_term
```

The plane geometry library (lib/Point.pf through lib/ArcLength.pf) is
written in the notation of a high school textbook.

| Notation | Means | Kind | ASCII spelling |
|----------|-------|------|----------------|
| `∠ABC` | angle ABC as a figure, `angle(A, B, C)` | syntax | `angle(A, B, C)` |
| `m∠ABC` | the measure of angle ABC, `m_angle(A, B, C)` | syntax | `m_angle(A, B, C)` |
| `△ABC` | triangle ABC as a figure, `tri(A, B, C)` | syntax | `tri(A, B, C)` |
| `90°` | the angle measure `deg(+90)` | syntax | `deg(+90)` |
| `seg(A, B)` | segment AB | function | |
| `≅` | congruent segments, angles, or triangles | operator | `~=` |
| `∼` | similar triangles | operator | `~` |
| `∥` | parallel lines | operator | two vertical bars |
| `⊥` | perpendicular lines | operator | underscore, vertical bar, underscore |

The ASCII spellings of `∥` and `⊥` are `||` and `_|_`.

`∠`, `m∠`, and `△` are each followed, with no space, by exactly
three point names, each one letter possibly followed by primes or
subscript digits: `∠ABC`, `m∠A'B'C'`, `△P₁P₂P₃`. The vertex of an
angle is the middle name. For points with longer names, write the
function instead, as in `angle(P1, Q, R)`; that is also how Deduce
prints a figure whose points are not single letters. `°` goes right
after a number literal; for any other number of degrees, write
`deg(x)`.

`≅`, `∼`, `∥`, and `⊥` are ordinary operators (see [Operator
Precedence](#operator-precedence)), defined in the library for
`Segment`, `AngleFigure`, `Triangle`, and `Line`. To unfold one,
use `expand operator ≅` (it unfolds every `≅` in the formula, one
level at a time).

```{.deduce^#geometry_notation_example}
theorem base_angles: all A:Point, B:Point, C:Point.
  if seg(A, B) ≅ seg(A, C) and m∠ABC = 70°
  then m∠ACB = 70°
proof
  arbitrary A:Point, B:Point, C:Point
  assume given
  have congruent: ∠ABC ≅ ∠ACB
    by apply isosceles_triangle_theorem to conjunct 0 of given
  have same_measure: m∠ABC = m∠ACB by expand operator ≅ in congruent
  algebra with same_measure | conjunct 1 of given
end
```

## Given {#given}

An assumption or fact that is known to be true at a specific step
within a proof. The `Given:` header of a
[two-column proof](#two-column-proof) restates givens.

A given stays as you wrote it. A proof step that needs a formula of a
certain shape ([`cases`](#cases) needs an `or`, [`conjunct`](#conjunct)
an `and`, [`obtain`](#obtain) a `some`, [instantiation](#instantiation-proof)
an `all`, [`apply`-`to`](#apply-to) an `if`-`then`, and
[`symmetric`](#symmetric), [`transitive`](#transitive),
[`injective`](#injective) and [`extensionality`](#extensionality) an
equation) first tries the formula as written. If it does not have
that shape, the step [simplifies](#simplify) the formula at the top
only, one rule at a time, until the shape appears, so the parts of
the formula stay as written. For example, with `h: x ∈ A ∪ B`, the
step `cases h` has the two cases `x ∈ A` and `x ∈ B`. Only if that
does not reach the shape does the step use the fully simplified
formula. The same holds for the goal: [`arbitrary`](#arbitrary),
[`assume`](#assume), [`choose`](#choose), and a
[comma](#comma) proof look at the goal in this way.

## Have (Proof Statement) {#have}

```deduce-grammar
proof_stmt ::= "have" identifier ":" term reason
proof_stmt ::= "have" ":" term reason
```

Use `have` to prove a formula that may help you later to prove the
goal.

A proof of the form

```
have label: P by X
Y
```

is a proof of `Q` as long as `Y` is a proof of `Q` and `X` is a proof of `P`.

Inside the proof `X` the goal changes to `P`.

After the `have` statement, the formula `P` becomes a given and can be
used inside the proof `Y`.

## Help (Proof) {#help}

```deduce-grammar
conclusion ::= "help" proof
```

This halts Deduce and prints advice regarding how to use the formula
of the supplied proof. Typically the supplied proof is the label for a
given.


## Identifier {#identifier}

```deduce-grammar
atomic_term ::= identifier
atomic_proof ::= identifier
```

Identifiers are used in Deduce to give names to functions and values and
to label theorems and facts.

An identifier is a sequence of characters that starts with a Unicode
letter or an underscore, and is followed by letters, digits, or the
special characters `!`, `?`, and `'`. Subscript digits (`₀`–`₉`) are
also allowed in continuation. The character `λ` is excluded because it
introduces a lambda expression. An identifier can also be an
operator, which starts with the keyword `operator` and is then
followed by one of the following operators: `+`, `-`, `*`, `/`, `%`,
`=`, `≠`, `/=`, `<`, `≤`, `<=`, `≥`, `>=` `++`, `∩`, `&`, `∈`, `in`,
`∪`, `|`, `\`, `⨄`, `.+.`, `⊆`, `(=`, `∘`, `.o.`, `×`, `.x.`.


## Identifier List {#identifier-list}

A comma-separated sequence of one or more identifiers.

```deduce-grammar
identifier_list ::= identifier
identifier_list ::= identifier "," identifier_list
```

## Identifier List Bar {#identifier-list-bar}

A bar-separated sequence of identifiers used in the syntax for
[Expand](#expand) and [Expand-Int](#expand-in) to specify
which definitions to expand.  To tell Deduce to expand a definition
multiple times (e.g. for a recursive function), preceed the identifier
by a number and the multiplication sign.

```deduce-grammar
identifier_list_bar ::= ε
identifier_list_bar ::= identifier
identifier_list_bar ::= number "*" identifier
identifier_list_bar ::= identifier "|" identifier_list_bar
identifier_list_bar ::= number "*" identifier "|" identifier_list_bar
```

## If and only if (iff) {#iff}

See the entry for [Biconditional](#biconditional).

## If Then (Conditional Formula) {#if-then}

```deduce-grammar
atomic_term ::= "if" term "then" term
```

A formula `if P then Q` is true when both `P` and `Q` are true and it
is true when `P` is false.

To prove a conditional formula, use `assume`. (See the entry for [Assume](#assume).)

To use a given that is a conditional formula, use `apply`-`to`.
(See the entry for [Apply-To](#apply-to).)

## If Then Else (Term) {#if-then-else}

```deduce-grammar
atomic_term ::= "if" term "then" term "else" term
```

A term of the form

```
if a then b else c
```

is equal to `b` when `a` is true and equal to `c` when `a` is false.

Example:

```{.deduce^#if_then_else_example}
assert (if true then 1 else 2) = 1
assert (if false then 1 else 2) = 2

theorem if_then_else_example: all P:bool.
  (if P then 1 else 2) = (if not P then 2 else 1)
proof
  arbitrary P:bool
  switch P {
    case true { . }
    case false { . }
  }
end
```

## Implicit Reasoning {#implicit-reasoning}

In many places, Deduce accepts a proof of one formula where a different
formula is needed: in a `conclude`, a `have`, an `apply`-`to`, or as the
last step of a proof. It accepts the proof when the gap between the two
formulas is a step that most students would take for granted, one they
would not bother to write down in a proof on paper. For example, having
proved `P and Q`, nobody writes a separate step to conclude `Q`.

Steps that are the point of an exercise are not filled in. To prove
an `if`-`then` from its parts, use `assume`, and to prove an `all`
formula, use `arbitrary`. An `or` is split into cases implicitly only
when each side proves the goal by itself, without help from other
givens, as `(R and P) or (R and Q)` proves `R`. Otherwise, use `cases`.
Implicit reasoning lets a proof skip the bookkeeping, not the reasoning.

Deduce treats the proved formula as a set of hypotheses and searches
for a proof of the goal from them, using the following steps.

* The parts of an `and` are separate hypotheses.
* Modus ponens: if `if P then Q` is a hypothesis and the other
  hypotheses prove `P`, then `Q` becomes a hypothesis too.
* A hypothesis proves the goal when they are the same formula, up to
  how numbers are written.
* `all x:T. P` proves any instance of `P`, such as `P` with `x`
  replaced by `5`, and proves `all y:T. Q` when `P` proves `Q` with `y`
  renamed to `x`.
* `if P₁ then Q₁` proves `if P₂ then Q₂` when `P₂` proves `P₁` and
  `Q₁` proves `Q₂`.
* `true` needs no proof, and `false` proves anything.
* An `and` goal is proved by proving each of its parts.
* An `or` goal is proved by proving one of its sides.
* An `or` hypothesis proves the goal when each of its sides proves the
  goal by itself.

```{.deduce^#implicit_reasoning_example}
theorem implicit_reasoning_example: all P:bool, Q:bool, R:bool.
  if P and (if P then Q) and R then (R and Q) or not P
proof
  arbitrary P:bool, Q:bool, R:bool
  assume h
  h
end
```

(See also [Auto](#auto), which rewrites formulas
automatically using equations marked `auto`.)

## Import (Statement) {#import}

```deduce-grammar
import ::= visibility "import" IDENT
import ::= visibility "import" IDENT "using" import_filter_list
import ::= visibility "import" IDENT "hiding" import_filter_list
import_filter_list ::= identifier ("|" identifier)*
```

Import all of the definitions and theorems from the specified file
(without the file extension). Only a module's entry point may be
imported from outside the module, and a private module only from the
module it is private to; see [Module](#module).

`import M` looks for `M.pf` first in the folder of the file that
contains the `import`, then in the folder Deduce runs from, the
folders listed in `~/.config/deduce/libraries`, those given with
`--dir`, and the standard library. So `hw.pf` can import its neighbor
`my_defs.pf` wherever Deduce is run from. If `M.pf` is found both next
to the importing file and in one of the other folders (a file `Set.pf`
of your own next to the library's `Set`), it is an error that names
both files: rename one of them.

Every file outside the standard library gets the standard library
without importing it, whether it is checked itself or imported by
another file: `my_defs.pf` may use `Set` and `UInt` with no `import`
lines. Writing `import Set` anyway is allowed. With `--no-stdlib` no
file gets the standard library.

The optional `using` clause restricts the import to a whitelist of
top-level names; `hiding` excludes a blacklist. The names are matched
against the primary name of each top-level statement in the imported
module, so `import M using U` brings the union `U` together with its
constructors. To filter an operator, use the `operator` form, e.g.
`import UInt using UInt | operator+`. A name in `using`/`hiding` that is
not exported by the module is reported as an error at the import.

If the import is `public`, the `using`/`hiding` filter also applies to
the re-exports.


## Induction {#induction}

```deduce-grammar
conclusion ::= "induction" type induction_case_list
conclusion ::= "induction" type "by" atomic_proof induction_case_list
conclusion ::= "induction" type induction_and_types induction_case_list
induction_and_types ::= "and" type
induction_and_types ::= "and" type induction_and_types
induction_case_list ::= ε
induction_case_list ::= induction_case induction_case_list
induction_case ::= "case" pattern "{" proof_or_hole "}"
induction_case ::= "case" pattern "suppose" assumption_list "{" proof_or_hole "}"
induction_case ::= "case" pattern "assume" assumption_list "{" proof_or_hole "}"
```

A proof of the form

```
induction T
case c_1(e_11,...,e_1k) assume IH_1, ... { X_1 }
...
case c_n(e_n1,...,e_nj) assume IH_n, ... { X_n }
```

is a proof of the formula `all x:T. P`
if each `X_i` is a proof of `P` where `x` is replaced
by `c_i(e_i1,...,e_ij)`. The type `T` must be a union type.
Each proof `X_i` may use its induction
hypotheses `IH_i`. For each term `e_in` whose type is `T`
(so it is recursive), the induction hypothesis is
the formula `P` with `x` replaced by the constructor argument `e_in`.

Example:

```{.deduce^#induction_example}
theorem induction_example: all ls:List<UInt>.
  ls ++ [] = ls
proof
  induction List<UInt>
  case [] {
    conclude @[]<UInt> ++ [] = []   by expand operator++.
  }
  case node(x, ls') assume IH: ls' ++ [] = ls' {
    equations
      node(x,ls') ++ [] = node(x, ls' ++ [])  by expand operator++.
                    ... = node(x, ls')        by replace IH.
  }
end
```

### Induction on several types at once

A proof of the form

```
induction T_1 and ... and T_n
case c_1(e_11,...,e_1k) assume IH_1, ... { X_1 }
...
```

proves the formula `(all x_1:T_1. P_1) and ... and (all x_n:T_n. P_n)`.
Each `T_i` must be a union type. There is one case for each constructor
of `T_1`, in order, then one for each constructor of `T_2`, and so on.
For each part `e` of a constructor whose type is one of the `T_j`, the
case has the induction hypothesis `P_j` with `x_j` replaced by `e`.

This is how to prove a property of
[mutually recursive functions](#recursive-function), such as `leaves`
and `leaves_all` on the rose tree `RTree`. A tree `rnode(ts)` holds the
list `ts` of trees, so the property of trees goes together with one of
lists of trees:

```{.deduce^#induction_joint_example}
theorem leaves_positive_both:
  (all t:RTree. 0 < leaves(t))
  and (all ts:List<RTree>. if ts ≠ [] then 0 < leaves_all(ts))
proof
  induction RTree and List<RTree>
  case rnode(ts) assume IH: if ts ≠ [] then 0 < leaves_all(ts) {
    switch ts {
      case [] { evaluate }
      case node(t, ts') assume ts_eq {
        have ne: ts ≠ [] by { replace ts_eq. }
        expand leaves
        replace symmetric ts_eq
        apply IH to ne
      }
    }
  }
  case [] { . }
  case node(t, ts') assume IH1: 0 < leaves(t),
                           IH2: if ts' ≠ [] then 0 < leaves_all(ts') {
    assume _
    expand leaves_all
    algebra
  }
end

theorem leaves_positive: all t:RTree. 0 < leaves(t)
proof
  conjunct 0 of leaves_positive_both
end
```

The case for `rnode(ts)` has the hypothesis for the list `ts`, and
the case for `node(t, ts')` has one for the tree `t` and one for the
list `ts'`.

The list of types must be complete: if a constructor of a listed type
has a part whose type is a union declared together with it
([unions that mention each other](#unions-that-mention-each-other)), or
holds a listed type inside another type, as `List<RTree>` holds trees,
then that type must be listed too, or the part would get no induction
hypothesis. A part of a function type, as in `lim(fn UInt -> Ord)`, does
not count, since no induction lists a function type, and neither does a
part whose type is another instance of a listed union, as
`Nest<Pair<T,T>>` in `union Nest<T> { nil_  cons(T, Nest<Pair<T,T>>) }`,
since no induction lists every instance. So the plain
`induction RTree` is an error, and so is `induction Expr` for the group
`Expr` and `Stmt`:

```
block has a part of type Stmt, which is declared together with Expr,
so plain induction gives no hypothesis for it.
State a formula for each type:
	(all e:Expr. ...) and (all s:Stmt. ...)
and prove both with
	induction Expr and Stmt
```

The joint induction gives each part of type `Expr` or `Stmt` its
hypothesis:

```{.deduce^#induction_union_group_example}
theorem size_positive:
  (all e:Expr. 0 < size_e(e)) and (all s:Stmt. 0 < size_s(s))
proof
  induction Expr and Stmt
  case num(n) { evaluate }
  case plus(a, b) assume IHa, IHb { expand size_e. }
  case block(s, e) assume IHs, IHe { expand size_e. }
  case skip { evaluate }
  case print_(e) assume IHe { expand size_s. }
end
```

To take apart a value without induction hypotheses, use
[`switch`](#switch-proof).

### Induction by a named theorem

`induction T by thm` proves `all x:T. P` with the induction theorem
`thm` instead of structural induction, for example to start the
induction at 2 or to use strong induction. There is one case for each
premise of the theorem, in the theorem's order. Deduce reads the
predicate off the goal, so the goal and the assumptions of each case
are stated directly in terms of `P`.

For example, `uint_k_induction` is induction starting from `k`:

```
theorem uint_k_induction: all P: fn UInt -> bool, k:UInt.
  if (P(k) and (all m:UInt. (if k ≤ m and P(m) then P(1 + m))))
  then all n:UInt. if k ≤ n then P(n)
```

The arguments in brackets are the theorem's variables other than the
predicate, here the starting point `k`. The theorem concludes
`if k ≤ n then P(n)`, so the goal must have the form
`all n:UInt. if 2 ≤ n then ...`. The premise `P(k)` becomes `case 2`. The
premise `all m:UInt. (if k ≤ m and P(m) then P(1 + m))` becomes a case
whose `with` [pattern](#pattern) names `m` and whose `assume` names the
two hypotheses, in order: the side condition `2 ≤ k` and the induction
hypothesis. Stating the formula of an assumption is optional.

```{.deduce^#induction_by_k_example}
theorem induction_by_k_example: all n:UInt. if 2 ≤ n then n + 2 ≤ n * n
proof
  induction UInt by uint_k_induction[2]
  case 2 { evaluate }
  case with k. 1 + k assume k2: 2 ≤ k, IH: k + 2 ≤ k * k {
    have step1: (1 + k) + 2 ≤ 1 + k * k
      by apply uint_add_mono_less_equal to (conclude (1:UInt) ≤ 1 by .), IH
    have step2: 1 + k * k ≤ 1 + k * k + 2 * k
      by uint_less_equal_add[1 + k * k, 2 * k]
    have sq: (1 + k) * (1 + k) = 1 + k * k + 2 * k by algebra
    replace sq
    apply uint_less_equal_trans to step1, step2
  }
end
```

Strong induction is `uint_strong_induction`:

```
theorem uint_strong_induction: all P: fn UInt -> bool, n:UInt.
  if (all j:UInt. if (all i:UInt. if i < j then P(i)) then P(j))
  then P(n)
```

It has one premise, so there is one case, and its induction hypothesis
covers every smaller number.

```{.deduce^#induction_by_strong_example}
theorem induction_by_strong_example:
  all n:UInt. some q:UInt, r:UInt. n = 2 * q + r and r < 2
proof
  induction UInt by uint_strong_induction
  case with n. n
    assume IH: all m:UInt. if m < n then (some q:UInt, r:UInt. m = 2 * q + r and r < 2) {
    cases uint_dichotomy[2, n]
    case two_le_n {
      obtain m where n_eq: n = 2 + m from apply uint_le_exists_monus[2, n] to two_le_n
      have m_less_n: m < n by {
        replace n_eq | uint_less_is_less_equal
        apply uint_add_mono_less_equal to (conclude (1:UInt) ≤ 2 by .), (conclude m ≤ m by .)
      }
      obtain q, r where m_eq: m = 2 * q + r and r < 2 from apply IH[m] to m_less_n
      choose 1 + q, r
      replace n_eq | (conjunct 0 of m_eq)
      (conclude 2 + (2 * q + r) = 2 * (1 + q) + r by algebra), (conjunct 1 of m_eq)
    }
    case n_less_2 {
      choose 0, n
      n_less_2
    }
  }
end
```

Any theorem of the shape described under
[Inductive (Statement)](#inductive) can follow `by`, including one that
you prove yourself.

For induction over an inductively-defined predicate (rather than a
union type), see [`rule induction`](#rule-induction).

## Inductive (Statement) {#inductive}
```deduce-grammar
statement ::= "inductive" type "by" atomic_proof
```

The `inductive` statement allows you to declare custom inductive structure
for any type in deduce, provided that the structure has been proved in a 
proof of the appropriate form. For example, the `UInt` library provides
the natural induction on positive integers, rather than requiring you to
do induction with the binary definition of the type.

Note: `inductive` is for installing a custom induction principle on
an *existing* type. To define an inductive predicate or relation —
i.e. a set characterized by a list of introduction rules — use
[`predicate`](#predicate) or
[`relation`](#relation) instead.

```
theorem uint_induction: all P:fn UInt -> bool.
  if P(0) and (all m:UInt. if P(m) then P(1 + m))
  then all n : UInt. P(n)
```

An induction theorem, whether declared with `inductive` or named in
[`induction T by thm`](#induction), has the form

```
all P: fn T -> bool, ys. if premise_1 and ... and premise_n then conclusion
```

* `P` is the predicate. A generic theorem starts with `all U:type.` for
  the type parameters of `T`.
* `ys` are optional further variables, such as the starting point `k` of
  `uint_k_induction`. A theorem that has them cannot be declared with
  `inductive`, because their values are given where the theorem is used:
  `induction UInt by uint_k_induction[2]`.
* Each premise has the form `all xs. if H_1 and ... and H_k then P(t)`,
  where the `all` and the `if` are optional. Each hypothesis `H_i` is any
  formula: an induction hypothesis such as `P(m)` or
  `all i:UInt. if i < j then P(i)`, or a side condition such as `k ≤ m`.
* The conclusion is `all x:T. P(x)` or, with a guard,
  `all x:T. if G then P(x)`. Alternatively `x` is one of the variables
  `ys` and the conclusion is `P(x)` or `if G then P(x)`, as in
  `uint_strong_induction`.

Each premise is one case of the induction. A premise with variables
`xs` needs a "with" [pattern](#pattern) that names them, and its
hypotheses are named, in order, after `assume`:
```
case with x. 1 + x assume IH { ... }
```
The hypotheses are stated in terms of the goal, not `P`, and writing
their formulas is optional. If the conclusion has a guard `G`, the goal
must be `all x:T. if G then ...`, and the predicate is what follows
`then`.

For `UInt`, plain `induction UInt` uses the public zero/successor
view constructors, not the private binary constructors. The library still
registers `uint_induction` as the supporting theorem that supplies the
recursive successor IH. The two public cases are:

```
case zero { ... }
case suc(n) assume IH { ... }
```

If a custom induction proof has the wrong number of cases, or if a
`with` pattern does not match the custom induction theorem, Deduce reports
the expected case shape in the error message.

## Injective (Proof) {#injective}

```deduce-grammar
proof_stmt ::= "injective" identifier
```

The `injective` proof rule allows you to conclude that the inputs to a
constructor are equal if the outputs are equal. For example,
if `node(x, xs) = node(y, ys)` then `x = y` and `xs = ys`.

Example:

```{.deduce^#injective_example}
theorem injective_example: all x:List<UInt>, y:List<UInt>, z:List<UInt>.
  if node(1, x) = node(1, y) and node(1, y) = node(1, z) then x = z
proof
 arbitrary x:List<UInt>, y:List<UInt>, z:List<UInt>
 assume prem: node(1, x) = node(1, y) and node(1, y) = node(1, z)
 have nxy: node(1, x) = node(1, y) by prem
 have nyz: node(1, y) = node(1, z) by prem
 have: x = y by injective node nxy
 have: y = z by injective node nyz
 conclude x = z by transitive (recall x = y) (recall y = z)
end
```

Because `injective` is a keyword, it cannot be the name of a function.
The property that a function `f` is injective is `is_injective(f)` in
`Function.pf`, next to `is_onto(f)` and `is_bijective(f)`.


## Instantiation (Proof) {#instantiation-proof}

```deduce-grammar
atomic_proof ::= atomic_proof "<" type_list ">"
atomic_proof ::= atomic_proof "[" term_list "]"
```

Use square brackets `[` and `]` to instantiate an `all` formula with 
terms and use angle brackets `<` and `>` to instantiate an `all`
formula with types. In the following example, at the bottom of the proof,
we instantiate `len_node_1` with the type `UInt` and then the term `42`,
with the syntax `len_node_1<UInt>[42]`.

Example:

```{.deduce^#instantiate_proof_example}
theorem instantiate_proof_example: length(node(42, empty)) = 1
proof
  have len_node_1: all T:type. all x:T. length(node(x, empty)) = 1 by {
    arbitrary T:type arbitrary x:T
    expand 2* length.
  }
  conclude length(node(42, empty)) = 1
    by len_node_1<UInt>[42]
end
```


## Instantiation (Term) {#instantiation-term}

```deduce-grammar
atomic_term ::= "@" atomic_term "<" type_list ">"
```

Instantiates a generic function or constructor, replaces its type
parameters with the given type arguments.

```{.deduce^#instantiate_example}
define empty_nat_list = @empty<UInt>
```

## Integer (Type) {#integer}

```deduce-grammar
atomic_term ::= "+" INT
atomic_term ::= "-" atomic_term
```

The type `Int` of integers is defined in the standard library module
`Int` (`Int.pf`). An `Int` literal needs a sign: `+3` and `-3` are
integers, while a bare `3` is an [unsigned integer](#unsigned-integer).
Subtracting two `UInt`s produces an `Int`, as in `2 - 3 = -1`.
A `UInt` and an `Int` mix, and the answer is an `Int`: `2 + -5 = -3`,
`n < i`, `max(i, 0)`, and `i = 0` (see [Numbers mix](#numbers-mix)).

```{.deduce^#int_example}
assert +3 + -5 = -2
assert 2 + -5 = -3
assert -2 * -3 = +6
assert -(+4) = -4
assert abs(-7) = 7
assert 2 - 3 = -1
assert -1 < 2 and max(-1, 2) = +2
```

The operations on `Int` are `+`, `-` (binary and negation), `*`, `÷`
(whole-number division, typed `./.`), `%`, `^` (with a `UInt` exponent), `<`, `≤`, `>`, `≥`, `max`, `min`,
`abs` (which returns a `UInt`), `divides`, `gcd`, `lcm`, `Even`, and
`Odd`. The theorems about integers are named with the prefix `int_`,
such as `int_add_commute`.

### Division rounds toward zero

`Int ÷` uses **truncated** (round-toward-zero) division. It is
defined in `IntDefs.pf` as

```
n ÷ m = (sign(n) * sign(m)) * (abs(n) ÷ abs(m))
```

and `Int %` is defined in `IntMod.pf` as `sign(n) * (abs(n) % abs(m))`,
so the remainder takes the sign of the dividend. The two are linked by
`int_div_mod`: if `m ≠ 0` then

```
(n ÷ m) * m + (n % m) = n
```

and `int_mod_less_abs` bounds the remainder by `abs(n % m) < abs(m)`.

```{.deduce^#int_division_example}
assert pos(7) ÷ pos(2) = pos(3)     // 7 ÷ 2 = 3
assert -pos(7) ÷ pos(2) = -pos(3)   // -7 ÷ 2 = -3 (toward zero)
assert pos(7) ÷ -pos(2) = -pos(3)   // 7 ÷ -2 = -3
assert -pos(7) ÷ -pos(2) = pos(3)   // -7 ÷ -2 = 3
assert -pos(7) % pos(2) = -pos(1)   // -7 % 2 = -1 (sign of dividend)
assert pos(7) % -pos(2) = pos(1)    // 7 % -2 = 1
```

Lean's `ediv` / `emod` instead use the **Euclidean** convention,
whose remainder is never negative (`0 ≤ n % m < abs(m)`). The two
conventions agree if the dividend is non-negative and differ otherwise
(e.g. `-7 ÷ 2` is `-3` truncated but `-4` Euclidean, with remainders
`-1` and `+1`). Truncated division falls straight out of the
sign/magnitude definition of `Int`, keeps the four `pos`/`negsuc` case
lemmas symmetric, and matches the integer `/` and `%` of C, Java, Go,
and Rust.
The trade-off is that the remainder can be negative, so a proof that
needs a non-negative residue must add `abs` or a case split. See issue
#1024 for the discussion.

## List (Term) {#list-term}

```deduce-grammar
atomic_term ::= "[" term_list "]"
```

Deduce treats `[t1,t2,...,tn]` as syntactic sugar for
`node(t1, node(t2, ... node(tn, empty)))`.


## List (Type) {#list-type}

The `List` type represents a singly-linked list of items and is
defined in `List.pf` as follows.

```
union List<T> {
  empty
  node(T, List<T>)
}
```

The sequence `3,8,4` can be represented as a `List` by creating three
nodes that are composed in the following way.

```{.deduce^#list_example}
define list_example = node(3, node(8, node(4, empty)))
```

## Mark {#mark}

```deduce-grammar
atomic_term ::= "#" term "#"
```

Marking a subterm with hash symbols restricts a `replace` or `expand`
proof to only apply to that subterm.

The [`equations`](#equations) feature, by default, places marks around the entire
left-hand side of each equation. However, you can override this
default by placing explicit marks.

```{.deduce^#mark_example}
theorem mark_example: all x:UInt. if x = 1 then x + x + x = 3
proof
  arbitrary x:UInt
  assume: x = 1
  equations
    #x# + x + x = 1 + x + x   by replace recall x = 1.
  $ 1 + #x# + x = 1 + 1 + x   by replace recall x = 1.
  $ 1 + 1 + #x# = 1 + 1 + 1   by replace recall x = 1.
            ... = 1 + #x# + 1 by replace recall x = 1.
            ... = 1 + 1 + 1   by replace recall x = 1.
            ... = 3           by .
end
```

Outside of `equations`, mark the part of the goal to change with
[`suffices`](#suffices) or [`conclude`](#conclude). For example, to unfold
only the call on the left of `copies(1 + n, x) = node(x, copies(n, x))`
(with `copies` from [`recfun`](#recfun)), mark it; a plain `expand copies`
would also unfold the call `copies(n, x)` on the right.

```{.deduce^#mark_expand_example}
theorem mark_expand_example: all n:UInt, x:UInt.
  copies(1 + n, x) = node(x, copies(n, x))
proof
  arbitrary n:UInt, x:UInt
  suffices #copies(1 + n, x)# = node(x, copies(n, x)) by .
  expand copies.
end
```

## Mixing Numbers {#numbers-mix}

Numbers mix, and the answer is the wider kind. The four kinds of
number nest: an [unsigned integer](#unsigned-integer) (`UInt`) is also
an [integer](#integer) (`Int`), which is also a
[rational number](#rational-number) (`Rat`), which is also a
[real number](#real-number) (`Real`). Any two of them can be combined
with `+`, `-`, `*`, `/`, `<`, `≤`, `>`, `≥`, `max`, `min`, `=`, and
`≠`, and the result has the wider of the two types. With `n : UInt`,
`i : Int`, `x : Rat`, and `r : Real`:

| Written      | Means              | Type   |
|--------------|--------------------|--------|
| `n + i`      | `pos(n) + i`       | `Int`  |
| `x / 2`      | `x / rat(2)`       | `Rat`  |
| `2 * x`      | `rat(2) * x`       | `Rat`  |
| `x < n`      | `x < rat(n)`       | `bool` |
| `r + 1/2`    | `r + real(1/2)`    | `Real` |
| `r + 0.5`    | `r + real(0.5)`    | `Real` |
| `x = 0`      | `x = rat(0)`       | `bool` |

A mixed operation stays as written in a goal and simplifies on demand
(with `.` or `simplify`) to the conversion in the middle column, by
`auto` rules such as `rat_div_rat_uint` (`x / n = x / rat(n)`), so the
theorems about the wider type and [`algebra`](#algebra) apply. A whole
`Rat` or `Real` constant next to a variable is printed as a plain
number, as in `x / 2 + x / 2 = x` and `x - y = 0`, and what is printed
pastes back with the same meaning.

`÷` and `%` work on whole numbers only (`UInt` and `Int`): `x ÷ 2` with
`x : Rat` is an error that says to write `x / 2`. `^` takes any base
with a `UInt` exponent, and `abs` is unchanged.

A number literal has one type: `2` is a `UInt`, `+2` and `-2` are
`Int`s, and `1/2` and `0.5` are `Rat`s. So outside an operator a
number does not change its type, and these need an explicit conversion:

* a definition with a declared type: `define two : Rat = rat(2)`,
* a function argument: `g(rat(2))` for `g : fn Rat -> Rat`,
* a list element: `[1/2, rat(1)]`,
* a branch of `if`: `if b then x else rat(0)`.

The error message in these places says which conversion to write.

```{.deduce^#numbers_mix_example}
assert 1/2 + 1/2 = 1
assert 2 + -5 = -3
assert 1/2 < 1 and max(1/2, 0) = 1/2

theorem halves: all x:Rat. x / 2 + x / 2 = x
proof
  arbitrary x:Rat
  algebra
end

theorem real_halves: all r:Real. r / 2 + r / 2 = r
proof
  arbitrary r:Real
  algebra
end

theorem div_cancel: all x:Rat, y:Rat. if not (y = 0) then x / y * y = x
proof
  arbitrary x:Rat, y:Rat
  assume: not (y = 0)
  algebra
end
```

## Model (Proof) {#model-proof}

```deduce-grammar
proof_stmt ::= "model" model_head "{" model_member_list "}"
```

A [model](#model-statement) inside a proof is in scope for the rest of
that proof. There it comes before every other model of the same concept
instance: an outer local model, a where clause's model, and the
top-level models. So one type can model a concept in two ways, as
`UInt` is a monoid under both `+` and `*`. With a top-level model of
`Monoid<UInt>` under `+`, the local model below makes `msum` multiply:

```
theorem msum_234: msum([2, 3, 4]) = 2 + 3 + 4 + 0
proof
  model Monoid<UInt> {
    fun operator+ = operator*
    fun zero = 1
    theorem add_zero = uint_mult_one
    theorem zero_add = uint_one_mult
  }
  have prod: msum([2, 3, 4]) = 2 * 3 * 4 * 1 by evaluate
  evaluate
end
```

The formula being proved was checked outside the proof, so its `msum`
still adds. The model's theorems are checked where the model is
declared, and the model is not visible outside the proof, e.g. after
the braces of a `have`.

## Model (Statement) {#model-statement}

```deduce-grammar
statement ::= visibility "model" model_head "{" model_member_list "}"
model_head ::= concept_ref
model_head ::= "<" identifier_list ">" concept_ref
model_head ::= "<" identifier_list ">" "where" "{" where_constraints "}" concept_ref
model_member_list ::= ε
model_member_list ::= model_member model_member_list
model_member ::= "type" IDENT "=" type
model_member ::= "fun" identifier "=" term
model_member ::= "theorem" IDENT "=" proof
```

A model says that a type satisfies a [concept](#concept), by
giving the concept's operations at that type and proving its theorems
about them.

```
fun bor(a:bool, b:bool) { a or b }

model Monoid<bool> {
  fun operator+ = bor
  fun zero = false
  theorem add_zero = bor_false
  theorem zero_add = false_bor
}

model CommMonoid<bool> {
  theorem add_commute = bor_commute
}
```

* An operation that the model leaves out is the function of the same
  name in scope, at the concept's type. For example, a model of
  `Monoid<Rat>` could leave out `operator+` to use `Rat`'s `+`.
* Each theorem must prove the concept's theorem with the model's
  operations in place of the concept's, e.g. `bor_false` proves
  `all x:bool. bor(x, false) = x`.
* A model of a concept needs models of the concepts it refines to be in
  scope already, as `Monoid<bool>` is above.

A model has no name. Deduce finds it by its concept and types when a
where formula is used at those types, and reports an error if no model
or more than one model is in scope. A `private` model is visible only
in its own module. An `opaque` model can be used in other modules, but
its operations stay folded there: other modules see only its theorems.

A model can have type parameters and a where clause, to model a whole
family of instances. Pairs of a monoid form a monoid, componentwise:

```
model <T> where { Monoid<T> } Monoid<Pair<T, T>> {
  fun operator+ = fun p:Pair<T,T>, q:Pair<T,T> {
    pair(first(p) + first(q), second(p) + second(q))
  }
  fun zero = pair(zero, zero)
  theorem add_zero = { arbitrary p:Pair<T,T>  ... }
  theorem zero_add = { arbitrary p:Pair<T,T>  ... }
}

assert msum([pair(true, false), pair(false, false)]) = pair(true, false)
```

* The operations and theorems are in the scope of the where clause, as
  in the proof of a where formula: `first(p) + first(q)` adds with
  `Monoid<T>`'s `+`, and its theorems are givens. The theorems are
  checked once, here.
* Each type parameter must occur in the concept's type arguments.
* Deduce uses the model for any instance that matches it, such as
  `Monoid<Pair<bool, bool>>`, and then finds the models that its where
  clause needs at those types (here `Monoid<bool>`) where the instance
  is used. It is an error if one of them is missing, or if another
  model also matches the instance. Overlapping models may be declared
  together; the error comes only when an instance that both match is
  used.
* A where theorem used without its types (`replace msum_single`) does
  not consider parameterized models; give the types, as in
  `msum_single<Pair<bool, bool>>`.

## Module (Statement) {#module}

```deduce-grammar
statement ::= "module" identifier
statement ::= "private" "module" identifier "in" identifier
```

Each file is a module, and by default the module's name is the file's
name. The statement `module M`, at the start of a file, puts the file
in module `M` instead. Files in the same module can see each other's
`private` names and expand each other's `opaque` definitions (see
[Visibility](#visibility)), so one module can be split across several
files. For example, the standard library's `UIntDefs.pf`,
`UIntAdd.pf`, `UIntMult.pf`, and so on all begin with `module UInt`.

The file named after the module, such as `UInt.pf`, is the module's
entry point, and it `public import`s the module's other files. Those
files are internal to the module: only a file of the same module may
import them. So a program writes `import UInt`, and `import UIntDefs`
is an error:

```
UIntDefs is internal to module UInt; import UInt instead.
```

Suppose `Shapes.pf` is

```
module Geo

import UInt

private fun sides(n : UInt) { n + 2 }
```

Then another file that begins with `module Geo` may import `Shapes`
and use `sides`. A file in any other module may not import `Shapes`,
and gets the error `undefined variable: sides` if it imports `Geo`.

A module can be private to another module. If `Inner.pf` begins with

```
private module Inner in Outer
```

then only files of module `Outer` (and of `Inner` itself) may import
`Inner`, and they may not import it publicly, so `Inner`'s names never
reach a program that imports `Outer`. A private module is not part of
the prelude.

A declaration that a program in another module can use may not mention,
in its statement or type, a name that the program cannot use: a private
name of its module, or a name from a private module. For example,

```
private fun flip(b : bool) { not b }
theorem flip_twice: all b:bool. flip(flip(b)) = b
```

is an error, because a program can use `flip_twice` but not `flip`:

```
flip_twice can be used outside module M, but its statement mentions
flip, which cannot be used there. Make flip_twice private (a lemma, for
a theorem), or make what it mentions public.
```

A `lemma`, and the body of a public function, may mention private
names. The source type of a `view` counts as public, since a program
sees it as the view.

## Modus Ponens {#modus-ponens}

See the entry for [Apply-To](#apply-to).

## MultiSet (Type) {#multiset}

The `MultiSet<T>` type represents the standard mathematical notion of
a multiset, which is a set that may contain duplicates of an
element. The `MultiSet<T>` type is defined in `MultiSet.pf`.


## Not {#not}

```deduce-grammar
atomic_term ::= "not" atomic_term
```

The formula `not P` is true when `P` is false.
Deduce treats `not P` as syntactic sugar for `(if P then false)`.


## Not Equal {#not-equal}

```deduce-grammar
equality_term ::= equality_term "≠" comparison_term
equality_term ::= equality_term "/=" comparison_term
```

Deduce treats `x ≠ y` as syntactic sugar for `not (x = y)`. As for `=`,
numbers of two types may be compared, so `x ≠ 0` with `x : Rat` means
`not (x = rat(0))`.

## Obtain (Proof) {#obtain}

```deduce-grammar
proof_stmt ::= "obtain" identifier_list "where" identifier "from" proof
proof_stmt ::= "obtain" identifier_list "where" identifier ":" term "from" proof
```


A proof of the form

```
obtain x1,...,xn where label: P from X
Y
```

is a proof of formula `Q` so long as
* `Y` proves `Q`.
* `X`proves `some x1:T1,...,xn:Tn. P`.
The proof `Y` may use the given `label` as a proof of `P`
and it may also refer to the proof of `P` by writing `recall P`.

Example:

```{.deduce^#obtain_example}
theorem obtain_example: all n:UInt. 
  if (some x:UInt. n = 4 * x) then (some x:UInt. n = 2 * x)
proof
  arbitrary n:UInt
  assume prem: (some x:UInt. n = 4 * x)
  obtain x where n_4x: n = 4 * x from prem
  choose 2 * x
  show n = 2 * (2 * x)
  replace n_4x.
end
```

## Opaque (Visibility) {#opaque}

```deduce-grammar
visibility ::= "opaque"
```

See [Visibility](#visibility).


## Operator Precedence {#operator-precedence}

When parentheses are omitted, Deduce's terms group according to the
precedence levels below, listed from **tightest** (binds first) to
**loosest** (binds last). The `Deduce.lark` rule column names the
grammar rule that implements each level. The parser starts at the
loosest rule, `iff_term`, and each rule falls through toward the
tighter rule listed above it.

| Level | `Deduce.lark` rule     | Operators or forms                                                                 | Meaning                                                            |
|------:|------------------------|------------------------------------------------------------------------------------|--------------------------------------------------------------------|
|     0 | `atomic_term`          | literals, identifiers, parentheses, `f(...)`, `a[i]`, `@f<T>`, `not P`, `-n`       | primary and prefix forms                                           |
|     1 | `exponent_term`        | `^`                                                                                | exponent                                                           |
|     2 | `multiplicative_term`  | `*`  `/`  `÷` (also `./.`)  `%`  `∘` (also `.o.`)  `×` (also `.x.`)                | multiply, exact division, whole-number division, remainder, function composition, Cartesian product |
|     3 | `additive_term`        | `+`  `-` (also `\`)  `∸` (also `.-.`)  `⊝` (also `~-`)  `++`  `∪`  `∩` (also `&`)  `⨄` (also `.+.`)  | add, subtract, monus, list append, set/multiset union/intersection |
|     4 | `comparison_term`      | `<`  `>`  `≤` (also `<=`)  `≥` (also `>=`)  `⊆` (also `(=`)  `⊊`  `∈` (also `in`)  `∉` (also `notin`)  `≲` (also `<~`)  `≈` (also `~~`)  `≅` (also `~=`)  `∼` (also `~`)  `∥`  `⊥` | comparisons, subset, membership, geometry relations |
|     5 | `equality_term`        | `=`  `≠` (also `/=`)                                                               | equality, inequality                                               |
|     6 | `logical_term`         | `and`  `or`  `:`                                                                   | logical conjunction, disjunction, type annotation                  |
|     7 | `iff_term`             | `iff` (also `<=>`, `⇔`)                                                            | biconditional                                                      |

The unary prefix forms `not P` and `-n` apply only to the immediately
following atom — for example, `not P and Q` means `(not P) and Q`, and
`-x * y` means `(-x) * y`. Type annotation `:` is part of
`logical_term`, so it is grouped left-to-right with `and` and `or`;
use parentheses when mixing annotations with logical connectives.

The ASCII aliases `|` for `∪`, `||` for `∥`, and `_|_` for `⊥` cannot
appear in the table above because `|` is the Markdown column separator.

The language fixes only the syntax of these operators; the standard
library defines what each one means for each type, such as `+` on
`UInt`, `Int`, `Rat`, and `Real`. These four kinds of number mix in
`+`, `-`, `*`, `/`, `<`, `≤`, `>`, `≥`, `=`, and `≠`, and the answer is
the wider kind (see [Mixing Numbers](#numbers-mix)); `÷` and `%` are on
whole numbers only. Look up an operator under
Functions and operators on the [Reference's front page](./Reference.md)
to find its definitions.
The grammar of the arithmetic, list, and set operators is

```deduce-grammar
exponent_term ::= exponent_term "^" atomic_term
multiplicative_term ::= multiplicative_term "*" exponent_term
multiplicative_term ::= multiplicative_term "/" exponent_term
multiplicative_term ::= multiplicative_term "%" exponent_term
multiplicative_term ::= multiplicative_term "∘" exponent_term
multiplicative_term ::= multiplicative_term ".o." exponent_term
additive_term ::= additive_term "+" multiplicative_term
additive_term ::= additive_term "-" multiplicative_term
additive_term ::= additive_term "\\" multiplicative_term
additive_term ::= additive_term "∸" multiplicative_term
additive_term ::= additive_term ".-." multiplicative_term
additive_term ::= additive_term "++" multiplicative_term
additive_term ::= additive_term "∪" multiplicative_term
additive_term ::= additive_term "|" multiplicative_term
additive_term ::= additive_term "∩" multiplicative_term
additive_term ::= additive_term "&" multiplicative_term
additive_term ::= additive_term "⨄" multiplicative_term
additive_term ::= additive_term ".+." multiplicative_term
comparison_term ::= comparison_term "<" additive_term
comparison_term ::= comparison_term ">" additive_term
comparison_term ::= comparison_term "≤" additive_term
comparison_term ::= comparison_term "<=" additive_term
comparison_term ::= comparison_term "≥" additive_term
comparison_term ::= comparison_term ">=" additive_term
comparison_term ::= comparison_term "⊆" additive_term
comparison_term ::= comparison_term "(=" additive_term
comparison_term ::= comparison_term _PROPER_SUBSET additive_term   // ⊊
comparison_term ::= comparison_term "∈" additive_term
comparison_term ::= comparison_term "in" additive_term
comparison_term ::= comparison_term _NOT_MEMBER additive_term      // ∉
comparison_term ::= comparison_term "notin" additive_term
atomic_term ::= "∅"
atomic_term ::= ".0."
```

and the empty set `∅` (ASCII `.0.`) stands for `empty_set()` from `Set.pf`.
`x ∉ A` (ASCII `x notin A`) stands for `not (x ∈ A)`, as `x ≠ y` stands
for `not (x = y)`. `A ⊊ B` is the proper subset of `Set.pf`, and `𝒫(A)`
stands for `power_set(A)`, the power set.

The most common surprise is that **(in)equality binds tighter than the
logical connectives**, so

```
list_all(xs ++ ys, p) = list_all(xs, p) and list_all(ys, p)
```

groups as

```
(list_all(xs ++ ys, p) = list_all(xs, p)) and list_all(ys, p)
```

rather than the often-intended `... = (list_all(xs, p) and list_all(ys, p))`.
Parenthesize the right-hand side when the intent is the latter.

Binders — `all`, `some`, `λ`/`fun`, `generic`, `switch`, `if ... then ... else`,
`define ... ;`, and the mark form `# ... #` — extend their body as far to
the right as possible. For example,

```
all x:UInt. P(x) and Q(x)
```

means `all x:UInt. (P(x) and Q(x))`, not `(all x:UInt. P(x)) and Q(x)`.

Within a single precedence level, operators are read left to right;
chaining the same comparison (e.g. `a < b < c`) is unusual and is *not*
interpreted as a mathematical chained comparison — write it as
`a < b and b < c` instead.

The authoritative sources for precedence are `Deduce.lark` and
`rec_desc_parser.py`; the table above summarizes what those files
implement and names the corresponding public Lark rules.


## Option (Type) {#option}

The `Option` type, defined in `Option.pf`, represents a value that
may be absent.

```
union Option<T> {
  none
  just(T)
}
```

`default(o, y)` returns the value in `o`, or `y` when `o` is `none`.
`after(o, f)` applies `f` to the value in `o`, if there is one.

```{.deduce^#option_example}
assert default(just(5), 0) = 5
assert default(@none<UInt>, 0) = 0
assert after(just(5), fun x:UInt { x + 1 }) = just(6)
```

## Or  (logical disjunction) {#or}

```deduce-grammar
logical_term ::= logical_term "or" sep_term
```

The formula `P or Q` is true when either `P` is true or `Q` is true.

Example:

```{.deduce^#or_example}
assert true or true
assert true or false
assert false or true
assert not (false or false)
```

To prove `P or Q` it is enough to just prove `P` or to just prove `Q`.

```{.deduce^#or_example_intro1}
theorem or_example_intro1: all P:bool, Q:bool. if P then P or Q
proof
  arbitrary P:bool, Q:bool
  assume: P
  conclude P or Q by recall P
end
```

```{.deduce^#or_example_intro2}
theorem or_example_intro2: all P:bool, Q:bool. if Q then P or Q
proof
  arbitrary P:bool, Q:bool
  assume: Q
  conclude P or Q by recall Q
end
```

To use a given of the form `P or Q`, use
[Cases (Disjunction Elimination)](#cases).

A chain `P or Q or R` is one formula with three alternatives.
Parentheses around an `or` inside an `or` are part of the formula:
`P or (Q or R)` has two alternatives, `P` and `Q or R`, and Deduce
prints it with the parentheses. The two formulas are equal, and when
Deduce [simplifies](#simplify) a formula it drops such parentheses.


## Pair (Type) {#pair}

The `Pair` type, defined in `Pair.pf`, holds two values, possibly of
different types.

```
union Pair<T,U> {
  pair(T,U)
}
```

`first(p)` and `second(p)` return the two parts of `p`, and
`pairfun(f, g)` is the function that applies `f` to the first part
and `g` to the second.

```{.deduce^#pair_example}
assert first(pair(1, true)) = 1
assert second(pair(1, true)) = true
```

## Parentheses {#parentheses}

```deduce-grammar
atomic_term ::= "(" term ")"
atomic_proof ::= "(" proof ")"
```

A term, formula, or a proof may be surrounded in parentheses.

For the binding strength of the built-in operators when parentheses
are omitted, see [Operator Precedence](#operator-precedence).

## Pattern {#pattern}

```deduce-grammar
pattern ::= identifier
pattern ::= "0"
pattern ::= number
pattern ::= "true"
pattern ::= "false"
pattern ::= "[" "]"
pattern ::= identifier "(" identifier_list ")"
pattern ::= "with" identifier_list "." term
```

This syntax is used in [Switch (Term)](#switch-term), [Switch (Proof)](#switch-proof),
and [Recursive Function (Statement)](#function-statement) via a Parameter List.

A `with` pattern, and a number other than `0`, name a case of an
induction theorem: see [Induction](#induction) and
[Inductive (Statement)](#inductive).


## Parameter List {#parameter-list}

```deduce-grammar
pattern_list ::= ε
pattern_list ::= pattern
pattern_list ::= pattern "," identifier_list
```

A parameter list begins with a pattern (for the first function
parameter) and then continues with a comma-separated sequence of zero
or more identifiers (for the rest of the function parameters).

## Period (Proof of True) {#period}

```deduce-grammar
atomic_proof ::= "."
```

A period is a proof of the formula `true` in Deduce.


## Private (Visibility) {#private}

```deduce-grammar
visibility ::= "private"
```

See [Visibility](#visibility).


## Public (Visibility) {#public}

```deduce-grammar
visibility ::= "public"
```

See [Visibility](#visibility).


## Proof {#proof}

```deduce-grammar
proof ::= conclusion
proof ::= conclusion "," proof
proof ::= proof_stmt proof?
```

A proof is a sequence of zero or more [proof statements](#proof-statement)
that finishes with a [conclusion](#conclusion).

## Proof Or Hole {#proof-or-hole}

```deduce-grammar
proof_or_hole ::= proof
proof_or_hole ::= ε
```

`proof_or_hole` appears in proof positions where an omitted proof is
treated as an implicit `?` hole, so the surrounding construct still
parses (and the user gets an `incomplete proof` diagnostic instead of a
parse error). The positions are: a `reason` after `by` or between
`proof` … `end`, the body of an [`induction`](#induction),
[`cases`](#cases),
[`switch`](#switch-proof), or [`rule induction`](#rule-induction) case.

## Proof List {#proof-list}

```deduce-grammar
proof_list ::= proof
proof_list ::= proof "|" proof_list
```

A list of proofs separated by vertical bars. This syntax is used
in [Replace (Proof)](#replace).

## Proof Statement {#proof-statement}

The following are proof statements (`proof_stmt` symbol in the grammar).
A proof begins with zero or more proof statements, but it must end
with a [Conclusion](#conclusion) (not a proof statement).

* [Arbitrary](#arbitrary)
* [Assume](#assume)
* [Choose](#choose)
* [Define](#define-proof)
* [Expand](#expand)
* [Extensionality](#extensionality)
* [Have](#have)
* [Injective](#injective)
* [Obtain](#obtain)
* [Replace](#replace)
* [Show](#show)
* [Suffices](#suffices)
* [Suppose](#suppose)

## Postulate (Statement) {#postulate}

```
postulate name: formula
postulate type T
postulate fun f : type
```

(See the `theorem` grammar under [Theorem](#theorem).)

A postulate is assumed rather than defined or proved. There are three
forms:

* `postulate type T` declares an abstract type `T`. Nothing is known
  about its values, so (unlike an empty `union`) it cannot be taken
  apart with `switch` or `induction`.
* `postulate fun f : T` declares a constant or function `f` of type `T`
  with no definition. Like a `fun`, it may overload an existing name,
  including an operator such as `operator +`.
* `postulate name: P` declares an axiom: the formula `P` is assumed
  true, and `name` can be used as a proof of `P`.

```{.deduce^#postulate_example}
postulate type Seg
postulate fun len : fn Seg -> UInt
postulate fun operator ++ : fn (Seg, Seg) -> Seg
postulate len_append: all s:Seg, t:Seg. len(s ++ t) = len(s) + len(t)

theorem len_append_three: all s:Seg, t:Seg, u:Seg.
  len((s ++ t) ++ u) = len(s) + len(t) + len(u)
proof
  arbitrary s:Seg, t:Seg, u:Seg
  replace len_append | len_append.
end
```

A false axiom makes everything provable, so postulates should be rare
and kept together. To see which postulates a file depends on, run

```
python deduce.py --postulates file.pf
```

After checking the file, Deduce lists every postulate (types,
functions, and axioms) that the file declares or that its statements
use, including `print` and `assert`. It follows uses through imported
modules, including uses through `auto` rules and `associative`
declarations. A postulate in an imported module is listed only if
something in the file depends on it. A file that uses none reports
`depends on no postulates`. With `--postulates-of NAME`, only the
statement named `NAME` is considered. Because it follows uses through every
import, this option re-checks all imported modules, so it is slower
than a normal run.

## Predicate (Statement) {#predicate}

```deduce-grammar
statement ::= visibility "predicate" identifier type_params_opt ":" type "{" predicate_rule_list "}"
predicate_rule ::= IDENT ":" term
predicate_rule_list ::= ε
predicate_rule_list ::= predicate_rule predicate_rule_list
```

The `predicate` statement defines an inductively-defined set: the
predicate holds for some arguments exactly when one of the listed
introduction rules can produce a derivation showing it does. This is
the standard inductive-predicate construct from logic and PL
semantics; it is distinct from [`inductive`](#inductive),
which declares a custom induction principle for an *existing* type.

The signature must end in `bool`, and each rule's conclusion must
apply the predicate being defined. Premises (in v1) must be a
conjunction of atoms — each atom is either a recursive call to the
predicate (giving the rule access to a sub-derivation) or a
non-recursive formula (a side condition).

The keyword [`relation`](#relation) is an exact synonym;
each is preferred for its natural reading (a unary `predicate`, an
n-ary `relation`).

Example:

```
predicate even : fn UInt -> bool {
  ev0   : even(0)
  ev_ss : all n : UInt. if even(n) then even(n + 2)
}
```

Each `predicate` declaration auto-generates the following:

* **Intro lemmas.** Each rule name (here `ev0`, `ev_ss`) is usable
  as a proof-var of the rule's formula:
  ```
  theorem zero_is_even : even(0)
  proof
    ev0
  end
  ```
* **Rule-induction theorem.** A theorem named `<pred>_rule_induction`
  whose statement is the standard rule-induction principle:
  ```
  even_rule_induction :
    all M : fn UInt -> bool.
      if M(0) and (all n:UInt. if even(n) and M(n) then M(n + 2))
      then all n:UInt. if even(n) then M(n)
  ```
  Use it directly via `apply`, or via the
  [`rule induction`](#rule-induction) proof form.
* **Rule-inversion theorem.** A theorem named `<pred>_rule_inversion`
  whose statement is the strictly-weaker companion (rule premises
  stay in their original form, with no induction hypothesis paired
  with recursive premises). See [`rule inversion`](#rule-inversion).

### Strict positivity

The predicate may not occur in a *negative* position of any rule's
premise — under `not` or to the left of an inner `if/then`. This
restriction is necessary for the definition to be well-founded; the
diagnostic explicitly names the rule and the offending occurrence.

### Soft style hint

Declaring a `predicate` of arity ≥ 2 emits a non-blocking style hint
suggesting `relation`; the reverse hint fires for an arity-1
`relation`. Both keywords produce identical AST.

### Limitations (v1)

* Each rule's premise must be a conjunction of atoms. Disjunctive,
  implicational, or quantified premises produce a clear "supported
  in a later commit" diagnostic.
* Mutual `predicate ... and predicate ...` is not supported.

## Print (Statement) {#print}

```deduce-grammar
statement ::= "print" term
```

You can ask Deduce to print a value to standard output using the
`print` statement.

```{.deduce^#print_example}
print five
```

The output is `5`.

Like `assert`, `print` handles only data built from constructors;
printing a function, or a term that cannot be evaluated, is an error.


## Question Mark `?` (Proof) {#question-mark}

```deduce-grammar
atomic_proof ::= "?"
               | NAMED_HOLE
```

A proof can be left incomplete by placing a `?` in the part that you
don't know. You can also name the hole with `?name`, where `name` uses
identifier characters. Deduce halts at the hole and prints an error
message with the location of the hole and the formula that needs to be
proved, as well as some advice about how to prove it. Named holes are
useful for editor and MCP tools because `?name` can be addressed by its
name even if nearby edits move the line and column.

## Rational Number (Type) {#rational-number}

```deduce-grammar
atomic_term ::= DECIMAL                                // 0.25 is 1/4
```

The type `Rat` of rational numbers is defined in the standard library
module `Rat` (`Rat.pf`). Dividing two whole numbers with `/` gives a
`Rat`: `1/2` is one half, and `1/2 + 1/3 = 5/6`. Either side may be a
`UInt` or an `Int`, so `-1/2` (that is, `(-1) / 2`) is minus one half.
For whole-number division, which rounds, write `÷` (typed `./.`):
`7 ÷ 2 = 3` while `7 / 2` is `7/2`. A `Rat` mixes with a whole number,
and the answer is a `Rat`: `x / 2`, `x + 1`, `2 * x`, `x < 1`, and
`x = 0` (see [Mixing Numbers](#numbers-mix)). Where no operator mixes
them, as in a definition `define two : Rat = rat(2)`, write `rat(n)`
for an integer `n` (an `Int` or a `UInt`) as a rational, and
`frac(n, d)` for the rational `n / d` with an `Int` `n` and a `UInt`
`d`.

A whole-number `x / y` is `rat(x) / rat(y)` (the auto rules
`rat_div_uint`, `rat_div_int`, `rat_div_int_uint`, and
`rat_div_uint_int`), and a `Rat` mixed with a whole number `n` is the
operation on `rat(n)` (`rat_div_rat_uint` says `x / n = x / rat(n)`), so
the theorems about `Rat` apply once it is simplified. A `/` where a
whole number is expected is an error that says to write `÷`.

A decimal such as `0.2` or `1.50` is an exact `Rat`: digits, a period,
and digits, with no spaces. It stands for the `frac` in lowest terms,
so `0.2` is `1/5`, `1.50` is `3/2`, and `2.0` is `2/1`, which
simplifies to `rat(+2)`. There is no rounding: `0.1 + 0.2 = 0.3` holds.
`-0.5` is the negation `- 0.5`, which equals `-1/2`. Write `0.5`, not `.5`. A period followed by a space or
the end of a line is still a period, so `replace e.` and `x = 2.` are
unchanged. A decimal cannot be a pattern of `switch`.

A concrete rational is printed as a fraction in lowest terms, in
`print`, goals, and error messages: `print 0.2 + 0.3` prints `1/2`, and
`print frac(-6, 4)` prints `-3/2`. A whole value standing alone is
printed as `rat(+2)`, `rat(-3)`, or `rat(+0)`, since `2` alone is a
`UInt`; next to a variable in a mixing operator or an equation it is
printed as a plain number, as in `x - y = 0` and `x + -2`. What is
printed can be pasted back into a proof: inside a larger term a fraction
is printed in parentheses where they are needed, as in `x * (1/2)` and
`(1/2) ^ n`.

The representation is canonical, so `=` on `Rat` is equality of rational
numbers: `2/4 = 1/2`. Use `num(x)` and `den(x)` to read a
rational back as a fraction in lowest terms with a positive denominator.

The operations are `+`, `-` (unary and binary), `*`, `inv` (reciprocal),
`/`, `≤`, `<`, `>`, `≥`, `max`, `min`, and `abs`. Dividing by zero gives
zero: `1/0 = 0`, `frac(n, 0) = 0`, `inv(rat(+0)) = rat(+0)`,
and `x / 0 = 0`. Most operations are `opaque`; unfold them with
their `_def` theorems, such as `rat_sub_def`, `rat_div_def`, `rat_le_def`.

Arithmetic and comparisons on concrete rationals are computed by `auto`
rules, so a proof of a concrete fact such as
`1/2 + 1/3 = 5/6` is just `.`. The theorems about
`Rat` are in `Rat.thm` and follow the naming convention of `Int`
(`rat_add_commute`, `rat_mult_inv`, `rat_less_equal_trans`, ...).

```{.deduce^#rational_example}
assert 1/2 + 1/3 = 5/6
assert 7 / 2 = 7/2 and 7 ÷ 2 = 3
assert -6/4 = - (3/2)
assert num(-6/4) = -3 and den(-6/4) = 2
assert 1/3 < 1/2
assert 0.2 + 0.3 = 0.5 and 1.5 = 3/2
assert 1/0 = 0
assert 1/2 + 1 = 3/2 and 1/2 < 1

theorem concrete_rat: 1/2 * 2 = 1
proof
  .
end
```

## Real Number (Type) {#real-number}

The type `Real` of real numbers is defined in the standard library
module `Real` (`Real.pf`). It is axiomatized as a real closed field: the
type, its primitive operations, and all of its axioms are `postulate`s,
and they are collected in `RealAxioms.pf`. Everything else about `Real`
is proved from them. Run `python deduce.py --postulates file.pf` to list
the axioms a file depends on (see [Postulate](#postulate)).

A `Real` mixes with a `UInt`, an `Int`, or a `Rat`, and the answer is a
`Real`: `r / 2`, `r + 1/2`, `r + 0.5`, `r * x`, `r < 1`, and `r = 0`
(see [Mixing Numbers](#numbers-mix)). Where no operator mixes them,
write the embeddings `real(n)` for an `Int` or `UInt` `n` and
`real(q)` for a `Rat` `q`, for example `real(+3)`, `real(1/2)`,
or, with a decimal, `real(0.5)`.
The operations are `+`, `-` (unary and binary), `*`, `inv`, `/`, `≤`,
`<`, `>`, `≥`, `max`, `min`, `abs`, and `sqrt`. As for `Rat`,
`inv(real(+0)) = real(+0)`, so `x / 0 = 0`. `sqrt(x)` is
the nonnegative square root when `x` is nonnegative (`real_sqrt`).
(`sqrt` is overloaded: at a `UInt` it is the integer square root, see
[Unsigned Integer](#unsigned-integer).)

Arithmetic and comparisons on embedded rationals are computed by `auto`
rules, so a proof of a concrete fact such as
`real(1/2) + real(1/2) = 1` is just `.`, and
`assert` checks such a fact with the same rules. Unlike for `Rat`,
`print` cannot compute with `Real`: the embeddings unfold into the
module's internal primitives, which have no values. The theorems about `Real` are in
`Real.thm` and are named like those for `Rat` (`real_add_commute`,
`real_mult_inv`, `real_sqrt_unique`, ...).

```{.deduce^#real_example}
theorem concrete_real: real(+3) * (1/3) = 1
  and real(1/3) < 1/2
proof
  .
end

theorem sqrt_four: sqrt(real(+4)) = 2
proof
  apply real_sqrt_unique[real(+4), real(+2)] to ., .
end

theorem real_mixed: all r:Real. r / 2 + r / 2 + 0.5 = r + 1/2
proof
  arbitrary r:Real
  algebra
end

assert real(1/2) + real(1/2) = 1
assert real(0.2) + real(0.3) = 0.5
```

## Reason {#reason}

```deduce-grammar
reason ::= "by" proof_or_hole
reason ::= "proof" proof_or_hole "end"
```

## Recall (Proof) {#recall}

```deduce-grammar
conclusion ::= "recall" term_list
```


A proof of the form
```
recall P1, ..., Pn
```
is a proof of the formula `P1 and ... and Pn`. The formulas
`P1`,...,`Pn` must be in the givens at the current point in the proof.


## Recfun (Statement) {#recfun}

```deduce-grammar
statement ::= visibility "recfun" identifier type_params_opt "(" variable_list ")" "->" type "measure" term "of" type "{" term "}" "terminates" proof
statement ::= visibility "recfun" identifier "<" identifier_list ">" "where" "{" where_constraints "}" "(" variable_list ")" "->" type "measure" term "of" type "{" term "}" "terminates" proof
```

The `recfun` statement defines a function by general recursion: the
recursive calls may pass any arguments, not only a part of a union
constructor as in a [`recursive` function](#recursive-function).
Instead, the definition gives a *measure*, a term over the parameters,
and a proof, after `terminates`, that the measure gets smaller at every
recursive call. So every call terminates.

For example, `copies(n, x)` makes a list of `n` copies of `x` (the standard
library's `replicate` does the same by recursion on the `UInt` view). It
recurses on `n ∸ 1`, which isn't part of a constructor of `UInt`, so it
is a `recfun` with measure `n`:

```{.deduce^#recfun_replicate_example}
recfun copies<T>(n : UInt, x : T) -> List<T>
  measure n of UInt
{
  if n = 0 then []
  else node(x, copies(n ∸ 1, x))
}
terminates {
  arbitrary n:UInt
  uint_monus_one_less[n]
}

assert copies(3, 7) = [7, 7, 7]
```

* The parameters are written with their types, as for `fun`, followed
  by `->` and the return type.
* `measure m of τ` gives the measure `m`, a term over the parameters,
  and its type `τ`. The measure decreases along the `<` of the
  [model](#model-statement) of `WellFounded<τ>` in scope, the concept
  of well-founded orders (lib/WellFounded.pf):

  ```
  concept WellFounded<T> {
    fun operator < : fn (T, T) -> bool
    theorem strong_induction: all P: fn T -> bool, n:T.
      if (all j:T. if (all i:T. if i < j then P(i)) then P(j))
      then P(n)
  }
  ```

  Its theorem says that `<` admits strong induction, so a measure can't
  decrease forever, and every call of the `recfun` terminates. The
  standard library has a model for `UInt`. For another type,
  prove strong induction for its `<` and give a model, e.g.
  `model WellFounded<Steps> { theorem strong_induction = steps_strong_induction }`.
  It is an error if there is no model of `WellFounded<τ>` in scope; for
  example, `Int` has none, because `<` on `Int` has no least element. A
  generic `recfun` can be measured by a type parameter `T` under
  `where { WellFounded<T> }`.
* The body is a term, which can use `if`-`then`-`else` and `switch` to
  decide when to recurse.
* The proof after `terminates` proves that the measure decreases. For
  each recursive call, the measure with the call's arguments in place of
  the parameters is less than the measure, under the conditions that
  lead to the call: the condition of each enclosing `if` (or its
  negation, in the `else` branch), and for each enclosing `switch`
  case, that the subject equals the case's pattern, for all the
  variables the pattern binds. The calls' facts are combined with `and`, and the
  whole formula is quantified over the parameters that occur in it. For
  `copies`, the call is in the `else` branch of `if n = 0`, and `x`
  doesn't occur, so the proof proves

  ```
  all n:UInt. if n ≠ 0 then n ∸ 1 < n
  ```

  The type parameters (`T`) are in scope in the proof.

Use `expand` to unfold a `recfun` in a proof, as for other functions.

A generic `recfun` may have a [where clause](#where-clause) after its
type parameters, as in `recfun mpow<T> where { Monoid<T> } (n : UInt, x : T) -> T`.
The where clause is in scope in the body and in the `terminates` proof,
so the proof can use the concepts' operations and theorems.

## Recursive Function (Statement) {#recursive-function}

```deduce-grammar
statement ::= visibility "recursive" recursive_fun mutual_fun_list
recursive_fun ::= identifier type_params_opt "(" type_list ")" "->" type "{" fun_case_list "}"
recursive_fun ::= identifier "<" identifier_list ">" "where" "{" where_constraints "}" "(" type_list ")" "->" type "{" fun_case_list "}"
mutual_fun_list ::= ε
mutual_fun_list ::= mutual_fun mutual_fun_list
mutual_fun ::= "and" recursive_fun
fun_case ::= identifier "(" pattern_list ")" "=" term
fun_case_list ::= fun_case
fun_case_list ::= fun_case fun_case_list
```

The `recursive` statement is for defining recursive functions that
operate on `union` types. Recursive functions in Deduce are somewhat
special to make sure they always terminate.

* The first parameter of the function must be a union.
* The function definition must include a clause for every constructor in the union.
* The first argument of every recursive call must be a sub-part of the current constructor of the union.

A recursive function begins with the `recursive` keyword,
followed by the name of the function, then the parameters types and the return
type. The body of the function includes one equation for every
constructor in the union of its first parameter. For example, here's
the definition of a `length` function for lists of unsigned integers.

```{.deduce^#function_length_example}
union UIntList {
  Empty
  Node(UInt, UIntList)
}

recursive length(UIntList) -> UInt {
  length(Empty) = 0
  length(Node(n, next)) = 1 + length(next)
}
```

There are two clauses in the body of `length` because the `UIntList` union
has two constructors. The clause for `Empty` says that its length is
`0`.  The clause for `Node` says that its length is one more than the
length of the rest of the linked list.  Deduce approves of the
recursive call `length(next)` because `next` is part of `Node(n, next)`.

Recursive functions may have more than one parameter but pattern
matching is only supported for the first parameter. 
If you need to pattern match on a parameter that is not the first, you
can use a `switch` statement. A recursive function can also follow the
cases of a [view](#view), such as `zero` and `suc(n)` for `UInt`. For
recursion that follows neither, use [`recfun`](#recfun).

### Mutually recursive functions

Functions that call each other are defined together: the first with
`recursive`, each of the others with `and`. The rules above apply to
each function of the group, and a recursive call may call any function
of the group, as long as its first argument is a part of the current
constructor. For example, a tree whose node has a list of children (a
rose tree) needs one function for a tree and one for a list of trees:

```{.deduce^#mutual_recursion_example}
union RTree {
  rnode(List<RTree>)
}

recursive leaves(RTree) -> UInt {
  leaves(rnode(ts)) = if ts = [] then 1 else leaves_all(ts)
}
and leaves_all(List<RTree>) -> UInt {
  leaves_all([]) = 0
  leaves_all(node(t, ts')) = leaves(t) + leaves_all(ts')
}

assert leaves(rnode([rnode([]), rnode([rnode([]), rnode([])])])) = 3
```

Deduce approves of `leaves_all(ts)` because `ts` is part of
`rnode(ts)`, and of `leaves(t)` and `leaves_all(ts')` because `t` and
`ts'` are parts of `node(t, ts')`. Each call takes a part of the
argument, so the functions always terminate. A function of a group
cannot follow the cases of a view, and each must call a function of the
group. To prove something about such functions, prove it for each type
at once with [`induction RTree and List<RTree>`](#induction).

Functions on [unions that mention each other](#unions-that-mention-each-other),
such as `Expr` and `Stmt`, are defined the same way, one function for
each union:

```{.deduce^#mutual_union_functions_example}
recursive size_e(Expr) -> UInt {
  size_e(num(n)) = 1
  size_e(plus(a, b)) = 1 + size_e(a) + size_e(b)
  size_e(block(s, e)) = 1 + size_s(s) + size_e(e)
}
and size_s(Stmt) -> UInt {
  size_s(skip) = 1
  size_s(print_(e)) = 1 + size_e(e)
}

assert size_e(E1) = 6
```

A function on one union of the group that calls only itself, such as
one that counts the `plus` nodes of an expression outside its blocks,
needs no group.


## Relation (Statement) {#relation}

```deduce-grammar
statement ::= visibility "relation" identifier type_params_opt ":" type "{" predicate_rule_list "}"
```

`relation` is an exact synonym for [`predicate`](#predicate).
The two keywords parse to the same AST and produce identical output;
the choice is purely stylistic. The convention is `predicate` for
unary properties and `relation` for n-ary relations:

```
relation reaches : fn Node, Node -> bool {
  refl : all n : Node. reaches(n, n)
  step : all a : Node, b : Node, c : Node.
            if edge(a, b) and reaches(b, c) then reaches(a, c)
}
```

Declaring a `predicate` whose arity is ≥ 2 — or a `relation` whose
arity is 1 — emits a non-blocking style hint suggesting the other
keyword.

See [`predicate`](#predicate) for the full description of
the construct.


## Reflexive (Proof) {#reflexive}

```deduce-grammar
conclusion ::= "reflexive"
```

The proof `reflexive` proves that `a = a` for any term `a`.

Because `reflexive`, [`symmetric`](#symmetric) and
[`transitive`](#transitive) are keywords, they cannot be the names of
functions. The properties of a relation `R : fn T, T -> bool` are
`is_reflexive(R)`, `is_symmetric(R)` and `is_transitive(R)` in
`Relation.pf`.

## Replace (Proof) {#replace}

```deduce-grammar
proof_stmt ::= "replace" proof_list
```

Change the current goal formula according to the equalities proved by
the specified [Proof List](#proof-list). Each equality may be a
literal equality (has the form `LHS = RHS`) or it can be a generalized
equality (has the form `all x1:T1,...,xn:Tn. LHS = RHS`).

For each equality going left-to-right in the proof list, any subterm
in the goal formula that matches the left-hand side of the equality
(`LHS`) is replaced by the right-hand side of the equality
(`RHS`). Once a subterm is rewritten by an equality, the resulting
subterm is not rewritten further by the same equality. On the other
hand, rewriting with an equality may apply to multiple disjoint
locations in a formula.

```{.deduce^#replace_example}
theorem replace_example: all x:UInt,y:UInt. if (x = y) then (1 + x = 1 + y)
proof
  arbitrary x:UInt,y:UInt
  assume prem: x = y
  suffices 1 + y = 1 + y by replace prem.
  .
end
```

`replace` looks for the left-hand side in the goal as written, and it
leaves the rest of the goal as written, without simplifying it. In the
next example the goal contains `8 + y` as written, although Deduce
would simplify `3 + (8 + y)` to `11 + y`.

```{.deduce^#replace_as_written_example}
theorem replace_as_written_example: all y:UInt, a:UInt, b:UInt.
  if 8 + y = 3 * a + 5 * b then 3 + (8 + y) = 3 + (3 * a + 5 * b)
proof
  arbitrary y:UInt, a:UInt, b:UInt
  assume ab: 8 + y = 3 * a + 5 * b
  replace ab
  show 3 + (3 * a + 5 * b) = 3 + (3 * a + 5 * b)
  .
end
```

The match is up to the parentheses of an [associative](#associative)
operator: the left-hand side `b + c` is found in `a + (b + c) + d` and
in `a + b + c + d`.

If the left-hand side does not occur in the goal as written, Deduce
reports an error. The error shows what the goal simplifies to, and
says so if the equation applies there: in that case write
[`simplify`](#simplify) before the `replace`. There is no
simplification between the equations of one `replace a | b` either;
[`simplify with a | b`](#simplify) simplifies before and after each
equation. An equation that the auto rules already prove (such as
`x + 0 = x`) is a step you may write when its left-hand side occurs
in the goal as written; otherwise Deduce skips it with a warning.

## Replace-In (Proof) {#replace-in}

```deduce-grammar
conclusion ::= "replace" proof_list "in" proof
```

In the formula of the given proof, replace according to the equalities
proved by the specified [Proof List](#proof-list), resulting in the
formula that is proved by this `replace`-`in` statement. 
The algorithm for rewriting described in the entry for
[Replace (Proof)](#replace).

```{.deduce^#replace_in_example}
theorem replace_in_example: all x:UInt, y:UInt.
  if x < y then not (x = y)
proof
  arbitrary x:UInt, y:UInt
  assume: x < y
  assume: x = y
  have: y < y by replace (recall x = y) in (recall x < y)
  conclude false by apply uint_less_irreflexive[y] to (recall y < y)
end
```

## Rule Induction (Proof) {#rule-induction}

```deduce-grammar
conclusion ::= "rule" "induction" identifier rule_induction_case_list
rule_induction_case ::= "case" identifier "{" proof_or_hole "}"
rule_induction_case_list ::= ε
rule_induction_case_list ::= rule_induction_case rule_induction_case_list
```

A proof of the form

```
rule induction P
case r_1 { X_1 }
...
case r_k { X_k }
```

is a proof of the formula

```
all x1:T1, ..., xn:Tn. if P(x1,...,xn) then Q(x1,...,xn)
```

where `P` is a [`predicate`](#predicate) (or
[`relation`](#relation)), and each `r_i` is one of `P`'s
rules. The motive `Q` is inferred from the goal. Each case proof
`X_i` proves the i-th rule's conjunct of the rule-induction
principle: with the rule's outer-quantified variables introduced via
`arbitrary`, and its premise — *augmented* with the motive's
induction hypothesis for each recursive premise — assumed.

The induction sits *before* any `arbitrary` / `assume` — the goal
must include the outer `all` and the `if P(...)` premise, so that
the motive can be inferred and the rule-induction theorem applied.

`rule induction P` desugars to applying the auto-generated
[`<P>_rule_induction`](#predicate) theorem with the
inferred motive:

```
apply <P>_rule_induction[fun xs. Q(xs)] to (X_1, ..., X_k)
```

Example:

```
predicate even : fn UInt -> bool {
  ev0   : even(0)
  ev_ss : all n : UInt. if even(n) then even(n + 2)
}

theorem even_self : all n : UInt. if even(n) then even(n)
proof
  rule induction even
  case ev0 { ev0 }
  case ev_ss {
    arbitrary k : UInt
    assume hyp : even(k) and even(k)
    apply ev_ss[k] to (conjunct 0 of hyp)
  }
end
```

In the `ev_ss` case, the assumed hypothesis is `even(k) and even(k)`
— the rule's recursive premise `even(k)` is paired with the motive's
induction hypothesis `even(k)` (since the motive in this proof is
`even` itself).

If a case names a rule that doesn't belong to `P`, or omits a rule
that does, an error reports the offending rule and the predicate.

Compare with [`rule inversion`](#rule-inversion), which uses
the same shape but does not pair recursive premises with an
induction hypothesis.

## Rule Inversion (Proof) {#rule-inversion}

```deduce-grammar
conclusion ::= "rule" "inversion" identifier rule_induction_case_list
```

See [Rule Induction (Proof)](#rule-induction) for the syntax of
`rule_induction_case` and `rule_induction_case_list`.

The structurally-identical companion to
[`rule induction`](#rule-induction). It desugars to applying
the auto-generated [`<P>_rule_inversion`](#predicate)
theorem, which is the strictly-weaker variant of the rule-induction
principle: rule premises stay in their *original* form, without the
motive's induction hypothesis paired with recursive premises.

Use `rule inversion` when each case needs only the rule's premises
"as given" — typical for one-step inversions of typing or reduction
judgments.

Example:

```
theorem even_self_via_inv : all n : UInt. if even(n) then even(n)
proof
  rule inversion even
  case ev0 { ev0 }
  case ev_ss {
    arbitrary k : UInt
    assume ev_k : even(k)
    apply ev_ss[k] to ev_k
  }
end
```

In the `ev_ss` case, the assumed hypothesis is `even(k)` alone — no
induction hypothesis paired. Compare with the
[`rule induction`](#rule-induction) example above, where the
analogous case body assumes `even(k) and even(k)`.

## Simplify (Proof) {#simplify}

```deduce-grammar
proof_stmt ::= "simplify" optional_proof_list
conclusion ::= "simplify" optional_proof_list "in" proof
optional_proof_list ::= ε
optional_proof_list ::= "with" proof_list
```

Simplify the current goal formula using all of the built-in automatic
equations.

```{.deduce^#simplify_arith_if}
theorem simplify_arith_if: all x:UInt.
  if x + 0 = x then true else false
proof
  arbitrary x:UInt
  simplify.
end
```

The `simplify` statement also applies all the theorems and lemmas that
are declared to be `auto`.

```{.deduce^#simplify_auto}
fun make_true() { true }

theorem make_true_is_true: make_true() = true
proof
  expand make_true.
end

auto make_true_is_true

theorem simplify_auto: if make_true() then true else false
proof
  simplify.
end
```

`simplify` is how you ask for the simplified goal: steps such as
[`expand`](#expand) and [`replace`](#replace) act on the goal as
written and leave their result as written.

Additionally, you can use givens to simplify the current goal by
adding `with` and the list of givens. If the given is an equation,
`simplify` rewrites with it from left to right, as
[`replace`](#replace) does. If the given is of the form `not P`,
then `simplify` replaces occurences of `P` with `false`.
Otherwise `simplify` replaces occurences of the given `P` with `true`.
The goal is simplified before the first given and after each one.

```{.deduce^#simplify_with_if}
theorem simplify_with_if: all P:bool, Q:bool.
  if P and not Q then   
  (if Q then false else P or Q)
proof
  arbitrary P:bool, Q:bool
  assume prem
  have p: P by prem
  have nq: not Q by prem
  simplify with p | nq.
end
```

## Set (Term) {#set-term}

```deduce-grammar
atomic_term ::= "{" term_list "}"
```

A set written by listing its elements. Deduce treats `{t1,t2,...,tn}`
as syntactic sugar for `insert(t1, insert(t2, ... insert(tn, ∅)))`,
where `insert(x, A)` from `Set.pf` is the set `A` with the element `x`
added. `{}` is the empty set `∅`.

Auto rules compute membership `∈`, union `∪`, intersection `∩`,
difference `-` (also written `\`), subset `⊆`, and equality on listed
sets, as well as
`image(A, f)` (the set of the `f(x)` for `x ∈ A`), `filter(A, P)` (the
members of `A` that satisfy `P`), the power set `𝒫(A)` and the
Cartesian product `A × B` (also written `A .x. B`), the set of the pairs
`pair(x, y)` with `x ∈ A` and `y ∈ B`. Neither the
order of the elements nor repetition matters, so
`image({1, 2, 3}, fun x:UInt { x % 2 })` is `{0, 1}` and `𝒫({1, 2})` is
`{{}, {1}, {2}, {1, 2}}`. The number of elements is computed too:
`has_card(A, n)` from `List.pf` says that `A` has `n` elements, so
`has_card({1, 2, 3, 2}, 3)` is proved by `.`.

The rules for `∩`, `-`, `filter` and `has_card` on a listed set check
each listed element, and they apply only when that check reduces to
`true` or `false`. So `{1, 2} ∩ C` stays as it is when nothing is known
about `C`.

```{.deduce^#set_term_example}
define Evens : Set<UInt> = {0, 2, 4, 6, 8}

theorem set_term_example: {1, 2, 3, 4, 5} - Evens = {5, 3, 1}
proof
  expand Evens.
end

theorem set_term_subset: {2, 4} ⊆ {1, 2, 3, 4, 5} ∩ Evens
proof
  expand Evens.
end
```

A set can also be written in set-builder notation:

* `{x ∈ A | P}` is the set of the members `x` of `A` that satisfy `P`,
  that is, `filter(A, fun x { P })`;
* `{e | x ∈ A}` is the set of the values of `e` for the members `x` of
  `A`, that is, `image(A, fun x { e })`;
* `{e | x ∈ X, y ∈ Y}` is the set of the values of `e` for every choice
  of `x ∈ X` and `y ∈ Y`, that is, `union_of(X, fun x { {e | y ∈ Y} })`,
  where `union_of(X, F)` is the union of the sets `F(x)` for `x ∈ X`.
  The same goes for more variables.

`in` may be written for `∈`. Inside the braces, a `|` that is not in
brackets is the bar of set-builder notation, not a union: the set whose
one element is `A ∪ B` is written `{A ∪ B}` or `{(A | B)}`. When the term
before the `|` has the form `x ∈ A`, it is the first kind, so
`{x ∈ A | x ∈ B}` is the members of `A` that are also in `B`. Goals print
these sets in set-builder notation.

Membership in each kind is simplified automatically:
`y ∈ {x ∈ A | P}` becomes `y ∈ A` and `P` with `y` for `x`,
`y ∈ {e | x ∈ A}` becomes `some x. x ∈ A and e = y`, and each further
variable adds a `some`. On a listed set the result is computed.

```{.deduce^#set_builder_example}
theorem set_builder_example: {x ∈ {1, 2, 3, 4} | x % 2 = 0} = {2, 4}
proof
  .
end

theorem set_builder_sums: {x + y | x ∈ {1, 2}, y ∈ {10, 20}} = {11, 12, 21, 22}
proof
  .
end

theorem set_builder_doubles: all A:Set<UInt>, y:UInt.
  if y ∈ A then 2 * y ∈ {2 * x | x ∈ A}
proof
  arbitrary A:Set<UInt>, y:UInt
  assume yA
  choose y
  yA
end
```

## Set (Type) {#set}

The `Set<T>` type defined in `Set.pf` represents the standard
mathematical notion of a set. The empty set is written `∅` and the
usual set operations such as union `∪`, intersection `∩`, difference
`-`, membership `∈`, and subset-or-equal `⊆` are all defined in
`Set.pf`. A set can be written by listing its elements, as in
[`{1, 2, 3}`](#set-term). The
`Set.thm` file provides a summary of the many theorems about sets that
are proved in `Set.pf`.


## Show (Proof) {#show}

```deduce-grammar
proof_stmt ::= "show" term
```

Use `show` to document the current goal formula. Deduce checks to make
sure that the given formula matches the current goal.


## Some (Formula) {#some}

```deduce-grammar
atomic_term ::= "some" type_annotation_list "." term
```

The formula `some x1:T1,...,xn:Tn. P` is true when there exists
a choice for `x1`,...,`xn` such that `P` is true.

To prove a `some` formula, see the entry for
[Choose](#choose).

To use a `some` formula, see the entry for [Obtain](#obtain)

## Sorry (Proof) {#sorry}

```deduce-grammar
atomic_proof ::= "sorry"
```

`sorry` is the get-out-of-jail free card. It can prove anything.
However, it prints a warning message with the location of the `sorry`.

## String (Term) {#string-term}

```deduce-grammar
atomic_term ::= STRING
```

A string literal is a sequence of characters between double quotes, on
one line. Deduce treats `"abc"` as syntactic sugar for the
[list](#list-term) of [characters](#character-term) `['a', 'b', 'c']`,
that is, `node(char(97), node(char(98), node(char(99), empty)))`. The
empty string `""` is the empty list of characters, `@[]<Char>`. The
escapes are the same as in a character literal: `\\`, `\'`, `\"`,
`\n`, and `\t`.

Deduce prints a list of printable characters back as a string literal.

```{.deduce^#string_term_example}
assert "abc" = ['a', 'b', 'c']
assert length("banf") = 4
assert "ab" ++ "c" = "abc"
assert not ("ab" = "aaaa")

define Q : Set<String> = {"ab", "aaaa", "xyz", "banf"}

theorem string_term_example: {"aaaa", "banf"} ⊆ Q
proof
  expand Q.
end
```

## String (Type) {#string-type}

The `String` type is a list of characters, defined in `String.pf` as
follows.

```
type String = List<Char>
```

So the functions and theorems about [lists](#list-type) apply to
strings: `length`, `++`, `reverse`, `map`, and so on. `String.pf` adds
the alphabetical (lexicographic) order on strings, `<` and `≤`, and
three functions on lists of any type: `is_prefix(xs, ys)`,
`is_suffix(xs, ys)`, and `is_substring(xs, ys)` say whether `xs` is at
the start of `ys`, at the end of `ys`, or anywhere in `ys` as a
contiguous block.

```{.deduce^#string_type_example}
assert "apple" < "k"
assert "ab" < "abc"
assert reverse("abc") = "cba"
assert is_prefix("ba", "banf")
assert is_suffix("nf", "banf")
assert is_substring("an", "banf")

theorem string_type_example: all s:String. is_prefix("ab", "ab" ++ s)
proof
  arbitrary s:String
  is_prefix_append<Char>["ab", s]
end
```

## Suffices (Proof Statement) {#suffices}

```deduce-grammar
proof_stmt ::= "suffices" term reason
```

A proof of the form

```
suffices P by X
Y
```

is a proof of the formula `Q` if `X` is a proof that `P` implies `Q`
and `Y` is a proof of `P`.

Use `suffices` to transform the goal formula into a simpler formula.
Thus, the `suffices` feature enables reasoning backwards from the goal.

The new goal is `P` exactly as you wrote it: Deduce does not simplify
it. For example, after
`suffices all x:UInt. if x ∈ A then x ∈ A by expand operator ⊆.`
the proof `Y` may start with `arbitrary x:UInt`, although that formula
simplifies to `true`.

Example:

One often wants to transform the goal by using a definition or equation.
For example, in the following theorem we change the goal
from

```
length(node(3, empty)) = 1
```

into

```
1 + 0 = 1
```

by two uses of the definition of `length`.
We then prove the new goal with theorem `uint_add_zero` from `UInt.thm`.

```{.deduce^#suffices_example}
theorem suffices_example:
  length(node(3, empty)) = 1
proof
  suffices 1 + 0 = 1 by expand 2*length.
  uint_add_zero
end
```

When `X` proves an `if`-`then` formula, you can leave `P` out by
writing `__` (or `─`) in its place: `suffices __ by X` takes `P` to be
the premise of `X`. If you write `?` in place of `P` instead, Deduce
does the same and also prints the formula `P` as a warning.

```deduce-grammar
atomic_term ::= "__"
atomic_term ::= "─"
```

```{.deduce^#suffices_omitted_example}
theorem suffices_omitted_example: all P:bool, Q:bool.
  if P and (if P then Q) then Q
proof
  arbitrary P:bool, Q:bool
  assume prem: P and (if P then Q)
  have pq: if P then Q by prem
  suffices __ by pq
  conclude P by prem
end
```

## Suppose {#suppose}

See the entry for [Assume](#assume).

## Switch (Term) {#switch-term}

```deduce-grammar
atomic_term ::= "switch" term "{" switch_list "}"
```

```deduce-grammar
switch_list ::= ε
switch_list ::= switch_case switch_list
switch_case ::= "case" pattern "{" term "}"
```

(See the entry for [Pattern](#pattern) for the syntax of `pattern`.)

The subject of the `switch` must be of union type or `bool` (e.g., not
a function). The body of the `switch` must have one `case` for every
constructor in the `union`, or for `bool`, the cases are `true` and
`false`.  The body of each `case` is a term and they all must have the
same type.  The `switch` evaluates the subject and compares it to each
case, then evaluates the body of the case that matched.

```{.deduce^#switch_example}
define flip = fun x:bool {
  switch x {
    case true { false }
    case false { true }
  }
}
assert flip(false)
assert not flip(true)
```

## Switch (Proof) {#switch-proof}

```deduce-grammar
conclusion ::= "switch" term "{" switch_proof_case_list "}"
conclusion ::= "switch" term "for" identifier_list "{" switch_proof_case_list "}"
```

```deduce-grammar
switch_proof_case_list ::= ε
switch_proof_case_list ::= switch_proof_case switch_proof_case_list
switch_proof_case ::= "case" pattern "{" proof_or_hole "}"
switch_proof_case ::= "case" pattern "suppose" assumption_list "{" proof_or_hole "}"
switch_proof_case ::= "case" pattern "assume" assumption_list "{" proof_or_hole "}"
```

(See entry for Assumption List for the syntax of `assumption_list`.)

A proof of the form

```
switch t {
  case p1 assume eq1: t = p1 {
    X1
  }
  ...
  case pn assume eqn: t = pn {
    Xn
  }
}
```

is a proof of formula `R` if `X1`,...,`Xn` are all proofs of `R`.
The fact `t = p1` is a given that can be used in `X1`
and similarly for the other cases.
The goal `R` is automatically simplified using the assumption
for each case.

Example:

```{.deduce^#switch_proof_list_example}
theorem switch_proof_list: all ls:List<bool>.
  if length(ls) = 0 then ls = []
proof
  arbitrary ls:List<bool>
  switch ls {
    case [] assume: ls = [] {
      .
    }
    case node(b, ls') assume: ls = node(b, ls') {
      expand length.
    }
  }
end
```

If the subject `t` of the switch is a `bool`, then the assumptions for
the two cases are `t` and `not t`, respectively.

Example:

```{.deduce^#switch_proof_example}
theorem switch_proof_example: all x:bool. x or not x
proof
  arbitrary x:bool
  switch x {
    case true assume: x {
      .
    }
    case false assume: not x {
      .
    }
  }
end
```

If the subject `t` is a `UInt`, the cases are `zero` and `suc(m)`, and
the assumptions are `t = 0` and `t = 1 + m`.

Example:

```{.deduce^#switch_proof_uint_example}
theorem switch_proof_uint: all n:UInt. if 0 < n then some m:UInt. n = 1 + m
proof
  arbitrary n:UInt
  assume h: 0 < n
  switch n {
    case zero assume eq: n = 0 {
      conclude false by evaluate in replace eq in h
    }
    case suc(m) {
      choose m.
    }
  }
end
```

For case analysis on a member of an inductively-defined predicate
(rather than a union value), see
[`rule inversion`](#rule-inversion).

## Symmetric (Proof) {#symmetric}

```deduce-grammar
conclusion ::= "symmetric" proof
```

If `X` is a proof of `a = b`, then `symmetric X` is a proof of `b = a`
for any terms `a` and `b`. If `X` proves an equation under `all`, such
as `all x. a = b`, then `symmetric X` proves `all x. b = a`, so
`replace symmetric X` rewrites any instance of `b` to `a`.

The property that a relation `R` is symmetric is `is_symmetric(R)` in
`Relation.pf` (see [Reflexive](#reflexive)).


## Theorem (Statement) {#theorem}

```deduce-grammar
theorem ::= visibility "theorem" IDENT ":" term reason
theorem ::= visibility "lemma" IDENT ":" term reason
theorem ::= visibility "postulate" IDENT ":" term
theorem ::= visibility "postulate" "type" IDENT
theorem ::= visibility "postulate" "fun" identifier ":" type
```

A theorem (or lemma) proves that a formula is true. The theorem's name
can then be used later when one needs to prove the formula again.

See [Postulate](#postulate) for the three `postulate` forms,
which are assumed rather than proved.

A theorem has the form

```
theorem label: P
proof
  X
end
```

The proof `X` must prove the formula `P`. After the theorem, the `label` can be used
as a proof of `P`.

A [`predicate`](#predicate) declaration auto-generates
several theorems with predictable names: one per rule (the intro
lemma), plus `<pred>_rule_induction` and `<pred>_rule_inversion`.


## Term List {#term-list}

A term list is a comma-separated sequence of zero or more terms. A trailing
comma is not allowed.

```deduce-grammar
term_list ::= ε
term_list ::= ne_term_list
ne_term_list ::= term
ne_term_list ::= term "," ne_term_list
```

## Trace (Statement) {#trace}

```deduce-grammar
statement ::= "trace" identifier
```

You can ask Deduce to print the stack trace of functions as they get called or return a value using the `trace` statement. 

```{.deduce^#trace_example}
recursive sum(List<UInt>) -> UInt {
  sum([]) = 0
  sum(node(h, t)) = h + sum(t)
} 
trace sum
assert sum([1, 2, 3]) = 6
```

The output of this program will be:
```
> sum([1, 2, 3])
>> sum([2, 3])
>>> sum([3])
>>>> sum(@[]<UInt>)
<<<< 0
<<< 3
<< 5
< 6
```

Where `0`, `3`, `5`, and `6` are the return values of `sum`.

## Transitive (Proof) {#transitive}

```deduce-grammar
conclusion ::= "transitive" proof proof
```

If `X` is a proof of `a = b` and `Y` is a proof of `b = c`,
then `transitive X Y` is a proof of `a = c`, for any
terms `a`, `b`, and `c`. If both are quantified over the same
variables, as in `all x. a = b` and `all y. b = c`, then
`transitive X Y` proves `all x. a = c`. To chain instances of them
instead, instantiate them, as in `transitive X[t] Y[t]`.

The property that a relation `R` is transitive is `is_transitive(R)` in
`Relation.pf` (see [Reflexive](#reflexive)).

## True (Formula) {#true}

```deduce-grammar
atomic_term ::= "true"
```

There's not much to say about `true`. It's true!
Proving `true` is easy. Just use a period.

```{.deduce^#true_example}
theorem true_example: true
proof
  .
end
```

## Two-Column Proof {#two-column-proof}

```deduce-grammar
proof ::= two_column
two_column ::= "Given" ":" ne_term_list two_column_body
    | two_column_body
two_column_body ::= "Prove" ":" term row_list
    | row_list
row_list ::= row
    | row row_list
row ::= ROW_NUMBER term reason
atomic_proof ::= INT                                   // a row number
atomic_proof ::= DECIMAL                               // a nested row number, such as 2.1
```

A two-column proof is the Statement | Reason format of a high school
geometry course. It is a proof, so it can stand wherever a proof can:
as the whole proof of a theorem, after `arbitrary` and `assume`, as the
reason of a `have`, or in a `case` of `cases` or `induction`.

```{.deduce^#two_column_example}
theorem two_column_example: all P:bool, Q:bool. if P and Q then Q and P
proof
  arbitrary P:bool, Q:bool
  assume given
  Given: P and Q
  Prove: Q and P
  1. P        by given
  2. Q        by given
  3. Q and P  by (2, 1)
end
```

* A row `4. P by reason` proves its statement `P` with its reason, which
  can be any proof. It is `have` with the label `4`. Each row starts
  a line, with no space between the number and the period.
* A reason cites row 4 as `4`, as in `apply sas_congruence to 2, 3, 1`.
  A row can only cite the rows above it.
* The last row proves the goal: as for `conclude`, its statement must
  be the goal or a formula that implies it.
* `Prove: Q` is optional. It states the goal, and Deduce checks that it
  implies the goal, as for [`conclude`](#conclude).
* `Given: G1, ..., Gn` is optional. It restates givens that are already
  in scope (it does not introduce them), and Deduce checks that each
  one is a given, as for [`recall`](#recall). After `assume given`
  for the premise `if A and B then ...`, write `Given: A and B`. After
  `assume a: A` and `assume b: B`, write `Given: A, B`.
* An error in the reason of row 4 begins with `row 4:`.

The reason of a row can be a two-column proof of its own. Number its
rows `2.1.`, `2.2.`, and so on inside the reason of row 2 (to any
depth: `2.1.3.`), and cite them as `2.1`. A row inside can cite the
rows of the outer table above it. A row numbered `2.1.` must be in the
reason of row 2, or Deduce reports where it belongs. An inner table may
also start again at `1.`; then its `1` hides the outer row `1`.

```{.deduce^#two_column_nested_example}
theorem two_column_nested_example: all T:type, A:Set<T>, B:Set<T>, C:Set<T>, x:T.
  if x ∈ A - B and C ⊆ B then not (x ∈ C)
proof
  arbitrary T:type, A:Set<T>, B:Set<T>, C:Set<T>, x:T
  assume prem: x ∈ A - B and C ⊆ B
  1. x ∈ A and not (x ∈ B)   by replace member_diff_equal in conjunct 0 of prem
  2. not (x ∈ C)             by {
       assume xC: x ∈ C
       2.1. x ∈ B            by apply (expand operator ⊆ in conjunct 1 of prem) to xC
       2.2. false            by apply (conjunct 1 of 1) to 2.1
     }
end
```

A two-column proof desugars into `have`s:

```
Given: G1, ..., Gn       have _: G1 and ... and Gn by recall G1, ..., Gn
Prove: Q                 conclude Q by {
1. P1 by r1                have 1: P1 by r1
...                        ...
k. Pk by rk                have k: Pk by rk
                           k
                         }
```

Row `2.1` is `have` with a label that the rows after it, in the same
reason, can cite as `2.1`.

`deduce.py --two-column` prints every theorem of a checked file as a
two-column table, and `deduce.py --two-column html` as an HTML table.
Each `have` is a row, and the steps at the front of a reason are
indented rows under it.

```
Theorem two_column_example
  Given: P and Q
  Prove: Q and P

  Statement  | Reason
  -----------+-------
  1. P       | given
  2. Q       | given
  3. Q and P | 2, 1
```

## Type {#type}

```deduce-grammar
type ::= "bool"                                        // type of a Boolean
type ::= "type"                                        // the universe of types
type ::= identifier                                    // type of a union or type alias
type ::= identifier "<" type_list ">"                  // type of a generic union or type alias
type ::= "[" type "]"                                  // type of an array
type ::= "[" type "]" "!"                              // experimental mutable-array type
type ::= "@" IDENT "<" type_list ">" FIELDACCESS       // associated type of a concept instance
type ::= "fn" type_params_opt type_list "->" type      // type of a function 
type ::= "fn" type_params_opt "(" type "," type_list ")" "->" type   // parenthesized multi-arg form
type ::= "fn" "<" identifier_list ">" "where" "{" where_constraints "}" type_list "->" type  // with a where clause
type ::= "(" type ")"
```

A type classifies the values a term may produce, such as `bool`,
`UInt`, `List<UInt>`, or `fn UInt -> bool`.

The mutable-array form `[T]!` is currently parser-only and requires
`--experimental-imperative`.

## Type Alias (Statement) {#type-alias}

```deduce-grammar
statement ::= visibility "type" IDENT type_params_opt "=" type
```

The `type` statement defines a type alias. A type alias may be
parameterized, so aliases can also be used as type operators.

```{.deduce^#type_alias_example}
type Truth = bool

define id_truth : fn Truth -> Truth = fun x { x }

union Box<T> {
  box(T)
}

type Id<T> = T
type BoxOf<T> = Box<Id<T>>

define boxed_true : BoxOf<Truth> = box(true)
```

## Type List {#type-list}

```deduce-grammar
type_list ::= type
type_list ::= type "," type_list
```

A type list is a comma-separated list of one or more types.


## Type Parameters {#type-parameters}

```deduce-grammar
type_params_opt ::= ε
type_params_opt ::= "<" identifier_list ">"
```

Specifies the type parameters of a generic union, type alias, or generic
function.


## Union (Statement) {#union}

```deduce-grammar
statement ::= visibility "union" union_member mutual_union_list
union_member ::= IDENT type_params_opt "{" constructor_list "}"
mutual_union_list ::= ε
mutual_union_list ::= mutual_union mutual_union_list
mutual_union ::= "and" union_member
constructor_list ::= ε
constructor_list ::= constructor constructor_list
constructor ::= IDENT
constructor ::= IDENT "(" type_list ")"
```

The `union` statement defines a new type whose values are created by
invoking one of the constructors declared inside the union. A union may
declare zero constructors (an empty `{ }` body); the resulting type is
uninhabited, and a value of it can be eliminated by a case-free `switch`.

Example:

The following union statement defines a `Tree` type that has two kinds
of nodes, `Leaf` nodes with zero children and `Internal` nodes with
two children. We create a three-node tree `T3` by using the
constructors `Leaf` and `Internal` to create the nodes.

```{.deduce^#union_example}
union Tree {
  Leaf(UInt)
  Internal(Tree, UInt, Tree)
}

/*
            5
           / \
          4   7
*/
define T1 : Tree = Leaf(4)
define T2 : Tree = Leaf(7)
define T3 : Tree = Internal(T1, 5, T2)
```

### Unions that mention each other

A union may mention only itself and the types declared above it. Unions
that mention each other are declared together: the first with `union`,
each of the others with `and`. Each union of the group has its own type
parameters, and the visibility in front of `union` applies to all of
them. For example, an expression may contain a statement, and a
statement may contain an expression:

```{.deduce^#union_group_example}
union Expr {
  num(UInt)
  plus(Expr, Expr)
  block(Stmt, Expr)
}
and Stmt {
  skip
  print_(Expr)
}

define E1 : Expr = block(print_(num(1)), plus(num(2), num(3)))
```

The unions of a group need different names and different constructor
names. Functions on them call each other
([mutually recursive functions](#mutually-recursive-functions)), and
proofs about them use [induction on several types at once](#induction-on-several-types-at-once).

## Unsigned Integer (Type) {#unsigned-integer}

```deduce-grammar
atomic_term ::= unsigned_integer
```

An unsigned integer literal is a sequence of one or more digits.
`UInt` is Deduce's type of natural numbers (0, 1, 2, ...). The
operations on unsigned integers and theorems about them are in
`UInt.thm`.

Whole-number division `÷`, typed `./.`, rounds down, and `%` is the
remainder: `7 ÷ 2 = 3` and `7 % 2 = 1`. Dividing by zero gives zero. The
operator `/` is exact division: `7 / 2` is the
[rational number](#rational-number) `7/2`. A `UInt` mixes with the other
kinds of number, and the answer is the wider kind: `n + -5` is an `Int`,
and `n / 2 + x` with `x : Rat` is a `Rat` (see
[Mixing Numbers](#numbers-mix)). The literal `2` is always a `UInt`.

```{.deduce^#uint_division_example}
assert 7 ÷ 2 = 3
assert 7 ./. 2 = 3
assert 7 % 2 = 1
assert 7 / 2 = 7/2
assert 7 ÷ 0 = 0
```

Square roots and logarithms round down, so that they stay in `UInt`:
`sqrt(n)` is the largest `m` with `m * m ≤ n`, and for a base `2 ≤ b`
and `0 < n`, `log(b, n)` is the largest `k` with `b ^ k ≤ n`. The
one-argument `log(n)` is the logarithm to the base 2
(`uint_log_base_two`). If `b < 2` or `n = 0` then `log(b, n) = 0`.

```{.deduce^#uint_sqrt_log_example}
assert sqrt(17) = 4
assert log(7, 50) = 2
assert log(1000) = 9

theorem sqrt_ten: sqrt(10) = 3
proof
  apply uint_sqrt_unique[10, 3] to ., .
end

theorem log_seven_fifty: log(7, 50) = 2
proof
  apply uint_log_base_unique[7, 50, 2] to ., ., .
end
```

## Variable List {#variable-list}

```deduce-grammar
variable_list ::= ε
variable_list ::= ne_variable_list
ne_variable_list ::= identifier
ne_variable_list ::= identifier "," ne_variable_list
ne_variable_list ::= identifier ":" type
ne_variable_list ::= identifier ":" type "," ne_variable_list
```

A comma-separated list of variable declarations. Each variable may
optionally be annotated with its type. A `variable_list` may be empty
(as in the parameter list of a nullary `fun` statement), whereas a
`ne_variable_list` (used for the parameters of a `fun`/`λ` term) must
declare at least one variable.

## View (Statement) {#view}

```deduce-grammar
statement ::= visibility "view" IDENT type_params_opt "{" "source" type "target" type "into" identifier "out" identifier "roundtrip" identifier view_inverse_opt "}"
view_inverse_opt ::= ε
view_inverse_opt ::= "inverse" identifier
```

A `view` declaration describes how to pattern match on a value through
another union type. The `source` is the type being viewed, and the
`target` is the union type whose constructors may appear in the
recursive function cases. The `into` function converts from the source
type to the target type, and the `out` function converts a target value
back to a source value.

The `roundtrip` name must refer to a theorem that proves:

```
all v:Target. into(out(v)) = v
```

For a generic view, the theorem must quantify the type parameters
first:

```
all T:type, v:Target<T>. into(out(v)) = v
```

Deduce checks that the `into` and `out` functions have the expected
types, that the `roundtrip` theorem proves the expected formula, and,
when present, that the `inverse` theorem proves the reverse formula.
The optional `inverse` name must refer to a theorem that proves the
opposite direction:

```
all x:Source. out(into(x)) = x
```

For a generic view, the theorem must quantify the type parameters
first. If the `inverse` line is omitted, the opposite direction is not
required. This allows a view to forget representation details while
still presenting a complete pattern-matching interface.

The view name can be used wherever a type is expected. In ordinary type
positions it stands for the view's source type. When it appears as the
first parameter type of a `recursive` function, Deduce checks the cases
against the view's target constructors instead of the source
representation's constructors. If a view includes an `inverse` theorem,
ordinary term-level `switch` can also use the view's target constructors.
Proof-level `switch` and `induction` can use the same case shape when the
type's proof machinery supports it.

A `recursive` function over a view calls itself on the fields of
`into(x)` that have the source type, so it needs a theorem, declared
with [`decreasing`](#decreasing), that shows such recursion terminates.

Each case `C(xs)` of the view stands for the source value `out(C(xs))`.
`expand f` unfolds a call `f(a)` when `a` has the form of one of these
values. For UInt, whose case `suc(m)` stands for `1 + m`, `f(1 + n)` takes
the case `suc(m)` with `m := n`, and so does `f(5)`, with `m := 4`. A call
whose argument is a variable doesn't unfold. Do a case split with
`induction` or `switch` first.

The following example defines a simple predecessor view for a unary
number type, then uses the normal `recursive` syntax to recurse
through that view.

```{.deduce^#view_example}
union Unary {
  UZero
  USucc(Unary)
}

union UnaryView {
  ViewZero
  ViewSucc(Unary)
}

fun unary_into(n:Unary) {
  switch n {
    case UZero { ViewZero }
    case USucc(p) { ViewSucc(p) }
  }
}

fun unary_out(v:UnaryView) {
  switch v {
    case ViewZero { UZero }
    case ViewSucc(p) { USucc(p) }
  }
}

theorem unary_roundtrip: all v:UnaryView. unary_into(unary_out(v)) = v
proof
  arbitrary v:UnaryView
  switch v {
    case ViewZero { evaluate }
    case ViewSucc(p) { evaluate }
  }
end

theorem unary_inverse: all n:Unary. unary_out(unary_into(n)) = n
proof
  arbitrary n:Unary
  switch n {
    case UZero { evaluate }
    case USucc(p) { evaluate }
  }
end

view UnaryPred {
  source Unary
  target UnaryView
  into unary_into
  out unary_out
  roundtrip unary_roundtrip
  inverse unary_inverse
}

theorem unary_pred_decreasing: all P:fn Unary -> bool.
  if (all x:Unary. if (all p:Unary. if unary_into(x) = ViewSucc(p) then P(p))
                   then P(x))
  then all n:Unary. P(n)
proof
  arbitrary P:fn Unary -> bool
  assume step
  induction Unary
  case UZero {
    apply step[UZero] to {
      arbitrary p:Unary
      assume eq: unary_into(UZero) = ViewSucc(p)
      conclude false by evaluate in eq
    }
  }
  case USucc(n) assume IH {
    apply step[USucc(n)] to {
      arbitrary p:Unary
      assume eq: unary_into(USucc(n)) = ViewSucc(p)
      have n_p: n = p by injective ViewSucc evaluate in eq
      conclude P(p) by replace n_p in IH
    }
  }
end

decreasing UnaryPred by unary_pred_decreasing

recursive unary_length(UnaryPred) -> UInt {
  unary_length(ViewZero) = 0
  unary_length(ViewSucc(p)) = 1 + unary_length(p)
}

theorem unary_length_two: unary_length(USucc(USucc(UZero))) = 2
proof
  expand 3*unary_length.
end
```

In the example above, `unary_length` has type `fn Unary -> UInt`, and
the recursive call
`unary_length(p)` is allowed because the `ViewSucc` case binds
`p : Unary`. `unary_pred_decreasing` shows that `unary_length`
terminates.

## Visibility {#visibility}

```deduce-grammar
visibility ::= ε
visibility ::= "public"
visibility ::= "private"
visibility ::= "opaque"
```

The visibility of a statement controls how the defined name can be
used outside of the current module.

* The default visibility is `public`, which means the name can be freely used outside the current module.
* A `private` name cannot be mentioned outside of the current module.
* An `opaque` name can be mentioned in other modules but it cannot be expanded (via the `expand` or `evaluate` statements). The constructors of an `opaque` union are always private.


## Where Clause {#where-clause}

```deduce-grammar
where_constraints ::= where_constraint
where_constraints ::= where_constraint "," where_constraints
where_constraint ::= concept_ref
where_constraint ::= type "=" type
```

A where clause, written `where { ... }` after the variables of an
`all`, a generic function, or an `arbitrary`, requires the types to
model the listed concepts, such as `where { Container<C> }`.

A constraint `σ = τ` is a same-type constraint. It makes two types the
same in the scope of the where clause:

```
theorem transfer: all C:type, D:type
    where { Container<C>, Container<D>,
            @Container<C>.Elem = @Container<D>.Elem }.
  all c:C. get(@Container<D>.put(get(c))) = get(c)
```

Here an element taken out of a `C` can be put into a `D`. A constraint
can relate the `all`'s own type variables and the associated types of
the where clause's instances, to each other or to other types
(`T = S`, `@Container<C>.Elem = bool`). Type equality is a congruence,
so `S = T` also makes `Container<S>` and `Container<T>` one instance,
with one `Elem`. Types bound outside the `all` are fixed: in
`all S:type. all T:type where { S = bool }. P`, the constraint is an
error. `arbitrary` must repeat the constraints, and using the formula
checks them: `transfer<A, B>` needs the models of `Container<A>` and
`Container<B>` to give `Elem` the same type.

Functions and parameterized models can have same-type constraints too.
A call computes a type parameter that a constraint determines from the
others, and checks the constraints at the models it finds:

```
fun move<C, D> where { Container<C>, Container<D>,
                       @Container<C>.Elem = @Container<D>.Elem } (c:C) {
  @Container<D>.put(get(c))
}

define moved : List<bool> = move(pair(true, false))
```

A where clause on an `all` formula over types restricts the types to
those that satisfy some [concepts](#concept):

```
theorem zero_zero: all T:type where { Monoid<T> }. (zero:T) + zero = zero
proof
  arbitrary T:type where { Monoid<T> }
  add_zero[zero]
end
```

**Proving.** `arbitrary` repeats the where clause. In the rest of the
proof, the operations of the concepts (and of the concepts they
refine) can be used at `T`, and their theorems are givens, under the
names the concepts use (`add_zero` above).

A where clause may name a concept more than once, as in
`where { Monoid<T>, Monoid<U> }`. Then the member names are
overloaded: `+` and `zero` are resolved by type, as overloaded
functions are, and a theorem name such as `add_zero` stands for each
instance's theorem. The concepts' theorem names also add to the
overloads of any theorem of the same name outside the where clause,
rather than hiding it. A use of the name picks the theorem that fits:
by the types of its arguments (`add_zero[x]` with `x:T`), by the goal
it proves (the first that proves it), or, in `replace`, by the first
that rewrites. If several fit the arguments with different results,
Deduce reports the ambiguity; give an argument's type, as in
`add_zero[(zero:T)]`.

**Using.** Instantiate the type with `<` and `>`. Deduce finds the
model of each concept at that type, passes the model's operations,
and uses the model's theorems for the concept's. The operations of a
non-opaque model then unfold, so the result is about the type's own
functions:

```
theorem bor_false_false: bor(false, false) = false
proof
  zero_zero<bool>
end
```

The types can also be left out: then Deduce tries the theorem at each
type that the models in scope allow, and uses the one that fits. It
fits by the goal it proves, by the types of its arguments, or, in
`replace`, by what it rewrites:

```
theorem bor_false_false: bor(false, false) = false
proof
  zero_zero
end
```

If more than one type fits the arguments with different results,
Deduce reports the ambiguity; give the types, as in `zero_zero<bool>`.

Inside the proof of a where formula, the where clause is the model of
its concepts (and of the concepts they refine), so another where
theorem can be used at the clause's types. It takes the clause's
operations, and the clause's theorems stand in for the model's. The
clause's model comes before any other model of the same concept
instance:

```
theorem zero_zero_zero: all T:type where { Monoid<T> }.
  (zero:T) + (zero + zero) = zero
proof
  arbitrary T:type where { Monoid<T> }
  replace zero_zero<T>
  zero_zero<T>
end
```

**Qualified members.** `@C<T>.m` names the member `m` of the concept
instance `C<T>`, in a term (an operation) or a proof (a theorem):

```deduce-grammar
atomic_term ::= "@" atomic_term "<" type_list ">"
atomic_proof ::= "@" IDENT "<" type_list ">" FIELDACCESS
```

Inside a where clause that names `C<T>`, it is the clause's member, which
picks one instance when the clause names a concept more than once:

```
theorem qualified_in_where: all T:type, U:type where { Monoid<T>, Monoid<U> }.
  @Monoid<U>.zero + @Monoid<U>.zero = @Monoid<U>.zero
proof
  arbitrary T:type, U:type where { Monoid<T>, Monoid<U> }
  @Monoid<U>.add_zero[@Monoid<U>.zero]
end
```

Elsewhere it is the member of the model of `C<T>` in scope: an
operation unfolds to the model's definition (unless the model is
opaque), and a theorem is the concept's theorem at the model's
operations, e.g. `@Monoid<bool>.add_zero` proves
`all x:bool. bor(x, false) = x`.

An operator member is named with `operator`, as elsewhere:
`@Monoid<bool>.operator+(true, false)` is `bor(true, false)`.

**Functions.** A generic `fun`, `recursive`, or `recfun` function may
have a where clause after its type parameters (a `recfun`'s
`terminates` proof is also in the scope of the where clause, so the
concepts' theorems are among its givens). In its body, the operations
of the concepts can be used at the type parameters:

```
recursive msum<T> where { Monoid<T> } (List<T>) -> T {
  msum(empty) = zero
  msum(node(x, xs)) = x + msum(xs)
}
```

The where clause is part of the function's type,
`fn <T> where { Monoid<T> } List<T> -> T`. Instantiating the type
parameters, explicitly as in `@msum<bool>` or implicitly as in the call
`msum([false, true])`, passes the operations of the models in scope at
those types (here `Monoid<bool>`); it is an error if there is no such
model. The result is an ordinary function, of type
`fn List<bool> -> bool`, so `@msum<bool>` can be passed to `map`. Inside
a where formula or proof, or the body of a function with a where
clause, the clause provides the models, so theorems about the function
are stated under a matching where clause:

```
theorem msum_single: all T:type where { Monoid<T> }. all x:T.
  msum(node(x, empty)) = x
proof
  arbitrary T:type where { Monoid<T> }
  arbitrary x:T
  expand 2*msum
  add_zero[x]
end
```

This follows System F^G: a generic function with a where clause takes
the concepts' operations as extra parameters, and instantiating it
passes them, so goals and error messages don't show them. As for where
theorems, `expand` and evaluation unfold the operations of a model only
where the model is not opaque. Using the function depends only on its
type and the models in scope, not on its body.

A where formula means `all T:type. all ops. if axioms then P`, where
`ops` are the concepts' operations and `axioms` their theorems, so it
adds nothing to the logic. A theorem with a where clause is checked
once, in its own module; using it needs only the models in scope where
it is used.

When a type satisfies a concept through two paths of refinement, both
paths must reach the same model; otherwise instantiating is an error.

<!--
```{.deduce^file=Reference.pf} 
import UInt
import Int
import List
import Set
import String
import MultiSet
import Maps
import Pair
import Option
import BigO
import Rat
import Real
import Triangle
import Ring
import Linear

<<function_length_example>>
<<algebra_nonlinear_example>>
<<all_example_bool>>
<<all_example_intro>>
<<all_example_elim>>
<<and_example>>
<<and_example_intro>>
<<and_example_elim>>
<<apply_to_example>>
<<arbitrary_example>>
<<assert_example>>
<<assert_set_example>>
<<assume_example>>
<<list_example>>
<<call_example>>
<<character_term_example>>
<<character_type_example>>
<<choose_example>>
<<conclude_example>>
<<conjunct_example>>
<<decreasing_example>>
<<define_example>>
<<define_term_example>>
<<define_proof_example>>
<<expand_example>>
<<expand_as_written_example>>
<<and_example_nested>>
<<cases_group_example>>
<<cases_union_example>>
<<expand_in_example>>
<<int_division_example>>
<<equations_example>>
<<equations_expand_example>>
<<if_then_else_example>>
<<induction_example>>
<<mutual_recursion_example>>
<<induction_joint_example>>
<<union_group_example>>
<<mutual_union_functions_example>>
<<induction_union_group_example>>
<<induction_by_k_example>>
<<induction_by_strong_example>>
<<injective_example>>
<<instantiate_proof_example>>
<<instantiate_example>>
<<mark_example>>
<<obtain_example>>
<<or_example>>
<<or_example_intro1>>
<<or_example_intro2>>
<<print_example>>
<<replace_example>>
<<replace_as_written_example>>
<<replace_in_example>>
<<set_term_example>>
<<set_builder_example>>
<<simplify_arith_if>>
<<simplify_with_if>>
<<simplify_auto>>
<<string_term_example>>
<<string_type_example>>
<<switch_example>>
<<switch_proof_list_example>>
<<switch_proof_example>>
<<switch_proof_uint_example>>
<<suffices_example>>
<<true_example>>
<<union_example>>
<<view_example>>
<<fun_interchange_example>>
<<generic_fun_example>>
<<contradiction_example>>
<<contradict_example>>
<<associative_example>>
<<bigo_example>>
<<extensionality_example>>
<<function_term_example>>
<<print_area>>
<<generic_example>>
<<geometry_notation_example>>
<<implicit_reasoning_example>>
<<int_example>>
<<option_example>>
<<pair_example>>
<<postulate_example>>
<<rational_example>>
<<real_example>>
<<equal_mixed_example>>
<<numbers_mix_example>>
<<recfun_replicate_example>>
<<mark_expand_example>>
<<suffices_omitted_example>>
<<trace_example>>
<<type_alias_example>>
<<two_column_example>>
<<two_column_nested_example>>
<<uint_sqrt_log_example>>
<<uint_division_example>>
```
-->
