# Standard Library

This section provides links to the theorems defined in the Deduce standard library along with the source files for the Deduce standard library.

Only the top-level module files (such as `UInt.pf`) are listed below. Each module may be split internally across several private helper files (for example, `UIntAdd.pf`, `UIntMult.pf`, ...) that are publicly imported from the main module file; users should import the module by its top-level name.

The modules are grouped into [Numbers](#numbers); [Lists, Sets, and Maps](#lists-sets-and-maps); [Logic and Algorithms](#logic-and-algorithms); and plane geometry, which has its own page: the [Geometry Library](./StdlibGeometry.md).
Every public name in these files is also listed, with its documentation, in the [Deduce Reference](./Reference.md).

## Numbers

- ([`UInt.thm`](../lib/UInt.thm), [`UInt.pf`](../lib/UInt.pf)): Unsigned integers (natural numbers).
  Square roots and logarithms round down: `sqrt(17) = 4`, `log(1000) = 9`
  (base 2), and `log(7, 50) = 2` (base 7).
  `uint_summation(k, s, f)` is the sum `f(s) + ... + f(s + k - 1)` and
  `uint_product(k, s, f)` the product of the same terms, with
  `uint_summation_zero`, `uint_summation_next`
  (`uint_summation(1 + n, s, f) = uint_summation(n, s, f) + f(s + n)`),
  `uint_product_zero` and `uint_product_next`.
  For a case split on a small range, `uint_less_cases` says if `x < k`
  then `cases_below(k, x)`, which for a literal `k` the auto rules write
  out: with `h: x < 3`, `cases apply uint_less_cases to h` has the cases
  `x = 0`, `x = 1` and `x = 2`.
  `Even(n)` and `Odd(n)` are defined with `some` (`Even(n)` is
  `some m:UInt. n = 2 * m`); `uint_even_mod` (`Even(n) = (n % 2 = 0)`) and
  `uint_odd_mod` (`Odd(n) = (n % 2 = 1)`) are auto rules on literals, so
  `assert Odd(7)` computes and `.` proves `Odd(7)`.
  `prime(n)` says `2 ≤ n` and the only divisors of `n` are `1` and `n`;
  `is_prime(n)` tests it by trial division, and `uint_prime_is_prime`
  (`prime(n) = is_prime(n)`) is an auto rule on literals, so
  `assert prime(7)` computes and `evaluate` proves `prime(7)`; pass
  `is_prime` as a function, as in `filter(xs, is_prime)`.
- ([`Int.thm`](../lib/Int.thm), [`Int.pf`](../lib/Int.pf)): Integers.
  `Even` and `Odd` on literals compute too (`int_even_abs`, `int_odd_abs`):
  `assert Odd(-7)`. `int_mult_div_cancel` (if `+0 < n` then
  `(n * y) ÷ n = y`) and `int_mult_div_cancel_right` are conditional auto
  rules, so `.` proves `(+2 * y) ÷ +2 = y`. A `UInt` mixes with an `Int`
  (`2 + -5 = -3`, `n < i`, `max(i, n)`); the auto rules `int_add_uint_int`,
  `int_less_int_uint`, and so on write the `UInt` as `pos(n)`.
- ([`Rat.thm`](../lib/Rat.thm), [`Rat.pf`](../lib/Rat.pf)): Rational numbers.
  Dividing whole numbers with `/` gives a rational: `3/4 + 1 = 7/4`
  (whole-number division is `÷`, typed `./.`). A decimal is an exact
  rational: `0.75` is `3/4`. A rational mixes with a whole number, and the
  answer is a rational: `x / 2`, `x + 1`, `x < 1`, `x = 0`; the auto rules
  `rat_div_rat_uint` (`x / n = x / rat(n)`) and so on write the whole
  number with `rat(n)`, an integer as a rational.
  The representation is canonical, so `=` is equality of rationals.
  Division by zero gives zero: `1/0 = 0` and `x / 0 = 0`.
  `x ^ k` is the power with a `UInt` exponent `k`; `rat_pow_pos` says if
  `0 < x` then `0 < x ^ k`.
  A `UInt` embeds as `rat(n) = rat(pos(n))` (`rat_uint_int`, an auto rule
  on literals, so `rat(0) = rat(+0)` by `.`), with
  `rat_uint_add` (`rat(m + n) = rat(m) + rat(n)`) and `rat_uint_mult`.
  `rat_summation(k, s, f)` is the sum `f(s) + ... + f(s + k - 1)` of
  rationals, with `rat_summation_zero` and `rat_summation_next`
  (`rat_summation(1 + n, s, f) = rat_summation(n, s, f) + f(s + n)`).
- ([`Real.thm`](../lib/Real.thm), [`Real.pf`](../lib/Real.pf)): Real numbers,
  axiomatized as a real closed field. All assumptions are in
  [`RealAxioms.pf`](../lib/RealAxioms.pf). A real mixes with a `UInt`,
  an `Int`, or a `Rat`, and the answer is a real: `r / 2`, `r + 1/2`,
  `r + 0.5` (the auto rules `real_div_real_uint` and so on). Elsewhere
  write `real(n)` for an integer and `real(q)` for a rational, e.g.
  `real(1/2)`; concrete arithmetic on these is computed
  automatically, and a `UInt` literal is the `Int` one:
  `real(2) = real(+2)` by `.` (`real_uint_int`). `x ^ k` is the power with a `UInt` exponent `k`. `python deduce.py --postulates file.pf` lists the
  axioms a file depends on.

## Lists, Sets, and Maps

- ([`List.thm`](../lib/List.thm), [`List.pf`](../lib/List.pf)): Lists.
  Higher-order list functions use collection-first order:
  `map(xs, f)`, `filter(xs, P)`, `foldr(xs, u, c)`, and
  `foldl(xs, u, c)`.
  - `concat(xss)` flattens a list of lists and `concat_map(xs, f)`
    concatenates `f(x)` for each `x`:
    `concat([[1, 2], [3]]) = [1, 2, 3]`. Theorems: `concat_append`,
    `contains_concat`, `concat_map_append`, `concat_map_concat`,
    `contains_concat_map`
    (`contains(concat_map(xs, f), y) = (some x:T. contains(xs, x) and contains(f(x), y))`),
    and the product rule `length_concat_map`: if `length(f(x)) = k` for
    every `x` in `xs`, then `length(concat_map(xs, f)) = length(xs) * k`
    (likewise `length_concat`).
  - `contains_map`:
    `contains(map(xs, f), y) = (some x:T. contains(xs, x) and f(x) = y)`.
  - `product(xs, ys)` is the Cartesian product, the list of all
    `pair(x, y)` with `x` in `xs` and `y` in `ys`:
    `product([1, 2], [3, 4]) = [pair(1, 3), pair(1, 4), pair(2, 3), pair(2, 4)]`.
    Theorems: `length_product`
    (`length(product(xs, ys)) = length(xs) * length(ys)`) and
    `contains_product`
    (`contains(product(xs, ys), pair(x, y)) = (contains(xs, x) and contains(ys, y))`).
  - `all_of(xs, p)` and `any_of(xs, p)` test whether every (some)
    element satisfies `p`: `all_of([2, 4], fun x:UInt { x % 2 = 0 })`.
    Theorems: `all_of_append`, `any_of_append`, `all_of_contains`
    (`all_of(xs, p) = (all x:T. if contains(xs, x) then p(x))`),
    `any_of_contains`
    (`any_of(xs, p) = (some x:T. contains(xs, x) and p(x))`), and
    `not_all_of`
    (`(not all_of(xs, p)) = any_of(xs, fun x:T { not p(x) })`).
  - `count(xs, x)` is the number of occurrences of `x` in `xs`:
    `count([1, 2, 1], 1) = 2`. Theorems: `count_append`,
    `count_less_equal_length`, `contains_count`
    (`contains(xs, x) = (0 < count(xs, x))`), and `count_length_filter`
    (`count(xs, x) = length(filter(xs, fun y:T { y = x }))`). To count
    the elements that satisfy a predicate `p`, write
    `length(filter(xs, p))`.
  - `maximum(xs)` is the largest element of a `List<UInt>`, and 0 for
    the empty list: `maximum([3, 1, 4]) = 4`. Theorems:
    `maximum_append`, `maximum_upper_bound`
    (if `contains(xs, x)` then `x ≤ maximum(xs)`), `maximum_less_equal`
    (if every element of `xs` is at most `m`, then `maximum(xs) ≤ m`),
    and `contains_maximum`
    (if `not (xs = [])` then `contains(xs, maximum(xs))`).
  - `replicate(n, x)` is the list of `n` copies of `x`:
    `replicate(3, 7) = [7, 7, 7]`. Theorems: `length_replicate`
    (`length(replicate(n, x)) = n`), `replicate_add`, `contains_replicate`
    (`contains(replicate(n, x), y) = (0 < n and x = y)`), and
    `count_replicate` (`count(replicate(n, x), x) = n`).
  - `perms(xs)` is the list of all permutations of `xs`, and
    `insertions(ys, x)` the list of all ways to insert `x` into `ys`:
    `perms([1, 2]) = [[1, 2], [2, 1]]`,
    `insertions([1, 2], 0) = [[0, 1, 2], [1, 0, 2], [1, 2, 0]]`.
    Theorems: `length_perms_node`
    (`length(perms(node(x, xs))) = (1 + length(xs)) * length(perms(xs))`),
    `length_perms_member` and `mset_of_perms` (each list in `perms(xs)`
    has the length and the multiset of elements of `xs`),
    `length_insertions` (`length(insertions(ys, x)) = 1 + length(ys)`),
    `length_insertions_member`, and `mset_of_insertions`.
  - `range(a, b)` is the list of numbers from `a` up to, but not
    including, `b`: `range(2, 5) = [2, 3, 4]`, and `range(5, 2) = []`.
    Theorems: `length_range` (`length(range(a, b)) = b ∸ a`) and
    `contains_range` (`contains(range(a, b), x) = (a ≤ x and x < b)`).
    `range(a, b)` is `interval(b ∸ a, a)`, where `interval(n, a)` lists
    the `n` numbers `a`, `a + 1`, ... (`interval(3, 5) = [5, 6, 7]`);
    for a proof by induction on `n`, use `length_interval`,
    `contains_interval`
    (`contains(interval(n, a), x) = (a ≤ x and x < a + n)`), and
    `interval_add`
    (`interval(m + n, a) = interval(m, a) ++ interval(n, a + m)`).
  - `no_dup(xs)` says that no element occurs twice in `xs`, and
    `dedup(xs)` removes the duplicates, keeping the first occurrence of
    each element: `dedup([1, 2, 1, 3]) = [1, 2, 3]`. Theorems:
    `contains_dedup` (`contains(dedup(xs), x) = contains(xs, x)`),
    `no_dup_dedup`, `dedup_no_dup` (if `no_dup(xs)` then
    `dedup(xs) = xs`), `no_dup_append`, `no_dup_filter`,
    `no_dup_remove_all`, `no_dup_range`, and `no_dup_interval`. Also
    `contains_filter`
    (`contains(filter(xs, p), x) = (contains(xs, x) and p(x))`),
    `contains_remove_all`
    (`contains(remove_all(xs, y), x) = (contains(xs, x) and not (x = y))`),
    and `remove_all_not_contains`.
  - The pigeonhole principle, `pigeonhole`: if every element of `xs` is
    in `ys` and `length(ys) < length(xs)`, then `not no_dup(xs)`. It
    follows from `no_dup_length_less_equal`: if `no_dup(xs)` and every
    element of `xs` is in `ys`, then `length(xs) ≤ length(ys)`. Also
    `no_dup_length_equal` (two duplicate-free lists with the same
    elements have the same length), `length_remove` (if
    `contains(ys, z)` then `1 + length(remove(ys, z)) = length(ys)`),
    and `contains_remove`.
  - Inclusion-exclusion, `inclusion_exclusion`: if `xs`, `ys`, `us`,
    and `vs` have no duplicates, `us` has the elements of `xs` or `ys`,
    and `vs` has the elements of both, then
    `length(us) + length(vs) = length(xs) + length(ys)`. For example,
    `us` can be `dedup(xs ++ ys)` and `vs` can be
    `filter(xs, fun x:T { contains(ys, x) })`.
  - The number of elements of a set, `has_card(A, n)`: some list without
    duplicates has the members of `A` and has length `n`. It computes on
    listed sets, so `has_card({1, 2} ∪ {2, 3}, 3)` and
    `has_card(𝒫({1, 2, 3}), 8)` are proved by `.`. Also
    `has_card_unique` (if `has_card(A, n)` and `has_card(A, m)` then
    `n = m`), `has_card_empty`, `has_card_insert`,
    `has_card_union_disjoint` (disjoint sets with `m` and `n` elements
    have a union with `m + n`), `has_card_image` (an injective image has
    as many elements), `has_card_subset` (a subset of a finite set is
    finite), `has_card_power_set_insert_not_member` (the subsets are
    counted by halving, so `has_card(𝒫({1, 2, 3, 4, 5}), 32)` is quick),
    `set_of_map`, `no_dup_map`, and
    `member_set_of_contains` (`(y ∈ set_of(xs)) = contains(xs, y)`).
    `set_of` of a list is the set listing the same elements, so
    `set_of([1, 2, 2]) = {2, 1}` is proved by `.` (auto rules `set_of_nil`
    and `set_of_insert`).
- ([`String.thm`](../lib/String.thm), [`String.pf`](../lib/String.pf)): Characters and strings.
  A `Char` wraps its code point (`'a'` is `char(97)`) and a `String` is
  a `List<Char>` (`"ab"` is `['a', 'b']`), so the list functions and
  theorems apply to strings.
  Characters are ordered by code point and strings alphabetically
  (`<`, `≤`). Also `is_digit` and `digit_value` on characters, and
  `is_prefix`, `is_suffix`, and `is_substring` on lists of any type.
- ([`Set.thm`](../lib/Set.thm), [`Set.pf`](../lib/Set.pf)): Sets, with
  `∪`, `∩`, `-`, `complement(A)`, `⊆`, `⊊` (proper subset), `x ∉ A` (for
  `not (x ∈ A)`), `A \ B` (another way to write `A - B`), the power set
  `𝒫(A)` (also `power_set(A)`), the image `image(A, f)`, `filter(A, P)`,
  `union_of(A, F)` (the union of the sets `F(x)` for `x ∈ A`), the
  set-builder forms `{x ∈ A | P}`, `{f(x) | x ∈ A}` and
  `{x / y | x ∈ X, y ∈ Y}` that stand for them, and the Cartesian product
  `A × B` (ASCII `A .x. B`); membership in each simplifies
  automatically, so `4 ∉ {1, 2, 3}` and `{1} ∈ 𝒫({1, 2})` are proved by
  `.`, and so are `image({1, 2, 3}, fun x:UInt { 2 * x }) = {2, 4, 6}`
  and `𝒫({1, 2}) = {{}, {1}, {2}, {1, 2}}`. Laws: `complement_union`, `complement_intersect`,
  `diff_union`, `diff_intersect`, the distributive laws, `subset_trans`, ...
- ([`MultiSet.thm`](../lib/MultiSet.thm), [`MultiSet.pf`](../lib/MultiSet.pf)): Multisets
- ([`Maps.thm`](../lib/Maps.thm), [`Maps.pf`](../lib/Maps.pf)): Functional maps
- ([`Relation.thm`](../lib/Relation.thm), [`Relation.pf`](../lib/Relation.pf)):
  Properties of a relation `R : fn T, T -> bool`: `is_reflexive(R)`,
  `is_symmetric(R)`, `is_transitive(R)`, `is_antisymmetric(R)`,
  `is_equivalence(R)`, `is_partial_order(R)`, and
  `is_reflexive_on(A, R)` for a set `A`; with `converse(R)`,
  `rel_compose(R, S)` and the relations `equal_rel`, `empty_rel` and
  `total_rel`. Unfold a property with `expand is_symmetric`. For a name
  with several definitions, write the type:
  `@is_reflexive<UInt>(divides)`.
- ([`Function.thm`](../lib/Function.thm), [`Function.pf`](../lib/Function.pf)):
  Properties of a function `f : fn T -> U`: `is_injective(f)`,
  `is_onto(f)`, `is_bijective(f)`, and `is_onto_on(f, A, B)` for sets
  `A` and `B`; with the laws of composition `g ∘ f`.
- ([`Option.pf`](../lib/Option.pf)): Optional values
- ([`Pair.pf`](../lib/Pair.pf)): Pairs. `first(pair(a, b))` simplifies
  to `a` and `second(pair(a, b))` to `b` automatically.

## Logic and Algorithms

- ([`Base.thm`](../lib/Base.thm), [`Base.pf`](../lib/Base.pf)): Base proofs about propositional and predicate logic,
  among them disjunctive syllogism (`or_not` drops the left disjunct,
  `or_not_right` the right one) and the classical quantifier negations
  `not_all_some` and `not_some_all`, instantiated with the predicate:
  `apply not_all_some[fun n:UInt { n < 5 }] to h`.
- ([`BigO.thm`](../lib/BigO.thm), [`BigO.pf`](../lib/BigO.pf)): Big-O asymptotic analysis on `fn UInt -> UInt`,
  with the classes `O_1`, `O_log`, `O_sqrt`, `O_n`, `O_n_log_n`,
  `O_n_sqrt_n`, `O_n2`, `O_n3`, and `O_2pow_n`, and the change of base for
  logarithms (`bigo_log_base_change`).
- ([`Counting.thm`](../lib/Counting.thm), [`Counting.pf`](../lib/Counting.pf)):
  The factorial `factorial(n)`, e.g. `factorial(5) = 120`, with
  `factorial_zero`, `factorial_suc` (`factorial(1 + n) = (1 + n) * factorial(n)`)
  and `factorial_pos` (`0 < factorial(n)`).
  The number of arrangements `perm(n, r)` of `r` out of `n` things,
  n!/(n − r)! and `0` if `r > n`, e.g. `perm(5, 2) = 20`, with
  `perm_zero`, `perm_suc` (`perm(1 + n, 1 + r) = (1 + n) * perm(n, r)`),
  `perm_suc_right`, `perm_self` (`perm(n, n) = factorial(n)`), `perm_less`
  and `perm_factorial` (if `r ≤ n` then `perm(n, r) * factorial(n ∸ r) = factorial(n)`).
  The binomial coefficient `binomial(n, k)`, "n choose k", e.g.
  `binomial(5, 2) = 10`, computed as `perm(n, k) ÷ factorial(k)`, so
  `assert binomial(52, 5) = 2598960` is fast. Theorems: `binomial_zero`,
  `binomial_pascal` (Pascal's rule
  `binomial(1 + n, 1 + k) = binomial(n, k) + binomial(n, 1 + k)`),
  `binomial_one`, `binomial_less`, `binomial_self`,
  `binomial_factorial_perm` (`binomial(n, k) * factorial(k) = perm(n, k)`)
  and `binomial_factorial` (if `k ≤ n` then
  `binomial(n, k) * factorial(k) * factorial(n ∸ k) = factorial(n)`).
  The Fibonacci numbers `fib(n)` (0, 1, 1, 2, 3, 5, ...) and the Lucas
  numbers `lucas(n)` (2, 1, 3, 4, 7, ...), computed in `n` additions, with
  `fib_zero`, `fib_one` and `fib_add_two` (`fib(2 + k) = fib(1 + k) + fib(k)`),
  and likewise `lucas_zero`, `lucas_one` and `lucas_add_two`; prove
  facts about them with these theorems, by (strong) induction.
- ([`Graph.thm`](../lib/Graph.thm), [`Graph.pf`](../lib/Graph.pf)):
  Finite graphs. `graph([1, 2, 3], [pair(1, 2), pair(2, 3)])` lists the
  vertices and the undirected edges; a walk is the list of its vertices,
  such as `[1, 2, 3]`. Definitions: `adjacent`, `neighbors`, `degree`,
  `is_simple`, `is_walk`, `is_trail`, `is_path`, `is_path_from(G, p, u, v)`,
  `is_circuit`, `is_cycle`, `has_cycle`, `connected(G, u, v)`,
  `is_connected`, `components` and `is_tree`. They all compute on a
  simple graph that lists its vertices and edges, so
  `assert is_tree(G)` works. `all_paths`, `paths_between`, `all_trails`,
  `all_circuits` and `all_cycles` list the walks of each kind, for
  example to find a longest one; `contains_all_paths` and the like say
  that the lists are complete.
  Theorems: `walk_to_path`, `path_is_trail`, `connected_reflexive`,
  `connected_symmetric`, `connected_transitive`, `two_paths_cycle`,
  `cycle_two_paths`, `tree_unique_paths`, `tree_edges` (a tree with `n`
  vertices has `n - 1` edges), `connected_edges_tree` and `handshake`
  (the degrees add up to twice the number of edges).
  A directed graph is `digraph(V, E)`, with `successors`, `predecessors`,
  `in_degree`, `out_degree`, `is_directed_walk` and `is_directed_path`. A
  rooted tree is a directed graph with edges from parent to child, with
  `is_rooted_tree`, `root_of`, `parent_of`, `children_of`, `leaves_of`,
  `vertex_depth`, `vertex_height`, `tree_depth`, `is_full_tree` and
  `is_perfect_tree`.
- ([`WellFounded.thm`](../lib/WellFounded.thm), [`WellFounded.pf`](../lib/WellFounded.pf)):
  The concept `WellFounded` of well-founded orders, whose `<` admits
  strong induction. A [`recfun`](./Reference.md#recfun)'s
  measure decreases along the `<` of a model of it; `UInt` has a
  model.
- ([`Algebra.thm`](../lib/Algebra.thm), [`Algebra.pf`](../lib/Algebra.pf)): The
  [concepts](./Reference.md#concept) `AddCommGroup`,
  `OrderedAddCommGroup`, and `OrderedQVectorSpace` (an ordered abelian
  group with scaling by rationals), with models for `Rat` and `Real`,
  and `CommSemiring` (a commutative semiring that reads integer
  constants, with powers `x ^ k` for a `UInt` exponent `k`), with models for `UInt`, `Int`, `Rat`, and `Real`,
  `CommRing`, with models for `Int`, `Rat`, and `Real`, and `Field`
  (a commutative ring with `inv` and `/` that reads fraction
  constants), with models for `Rat` and `Real`. Prove a theorem once under
  `where { OrderedQVectorSpace<T> }` and use it at `Rat` or `Real`.
- ([`Ring.thm`](../lib/Ring.thm), [`Ring.pf`](../lib/Ring.pf)): Ring
  normalization for the [`algebra`](./Reference.md#algebra)
  tactic: it proves an equation whose sides are equal as polynomials
  over any type that models `CommSemiring`, such as
  `(x + y) * (x + y) = x * x + 2 * x * y + y * y`, and, over
  any type that models `Field`, whose sides are equal as fractions when
  the denominators are nonzero, such as `x / y * y = x`.
- ([`Linear.thm`](../lib/Linear.thm), [`Linear.pf`](../lib/Linear.pf)): The
  certificates of the [`algebra`](./Reference.md#algebra) tactic,
  and the concept `LinearArith` (an `OrderedQVectorSpace` with a
  positive `unit`) of the types it works at, with models for `Rat` and
  `Real`. For linear arithmetic over the integers, the concept
  `DiscreteOrderedSemiring` (a `CommSemiring` with a total order in
  which `x < y` gives `x + one ≤ y`), with models for `UInt` and `Int`.

## Geometry

The plane geometry library is on its own page: [Geometry Library](./StdlibGeometry.md).
