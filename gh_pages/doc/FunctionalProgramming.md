# Programming in Deduce

Deduce supports the following language features:

* [Import](#import)
* [Definitions](#definitions)
* [Printing Values](#printing-values)
* [Functions](#function-statement)
* [Unions and Switch](#unions-and-switch)
* [Generic Unions](#generic-unions)
* [Lists](#lists)
* [Switch](#switch)
* [Booleans, Conditionals, and Assert](#booleans-conditionals-and-assert)
* [Recursive Functions](#recursive-functions)
* [Views](#views)
* [Generic Functions](#generic-functions)
* [Inline Functions (Lambdas)](#inline-functions-lambdas)
* [Higher-order Functions](#higher-order-functions)
* [Pairs](#pairs)

The following subsections describe each of these features.
There are several [exercises](#exercises) at the end 
that you can use to check your understanding.

## Import

The `import` declaration makes available the contents of another
Deduce file in the current file. For example, you can import the
library for unsigned integer arithmetic (in `lib/UInt.pf`) as follows

```{.deduce^#ImportUInt}
import UInt
```

## Definitions

The `define` feature of Deduce associates a name with a value.
The following definitions associate the name `five` with the
natural number `5`, and the name `six` with the natural
number `6`.

```{.deduce^#five_six}
define five = 2 + 3
define six : UInt = 1 + five
```

Optionally, the type can be specified after the name, following a
colon.  In the above, `six` holds a natural number, so its type is
`UInt`.

Numeric literals such as `5` and `12` have type `UInt`.

## Printing Values

You can ask Deduce to print a value to standard output using the
`print` statement.


```{.deduce^#print_five}
print five
```

The output is `5`.


## Function (Statement)

A function statement starts `fun`, followed by the function name, the
parameter names and their types (comma separated and enclosed in
parentheses), then the body of the function (enclosed in braces).  For
example, the following creates a function for computing the area of a
rectangle.


```{.deduce^#area}
fun area(h:UInt, w:UInt) {
  h * w
}
```

To call a function, apply it to the appropriate number and type of
arguments.


```{.deduce^#print_area}
print area(3, 4)
```

The output is `12`.


## Unions and Switch

The `union` feature of Deduce defines a type whose values are created
by one or more constructors.  A union definition specifies a name for
the union type and its body specifies the name of each constructor and
its parameter types. For example, we define the following union to
represent a linked-list of natural numbers.

```{.deduce^#UIntList}
union UIntList {
  Empty
  Node(UInt, UIntList)
}
```

We can then construct values of type `UIntList` using the constructors
`Empty` and `Node`.  To create a linked-list whose elements are
`1` and `2`, write:

```{.deduce^#NL12}
define NL12 = Node(1, Node(2, Empty))
```

Unions may be recursive: a constructor may include a parameter type
that is the union type, e.g., the `UIntList` parameter of `Node`. 

## Generic Unions

Unions may be generic: one can parameterize a union
with one or more type parameters. For example, we generalize linked
lists to any element types as follows.

```{.deduce^#List}
union List<T> {
  empty
  node(T, List<T>)
}
```

Constructing values of a generic union looks the same as for a regular
union. Deduce figures out the type for `T` from the types of
the constructor arguments.

```{.deduce^#L12}
define L12 = node(1, node(2, empty))
```

## Lists

The file `List.pf` includes the union type we defined
[above](#generic-unions) as well as operations on lists and theorems
about them. Deduce provides shorthand notation for lists where:

- `[]` is shorthand for `empty`
- `[1]` is shorthand for `node(1, empty)`
- `[1, 2]` is shorthand for `node(1, node(2, empty))`
- etc.

## Switch

You can branch on a value of union type using `switch`. For example,
the following `front` function returns the first element of a `UIntList`. Here
we give an explicit type annotation for the `front` function. The type
of a function starts with `fn`, followed by the parameter types, then
`->`, and finally the return type.

```{.deduce^#front}
import Option
 
fun front(ls : UIntList) {
  switch ls {
    case Empty { @none<UInt> }
    case Node(x, ls') { just(x) }
  }
}
```

The output of 

```{.deduce^#print_front}
print front(NL12)
```

is `just(1)`.

The `switch` compares the discriminated value with the
constructor pattern of each `case` and when it finds a match,
it initializes the pattern variables from the parts of the
discriminated value and then evaluates the branch associated with the
`case`.

If you forget a `case` in a `switch`, Deduce will tell
you. For example, if you try the following:

```{.deduce^#broken_front}
fun broken_front(ls : UIntList) {
  switch ls { 
    case Empty { @none<UInt> } 
  }
}
```

Deduce responds with

```
this switch is missing a case for: Node(UInt,UIntList)
```


## Booleans, Conditionals, and Assert

Deduce includes the values `true` and `false` of type
`bool` and the usual boolean operations such as `and`,
`or`, and `not`.  Deduce also provides an if-then-else
term that branches on the value of a boolean. For example, the
following if-then-else term is evaluates to `7`.

```{.deduce^#print7}
print (if true then 7 else 5+6)
```

The `assert` statement evaluates a term and reports an
error if the result is `false`. For example, the following
`assert` does nothing because the term evaluates to
`true`.

```{.deduce^#assert_if_true}
assert (if true then 7 else 5+6) = 7
```


## Recursive Functions

Recursive functions in Deduce are somewhat special to make sure they
always terminate.

* The first parameter of the function must be a union.
* The function definition must include a clause for every constructor in the union.
* The first argument of every recursive call must be a sub-part of the current constructor of the union.

A recursive function begins with the `recursive` keyword, followed by
the name of the function, then the parameters types and the return
type. For example, here's the definition of a `len` function for
lists of natural numbers.

```{.deduce^#lenUIntList}
recursive len(UIntList) -> UInt {
  len(Empty) = 0
  len(Node(n, next)) = 1 + len(next)
}
```

There are two clauses in the body. The clause for `Empty` says
that its length is `0`.  The clause for `Node` says that
its length is one more than the length of the rest of the linked list.
Deduce approves of the recursive call `len(next)` because
`next` is part of `Node(n, next)`.

Recursive functions may have more than one parameter but pattern
matching is only supported for the first parameter. For example, here
is the `app` function that combines two linked lists.

```{.deduce^#app}
recursive app(UIntList, UIntList) -> UIntList {
  app(Empty, ys) = ys
  app(Node(n, xs), ys) = Node(n, app(xs, ys))
}
```

If you need to pattern match on a parameter that is not the first, you
can use a `switch` statement. For example, the following `zip`
function (defined in `List.pf`) combines two lists into a single list
of pairs. The function is defined by two clauses that pattern match on
the first parameter. However, `zip` also needs to match on the second
parameter `ys`, which is accomplished with a `switch` statement.

```{.deduce^#zip_example}
recursive zip<T,U>(List<T>, List<U>) -> List< Pair<T, U> > {
  zip(empty, ys) = []
  zip(node(x, xs'), ys) =
    switch ys {
      case empty { [] }
      case node(y, ys') { node(pair(x,y), zip(xs', ys')) }
    }
}
```

### Functions that call each other

Sometimes one recursive function is not enough. For example, in the
following tree each node holds a number and a list of children.

```{.deduce^#rose_tree}
union RTree {
  rnode(UInt, List<RTree>)
}
```

To count the nodes of a tree, we need to count the nodes in a list of
trees, and to do that we need to count the nodes of each tree in the
list. So we define two functions together: the first with `recursive`
and the second with `and`. Each one may call the other.

```{.deduce^#rose_tree_size}
recursive size(RTree) -> UInt {
  size(rnode(x, ts)) = 1 + size_all(ts)
}
and size_all(List<RTree>) -> UInt {
  size_all(empty) = 0
  size_all(node(t, ts')) = size(t) + size_all(ts')
}

assert size(rnode(1, [rnode(2, []), rnode(3, [rnode(4, [])])])) = 4
```

Deduce approves of the call `size_all(ts)` because `ts` is part of
`rnode(x, ts)`, and of `size(t)` and `size_all(ts')` because `t` and
`ts'` are parts of `node(t, ts')`. The entry for
[recursive functions](./Reference.md#recursive-function) in the
reference manual says more, including how to prove theorems about such
functions.

### Unions that mention each other

A union may mention only itself and the types declared above it. When
two unions mention each other, such as the expressions and statements
of a small programming language, declare them together: the first with
`union` and the second with `and`.

```{.deduce^#expr_stmt}
union Expr {
  num(UInt)
  plus(Expr, Expr)
  block(Stmt, Expr)
}
and Stmt {
  skip
  print_(Expr)
}
```

A function on expressions that looks inside the statements of a block
needs a function on statements, and the other way around, so the two
functions are defined together too.

```{.deduce^#expr_stmt_count}
recursive count_e(Expr) -> UInt {
  count_e(num(n)) = 0
  count_e(plus(a, b)) = count_e(a) + count_e(b)
  count_e(block(s, e)) = count_s(s) + count_e(e)
}
and count_s(Stmt) -> UInt {
  count_s(skip) = 0
  count_s(print_(e)) = 1 + count_e(e)
}

assert count_e(block(print_(num(1)), block(print_(num(2)), num(3)))) = 2
```

The function `count_e` counts the `print_` statements inside an
expression. Deduce approves of the call `count_s(s)` because `s` is part
of `block(s, e)`, and of `count_e(e)` because `e` is part of
`print_(e)`.

## Views

A recursive function normally recurses by matching directly on the
constructors of its first argument. A `view` lets you present a
different union of cases for that argument. This is useful when the
real representation is hidden, or when the representation is efficient
but not the shape you want users to program against.

A view has a source type, a target union type, a function from source
to target, a function back from target to source, and a theorem proving
that every target value survives the round trip through the source.
After the view is declared, the view name can be used wherever a type is
expected. In the first parameter type of a `recursive` function, the
view also lets the function recurse by matching on the target
constructors. The resulting function still accepts values represented by
the source type.

Here is a small view that exposes a unary number as either zero or a
successor, then uses that view to define `replicate`.

```{.deduce^#unary_view}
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

recursive replicate<T>(UnaryPred, T) -> List<T> {
  replicate(ViewZero, x) = []
  replicate(ViewSucc(p), x) = node(x, replicate(p, x))
}
```

The theorem `unary_roundtrip` is part of the declaration: Deduce checks
that it proves `unary_into(unary_out(v)) = v`. The optional `inverse`
line names and checks the reverse equation, such as
`unary_out(unary_into(n)) = n`; omit it when a view intentionally hides
details of the source representation.

A `recursive` function over a view also needs a theorem, declared with
`decreasing`, that shows the function terminates. `replicate` calls
itself on the `p` of `ViewSucc(p)`, so the theorem proves `P(x)` from
`P(p)` for each `p` with `unary_into(x) = ViewSucc(p)`. With P(x) =
"`replicate` terminates on x", it shows that `replicate` terminates on
every x.

## Generic Functions

Deduce supports generic functions, both recursive and non-recursive.
For example, we can generalize the recursive `length` to work on lists
with any element type as follows.

```{.deduce^#length}
recursive length<E>(List<E>) -> UInt {
  length(empty) = 0
  length(node(n, next)) = 1 + length(next)
}
```

The following `head` function is an example of a generic non-recursive
function.

```{.deduce^#head}
fun head<T>(ls: List<T>) {
  switch ls {
    case empty { @none<T> }
    case node(x, ls') { just(x) }
  }
}
```

Calling a generic function is just like calling a normal function,
most of the time. For example, the following invokes the
generic `length` function on an argument of type `List<UInt>`
and Deduce figures out that the type parameter `E` must be `UInt`.

```{.deduce^#apply_length}
assert length([42]) = 1
```

However, there are times when there is not enough information for
Deduce to determine the type parameters of a generic. For example,
both the `length` function and the `empty` constructor are generic, so
Deduce cannot figure out what type of list is being constructed in the
following.


```{.deduce}
assert length([]) = 0
```

Deduce responds with the error:

```
Cannot infer type arguments for
	[]
Please make them explicit.
```

The solution is to explicitly instantiate either `empty` or `length`.
The syntax starts with `@`, followed by the generic entity, and finishes
with the type arguments surrounded by `<` and `>`. Here's the 
example again with the explicit instantiation.

```{.deduce^#apply_length_empty}
assert length(@[]<UInt>) = 0
```


## Inline Functions (Lambdas)

The `fun` keyword you saw in [Function (Statement)](#function-statement)
also has an *inline* form that is just an expression, useful wherever a
function value is needed (e.g. on the right-hand side of a `define` or
as an argument to a higher-order function). The inline form starts with
`fun`, followed by the parameter list, then the body in braces.

```{.deduce^#double_lambda}
define double = fun n:UInt { 2 * n }
assert double(3) = 6
```

The inline form differs from the `fun` statement form in a few ways:

* There is **no function name**, and the parameter list is **not enclosed
  in parentheses**. Multiple parameters are separated by commas:
  `fun h:UInt, w:UInt { h * w }`.
* A type annotation on each parameter is required when Deduce cannot
  otherwise infer the parameter types. So the standalone form
  `define is_even = fun n { n % 2 = 0 }` is rejected, while either of the
  following works because the function's type is already known from context:

```{.deduce^#is_even_lambda}
define is_even : fn UInt -> bool = fun n { n % 2 = 0 }
assert is_even(4)
assert not is_even(5)
```

* The Greek letter `λ` may be used in place of `fun`.

Inline functions are most often used as arguments to
[higher-order functions](#higher-order-functions); the
[`remove_if` exercise](#remove-elements-from-a-list) below is an example.


## Higher-order Functions

Functions may be passed as parameters to a function and they may be
returned from a function. For example, the following function checks
whether every element of a list satisfies a predicate.

```{.deduce^#all_elements}
recursive all_elements<T>(List<T>, fn T->bool) -> bool {
  all_elements(empty, P) = true
  all_elements(node(x, xs'), P) = P(x) and all_elements(xs', P)
}
```

The list higher-order functions in `List.pf` put the list before the
function argument: `map(xs, f)`, `filter(xs, P)`, `foldr(xs, u, c)`,
and `foldl(xs, u, c)`. This differs from the order used in languages
such as Haskell, where examples are often written with the function
first, such as `map f xs` or `foldr f z xs`. When translating those
examples to Deduce, move the list to the first argument position.

## Pairs

Pairs are defined as a `union` type:

```{.deduce^#Pair}
union Pair<T,U> {
  pair(T,U)
}
```

The file `Pair.pf` includes the above definition and several
operations on pairs, such as `first` and `second`.


## Exercises

### Sum the Elements in a List

Define a function named `sum` that adds up all the elements of a `List<UInt>`.

```{.deduce^#test_sum}
define L13 = [1, 2, 3]
assert sum(L13) = 6
```

### Inner Product

Define a function named `dot` that computes the inner product of two `List<UInt>`.

```{.deduce^#test_dot}
define L46 = [4, 5, 6]
assert dot(L13,L46) = 32
```

### Last Element in a List

Define a generic function named `last` that returns the last element
of a `List<E>`, if there is one. The return type should be `Option<E>`.
(`Option` is defined in the file `Option.pf`.)

```{.deduce^#test_last}
assert last(L13) = just(3)
```

### Remove Elements from a List

Define a generic function named `remove_if` that removes elements
from a list if they satisfy a predicate. So `remove_if` should have two
parameters: (1) a `List<E>` and (2) a function whose parameter is `E` 
and whose return type is `bool`.

```{.deduce^#test_remove_if}
assert remove_if(L13, fun x {x ≤ 1}) = [2, 3]
```

### Non-empty Lists and Average

Define a `union` type named `NEList` for non-empty list.  Design the
alternatives in the `union` carefully to make it impossible to create
an empty list.

Define a function named `average` that computes the mean of a
non-empty list and check that it works on a few inputs.
Whole-number division `÷` (typed `./.`, as in `7 ÷ 2 = 3`) is defined
in `UInt.pf`; `/` gives the exact average as a fraction (a `Rat`, as in
`7 / 2`, which is `7/2`).

<!--
```{.deduce^file=FunctionalProgramming.pf}
<<ImportUInt>>
<<five_six>>
<<print_five>>
<<area>>
<<print_area>>
<<UIntList>>
<<NL12>>
<<List>>
<<L12>>
<<front>>
<<print_front>>
<<print7>>
<<assert_if_true>>
<<lenUIntList>>
<<app>>
<<unary_view>>
<<length>>
<<apply_length>>
<<apply_length_empty>>
<<head>>
<<double_lambda>>
<<is_even_lambda>>
<<all_elements>>
<<Pair>>
<<zip_example>>
<<rose_tree>>
<<rose_tree_size>>
<<expr_stmt>>
<<expr_stmt_count>>

/* Unchecked on purpose: broken_front shows an error, and the
   test_* blocks need the reader's answers to the exercises.
<<broken_front>>
<<test_sum>>
<<test_dot>>
<<test_last>>
<<test_remove_if>>
*/
```
-->
