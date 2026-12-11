
## Naming Convention for Theorems

* Theorem names are all lowercase, with words separated by underscore.
* The first word is the type, e.g. `uint`.
* The second word is the main function or operator, e.g. `add`.
* The third word is the second function or operator, if applicable.
* The rest of the name is descriptive.

### Geometry theorems with a textbook name

In the geometry library (`Point.pf` through `InscribedAngle.pf`, and
`Trapezoid.pf`, `IsoscelesTrapezoid.pf`, `Proportion.pf`,
`CircleSegments.pf`, `Arc.pf`, `CircleAngles.pf`, `ArcLength.pf`), a theorem
that a high-school geometry textbook names (a theorem, postulate, corollary,
or converse) uses that name, in lowercase snake_case, instead of the
type-first convention: `vertical_angles_theorem`, `sas_congruence`,
`cpctc`, `pythagorean_theorem_converse`, `parallel_postulate`. A two-column
proof's "Reason" is then the theorem's own name, so there are no separate
reason-name aliases. Statements use the textbook notation (`∠ABC ≅ ∠DEF`,
`m∠ABC = 90°`, `△ABC ∼ △DEF`, `L ∥ M`; see "Geometry Notation" in
gh_pages/doc/Reference.md).

* The triangle congruence and similarity criteria are named after their
  letters, whether the textbook calls them a postulate or a theorem:
  `sss_congruence`, `sas_congruence`, `asa_congruence`, `aas_congruence`,
  `hl_congruence`, `aa_similarity`, `sas_similarity`, `sss_similarity`.
* A converse stated separately ends in `_converse`. When one theorem states
  both directions as an equation, it takes the theorem's name.
* A postulate split into parts adds a word for each later part:
  `ruler_postulate` and `ruler_postulate_onto`.
* Helper and coordinate lemmas follow the type-first convention above
  (`point_dist2_dot`, `triangle_rotate`, `quad_rotate`).
* The properties of congruence and similarity are named after the
  textbook: `reflexive_property_of_segment_congruence`,
  `symmetric_property_of_angle_congruence`,
  `transitive_property_of_triangle_congruence`,
  `symmetric_property_of_triangle_similarity`, and so on. They are
  theorems, not `auto` rules: a symmetry rule
  `(seg(A, B) ≅ seg(C, D)) = (seg(C, D) ≅ seg(A, B))` rewrites
  forever, transitivity is not an equation, and a reflexive rule
  `(seg(A, B) ≅ seg(A, B)) = true` would make `cpctc` drop the shared
  side of two triangles and renumber the parts after it.

## Module Files

A module is the top-level file with the module's name (for example, `UInt.pf`).
Larger modules are split internally across several helper files (for example,
`UIntDefs.pf`, `UIntAdd.pf`, `UIntMult.pf`, ...) that are `public import`-ed
from the main module file. Each helper file begins with `module UInt`, which
makes it internal to `UInt`: only files of module `UInt` may import it, and
`import UIntDefs` anywhere else is an error (#1412). The prelude imports only
the top-level files.

A module that only another module should use can be declared private to it with
`private module M in P`. Then only files of `P` may import `M`, never publicly,
and `M` is not in the prelude. `Nat` is private to `UInt` this way (#1412):
UInt uses it to define numerals and to prove its laws, and every other module
uses `UInt`.

When you add a new top-level module here, also add it to the user-facing list
in `gh_pages/doc/StandardLib.md`. See `docs/knowledge-base/what-to-update.md`.

