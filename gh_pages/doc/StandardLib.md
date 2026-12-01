# Standard Library

This section provides links to the theorems defined in the Deduce standard library along with the source files for the Deduce standard library.

Only the top-level module files (such as `UInt.pf`) are listed below. Each module may be split internally across several private helper files (for example, `UIntAdd.pf`, `UIntMult.pf`, ...) that are publicly imported from the main module file; users should import the module by its top-level name.

- ([`Algebra.thm`](../lib/Algebra.thm), [`Algebra.pf`](../lib/Algebra.pf)): The
  [concepts](./Reference.md#concept-statement) `AddCommGroup`,
  `OrderedAddCommGroup`, and `OrderedQVectorSpace` (an ordered abelian
  group with scaling by rationals), with models for `Rat` and `Real`,
  and `CommSemiring` (a commutative semiring that reads integer
  constants, with powers `x ^ k` for a `UInt` exponent `k`), with models for `UInt`, `Int`, `Rat`, and `Real`,
  `CommRing`, with models for `Int`, `Rat`, and `Real`, and `Field`
  (a commutative ring with `inv` and `/` that reads fraction
  constants), with models for `Rat` and `Real`. Prove a theorem once under
  `where { OrderedQVectorSpace<T> }` and use it at `Rat` or `Real`.
- ([`Angle.thm`](../lib/Angle.thm), [`Angle.pf`](../lib/Angle.pf)): Angle
  measures. Write `deg(n)` for n degrees (an `Int` or a `Rat`), e.g.
  `deg(+90)` or `deg(frac(+45, 2))`. Angles can be added, negated,
  subtracted, scaled by a rational (`frac(+1, 2) * a`), and compared;
  concrete arithmetic on `deg` values is computed automatically.
  `Angle` models `LinearArith`, so the
  [`algebra`](./Reference.md#algebra-proof) tactic proves linear facts
  about angles, such as that supplements of the same angle are equal.
  `degrees(a)` is the number of degrees in `a`, a `Real`
  (`degrees(deg(+90)) = real(+90)` automatically), for formulas that mix
  angles with lengths.
- ([`AngleMeasure.thm`](../lib/AngleMeasure.thm), [`AngleMeasure.pf`](../lib/AngleMeasure.pf)):
  Angle measure, for coordinate geometry. `m_angle(A, B, C)` is the
  measure of angle ABC, an `Angle` from `deg(+0)` to `deg(+180)`,
  computed from the coordinates; `angle_interior(D, A, B, C)`,
  `right_angle`, `angle_congruent`, `angle_bisects`, `complementary`,
  `supplementary`, `linear_pair`, and `vertical_angles` are defined
  from it. Theorems include the
  Protractor Postulate (`protractor_postulate`, `protractor_postulate_unique`),
  the Angle Addition Postulate (`angle_addition_postulate`), the Linear Pair
  Postulate (`linear_pair_postulate`), the Vertical Angles Theorem
  (`vertical_angles_theorem`), that an angle is right exactly when its sides
  are perpendicular (`angle_right_perpendicular`), the Reflexive,
  Symmetric, and Transitive Properties of Angle Congruence
  (`reflexive_property_of_angle_congruence`,
  `symmetric_property_of_angle_congruence`,
  `transitive_property_of_angle_congruence`), that angles with
  the same dot product and cross products of the same absolute value
  have equal measures (`angle_measure_dot_cross`), doubling an angle
  (`angle_measure_double`: if the dot and cross products of ∠DEF are a
  positive multiple of those of the square of ∠ABC, read as a complex
  number, then m∠DEF = 2 m∠ABC when ∠ABC is at most 90°, and twice its
  supplement when it is at least 90°), that a degenerate
  angle measures 0° or 180° (`angle_measure_collinear`), and that P and Q
  are on opposite sides of a line exactly when segment PQ meets it
  (`plane_separation_postulate_crossing`). The measure rests on four
  postulates about a private function `arg` (the angle of a vector),
  listed at the top of the file.
- ([`Arc.thm`](../lib/Arc.thm), [`Arc.pf`](../lib/Arc.pf)): Arcs and
  the angles they measure. `arc_measure(A, B, P, c)` is the measure of
  the arc AB of circle c that does not contain the point P of c: the
  central angle m∠AOB, or 360° - m∠AOB when P and the center O are on
  opposite sides of AB. Theorems: the Arc Addition Postulate
  (`arc_addition_postulate`), the two arcs AB add up to 360°
  (`arc_measure_opposite`), the Congruent Corresponding Chords Theorem
  (chords are congruent exactly when their central angles are,
  `congruent_corresponding_chords_theorem`, and minor arcs exactly when
  their chords are, `congruent_arcs_theorem`), an inscribed angle is
  half its intercepted arc (`inscribed_angle_theorem_arc`), and the
  angle between a tangent and a chord is half its intercepted arc
  (`tangent_chord_angle_theorem_arc`, and with the central angle,
  `tangent_chord_angle_theorem`, `tangent_chord_angle_theorem_same_side`).
- ([`ArcLength.thm`](../lib/ArcLength.thm), [`ArcLength.pf`](../lib/ArcLength.pf)):
  Circumference, arc length, and sector area. `π` is postulated, with
  3 < π < 4 (`pi_bounds`); these are the only postulates, and no other
  module imports this one. `circumference(c)` is 2πr, `circle_area(c)`
  is πr², `arc_length(A, B, P, c)` is (m / 360°) · 2πr and
  `sector_area(A, B, P, c)` is (m / 360°) · πr² for the arc measure m.
  Theorems: the Circumference Formula (C = πd, `circumference_formula`),
  the Arc Length Formula (`arc_length_formula`), the Area of a Sector
  Formula (`sector_area_formula`, and `sector_area_arc_length`: ½ r ·
  arc length), arc lengths add (`arc_length_addition`), the two arcs AB
  make up the circumference (`arc_length_opposite`), and an arc is at
  most the circumference (`arc_length_range`).
- ([`Base.thm`](../lib/Base.thm), [`Base.pf`](../lib/Base.pf)): Base proofs about propositional and predicate logic
- ([`Between.thm`](../lib/Between.thm), [`Between.pf`](../lib/Between.pf)):
  Betweenness, segments, rays, and the ruler, for coordinate geometry.
  `between(A, B, C)` says that B is strictly between A and C (so the
  three points are distinct and collinear), `on_segment(P, A, B)` that
  P is A, B, or between them, and `on_ray(P, A, B)` that P is on
  segment AB or B is between A and P. `seg_bisector(L, A, B)` says that
  the line L passes through the midpoint of AB. `ruler(A, B, P)` is the
  coordinate of P on the ruler with A at 0 and B at `dist(A, B)`.
  Theorems include the Segment Addition Postulate and its converse
  (`segment_addition_postulate`, `segment_addition_postulate_converse`, and `seg_add`: B is
  on segment AC exactly when AB + BC = AC), the Ruler Postulate
  (`ruler_postulate`, `ruler_postulate_onto`), the Point Plotting Theorem (`point_plotting_theorem`,
  `point_plotting_theorem_unique`), that exactly one of three distinct collinear
  points is between the other two (`between_trichotomy`,
  `between_unique`), opposite rays (`ray_opposite`), and the
  definition of midpoint (`seg_midpoint_iff`).
- ([`BigO.thm`](../lib/BigO.thm), [`BigO.pf`](../lib/BigO.pf)): Big-O asymptotic analysis on `fn UInt -> UInt`
- ([`Circle.thm`](../lib/Circle.thm), [`Circle.pf`](../lib/Circle.pf)):
  Circles, for coordinate geometry. `circle(O, r)` is the circle with
  center O and radius r (`center(c)`, `radius(c)`); `on_circle(P, c)`,
  `inside_circle`, `outside_circle`, `chord(A, B, c)`,
  `diameter(A, B, c)`, `tangent_at(L, c, P)` (P is the only point of
  line L on c), `tangent(L, c)`, and `secant(L, c)` are defined from
  it. Theorems include that a tangent is perpendicular to the radius
  at the point of tangency and its converse
  (`circle_tangent_perpendicular`, `circle_perpendicular_tangent`),
  that the two tangent segments from a point are congruent
  (`tangent_segments_theorem`), that a line through the center
  perpendicular to a chord bisects it and its converse
  (`circle_chord_perpendicular_bisect`,
  `circle_chord_midpoint_perpendicular`), that chords are congruent
  exactly when they are equidistant from the center
  (`equidistant_chords_theorem`), and Thales' Theorem and its converse
  (`thales_theorem`, `thales_theorem_converse`).
- ([`CircleAngles.thm`](../lib/CircleAngles.thm), [`CircleAngles.pf`](../lib/CircleAngles.pf)):
  Angles formed by chords, secants, and tangents. The angle between two
  chords that meet inside a circle is half the sum of the intercepted
  arcs (`angles_inside_the_circle_theorem`), and an angle with its
  vertex outside the circle is half the difference of the intercepted
  arcs, for two secants, a secant and a tangent, or two tangents
  (`angles_outside_the_circle_theorem`,
  `angles_outside_the_circle_theorem_secant_tangent`,
  `angles_outside_the_circle_theorem_two_tangents`).
- ([`CircleSegments.thm`](../lib/CircleSegments.thm), [`CircleSegments.pf`](../lib/CircleSegments.pf)):
  Segments of chords, secants, and tangents. The power of a point: if a
  line through E meets a circle with center O and radius r at A and B,
  then EA · EB = |EO² - r²| (`circle_secant_power`). Hence the Segments
  of Chords Theorem (AE · EB = CE · ED, `segments_of_chords_theorem`),
  the Segments of Secants Theorem (`segments_of_secants_theorem`), and
  the Segments of Secants and Tangents Theorem (EA² = EC · ED,
  `segments_of_secants_and_tangents_theorem`).
- ([`InscribedAngle.thm`](../lib/InscribedAngle.thm), [`InscribedAngle.pf`](../lib/InscribedAngle.pf)):
  Angles in a circle. The Inscribed Angle Theorem: for a chord AB of a
  circle with center O and a point C of the circle, m∠ACB = ½ m∠AOB
  when C is on the same side of AB as O (or O is on AB)
  (`inscribed_angle_theorem`), and m∠ACB = 180° - ½ m∠AOB when C and O
  are on opposite sides (`inscribed_angle_theorem_opposite`). Also:
  inscribed angles on the same side of a chord are congruent
  (`circle_inscribed_congruent`), the opposite angles of an inscribed
  quadrilateral are supplementary (`inscribed_quadrilateral_theorem`),
  three distinct points of a circle are not collinear
  (`circle_not_collinear`), and a line meets a circle in at most two
  points (`circle_line_at_most_two`).
- ([`IsoscelesTrapezoid.thm`](../lib/IsoscelesTrapezoid.thm), [`IsoscelesTrapezoid.pf`](../lib/IsoscelesTrapezoid.pf)):
  Isosceles trapezoids. `isosceles_trapezoid(A, B, C, D)` is a trapezoid
  whose legs BC and DA are congruent. Theorems: the Isosceles Trapezoid
  Base Angles Theorem and its converse
  (`isosceles_trapezoid_base_angles_theorem`,
  `isosceles_trapezoid_base_angles_theorem_converse`) and the Isosceles
  Trapezoid Diagonals Theorem and its converse
  (`isosceles_trapezoid_diagonals_theorem`,
  `isosceles_trapezoid_diagonals_theorem_converse`).
- ([`Int.thm`](../lib/Int.thm), [`Int.pf`](../lib/Int.pf)): Integers
- ([`Linear.thm`](../lib/Linear.thm), [`Linear.pf`](../lib/Linear.pf)): The
  certificates of the [`algebra`](./Reference.md#algebra-proof) tactic,
  and the concept `LinearArith` (an `OrderedQVectorSpace` with a
  positive `unit`) of the types it works at, with models for `Rat` and
  `Real`.
- ([`Line.thm`](../lib/Line.thm), [`Line.pf`](../lib/Line.pf)): Lines
  of the plane, for coordinate geometry. `line(A, B)` is the line
  through the points `A` and `B`, and `on_line(P, L)` says that `P` is
  on `L`; the representation is private and canonical, so `=` on lines
  is equality of lines. `parallel(L, M)` and `perpendicular(L, M)`
  work for vertical lines too. Theorems include that two distinct
  points determine a unique line (`line_unique`), that P is on line AB
  exactly when A, B, P are collinear (`line_on_collinear`), and that
  AB ∥ CD and AB ⊥ CD exactly when `seg_cross(A, B, C, D)` and
  `seg_dot(A, B, C, D)`, the cross and dot products of the vectors AB
  and CD, are zero (`line_parallel_seg_cross`,
  `line_perpendicular_seg_dot`), or, for lines that are not vertical,
  when the slopes are equal or have product -1
  (`line_parallel_slope`, `line_perpendicular_slope`), and the
  Perpendicular Transversal Theorem (`perpendicular_transversal_theorem`).
  `same_side(P, Q, L)` and `opposite_sides(P, Q, L)` give the Plane
  Separation Postulate (`plane_separation_postulate`,
  `line_same_side_trans`, `line_opposite_sides_trans`,
  `line_same_opposite_sides`), and every line is `line(A, B)` for
  some distinct A and B (`line_points`).
- ([`List.thm`](../lib/List.thm), [`List.pf`](../lib/List.pf)): Lists.
  Higher-order list functions use collection-first order:
  `map(xs, f)`, `filter(xs, P)`, `foldr(xs, u, c)`, and
  `foldl(xs, u, c)`.
- ([`Maps.thm`](../lib/Maps.thm), [`Maps.pf`](../lib/Maps.pf)): Functional maps
- ([`MultiSet.thm`](../lib/MultiSet.thm), [`MultiSet.pf`](../lib/MultiSet.pf)): Multisets
- ([`Nat.thm`](../lib/Nat.thm), [`Nat.pf`](../lib/Nat.pf)): Natural numbers
- ([`Option.pf`](../lib/Option.pf)): Optional values
- ([`Pair.pf`](../lib/Pair.pf)): Pairs
- ([`Parallel.thm`](../lib/Parallel.thm), [`Parallel.pf`](../lib/Parallel.pf)):
  Parallel lines cut by a transversal, for coordinate geometry. With
  the transversal through A and C, the Same-Side Interior Angles
  (`same_side_interior_angles_theorem`), Corresponding Angles
  (`corresponding_angles_postulate`), and Alternate Exterior Angles
  (`alternate_exterior_angles_theorem`) theorems each say that AB ∥ CD
  exactly when the angles are supplementary or congruent, so they
  include their converses; `alternate_interior_angles`,
  `same_side_interior_angles`, `corresponding_angles`, and
  `alternate_exterior_angles` name the angle pairs. Also the Parallel Postulate in Playfair's
  form (`parallel_postulate`) and the Midsegment Theorem
  (`triangle_midsegment_theorem`).
- ([`Point.thm`](../lib/Point.thm), [`Point.pf`](../lib/Point.pf)): Points
  of the plane, for coordinate geometry. `point(x, y)` is the point
  with `Real` coordinates `x` and `y`, read back with `xcoord` and
  `ycoord`; the representation is private. `dist(A, B)` is the
  distance, `sqrt(dist2(A, B))`, and `dist2(A, B)` the squared
  distance, `midpoint(A, B)` the midpoint, `dot(O, A, B)` and
  `cross(O, A, B)` the dot and cross products of OA and OB,
  `collinear(A, B, C)` means `cross(A, B, C) = real(+0)`,
  `seg_congruent(A, B, C, D)` means `dist2(A, B) = dist2(C, D)` (with
  the Reflexive, Symmetric, and Transitive Properties of Segment
  Congruence, `reflexive_property_of_segment_congruence`,
  `symmetric_property_of_segment_congruence`,
  `transitive_property_of_segment_congruence`; they are theorems, not
  auto rules, see lib/Point.pf), and
  `slope(A, B)` is the slope of AB (meaningful when `xcoord(A) ≠
  xcoord(B)`). `expand` any of these for its coordinate formula.
  Theorems include the Pythagorean theorem and its converse
  (`point_pythagoras`), that the midpoint is equidistant from the
  endpoints, that A, B, C are collinear exactly when AB and AC
  have the same slope (`point_slope_collinear`), and that points C
  and D of line AB are collinear with A (`point_collinear_trans`).
- ([`Proportion.thm`](../lib/Proportion.thm), [`Proportion.pf`](../lib/Proportion.pf)):
  Proportional segments in triangles: the Angle Bisector Theorem (if D
  is on BC and ray AD bisects ∠BAC, then BD · AC = DC · AB,
  `angle_bisector_theorem`) and its converse
  (`angle_bisector_theorem_converse`), and the Geometric Mean (Leg) Theorem (in a
  right triangle with altitude CD to the hypotenuse AB, AC² = AD · AB
  and BC² = BD · AB, `geometric_mean_leg_theorem`).
- ([`Quadrilateral.thm`](../lib/Quadrilateral.thm), [`Quadrilateral.pf`](../lib/Quadrilateral.pf)):
  Quadrilaterals, for coordinate geometry. `quadrilateral(A, B, C, D)`
  is a convex quadrilateral (for each side, the other two vertices are
  on the same side of its line); `parallelogram`, `rectangle`,
  `rhombus`, `square`, and `kite` are the textbook classes. Theorems include
  that the diagonals of a quadrilateral cross (`quad_diagonals`), the
  properties of parallelograms (`parallelogram_opposite_sides`,
  `parallelogram_opposite_angles`, `parallelogram_consecutive_angles`,
  `parallelogram_diagonals`) and three ways to prove a quadrilateral
  is one (`parallelogram_of_opposite_sides`,
  `parallelogram_of_one_pair`, `parallelogram_of_diagonals`), the
  diagonals of rectangles, rhombuses, and squares
  (`rectangle_diagonals`, `rhombus_diagonals`, `square_diagonals`,
  `rhombus_diagonals_bisect_angles`), and when a parallelogram is a
  rectangle (`rectangle_of_right_angle`, `rectangle_of_diagonals`) or a
  rhombus (`rhombus_of_diagonals`), and the Kite Diagonals Theorem
  (`kite_diagonals_theorem`) and Kite Opposite Angles Theorem
  (`kite_opposite_angles_theorem`).
- ([`Rat.thm`](../lib/Rat.thm), [`Rat.pf`](../lib/Rat.pf)): Rational numbers.
  Write `frac(n, d)` for the rational `n / d` (an `Int` over a `UInt`)
  and `rat(n)` for an integer, e.g. `frac(+3, 4) + rat(+1) = frac(+7, 4)`.
  The representation is canonical, so `=` is equality of rationals.
  Division by zero gives zero: `x / rat(+0) = rat(+0)`.
  `x ^ k` is the power with a `UInt` exponent `k`.
- ([`Real.thm`](../lib/Real.thm), [`Real.pf`](../lib/Real.pf)): Real numbers,
  axiomatized as a real closed field. All assumptions are in
  [`RealAxioms.pf`](../lib/RealAxioms.pf). Write
  `real(n)` for an integer and `real(q)` for a rational, e.g.
  `real(frac(+1, 2))`; concrete arithmetic on these is computed
  automatically. `x ^ k` is the power with a `UInt` exponent `k`. `python deduce.py --postulates file.pf` lists the
  axioms a file depends on.
- ([`Ring.thm`](../lib/Ring.thm), [`Ring.pf`](../lib/Ring.pf)): Ring
  normalization for the [`algebra`](./Reference.md#algebra-proof)
  tactic: it proves an equation whose sides are equal as polynomials
  over any type that models `CommSemiring`, such as
  `(x + y) * (x + y) = x * x + real(+2) * x * y + y * y`, and, over
  any type that models `Field`, whose sides are equal as fractions when
  the denominators are nonzero, such as `x / y * y = x`.
- ([`Set.thm`](../lib/Set.thm), [`Set.pf`](../lib/Set.pf)): Sets
- ([`Similarity.thm`](../lib/Similarity.thm), [`Similarity.pf`](../lib/Similarity.pf)):
  Similar triangles and right triangles, for coordinate geometry.
  `tri_similar(A, B, C, D, E, F)` says that triangles ABC and DEF are
  similar with A ↔ D, B ↔ E, C ↔ F: corresponding angles are
  congruent, and DE = k · AB, EF = k · BC, FD = k · CA for a scale
  factor k > 0. Theorems include the AA, SAS, and SSS similarity
  theorems (`aa_similarity`, `sas_similarity`, `sss_similarity`),
  corresponding parts of similar triangles (`tri_similar_parts`), the
  Reflexive, Symmetric, and Transitive Properties of Triangle Similarity
  (`reflexive_property_of_triangle_similarity`,
  `symmetric_property_of_triangle_similarity`,
  `transitive_property_of_triangle_similarity`), the
  Triangle Proportionality Theorem and its converse
  (`triangle_proportionality_theorem`), the Pythagorean Theorem and its converse
  with lengths (`pythagorean_theorem`, `pythagorean_theorem_converse`), and, for the
  altitude to the hypotenuse, the Right Triangle Similarity Theorem
  (`right_triangle_similarity_theorem`) and the Geometric Mean Theorem
  (`geometric_mean_theorem`).
- ([`Triangle.thm`](../lib/Triangle.thm), [`Triangle.pf`](../lib/Triangle.pf)):
  Triangles and congruence, for coordinate geometry.
  `triangle(A, B, C)` says that A, B, C are not collinear, and
  `tri_congruent(A, B, C, D, E, F)` that triangles ABC and DEF are
  congruent with A ↔ D, B ↔ E, C ↔ F: their corresponding sides and
  angles (∠CAB, ∠ABC, ∠BCA) are congruent, so CPCTC (`cpctc`)
  unfolds the definition. Theorems include the Reflexive, Symmetric, and
  Transitive Properties of Triangle Congruence
  (`reflexive_property_of_triangle_congruence`,
  `symmetric_property_of_triangle_congruence`,
  `transitive_property_of_triangle_congruence`), SAS, SSS, ASA, AAS, and HL
  (`sas_congruence`, `sss_congruence`, `asa_congruence`, `aas_congruence`, `hl_congruence`), the
  Isosceles Triangle Theorem and its converse (`isosceles_triangle_theorem`,
  `isosceles_triangle_theorem_converse`), the Triangle Angle Sum Theorem
  (`triangle_angle_sum_theorem`), the Exterior Angle Theorem
  (`exterior_angle_theorem`), the Triangle Inequality Theorem (`triangle_inequality_theorem`,
  `triangle_inequality_theorem_strict`), and the Alternate Interior Angles Theorem
  and its converse (`alternate_interior_angles_theorem`). They are proved
  from coordinates, with no new postulates.
- ([`Trapezoid.thm`](../lib/Trapezoid.thm), [`Trapezoid.pf`](../lib/Trapezoid.pf)):
  Trapezoids, for coordinate geometry. `trapezoid(A, B, C, D)` is a
  quadrilateral with exactly one pair of parallel sides, the bases AB
  and CD (so a parallelogram is not a trapezoid). Theorem: the
  Trapezoid Midsegment Theorem (the segment joining the midpoints of the
  legs is parallel to the bases and half their sum,
  `trapezoid_midsegment_theorem`). Isosceles trapezoids are in
  `IsoscelesTrapezoid.pf`.
- ([`UInt.thm`](../lib/UInt.thm), [`UInt.pf`](../lib/UInt.pf)): Unsigned integers
- ([`WellFounded.thm`](../lib/WellFounded.thm), [`WellFounded.pf`](../lib/WellFounded.pf)):
  The concept `WellFounded` of well-founded orders, whose `<` admits
  strong induction. A [`recfun`](./Reference.md#recfun-statement)'s
  measure decreases along the `<` of a model of it; `Nat` and `UInt`
  have models.
