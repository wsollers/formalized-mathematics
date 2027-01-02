# Representation notes

## Chapter 9

For §9.1.1 Definition 1 (printed p. 1, PDF 18:9–24),
`definition_9_1_1_printed` preserves all three printed conditions.
The scan at line 17 reads d(x₁,x₂) = d(x₂,x₂). The first clause then
implies x₁ = x₂ for arbitrary points. The real line in Example 1
already refutes this reading, as proved in `p018_l17_obstruction`.
The word “symmetry” and the return trip at lines 25–28 determine
the intended exchange of arguments in `definition_9_1_1`.

Distances are explicit functions on a carrier so the same type can
have several distances. `definition_9_1_1.toMetricSpace` equips the
carrier with the resulting Mathlib metric structure.
`definition_9_1_1.ofMetricSpace` reads the three axioms from that
structure. The proof of `p018_l25` derives nonnegativity from the
corrected clauses before the examples use it.

For §9.1.1 Examples 1–2 (printed p. 2, PDF 19:4–25), the upward
convexity convention describes a graph strictly above its chords.
This is `StrictConcaveOn ℝ (Ici 0)`. The scan includes zero in the
domain of the function. Decreasing secant slopes imply strict increase
by nonnegativity on the unbounded ray (`p019_l16`). Applying the
strict chord inequality separately at a and b gives `p019_l18`
for any positive lengths, including the printed range a ≤ b. These
two properties prove the triangle inequality in (9.2) (`p019_l09`).
For the bounded example `p019_l21` computes the secant slopes directly.

Examples 3–6 (printed pp. 2–3, PDF 19:26–20:20) use real coordinates
indexed by `Fin n`. For (9.4) the scan reads p ≥ 1. The proof of
`example_9_1_3` uses `Real.Lp_add_le` for the finite Minkowski
inequality cited from §5.4.2. Formula (9.3) is the case p = 2.
Example 5 uses that same formula without a normalization by the
number of measurements. The OCR text moves fragments of the
formulas to PDF 19:45–46.

For Example 4 a vertex is a Boolean word and an edge changes exactly
one position. The supplied proof of `example_9_1_4` builds a walk
inductively and compares it with every other walk. For (9.5) we
require positive dimension so the maximum is attained. The supplied
proof of `example_9_1_6` bounds the power distance between the maximum
coordinate distance and its product with n raised to the power 1/p.

Examples 7–10 (printed pp. 3–4, PDF 20:21–21:46) use
`SegmentFunction a b`, the continuous real functions on the subtype
[a,b]. Compactness gives attainment in (9.6) (`p020_l24`).
`onSegment` extends values to the line solely for integration and
differentiation within the interval. The operations depend only on
the original values. The uniform distance allows a = b. For the
integral distance and derivatives we take a < b as in the Riemann
integral of Volume I. On a singleton every integral distance vanishes.

For (9.7), `p021_l03` uses Volume I §6.2 Exercise 4(c)
(`exercise_6_2_4_c`, in `Chapter06/Bonnet.lean`). Its proof applies
finite Minkowski to the terms scaled by the appropriate power of
the cell widths and passes to the Riemann sum limits. For the
infinite exponent in Example 8, `p021_l10` takes a level c strictly
below the greatest error M and uses the positive part of the error
above c divided by M − c. This weight lies between zero and one
and has positive integral by §6.2 Exercise 1(a). The weighted lower
estimate and the constant upper estimate give the stated limit.

In Example 9, `Proper` from Volume I is defined by tagged Riemann
sums. The almost-everywhere relation in `p021_l19` uses volume
restricted to the interval. Exercise 1(b) of §6.2 proves the
nonnegative zero-integral criterion used in `p021_l16`.
`p021_l21` lifts the distance to the quotient by proving independence
of both representatives. For Example 10, `p021_l31` uses derivatives
within the interval, including the one-sided derivatives at its
endpoints. Formula (9.8) is the product distance of this list. The
motion interpretation `p021_l36` specializes the bound to order two.

### Open and closed subsets (§9.1.2)

Definition 2 uses positive radii. The center is the first argument
in print, so symmetry identifies the set with `Metric.ball`.
The metric in this section is fixed. Definition 1 supplies the
`MetricSpace` structure. Example 11 uses the maximum attained in
(9.6) to deduce the strict uniform bound from the pointwise one.

On printed p. 5 the scan shows ≥ both in Example 12 (PDF 22:22)
and in the exterior assertion (PDF 22:30). The text extraction loses
both lower bars. For Example 12 the choice of square matters. Give
both squares the Euclidean distance restricted from the plane. At
radius √2/2 each corner of the closed unit square has distance exactly
the radius from the center, so the ball misses it. A larger radius
works. For the open square, each squared coordinate difference is
strictly below 1/4 and equality in the radius bound works too.

For `p022_l30`, the printed region includes 1 when the center is zero
and the radius one on the real line. No ball about 1 stays in this
region. The strict exterior is open by the triangle inequality and
is the complement needed for the closed ball in lines 34–36.
This reading agrees with Volume I §7.1 Example 4.

For Proposition 1 (PDF 23:3–17) and Proposition 2 (PDF 23:37–43)
the author refers to §7.1. The supplied proofs choose a smallest
radius for a nonempty finite family and remove a finite intersection
from an open neighborhood of a point outside the set, respectively.
A neighborhood in Definition 5 must itself be open. Definition 7
retains the infinite-intersection test.

The scan at PDF 23:21 requires containment in X, so the whole space
would work for every point even for the empty set. Definition 6
uses containment in E in its corrected form, as in §7.1. In
Example 13, `p023_l29_corrected` proves the inclusion for all metrics.
Reading the printed description as an equality fails in the natural
numbers with their usual distance. At radius one about zero, 1 has
an open singleton neighborhood missing the ball yet belongs to the
closed ball. The exact exterior uses the closure of the open ball.
For Euclidean space at positive radius, Volume I §7.1 Example 7
gives the asserted sphere and the two exterior descriptions agree.

### Subspaces (§9.1.3)

Definition 9 (printed p. 7, PDF 24:9–11) identifies the smaller
space with its image by an injective inclusion preserving distances.
For a subset this map forgets the membership proof. Intersections
with ambient sets are preimages under this inclusion. For Example 14
one horizontal step toward the interior disproves ambient closedness
and one vertical step from the origin disproves ambient openness.

For Example 15 (PDF 24:33–36), inclusion sends a continuous function
to its Riemann class from Example 9. Under (9.7) both distances use
the same representatives. Equality of classes implies equality of
continuous functions on a nondegenerate interval. For (9.6), compare
the constant one with the function (t−a)/(b−a). Both have uniform
distance one from zero. The difference of their p-th powers is
nonnegative and strictly positive at a. Volume I §6.2 Exercise 1(a)
makes the difference of their integrals strictly positive.

### Direct products (§9.1.4)

The displayed formulas at PDF 25:5–15 use ordered pairs. The sum
has an unmatched parenthesis on the left. In the maximum formula
the scan gives d₁(x₁,x₂′), which cannot be formed for arbitrary
factor types. With both factors real the printed expression gives
the point (0,1) distance one from itself. The correction compares
x₁ with x₁′. The supplied proofs establish the three sets of metric
axioms separately. The square-root formula uses the planar triangle
inequality from Volume I §7.1. Example 16 gives explicit bijections
and verifies the Euclidean distance for both products.

### Problems and exercises (§9.1.5)

Problem 1 (PDF 25:27–33) retains continuity on the nonnegative ray.
The proof uses only the two secant estimates from Example 2. For
the bounded metric, apply the triangle inequality already proved
on the line to consecutive lengths d(x,y) and d(y,z).

Problem 2 (PDF 25:34–39) distinguishes the bar over a ball, meaning
closure, from the tilde, meaning closed ball. The difference is
visible in the discrete metric at radius one. Problem 3 uses the
usual real line. Problem 4(b) takes the union of ambient balls of
half each admissible subspace radius. If two new balls meet, the
distance between their centers is less than the larger original
radius, contrary to disjointness of the traces.

Problem 5 (PDF 26:3–16) uses real infima and suprema. The set
distance is interpreted on nonempty pairs. The singleton case
gives the point-to-set distance in both directions. On the whole
family of closed sets the real Hausdorff formula fails for two
independent reasons. The empty set gives no real infimum, and
the distances from the entire line to zero are unbounded.
The corrected proof uses nonempty bounded closed sets. It bounds
each family of point distances by distances to one fixed point
of the target. For each intermediate point y, the distance from
x to the third set is at most d(x,y) plus the distance from y to
that set. Bound the latter by the directed supremum, take the
infimum in y and then the supremum in x. Interchanging the two
outer sets gives the second bound needed for the maximum.

In §9.2.1 (PDF 26:27–27:44), `definition_9_2_1` retains the
author’s entire family of open sets. A subfamily may be empty.
Taking its union or finite intersection includes both empty-index
conventions. The ball criterion `metricOpens` lets the two metrics
in Example 1 act on the same carrier. Example 1 uses n > 1 as in the
scan. The maximum and Euclidean distances are 1 and √n at opposite
corners of the unit cube.

Definition 3 uses the union of a subfamily. The equivalence with
Mathlib’s basis predicate selects a containing basis member at each
point of an open set. Example 2 keeps arbitrary centers when the
radii are restricted to the rationals. An open ray is unbounded,
so adjoining one to the real ball base identifies its endpoint
uniquely. This supplies the multiplicity of bases at PDF 27:43–44.

For Definition 4 (PDF 28:3–4), `p028_l03` proves that the infimum
of base cardinalities is attained. Example 3 treats positive dimension
k, as required for the assertion about finite systems. The empty
tuple is the only point when k = 0, so one open set then suffices.
The centers are genuine rational points in the Euclidean metric of
Volume I. Formula (7.2), proved in `Chapter07.p430_l49`, converts
a coordinate error below r/√k to a distance below r. The finite
system argument allows even a subbase. Points with the same
membership in the generators agree on every generated open set.

In Definition 5 a neighborhood is itself open. The construction
`p028_l17` takes all neighborhoods of all points. It omits the
empty set, which the empty union recovers.

Example 4 (PDF 28:24–29:7) starts with continuous functions on
the whole line. The space `p028_l30` keeps the base point with
the equivalence class of such functions. For the later use of a
representative defined on an open set U, a function ℝ → ℝ need
only be continuous on U. The germ at each point of U is defined by
agreement near that point. To obtain a global representative, choose
a closed interval inside U with that point in its interior. Extend
constantly on either side. The uniqueness proof `p028_l35` makes
the resulting germ independent of the interval and of all values
outside U. Intersecting neighborhoods of agreement proves that
the sections in the book actually form a basis.

Figure 9.1 uses two branches meeting at a. Set a = 0, f(x) = max(x,0)
and g(x) = −max(x,0). Every neighborhood of zero includes a positive
point where the two functions differ. Every pair of neighborhoods
of their germs contains sections over a common interval about zero.
A negative point there supplies the same germ to both sections.
Definition 6 and Example 5 use the same open-neighborhood convention.

For Examples 6 and 7 (PDF 29:23–31), `distanceTopology` specifies
the topology of each power distance explicitly. Coordinatewise
approximation controls the maximum distance. Bounding each summand
in (9.4) by its maximum then controls the power distance. The
cardinality estimate at lines 26–27 drops the empty member of
a minimum base before choosing one point from each remaining set.

For Example 8 (PDF 29:32–37), `p029_l36` allows arbitrary rational
knots. Each finite family of rational edges describes at most one
graph, as the interpolated value at any argument is determined by
one of its covering edges. For approximation, choose equally spaced
knots and rational heights. The function starts at the first height
and adds the successive differences, each multiplied by a continuous
ramp over the corresponding interval. The sum telescopes to the
left height plus the active fraction of the next difference.
Uniform continuity and the rounding error at both ends bound the
error on the entire interval. Formula (9.6) gives the uniform bound.

On PDF 30:3–11 the first interior-point clause uses the correction
already recorded at PDF 23:21. Definitions 7 and 8 of §9.1 require
an infinite intersection in every neighborhood and then take a
union with all such limit points. Both definitions apply to every
topology. The identification with Mathlib closure uses the stated
Hausdorff hypothesis. In a finite indiscrete space no neighborhood
can meet a set infinitely often, although the topological closure
of any nonempty subset is the whole space.

Section 9.2.2 (PDF 30:12–28) describes subsets of the subtype Y.
The image under inclusion gives the intersection formula in the
ambient space. In §9.2.3 (PDF 30:29–44), Example 9 uses the
Euclidean distance of Volume I on the target plane. Squares of
half-side r/2 fit inside balls of radius r by (7.1). Their preimages
are products of open intervals. The final observation concerns
the general insufficiency of single rectangles. In the product
of two lines a rectangle covering (1,1) and (−1,−1) must also
cover (1,−1). This proves that the union of the two same-sign
quadrants cannot be a single rectangle.

For §9.2.4 Problem 2 (PDF 31:8–13), the natural numbers start at
one as in Volume I §2.2 Definition 2. The progressions are a base of
open neighborhoods, following the terminology used for germ
sections in Example 4. The positive difference excludes constant
progressions. Products of permitted differences refine intersections,
and each progression is open by taking tails. For m ≠ n the common
difference mn + 1 exceeds both numbers and is coprime to each.
Their residues differ, which proves Hausdorff separation. The
real-subspace topology allows all subsets. The singleton {1}
proves the inclusion is strict. In part (c) an open order-connected
set includes the possibilities of an open ray or the entire line.

Problem 3(b) (PDF 31:18–21) starts with [0,1] and ends with [a,b].
Both conclusions hold on every interval with a < b, the condition
needed for (9.7) to be a metric. The estimate is
dₚ(f,g) ≤ (b−a)^(1/p) d∞(f,g). A spike of height one on the
left and width h has dₚ distance at most h^(1/p) to zero. Choose
h = min(b−a, r^p/2) to violate containment of any integral ball of
radius r in the open uniform unit ball.

For §9.2.4 Problem 4 (PDF 31:22–25), Example 4 already supplies the
proof using Figure 9.1. Any candidate metric would contradict it by
Example 5. For the lower bound on the weight take the constant
functions at zero. Each constant must have its own basic neighborhood
inside the corresponding section. For the upper bound, use global
representatives on balls. Real centers, real radii and the countably
many values of a continuous function on the rationals specify these
sections. This gives weight exactly the continuum.

Problem 5(b) applies to the actual union of the set and its limit
points from PDF 30. If an open set meets the set in finitely many
points, then the same open set witnesses that none of its points
is a limit point. Thus a second union adds nothing, even without
the Hausdorff condition. In Problem 6(b) a section omits any
specified different germ above the same base point. For germs
over different points restrict the domain of the section to
exclude the second point. The proof in Problem 6(d) isolates the
precise use of T₁ in the earlier closed-set criterion.

Problem 7(b)–(c) (PDF 32:5–9) uses the nondegenerate intervals
a < b of the function metrics in §9.1. In particular the singleton
spike argument requires an uncountable interval. The supplied
proof for continuous functions transports Example 8 along the
affine map from [0,1] onto [a,b]. The smooth functions embed
isometrically by the actual derivative tuples in §9.1 Example 10.
Separability passes to the subspace by a countable base of traces.

For the Riemann classes, choose a partition of mesh below 1/(n+1)
for each n by Volume I `Chapter06.p353_l24`. These choices are
fixed for the entire space. Every finite vector of rational heights
on a partition defines a stair function. It is bounded and continuous
away from the cuts, hence proper by `Chapter06.theorem_6_1`.
Round the value at each tag within 1/(n+1). By relative continuity
the rounded stair functions converge pointwise at all continuity
points of the original function. The proof of `Chapter06.stair_limit`
applies to the error raised to power p with the constant majorant
(2C+1)^p, where C bounds the function. Taking the p-th root gives
convergence in (9.7) for every real p ≥ 1. All distances use the
almost-everywhere quotient of §9.1 Example 9.

In Problem 7(c), each singleton indicator belongs to the full space
of bounded functions, regardless of discontinuity. The disjoint
open balls of radius 1/2 around them force any dense set to have at
least the cardinality of the interval.

## Compact sets

In §9.3.1 the finite subcover test uses an arbitrary family of open
sets indexed in the universe of the space. The two directions of
Proposition 1 lift the cover or restrict it by preimages. A common
carrier with maps into two ambient spaces represents the shared
subset of PDF 32:36–40. The proof works for arbitrary maps because
each image has exactly the same covering problem as its carrier
with the induced topology.

The sentence at PDF 29:19 restricts the subsequent discussion to
Hausdorff spaces. This supplies Lemma 2 with the separation
hypothesis used by Lemma 1. The first set is indexed by 0 and
the ambient complements are restricted to that set by the cover
condition. The supremum of a finite set of natural indices handles
the empty selection as well. In Lemma 3 closedness is relative to
the compact set. The extra index denotes its open complement
there and can be deleted from the finite selection.

For §9.3.2 the ambient letter X in the conclusion of Lemma 4
refers to the metric space K in its hypothesis. The finite grid
uses centers in K and strict radius ε. In Lemma 5 failure to
cover by open balls gives separation by at least ε, as in the
scan at PDF 34:25–27. For Lemmas 4 and 5 the proofs treat an
arbitrary subset K of the ambient metric space.

In Proposition 2 each smaller ball is closed relative to the
preceding ball, hence equals the intersection with an ambient
closed ball. The formal proof records these intersections and
bounds their diameters by 2/(n+1), starting with n = 0. The
common argument uses a property preserved by taking subsets
and finite unions. For the forward direction the property
is having only finitely many sequence indices. This covers
repeated values as well as the infinite range case. For the
reverse direction the property is admitting a finite subcover
from the given family. The family at PDF 35:20 is written Bα
there and Gα elsewhere in this proof. The reference to the
same family fixes the notation.

In §9.3.3 Problem 1(a) Mathlib's metric total boundedness test
permits centers anywhere in the ambient space. The supplied
argument replaces each meeting ball of radius ε/2 by a ball
of radius ε centered in the set.

The scan at PDF 35:40–41 in (b) assumes only a metric space.
Take the whole space of §9.3 Example 2. It is closed in itself
and inherits finite grids from the compact segment by (a).
It still lacks a compact closure in itself. The corrected result
adds ambient completeness. In the proof of Proposition 2 the
intersection step is isolated from the finite grid construction.
Choosing one point from each nested ball gives a Cauchy sequence
by the shrinking diameter bound. Its limit belongs to every
closed ball, so the same finite subcover argument applies.
This is the ordinary completeness condition for metric spaces.

For (c) the discrete example works on any infinite carrier.
The open radius-one balls are singletons, even though distances
never exceed one.

In §9.3.3 Problems 2–3 the supplied examples use the
Euclidean closed bounded criterion and open unit balls.
Problem 4 uses the Hausdorff convention from PDF 29:19.
Represent X inside the option type by the map x ↦ some x.
The new point is none. Require the trace of each open set to
be open in X. If the set contains none, also require its trace
to have compact complement.

The trace topology is the given topology. One member of every
open cover contains none. Its complement is compact, so a finite
selection of traces covers that remainder. Relative compactness
of a neighborhood separates an old point from none by taking the
complement of its closure. If some neighborhood of none missed
the old points, all of X would be compact. This proves density.

## Connected topological spaces

Definition 1 in §9.4 excludes a proper nonempty clopen subset
and so allows the empty space. In Mathlib this convention is
`PreconnectedSpace` and `IsPreconnected`. The nonemptiness
condition in the printed real line proposition is retained
explicitly for the endpoint classification.

As in the proof at PDF 36:31–37:11, a missing point in an
interval separates the set by two open rays. For the converse
write the relatively closed pieces as traces of ambient closed
sets A and B. Only disjointness on E is used. The intervals
[a,b] and [c₁,b] lie in E, so the supremum and infimum in
the proof belong to their respective pieces. Any point strictly
between them contradicts one of the extremal bounds. The
classification records each endpoint separately by membership
of the infimum and supremum whenever that side is bounded.

The scan at PDF 37:15–18 in §9.4.1 Problem 1(b) calls the two
ambient sets disjoint. The standard argument tests only the
traces on E. Both literal alternatives have obstructions.

For closed sets take the punctured line of Example 1. A closed
cover of this dense subset covers the entire line. Its two members
cannot be disjoint if both meet the subset.

For open sets let B be the positive horizontal ray in the plane,
excluding its endpoint a. Adjoin the complement of B to the
usual open sets. The plane stays Hausdorff. At each point of B
the ordinary neighborhoods still form a base. Elsewhere an
ordinary neighborhood may be reduced by deleting B. The set
B ∪ {a} is disconnected, separated by the traces of the
complements of B and of {a}.

In any disjoint open cover by two ambient sets meeting this
subspace, the connected ray would lie on one side and the
endpoint on the other. The side containing the ray contains an
ordinary open neighborhood of each ray point. Every ordinary
neighborhood of the endpoint meets the ray and hence one of
these open neighborhoods. Their open intersection contains
points off the ray, contradicting disjointness even after the
ray is deleted on the endpoint side.

For §9.4.1 Problem 2 a horizontal line and the graph of
x²−1 give two connected sets whose intersection is disconnected.
The closure argument also applies to any intermediate subset
containing the connected set. In Problem 3 the real matrices are
indexed by two copies of Fin n and carry the product topology.
The determinant sign separates GL(n) in every positive dimension.
The extra zero-dimensional case is a singleton.

The printed definition in §9.4.1 Problem 4 (PDF 37:27–28)
requires a single connected neighborhood at each point. The
whole space suffices in any connected space. This obstructs
the request in part (b). The corrected definition requires a
basis of connected neighborhoods. The discrete two-point space
answers (a) for both definitions.

The graph in (b) is specified for x ≠ 0, so both branches are
included. For any height y between −1 and 1, take positive
reciprocals of arcsin y + 2πn for large n. These approach zero
and give exactly that height. Attach the vertical segment to
the positive branch using the closure argument of Problem 2.
The negative graph also accumulates at the origin, giving a
common point for the two connected sets. A connected relative
neighborhood of the origin contains a graph point with positive
first coordinate. Its first projection is an interval. The
same oscillation formula then forces every height, including
1, even if the prescribed neighborhood excludes that height.

Problem 5 uses Volume I Definition 7.2.9 with its [0,1] path
criterion (p443_l41). Both pairwise path connectedness and
§9.4 connectedness include the empty set. Part (a) applies
the interval argument to the image of a path. In (b), take
a putative path from the origin to the graph point at x = 1.
After the last time its first coordinate is nonpositive,
the path image on every short interval must attain every
height by Problem 4. This contradicts continuity of the second
coordinate. Embedding and projecting in the first two coordinates
transfers the obstruction to every dimension n > 1. In (c),
line segments in small balls (Volume I Example 7.2.10) keep
the set reachable from a fixed point and its complement open.

## Section 9.5

In Definition 1 the tail indices are strictly larger than the
threshold. As in Volume I, slot zero holds the first term.
Definition 2 uses the distance with the proposed limit first.
Definition 3 (PDF 38:19–20) expresses completeness by convergence
of Cauchy sequences. The supplied proof that this agrees with
Lean's filter condition applies completeness to the sequence
filter in one direction. Conversely, in a Cauchy filter choose
sets of diameter bounded by 1/(n+1) and a point of each set.
Each pair of sets intersects, so the triangle inequality gives
Definition 1 for the chosen sequence. Its limit also attracts
the filter since an entire sufficiently small set lies in any
given ball about the limit. The rational-axis example uses the
Euclidean case of Example 3 for completeness of the plane.
Example 1 invokes the numerical criterion
from Volume I Theorem 3.1.4. The triangle inequality with half
the tolerance gives the converse in any metric space.

Example 2 uses the same reciprocal sequence as Volume I
Example 3.1.1. Distances within the subtype are unchanged.
Convergence in the subtype would give a second real limit.
Example 3 applies the coordinate argument from Volume I §7.2.1
to the maximum distance. The product uniform equivalence for
the power distances transfers completeness, including p = 1
and the Euclidean case p = 2.

In Example 4 the domain includes the endpoints. The argument
y = x + h ranges over the same closed interval, so continuity
is relative to that interval. The strict bound in (9.10)
uses attainment of the maximum from §9.1. Passing to the
scalar limit gives the printed weak inequality in (9.12)
with exactly the same threshold. Applying (9.13) with
one third of the requested tolerance proves continuity
before the limit is treated as a member of C[a,b].

Example 5 keeps the integral metric explicit on the same type
of continuous functions used in Example 4. The hypothesis a < b
is that of §9.1 Example 8. A singleton interval would give zero
integral distance between distinct constant functions. Center
the ramp at any interior point c. Setting c = 0 on [−1,1]
gives exactly Figure 9.2, with slope n + 1 at slot n.

The supplied integral estimate splits the interval at c ± r.
Outside this strip sufficiently late ramps agree. The middle
integral is at most 4r. A putative limit must have the indicated
value on each closed subinterval to one side of c, since a
discrepancy would give a positive lower bound on the integral
distance by Volume I Exercise 6.2.1(a). The two closed level
sets would then both contain c.

Example 6 uses the quotient of §9.1 Example 9 as directed by
footnote 5. A construction interval carries the length Δ of
its next gap and the invariant 0 < 3Δ < b − a. On [0,1]
this is exactly the printed range. The child intervals have
length (b − a − Δ)/2 with next gap Δ/3. This keeps the invariant.
Stage zero is the whole segment. For arbitrary a < b the choice
Δ = (b − a)/6 suffices for the incompleteness proof.

The supplied measure argument sums the disjoint child lengths
and uses continuity of measure from above. On each surviving
child the limiting set agrees with the limiting set of the
child construction. For any surviving point, the successive
intervals containing it have lengths bounded by (b − a)/2ⁿ.
Every such interval retains positive measure and loses positive
measure. Both parts therefore have positive measure in each
relative neighborhood of that point, even at an endpoint.

The finite-stage indicators represent Riemann classes by
the Lebesgue criterion in Volume I Theorem 6.1. For nested
sets the error integral is the measure of the difference.
This proves the Cauchy condition and forces any possible
representative of a limit to equal the final indicator almost
everywhere. Both values still occur in each of the neighborhoods
above, so the representative is discontinuous throughout
a set of positive measure. This contradicts the same criterion.

Definition 4 compares complete subspaces within the proposed
extension. Minimality there is equivalent to density in a complete
space. Definition 5 uses a designated inclusion preserving distances,
whereas Definition 5′ quantifies over dense copies. The two
formulations are related by passing to the range. Neither printed
definition explicitly requires the target to be complete.
`CompleteExtension` adds this hypothesis as used in Proposition 1.

For Definition 6 an isometry in the book's sense is an
`IsometryEquiv`. The weaker predicate `Isometry` suffices
for the inclusions. A congruence of planar figures in Example 8
is exhibited by an ambient plane motion carrying one onto the other.

The announcement on PDF 42:12–13 and Proposition 1 refer to one
uniqueness assertion. By Example 7 the rational line and its
real completion differ on completeness, although both satisfy
the printed Definition 5 for the rational line. The proof with
target completeness relates points by common approximating sequences.
The four-point estimate gives (9.17) and (9.18), hence (9.16).
The zero-distance case supplies the independence check mentioned
on PDF 42:40–41. Reversing the approximation gives surjectivity.

The completion in Proposition 2 is a quotient of Cauchy
sequences indexed as in Volume I. The metric comes from (9.19)
and determines the topology on the quotient. Both convergence
of the numerical distances and independence of representatives
use (9.15). For a fixed tail index the limit over the other index
proves that the constant classes of successive terms approach
the represented class. Every class sequence has approximants
in this dense subspace with error below 1/(n + 1), using positive
indices as in Volume I. For a Cauchy sequence the approximants
are Cauchy too. Their preimages give a single Cauchy sequence
whose class is the limit. The construction also covers the empty
space and stays in the universe of the original space.

In Remark 1 the printed Definition 5′ has the same omission
as Definition 5. With completeness explicit, the closure of
the source inside any complete space gives a second completion.
Proposition 1 supplies an isometry from the given completion
onto that closure and fixes the embedded points. In Remark 2
the same comparison identifies rational Cauchy classes with
the already constructed real line. The historical attribution
to Cantor supplies context.

In Remark 3 both spaces are classes modulo equality almost
everywhere on [a,b] with a < b as in Example 6. Use the
Riemann integral comparison from Volume I to send each
representative to its Lebesgue class. Equality almost everywhere
ensures that the map descends to the quotient. Integrating
the pointwise distance gives the isometry. Its image contains
every bounded continuous function on the line restricted to
the interval. The standard density of these functions in L¹
for the restricted finite measure and completeness of L¹
are the supporting Lebesgue theory for this forward reference.

In §9.5.3 Problem 1(a), radii are positive as in §9.1.
The forward direction bounds every tail of centers by the
diameter of its first ball. For the converse take radii 2⁻ⁿ.
Choose a threshold Nₙ giving a tail of diameter at most half
that radius. Taking the larger of consecutive thresholds for
the center index puts it in both tails, so the balls nest.

Part (b) uses a separate copy of the natural numbers with
weight 1 + 1/(n + 1). Distinct points have distance greater
than one, forcing any Cauchy sequence to be eventually constant.
The ball centered at n of radius its weight contains precisely
the points indexed from n onward.

Problem 2(a) keeps the definitions of first and second category
relative to the ambient metric space. Countable unions are indexed
by the natural numbers, allowing repetitions and empty pieces.
On every positive-radius ball, failing density means that some
point is outside the closure. A smaller ball about this point
avoids the set. Starting from a ball about any point, at step n
choose a disjoint open ball and shrink its radius by at least half,
also bounding it by 1/(n+1). The closed ball then avoids the nth
piece of the proposed cover. The common point from Problem 1(a)
belongs to none of the pieces.

In §9.5.3 Problem 2(b) smoothness on [a,b] uses derivatives
within the interval, including one-sided derivatives at its
endpoints. The supplied proof writes Jₖ for the kth derivative.
Call a point regular if some neighborhood has a common index
from which all derivatives vanish. These points form a relatively
open set.

On a convex neighborhood with a common cutoff, if all orders
above k vanish at its center, repeated use of the mean value
theorem gives constancy of Jₖ and vanishing of all higher orders
throughout the neighborhood. Now take a connected interval on
which all exceptional points have cutoff n, and where the tail
from n vanishes at some point. A last nonzero derivative Jₖ with
k ≥ n would give a nonempty relatively closed set where it takes
that same nonzero value and all higher derivatives vanish. This
set consists of regular points, so the preceding argument makes
it relatively open as well. It misses the given point, contrary
to connectedness. Descending from each individual cutoff gives
the common cutoff n throughout the interval.

The exceptional set is closed. If nonempty, part (a) applied
there to the closed sets defined by successive cutoffs supplies
a relative ball with a common cutoff. The propagation argument
extends it to the surrounding interval, a contradiction. With
every point regular, repeat the argument using the cutoff at a
single point of [a,b]. The Taylor remainder estimate with zero
bound gives an explicit polynomial centered at a. Empty and
singleton intervals admit a constant polynomial directly.

In §9.6.1 a base is a FilterBasis. As in Volume I the properness
of the generated filter expresses that members are nonempty.
Uniqueness and the complete-space criterion use this condition.
The neighborhood formulas themselves apply even to the degenerate
case of deleting an isolated point. In the non-Hausdorff example
the common refinement is proper exactly because the neighborhoods
at the chosen distinct points cannot be disjoint.

Proposition 1 follows the base-member argument of Volume I,
Chapter03.theorem_3_2_5, with a general topological target.
Definition 2 uses Chapter03.osc, the extended diameter of an
image, so unbounded images have infinite oscillation. Proposition 2
uses Chapter03.p152_l29, the complete-metric form of the cited
Chapter03.theorem_3_2_4, with the same restriction to real
tolerances as in the scalar case. To check the last remark
separately, necessity follows from the triangle inequality alone,
and in every incomplete target a nonconvergent Cauchy sequence
defeats sufficiency.

Section 9.6.2(a–b) uses all open neighborhoods, including the
center. In Theorem 1 the neighborhood characterization of open
sets encodes the union over all points in the preimage. It also
covers an empty preimage. For Definition 5 an equivalence carries
the bijection and inverse before either continuity proof is supplied.

In Proposition 3 on PDF 48:50 the scan prints (X, τY) for the
middle space. Both maps and the middle point b on lines 51–53
identify it as (Y, τY). The statement uses those domains. The
proof takes the bases of open neighborhoods in Proposition 1.
Proposition 4 takes the same source base for ultimate boundedness.

Point oscillation is the infimum of the diameters of members of
the image filter. The limit over positive radii follows from the
ball basis and monotonicity, including the case of infinite
oscillation. In Proposition 5 necessity uses the small-oscillation
estimate from §9.6.1 and sufficiency uses the point itself as one
of the two points in the ball.

In §9.6.2(c), Theorem 2 applies to a restriction to any compact
subset. The open cover is pulled back along the restriction. For
the corollary a nonempty domain is necessary. The empty set is
compact by Definition 1 in §9.3, yet no point witnesses attainment.
With nonemptiness, use closedness and boundedness of the image
as in the printed proof. Ordered endpoints suffice for a segment.

Definition 7 uses extended diameters and strictly positive real
tolerances. In Theorem 3 follow Volume I, §4.2.2, Theorem 4.
Choose a ball of small oscillation at each point and cover by the
concentric balls of half the radii. On a nonempty domain the
minimum of the finitely many retained half-radii works. Any set
of smaller diameter meeting a retained half-ball lies in the
corresponding full ball. The empty domain and empty test set are
handled directly.

Theorem 4 first treats the surjection used in the text. Applying
that argument to the map onto its range gives the general statement.
The corollary uses the characterization of connected real sets in
§9.4 with both endpoint orders and both endpoints included.

For §9.6.3 Problems 1–2 the supplied counterexamples use two
copies of the two-point set, one discrete and one indiscrete.
The map between them preserves both underlying elements.
For 1(b) use a different map, the surjection of the discrete
pair onto a singleton. A map is a homeomorphism in these
exercises if it is the forward function of a homeomorphism,
as required by Definition 5.

Problem 3 of §9.6.3 asks about homeomorphism as topological
spaces. Use real coordinates on the line, arbitrary endpoints
a < b of the open interval and c ≤ d of the closed segment,
the standard unit sphere in real Euclidean space of dimension
n+1, and the product of two unit circles for the torus. This
last model is the standard product subset of two complex planes.
The sphere dimension can be any natural number, including zero.

The source gives no proof. The supplied one separates the two
noncompact examples from the three compact examples. A sphere
with one point removed is parametrized by a Euclidean space via
stereographic projection. Removing the midpoint of a nondegenerate
segment would contradict the intermediate value property on that
space. A singleton segment is excluded directly.

For the torus use the section z ↦ (z,1) of first projection.
A circle cannot be a retract of Euclidean space. Otherwise
the retraction lifts along the exponential covering to a
continuous real argument, normalized to be zero at the image
of 1 under the section. Following the exponential by the section
and then this argument would yield a periodic lift of the
exponential fixing zero. Uniqueness forces that lift to be
the identity on the real line, a contradiction at 2π.

For a segment homeomorphic to the torus, extend the retraction
using the projection of the line onto the segment. For a sphere
remove the point corresponding to (1,−1), which is outside the
section, and transfer both maps by stereographic projection.
The covering-space lifting theorem is additional infrastructure
for this supplied solution.

Problem 4 of §9.6.3 uses the author's pairwise definition of
path connectedness, including the empty space. The unit interval
and the arbitrary closed interval formulations are equivalent by
linear reparametrization. Parts (b) and (c) use segments in a real
normed vector space, in particular in every real Euclidean space.

In part (d) the scan gives no dimension restriction. The unit
sphere in the line fails connectedness by the interval criterion.
For dimension at least two and positive radius, take a path in
the punctured vector space and project radially around the center.
For zero radius use the constant path. The other metric example
takes the natural numbers with the usual distance and discrete
topology. The sphere of radius one centered at one has two points
separated by a clopen singleton. Part (e) uses interior of the
complement for exterior, as in §9.1.

In §9.7 the scans of (9.20), (9.21) and the estimates on
PDF 52–53 use non-strict bounds. The coefficient is strictly
between zero and one. The iteration is the natural-number
iterate of the map, starting with the identity at index zero.

The fixed-point theorem uses an initial point that need not
exist under the printed assumptions. The identity on the empty
complete subspace of the line satisfies (9.20) vacuously. With
a point supplied, sum the successive jumps and use geometric
decay to obtain a Cauchy sequence. Its limit is fixed by the
shift argument. Uniqueness identifies the limits for different
starts, and passing to the limit in the later index gives (9.21).

The stability proposition concerns the given solutions a(t).
For a nonempty space their existence is supplied separately by
the preceding theorem. The estimate takes n = 0 and starts
from the fixed point at the original parameter. The limit is
taken in the topology of the parameter space, with no metric
assumption on that space.

In §9.7 Example 1 the metric space of curves is the space of
continuous functions on the closed segment used at the end of
the printed proof. Extend a curve by its endpoint values via
projection when writing its integral in Lean. Only the values
inside the segment enter the operator. The fundamental theorem
of calculus gives (9.24) in both directions on an open interval.

The maximum on PDF 54:10–28 cannot be bounded using an arbitrary
free x after maximizing. For the field f(t,v) = v and constant
inputs zero and one on [0,1] the two resulting functions differ
by one at 1 while the right side vanishes at the initial point
zero. The pointwise estimate uses |x − x₀|. For the uniform bound
take the maximum of the absolute integrals of the Lipschitz
majorant and bound the displacement by the common radius.

Increase M to max(M,1) before dividing, so the construction
includes a bound of zero. The fixed curve on the closed segment
solves the equation on its open interior. A competing solution
on that open interval has no prescribed endpoint behavior.
For each x in it restrict both curves to the closed interval
between x₀ and x and apply uniqueness there. This gives equality
on the entire neighborhood.

Section 9.7 Example 2 starts at the zero curve. Translation
and multiplication by the prescribed initial value identify
each iterate with the corresponding one in Volume I, Appendix F.
Use p609_l44 for the first three terms, p610_l04_corrected for
the finite polynomial and p610_l08 for its limit. The indexing
in Volume II already gives degree n for step n+1. On PDF 55
the scan names the argument t on the left and x on the right.
Taking them independently fails already at the second step.
The formulas with equal arguments and their general term are
proved separately.

On every short closed segment containing the initial point,
the contraction theorem gives uniform convergence to the
unique fixed point. Restriction commutes with iteration, so
pointwise convergence of the series identifies that fixed point.
The translated exponential satisfies the differential equation
and initial condition on the whole line.

For §9.7 Example 3, NewtonStep is the tangent intersection
in Volume I, Appendix B. The bisection estimate comes from
p588_l34. For starts on or to the right of the root the
convergence proof uses p588_l37_corrected on the segment
between root and starting point. This also gives the order of
the two intercepts in Figure 9.3. For the power recurrence use
p589_l05, which gives positivity at every step for any positive
initial guess.

The printed assertion on PDF 55:43–44 allows starts on the
other side. Take f(x) = x² − 1 below 33/16 and f(x) = x − 1/4
above or at that threshold. On [1/4,2] the function is convex
and has positive derivative, takes opposite signs at the ends,
and has root 1. The first tangent from 1/4 meets the axis at
17/8, beyond the interval. The second tangent takes it back to
1/4. The derivatives at the two points are positive and the
distinct even and odd limits rule out convergence.

In (9.26)–(9.27) the derivative remains fixed at the initial
point. Subtracting two modified steps retains the increment
of the identity map. Thus the multiplier on PDF 56:26 and
56:32 is |1 − f′(ξ)/f′(x₀)|, by Volume I, theorem_5_3_1.
The identity function refutes the printed increment. At the
starting point the printed ratio is exactly one, so (9.29)
excludes every start in the interval with nonzero derivative.
Elsewhere the two printed conditions permit an identity map,
as witnessed by f equal to x below 2 and zero thereafter,
x₀ = 0 and I = [3,4].

For the corrected result the initial derivative is nonzero
and the starting point belongs to I. We apply the contraction
principle on the actual closed interval, using (9.28) to
define the self-map. Replacing q by (1+q)/2 covers q = 0
under Zorich’s positive-factor convention. The fixed point
equation then gives the unique root and the iterates in
the interval are exactly the real recurrence (9.26).

In §9.7.1 Problem 1 the strict inequality has to exclude equal
inputs. On the complete half-line [1,∞), adding the reciprocal
multiplies each nonzero distance by 1 − 1/(xy) and moves each
point to the right. The absence of a fixed point also rules out
a uniform contraction factor by the contraction principle.
Problem 2(a) needs the same nonemptiness condition as the
principle. The image of a fixed point of the iterate is also
fixed by that iterate. Its uniqueness suffices without any
continuity hypothesis on the original map.

In Problem 2(b), the operator of Example 2 acts on intervals
I containing x₀ as specified on PDF 54:42. The integral from
x₀ to x uses only values on I. Each integration of the
pointwise difference estimate adds a power of |x−x₀| and
divides by the new exponent. Taking the maximum only at
the end gives (b−a)ⁿ/n! as a uniform bound for the factor.
Choose n positive so that this bound is less than 1/2.

For 2(c), part (a) identifies the unique fixed point of A.
The iterates of the contraction from part (b) converge in
the maximum metric to that same curve. Evaluating at x
gives the subsequence of approximations of indices n·k
from Example 2, with limit y₀ exp(x−x₀). Apply this on each
segment joining x₀ to x to obtain the integral equation on
the whole real line. The equivalence in Example 1 yields
the differential equation and the initial condition, while
uniqueness on segments yields global uniqueness.

Problem 3 invokes the recurrence with the starting convention
of PDF 55:31–32. The two-cycle in example_9_7_3_obstruction
refutes both convergence and any unconditional rate. A first
intercept at most b suffices, even with the starting point left
of the root. Convexity puts the first intercept at least at r.
Part (a) uses the result of Example 3 on the remaining tail.

In part (b) uₙ denotes xₙ₊₁. The tangent at the root gives
the bound eₙ₊₁ ≤ (1 − f′(r)/f′(uₙ)) eₙ with eₙ = uₙ − r.
All factors are bounded by the first, which is strictly below
one. Monotonicity of the derivative and Darboux’s property
(Volume I, exercise_5_3_7_a) imply f′(uₙ) → f′(r), so the
factors even tend to zero. The inequality remains meaningful
if an iterate coincides with the root. No second derivative
or Lipschitz bound on the first derivative is needed.

## Chapter 10

In §10.1.1 indices in Fin n and ℕ start at zero. The pointwise
operations apply over any field. Evaluating a finite relation
at each index proves independence of the coordinate vectors in
Example 2 and the interval point masses in Example 3. The latter
family has continuum many indices when a < b.

On PDF 58:24–25 Zorich infers countable dimension for all
sequences. The coordinate vectors span exactly the sequences
with zero tail, as a finite expansion at the cutoff shows.
For the full space take the sequences (1,t,t²,…) for all t.
These are eigenvectors of the left shift for distinct eigenvalues.
This supplied argument gives the continuum lower bound for both
real and complex sequences. The upper bound follows because the
entire space has cardinality continuum.

In §10.1.2 the norm is an explicit real-valued function on a
vector space. The three printed axioms suffice to prove
nonnegativity by adding x and −x. The scalar field norm stands
for absolute value over ℝ or modulus over ℂ. The induced metric
uses the metric axioms proved in §9.1.1. The Banach criterion
rewrites the Cauchy and convergence conditions from §9.5.1 in
terms of this norm, allowing different choices on one space.

Examples 5 and 6 have one proof for the finite power norm.
For p > 1 apply the Minkowski inequality in Volume I,
p261_l18, to the list of component norms after the triangle
inequalities in the factors. For p = 1 simply sum them.
The extra power q−p of each component in the q-th power
sum is bounded by the same power of the p-norm. This proves
(10.5) without dividing by a possibly zero norm.

The maximum in (10.7) uses the product norm. In positive
dimension (10.6) follows from Example 6 of §9.1 by taking
the second vector to be zero. Completeness in Example 5
uses both directions of (10.8) and completeness in the
maximum metric from §9.5.

For Example 7 take the subspace of sequences with summable
p-th powers of the magnitudes. A bound on all initial segment
norms is equivalent to summability with the same bound on
the norm. Apply the finite Minkowski inequality and comparison
of exponents on these segments. The upper comparison with
the sum norm in (10.8) uses the common domain ℓ¹. For a
nonzero sequence, the tail falls below any one fixed nonzero
coordinate magnitude, so the largest magnitude is attained.
The zero sequence is separate.

The finite coordinate inclusion extends vectors by zeros over
the given scalar field. For completeness, use a coordinatewise
limit and pass to the limit separately on every finite initial
segment of the difference from a fixed late term. The common
bound shows that this difference belongs to ℓᵖ and gives the
required norm convergence.

For Examples 8 and 9 the scalars may be real or complex. The
maximum norm on a nonempty segment is attained by compactness.
For completeness apply Example 4 of §9.5 to both components.
The integral norm uses a < b as in the integral metric of §9.1.
Apply that metric to the magnitude and zero for definiteness
and the limit as p increases. The pointwise triangle inequality
for magnitudes followed by Volume I, Exercise 6.2.4(c), gives
the integral triangle inequality.

For incompleteness take the ramps in Figure 9.2, with any center
strictly inside the segment. Each difference has magnitude d ≤ 2,
so dᵖ ≤ 2ᵖ⁻¹ d for p ≥ 1. This transfers the Cauchy estimate
from p = 1. If the ramps converged, their real parts would
converge for p = 1 by the pointwise real-part bound and, for
p > 1, Volume I, Exercise 6.2.4(b) with the constant function
one. The argument in §9.5 already rules out this conclusion.

### §10.1.3 Inner products in vector spaces

Zorich's first variable is linear and the second is conjugate
linear. Definition 5 keeps these conventions for both real and
complex scalars. The first three axioms imply that the diagonal
is real, so its real part expresses the order in condition (d).
Condition (e) uses exactly the diagonal test in the book.
The three-dimensional illustration on PDF 62:42–44 is the
real case of Example 10 with three coordinates.

For ℓ² compare each product magnitude to half the sum of the
two squares before adding the series. For C[a,b] the integrated
function is the pointwise product on the nondegenerate closed
segment, extended by zero elsewhere. Its continuity on that
segment justifies addition under the integral sign. The norm
axioms at p = 2 establish nondegeneracy for ℓ². For C[a,b]
the integral argument in Problem 5(a) gives the result directly.

For (10.16)–(10.17), substitute −b/c in the expansion on
PDF 63:30 and multiply by the positive c. Exchange the arguments
when only the other diagonal is positive. On PDF 63:46 the
reference to (10.17) for the substitution λ = −b must refer
to the expansion on line 30, since (10.17) has no λ. This
substitution proves b = 0 when both diagonal values vanish,
even for a degenerate nonnegative form. With nondegeneracy
the inequality is strict for noncollinear vectors. Collinearity
means either vector is a scalar multiple of the other, including
the case where one of them is zero.

For (10.18), first prove homogeneity by multiplying the scalar
by its conjugate. Squaring the triangle inequality reduces the
proof to the mixed-term bound from (10.16). The terminology
on PDF 64:31–35 distinguishes Euclidean, unitary, Hilbert and
pre-Hilbert spaces according to the dimension, scalar field
and completeness specified in this edition.

### §10.1.4 Problems and exercises

In Problem 1(c) choose coordinates using a finite basis. The
sum of coordinate differences in magnitude, weighted by the
respective basis lengths, controls the variation of either norm.
This proves continuity in coordinates before any identification
of topologies. Minimize and maximize their ratio on the compact
coordinate sphere. A nonzero vector can be scaled onto the
sphere, and the all-zero space is treated separately.

Problem 1(d) refers to ℓ from Example 2, where both the sum and
the supremum may be infinite. The common domain for these two
finite norms is ℓ¹, already infinite-dimensional by Example 7.
On it the maximum exists, and blocks of ones give unbounded
ratios of the sum norm to the maximum norm. The printed domain
remains open with links to the obstruction and correction.

Problems 2(a)–(c) and 3(a) return to the proofs in Examples 5,
9 and 7. For 3(b), the subspace from Example 2 embeds into ℓᵖ
for every finite p ≥ 1. The truncations of the geometric sequence
of ratio one half converge there, with error bounded by the
tail of the geometric series. A limit in the smaller space
would have to be this same sequence by the triangle inequality.

Problem 4(a), PDF 65:22–24, returns to the two norms on C[a,b]
for a < b. Both use the same real or complex function space.
The proof cites the norm axioms and completeness results from
Examples 8 and 9 separately, since completeness depends on the
chosen norm. The integral case covers every finite real p ≥ 1.

For Problem 4(b), PDF 65:25–26, use zero extensions to represent
real or complex functions on [a,b] without introducing extra choices
of values outside the interval. The space uses the Riemann criterion
of boundedness and continuity almost everywhere relative to the
segment. Pointwise equality still distinguishes endpoint values.

The counterexample is one at a and zero elsewhere. For any tagged
partition and every real p ≥ 1, the sum for the p-th power of its
magnitude lies between zero and the first subinterval's width,
which tends to zero with the mesh. The interval integral in (10.12)
has this same value because the integrand vanishes almost everywhere.
This contradicts the first norm axiom. The proof uses no completeness
or quotient construction.

Problem 4(c), PDF 65:27–28, takes the quotient of the Riemann
space of Problem 4(b) by its subspace of functions vanishing
almost everywhere on [a,b]. All representatives remain
Riemann-integrable. Remove a measurable null set containing the
discontinuities and the left endpoint to get measurability on
the remaining segment. Boundedness then gives finite integral
of the p-th power for every finite p ≥ 1.

The zero-integral criterion for nonnegative functions proves
that the kernel is exactly the null subspace. Applying this
to differences shows that every linear projection preserving
(10.12) as a norm identifies precisely these pairs. Equality
almost everywhere preserves the integral. After passing to
classes, the same zero criterion gives definiteness, and scalar
homogeneity follows by pulling the scalar out of the integral.
The proof uses the integral Minkowski inequality on the original
representatives for the triangle inequality.

Problem 5(a), PDF 65:29–30, uses Example 10 for the real and
complex coordinate sums. Example 12 now checks (10.15) directly
from the properties of integration. The diagonal is the integral
of the squared magnitude. If the integral is zero, the integrand
vanishes almost everywhere. By continuity on the nondegenerate
closed segment it vanishes at every point, including both endpoints.

The common space C[a,b] is defined in ScalarCurves. The Hermitian
axioms and coordinate checks in HermitianForms and the integral
proof in ContinuousProducts require no completeness assertion.

Problem 5(b), PDF 65:31–32, uses the same pointwise function space
as Problem 4(b). The pointwise product of f with the conjugate of g
is bounded and continuous outside the union of two null sets. Its
integral is therefore defined. Taking g = f gives the square of
(10.12) for p = 2. The function supported at the left endpoint
pairs to zero with every g since the integrand vanishes almost
everywhere, yet its value at a is one. This violates nondegeneracy
in Definition 6 over either scalar field.

For Problem 5(c), PDF 65:33–34, take the same vector quotient as
in Problem 4(c). In any linear identification preserving (10.15),
the images of f and g coincide exactly when the image of f − g has
zero diagonal. By Problem 5(b) this diagonal is the squared p = 2
quantity from Problem 4, so the images agree precisely when f = g
almost everywhere. Conversely, replacing both representatives
preserves the integral because the integrands agree off a null set.
The proof checks conjugate symmetry, first-variable linearity and
nonnegativity on representatives, then obtains nondegeneracy from
the description of the zero class.

In Problem 6, PDF 65:35–39, the function is continuous and nonzero
on [a,b]. Values outside the segment play no role. By the intermediate
value property the function has constant sign, so one may negate it
without changing the product of the integrals. For positive f on
a nondegenerate segment, the inner product (10.15) of √f and 1/√f
equals b − a. Their diagonal terms are the integrals of f and 1/f.
Thus (10.16) yields the desired bound. The constant function one
attains it. The proof also covers a = b, when both integrals vanish.

In §10.2.1 Definition 1, PDF 66:6–12, the domain and target are
vector spaces over one field K. The definition applies in particular
to the book's real and complex spaces. It requires only additivity
and scalar homogeneity. The associated linear map retains the
original function, so Ax and A(x) have the same interpretation.
The equivalence with a unique bundled linear map is a representation
check supplied here.

For §10.2.1 Definition 2, PDF 66:13–22, the product is a dependent
function type indexed by Fin n, so distinct coordinates can belong
to different vector spaces over the same field. Updating one entry
leaves all other entries fixed. Applying Definition 1 to the resulting
function of a single variable gives precisely the two coordinate
laws of a multilinear map. The supplied equivalence with a unique
such map justifies representing ℒ(X₁,…,Xₙ;Y) by MultilinearMap K X Y.

The identification X₁ = X at PDF 66:23–26 uses the one-tuple with
entry x to represent x. Updating the only coordinate replaces the
whole tuple. Definition 2 therefore reduces to Definition 1. The
supplied proof recovers a linear map by evaluating on one-tuples
and reverses this operation by taking their only entry. It proves
that both composites are identities.

At PDF 66:27–28, bilinearity and trilinearity refer to two and
three variables, respectively. The supplied check writes out
Definition 1 separately in every position. Conversely the two or
three tests imply Definition 2 by considering each possible index
of Fin 2 or Fin 3. The factors may be different vector spaces.

PDF 66:29–32 points to Examples 9–11. The supplied proof uses
the coordinate decomposition (10.20) from Example 9, expressed
as a sum of vectors supported on individual axes. With at least
two coordinates, each such vector has a zero entry. A separately
linear map sends it to zero. If the map is linear on the product,
it sends the sum to zero as well. On two copies of the scalar
field, multiplication is separately linear and projection is
linear on the product. Both take the value one at (1,1), so
neither can satisfy the other condition.

The terminology at PDF 66:33–36 is algebraic. Functionals have
the scalar field as target, including the real and complex cases.
The target of a transformation may be an arbitrary vector space
over that field. A linear operator acts on its own domain. The
supplied check uses the uniqueness results for Definitions 1 and 2
and introduces no continuity or boundedness requirement.

At PDF 66:38–43, the finite numerical sequences are precisely
the elements of the span of the coordinate vectors from §10.1.1.
The first coordinate has Lean index 0 and weight 1. In general
the coordinate with index i has weight i + 1, cast into the same
scalar field. A tail that is zero from index N remains zero from
that index. Distributivity and commutation of the two scalars
give additivity and homogeneity entry by entry.

PDF 66:44–46 uses real continuous functions on the closed
interval. The point x₀ belongs to the interval and may be either
endpoint. It stays fixed in both linearity checks. The resulting
function of f determines a unique real linear functional by the
representation of Definition 1.

In Example 3, PDF 67:3–6, extend a real continuous function on
[a,b] by zero for the interval integral. Only the restriction
to [a,b] is used for continuity. Each subinterval [a,x] with
a ≤ x ≤ b inherits this continuity, hence integrability. Additivity
and homogeneity of integration give the two laws of Definition 1.
Taking x = b yields the functional on the full interval, including
the case a = b.

At PDF 67:7–10 the upper endpoint x varies over [a,b], so
the image of f must itself be a continuous function. For x and
y in the segment the difference of its values is the integral
of f from y to x. Its magnitude is at most ‖f‖∞ |x − y|, which
gives continuity even at the endpoints. The two linearity laws
from Example 3 hold for each x and hence for the entire curve.

The statement at PDF 67:11 concerns all four preceding examples.
It combines their separate linearity checks with independent
quantifiers, so the choice of a point for evaluation imposes no
condition on the sequence operator or either integral.

The scan for PDF 67:13–14 shows n copies of the real field
and a real target. With all entries but i fixed, the product is
the variable entry times the product over the complement of {i}.
Distributivity and associativity give Definition 1 in this entry,
so Definition 2 applies. This argument also works when some fixed
factor vanishes. The isolated A on extracted line 15 labels the
arrow in the next example.

At PDF 67:15–17 the space and inner product are arbitrary over
the reals. Use the axioms of §10.1.3 directly. The first argument
is linear by definition. The second is additive and a scalar
emerges conjugated. Since real conjugation is the identity, this
is exactly the second linearity condition in the bilinear test.
The proof needs no choice of basis or finite-dimensionality.

For PDF 67:18–22, use positively oriented orthonormal coordinates
on Euclidean three-space. Mathlib supplies the coordinate formula
for the cross product. Cyclic addition on Fin 3 lets one expression
stand for the three components. Distributivity in each component
proves additivity and homogeneity separately in the two vectors.
The bilinear test of Example 6 works also for this vector target.

At PDF 67:23–28, a basis indexed by Fin n records the stated
dimension and identifies the coordinates of each vector. The
matrix uses vectors as rows, exactly as printed. In the expansion
the determinant of the transpose gives the same number and lets
the permutation choose a column in each row. Replacing one input
changes one factor per term. The separate linearity of the product
established in Example 5 therefore applies. The permutation signs
are fixed, so the two linearity laws pass to the finite sum.

PDF 67:32–68:17 uses a finite family of possibly different spaces
over a common field. A dependent function represents a product
vector. Its summand in (10.20) has one designated coordinate and
zeros elsewhere. The restriction in (10.21) is a linear map from
the corresponding factor into the target. Applying the given map
to (10.20) gives (10.22). Conversely, coordinatewise addition and
scalar multiplication commute with the indicated finite sum, so
Definition 1 holds for any family of linear component maps.

In Example 10, PDF 68:18–27, the target is a finite product of
possibly different vector spaces over one field. Projecting the
two equalities in Definition 1 onto the i-th coordinate proves
linearity of the corresponding map from the domain to the i-th
factor. The full tuple consists of these values. Conversely,
equality in each coordinate implies equality in the product.

The matrix in PDF 68:28–44 has entries of different types.
Entry (i,j) is linear from the j-th input space to the i-th
output space. The sum in row i thus belongs to the correct
output space. Example 10 produces a linear map for each row.
Restricting that map to the input axes as in Example 9 gives
its entries. The converse first uses Example 9 to show each row
sum is linear and then assembles them using Example 10.

At PDF 68:45–48 the component spaces are real lines. For an
entry map L, homogeneity applied to t times one gives L(t) = L(1)t.
Substitution in (10.23) gives the ordinary numerical matrix action
with n rows and m columns. Evaluating at each unit vector recovers
the corresponding column. Conversely, real scalar multiplication
defines linear entry maps, so Example 11 applies.

For Definition 3, PDF 68:50–69:14, the domain and target have
their own norms. The multilinear map has no continuity or
boundedness hypothesis. In (10.24) only tuples with every entry
nonzero contribute. Their norm products are positive, and each
real ratio is nonnegative. The extended nonnegative real supremum
allows an unbounded set of ratios. If a zero factor space leaves
no admissible tuples, its empty supremum in this order is zero.

The notation discussion at PDF 69:15–24 distinguishes vector
norms from the transformation norm. Lean infers the ambient
vector space in ‖x‖ from the type of x. The transformation norm
is written explicitly as MultilinearTransformationNorm.

In (10.25), PDF 69:25–37, each nonzero input is divided by its
own norm. The positive real divisors embed isometrically into the
real or complex scalar field. By multilinearity the norm of the
normalized output is exactly the ratio from (10.24). Each tuple
so obtained consists of unit vectors, and every unit tuple maps
to itself. Both suprema are taken in the same extended order as
Definition 3. No boundedness assumption is needed.

For PDF 69:38–44, regard the linear transformation as a map on
one-tuples via the identification of §10.2.1. The denominator in
(10.24) then has a single factor. Sending a vector to its one-tuple
and a tuple to its only coordinate preserves the nonzero condition.
The same correspondence preserves the unit condition in (10.25),
so both suprema give the stated linear transformation norm.

For PDF 69:45–50, the finiteness hypothesis allows conversion
of the transformation norm to a real number. The rendered scan
gives a non-strict inequality. If every entry is nonzero, the
corresponding ratio is bounded by the supremum in (10.24).
Multiply by the positive product of input norms. If an entry is
zero then multilinearity gives zero output and the product of
the input norms also vanishes.

In (10.28), PDF 69:51–53, the preceding finite-norm hypothesis
remains in force. As in (10.26), take the map on one-tuples
corresponding to the original linear transformation. Evaluating
(10.27) on the tuple with entry x gives the printed non-strict
inequality because the product of the input norms is just ‖x‖.

On PDF 69:54–59 the estimate (10.29) is non-strict and the
text ranges over all real M. Keep this condition unchanged.
By (10.27) a finite norm is admissible. Every admissible M
bounds the ratios in (10.24), so the norm is the least admissible
nonnegative constant. If any tuple has every vector nonzero, its
positive product of norms forces M ≥ 0, yielding the printed claim.

Without such a tuple the product is always zero and multilinearity
forces every output to vanish. A single zero-dimensional real
input space with the zero map is a concrete example. Its norm is
zero under the empty supremum convention in Definition 3. Every
real number works in (10.29), and subtracting one from any proposed
lower bound contradicts that bound. Thus the printed statement
needs a qualification even though the inequality itself does not.

Definition 4 on PDF 70:3–8 quantifies over one real number M
before the input vectors. The product of their norms is nonnegative,
so replacing M by its absolute value preserves the estimate. This
retains the original existence condition even when there is no
tuple of nonzero inputs. It does not identify the two sets of
admissible constants.

PDF 70:9–10 equates boundedness and finiteness of the norm.
Every admissible real M bounds the supremum in (10.24) by its
finite image in the extended nonnegative reals. Conversely a
finite norm gives its real value as the constant in (10.27).
This reasoning uses only the upper bound on the ratios and
therefore also covers an empty family of ratios.

PDF 70:11–15 identifies the norm with the greatest semiaxis length
of the image ellipsoid. To supply the Euclidean geometry implicit in
the text, use an orthonormal eigenbasis of the symmetric map A* A.
Its images by A are orthogonal. Unit coordinate vectors in this
basis parametrize the original sphere, so their images give exactly
the centered ellipsoid. The sum of squares of the weighted semiaxis
lengths is bounded by the square of the greatest length. The basis
directions attain the individual lengths, so (10.26) gives equality.
The parametrization allows zero semiaxes and includes points inside
the projected disk if the map has a kernel. In dimension zero the
unit sphere and index family are empty, the supremum is zero, and
attainment is asserted only in positive dimension.

PDF 70:16–18 calls the real factor t in ‖A x‖ = t ‖x‖ the
coefficient of dilation of x. Restricting to x ≠ 0 as in (10.26)
makes t unique and nonnegative. Dividing by ‖x‖ gives exactly
the ratio in the first supremum in (10.26), and each such ratio
scales the original length to the image length. The set embeds
these real factors into the extended nonnegative reals to allow
an infinite least upper bound.

PDF 70:19–21 states finiteness of the norm without a proof.
For each input space the supplied proof repeats the coordinate
sphere argument of §10.1.4, Problem 1(c). The length of the
vector represented by a unit coordinate tuple has a positive
lower bound. Normalization gives a common upper bound on all
coordinates of vectors of length one. Expand each input in
its basis and use multilinearity to take out the scalar factors.
The triangle inequality gives a finite sum of bounds independent
of the unit inputs. Formula (10.25) now proves finiteness. Only
the input spaces need to be finite dimensional. The linear case
uses the one-variable identification in §10.2.1. Line 21 also
begins the next statement about infinite-dimensional spaces.

PDF 70:21–23 explicitly points forward to Example 1′ (70:26–30).
The operator is the map already proved linear in Example 1.
The inclusion of eventually zero sequences into ℓᵖ keeps each
sequence unchanged and induces its norm. Here p is an extended
nonnegative exponent with p ≥ 1, including all the finite exponents
in (10.10). The coordinate vector with Lean index i has norm one
and is sent to i + 1 times itself. By (10.26) this bounds the norm
below by every natural number. The space cannot be finite dimensional
by the preceding result. The claim and the example share one proof.

PDF 70:31–33 uses the functional of Example 2 and the maximum
norm of (10.11). The specified point witnesses nonemptiness of the
interval. Evaluation has absolute value at most one on the unit
ball and exactly one for functions taking value one at that point.
The constant function one is on the unit sphere, so (10.26)
gives the asserted equality, including on a singleton interval.

PDF 70:34–41 changes the norm on the same vector space of
continuous functions. The inclusion into L¹ is injective because
continuous functions agreeing almost everywhere on [0,1] agree
everywhere there. The induced norm is the integral of the absolute
value, the p = 1 instance of (10.12). As in the text, xⁿ has
integral 1/(n+1) and value one at the right endpoint, so the
ratios in (10.26) grow without bound. The induced norm is used
locally in this computation. PDF 70:42–44 specifies the maximum
norm on C([a,b],ℝ) by default in subsequent passages.

PDF 71:3–13 uses the maximum norm and the same interval
integrand as Example 3. The absolute value of the integral is
bounded first by the integral of the absolute value, then by
that of one. The proof gives this estimate on every initial
segment. At b the bound is b − a and the constant function
one realizes equality. This includes the case a = b.

PDF 71:14–29 takes the maximum of the absolute values of the
integrals up to x. The estimate from Example 3′ applied on [a,x]
bounds each by the integral of the absolute value, hence by x − a.
The maximum is at most b − a. Evaluating the image of the constant
function one at b gives the reverse bound and (10.26) gives equality.

PDF 71:30–31 invokes Definition 3. The product of the absolute
values of nonzero inputs is positive and equals the absolute value
of their product. Hence every admissible ratio is one. The tuple
of ones realizes that value for every number of inputs.

PDF 71:32–35 applies (10.16) to the bilinear form of Example 6
with the natural norm (10.18). Taking square roots bounds every
admissible ratio by one. Equal arguments realize this ratio
provided their common value is nonzero. The description of
Euclidean spaces on PDF 64:31–33 does not exclude dimension zero.
In that dimension (10.24) has no admissible pairs and its
supremum in the extended nonnegative reals is zero. The Lean
counterexample uses Euclidean space with no coordinates. The
corrected criterion applies to any real inner product space.

PDF 71:36–40 computes the norm of the cross product. Use the
Euclidean norm for both inputs and the result, transporting the
coordinate expression of Example 7 by the linear equivalence
between Euclidean vectors and their coordinates. By (10.25)
it suffices to consider unit vectors. The sine of their angle
is at most one and equals one for the first two basis vectors.

PDF 71:41–50 interprets the determinant from Example 8 as
volume. Transpose the row matrix of coordinates to use the
basis determinant. In orthonormal coordinates this is the
oriented volume, whose absolute value is the measure of the
parallelepiped. The product of the lengths bounds this measure,
with equality for pairwise orthogonal vectors. The orthonormal
basis attains one in (10.25).

The basis on PDF 67:23–28 was arbitrary. For that basis the
alternating determinant is the orthonormal determinant times
the determinant of the orthonormal basis written in the given
coordinates. The absolute value of this factor is the exact
norm. Replacing the unit basis vector by twice itself on the
Euclidean line makes the norm one half. Thus Euclidean space
alone does not guarantee the asserted normalization.

PDF 72:3–8 recalls the convention of §10.1, Example 6. The
direct product uses the p-norm of (10.9), including the maximum
norm when p is infinite. The algebraic identification with tuples
transports (10.21) and (10.22) without changing coordinates.

PDF 72:9–30 expands the map by coordinate restrictions. The
triangle inequality, the estimate on each map and the bound of
each coordinate norm by the product norm yield the upper bound.
Embedding a single input on its axis preserves its norm, giving
the other inequality. To include infinite transformation norms,
derive the estimate of (10.28) directly from the ratios in (10.26)
in the extended nonnegative reals. At zero the output vanishes.

PDF 72:31–33 applies the product norm estimates to the output
tuple from Example 10. Each coordinate is bounded in norm by
that of the tuple. Decomposing the tuple as a sum in (10.20)
bounds its norm by the sum of the lengths of its coordinates.
Taking the transformation norms gives the two inequalities,
including for the maximum norm and for unbounded maps.

PDF 72:34–39 estimates the blocks from (10.23). A block in
row i and column j maps the j-th input space to the i-th output
space. Example 10′ bounds each row norm by the total norm and
the latter by the sum of the row norms. Example 9′ applied in
each row gives the two bounds for the blocks.

There are n rows and m columns. The scan sums i to m and j to
n with entries Aᵢⱼ. This is meaningful as written for square
arrays, treated by the explicit square specialization. For one
input and two outputs the index j in the printed sum ranges over
two values, although the only valid column is the first. The
rectangular proof uses i from 1 to n and j from 1 to m.

PDF 73:7–48 gives the continuity criterion for multilinear
transformations. The topology on the finite product is represented
by its maximum norm, as used in the proof. First (10.27) gives
boundedness. Expand the difference at x with increment h over
nonempty subsets of slots filled by h. Each term is bounded by
(10.29). The resulting sum is continuous in h and vanishes at
zero because every product has an increment factor. This proves
continuity everywhere and in particular at the origin.

In the last implication the scan assumes max ‖xᵢ‖ < δ and then
substitutes vectors of norm δ. Use δ/2 instead, fixing ε = 1
since only a finite upper bound is needed. Multilinearity pulls
out the factor (δ/2)ⁿ. Keep the term ‖A 0‖ in the bound so the
proof also applies to the empty product. For positive arity that
term is zero. Passing to the supremum in (10.25) yields a
non-strict inequality, which suffices to prove the printed
conclusion without changing the statement.

PDF 74:3–6 refers back to Example 1 and its norm in Example 1′.
Forming the one-tuple and projecting onto its only coordinate
are continuous, so Proposition 1 identifies finite linear norm
with continuity. The topology on the finite sequences in this
example is induced by the ℓᵖ norm of Example 1′. With this norm
the operator has infinite norm, hence is discontinuous. On a
finite-dimensional domain the finite norm result on PDF 70:19–21
and the same criterion give continuity for every linear map.

PDF 74:7–13 selects the continuous transformations from the
previously defined multilinear and linear maps. The two notations
agree in one variable. Composing a continuous linear map with
the projection gives the continuous map on one-tuples. Conversely
the map sending a vector to its one-tuple is continuous, so this
identification also preserves continuity in the reverse direction.

PDF 74:14–30 defines both operations by evaluation on an
arbitrary tuple. They coincide with the operations already on
multilinear maps. The continuous maps form a submodule with
exactly the set of PDF 74:7–11 as carrier. The zero map is
constant, and continuity of addition and scalar multiplication
proves closure. The vector space laws are inherited from the
ambient multilinear maps.

PDF 74:31–78 first uses Proposition 1 to justify passing from
the extended transformation norm to a finite real number. If
that number is zero, (10.27) forces every image to be zero.
Conversely the zero transformation has all its ratios zero.
For a scalar multiple, the absolute value of the scalar factors
out of the supremum. For a sum, the triangle inequality bounds
each ratio by the sum of the corresponding two ratios, hence
by the sum of their suprema. This verifies the three axioms of
Definition 1 in §10.1.2 for the submodule on PDF 74:14–30.

PDF 75:3–7 uses the transformation norm throughout. The core
normed space axioms use the real value from Proposition 2.
For linear maps the carrier is precisely the set from PDF
74:12–13 with its pointwise operations. The identification
with one-input transformations preserves these operations
and the transformation norm by its definition in (10.26).
The two normed structures are explicit so the chosen norm can
be used locally without altering any other function space.

PDF 75:8–25 concerns two continuous linear maps A and B.
Their composition belongs to the same class by continuity of
composition. Apply (10.28) for B to A x and divide by ‖x‖ for
each nonzero x. In (10.26) the fixed factor ‖B‖ passes outside
the supremum. Both transformation norms are finite by the
one-variable continuity criterion, so their product has the
stated real value.

PDF 75:26–76:9 prints the one-input proof and specifies the
same argument for multilinear maps. Apply it for all arities
using (10.27) with the product P of the input norms. At a fixed
tuple choose the Cauchy tolerance ε/(P+1), which also works
when an input vanishes. The images converge by completeness
of the target. At each slot pass both linearity identities to
these limits.

Keep one index fixed in the Cauchy tail and pass to the pointwise
limit in the other. This preserves the non-strict bound εP on
the difference at every input. Adding back the fixed map gives
a bound on the limit by the norm of the fixed map plus ε, and
Proposition 1 gives continuity. The same difference estimate
with ε/2 gives convergence in the metric of Proposition 2. No
input space is assumed complete.

PDF 76:13–62. Proposition 4 writes the input length as `m + k` with `k` the number of
remaining arguments. This includes `m = n` via the unique empty tuple and its empty
product of norms. The calculation also works for an empty initial group.
[TransformationArguments](Chapter10/TransformationArguments.lean) splits and rejoins
dependent tuples, tracking changes in a single slot. In (10.30) each fixed initial
tuple gives a continuous map on the remaining entries. The inner norm is therefore
finite. Expanding it and dividing by the positive initial product yields the joint
ratio. The two inequalities for the suprema use joining and splitting respectively.
Proposition 1 transfers continuity in both directions. The inverse identities and
preservation of addition and scalar multiplication supply the verification left to the
reader on lines 60–62. The norm on both spaces is the one proved in Proposition 2.

PDF 76:63–66. Write the positive number of inputs as `n + 1`. Each unary
transformation uses a one-tuple as its argument, with the identification of PDF 74:12–13.
`Target` keeps the normed structure with each successive output space. Form the
innermost one-input space first and proceed from right to left, applying Proposition 4
at every split. For one input the identification is the identity, so no further
split is needed. Composition of the resulting linear isometries preserves the norm.

PDF 77:4–6. Exercise 1(a) starts with the two laws of Definition 1. Bundling the
same function as a linear map allows the finite-basis estimate of PDF 70:19–21 to
be used with a single input. The equivalence from Proposition 1 then gives continuity.
No dimension or completeness assumption is added to the target.

PDF 77:7–8. The multilinear analogue of Exercise 1(a) assumes finite dimension in
each input. The spaces may differ and the target is arbitrary. The separate linearity
conditions in Definition 2 put the given function under the estimate of PDF 70:19–21.
Proposition 1 then gives continuity for the product topology on the entire domain.

PDF 77:9–11. A normed-space isomorphism is a linear equivalence with continuity
of the map and its inverse. This definition does not require equality of norms.
Equal finite dimensions allow both bases to use the same index set. Reading the
coordinates in one basis and reconstructing the vector in the other gives a linear
equivalence, including in dimension zero. Exercise 1(a) proves each continuity claim.

PDF 77:12–13. Exercise 2(b) gives no particular counterexample. We take all bounded
real sequences with their supremum norm and the range of multiplication by
`1/(n+1)²` with the inherited norm. The index set ℕ is discrete, so bounded continuous
functions on ℕ model exactly these sequences. The multiplier is injective and hence
identifies the two vector spaces algebraically. The sequence `1/(n+1)` would require
the unbounded preimage `n+1`. The truncated preimages give uniform approximation
with error at most `1/(N+1)` when the first omitted index is `N`. Thus the range
is not closed. Any isomorphism in the sense of the exercise would transfer
completeness because its two continuous linear maps are uniformly continuous.
This would make the range closed, a contradiction. Part (a) excludes finite
dimension on either side.

PDF 77:14–18. Take a nondegenerate interval `a < b`, as required for the exercise.
On a singleton or an empty interval the function space is finite-dimensional and
Exercise 1(a) makes every such identity continuous. For the first norm we integrate
the absolute value after the change of parameter `t ↦ a + (b − a)t` on the unit
interval. The map into L¹ is injective on the original continuous functions. The
second norm is the ordinary maximum norm. Their two induced topologies are explicit
in the statement. Composing the proposed continuous identity with evaluation and
undoing the change of parameter would contradict the infinite transformation norm
of endpoint evaluation on PDF 70:34–41.

PDF 77:19–20. Exercise 3 is a direct specialization of Exercise 1(b). The
dimension of the Euclidean space is independent of the number of input slots.
The printed hypothesis of continuity at some point is retained, although finite
dimension already gives joint continuity. Taking continuity at an arbitrary tuple
yields the conclusion. The target may be any real normed space.

PDF 77:21–24. Use the real Euclidean adjoint and the printed product order
`A ∘ₗ LinearMap.adjoint A`. Moving the first factor to the other side of the
scalar product gives `μ ‖x‖² = ‖A* x‖²` on an eigenvector. Since the eigenvector
is nonzero the squared length on the left is positive. The proof includes the
possible eigenvalue zero.

PDF 77:25. A list with a final eigenvalue has positive length, written as `m+1`.
The nondecreasing entries exhaust the real eigenvalues of A A*. Repetitions are
allowed. Only the greatest entry μ matters. Use an orthonormal eigenbasis, as in
the calculation of the longest semiaxis on PDF 70:11–15. The squared length of
A* y is bounded by μ times the squared length of y. Applying (10.16) to x and
A* A x bounds the length of A x on the unit sphere. If μ is positive, A* y for
a μ-eigenvector y gives equality in the ratio formula (10.26). If μ vanishes,
the bound forces the norm to vanish. The transformation norm takes values in
the extended nonnegative reals, so the square root enters via `ENNReal.ofReal`.

PDF 77:26–27. The hypothesis of invertibility is bundled as a linear equivalence.
Write B for the inverse of A. The inner product identity gives B* A* y = y. For an
eigenvector y of A A* with eigenvalue μ this says μ B* B y = y, which excludes
zero. Part (a) makes μ positive. Applying B shows that B y is an eigenvector
of B B* with eigenvalue 1/μ. Applying the same calculation to B accounts for
every eigenvalue of B B*. Thus part (b) for B uses the reciprocal of the first
entry of the ordered list for A.

PDF 77:28–37. Exercise 4(d) specifies “some basis”. For an arbitrary basis
the first bound can fail even if the two basis vectors are orthogonal. Take
`T(x,y) = (y,0)` in the Euclidean plane. The coordinate bound gives operator
norm at most one, attained on the second unit vector. In the basis `(e₁, 2e₂)`
the first row is `(0,2)`. Hence the maximum row length is at least two.
The original statement is retained as `matrixNormEstimates` with the finite
operator norm represented by its real value, as justified by PDF 70:19–21.

PDF 77:28–37, correction. In an orthonormal basis the i-th row represents A* eᵢ.
Applying A to this row and reading the i-th coordinate gives its squared length.
Formula (10.27) then bounds the row length by the operator norm. For a unit input,
(10.16) bounds the square of each output coordinate by the corresponding squared
row length. Sum and apply (10.26). Finally, summing the squared row bounds gives
the last estimate. Positive dimension is implicit in the printed maximum.

PDF 77:38–46. Keep the original real polynomial vector space. Map a polynomial to
its restriction to the unit interval in L². Equality almost everywhere gives
equality of the continuous restrictions and hence polynomial equality. The induced
norm is the printed square root of the integral of the square. All integrands here
are continuous. To test differentiation, use the powers from the endpoint example
on PDF 70:34–41. Their squared lengths are `1/(2n+1)`. Passing from `xⁿ⁺¹` to
`(n+1)xⁿ` increases length by a factor at least `n+1`, precluding a finite norm
in Proposition 1. The polynomial norm instances are local to the proof.

PDF 77:47–49. Integrating the pointwise inequality `x² P(x)² ≤ P(x)²` on the
unit interval bounds the norm of multiplication by x by one. On `xⁿ` the squared
ratio in (10.26) is `(2n+1)/(2n+3)`. Given a proposed smaller norm M, take n
large enough that `1/(n+1) < 1 − M²`. The squared ratio then exceeds M²,
contradicting (10.27). This reasoning uses only the supremum in the definition.

PDF 77:50–51. Use the projections onto the two coordinate axes in the real
Euclidean plane, as requested. Both maps are idempotent. Each fixes its unit
basis vector and shortens or preserves every other length, giving norm one by
(10.26). The second projection vanishes on the range of the first, so the
composition has norm zero. The comparison uses the same continuous operator
norm as the supplement to Proposition 2.

PDF 78:5–25 and 78:49. The unnumbered display after the final extracted line is
part of footnote 1. The filter of increments uses both `h ≠ 0` and `x + h ∈ E`.
Given ε positive, the little-o estimate with ε/2 makes the quotient strictly
smaller than ε. Conversely multiply the quotient bound by the positive input
norm. Equation (10.31) holds for all admissible points including the base point
itself. A total function represents the map on E, with no conditions on its
values off E. The continuous linear part belongs to the space built in §10.2.3.
Definition 2 records the differential as a relation until uniqueness is proved.
The comparison with §8.2 introduces no dependency on another volume.

PDF 78:26–79:12. Equation (10.32) and the printed choices `L = L₂ − L₁` and
`α = α₂ − α₁` give `L h = −α(h)` upon subtracting the second equation from
the first. The display on PDF 78:44 omits this minus sign. The proof uses the
correct subtraction (`p078_l44_subtraction`) and then takes norms, which removes
the sign. For h nonzero the interior condition makes t h an admissible increment
for all sufficiently small nonzero t. The ratio in footnote 1 times ‖h‖ is
constantly ‖L h‖ there and tends to zero. Linearity handles h = 0. This proves
uniqueness and also the literal equality (`p078_l44`) afterwards, because both
differences vanish.

PDF 79:13–23. The input to the derivative function is a point of the subtype E,
so choosing the pointwise differentials does not assign arbitrary values outside E.
The codomain is the space of continuous linear transformations from §10.2.3.
The pointwise property in Definition 2 characterizes this function uniquely.
The definition imposes no continuity assumption on the dependence on x.

PDF 79:24–26. Equation (10.31) with h = 0 forces the remainder to vanish at
zero. For sufficiently small nonzero increments, the little-o bound with
tolerance one bounds the remainder by ‖h‖. The interior hypothesis makes these
increments admissible. Both terms of the expansion therefore tend to zero.
Substituting h = y − x proves continuity of the given mapping at x.

PDF 79:27–28. The source recalls the case of real functions. A self-contained
witness is the absolute value function. Use tolerance 1/2 in the remainder
estimate and a small positive h. Adding the two equations (10.31) for h and
−h eliminates the linear terms. The two remainders must sum to 2h, although
each has magnitude at most h/2.

PDF 79:30–40. The remark rewrites Definition 1 at a fixed base point a. Its
display uses L(x) while x tends to a. We read this as the single operator at a
from Definition 1. Allowing an arbitrary operator depending on x would change
that condition. The points in A and B have differences in X and Y respectively.
Translating by a identifies nonzero increments with points different from a.
Both substitutions preserve the little-o estimate. The resulting equivalence
explains the convention in the last three lines about later vector notation.

PDF 79:41–80:9. The proof of rule (a) is supplied here from Definition 1.
For a map differentiable only at the given point, `differentialAt` selects the unique
operator from Proposition 1. In the linear combination, multiplying a remainder
by a scalar multiplies the norm ratio by its magnitude. Adding the resulting
little-o remainders gives an expansion with precisely the asserted linear part.
No hypothesis of differentiability throughout the domain is introduced.

PDF 80:10–16. Write `k = f(x+h) − f(x)`. In the supplied proof of rule (b),
continuity gives k → 0 and (10.28) applied to the first expansion gives k = O(h).
The second remainder β is zero at zero, so its little-o estimate extends to
the case k = 0 even for nonzero h. Substitution leaves the sum of the image of
the first remainder under the second differential and β(k). Each is o(h) by
the respective bounds. Uniqueness identifies the composed linear part.

PDF 80:17–33. The inverse g takes V back into U and the inverse identities
hold over V. The printed continuity assumption on f is retained, although
differentiability already implies it. In the supplied proof write y = f(x)
and h = g(y+k) − x. By continuity of g, h tends to zero with k. Applying
the continuous linear inverse B of f′(x) to (10.31) gives Bk = h + Bα(h).
For small k, ‖Bα(h)‖ ≤ ‖h‖/2, hence ‖h‖ ≤ 2‖B‖‖k‖ by (10.28). Thus the
remainder −Bα(h) is o(k), and uniqueness identifies the differential of g.
The omitted proof is supplied entirely from this volume’s results.

PDF 80:35–41. A neighborhood is represented by membership of x in its interior.
The constant value y₀ is required only on that neighborhood. Thus both f(x+h)
and f(x) equal y₀ whenever x+h lies there. Taking the zero transformation
in (10.31) leaves the identically zero remainder, which is o(h).

PDF 80:42–81:6. Example 2 declares f on X, then writes x ∈ A without
introducing A. The proof uses only x ∈ X and works at every point of that
domain, hence also on any subset A of X. The continuous linear transformation
itself supplies the linear part of (10.31), with zero remainder by additivity.

PDF 81:7–15. A vector based at a has one component with index in {a}.
Parallel translation assigns the same displacement to this index, and
evaluation at the only index is inverse to this assignment. The one-component
norm equals the original norm. No origin is needed in the space of base
points, so this works equally for the affine case. Conjugating the differential
by these isometries gives a continuous linear map between the spaces based
at x and f(x). Its value on the vector attached at x is the image vector
attached at f(x).

PDF 81:16–21. Transporting a basis along the attachment isometry makes
sense for arbitrary index sets. For finite bases, each column of the tangent
matrix gives the coordinates at f(x) of the image of a basis vector at x.
Detaching that image recovers the value of the original map on the chosen
basis vector by Example 2. This proves equality entry by entry and applies
in particular to the displayed real coordinate spaces of dimensions m and n.

PDF 81:22–24. Multiplication by a real scalar a is the continuous linear
map a times the identity. By Example 2 its differential is that same map.
Attaching the displacements as in the preceding remark sends h at x to ah
at ax, also when a = 0.

PDF 81:25–29. The printed `f′ : X → Y` is ill-typed in the asserted equality
`f′(x) = f`. By PDF 79:16–23 the codomain is the space of continuous linear
maps from X to Y. The restatement refers explicitly to Example 2, so it inherits
continuity. Pointwise uniqueness identifies the derivative mapping with f
at every point. Conversely, differentiability at every point implies continuity
by PDF 79:24–26, so linearity alone cannot suffice. The discontinuous linear
map of PDF 74:3–6 illustrates the obstruction.

PDF 81:30–34. A neighborhood U is open by §9.1, Definition 5. Membership
of x follows from differentiability there. Apply Example 2 at f(x) to A
on all of Y, then use rule (b) with that domain for the second mapping.
Replacing the second differential by A gives the asserted composition.
Only differentiability of f at the chosen point is required.

PDF 81:35–36. Set Y = Z = ℝ and take the outer map to send t to ct.
Composing it with f gives the function u ↦ c f(u). Composing it with
the differential of f gives scalar multiplication of that operator by c.
The domain remains an arbitrary real normed space.

PDF 81:37–82:18. Use the finite product with exponent 1 ≤ p ≤ ∞.
A component of f is obtained by evaluating f(u) at its index. Projecting
(10.31) gives the component linear part from §10.2, Example 10, and
a remainder bounded in norm by that of f. Conversely, take the tuple of
the component linear parts. To recover the product error estimate of §10.1,
Example 6, place each remainder on its axis and use (10.20). Each summand
retains its norm and is o(h), so the finite sum is o(h). The resulting
expansion and uniqueness give the asserted equality of operators.

PDF 82:19–83:27. The input space carries any of the finite product norms
with 1 ≤ p ≤ ∞. Expand by multilinearity, using the set of slots in which
the increment was chosen. The empty set cancels A(x). A singleton gives a
continuous linear term by fixing all other entries and projecting onto that
coordinate. For each larger set extract the norm of one increment from
(10.27) and bound it by ‖h‖. The remaining product is continuous and zero
at h = 0 because it still contains another increment. This proves the
little-o estimate for each mixed term and hence for their finite sum.
Uniqueness identifies the sum over singleton sets as the differential.

PDF 83:28–31. The product functional of §10.2, Example 5, has norm
one and is therefore continuous. In the differential formula of §10.3,
Example 5, the product in term i contains hᵢ in the slot of xᵢ. Isolating
that slot leaves exactly the product over the other indices, including
when one or more of the original factors are zero.

PDF 83:32–33. The real inner product is bilinear by §10.2, Example 6.
The corrected norm criterion gives norm one since Euclidean three-space
is nontrivial. The continuous transformation therefore satisfies Example 5.
With two arguments the sum has exactly the terms ⟨h₁,x₂⟩ and ⟨x₁,h₂⟩.

PDF 83:34–35. Write the cross product of §10.2, Example 7, with two
arguments. Its norm is one, so the transformation is continuous. The
two-slot case of Example 5 gives h₁ × x₂ + x₁ × h₂. Preserving the argument
order matters because interchanging the factors changes the sign.

PDF 83:36–37. The scan shows x₂ as the first entry in both of the last
two terms of the scalar triple product differential. Use the determinant
of the three rows in the positively oriented standard orthonormal basis
to represent the scalar triple product. By §10.2, Example 8, it is trilinear
and has norm one in these coordinates. Applying the general formula in
Example 5 leaves x₁ fixed when either of the other two arguments varies.
At the standard frame with the same frame as the increment, all three
terms equal one. The last two printed terms vanish by alternation, giving
one in place of three. The original, correction and obstruction have
separate inventory entries.

PDF 83:38–45. Coordinates of the input vectors are rows as in §10.2,
Example 8. Transposition identifies the resulting determinant with the
alternating form of the given basis over either ℝ or ℂ. Only finiteness of
the multilinear norm is needed. This follows from the finite basis as on
PDF 70:19–21 and gives continuity by Proposition 1 of §10.2. Example 5
then supplies the sum with row i replaced by the coordinates of hᵢ.
The basis need not be orthonormal.

PDF 83:46–58. A bundled continuous linear map consists of the same linear
map and continuity proof used in §10.2. The function `textbookOperator`
recovers the book’s subtype. Membership in U requires a continuous two-sided
inverse. The map in Example 6 has domain exactly U. Its auxiliary extension
takes value zero outside U for use with (10.31), which evaluates the map
only on its domain. If B is another inverse, applying the chosen inverse
to A(B y) = y proves agreement at every y. No completeness assumption is
needed for this definition.

PDF 84:3–6 and 17–20. Before applying the composition inequality, compare
the norm of a bundled operator with the continuous linear norm of §10.2.
The estimate (10.28) bounds the operator norm from above and each ratio
in (10.26) gives the reverse comparison upon taking the supremum. Hence
the supplement to §10.2, Proposition 2, applies to A⁻¹ and h in this notation.
The strict radius condition ensures positivity of the inverse norm, so
q = ‖A⁻¹‖ ‖h‖ is strictly below one and bounds the norm of Δ = −A⁻¹h.

PDF 84:10–16. Factor A+h as A composed with F = E + A⁻¹h. This uses
only the identity AA⁻¹ = E on Y. The reduction (10.34) then says that
a continuous inverse for F yields one for A+h. Substituting F⁻¹A⁻¹ on both
sides of AF verifies the two identities, hence uniqueness identifies the
inverse. The construction of F⁻¹ under the radius condition belongs to
the ensuing series argument.

PDF 84:21–47. The isometry to the one-input transformation space in
§10.2 transports the completeness of Proposition 3 to the bundled operator
space. The composition estimate gives ‖Δⁿ‖ ≤ qⁿ by induction, starting
with the norm bound one for the identity. Comparison with the scalar
geometric series gives absolute convergence. Multiplying the sum by Δ
on either side gives precisely the sum with the initial identity term removed.
Subtract the common tail in each order to obtain the two inverse identities.
The proof also applies to the zero space.

PDF 84:48–53. For B = A⁻¹, put Δ = −Bh and use ‖Δ‖ ≤ ‖B‖ ‖h‖ < 1.
The inverse of E + Bh is the sum of the powers of Δ. Right composition
with B is a continuous linear operation, so it carries that convergent
series to the series with terms ΔⁿB. The sign identity writes the terms
as (−1)ⁿ(Bh)ⁿB. By (10.34) the resulting sum is the inverse of A+h.

PDF 84:3–85:15. Formula (10.36) supplies invertibility and convergence
under the printed strict radius condition. Separate the terms B and −BhB
for B = A⁻¹. From term n+2 extract the factor ‖B‖³ ‖h‖². The remaining
bound qⁿ sums to 1/(1−q) when ‖B‖ ‖h‖ ≤ q < 1. Taking q = 1/2 for all
sufficiently small h gives a fixed multiple of ‖h‖², hence an o(h) error.
The neighborhood argument uses a positive inverse norm only when B ≠ 0.
If B = 0, the identity BA = E forces every vector of X to be zero and
the error vanishes identically. The reciprocal of zero is zero in Lean,
so the strict radius clause alone gives no information in this case.

PDF 85:16–22. Proposition 2 gives a ball about A contained in U when
the inverse B has positive norm. If B = 0, the identity AB = E forces
all vectors of Y to be zero, so every operator from X to Y equals A.
In either case A is an interior point. The transformation h ↦ −BhB is
continuous linear by composition on the two sides. Subtracting B in
(10.33) now gives (10.31) with this linear part and the same error term.
Only X is assumed complete.

PDF 85:23–31. Represent matrices by their actions on the Euclidean
coordinate space. The operator norm on matrices has the usual topology of
entrywise convergence. Continuity of the determinant keeps A+h nonsingular
for all sufficiently small h. The two matrix inverse identities identify
both inverses with their operator counterparts. Transporting (10.33) through
this isometry gives the error o(h) in the displayed approximation. The final
sentence points back to the higher terms of (10.36).

PDF 85:32–50. The nth term is scalar multiplication of the nth
composition power by the reciprocal of n! in the base field. The power
estimate from (10.35) bounds its norm by ‖A‖ⁿ/n!. The numerical series
converges, and the operator space is complete by the one-input case of
§10.2, Proposition 3. These give absolute convergence and identify the
sum with the definition in (10.37).

PDF 85:54–63. In the term of degree n+1 there are n+1 possible positions
of h. The ith summand is Aⁿ⁻ⁱhAⁱ for 0 ≤ i ≤ n, so all positions occur
without commuting h and A. The norm bound for each is ‖A‖ⁿ ‖h‖. Canceling
n+1 against (n+1)! gives a convergent majorant with sum exp(‖A‖) ‖h‖.
Absolute convergence at each h allows termwise addition and scalar
multiplication. The majorant gives continuity and the asserted norm bound.

PDF 85:51–53. The printed limit in (10.38) reads h → ∞. Take A = 0
on the real line and h = −tE with t > 2. The linear term is h, so the
remainder is (exp(−t) − 1 + t)E and its norm exceeds ‖h‖/2. This refutes
the claim at infinity. For the limit h → 0, expand each power in order.
Multiplying the previous remainder on the left by A+h and adding h times
the previous linear term collects all words with two or more increments.
For ‖h‖ ≤ 1 their sum in degree n has norm at most (‖A‖ + 2)ⁿ ‖h‖².
After division by n! the series is bounded by (exp(‖A‖ + 2) − 1) ‖h‖²,
giving the little-o term required to differentiate the exponential.

PDF 86:3–6. Use the entire operator space as the domain. The series for
L(A) gives the continuous linear term. The remainder from the corrected
version of (10.38) is o(h) at zero and therefore also along the admissible
nonzero increments of Definition 1. Uniqueness identifies L(A) with the
differential at A.

PDF 86:7–9. When Ah = hA, moving h past the i factors on its right
turns Aⁿ⁻ⁱhAⁱ into Aⁿh. All n+1 positions give the same term. Cancelling
n+1 against (n+1)! gives the nth term of (10.37) multiplied on the right
by h. Summing yields L(A)h = (exp A)h.

PDF 86:9–12. Take X to be the scalar field itself, so the operators
on ℂ in this formula are complex linear. Each operator A multiplies by
A(1). All increments therefore commute with A, and the preceding remark
reduces the linear term of the corrected (10.38) to (exp A)h. For the
scalar reading, the identification a ↦ aE takes the scalar exponential
series to the operator series term by term. Since ‖hE‖ = ‖h‖, the
little-o bound passes to the scalar expansion unchanged.

PDF 86:13–27. Choose the fixed point as origin and use oriented orthonormal
frames of the same handedness. Column i of O(t) gives the spatial coordinates
of the ith moving vector. Model the motion by a path in SO(3), differentiable
at the time in question as a matrix-valued map. Its time derivative is the
differential applied to 1. For a point with body coordinates x the position
is O(t)x, so Example 3 gives the velocity Ȯ(t)x by linear postcomposition.
Apply this first to the coordinate unit vectors, then project onto the jth
coordinate to obtain the entries of Ȯ(t). This supplies the details of the
identification made in the text.

PDF 86:28–33. The star in (10.40) denotes the real matrix transpose
and E denotes the identity matrix. Membership in SO(3) gives orthogonality
at each t, which immediately yields O(t)O(t)ᵀ = E. This uses neither
the determinant condition nor differentiability of the path.

PDF 86:34–38. Verify bilinearity of matrix multiplication by holding
each factor fixed in turn. Example 5 then gives the two terms of the product
rule in their original order. Transposition is continuous linear, so by
Example 3 it commutes with taking the time derivative. Use Example 4 for
the pair of factors (O, Oᵀ) and apply the chain rule to matrix multiplication.
Since (10.40) makes this product constant, Example 1 gives zero on the
right. Evaluation at unit time increment yields the displayed identity.

PDF 86:39–44. Right multiplication of the differentiated identity
by O(t) places O(t)ᵀO(t) immediately after Ȯ(t). Orthogonality makes
this pair the identity. Moving the second term to the other side yields
(10.41), with the order of all three factors preserved.

PDF 86:45–50. Coincidence at time t means column i of O(t) is the
ith coordinate unit vector for each i. Its action on these vectors thus
agrees with the identity. Substituting O(t) = E into (10.41) yields
Ȯ(t) = −Ȯ(t)ᵀ without assuming that the frames agree at nearby times.

PDF 87:3–15. The scan gives rows (0, −ω³, ω²), (ω³, 0, −ω¹)
and (−ω², ω¹, 0). Indices start at zero in Lean, so the three entries
with positive signs are read at (2,1), (0,2) and (1,0) respectively.
Each diagonal entry equals its negative by (10.42) and hence is zero.
The entries opposite the chosen three have the reversed signs. Applying
this reconstruction to the velocity at coincident frames gives Ω(t).

PDF 87:16–18. The velocities in the coincident frame satisfy the
linear condition (10.42). Its solution space is linearly isomorphic to
the space of real triples. In one direction read the three entries of
the displayed matrix. Conversely, any triple fills the matrix with the
prescribed signs and yields a skew matrix. The two constructions undo
one another, proving dimension three and uniqueness of the parameters
of the given velocity. The comparison with the position of the body
starts later on line 18.

PDF 87:18–21. The text suggests Euler angles without specifying a
convention or proof. Use the product Z(a)Y(b)Z(c), with Z and Y rotations
about the third and second coordinate axes. The first two angles place
the third column of the desired frame. Its horizontal projection gives
a, and the height and projected length give b. At either pole any a works.
After undoing these two rotations, the remaining matrix fixes the third
axis. Orthogonality and determinant one force its planar block to be a
rotation Z(c). This covers every position. To see independence, restrict
the three angles to (0, π). The bottom right entry determines b, then
the top right and bottom left entries determine a and c since sin b > 0.
No global uniqueness of Euler angles is assumed.

PDF 87:22–27. Use the right-handed convention of Problem 5(f) on
PDF 89:53–56. The body point x has spatial coordinates r = O(t)x, so the
spatial velocity matrix is Ȯ(t)O(t)ᵀ. The matrix O(t)ᵀȮ(t) in 5(d)
uses body coordinates. The two coincide when O(t) = E. Differentiated
orthogonality makes the spatial matrix skew at any time, allowing the
same reconstruction as at coincident frames. In the positive spatial
frame its action is ω × r by expansion of the three coordinates.
The length formula gives the angular speed ‖ω‖ times the distance
to the axis, including zero velocity when ω = 0. The velocities of the
three frame vectors determine the spatial matrix and hence ω uniquely.
This supplies the argument at each differentiability point without
assuming results from the later exercise.

PDF 87:29–41. The displayed arrow and Definition 3 specify Y as
the target, also called V once on line 32. The text on line 39 puts
aᵢ in X. Its space is Xᵢ, identified with the affine slice of X through
a by sending u to a plus the displacement u − aᵢ on axis i. This
isometry works for each finite product norm of §10.1, including the
maximum norm. Taking the inverse image of U supplies the claimed open
neighborhood of aᵢ. In the convention of (10.31) the function has
ambient type and its domain is specified separately. The coordinate
formula holds on the entire slice and in particular on this domain.

PDF 87:42–49 and 88:3–11. The four printed symbols ∂ᵢf(a), Dᵢf(a),
∂f/∂xᵢ(a) and f′ₓᵢ(a) denote the same operator. Apply the pointwise
definition of the differential to the partial mapping at aᵢ. Only this
mapping needs to be differentiable. Since its value at aᵢ is f(a), the
identification of tangent spaces on PDF 81:7–15 attaches the result at
f(a). The attachment at aᵢ is onto, so the tangent map is unique. A
separate definition names the total differential on the full product
when that differential exists. The final extracted lines 50–55 of PDF
87 lie in the left half of the earlier angular velocity display.

PDF 88:12–35. The cited Example 9 of §9.2 illustrates the product
topology with the real plane. For the general product, the coordinate
slice is isometric and pulls the original neighborhood back to a
neighborhood of aᵢ. Supply the indicated proof by substituting a single
axis increment into (10.31). The product norm of that increment equals
its original norm, so the restricted remainder is still of smaller order.
Uniqueness identifies the partial differential with the axis restriction
(10.21). To obtain (10.45), use the linear decomposition (10.22) in
Example 9 of §10.2. The input h and its components are displacements
under the tangent space identifications of PDF 81:7–15. The proof
requires only differentiability at a.

PDF 88:36–38. Reproduce the numerical example directly in two real
variables. Let f vanish on both coordinate axes and equal one elsewhere.
Each partial mapping at the origin is constant, so Example 1 gives zero
as each partial differential. Along (t,t) for nonzero t the function is
one. Continuity at the origin would give zero as a second limit along
that same diagonal. By PDF 79:24–26 this discontinuity rules out
differentiability. Only results proved in this volume are used.

PDF 88:40–45. Supply the finite version of the calculation in (10.35).
Use the given nilpotence exponent k, with no minimality requirement.
Splitting the sum from degree zero through k first at its last term and
then at its first shows that the sum through degree k − 1 minus its
one-step shift is E. Multiplication on either side by E − A gives this
difference. The candidate inverse is a finite sum of continuous linear
operators, so no completeness or norm restriction is needed.

PDF 88:46–50. For every k, differentiating Xᵏ exactly k times gives k!,
so the printed nilpotence assertion is false. Differentiation is locally
nilpotent. For a polynomial of degree at most n, after n differentiations
only a constant can remain. Thus (10.37) acts on that polynomial by the
finite sum of (aD)ⁱ/i! for i from zero to n. No operator norm is needed.
For a monomial Xʲ the descending factorial divided by i! is the binomial
coefficient, yielding (X+a)ʲ. Expanding a polynomial in monomials now
proves the formula for every cutoff at least its degree. The exponential
is a linear operator equal to the substitution P(X+a), represented by
`Polynomial.taylor a`. The original, obstruction and correction have
separate inventory entries.

PDF 88:51–55. The scan gives 1 ≤ i ≤ n and eᵢ = Xⁿ⁻ⁱ/(n−i)!.
Exact degree n excludes zero. Even the space of degree at most n
requires n+1 basis vectors. Keep the printed vectors on the space of
degree less than n. For degree at most n, prepend Xⁿ/n! by using n+1
in the same theorem. Reverse the monomial basis and scale each vector
by the reciprocal of its degree factorial. In the column convention,
differentiation carries each vector to the next and the constant to
zero. For translation, use the substitution from part (b) and expand
(X+a)ᵐ/m!. The coordinate of degree p ≤ m is aᵐ⁻ᵖ/(m−p)!, after
multiplying the ordinary coefficient by p!. This gives the stated
lower triangular matrices.

PDF 88:56–58. Supply the proof by writing C = B⁻¹. The equality
(CAB)ⁿ = CAⁿB uses CB = E in degree zero and BC = E in each induction
step. Multiply each term by the reciprocal factorial, then use continuity
of left and right multiplication to pass the identity to the sum. This
argument applies whenever the original series converges. For the
exponential defined in Example 7 the hypothesis that X is complete
ensures convergence for all operators.

PDF 88:59. Supply the proof from (10.37). Commutation allows the
binomial expansion of (A+B)ⁿ in the operator algebra. Divide by n! to
obtain the terms AᵏBⁿ⁻ᵏ/(k!(n−k)!) for k from zero to n. The scalar
majorant from Example 7 ensures absolute convergence, so these groups
sum to the product of the two exponential series whenever both converge.
On the complete space of Example 7 this proves the asserted identity
for all commuting operators.

PDF 88:60–61. In (10.37) at zero only the identity term remains.
Supply the proof of invertibility by applying the product argument
of part (b) to A and −A in each order. Both products equal the
exponential of zero. These two identities give the continuous inverse
in the sense of Example 6.

PDF 88:62–66. The parameter t in φ_A(t) = exp(tA) is real even when
the Banach space X is complex. Embed t into the field of X and use
continuity of scalar multiplication. The differentiability established
in Example 7 implies continuity of the exponential on the whole
operator space, hence also along this line.

PDF 88:67–69. Bundle each operator exp(tA) as a unit with inverse
exp(−tA) using the two compositions from Exercise 2(c). Since sA
and tA commute, Exercise 2(b) gives the product law. Multiplicative ℝ
writes the additive group of real parameters multiplicatively, so its
identity corresponds to zero. The homomorphism is required to recover
the given path at every real parameter.

PDF 89:3–5. Use a finite-dimensional complex normed space, including
ℂⁿ, and list eigenvalues as the roots of the characteristic polynomial
with their algebraic multiplicities. Exercise 4(a) gives no proof. Apply
(10.37) to a generalized eigenvector x. Modulo the previous kernel in
the chain for μ, the powers Aⁿ act on x as μⁿ. This kernel is closed,
so the comparison passes to the sum and exp A − exp μ lowers the same
chain. Independence gives a lower bound on each multiplicity by adding
the dimensions for all μ with the given exponential. Both lists have
length equal to the dimension over ℂ, giving equality.

PDF 89:6–7. Over ℂ the determinant equals the product of the
eigenvalues with algebraic multiplicity. Applying Exercise 4(a)
makes this the product of scalar exponentials. The sum of the
exponents is the trace of A.

PDF 89:8. For a real finite-dimensional space, including ℝⁿ, apply
Exercise 2(b) to the two equal summands A/2. By Exercise 2(c)
the determinant of exp(A/2) multiplied by that of exp(−A/2) is one.
Its square is therefore strictly positive and equals det(exp A).

PDF 89:9–11. Here A* means ordinary transpose and the overbar means
entrywise complex conjugation. Use the matrix of the operator in (10.37)
in the standard coordinate basis. Evaluation at a basis vector followed
by projection to a coordinate gives a convergent series for each entry.
Transpose takes each power to the same power of the transpose.
Conjugation is continuous and additive and fixes the reciprocal
factorials, so it too passes through this series.

PDF 89:12–13. The displayed matrix has rows (−1, 0) and (1, −1).
The exercise omits the scalar field after a complex part (d). Over ℝ
every exponential has the square root exp(A/2) by Exercise 2(b).
If a real matrix B squared to the display, the lower-left entry
would force tr B ≠ 0. The upper-right entry would then force B₁₂ = 0,
so the top-left entry would be a real square equal to −1.

Over ℂ let N have just one nonzero entry, −1 in position (2,1).
It commutes with πi I. Since N² = 0, its exponential is I + N.
The exponential of πi I is −I, so Exercise 2(b) gives the displayed
matrix as exp(πi I + N).

PDF 89:14–25. Exercise 5 describes continuity and analyticity of
the group operation. Use joint continuity of multiplication and
supply a manifold model for its analyticity. The preliminary wording
here makes no separate demand on inversion. Footnote 2 refers to
§15.2 for the precise definition.

The Lie bracket uses the separate linearity tests of §10.2, followed
by anticommutativity and the left-nested cyclic identity as printed.
For LA₁ take an oriented orthonormal coordinate frame and apply
Example 7 of §10.2. Expanding the coordinate products gives the sign
change and cancellation of all terms in the Jacobi sum.

PDF 89:26–29. Use the real vector space of skew-symmetric
three-by-three matrices from Example 8. Transposition reverses
products and hence sends AB − BA to BA − AB. Distributivity gives
linearity in each argument. Exchanging the arguments changes the
sign. Expanding the Jacobi sum cancels the ordered triple products
in pairs.

PDF 89:30–43. Use the linear equivalence of Example 8. The inverse
fills in the displayed matrix with the given signs. Read the (3,2),
(1,3) and (2,1) entries of the commutator of two such matrices and
expand. They give the three coordinates of the cross product in the
specified order. Reconstruction applies this calculation to every
pair of real skew-symmetric matrices of size three.

PDF 89:44–47. The correspondence of part (b) allows the argument
to start with an arbitrary vector ω. Example 8 already gives Ωr = ω × r.
To see that rotations preserve the cross product, express the scalar
triple product as a determinant. Rotating all three arguments multiplies
it by det P = 1. Orthogonality then gives P(u × v) = Pu × Pv.
Evaluate the conjugate matrix at an arbitrary vector and cancel P
with its inverse on the second cross product argument.

PDF 89:48–50. Read smoothness of the rotation as smoothness of the
matrix curve. Its time derivative yields the linear term h ↦ h Ȯ(t)
of (10.31), so Example 8 applies with this velocity. Left multiplication
of (10.41) by Oᵀ gives Oᵀ Ȯ = −Ȯᵀ O. Since O⁻¹ = Oᵀ, this is precisely
the skew symmetry of the body angular velocity O⁻¹ Ȯ.

PDF 89:51–52. Follow Example 8 with columns of O equal to the moving
axes in spatial coordinates. For a fixed body point x, r = Ox and
ṙ = Ȯx. Substitution of x = O⁻¹r gives ṙ = ȮO⁻¹r. Expressing the velocity
in the moving frame instead gives O⁻¹ṙ = O⁻¹Ȯx, retaining the matrix of
part (d).

To test the printed order, use columns e₃, (cos t, sin t, 0) and
(−sin t, cos t, 0). This smooth curve in SO(3) fixes the spatial
position e₃ of the first body axis. At zero its velocity is zero,
but O⁻¹Ȯ applied to e₃ is −e₂.

PDF 89:53–56. For a nonzero angular velocity vector use the unit
axis u = ω/|ω|. Hold the axial projection of r fixed and rotate
the perpendicular component through the angle |ω|t towards u × r.
The initial vector is r. Taking the cross product with u a second
time gives the negative perpendicular component. This identifies the
time derivative of the sine and cosine terms with ω × r(t). Convert
this derivative into the linear part of (10.31) as in part (d).
If ω = 0 the same position formula gives the constant path.

PDF 90:3–4. By part (d) read the three angular coordinates of
O⁻¹Ȯ. Send the resulting body vector into the spatial frame by O.
By part (c) the associated matrix is O(O⁻¹Ȯ)O⁻¹ = ȮO⁻¹. Apply the
corrected spatial velocity formula in part (e) and compare the
velocity at each point with that in part (f) at time zero. This
gives both the vector and the tangential speed of Example 8.

PDF 90:5–7. For the oriented orthonormal frames of part (c), changing
the fixed frame replaces O by PO for constant P in SO(3). Differentiate
to obtain P Ȯ. Thus the spatial angular matrix changes by conjugation
by P. Part (c) gives the new components Pω of the same geometric vector.

For a fixed frame of opposite orientation, the right-handed coordinate
rule yields −Pω. The matrix −P lies in SO(3) and induces the same
conjugation as P, which proves this axial vector sign rule.

PDF 90:8–13. Work in the Euclidean three-space of Example 7′ on an
open parameter domain. Natural parametrization means that the signed
length from s to nearby t, the integral of the Euclidean speed, is t − s.
Smoothness gives continuous speed. The fundamental theorem of calculus
yields its value at s by differentiating the upper endpoint. The
derivative of t − s is one.

PDF 90:14–16. Differentiate ‖e₁‖² = 1 to obtain 2⟨e₁,e₁′⟩ = 0.
The length of e₁′ is the curvature k, and its normalized vector e₂
is perpendicular to e₁. The instruction to form a unit vector from e₁′
requires k > 0. The theorem proves this exact criterion, with no
curvature restriction on orthogonality. The normalization function
returns zero at zero, so e₁′ = k e₂ still holds there, but it selects
no unit direction there.

PDF 90:17–30. The line along the first coordinate axis is smooth
and parametrized by length. Its tangent is constant, so the vector
in part (b) cannot determine a unit normal. Retain the printed
claim at every point as open. Where curvature is positive, continuity
keeps it positive on a neighborhood. The unit normal is differentiable
there. Form the binormal by the oriented cross product. Its length
and perpendicularity give an orthonormal frame.

Differentiate the constant inner products of the three frame vectors.
The diagonal coefficients vanish and the other coefficients come in
opposite pairs. Expand the derivatives in this basis. Writing
τ = ⟨e₃,e₂′⟩ gives e₂′ = −k e₁ + τ e₃ and e₃′ = −τ e₂. This derives
the plus sign in the gap between the two terms on PDF 90:24–27
from the sign in the third equation.

PDF 90:31–32. Use the angular velocity interpretation of Exercise 5.
The vector τ e₁ + k e₃ has cross product with each frame vector equal
to that vector’s derivative with respect to arc length. Its component
along the tangent is τ. Since e₃ is the unit normal to the osculating
plane, the length |τ| of its derivative measures the speed at which
that plane turns. This calculation uses the frame at positive
curvature established in the preceding formulas.

PDF 90:43–92:11. Parametrize the segment by x + t h for real t,
including when the spaces are complex. Use the operator norm of
§10.2 and the differential of §10.3. The supremum in (10.46) and
(10.47) is taken in the extended nonnegative reals. This allows
unbounded derivatives. The zero increment gives equality independently
of the supremum.

First work on a closed parameter interval inside (0,1). For a finite
upper bound M, suppose the estimate with M + ε fails for some ε > 0.
The lengths along the line are parameter differences times ‖h‖.
The triangle inequality shows that a failing interval has a failing
half. Iterate this choice. The intervals stay inside the open segment,
and the supremum of their left endpoints lies in every interval.
The lengths halve at each step, so both endpoints approach this point.
Split again at the common point to obtain (10.49′). The tolerance is
chosen before bisection, so the point and sequence may depend on it.

At this point apply (10.31) and (10.28). The remainder is bounded
by ε times the increment length for all sufficiently small increments,
contradicting (10.49′). Let ε decrease to zero to get (10.48).
Apply it with the closed subinterval supremum in (10.47). An infinite
supremum is immediate for distinct endpoints. Finally use the
subintervals [t,1−t] and their common bound by the open segment
supremum. Continuity of the mapping and of the norm gives (10.46)
as t decreases to zero.

PDF 92:12–37. The mapping g(y) = f(y) − A(y − x) restricts to
Zorich’s F(t) = f(x + th) − A(th). Its increment at y has the
linear part f′(y) − A and the same remainder as f in (10.31).
Apply the segment version of Theorem 1 to g. This incorporates
the bound for the linear part on h and the supremum over the real
parameter in the printed proof. The endpoint difference simplifies
to f(x + h) − f(x) − Ah.

PDF 92:38–42. The interior of the segment in X can be empty.
Use (10.31) along the segment at interior parameters. An extension
of the linear part from the line to X need not be unique. The
estimate holds for every choice of such representatives, and the
proof never uses a derivative away from the segment. For h = 0
the increment vanishes. Otherwise take the derivative supremum
over the open segment, as in Theorem 1. For a finite supremum
repeat (10.49′) on [ε,1−ε]. All points in the bisection and in
the remainder estimate stay on the segment. Let ε decrease to zero
using continuity on the closed segment at both endpoints.

PDF 92:43–44. The mapping g used in the corollary is continuous
on the closed segment. For any point with interior parameter t,
subtract A from the representative L(t) of the linear part.
This leaves both the set of admissible increments and the
remainder unchanged. Apply the preceding restricted estimate to g.

PDF 92:45–93:24. Represent (10.50) by restriction to the subtype U.
Use the operator-valued derivative of §10.3 for (10.51) and the
transformation norm on its target from PDF 75:6–7. The normed group
instance is local to avoid imposing a different topology elsewhere.

Members of C¹(U,Y) are functions on U. Their ambient representatives
are useful for the notation f(x + h) in (10.31). If two such functions
agree on U, then at each point in U the same increment equation and
remainder work for both. Proposition 1 of §10.3 identifies their
linear parts. This gives the displayed equivalence on PDF 93 for
any differentiable representative.

PDF 93:25–46. The scalar of A is A(1), and both unit inputs
in (10.26) give |A(1)|. Divide (10.31) by the nonzero increment
and use PDF 78:49 for the limit of the remainder ratio to identify
the derivative coefficient with the ordinary real derivative.
The two points in (10.52) are x and y = x + δ in U. Apply the
norm identity to the difference operator and use equality of
distances in the two continuity conditions.

PDF 93:47–94:22. Use m throughout for the number of factors,
written n in the opening line. Use the standard product norms from
Example 6 of §10.1.2. Proposition 3 of §10.3 identifies each partial
with the corresponding axis restriction. Subtract (10.45) at two
points x and y = x + δ to obtain (10.53). For (10.54) evaluate first
on a unit vector on one axis, then sum the bounds on a general unit
input whose components have norm at most one. The upper bound by
the sum holds also for the empty family. With differentiability
assumed on U, the two inequalities give the two continuity
implications by comparison and the limit of a finite sum.

PDF 94:23–26. In the Euclidean product of m real lines, fix all
the coordinates except i and take the numerical derivative of that
partial mapping at the ith coordinate. The pointwise calculation
from Example 1 identifies it with the value of the partial linear
map at 1. Apply the norm identity of Example 1 to differences and
use Example 2, retaining its assumption of differentiability on U.

PDF 94:27–29. Use the attached vectors of PDF 81:7–15.
Translation from x to y detaches a displacement at x and attaches
the same displacement at y. Apply the differential at y there and
translate the result from f(y) to f(x). Subtracting the differential
at x now takes place in a single tangent space and agrees with
attaching the ordinary operator difference at x and f(x).

PDF 94:30–49. Write E for the compact set and K for the scalar field.
The definition on PDF 93 gives C¹ on an open set. For the present
compact set use (10.31) with increments staying in E and a continuous
choice D of the linear parts, as in the restriction on PDF 92.
The lemma ofOpenRestriction verifies these conditions for the
restriction of a C¹ mapping on any open neighborhood of E.
Continuity of f on E follows by bounding the remainder and using
continuity of the linear part at zero.

Compactness bounds the continuous norm of D from above by C.
Take M = max(1,C), including when E is empty. Convexity is expressed
by inclusion of every segment with endpoints in E, using real
parameters also for complex spaces. Restrict (10.31) to the segment
and apply the finite-increment estimate from PDF 92 to get (10.55).

PDF 95:3–21. Define ω(δ) by the supremum on pairs in E at
distance strictly less than δ. Include zero among the values.
For positive δ and nonempty E the diagonal already contributes
zero. Otherwise this convention gives zero for an empty family.
The triangle inequality and compactness bound all the values.
Uniform continuity of D gives a radius for ε/2, so the supremum
is less than ε for all sufficiently small positive δ.

Use the corollary on the segment with A = D(x). For 0 < t < 1
the point x + th belongs to E by convexity and is at distance
t‖h‖ ≤ ‖h‖ < δ from x. Each difference of derivatives therefore
has norm bounded by ω(δ), giving (10.56).

PDF 95:22–96:8. The fields Dᵢ represent the derivatives of the
partial mappings on U in the sense of Definition 4. Only values
on U matter. The set U is a neighborhood of x and need not itself
be open. Continuity in the transformation norm is assumed at x only.

The proof gives the finite version of the two-variable calculation.
Add the components of h in descending order, so in two variables
the intermediate point is (x₁,x₂ + h₂). The candidate L applies
each Dᵢ(x) to its component and sums the results. The difference
f(x + h) − f(x) − Lh telescopes into separate errors. Changing
the base point within a coordinate line leaves its partial mapping
unchanged. On each step apply the restricted corollary with Dᵢ(x)
as the fixed linear part. The sum of the bounds gives (10.57).

The base of each step approaches x and its length is at most ‖h‖.
For all sufficiently small h the finitely many steps lie in U and
each partial derivative difference has norm at most ε/(m+1) on
its entire step. Thus (10.57) bounds the error by ε‖h‖. This also
covers the empty product. Equation (10.31) now holds with L.

PDF 96:9–24. The right hand side requires partial derivative
fields satisfying Definition 4 at every point of U and continuous
on U in the respective transformation norms. In the forward
direction Example 2 gives continuous partials on U. Assign zero
outside U to represent these by functions on the ambient product.

Conversely, apply Theorem 2 at every point of the open set.
Uniqueness on each partial mapping identifies the given fields
with the partial derivative mappings of Example 2. That example
then gives continuity of the total derivative.

PDF 96:25–30. Supplied proof. Use the velocity vector for the
derivative of a curve in a normed space. The bisection argument
of PDF 91:37–40 only requires bounds on adjacent intervals to
combine. Factor out that step and recover the original result
with the constant multiple of the parameter difference.

For this exercise use the increment of g(t) + εt on [ε,1−ε].
At each point the strict comparison of derivatives gives a
comparison of nearby slopes. A sequence of nested failing
intervals would eventually have both endpoints near the common
limiting point. The slope bound on each side of that point then
contradicts failure. Finally let ε decrease to zero and use
continuity at both endpoints.

PDF 96:31–33. Use the arc length convention from PDF 90.
On the closed interval specify a continuous differential field
as in Proposition 1. Evaluating it on one gives the velocity
on the open interval by (10.31). The bound (10.28) on differences
of the operators gives continuity of the velocity on the whole
interval. Its norm is integrable. The integral is nonnegative
and independent of endpoint derivative values. It is a real
integral, so Y need not be complete.

PDF 96:34–35. A linear mapping A from the real parameter line
sends h to h times A(1). Every unit input gives the length ‖A(1)‖
in (10.26). For the tangent mapping this is the speed, interpreted
at the endpoints by the continuous velocity field. Its maximum
exists by compactness. Integrating this constant over [0,1] gives
the length bound.

PDF 96:36. Apply Problem 1 to the curve and the accumulated
arc length from 0 to t. The latter has derivative equal to speed
on the open interval. Thus the distance between endpoints is at
most the arc length. Problem 2(b) bounds that length by the
maximum speed on the unit interval.

For an arbitrary segment the lemma imageChordBound gives the
geometric content of Theorem 1 directly. An upper bound M on
the tangent stretching factors along the open segment bounds
the length of the image chord by M times the original length,
including when both endpoints coincide.

PDF 96:37–41. The field D represents derivatives on U with a
removed. Its limit there uses the transformation norm and makes
no assumption on D(a). At an interior point of the punctured
domain the actual approximation error agrees locally with the
remainder in (10.31). This permits expansion along a segment
whose endpoint a is outside that domain.

Choose a ball about a inside U where ‖D(y) − L‖ < ε for y ≠ a.
For a nonzero h shorter than the radius, a + th stays in that
ball and differs from a for 0 < t < 1. Continuity holds on the
closed segment. The restricted corollary gives an error at most
ε‖h‖, so (10.31) gives the derivative L at a.

PDF 96:42–45. Use Definition 2 of §10.3 with linear part zero,
so the assumption includes existence of the derivative everywhere
on U. Differentiability gives continuity. By uniqueness the
derivative used in (10.46) is zero on every contained segment.
Formula (10.26) makes the supremum zero and forces equality
of the endpoint images. Convexity supplies such a segment for
any two points. The pairwise statement also covers empty U.

PDF 96:46–47. Use the open separation formulation of
connectedness, called IsPreconnected in Lean. As in Definition 2
of §9.4 this allows the empty set. A ball about any point z in U
contains the segments from z to all points of that ball. Part (a)
gives equality of values along each such segment. For a fixed x
the two sets in U where f equals f(x) and where it differs from
f(x) are therefore open. If both are nonempty they separate U.

PDF 96:48–50. Remove the ray y = 0, x ≥ 0 from the plane.
The left half-plane meets both the upper and lower half-planes,
so their union is an open connected domain. On the upper half-plane
use exp(−1/x) for x > 0, extended by zero for x ≤ 0. Elsewhere
use zero. Near each point of the domain this is a smooth function
of x alone. Its vertical partial vanishes, but its values at (1,1)
and (1,−1) differ.

For the domain question consider a family of smooth one-variable
functions u_y on the horizontal sections. Require u_y(x) = u_z(x)
whenever the whole vertical segment joining (x,y) and (x,z) stays
in the domain. The exact test is that every such family agrees
even across gaps on a vertical line. Indeed, part (a) gives the
segment condition for the restrictions of any function in the
problem. In the reverse direction each point has a small box in
the domain. Within the box a compatible family agrees with the
single horizontal function at its center. Thus it gives a smooth
function with vanishing vertical partial. This test works at
any prescribed smoothness order, including C¹ and C∞.

In particular, connected vertical sections suffice by part (b).
It suffices even to have connected sections on a dense set of
abscissas, since equality then passes to the remaining pairs by
openness of the domain and continuity.

PDF 97:3–20. Formulas (10.58) and (10.59) restate (10.50) and
(10.51). Equip Y₁ = L(X,Y) with the norm established in §10.2.
Differentiate into this space by the same definition as before.

The ambient representative has the tangent value wherever the
first derivative exists and zero elsewhere. On U it agrees with
(10.59) by uniqueness. If this operator mapping is differentiable
on U, its expansion uses only values on U. Consequently the second
differential works for every representative of (10.59). Pointwise
uniqueness gives uniqueness on U.

PDF 97:21–28. For Definition 1 take order zero to be the original
mapping on U and write the positive order in (10.60) as n + 1. Store the
normed range space at each step. The new domain is precisely where
the preceding mapping admits a tangent in the sense of §10.3. Each
such point is interior to the preceding domain, hence belongs to U.
Thus the total representative used to express increments is needed
only on its own domain. Uniqueness of the tangent there identifies
the next derivative without assuming differentiability everywhere.

PDF 97:29–33. The display after (10.60) writes L(X,Yₙ) for the
range of the nth derivative. With Y₁ = L(X,Y) on line 14 this would
already make the first derivative take the type of the second.
The supplied dimension check uses scalar functions of two variables.
Every linear map on a finite-dimensional normed space is continuous,
so the dimensions at the first two steps are two and four.

Keep this original reading open. For the corrected formula, apply
(10.60) at order n + 1. Its tangent maps X into Yₙ. Unfolding the
range recursively from Y₀ = Y gives exactly n + 1 operator layers.

PDF 97:34–42. Use Proposition 4 of §10.2 as indicated, with one
input in the first group. At order one the one-coordinate description
of a linear mapping preserves its norm by definition. For the induction
step, transform the operator on the remaining inputs by the preceding
linear isometry. This preserves each quotient in (10.26). Joining the
first vector to the remaining tuple now yields a multilinear map.
The inverse grouping returns the same derivative and the two norms
agree.

PDF 97:43–98:13. For the concluding remark use the attached
vectors from §10.3. Identifying the source and target tangent spaces
with the underlying vector spaces preserves every quotient in (10.26).
Detaching and reattaching operators thus gives a linear isometry with
a continuous inverse. Applied to an arbitrary derivative order, this
shows that testing continuity of its derivative in common tangent spaces
gives the same criterion as Definition 1 of §10.4. At order zero this
is the original mapping. The argument does not assert differentiability
at any new point.

PDF 98:14–30. Definition 2 takes an arbitrary vector in X, identified
with the tangent space at x. Write the quotient using multiplication by
the inverse real parameter and approach zero from both sides, omitting
zero itself. Openness of U ensures x + th belongs to U for all sufficiently
small t, so the choice of values outside U has no effect. The limit is
unique and the value Dₕf(x) is selected only given its existence.

PDF 98:31–34. For (10.61), start only with the existence of the
derivative along h. Multiplication by a nonzero real number c preserves
the punctured approach to zero, so use s = tc in the two-sided limit
and multiply the quotient by c. For c = 0 the numerator vanishes
identically. Uniqueness gives the formula for the selected values.

PDF 98:35–40. Assume differentiability only at the specified point
of the open domain in (10.58). For h nonzero, th approaches zero through
the admissible increments when t approaches zero through nonzero reals.
In (10.31), divide by t. The linear term gives the differential applied
to h and the norm of the error tends to zero by the ratio criterion of
§10.3. For h = 0 the difference quotient and the linear term are zero.

PDF 98:41–46. Take the three directional values from Definition 2.
Formula (10.62) guarantees existence and identifies each value by
uniqueness. The tangent map at the point distributes over addition
and commutes with multiplication by each real coefficient.

PDF 98:47–54. Use the identification of Y with its vectors based
at f(x) to attach the limit of the difference quotient to that point.
Read the composition on the right of (10.64) as (L ∘ Dₕf)(x) since
Dₕf(x) is a vector. The directional mapping is defined on the set of
points where its limit exists. At each such point, continuity carries
the quotient limit through L and linearity gives the quotient of L ∘ f.
This does not require differentiability of f in any other direction.

PDF 98:55–99:7. At order one the operator from Definition 1
agrees with the tangent mapping by uniqueness. Evaluating the
one-coordinate form of §10.5.1 takes the only entry of the tuple,
so (10.62) identifies the result with the limit of Definition 2.

PDF 99:8–19. Take the second differential at the point by differentiating
the first derivative on its domain of existence. The uniqueness in
(10.60) identifies this operator with the one from Definition 1.
Separating the two entries by Proposition 4 of §10.2 leaves an operator
after the first evaluation and a vector in Y after the second. This
uses the printed order throughout, without any appeal to symmetry.

PDF 99:20–29. Existence of the second differential puts the point
in the interior of the domain of the first derivative. Restricting
to that open set preserves the expansion and the remainder estimate,
so uniqueness gives the same tangent operator. Apply (10.62) there
to obtain the operator-valued limit along the first direction.
Formula (10.65) evaluates this operator on the second vector.

PDF 99:30–32. The operator space carries pointwise linear operations,
so evaluation at a fixed vector h is linear. Supply the continuity
needed to apply (10.64) by using (10.28) with that vector. The bound
has constant ‖h‖. With the operator fixed instead, continuity and
linearity in h are part of its definition.

PDF 99:33–41. For the ordered pair (h₁,h₂), use (10.64) with evaluation
at h₂ and the derivative of the operator mapping along h₁. In the
interior of the first derivative domain the evaluated mapping equals
the directional derivative along h₂ by (10.62). This determines the
outer derivative independently of the representative outside that
neighborhood. Formula (10.66) identifies its value with the second
differential on the given pair.

PDF 99:42–48. Supply the indicated induction by the method of the
two-vector case. Apply the first vector to the outermost operator, then
the remaining vectors in order. For directional derivatives, start
with the last vector. At the final step differentiate along the first
vector on the interior of the preceding domain. The induction hypothesis
identifies the inner derivatives throughout that neighborhood. Hence
the outer limit is the one obtained by applying (10.64) repeatedly to
fixed-vector evaluations of the preceding derivative.

The two recursions use order zero for the underlying value. The proof
establishes the limit at every positive order before identifying selected
values. To check the equality with the multilinear transformation of
§10.5.1, split off one input by Proposition 4 of §10.2, reindex the
remaining tuple by its tail and apply induction.

PDF 99:49–100:20. For the symmetry proposition retain the pointwise
hypothesis that the nth differential exists. In the second-order case
take V to be the interior of the domain of the first derivative.
Definition 1 places x in V. The bound |t|(‖h₁‖ + ‖h₂‖) controls both
increments for every v with ‖v‖ ≤ ‖h₂‖. This includes the collinear
vectors specified in the text and the segment needed for the corollary.
The common domain of the two translated functions over V is open.
Subtracting the two endpoint values of g gives exactly Fₜ.

PDF 100:21–35. Differentiate the auxiliary difference g on its open
domain from the previous step. A displacement k changes each of the two
arguments by tk. The two expansions (10.31) give the difference of the
derivatives multiplied by t, with remainders of smaller order in k.
This computation also gives continuity at every point of the domain.
Use the corollary of §10.4 with A equal to t² times the partial evaluation
of the second differential on h₁. The comparison of suprema is pointwise
in θ on the open segment. Keep the bound in extended nonnegative reals
until the uniform estimate gives finiteness.

PDF 100:36–43. Use the expansion of the derivative at the base point
for both increments. Put C = 2(‖h₁‖ + ‖h₂‖). Given ε > 0, use the
remainder estimate with coefficient δ = ε/(C‖h₂‖ + 1). Both estimates
hold for the same sufficiently small t, uniformly on the segment. Their
linear terms differ by the second derivative applied to th₁. After
cancellation and multiplication by t the two errors have combined norm
at most δCt². The supremum hence has this same bound. Multiplying by
‖h₂‖ gives at most εt², including when either direction is zero.

PDF 100:44, including the unextracted final display on printed
page 83. The scan gives f″(x)(h₂,h₂) for the limit of Fₜ(h₁,h₂)/t².
The previous estimate instead gives f″(x)(h₁,h₂) by dividing by t²
for t nonzero and taking the limit.

To test the printed reading take f(x) = x² and x = 0 on the real
line. The increment formula gives the derivative as multiplication by
2x. This depends linearly on x, so the second differential at zero
on (1,1) equals 2. Taking h₁ = 0 and h₂ = 1 makes every mixed
increment zero. Uniqueness of the limit rules out the printed value.

PDF 101:3–6. Exchange the two directions. The sum in the first
term of the mixed increment is unchanged and the two subtracted
terms exchange places. Apply uniqueness to the two corrected limits
from the preceding page. This proves symmetry of the operator after
evaluation on the pair, hence also of its bilinear form.

PDF 99:49–55 and PDF 101:7–10. To supply the indicated induction,
apply the proved second-order case to the derivative two orders below
the given order. This interchanges the first two arguments, leaving
all other inputs fixed. Next fix a tuple for the preceding order and
exchange any two of its vectors. The induction hypothesis identifies
the resulting evaluations at every point of the preceding domain.
The two evaluations are continuous linear maps. Postcompose the
increment expansion with each and use uniqueness of the linear part.
Their values on the new differential agree for the newly inserted
first vector. This interchanges any two later arguments.

An exchange of the first and a later argument follows by moving the
later argument to the second position, exchanging the first two and
undoing the move. The split of a tuple in (10.67) uses grouping over
either scalar field. Factoring out that step transfers the result to
the multilinear form over both real and complex normed spaces. Only
existence of the specified order at the point is needed.

PDF 101:11–17. Detach each input at x and attach the output at f(x).
These operations give a linear isometry between the two transformation
spaces. Indeed, they biject the tuples with every entry nonzero while
preserving the numerator and denominator of each norm quotient.
The identification respects each exchange of arguments. In the real
setting of Definition 2, formula (10.67) computes the attached value by
successive directional differentiation and attachment at the end.

PDF 101:18–24. A supplied basis with k entries expresses finite
dimension. Replace each input by its expansion in this basis. Distribute
the sums by multilinearity and move the scalar factors outside the
differential. Index the resulting sum by all functions from the input
positions to the k basis positions. This makes the repeated indices
explicit and keeps the basis vectors in their given order.

PDF 101:25–32. The scan writes the first n basis directions after
the notation for a partial indexed by i₁,…,iₙ. At order one that
would give the derivative along the first vector for every coefficient.
Projection on the second coordinate of the real plane gives zero for
this sum and one for the true derivative on the second vector.

Keep the displayed sum with each direction chosen by its index as
in the previous expansion. Under the real scalar convention for
directional derivatives, (10.67) identifies each coefficient with
the successive derivative along this tuple. Repeated basis indices
are allowed.

PDF 101:33–42. The exponent on the vector in (10.68) counts
the slots occupied by that vector. Substituting the constant tuple
in the expansion over a finite basis gives the diagonal formula
over either scalar field. For the real directional derivatives of
§10.5.2 the coefficients are the indexed partials from the
corrected reading of PDF 101:25–32.

PDF 101:43–102:23. The opening example in §10.5.4 is unnumbered.
The scan cites §10.4, Example 5. The printed sum of single increments
is the result of §10.3, Example 5 (PDF 82:19–83:27).

A positive arity is written as n + 1 so the last slot is available
even at arity one. The diagonal map into the product with maximum norm
is the tuple of identity operators. The chain rule inserts the same
increment into every coordinate of the product differential. Swapping
each changed slot with the last shows all terms agree. The resulting
equality for every increment identifies the continuous linear map.

PDF 102:24–30. Formula (10.69) differentiates the mapping of the
vector h on all of X. The base point x is fixed. Existence of the
differential at x provides symmetry by Proposition 1. The linear
operator on the right has one free slot, including at order one
where no arguments are fixed.

PDF 102:31–39. A list records the indices in their printed order,
with repetitions allowed. The empty list gives the mapping (10.58).
Each index prepended to the list differentiates the previous mapping
along the indicated factor. The resulting linear map takes an argument
from that factor and returns a value in the preceding operator space.
This keeps the different factors of a product distinct.

The domain at each stage is where the selected slice has a derivative.
Its base point belongs to the previous domain because the slice passes
through it. The representative outside the domain has no role in the
definition of the next partial.

PDF 102:40–45. The cited Theorem 2 (PDF 95:26–31) takes partial
derivatives defined in a neighborhood and continuous at the point.
Use this convention at order n. Each indexed partial may have its
own neighborhood. Continuity is taken within its natural domain.

The text indicates induction. The supplied details explain why total
derivatives of lower order exist throughout a neighborhood even when
the top partials are continuous only at x. Restrict the finitely many
partials of each mapping to a common open neighborhood. Near x each
top partial differs from its value at x by less than one in norm.
Between any two such points the difference is at most two. By (10.57)
this bounds the remainder at each nearby point by twice the sum of
the coordinate increment norms. Hence the preceding partial is
continuous there. Repeating the argument descends through the orders.

Apply Theorem 2 at each required point. Its total differential is the
sum of the partial differentials composed with the fixed coordinate
projections. The linearity and composition rules of §10.3 let us
differentiate these sums successively. At intermediate stages local
representatives agree with the iterated differential by uniqueness
of the tangent. Only the last differentiation takes place solely
at x.

PDF 102:46–58. Both sides concern mappings on all of the open
set U. Each derivative named in the criterion must exist throughout
that set. The empty index list represents f.

For the first step use Example 2 of §10.4 and Theorem 2 via their
corollary. For the supplied induction, restricting the total
differential to one axis gives the corresponding partial derivative.
Conversely, compose the partials with the coordinate projections and
sum to recover the total differential. These fixed linear operations
are continuous by the composition estimate. The differentiation
rules of §10.3 pass each subsequent derivative through them. Stopping
at a lower order gives the equivalence in parentheses.

For a nonempty list, separate the first input and group the remaining
ones by Proposition 4 of §10.2. This gives an isometry onto the
multilinear space with factors in the listed order. Its inverse
preserves continuity as well. No interchange of differentiation
indices is required.

PDF 102:59–61. The abbreviated symbols denote the same class
with the target or domain understood. As in §10.4 a member is
a mapping on U. A representative on X supplies the increments
used in differentiating. The definition asks for continuous
derivatives of every order through n, counting f as order zero.

The supplied membership criterion uses the uniqueness of the
successive tangents on U and continuity of each mapping that
has a derivative there. It also verifies the order-one convention
against the class on PDF 93:15–19.

PDF 103:3–7. The opening line gives X₁ through Xₙ as the product,
while the display ranges each of the n indices through m. For m > n
the range includes n + 1, which names no factor. The case m = n is
proved as printed.

Use the product of m factors on PDF 102:31–39 in the general criterion.
The n indices in the display form a tuple whose entries can repeat.
Converting it to a list preserves the order. Every length-n list is
obtained this way, so the two forms of the continuity test agree.

PDF 103:8–9. Exercise 1 requests details of (10.64) on PDF 98.
In the supplied proof the composite may be represented by any mapping
agreeing with it on U. The base point and its small displacements
belong to U. Given ε, require the original quotient error to be
less than ε divided by 1 + ‖L‖. Formula (10.28) then bounds the
new error even when L is zero. The equality of attached vectors
uses the parallel translation of §10.3.

PDF 103:10–11. Exercise 2 asks for the induction omitted at
PDF 101:7–10. The earlier proof treats one transposition. The
exercise uses the same fixed evaluations and supplies an induction
for all permutations without assuming the symmetry conclusion.

The preceding differential exists on a neighborhood of the point.
Permuting its arguments gives equal functions there by induction.
Apply the linear postcomposition rule to each fixed evaluation.
Uniqueness of the tangent gives equality after differentiation
in the first argument. To change that first argument, bring the
desired one to second place, apply symmetry to the second
differential of the mapping two orders lower and reverse the
preliminary move. Every permutation consists of such a choice
of first argument followed by a permutation of the tail.

PDF 103:12–16. Each mixed derivative is represented by two successive
directional limits on a neighborhood of the point. Continuity of the
second limit is required only at that point. The first derivatives
need only exist along the indicated directions, and the two outer
limits can use different open neighborhoods.

For the supplied proof, use the four corners of the parallelogram
from the symmetry argument on PDF 100. Along a line, the directional
limit gives the ordinary tangent on the parameter interval. Apply
the restricted finite-increment estimate of §10.4 to the inner
derivative on the segments parallel to the outer direction. Apply
the same estimate to the difference of the boundary values on
the other pair of sides. If the mixed derivative varies from its
central value by at most ε throughout the parallelogram, the error
in the four-point increment is at most ε times the square of the
step. Interchanging the directions preserves this increment.

PDF 103:17–21. The supplied example uses the two coordinate
directions on the real plane. The horizontal difference quotient
of x|x| at zero is the absolute value of the step. On either side
of zero the sign is locally constant, giving 2|x| for the first
partial. Vertical differentiation of either function gives zero.

Use the four-point quotient of PDF 100 with both vectors equal
to the horizontal unit vector. Its numerator at the origin is
2t|t|. The resulting one-sided limits disagree, which excludes
a second differential by the necessary limit already proved.

PDF 103:22–25. Evaluation on the coordinate vectors and symmetry
give existence and equality of the mixed partials whenever the
second differential exists. For the supplied counterexample set
g(t) = t⁴ sin(1/t) for t ≠ 0 and g(0) = 0. The Lean expression uses
the value zero of the reciprocal at zero, so all three formulas
for g and its derivatives give zero there. Separate quadratic
bounds on g and its first derivative justify the two derivatives
at zero directly. Away from zero use the ordinary differentiation
rules for powers, reciprocals, sine and cosine.

Compose g with the linear map (x,y) ↦ x+y. By the chain rule
the first differential is g′(x+y) times this linear map. It has
a derivative since g′ does, and both mixed partials are g″(x+y).
On the horizontal axis take the reciprocals of π/2 + 2πk. The
values approach −1, contradicting continuity at zero.

PDF 103:26–29. Write n = r+k. The derivative of order k is
a diagonal power of a symmetric r-linear map with values in the
kth operator space. Evaluating its value on the k directions
appends them to the r repeated arguments of A and multiplies
by n(n−1)⋯(n−k+1), represented by `Nat.descFactorial`.

For each step, group the final argument separately as in §10.2.
The remaining arguments retain symmetry since interchanging two
of them fixes the last one. Example 1 of §10.5.4 then gives the
next derivative, multiplying by the number of remaining arguments.
The recursion for successive differentials identifies this derivative
on the whole space. At order n the tuple of remaining arguments
is empty, so the map is constant and Example 1 of §10.3 gives zero
at order n+1. This includes the case n = 0.

PDF 103:32–104:24. Theorem 1 and (10.70) use positive orders
indexed by n+1. The domain of the highest differential records
existence of the lower derivatives on a neighborhood of x.
The proof needs no continuity of the highest derivative.
The Taylor polynomial sums from order zero, with f(x) given
by evaluation on the empty tuple. For each positive order
`TaylorShift.diagonal` identifies the repeated inputs with (10.68).

By (10.69) differentiating the term of degree j+1 leaves its
final slot open and cancels the factor j+1 in the denominator.
The resulting term of degree j belongs to the polynomial of f′.
`TaylorShift.lastSlot` verifies the identification of the operator
spaces and `TaylorShift.domain` verifies equality of the domains.

Subtract this polynomial from the derivative of h ↦ f(x+h).
By induction its error has norm at most ε‖v‖ⁿ for small v.
At every v = θh with 0 ≤ θ ≤ 1 this is at most ε‖h‖ⁿ for small h.
Thus the closed-segment estimate (10.48) applies with a common
finite bound, including the endpoints. It gives ε‖h‖ⁿ⁺¹ for the
original remainder since that remainder vanishes at h = 0.

PDF 104:35–105:44. Write k = n+1 with n ≥ 1. The hypotheses
in `InteriorCriticalPoint` include an open neighborhood on which
the derivatives through order n are continuous. The Taylor proof
uses their existence near x and the kth differential at x.
The lower derivatives vanish as operators. A nonzero symmetric
differential has a nonzero value on some repeated vector. To
supply this step, suppose the diagonal vanishes. Its derivative
vanishes as well. The calculation from §10.5.5, Exercise 4 frees
one slot with a nonzero scalar factor. Induction on the number
of remaining slots shows that the original map vanishes.

Taylor’s formula leaves the leading term and an error α(h)‖h‖ᵏ
with α(h) tending to zero. At a minimum divide by tᵏ along each
positive ray th and let t tend to zero. The form is nonnegative.
Testing the opposite ray at a nonzero value forces even k.
For sufficiency normalize h to a unit vector. A uniform positive
lower bound there dominates the error for every small nonzero h.
Apply the minimum argument to the negative function for maxima.

The phrase about separation from zero on PDF 104:48–51 requires
care. The proof uses the displayed signed inequalities. The
correction verifies each and also proves sufficiency for absolute
separation when the form is semidefinite. Under the unsigned
reading alone, t ↦ t³ at zero meets the hypotheses but has no
extremum. Exercise 4 applied to the product of three real numbers
gives the third diagonal form 6h³, with absolute value six on
the two-point sphere. The obstruction also checks vanishing
and continuity of the lower derivatives.

PDF 105:45–106:7. The printed sphere has center x. Parametrize
its points by z = x+h and evaluate the leading form on h = z−x.
This agrees with the unit sphere of directions in Theorem 2.
The top differential supplies a nonzero direction, so normalizing
it proves that the sphere is inhabited. Compactness in finite
dimension and continuity of the diagonal form give points with
least and greatest values. Opposite signs contradict semidefiniteness.
Homogeneity extends strict positivity or negativity from the
unit sphere to all nonzero vectors. The signed uniform bounds
then give strict local extrema by Theorem 2.

If the form takes z itself as its input, translation can change
the outcome. For f(t) = (t−2)³ at x = 2 the third diagonal form
6h³ is positive at both points of S(2,1), although f has no
extremum there. The formal counterexample translates the earlier
cubic by preserving every increment in the successive tangent
expansions. The actual directions from the center are −1 and 1,
which give opposite signs as expected.

PDF 106:8–11. The earlier plane example recalled in the remark
is the polynomial f(x,y) = x⁴+y⁴−2x² (Example 3 of the discussion
of extrema in several variables, printed pp. 465–466 in the
first volume). The proof here derives the derivatives within
this volume. Split f into functions of the two coordinates.
The chain rule and linearity give the first differential with
coefficients 4x³−4x and 4y³. These coefficients are continuous
and vanish at the origin. Differentiate the operator again to
obtain the nonzero form −4h₁² there. The even order and the
semidefinite sign thus both hold. Nevertheless f(0,t) = t⁴ > 0
and f(t,0) = t²(t²−2) < 0 when 0 < t < 1.

PDF 106:12–16. The sign argument in Theorem 2 at order one
uses only the tangent expansion. If that linear part were
nonzero, its order would have to be even. Thus every interior
extremum is stationary. If a minimum is known to exist on the
open domain, compare any stationary candidate with a point
attaining that minimum, which is itself stationary. This gives
the same minimizers whether one compares values on the whole
domain or just among the candidates. The argument for maxima
reverses the inequalities. The conclusion still applies when
several points attain a minimum or maximum. If the equation
for stationary points has only one solution, it locates any
interior extremum already known to exist.

PDF 106:18–33. Represent a C¹ curve on [a,b] by the pair of
continuous functions (f,f′) satisfying the derivative relation
within the segment, including the one-sided derivatives at
its endpoints. Addition and scalar multiplication preserve
this relation. For a < b the first function uniquely determines
the second. The subspace inherits the maximum of their uniform
norms, as used in Example 1. On a singleton the integral is zero
for every possible choice of derivative data.

Use Euclidean three-space for the arguments of L. Extend each
component of the curve by zero for interval integration as in
§10.2, Example 3. The path x ↦ (x,f(x),f′(x)) is continuous on
the closed segment, and differentiability of L implies continuity
there along the path. The resulting real integral is unchanged
by either extension outside [a,b].

PDF 107:7–20. The first mapping restricts x ↦ L(x,f(x),f′(x))
to the closed segment. The second is the integral functional
from §10.2. Their composition equals (10.72) by equality of
the integrands on the interval.

The scan of (10.74) omits the comma between f(x) and f′(x).
The three-variable definition in (10.72) fixes the reading.
For the alternative product interpretation, take the smooth
Lagrangian L(x,u,v) = u. The constant curves zero and one
have the same product f(x)f′(x) everywhere but distinct values
of L. Thus no function of just x and this product could recover
the required integrand.

PDF 107:21–22. Package (10.75) as a continuous linear
functional. The integral is linear by Example 3 of §10.2.
Its norm b−a from Example 3′ is finite, so Proposition 1 of
that section gives continuity. Example 2 of §10.3 identifies
the differential at every g with this same operator, including
when a = b.

PDF 107:30–49. The numerical partial derivatives are continuous
by §10.4. Use (10.45) to express the linear part as a sum of three
products. The Euclidean norm of the gradient difference bounds
the operator norm by Cauchy–Schwarz. The corollary to the
mean-value theorem therefore gives the first estimate. The
supremum uses extended nonnegative reals as in §10.4. The second
estimate supplies a finite upper bound.

Each of the three partial changes attains its maximum on [0,1].
Take the largest of the three maxima. In three dimensions the
Euclidean norm of a vector is at most √3 times the largest
absolute coordinate. Apply this once to the gradient difference
and once to the increment, giving the factor 3. The norm of the
underlying coordinate function in Lean is the maximum norm.

The last line of (10.77) prints u+θu. The preceding lines
and the later application both require u+θΔ. For the square of
the first coordinate at u = 0, taking Δ to be the first unit
vector gives remainder one, while the printed segment never
leaves the origin. The verified correction uses u+θΔ throughout.

PDF 107:23–29, 107:50–108:3. In (10.76) the same arguments
(x,f(x),f′(x)) enter the second and third partials, as in
(10.72). The third partial again lacks a comma, and the last
remainder display prints X for x. The product reading fails
even for L(x,u,v) = v². Its third partial is 2v. The paths
t ↦ 0 and t ↦ t start at zero and thus have zero products
at that point, yet the third partial takes different values.

The variation in the three arguments is Δ = (0,h(x),h′(x)).
The maximum of its absolute coordinates is bounded by the C¹ norm
of h. Pointwise multiplication by the two fixed continuous
coefficients and addition give a continuous linear map into the
space of continuous functions with the uniform norm.

Enclose the trajectory in a closed ball and enlarge its radius
by one. For small enough h, every segment of perturbed arguments
lies in the larger ball. Uniform continuity of the gradient on
this compact ball makes every partial change less than ε/3 on
every segment. Apply (10.77) with the corrected increment and
take the uniform norm to bound the remainder by ε times the
C¹ norm of h. This proves differentiability by the definition.

PDF 108:4–11. Use the factorization on PDF 107 and apply the
chain rule of §10.3. The differential of integration at any
integrand is integration itself. Inserting (10.76) gives the
integral of the sum ∂₂L h + ∂₃L h′. Both coefficients are
evaluated at (x,f(x),f′(x)).

The scan omits the comma between position and velocity in the
second partial and closes the sum before the factor h′.
Test both readings with L(x,u,v) = u². For f constant at c,
the product f(x)f′(x) is zero for every c while ∂₂L is 2c.
Taking f and h constant at one on [0,1] gives a first variation
of two. Any integrand with h′ as a factor of the entire sum
would give zero.

PDF 108:12–17. The endpoint constraints on the curves in (10.72)
define an affine subspace. A difference of two admissible functions
vanishes at both endpoints, so adding any multiple of that difference
preserves admissibility. At an admissible f, translation identifies
the direction space with the displacements h for which h + f still
takes values A and B. Cancelling the values of f at each endpoint
gives h(a) = h(b) = 0, and the same calculation proves sufficiency.
Use the identification on PDF 81 to read an attached tangent vector
as such a displacement. The argument also holds when a = b at any
admissible base curve, which then requires A = B.

PDF 108:17–25. Use the criterion for C² on PDF 102 for the
Lagrangian. Evaluation at the third coordinate vector is continuous
and linear, so the first differential of L applied to that vector
gives a C¹ function G = ∂₃L. On a closed interval, take f in C² to
mean that its continuous derivative belongs to C¹, with the same
convention for endpoint derivatives as in (10.71).

The trajectory has derivative (1,f′,f″). Composing G with the
trajectory gives a continuous derivative D by the chain rule.
Recording D by its within-interval derivative property avoids
differentiating an arbitrary extension at the endpoints. Apply
integration by parts to G h′ along the trajectory. Translation
in the affine space of admissible curves gives h(a) = h(b) = 0.
The remaining integrand is (∂₂L − D) h.

On line 21 the scan joins f(x) and f′(x) in the third partial.
The two arguments are separate in (10.72). Even at this higher
regularity a product would lose information. Take L(x,u,v) = v²,
whose first derivative depends linearly on the point. The curves
±(x²−x) on [0,1] have the same endpoints and identical products
ff′. Yet G = 2f′ along either curve has derivative 4 on the first
curve and −4 on the second.

PDF 108:26–29. The extremum is relative to the affine space of
admissible curves with the C¹ norm of (10.71). Use displacements
h from the base curve as coordinates. Their whole direction space
is available, so the translated functional has an interior
extremum at zero. Its differential restricts the original one
because the norm and remainder estimate persist on the subspace.

Apply the order-one sign argument of Theorem 2 from PDF 106 to
this translated functional. The vanishing condition concerns
precisely the h with h(a) = h(b) = 0. This step needs only the
C¹ hypotheses giving (10.78) and in particular applies under
the C² hypotheses of (10.79).

PDF 112:29–34, cited on PDF 108:30. Supplied proof of §10.6.4
Problem 3(a). Represent a continuous φ on [a,b] by any function
continuous on the segment. Extend the restriction constantly
beyond each endpoint and integrate twice from a. Subtract the
line joining the endpoint values of this second primitive H.
Then h(a) = h(b) = 0 and h″ = φ on the segment. The pair of
restrictions h, h′ and the pair h′, φ give the two C¹ curves
required by the C² test.

Use h in the hypothesis. Integration by parts gives
∫ (h′)² = [h′h] − ∫ φh = 0. If h′ were nonzero anywhere
on the segment, continuity and positivity would make the
integral positive. Thus h′ vanishes, and uniqueness of the
derivative within the segment gives φ = 0 even at the endpoints.

Use a < b as in the integral norm on C[a,b] in §10.1.
The interval must be nondegenerate. If a = b is allowed,
the constant function one has zero integral against every
test function, as verified in `singletonVariationTests`.

PDF 108:29–36. On a nondegenerate segment use the C² hypotheses
of (10.79) and the fixed endpoint extremum of Example 1. The
difference ∂₂L − D, where D is the derivative along the trajectory
of ∂₃L, is continuous. Its integral against each C² variation
vanishing at both endpoints is zero by stationarity and (10.79).
Apply Problem 3(a) on PDF 112 as directed. This gives (10.80)
throughout the closed segment. Uniqueness of the derivative
within the segment identifies D even at the endpoints.

The intermediate result uses stationarity only on C² variations.
Example 1 gives it on all C¹ variations. The restriction to C²
curves in Problem 3(b) is a separate source claim.

PDF 108:38–109:6. Example 2 starts with the planar shortest-path
question and then restricts the computation to C¹ graphs joining
(0,0) to (1,0). The graph of f has coordinates (x,f(x)), hence
velocity (1,f′(x)). Apply the speed integral of §10.4 Problem 2(a)
with the Euclidean norm. On the open interval this is the ordinary
derivative. The one-sided endpoint values do not affect the integral.

The integrand in (10.81) is L(x,u,v) = √(1 + v²). The formula
for length holds for every C¹ graph on this parameter interval.
The two zero endpoint values select the graphs in the problem.
To check the regularity needed for (10.80), compose the last
coordinate projection with the scalar speed function. Its derivative
v/√(1 + v²) has continuous derivative by the quotient rule, since
the square root is strictly positive. Multiplication of the fixed
projection by this scalar gives the first differential of L.

PDF 109:7–18. Apply (10.80) at a C² extremal for the graph
length in (10.81). Varying the position leaves the Lagrangian
unchanged. Varying the velocity gives the derivative of
v ↦ √(1 + v²), so the third partial along the curve equals
f′(x)/√(1 + f′(x)²).

By (10.79) this quotient has a derivative throughout the closed
interval in the one-sided sense at either endpoint. The equation
gives zero for that derivative. Integration from 0 to each x
shows that the quotient equals its value at the left endpoint.

PDF 109:19–25. Use [0,1] throughout, as specified on PDF 108.
The occurrence of [a,b] on line 22 denotes this same interval.
Constancy of u/√(1 + u²) on an interval implies constancy of u²
there by squaring and cross-multiplying. Comparing the endpoints
with their midpoint excludes any nontrivial interval. If f′ took
two distinct values, continuity would supply every intermediate
value, contradicting (10.82). Integrating the constant derivative
gives a line. The values at zero and one force f to vanish.

The source restricts the planar problem to C¹ graphs on PDF
108:43–47. To check minimality in that entire class, compare the
speed in (10.81) to one. If f′ is nonzero anywhere the comparison
is strict on a relative neighborhood, so the integral exceeds one.
The horizontal segment realizes length one. This supplied check
does not require the minimizer to be C².

PDF 109:26–44. Set x positive vertically downward. The graph
class takes a positive final depth x₁, positive final horizontal
displacement y₁ and endpoint values 0 and y₁. This is a restriction
of the model in Example 3. Line 40 refers to Problem 4, which
concerns surfaces of revolution on PDF 112. Problem 5(a) addresses
the singular Lagrangian. Neither reference establishes that all
fastest tracks are smooth graphs.

The text uses the frictionless speed law without a derivation.
For the supplied proof, write the motion in time coordinates.
Take the velocity continuous up to both endpoints. In the interior
Newton’s law gives acceleration (g + n₁,n₂), where (n₁,n₂) is
the track reaction per unit mass. Frictionless contact makes its
scalar product with velocity zero. Differentiating the squared
speed minus 2gx therefore gives zero, so this quantity equals its
initial value. Release at depth zero from rest gives (10.83).
The calculation does not require the track to be a graph or
the acceleration to be defined at release.

PDF 109:45–48. The length accumulated from depth zero to x is
the speed integral of the graph as in (10.81). To differentiate
at the endpoints, extend the speed constantly beyond the segment
and restrict the primitive back to it. Inside the segment the
extension does not affect the primitive.

For any displacement dx, substituting dy = f′(x) dx gives the
length √(1 + f′(x)²) |dx|. In the direction of increasing depth,
dx ≥ 0, so this is the differential of accumulated arc length
in (10.84). This orientation follows from the downward coordinate
and the parametrization from 0 to x₁ on PDF 109:33–39.

PDF 109:49–110:4. The scan shows (10.85) at the top of printed
page 93 between the running head and the continuation on line 3.
The OCR omits this display. Its factor 1/√(2g) comes from
dividing the arc differential in (10.84) by the speed in (10.83).

The integral on each initial segment converges because the
graph speed is continuous and the weight x^(−1/2) is integrable.
All pointwise divisions used in the integral comparison take
place in the open interval. No value at release is needed.

As a further check, parameterize a frictionless motion by time.
The depth runs strictly increasingly from zero to the prescribed
final value, expressing one forward traversal. The chain rule
along y = f(x) gives the velocity components. The norm of that
velocity equals both the arc speed times the rate of descent
and √(2gx). Thus the primitive of the time density, evaluated
at the current depth, has derivative one in the interior.
Continuity up to release and arrival gives the stated total time.
The integral formula itself holds for every C¹ graph.

PDF 110:5–9. Substitute (x,f(x),f′(x)) into
L(u¹,u²,u³) = √((1 + (u³)²)/u¹). The result is the integrand
under the integral sign in (10.85). The factor 1/√(2g) stays
outside that integral. For g > 0, both multiplication and division
by this factor preserve order, so a local extremum on the chosen
class of tracks is unchanged by this normalization.

The expression has a singularity at depth zero. The integral
identity uses the convergence in (10.85). It does not assert
regularity of L at the release point.

### §10.6.4 Problem 5(a), PDF 112:43–46

The weight 1/√x defines a bounded integral operator on continuous
functions. Its value at zero has no effect on the integral. Applying
the chain rule to the smooth graph speed followed by this operator
gives (10.78). For a C² curve write q for the velocity partial of
graph length and p = q/√x. At positive depths p′ = r/(x√x), where
r = xq′ − q/2 is continuous up to zero. A variation h vanishing at
zero factors as xH with H continuous by the definition of h′(0).
Thus ph tends to zero and p′h is integrable. Integrating the product
derivative gives (10.79). Testing with x²g reduces (10.80) to
Problem 3(a) for the continuous coefficient √x r. The equation is
pointwise on (0,b], with the derivative taken from within at b.

For an extremal with only C¹ regularity at release, take h′ equal
to √x (q − c√x) with c chosen to make its integral zero. Stationarity
gives zero for the integral of (q − c√x)². This supplies the same
equation at positive depths without requiring a bounded second
derivative at release.

### §10.6.3 Example 3, PDF 110:10–14

The derivative in the display acts on f′(x)/√(x(1+f′(x)²)).
`descentEulerReduction` substitutes the position and velocity
partials in (10.80) using a derivative predicate. For the actual
travel-time functional, `p110_l10` first removes the constant
positive scale factor, then uses Problem 5(a). The differential
equation holds on (0,x₁], with a one-sided derivative at x₁.
There is no assertion of differentiability at depth zero.

### §10.6.3 Example 3, PDF 110:15–20

The integration constant is the value of the ratio from the
preceding equation at depth x₁. Its constancy on (0,x₁] follows
by integrating on [x,x₁] for x > 0. Multiplication by √x gives
two continuous functions which agree on a dense subset of [0,x₁].
The resulting identity therefore includes the release point.
The downward axis is the x-axis, so distinct vertical lines mean
distinct prescribed values A and B of the horizontal coordinate.
When c = 0 the slope vanishes, forcing A = B by integration.

### §10.6.3 Example 3, PDF 110:21–25

By the arc element (10.84), ds/dx is at least one. The function
s(x) − x is nondecreasing, so s(x) is strictly increasing and maps
the depth interval onto the full arc interval. Its inverse x(s) is
1-Lipschitz. The reciprocal difference quotients give dx/ds,
including the one-sided derivatives at the endpoints. Composing
the horizontal coordinate with this inverse gives an actual function
y(s). The chain rule gives dy/ds = f′(x)/√(1+f′(x)²), so (10.86)
and (10.87) use the same nonzero constant.

### §10.6.3 Example 3, PDF 110:26–35

The graph is traversed in the direction of increasing depth x.
The tangent (1,f′(x)) therefore has signed angle φ = arctan f′(x)
from the positive x-axis. This convention preserves the sign of
horizontal motion. The two component identities follow from the
previously computed derivatives of x(s) and y(s) and the sine and
cosine of the arctangent. They apply to any C¹ graph on a nontrivial
depth interval, including the one-sided derivatives at its ends.

### §10.6.3 Example 3, PDF 110:36–39

Positive final depth ensures a nondegenerate arc interval. Hence
(10.87) and the second equation of (10.88) give the same derivative
even at the endpoints. The theorem retains sin φ = c√x alongside
(10.89). This records the sign lost on squaring. The depth belongs
to the original interval [0,x₁], so (√x)² = x there, and c ≠ 0
permits division by c².

### §10.6.3 Example 3, PDF 110:40–54

The parameter set is the image of the arc interval under the
continuous signed tangent angle. The calculation works for either
sign of c. By (10.89), x(φ) = sin² φ/c² lies in the graph domain
throughout this set. For y(φ) = f(x(φ)) the chain rule multiplies
the slope tan φ by 2 sin φ cos φ/c². The tangent has positive
depth component on the graph, so cos φ is nonzero and the product
equals 2 sin² φ/c². Derivatives at the ends are taken within the
set of angles attained by the trajectory.

### §10.6.3 Example 3, PDF 110:55–59

The scan prints (2/c²)(2φ − sin 2φ) + b. Its derivative at
c = 1, φ = π/4 is 4, while the derivative immediately above
the formula is 1. Changing b does not affect the derivative or
the fourfold displacement error at distinct horizontal endpoints.

The double-angle formula gives the primitive
(2φ − sin 2φ)/(2c²) for 2 sin² φ/c². The signed tangent angle
is continuous on the arc interval, so the set of angles attained
contains the segment between any two of them. Integrating the
zero derivative of y minus the primitive on that segment gives
one constant throughout the arc. At release the signed sine
identity and the range of the angle give φ = 0. Thus b = A,
the prescribed initial horizontal coordinate. The original
coefficient remains in the open record and in
`printedDescentCoordinate`.

### §10.6.3 Example 3, PDF 111:3–10

The printed substitution a = 2/c², t = 2φ reproduces the printed
horizontal formula (10.90). By the double-angle identity it gives
x = 4 sin² φ/c², contradicting (10.89) at every positive depth.
The explicit instance c = 1, φ = π/4 respects the signed sine
identity with depth 1/2, while the printed substitution gives 2.

The coordinate functions of (10.91) themselves are retained.
Taking a = 1/(2c²) recovers (10.89) and the corrected (10.90)
simultaneously. The formal statement keeps the same nonzero c
and proves a > 0 for the descent graph.

### §10.6.3 Example 3, PDF 111:11–13

For any nonzero scale, the depth condition reduces to cos t = 1.
A zero-depth parameter t₀ is therefore an integer multiple of 2π.
Under the parameter change from t to t + t₀, both trigonometric
terms stay fixed. The linear term adds a t₀ to the horizontal
translation. With this adjustment the new coordinates at t = 0
agree with both original coordinates at t₀, and the correspondence
holds for all remaining points as well.

### §10.6.3 Example 3, PDF 111:13–22

After shifting the initial parameter to zero, the horizontal
coordinate there is b. Thus the origin condition forces b = 0.
This argument applies to any nonzero scale with a point at the
origin. For the descent graph the signed sine identity and the
range of the tangent angle give φ = 0 at release, so the parameter
2φ already starts at zero. The ordered pair in `descentCycloid`
records depth first and horizontal displacement second. The
preceding record and this one share line 13 at the sentence break.

### §10.6.3 Example 3, PDF 111:23–24

The curve (10.92) is the sum of the center (a,at) of a rolling
circle and its rotating radius (−a cos t,−a sin t). The descent
follows a portion of this curve starting at t = 0. The two-sided
cycloid has zero velocity there and second and third derivatives
(a,0) and (0,a), giving the ordinary cusp criterion.

The branches at t and −t have equal positive depth and opposite
horizontal displacements for 0 < t < π. The mean value theorem
applied to t − sin t bounds the absolute horizontal-to-depth
secant ratio by |t| near release. The limit gives the vertical
tangent independently of the vanishing velocity.

### §10.6.3 Example 3, PDF 111:24–25

The scale a acts by scalar multiplication on the ordered pair of
coordinates. For x₁ > 0 the depth equation forces 1 − cos t ≠ 0.
Thus a = x₁/(1 − cos t), and the horizontal equation becomes
x₁(t − sin t) = B(1 − cos t). Substitution proves the converse.
For an extremal represented by (10.92), the inverse arc parameter
at the total length recovers x₁ and the endpoint condition gives B.
The record shares line 24 with the preceding sentence on the cusp.

### §10.6.3 Example 3, PDF 111:26–27

The unit cycloid at t = 3π reaches (2,3π). To formalize the
sketch, intersect the first arch with the ray through this point.
The signed function 2(t − sin t) − 3π(1 − cos t) changes sign
between π and 2π. At the intervening crossing the depth is
strictly between zero and two. Scaling by 2/(1 − cos t) therefore
gives a distinct cycloid with the required endpoint.

This proves nonuniqueness in the parametric family (10.92).
Both parameter intervals extend beyond the first depth maximum.
No assertion of multiple minimizing graphs follows from the
endpoint calculation.

### §10.6.3 Example 3, PDF 111:27–28

Nonuniqueness of endpoint solutions alone does not exclude a
local extremum. The two cycloids used in the preceding sketch
both extend past the first depth maximum. The parameters π ± u
give equal depths and different horizontal coordinates for small
positive u, so neither full arc is a graph of the type in (10.71).

To complete the comparison of Euler candidates within the stated
graph class, take q(x) = x² − x and L(x,u,v) = u³(u − q(x))².
Both the zero path and q solve (10.80) on [0,1] with zero endpoints.
The velocity partial vanishes identically, and the position partial
vanishes on both paths. The polynomial's two differential stages
are checked in the book's operator spaces via the remainder estimate
of (10.31). For the fixed-endpoint variation c q, the integral is
(−c)³(c − 1)² times the positive integral of (x − x²)⁵.
The paths for c and −c tend to the zero path in the C¹ norm,
and their functional values have opposite signs for 0 < c < 1.
Thus this solution of (10.80) is neither a local minimum nor
a local maximum. The general claim is proved with this added
comparison, without treating the multiple scales as a proof
of insufficiency by themselves.

### §10.6.3 Example 3, PDF 111:28–30

For the positive coordinates assumed on PDF 109, intersect the
ray through (x,y) with the unit cycloid. Its ratio
(t − sin t)/(1 − cos t) is strictly increasing on 0 < t < 2π.
The secant estimate near zero and the intermediate value theorem
give a crossing, hence a unique first-arch solution.

Dividing the arc element by the speed from (10.83) gives the
constant √(a/g) off the countable set of cusps. The time to
parameter t is therefore t√(a/g). The motion with angular rate
√(g/a) starts from rest and realizes this time. Its acceleration
minus gravity is normal to the velocity.

For a competitor reaching the same endpoint at u ≥ 2π, the
bound |sin(u − 2π)| ≤ u − 2π gives y ≥ πx and gT² ≥ 2πy.
The first-arch solution then has π < t < 2π, so sin t < 0
and gT² < 2πy. Its horizontal displacement per unit scale is
less than 2π, while every later competitor has displacement per
unit scale at least 2π. Thus the largest scale wins the comparison.
The quantifiers range over all cycloid solutions of (10.92).
This comparison makes no sufficiency claim for arbitrary tracks.

PDF 111:32–44. Supplied solution of §10.6.4 Problem 1(a).
Use the segment of §10.4 with real parameter t over either scalar
field. The partial domains in Definition 1 of §10.5 ensure that the
Taylor polynomial at x and the function on the segment are defined.
Continuous differentiability through order n gives continuity of
the error on the closed segment. Only the open segment needs the
differential of order n+1 and its bound.

For n = 0 the derivative along the line is f′(x+th) applied to h.
At the next order differentiate the polynomial as in Theorem 1
of §10.6. The derivative of the error is the Taylor error for f′
one order lower, applied to h. The shift of operator spaces
preserves norms and continuity. Apply the induction hypothesis
to f′. To estimate its error at t, compare the increments on [0,t]
with those of the corresponding real power function by §10.4
Problem 1, using s = tu. Its derivative gives the inductive bound,
and the initial error vanishes. Finally (10.28) supplies the
factor ‖h‖. This argument also covers h = 0.

PDF 111:45–47. Supplied solution of §10.6.4 Problem 1(b).
By part (a) the Taylor error is continuous at both endpoints.
Its derivative norm in the interior is bounded by the derivative
of s ↦ M ‖h‖ⁿ⁺¹ sⁿ⁺¹ / (n+1)!. Apply the comparison from
§10.4 Problem 1 on the full unit interval. The comparison
function vanishes at zero and takes the stated bound at one.

PDF 111:48–52 and 56–58. In §10.6.4 Problem 1(c) the OCR
interleaves the right side of the displayed bound with Problem
1(d). The page image gives the factor M/(n+1)! multiplying
‖h‖ⁿ⁺¹. For the supplied proof, use part (b) and evaluate the
polynomial of Theorem 1 at zero and h. At zero every term of
positive degree vanishes, so g(0) = 0. At the other endpoint
g(1) is exactly the remainder on the left of the display.

PDF 111:53–55, 59. Supplied answer to §10.6.4 Problem 1(d).
At every point of U the existence of the differential of order n+1
already gives continuity of the differential of order n, by the
definition of iterated differentials and the continuity of a
differentiable mapping. Put M = 0 in part (c) to get equality
on segments in U.

A connected component of U is open since every point lies in
a ball contained in U and such a ball is connected. To reach
all points on a component, use induction on n. At order zero
apply §10.4 Problem 4(b). For the next order the induction
hypothesis gives the exact Taylor polynomial for f′. By the
differentiation step of §10.6 Theorem 1, the difference between
f(x+v) and its Taylor polynomial has zero differential on the
component translated by −x. It is constant there and vanishes
at v = 0. This proves polynomiality of degree at most n on
each component, allowing different coefficients on disjoint
components. For instance a function may be constant with
different values on two disjoint open intervals.

PDF 112:3–7. Supplied solution of §10.6.4 Problem 2(a).
Fix a tuple and restrict each input of A to the span of that
tuple. The restriction retains symmetry and has zero diagonal.
By §10.2 Problem 1(b) it is continuous since the span has finite
dimension. Use the argument of PDF 105:9–11 over either the real
or complex field. Differentiate the diagonal at x. The resulting
operator is n times A with its last input free and all others
equal to x. Since the original diagonal was identically zero,
so is this operator. Induction on the number of repeated slots
and cancellation of the positive integer factor give zero on
the prescribed tuple. For zero slots the sole tuple is itself
a repeated input.

PDF 112:8–15. Problem 2(b) omits the symmetry hypothesis from
part (a). Even continuous coefficients need not be determined by
their diagonal values. On the real plane the zero function admits
an exact quadratic expansion with L₂ equal to the determinant,
whose value on the two coordinate vectors is one. Its actual
second differential is zero by §10.5 Problem 4.

Supplied solution with symmetry restored. Use order n+1 to
cover every positive order in Definition 1 of §10.5. The family
of coefficients has a map on the empty tuple at order zero.
Entries beyond the specified order are unused. The printed
remainder is scalar multiplication of α(h) by ‖h‖ⁿ⁺¹, with
the real scalar embedded in the field. The expansion holds
near zero, and the limit of α uses nonzero increments.

Subtract Theorem 1 of §10.6 and put h = tv for fixed v.
By multilinearity the difference is a polynomial in t of order
at most n+1 and is little-o of tⁿ⁺¹. Removing its highest term
gives a polynomial little-o of tⁿ. Induction forces the lower
coefficients to vanish. Divide by the last power for nonzero t
and let t tend to zero. Thus every repeated value is determined.
By Proposition 1 of §10.5 each differential is symmetric. Apply
part (a) to its difference from the corresponding symmetric
coefficient to recover all tuples.

PDF 112:16–19. Supplied solution of §10.6.4 Problem 2(c).
Set α(h) equal to |h| on the rationals and to zero elsewhere.
Then |α(h)| ≤ |h|, so it tends to zero. The real function
f(h) = |h|ⁿ α(h) has the expansion in part (b) with all
coefficients zero, hence even symmetric. At each positive
rational q the value is positive, while the limit through
irrationals is zero. An nth differential at zero for n > 1
would imply a second differential there and therefore a first
differential in a whole neighborhood of zero. By §10.3 this
would give continuity at a positive rational in that neighborhood,
a contradiction.

PDF 112:20–28. Supplied solution of §10.6.4 Problem 2(d).
For A from X to Y, its inverse B goes from Y to X. Work first
on any open subset of the invertible operators. For C = (A+h)⁻¹
use C = B − BhC, the recursion underlying (10.36). When
‖B‖ ‖h‖ ≤ 1/2 this gives ‖C‖ ≤ 2‖B‖. Truncating the geometric
sum after degree n leaves (−Bh)ⁿ⁺¹ C, hence an error of order
o(‖h‖ⁿ). This finite argument needs no completeness.

The linear term is h ↦ −BhB as in (10.33). If inversion is Cⁿ,
both occurrences of B in this operator depend Cⁿ on A by
continuous bilinear composition. This proves the next order,
starting with continuity from the first derivative. Transport
these derivatives to Definition 1 of §10.5 by the operator norm
identity of §10.2 and the remainder in (10.31).

Sum the signed ordered product over all permutations. Swapping
inputs reindexes the sum. On repeated inputs it has n! equal
terms, so division by n! gives exactly the coefficient in (10.36).
Parts (a) and (b) identify this symmetric map with the differential.
The two permutations at order two already rule out the printed
product on the real line with A and both directions the identity.

Completeness of X makes the inversion domain open by §10.3
Proposition 2. Without this hypothesis take the polynomial
space of §10.2 Problem 5 and M multiplication by the variable.
The maps I − tM approach I. For every nonzero t the equation
(I − tM)P = 1 is impossible by evaluation at 1/t. Thus I
belongs to the domain but is not an interior point, as required
for differentiability by Definition 1 of §10.3.

PDF 112:35–38. Supplied solution of §10.6.4 Problem 3(b).
Represent a C² curve as a pair (f,v) of C¹ curves with v = f′.
The maximum product norm controls the three uniform norms
of f, f′ and f″. The fixed endpoint conditions and v = f′
define an affine space. Project to f to compute the differential
of (10.72) by (10.78). At an extremum this gives stationarity
for every C² variation with zero endpoints. An extremum on
the same class for the C¹ norm also qualifies by continuity
of this projection.

Retain the C¹ integrand of (10.72). Write P and Q for the
position and velocity partials along the curve. Take a primitive
R of P using the construction in part (a). Integration by parts
with the zero endpoint conditions gives ∫(Q−R)h′ = 0. For each
test g of part (a) let h be the primitive of g minus its mean,
starting at zero. Then h is C² with both endpoints zero.
Thus Q−R minus its own mean integrates to zero against all
such g. By part (a) it vanishes identically. Now Q = R + c
has derivative P, one-sided at the endpoints, which proves
(10.80) without requiring second partials of L.

PDF 112:39–42. Supplied solution of §10.6.4 Problem 4.
Use the nonnegative radius as ordinate and the C¹ graphs of
Example 1 with a < b and positive circle radii A and B.
`RevolutionElement.lean` computes the two tangent vectors
of (x, f cos θ, f sin θ). The area of their parallelogram
integrated in θ gives 2πf√(1+f′²). No surface theory from a
later chapter is needed.

On the open set of positive profiles the first variation and
the stationarity argument extracted from Problem 3(b) give
p′ = s, where s = √(1+f′²) and p = ff′/s. Thus (f²−p²)′ = 0,
so f/s = c > 0. Now p = cf′, and (arsinh f′)′ = 1/c.
This proves f(x) = c cosh((x−d)/c), including at horizontal
tangents, without assuming f twice differentiable. Since
|p| < f and p′ ≥ 1, a separation b−a ≥ A+B precludes a minimum.

To test global minimality, put D = b−a and vary T > 0. Let
H(t) = (A sinh(T−t) + B sinh t)/sinh T, so H″ = H, H(0) = A,
H(T) = B. Define E(T) = (D²/T + BH′(T) − AH′(0))/2.
For k = D/T compare the area divided by 2π with the total
increment E(T) of kx + H′(t)(f−H(t)/2) − k²t/2.
Taking t(a) = 0 and q = t′ = s/f, with T = t(b), gives the
lower bound E(T). The difference of the densities times 2q
is (q(f−H))² + (f′−qH′)² + (1−qk)². Conversely for each
T > 0 the positive graph H((x−a)/k) has area at most 2πE(T)
by the square inequality. A minimizing catenary has T = D/c
and coincides with this interpolant. Thus minimization of
E on the positive half-line is an exact scalar selection test.

If the radius vanishes anywhere, split the integral there and
use s > |f′|. The two parts together give area strictly greater
than π(A²+B²). Positive interpolants approach or improve upon
this bound, since E(T) ≤ (A²+B²)/2 + (D²+A²+B²)/(2T). Hence
even permitting contact with the axis leaves the answer unchanged.

PDF 112:47–49. Supplied solution of §10.6.4 Problem 5(b).
As in Example 3, x increases downward. Let u > 0 be the
magnitude of the initial velocity along the frictionless pipe.
The normal reaction does no work. The energy balance used
for (10.83) gives speed √(u²+2gx), so the level of zero speed
is h = u²/(2g) above the starting point. In `MovingTrackTranslation.lean`
the change X = x+h preserves the arc element and converts the
time density to ds/√(2gX) on the translated track. This compares
any family of parametrized tracks with finite time. The translated
starting point lies at X = h. The result does not adjoin an arc
from rest to the given path.

For increasing depth, `MovingDescentTime.lean` checks (10.85)
with this speed against the elapsed time of the motion. Repeat
the factorization of part (a) with continuous weight 1/√(u²+2gx).
By the centered tests of Problem 3(b) the weighted slope
f′/√((1+f′²)(u²+2gx)) is constant. Its derivative vanishes
even at release. Hence sin φ = c√(x+h) with c nonzero for
distinct horizontal coordinates. The initial slope cannot be
zero, whereas (10.86) forces zero initial slope from rest.

Use the same signed tangent angle and corrected primitive as
in (10.89)–(10.91). For t = 2φ and R = 1/(2c²), the coordinates
are x = R(1−cos t)−h and y = R(t−sin t)+d. Subtract the initial
value of the primitive to determine d, since t starts away
from zero. In the C¹ graph class of Example 3 these stationary
profiles are strict global minima. The tangent-line inequality
for √(1+f′²) is strict wherever a competitor changes slope,
and the linear term integrates to zero by the fixed endpoints.
No graph existence claim for arbitrary endpoint data is needed.

PDF 112:50–52. Supplied solution of §10.6.4 Problem 5(c).
Keep the original release level in the speed law (10.83).
On a parametrized track the time density is the length of
the derivative vector divided by √(2gx). Allow continuous
tracks with finite time and nonnegative depth, C¹ and at
positive depth except at finitely many parameter values.
The exceptional set accommodates isolated instants at the
release level and corners. The graph representation gives
precisely (10.85), as checked in `GraphAsDescentTrack.lean`.

Split at any occurrence of P. An increasing affine parameter
change puts a competing arc on the initial parameter interval
without changing travel time. Join it at P to the original
final arc. Continuity at P is preserved, and adding the join
to the exceptional set preserves piecewise regularity. The
density is unchanged off the join on each corresponding arc.
Both total times therefore include the very same final time,
which cancels. At the initial parameter itself the elapsed
time is zero and every competitor has nonnegative time.

The C¹ graph problem of Example 3 needs a separate check,
since matching positions at P does not match slopes.
`InitialDescentGraph.lean` restricts the function and its
derivative together. The weighted velocity partial from part
(a) stays constant for positive depth. Multiply the tangent-line
inequality for graph speed used in part (b) by the weight
1/√x. The linear term integrates to zero since both graphs have
the same horizontal displacement. This proves the minimum on
each initial graph without a corner or a prescribed final slope.

PDF 112:53–113:5. Supplied solution of §10.6.4 Problem 5(d).
Use the parametrized tracks of part (c) in the coordinate
system of Example 3. Take the trial cycloid (10.92) of scale r
through the endpoint on its first arch, with final parameter
T in (0,2π). Its time to parameter t is t√(r/g). By part (c),
any initial arc of the minimizing track ending there takes at
most T√(r/g). To justify continuing the calculation across
a vertical turning point, compare the two tangent directions
from (10.88) directly, without inverting the depth.

Write θ for elapsed time divided by 2√(r/g), so the trial
tangent angle equals θ. Compare any track (x,y) to the trial
direction at angle α = θ+δ. The comparison quantity
D = 2rα − x cot α − y vanishes on the trial arc with δ = 0.
Whenever 0 < α < π it is nondecreasing along a competitor.
Indeed, the speed law gives x′²+y′² = 8rx θ′². Project onto
(cos α,sin α) and use 2r sin α + x/sin α ≥ √(8rx) to see
D′ ≥ 0. Continuity joins the finitely many exceptional points.
Arrival with θ < T/2 would give a contradiction by choosing
δ = T/2 − θ at the endpoint. Then D starts at 2rδ > 0 and
ends at zero. This also proves minimality of the first arch.

For equal times let δ decrease to zero in the initial comparison.
Clearing the sine first shows that zero elapsed time forces
zero depth. Every nontrivial initial interval contains a point
of positive depth. Thus θ > 0 after the start, and D with δ = 0
is nonnegative and ends at zero. It vanishes throughout.
On each remaining arc its increment as a function of δ has
a minimum at zero, so x/sin² θ has the same value at the two
ends. At the prescribed endpoint that value is 2r. Substitution
in D = 0 gives y = r(2θ−sin 2θ). Hence t = 2θ gives (10.92)
throughout, with a continuous nondecreasing parameter covering
[0,T]. This argument uses no hypothesis on the sign of x′.

PDF 113:6–9. Supplied solution of §10.6.4 Problem 5(e).
Choose the endpoint (2,3π) used to illustrate the scale
ambiguity of Example 3. The larger scale in `p111_l26` places
the endpoint at π < T < 2π. Part (d) both proves minimality
of this first arch and fixes its image for every minimizing
track. The parameters π − u and π + u for sufficiently small
positive u then give the same x but different y, by the
graph restriction proved for `p111_l27`. Thus no function
of depth represents the minimizing curve.

PDF 113:10–14. Supplied solution of §10.6.4 Problem 5(f).
Take T = π and unit scale in (10.92). The minimum proved in
part (d) has the graph y = arccos(1 − x) − sin(arccos(1 − x))
on [0,2]. Part (e)'s image argument applies to every minimizing
parametrization. At t = π the depth derivative is zero whereas
the horizontal derivative is 2. The chain rule from the left
therefore excludes a finite endpoint derivative of this graph.

For (10.85) use the C¹ curves with the prescribed endpoint
values 0 and π. Their times form a nonempty set bounded below,
as seen from the straight segment and the nonnegative integrand.
To exclude a minimum within that smaller class, apply the
necessary graph equation independently. In (10.92) the final
parameter t is twice an arctangent, hence t < π. Positive
horizontal displacement forces t > 0. But first-arch uniqueness
for (2,π) requires t = π. This contradiction rules out attainment
of the greatest lower bound without having to evaluate it.

PDF 113:15–16. Supplied solution of §10.6.4 Problem 5(g).
Use the frame and hypotheses of Example 3 (PDF 109:26–36).
The second point is lower and off the vertical through the
first. The third coordinate z measures displacement normal to
their vertical plane. Extend the finite-time piecewise C¹
competitors of part (c) to space. Projecting to (x,y) preserves
depth. In (10.85) it removes the summand z′² from the squared
speed, so finite time implies finite projected time. The
first arch of part (d), with z = 0, gives a spatial minimum.

For any minimum, the excess of elapsed time over projected
elapsed time is nondecreasing and starts and ends at zero.
Differentiation between the finite exceptional parameters
forces z′ = 0. Continuity gives z = 0 everywhere. Thus part (d)
applies to the projection, also a minimum.

Formula (10.92) is C∞ in t, but its velocity vanishes at
release. For a regular parametrization take s = 1 − cos(t/2),
the arc length divided by 4r. Integrate the tangent from
(10.88) in this parameter. The resulting velocity in the plane
is 4r(1 − s, √(1 − (1 − s)²)). It is continuous and never
zero, even at s = 0. The chain rule and the common initial
point identify this primitive with (10.92) on the first arch.
The horizontal coordinate increases strictly there. The theorem
gives a continuous nondecreasing change from the original
parameter onto the whole new interval, allowing pauses in the
original parametrization.

PDF 113:17–22. Supplied solution of §10.6.4 Problem 6(a).
Orient each descent from the higher point as the problem
allows movement from one point to the other. In the frame
of Example 3 let X be the absolute difference in heights and
B the horizontal distance. Take the infimum over the times
of spatial tracks of Problem 5(g), admitting a zero interval
for coincident points. For B > 0 the first arch attains this
infimum at every X ≥ 0. At X = 0 use the entire arch ending
at t = 2π. If it could be beaten, use an intermediate angle
between the alleged arrival phase and π in the comparison
of Problem 5(d), avoiding cotangent at the cusp.

For B > 0 set r = B/π. At angle θ = π/2 the expression
2rθ − X cot θ − B is zero at every depth X. Thus the same
comparison gives the lower bound π√(r/g) on the entire line.
The half-arch t = π reaches (2r,B) in exactly this time.
When B = 0, the line contains the starting point, whose
distance is zero. The straight vertical segment gives a
finite time for every positive drop on that line.

PDF 113:23–24. Supplied solution of §10.6.4 Problem 6(b).
Let X decrease to zero while the horizontal distance B stays
positive. The increasing ratio (t − sin t)/(1 − cos t) = B/X
forces the endpoint parameter t to approach 2π. Put
k(t) = √(B/((t − sin t)g)). By (10.92) and the time computation
in part (a), the distance is t k(t) and the free-fall time for
the same drop is 2 sin(t/2) k(t). Since k′(2π) = 0, these two
functions have opposite nonzero derivatives at 2π. Dividing
their secant slopes proves that the time saved from the
full-arch value √(2πB/g) is asymptotic to √(2X/g).

When B = 0, fall straight down by x(t) = Xt² for 0 ≤ t ≤ 1.
The time element is constant, giving √(2X/g). For the opposite
bound choose the supporting line of part (a) through (X,0)
with radius X cot θ/(2θ). Projection and the comparison at θ
give the lower bound √((2X/g) cos θ/(sin θ/θ)), which tends
to the free-fall time as θ decreases to zero.

PDF 113:25. Supplied solution of §10.6.4 Problem 6(c).
Use one vertical coordinate and two Euclidean horizontal
coordinates. As in part (a) orient the descent from the higher
end. Write X for the absolute difference of levels and B for
the horizontal separation. Then symmetry is immediate. Parts
(a) and (b) give positivity away from the diagonal.

For every 0 < θ < π the comparison of part (a) gives
2θ(B + X cot θ) ≤ gd². Indeed, if B + X cot θ > 0, take
2rθ = B + X cot θ and use the lower time bound 2θ√(r/g).
These inequalities determine gd² as their least upper bound.
For X,B > 0 choose θ equal to half the parameter of arrival
in (10.92). For B = 0 take θ ↓ 0 as in part (b). For X = 0
take θ ↑ π and use the full arch.

For two legs with positive times s,t let α = θs/(s+t),
β = θt/(s+t). If X,Y,Z are the vertical distances along the
two legs and the direct route respectively, then
Z cot θ ≤ X cot α + Y cot β. To see this, multiply the three
nonnegative differences X + Z − Y, Y + Z − X, X + Y − Z by
cot α − cot θ, cot β − cot θ, cot α + cot β respectively
and add. All three multipliers are positive by the sine
addition and subtraction formulas. This proves the estimate
even when the middle point is above or below both ends.
Add the horizontal triangle inequality, multiply by 2θ and
use the two support bounds at α, β. The result is at most
gs(s+t) + gt(s+t) = g(s+t)². Sharpness now gives d ≤ s+t.

PDF 113:37–114:30. Step 1° of the general implicit function
theorem. Write W as a product of open balls. The equation
and its derivative use ambient representatives, as in (10.50)
and (10.51). At each point of W the derivative satisfies
Definition 2 of §10.3 with precisely the admissible increments
of (10.31). Since W is open, continuity at its center depends
only on W. Hypothesis 3 concerns the full derivative at every
point and its continuity at the center. Restricting to (0,k)
gives the second partial operator in hypothesis 4. As required
by footnote 5 on printed p. 97, its inverse is continuous.

For translation by q, send the center p to p − q and replace
F(h) by F(q + h). The same remainder works because the two
sets of admissible increments coincide. Pull both neighborhoods
back by addition and replace f(x) by f(q₁ + x) − q₂. This
preserves the graph equivalence, the center value and continuity.
The inverse translation gives the converse. The reduction holds
for real or complex normed spaces. Completeness of Y is reserved
for the closed ball in the fixed-point argument.

PDF 114:31–49. Formula (10.93) uses the inverse at the
origin supplied by hypothesis 4 and footnote 5. The isolated
letter S after x ∈ on line 34 is read as X, the space specified
in the theorem and in the explicit description of the first
ball on lines 46–49. The output is in Y. No assertion that the
ball maps into itself is used here.

As in §10.3 Proposition 3, restrict (10.31) to (0,k). Its norm
is ‖k‖, so the restricted remainder is still little-o. The
resulting partial derivative is a continuous linear map Y → Z.
The two inverse identities of §10.3 Example 6 imply that the
equation F′ᵧ(0,0)(y − gₓ(y)) = F(x,y) specifies exactly one
family on the two open balls.

PDF 114:50–61. Formula (10.94) uses the fixed-point definition
of §9.7 for the ambient expression gₓ, at arguments inside
the specified balls. The identity in (10.93) recovers F(x,y)
from the correction y − gₓ(y). Conversely the continuous
linear inverse takes zero to zero. If V is contained in the
second ball and gₓ maps V into V, equality of elements of V
is equality of their values, so the same equivalence holds
for the self-map of V. No existence of such V is assumed in
the pointwise equivalence.

PDF 115:3–14. Step 3° announces the contraction estimate
on lines 3–7. Formula (10.95) supplies its differential
calculation. Fix x in the first ball and use the derivative
of the slice established with (10.93). Apply the chain rule
in §10.3 Example 3 to the composition with the constant
inverse A⁻¹, where A = F′ᵧ(0,0). Subtracting this map from
the identity negates the little-o remainder of (10.31).
The resulting derivative I − A⁻¹ F′ᵧ(x,y) equals
A⁻¹(A − F′ᵧ(x,y)) by the left inverse identity. The
uniform norm and distance estimates are separate steps.

PDF 115:15–24. The scan has ≤ in the composition estimate
and < before 1/2. The restriction argument of (10.54) on
the binary product gives ‖Aᵧ − Bᵧ‖ ≤ ‖A − B‖ by testing
on (0,k). Hypothesis 3 therefore gives continuity of the
second partial derivative at the center. Multiply the norm
of its difference from the center value by the finite norm
of the fixed inverse. The resulting scalar function vanishes
at the origin. Choose γ below both original radii and inside
the neighborhood where the product is less than 1/2. Apply
the norm estimate of §10.2 to the composition in (10.95).

PDF 115:25–32. The scan gives ≤ before the supremum and <
before half the distance. The strict sign fails at coincident
endpoints. In the finite increment theorem the open segment
is parametrized by 0 < t < 1, which also allows a constant
path. The entire segment lies in the smaller ball by the
triangle inequality. On taking a supremum a pointwise
strict bound can become an equality. Use the continuity
argument of (10.96) with tolerance 1/4 to leave room below
1/2. The supremum is then finite and at most 1/4. Multiplying
by the distance yields the weak bound for every pair and
the strict bound for distinct endpoints.

PDF 115:33–49. Lines 33–42 introduce the closed ball to be
preserved by the iteration. Formula (10.98) gives the first
step for any 0 < ε < γ. At y = 0 the minus sign in (10.93)
disappears on taking norms. The scan gives ≤ for the operator
bound and < for the final comparison. Apply (10.28) to the
continuous inverse and F(x,0). By hypotheses 1 and 2 the
product of the inverse norm and ‖F‖ vanishes at the center
and is continuous there. Restrict its ε/2 neighborhood to
points (x,0) and choose δ strictly below γ. No division by
the inverse norm is needed.

PDF 115:33–42, 50–55. Line 50 includes the sphere. Line 52
prints a strict inequality after the two halves. At y = ε on
the real line their sum is ε. The triangle inequality gives
the first comparison. The weak contraction estimate of (10.97)
and strict estimate at the center of (10.98) give the strict
middle comparison, even when y = 0. The last comparison
may therefore be weak. Keep the same γ for every ε and choose
δ from (10.98). The image of the closed ε-ball lies in the open
ε-ball as displayed in (10.99), which also gives the closed-ball
invariance announced on lines 33–42.

PDF 116:3–11. The iteration is a self-map of the closed
ε-ball. As a closed subspace of Y this ball is complete and
it contains zero. The estimate of (10.97) gives coefficient
1/2 in (9.20) for the restricted map. Apply the nonempty form
of the contraction principle in §9.7, using the same iteration
and limit argument as in that section. Its continuity step
uses the metric criterion of §9.6 directly. The fixed point
lies in the open ε-ball by (10.99). Uniqueness holds throughout
the closed ball, so in particular it holds in the open ball V.

PDF 113:37–116:24. The theorem uses completeness only in Y.
After translation, fix 0 < ε < γ and take the corresponding δ.
For every parameter in the open δ-ball choose the unique fixed
point in the open ε-ball supplied by step 5. Formula (10.94)
gives the equivalence in 2′ and the vanishing hypothesis gives
3′. Both balls are contained in the original rectangle, giving
1′. For 4′ compare this fixed choice with the construction for
the smaller of ε and a given tolerance. Restrict the parameter
to the intersection of the two parameter balls. The new fixed
point belongs to the original ball, so uniqueness identifies
it with the original value there. This proves continuity at
the origin without changing the selected function. Translating
back restores all four conclusions at the original base point.

PDF 116:25–46. Extension 1 assumes continuity of F and F′ᵧ
on a neighborhood. The brief argument on lines 39–41 needs
care because hypothesis 3 includes continuity of the total
derivative at the original point. Its continuity at other
points is unnecessary. In the construction of (10.93)–(10.99)
the total expansion is used throughout the rectangle, while
(10.96) uses continuity only of the second partial derivative
at the center. The structure `ImplicitIterationData` records
these facts. The original hypotheses imply them by restriction
to the second axis.

For a nearby graph point the inverse exists by §10.3 Example 6
and Proposition 2. Translate to that point and restrict the
expansion and its remainder to a smaller rectangle inside W.
Repeat the same construction with the stated continuity of
F and F′ᵧ. The translated solution is continuous at the new
center. Its values stay in the original target neighborhood
for parameters sufficiently close to that center. Property 2′
then gives equality with the original function near the new
center. This establishes the extension as stated.

PDF 116:47–117:35. Under hypothesis 3 the restriction of the
total expansion to the first axis supplies F′ₓ throughout the
rectangle. The norm of a difference of these restrictions is
bounded by the norm of the difference of the total derivatives.
This proves the stated extra condition on F′ₓ at the base point.

Use the translated increments h and k = f(x₀ + h) − f(x₀).
On the zero graph the increment of F is zero. Applying the
inverse of F′ᵧ gives k − Lh as the negative image of the total
remainder, where L is (10.100). Its sign disappears on taking
norms. The factor η is the ratio of the remainder norm to
the product norm of (h,k). The maximum norm is at most
‖h‖ + ‖k‖. By continuity of f, η tends to zero along the
graph. Write a = ‖L‖ and b = ‖(F′ᵧ)⁻¹‖. The triangle inequality
gives ‖k‖ ≤ ‖k − Lh‖ + a‖h‖. Eventually bη < 1, so moving the
error term to the left and dividing by 1 − bη gives the factor
(a + 1)bη/(1 − bη). Its limit is zero, proving the required
little-o estimate in Definition 2 of §10.3.

PDF 117:36–118:18. On the original rectangle differentiability
implies continuity of F. Extension 1 gives continuity of the
implicit function near the base parameter. Choose a smaller
open ball whose graph lies where both partial derivatives are
continuous and the second partial is invertible. The calculation
of (10.100) applies pointwise on this ball. The graph map
is continuous there, so both partials vary continuously along
it. Inversion is continuous at each second partial by §10.3
Example 6 and continuity of the operator product follows from
its continuous bilinearity. The minus sign can be taken outside
the composition. This yields a continuous field of operators.
By uniqueness it represents (10.51), and the norm identity
of §10.2 preserves operator distances. The result is continuous
differentiability in Definition 1 of §10.4.

PDF 118:19–36. At order zero, continuity of F alone does not
supply the extra hypothesis of Extension 1 on the second partial.
For this base case compare the two fixed points as in §9.7.
On one ball the translated fixed points lie in the range of the
uniform estimate (10.97). Evaluating the map for parameter t at
the old value f(x) bounds half the distance between f(t) and f(x)
by ‖B F(t,f(x))‖, with B the inverse at the original center. The
bound tends to zero. This proves continuity throughout the ball.

Shrink the ball so that the second partial remains invertible
along the graph. Use the recursive form of the classes in §10.5.
The operator derivative is the linear term in (10.31), with the
same norm in both representations. For order n + 1 the graph
has order n by induction. The total derivative of F has order n
and composition with the two coordinate inclusions gives the two
partials. Along the graph, inversion preserves order n by §10.6.4
Problem 2(d). Operator composition and negation preserve it too.
Thus (10.101) gives a derivative of order n. At n = 0 this is
the continuous derivative argument of Extension 3.

PDF 118:37–56. Hold h₁ fixed and differentiate f′(x)h₁ in
direction h₂ as on the page. For the derivative H of the total
derivative field, H(u)(v) varies the base point in direction u
and applies the resulting operator to v. Write B = (F′ᵧ)⁻¹ and
v = B F′ₓ h₁. Apply the product rule to (10.101) and use §10.3
Example 6 to differentiate the inverse. Before expanding in
coordinates one obtains B H(h₂,f′h₂)(0,v) − B H(h₂,f′h₂)(h₁,0).
Splitting the outer argument gives the four partial terms.

The scan on lines 46–47 uses F″ᵧᵧ in the variation of F′ₓ.
The final display restores the mixed subscript, but the two
terms run together without the minus sign. In the scalar test
F(x,y) = (1+x)(y−x), the first differential identity holds
for every −1 < x < 1. With unit directions at zero, the first
term is −1 and the corrected second term before subtraction
is −1. The product is 1. Using the pure y partial gives
−1 − (−2) = 1 too. The correct difference is zero.

PDF 119:3–9. The compact display restores subtraction and
repeats the pure y partial in the second term. Write H for the
derivative of the total derivative and L for the derivative
of the implicit function. Restricting the inner argument of H
to the first or second axis gives the variation of F′ₓ or F′ᵧ.
The outer argument then splits into (h₂,0) and (0,Lh₂).
In the subtracted term, `flip` holds h₁ fixed as the argument
of F′ₓ before varying the base point. This gives the mixed
partial F″ₓᵧ. Use linearity of the inverse to factor it out
of the two terms. For the scalar example on the preceding
page this factorization leaves the incorrect value 1 and the
correct value 0 unchanged.

PDF 119:10–21. The opening observation about the size of
higher derivatives motivates the specialization to Euclidean
spaces. For each index in Fin n, `implicitComponent` retains
both inputs in ℝᵐ × ℝⁿ and selects one coordinate of F.
Extensionality recovers the vector equation. The Euclidean
output space has the topology of the finite product, so
continuity can be tested on the same scalar functions.
Line 21 contains the final equation of (10.103), following
the beginning of the next sentence in the extracted order.

PDF 119:19–48. The two partial derivatives are the
differentials at x and y of the slices defined by fixing
the other variable, as in §10.3 Definitions 3 and 4.
No total differential of F is assumed. In the standard
orthonormal bases the jth column is the image of the jth
unit vector. Move along that vector with speed one, apply
the differential of the slice and project onto coordinate i.
The chain rule gives the derivative of the scalar component
at parameter zero and identifies it with entry (i,j).

PDF 119:49–50. Use the operator norm and represent the
matrix by the finite product of its rows, each itself a
finite product. Passing from an operator to its entries
in the standard bases is a linear isomorphism. Both spaces
have finite dimension, so the isomorphism and its inverse
are continuous by §10.2 Problem 1(a). The pointwise test
then follows from the product topology. It applies separately
to each of the two matrix shapes in the preceding display
and works also for a domain given the subspace topology.

PDF 119:51–54. The dependent variable and the target
have the same dimension. For B = F′ᵧ(x₀,y₀) use the
standard coordinates of the preceding display. A left
inverse C gives det(C) det(B) = 1. In the reverse direction
a nonzero determinant gives a linear equivalence, whose
inverse is continuous by §10.2 Problem 1(a). Both inverse
identities then hold in the sense of §10.3 Example 6.

PDF 119:55–120:44. The coordinate statement assumes existence
of the scalar partials in y throughout a neighborhood, with
continuity only at the base point. An array J of their values
defines a linear map B by its entries in the standard basis.
This gives a continuous operator field at the base point by
the entrywise criterion. The determinant condition supplies
the continuous inverse C of B(x₀,y₀). No total differential
of F on a neighborhood is assumed.

The supplied proof follows (10.93)–(10.99) at the original
center. For gₓ(y) = y − C F(x,y), the derivative in direction
eⱼ is eⱼ − C B(x,y)eⱼ, zero at the center. Bound each such
derivative by 1/(2(n+1)) on one common ball of radius R.
Use the coordinate increments of §10.4 and the one-variable
mean value estimate along each segment, since the hypotheses
give only these directional derivatives. For endpoints in
the closed ball of radius r = R/(2n+2), every intermediate
point lies within (2n+1)r of y₀. Summing over n segments
gives contraction factor at most 1/2. Apply §9.7 to the
invariant closed ball and repeat with smaller radii. Uniqueness
identifies the solutions and gives continuity at x₀.

In (10.104) the independent variables are exactly the m
coordinates of x. On the printed page, clause 3′ lists all
m+n coordinates instead. The dimension obstruction is explicit
for n positive. The corrected theorem gives both continuity
of f at x₀ and continuity of (x,y) ↦ f(x) at the printed pair.

PDF 120:45–48. Keep the function from (10.104) and its
graph on the given neighborhoods. As in the proposition on
printed page 101, the conclusion holds on a sufficiently
small neighborhood within the original domain.

For k = 0 the continuity of F throughout the open set and
the coordinate contraction estimate suffice. Compare the
fixed points at t and x. Half the distance between f(t) and
f(x) is bounded by the norm of C F(t,f(x)), where C is the
fixed inverse at the base point. This norm tends to zero.
For positive k the total derivative exists and is continuous.
Restrict it to the second axis. Uniqueness of the scalar
derivatives identifies its matrix at the base point with J,
hence the determinant test supplies invertibility. Inscribe
an open rectangle in the domain, restrict the graph using
continuity at x₀ and apply the general proposition.

PDF 120:49–121:8. The left side is computed at x, the
two factors on the right at (x,f(x)). Each matrix entry
is the derivative on a standard coordinate line. Use the
linear term of (10.101), identify the matrix of the inverse
by its left inverse identity and preserve the order of the
factors in passing from composition to multiplication.

The pointwise calculation `implicitJacobianAt` requires
only a local zero graph, continuity of f at x, a differential
of F at (x,f(x)) and an invertible second partial there.
For the neighborhood assertion, (10.101) concerns positive
differentiability order. Apply the preceding smoothness
result in every order k+1 and use openness of the invertible
operators along the graph. Continuity alone in order zero
would give no first derivative to represent.

PDF 121:9–29. Continue with the Euclidean coordinates
of (10.103). With n = 1 the sole output coordinate is a
real number. The second partial is a one-entry matrix,
and its determinant is exactly its entry. Verify the
inverse by multiplication and use the pointwise form of
the preceding Jacobian identity. Each derivative in the
row is the ordinary derivative on a coordinate line at
parameter zero. The row on the left is evaluated at x,
and the scalar and row on the right at (x,f(x)).

PDF 121:30–37. The one-dimensional dependent space and
target are both ℝ. Keep the parameter space general, which
includes every ℝᵐ in (10.105). For the second partial B
write b = B(1). Injectivity gives b ≠ 0 and the right inverse
identity gives B⁻¹(t) = t/b. Hold h₁ fixed in the first
partial and vary both partials along (h₂,f′h₂). The first
variation is applied to h₁ and multiplied by b. The second
variation is a scalar operator and is read at 1. Substituting
both divisions in the corrected (10.102) and putting them over
the denominator b² gives the printed minus sign and order of
terms. No exchange of mixed partials is needed.

PDF 121:38–62. Work with a continuous local zero branch,
a differential of F near the point, a derivative of that
differential at the point and a nonzero y partial there.
The latter remains invertible locally by continuity of the
derivative at the point. These local hypotheses suffice for
the calculation under the preceding smoothness assumption.

The partials are ordinary derivatives of the two real slices.
To vary one of them, evaluate F′ on its fixed unit axis and
differentiate that evaluation along the other indicated axis.
The first formula is the single coefficient of (10.105)
obtained from the operator formula at 1. The second evaluates
(10.106) at h₁ = h₂ = 1. Linearity brings out the factor f′(x)
from the vertical direction (0,f′(x)).

PDF 121:64–69. In the supplied proof g denotes the
second branch and W its own parameter neighborhood.
The graph conclusion of the theorem is used on U × V.
Continuity of g within W at x₀ suffices because W is
a neighborhood of x₀. On U ∩ W ∩ g⁻¹(V), the zero
equation forces g(x) = f(x). No global range constraint
on g is necessary.

PDF 121:70–71. The supplied example has two roots in
a rectangle of radii 2 about the origin. The second partial
there is the identity. Apply the general implicit function
theorem and use the root zero in its graph neighborhood to
identify the selected branch. Every common parameter
neighborhood contains a positive point where the other
branch takes value one. Part (a) now rules out continuity
of the competing solution at zero.

PDF 121:72–77. The problem refers to the theorem and
its extensions. Thus we work at a zero of F with invertible
second partial, expressed on the complex line as nonvanishing
of the derivative in y. The C¹ assumption is over ℂ as in
§10.4. In the supplied proof the second partial acts by
multiplication by its value on one. Multiplication by the
reciprocal gives a continuous complex linear inverse.
Inscribe a rectangle in the open domain. Apply the theorem
over ℂ and then Extension 3 on the resulting graph, since
both partials depend continuously on the point. Evaluating
(10.101) on one gives the complex derivative throughout
the smaller open ball.

PDF 121:78–79. Hypothesis 3 on printed page 97 mentions
the total differential. On an arbitrary topological parameter
space this expression has no literal meaning. The exercise
asks which structures are used in the proof. Keep precisely
the derivative of each slice in y, continuous as an operator
field at the base point. The lemma
`implicitGraphByRestrictingToSlices` checks this formulation
against all the original hypotheses and conclusions.

In the supplied proof no parameter translation is needed.
With C the inverse of the second partial at the center, the
derivative of y ↦ y − C F(x,y) in y vanishes at the center.
A product neighborhood bounds its norm by 1/2. Apply the
mean value estimate on a ball in the dependent space.
For each smaller radius, continuity of F at the center
gives a parameter neighborhood where the center moves by
less than half that radius. Apply §9.7 on the invariant
closed ball and use uniqueness to compare the fixed points
for different radii. No metric or countability condition
on the parameter space enters the continuity argument.

PDF 122:3–6. The source asks whether (10.102) is symmetric.
For a literal evaluation take all three spaces equal to ℝ².
Solve F(x,y) = (y₁ + x₁y₂, y₂ − x₂) = 0 by substitution,
giving f(x) = (−x₁x₂,x₂). Both maps are smooth. At zero
the second partial operator F′ᵧ is the identity, both pure
second partials vanish and the printed expression reduces
to (−h₂₁h₁₂,0), where hᵢⱼ denotes coordinate j of direction i.
Evaluating on the two axes in opposite orders disproves
symmetry. The example computes the derivatives of the
equation itself.

For the intended reading, use the mixed partial as in
`formula_10_102_corrected`. Its value is the actual second
differential. The supplied proof transports the derivative
field to the operator subspace of §10.5 and applies the
symmetry theorem there. It requires differentiability of
the derivative at the given point, with no continuity of
the second derivative on a neighborhood.

PDF 122:7–9. The source requests matrix forms of (10.101)
and (10.102). Use the standard bases of (10.103) and the
mixed partial from `formula_10_102_corrected`. For unequal
dimensions the printed pure y term cannot even be added to
the variation of the first partial. Interpreting both maps
as real-valued would require the inverse of a row of length
two in the second example. The dimension obstruction
`exercise_10_7_3_b_obstruction` rules this out.

The supplied solution uses one real equation per dependent
coordinate as in (10.103). Write A and C for the matrices
of F′ₓ and F′ᵧ. The Jacobian is J = −C⁻¹A. Let ΔA and ΔC
denote the matrices of the variations of these partials in
direction (h₂,Jh₂). For fixed h₂ the second differential
has matrix C⁻¹(ΔC C⁻¹A − ΔA). Its column k gives the value
at h₁ = eₖ. For h₂ = eⱼ, take output coordinate i to obtain
entry (j,k) of the Hessian of component i.

For F(x¹,x²,y) the Jacobian is a row and there is one
2 by 2 Hessian. For F(x,y¹,y²) with two equations the
Jacobian is a column and there are two 1 by 1 Hessians.
If the second expression instead denotes one equation
solved for x with y¹,y² independent, exchanging the variable
names gives the first case again.

PDF 122:10–12. The source takes A(t) in the operator
space on ℝⁿ. Use the standard Euclidean basis to state
nonsingularity as a determinant condition. Matrix products
act by composition, and the numeral 2 in the operator
ring is twice the identity. The formula holds at every
point of the open parameter domain.

For the supplied proof write B(t) = A(t)⁻¹. Apply §10.3
Example 6 to A′(t) to get B′ = −BA′B throughout the
domain. In differentiating this product, the two outside
factors each contribute BA′BA′B. The middle factor
contributes −BA″B. Collecting the first two contributions
uses associativity without interchanging factors.

PDF 122:13–15. Retain all the hypotheses of Extension 1.
The exercise calls for an alternative proof from §9.7.
For the supplied argument keep C = F′ᵧ(x₀,y₀)⁻¹ fixed.
The uniform contraction estimate for gₓ(y) = y − C F(x,y)
uses continuity of F′ᵧ only at the center. Choose a common
closed ball in y inside the neighborhood of continuity of F.
Restrict x so the given graph stays in that ball and the
center moves by less than half its radius. The contraction
factor 1/2 then makes the ball invariant.

For every y in this complete ball, gₓ(y) depends continuously
on x. Apply the stability proposition of §9.7 to the
restrictions of the maps and the given fixed points. This
gives continuity on the parameter set, hence continuity
at every point of its interior, a neighborhood of x₀.

PDF 122:16–21. For positive n the supplied solution
uses the equation F(t,x) = x − φ(t,x). The fixed point
exists uniquely at each t by §9.7. The derivative in x
of φ has norm bounded by the contraction factor for this
particular t. Thus (10.35) inverts the second partial
of F. Apply the theorem and smoothness proposition of
§10.7 to obtain a C⁽ⁿ⁾ branch near each parameter.
Uniqueness identifies every branch with the chosen fixed
points. Neither a common contraction factor nor completeness
of the parameter space is required.

The source gives no lower bound for n. The order-zero
reading of the class defined on printed page 85 requires
care. The following supplied counterexample uses the
complete space C([0,1],ℝ) with its maximum norm. For
t ≠ 0 put d = min(1/2,|t|) and let uₜ rise linearly
from −1 at 0 to 1 at d and then remain 1. Set

Aₜ(x) = ((1 − d)(x(d) − x(0))/2 + d) uₜ.

Take A₀ to be the zero map. Each nonzero parameter has
contraction factor 1 − d. Joint continuity at t = 0 follows
from the bound ‖uₜ‖ ≤ 1 and continuity of evaluation as
the sampling point d tends to zero. The fixed points
are uₜ for t ≠ 0 and zero at t = 0, so evaluation at the
left endpoint detects a jump. The Lean definition uses
total division at zero in the ramp, where its multiplier
vanishes. Under the additional uniform contraction
hypothesis the order-zero assertion follows directly
from §9.7 as shown in `exercise_10_7_4_b_zero_corrected`.

PDF 122:22–35. Read the prime in hypothesis 2 and the
inverse exponent in the conclusion from the page image.
Use x₀ = g(y₀). The supplied solution takes F(x,y) = g(y) − x,
whose partial derivatives are −I and g′(y). Apply §10.7 on
a rectangle with y ball in G. The implicit derivative at x₀
then reduces to (g′(y₀))⁻¹ by (10.100).

For continuity throughout a smaller x ball use the fixed
point comparison from the order-zero step of the smoothness
proposition. This avoids requiring continuity of g′ on a
whole neighborhood, which Extension 1 would require in this
application. Shrink the ball to U so that f maps it into
the interior of the original y neighborhood B. Take
V = int(B) ∩ g⁻¹(U). Openness follows from continuity of g.
Graph uniqueness gives both inverse identities, proving
that g maps V bijectively onto U.

PDF 122:36–38. The sets V and U refer to the neighborhoods
whose existence is asserted in part (a). For the supplied
solution make that choice inside a ball where g′ stays
invertible. Such a ball exists by continuity at y₀ and the
openness result in §10.3. The same neighborhoods work for
every finite order. The range restrictions in C⁽ⁿ⁾(V,U)
and C⁽ⁿ⁾(U,V) are given by the bijection and its inverse.

Continuity of f from part (a) settles order zero. For a
positive order, fix any x in U and use F(t,y) = g(y) − t
near (x,f(x)). Its second partial there is g′(f(x)). On
a rectangle around this graph point F has the given order,
and the inverse identities give the local graph equation.
Apply the smoothness proposition of §10.7. These local
conclusions cover U.

PDF 122:39–41. The displayed sign on printed page 105
is >. The supplied counterexample acts on Euclidean
one-space by arctangent in its sole coordinate. Its
inverse derivative is multiplication by 1 + x², yet
π/2 is omitted. The original record remains open.

For the separately proved correction take a uniform
upper bound C > 0 for ‖(f′(x))⁻¹‖. Continuous
differentiability suffices. Part (a) gives local inverses
and their derivatives. On a sufficiently small image ball
the mean value estimate of §10.4 bounds the displacement
of an inverse by C times the displacement in the image.

The supplied proof continues these local inverses over
straight segments. Starting at x and taking a short image
increment h, choose y with f(y) = f(x) + h and
‖y − x‖ ≤ C‖h‖. Near (x,0) the local inverse supplies
such a y. The distance condition places every candidate
in its injectivity neighborhood. Thus the choice is
continuous there. Compactness gives one allowed step
size for all x in the closed ball of radius CR about 0.

For ‖z‖ ≤ R use N steps of size z/N starting at 0 in
the source. After k steps the distance traveled is at
most kCR/N, so one N works for the whole target ball.
The endpoints form a continuous map g with g(0) = 0
and f(g(z)) = f(0) + z. Taking all R proves surjectivity.
For injectivity take a closed source ball centered at 0
containing both points in question and take R large enough
to contain its translated image. There g(f(x) − f(0))
and x agree at 0 and have equal images under f. Their
coincidence set is closed by continuity and open by local
injectivity, hence the whole ball by connectedness.

PDF 122:42–45. Put B = (g′(y₀))⁻¹ and choose a positive
M ≥ ‖B‖. Fix 0 < q < 1. The supplied estimate uses
a closed ball of radius R about y₀ inside G where
‖I − B g′(y)‖ ≤ q. Continuity of the derivative at
the center gives this condition for all sufficiently
small R. The proof also accepts any specified ball
on which the bound has already been verified.

As in the corrected part (c), bound the displacement of
the inverse by a constant times the image displacement.
To obtain the constant directly from the data in part (a),
apply the mean value estimate to y ↦ y − B(g(y) − x).
This iteration contracts by q and moves the center by
at most M‖x − x₀‖. If this is less than (1 − q)R the
closed ball maps into the open ball, giving one fixed
point. Comparing the fixed points at two parameters gives
the inverse Lipschitz constant M/(1 − q). Dividing R by
that constant gives the guaranteed radius (1 − q)R/M.
Restricting the source to the preimage of this open ball
inside the original ball yields both inverse identities.
The inverse agrees near x₀ with that in part (a), so its
differential there is B.

PDF 122:46–50. The notation ℒ on printed page 57
requires continuity. The supplied algebraic proof
defines L(Ax) = Bx on the range. Two choices of x
differ by an element of ker A and therefore of ker B.
Linearity follows by taking sums and scalar multiples
of representatives. Extend the functional linearly
from the range to Y. If Y is finite dimensional,
§10.2 Problem 1(a) gives continuity. The additional
lemma `factorThroughSplitSurjection` handles a continuous
linear right inverse S in arbitrary dimension by writing
x − S(Ax) ∈ ker A.

For the literal reading let X = Y = C([0,1],ℝ) with
the maximum norm. Put (Ax)(t) = t x(t) and Bx = x(0).
A function in ker A vanishes at each positive t and by
continuity also at zero. The coordinate function t ↦ t
belongs to ker B and lies outside ker A. For ε > 0 the
test function x(t) = ε/(ε+t) satisfies Bx = 1 and
‖Ax‖ ≤ ε. A continuous linear factor L would imply
1 ≤ ‖L‖ ε. Taking ε = 1/(‖L‖ + 1) is a contradiction.

PDF 123:3–10. The capital X₀ in the line about tangency
denotes the same point x₀ as in the hypothesis and the
conclusion. The set S is the level g = y₀. Use a local
extremum relative to S and a two-sided arc in S through
x₀ with velocity h at zero. For a tangent vector described
in local parameters, `surfaceTangentOfParameter` obtains
the arc by mapping a straight line under the parametrization.

In the supplied proof the composition of f with the arc
has a local extremum at zero, so §10.6 gives a zero
differential. The composition of g with the arc is locally
constant. The chain rule gives f′(x₀)h = 0 and g′(x₀)h = 0.
The argument needs only differentiability at x₀ and does
not assume that every kernel vector is a tangent vector.

PDF 123:11–15. The displayed formula uses a continuous
linear functional by the convention on printed page 57.
The assertion needs more than smoothness of the set S.
In the plane take g(s,t) = s² and f(s,t) = s + t². The
zero set is the image of the smooth parametrization
t ↦ (0,t) with smooth inverse given by projection.
The restriction of f is minimized at zero. At that
point g′ vanishes and f′ is the first projection.

A distinct continuity issue appears in infinite dimensions.
The lemma `linearLevelWithoutContinuousMultiplier` takes
the two continuous linear maps from the obstruction in
part (a). Every kernel vector is realized by a straight
line inside the level. The objective vanishes there, yet
the continuous factor required by the formula does not exist.

For the supplied regular-level proof let Y be complete
and suppose S is a continuous linear right inverse of
g′(x₀). Write the unknown correction as S u and solve

g(x₀ + z + S u) − y₀ = 0

near (z,u) = (0,0). The partial in u is the identity.
The implicit function theorem and (10.100) give u(0) = 0
and u′(0)h = 0 whenever g′(x₀)h = 0. The corrected
displacement therefore realizes h as a tangent velocity.
Part (b) gives f′(x₀)h = 0. The argument of part (a)
applied to x − S g′(x₀)x gives the multiplier f′(x₀)S.

PDF 123:16–17. Use the classical regular defining
equations gᵢ(x) = y₀ᵢ of the surface. Full row rank
at the point means that g′(x₀) maps onto ℝᵐ. Choose
a linear right inverse. It is continuous by §10.2
Problem 1(a). This verifies the regularity required
in part (c), including completeness of ℝᵐ.

In the supplied derivation write cᵢ for the value of
the functional from part (c) on the ith coordinate
vector. Expanding the differential in that basis gives
f′(x₀)h = ∑ᵢ cᵢ(g′(x₀)h)ᵢ. Taking h along each standard
axis yields ∂ⱼf = ∑ᵢ cᵢ∂ⱼgᵢ at x₀. Equivalently the
function f(x) − ∑ᵢ cᵢ(gᵢ(x) − y₀ᵢ) has zero differential
there.

PDF 123:18–20. In the supplied proof, index the
coefficients of the monic polynomial by ascending
powers. Thus entry i multiplies zⁱ and corresponds
to the printed cₙ₋ᵢ. Start with any ordering of n
distinct roots. They exhaust the degree, so no root
is also a zero of the derivative.

Apply §10.7 over ℂ to the polynomial in (c,z). As in
Problem 2(a), the second partial acts by a nonzero
complex scalar. On a smaller ball it stays invertible
along the continuous implicit graph. The induction
in the smoothness proposition now gives every finite
order on that same ball. Intersect the neighborhoods
for all roots and use continuity to keep the finitely
many pairs apart. Counting the roots again gives the
entire list for each nearby coefficient vector.

The smooth labeling is local. For z² − w, continuation
of a square root along w = exp(it), 0 ≤ t ≤ 2π, changes
its sign. Thus there need be no single labeling on the
whole set of coefficients with distinct roots.

## Chapter 11

PDF 124:6–17, printed p. 107. A coordinate interval
stores the lower and upper corners with aⁱ ≤ bⁱ for
each i. This is the usual endpoint convention in the
notation a ≤ x ≤ b. Equal endpoints are permitted.
The field `points` gives the closed set of Definition 1
and `volume` is the real product in Definition 2.
Coordinates use the finite index set of Chapter 10.

In the displayed formula following line 17 the scan
shows |λI| = λⁿ|I|. The supplied proof of part (a)
uses λ ≥ 0 to preserve the order of each pair of
endpoints and factors λ out of each length. This
also applies to λ = 0.

PDF 124:18–24. The OCR places the upper summation
index of the union on line 18. In the supplied proof
use one finite set of cuts containing all coordinates
of all corners. In each axis index a cell by its right
endpoint x. Its length is x minus the preceding cut.
The extra cell ending at the least cut lies outside
every interval apart from a possible endpoint.

The lengths between two cuts telescope to their
difference. Distributing the product over all axes
expresses the volume as a finite sum indexed by cells
whose centers belong to the interval. Every center
in a piece lies in its interior because its coordinates
avoid the cuts. Thus each center in the union occurs
in exactly one piece. The finite index type represents
the list of pieces, retaining repetitions even for
intervals of zero volume.

PDF 124:25–32. The supplied proof uses the common
grid constructed in Lemma 1(b). For a center in I
choose one covering interval containing it. Both
intervals count the same cell volume. All the other
contributions to the covering sum are nonnegative.
Summing over the grid gives the bound.

PDF 125:4–12. A partition specifies the cuts along
each coordinate, including both endpoints. In a
positive-length interval the cuts increase strictly.
For a singleton use just one zero-length piece.
The index of a cell is a tuple of subinterval indices,
one per coordinate. This retains the direct product
required in the text.

For the supplied covering proof choose the last left
endpoint at or below the coordinate of the point.
At a shared endpoint this selects the piece on the
right. The final endpoint still lies in the last piece.
The interior of a cell is the product of the open
coordinate intervals. Different indices on one axis
preclude any common interior point.

PDF 125:13–25. The mesh takes the maximum of the
Euclidean diameters. Use the map from coordinate
tuples into Euclidean space when computing each
diameter. A distinguished point belongs to its cell
and may be on its boundary.

For the supplied construction at a positive bound d,
continuity of the coordinate identification at zero
gives δ > 0 such that differences smaller than δ in
every coordinate have Euclidean norm less than d/2.
On each nontrivial axis use enough equal pieces for
each length to be below δ. A singleton axis already
qualifies. Every cell diameter is at most d/2, so
the mesh is strictly below d. Marking the lower
corner of each cell proves that each base member
is nonempty. The smaller of any two bounds gives
a common refinement of the base members.

PDF 125:26–44 and 126:3–15. A function takes as
argument a point of the original interval. Each tag
lies in its cell and hence in this domain. Real
scalar multiplication by the volume implements the
footnote for real or complex normed vector spaces.
For real values, `realRiemannSum` recovers the
order of the factors printed in Definition 6.

Definition 7 is a relation between a function and
its proposed integral. The limit is unique because
the mesh filter is nontrivial. Unpacking the filter
gives a single positive mesh bound for each positive
tolerance, simultaneously for every partition and
every choice of distinguished points. Completeness
of the value space is unnecessary for this criterion.
The expanded notation with n integral signs denotes
this same limit over a multidimensional interval.

PDF 126:17–34. Definition 8 requires a finite real
limit. Its domain is the class of functions on I.
The boundedness proof uses the factor |Iᵢ₀| in the
display at lines 28–29. Definition 1 allows one side
length to vanish. Footnote 2 on printed page 110
explicitly distinguishes nondegenerate intervals
by strict inequalities in all coordinates.

When a side collapses, every cell also has that side
length zero. Every tagged sum then vanishes. On the
rectangle [0,1] × {0}, put f(t,0) = 1/t for t > 0
and f(0,0) = 0. Its value at (1/(|M| + 1),0) exceeds
any proposed bound M, yet its integral is zero.

For the corrected result take a partition fine enough
that every sum lies within one of the limit. If each
cell had a bound, the largest of the finitely many
bounds would work on I. Choose an unbounded cell.
Nondegeneracy makes its volume V positive. Keeping all
other tags fixed, choose a value whose absolute value
exceeds the old absolute value by more than 2/V. The
two sums differ by more than two, contrary to the
Cauchy estimate obtained from the common limit.

PDF 127:4–8, 10–11 and the reference at 14–16.
The index type in Definition 9 can be empty, finite
or countably infinite. Require summability explicitly
so a divergent series of volumes cannot qualify.
The inequality in the definition is non-strict.

The text refers to §6.1.3(d) for Lemma 2. The
argument there uses part (b) to finish part (a).
Number the given sets injectively starting at zero
and use shares ε/2, ε/4, … for their covers.
The combined family consists of pairs of a set
index and an interval index in its cover. The
nonnegative series can be summed by rows, and
its total is bounded by the geometric series,
even if some numbers were skipped.

PDF 127:9, 14–16. Use n ≥ 1 as in the coordinate
list 1, …, n. Give the first axis length ε/2 and all
others length one. The resulting interval has volume
ε/2 and contains the point at its lower corner. As
in the cited proof, part (b) applies to the union
of these singleton sets. The same argument handles
any countable set of points. A zero-dimensional
extension would fail since an empty product is one.

PDF 127:12, 14–16. The same at most countable
cover works for the subset, with exactly the
same summable family of volumes.

PDF 127:13–16 and footnote 2 at 44–45. The cited
one-dimensional proof reduces an open cover to
a finite one by compactness. Here Definition 9
uses closed intervals. To obtain an open cover,
extend each side beyond both endpoints by a
small positive amount. Continuity of the product
of the side lengths allows the increase in volume
to be as small as desired.

If I had measure zero, choose a cover of total
volume at most |I|/3. Use a geometric series of
sum |I|/3 to control the increases. The interiors
now admit a finite subcover. The corresponding
enlarged boxes cover I, yet their total volume is
at most 2|I|/3. Lemma 1(c) gives the contradiction
since every side of I has positive length.

PDF 127:17–18. A point belongs to the image of
the coordinatewise inclusion of ℚⁿ in ℝⁿ exactly
when each coordinate has a rational representative.
The image is countable, so Lemma 2 applies to the
union of its singletons in positive dimension.

PDF 127:19–39. The last coordinate of a graph
point is the function value. The domain dimension
in Lean is n and the graph lies in dimension n + 1.
Uniform continuity on the compact interval is the
fact from §9.6. The proof uses its metric form in
Mathlib to keep the imports within this volume and
Mathlib.

Choose the mesh bound with variation ε/2. Euclidean
diameter controls the coordinate product distance.
Every value over a cell lies between its tagged
value minus ε and that value plus ε. The volume
of the resulting box is 2ε times its base volume,
so Lemma 1(b) makes the total 2ε|I|. For a requested
bound η use ε = η/(2(|I| + 1)), also valid if the
base has zero volume.

PDF 127:40–43. For a function on all of ℝⁿ the
countable union in Lemma 2(b) allows an exhaustion
by cubes. For a subset M, the intersection with
a cube need not be a coordinate interval, and a
continuous function there need not be uniformly
continuous. The following argument supplies this
step in the comparison with Example 2.

Within one cube I keep a cell when all function
values on its intersection with M lie within ε of
one height. Subdivide every other cell at stage m
by a partition of mesh below 1/(m + 1). The
kept volume plus the volume still to subdivide
equals |I| by Lemma 1(b). The sum of all kept
volumes is consequently at most |I|. For each
point x in M ∩ I, continuity gives a radius inside
which f(x) itself works as the height. Hence x
belongs to some kept cell by the time the mesh
falls below that radius.

The boxes of Example 2 over the kept cells give
a countable graph cover of total volume at most
2ε|I|. Apply Lemma 2(b) to the graph pieces over
the cubes [−m,m]ⁿ. No regularity of M is needed.

PDF 128:3–9, 13–20 and 48–49. For dilation about
the center by a factor t > 1, move both endpoints
of each side outward by (t − 1) times half the side
length. The new volume is tⁿ times the old one by
Lemma 1(a). If all side lengths are positive, every
point of the original box lies in the new interior.

The printed proof overlooks intervals with a side
of length zero. On the line the single interval
[0,0] covers the origin, and every dilation about
its center leaves its interior empty. The supplied
repair takes a cover of total volume at most
ε/(3tⁿ), fixes the same dilation factor for every
nondegenerate box and uses the enlargement from
Lemma 2(d) for flat boxes. A geometric series
allows at most ε/3 in extra volume. The resulting
interiors cover the set, with total volume strictly
less than ε. The equivalence itself keeps the
non-strict inequality of Definition 9.

PDF 128:10–12 and 21–26. Apply compactness to the
interiors of the boxes obtained in part (a). The
volumes are nonnegative, so passing to the selected
finite index set preserves the strict upper bound
on the sum. The chosen interiors still cover the
set. Keeping the corresponding closed intervals
gives the stated criterion. Conversely the sum
of a finite family is also its countable sum.

PDF 128:27–42. The oscillation on a set is the
extended diameter used in Volume I §3.2, so an
unbounded set of differences is allowed. The
limit for shrinking balls is given by §9.6.
Use the subspace metric for the function domain
and a finite nonnegative number for the common
upper bound. On the empty domain every positive
radius works.

The scan cites §6.2.2 for Cantor’s theorem.
The matching proof in Volume I is in §4.2.2,
printed pages 162–163. Compare also Volume II
§9.6. Choose a ball at every center with oscillation
below the required threshold. The concentric balls
of half the radii have a finite subcover. Its least
half-radius works at all points by the triangle
inequality. The argument also works when the centers
alone are restricted to a compact subset of the
domain. For zero point oscillation the same bound
controls differences of function values.

PDF 128:43–47 and 129:3–13. A property on a subset
M has an exceptional set in the ambient space. For
continuity of a function defined on M, compute both
continuity and oscillation in the relative metric.

The proof of necessity begins with Proposition 1.
Definition 1 permits flat intervals, so the same
unbounded integrable function on the flat rectangle
contradicts this equivalence. Record the obstruction
separately. For positive volume the earlier proof of
boundedness applies, and the rest of the necessity
argument starts with the following reduction.

By §9.6 a point is a discontinuity precisely when its
oscillation is positive. Choose a positive real number
below that oscillation, even when the latter is infinite.
Some reciprocal 1/(m + 1), with m a natural number,
is smaller still. This proves that the discontinuities
are the union of the indicated sets. Lemma 2(b) gives
the required index by contradiction.

PDF 129:13–23. Use any positive threshold ε, in
particular the reciprocal from the preceding step.
Group A consists of the indices of cells meeting the
level set and having oscillation at least ε/2.
Group B is its complement among partition indices.

At a point x in the level set, a relative neighborhood
misses every cell that omits x because these cells
are closed and finite in number. For each y nearby,
one cell therefore contains both x and y. The largest
oscillation of a cell containing x bounds |f(y) − f(x)|.
For a second point z nearby, comparison through f(x)
gives twice the same bound for |f(y) − f(z)|. This
applies in the interior and on shared faces alike,
so a maximizing cell belongs to A and covers x.

PDF 129:24–38, 48–52. The page image places the last
five OCR lines inside the estimate on line 32.
Write ε for the reciprocal chosen earlier. In each
cell of A the oscillation is at least ε/2. Order
a pair of tags so the first value exceeds the second
by more than ε/3. On B use the same lower corner
for both tags, so only terms from A contribute.

The total volume of the cells in A must exceed
some positive v independent of the partition.
Otherwise these finite covers of the level set
would prove it has measure zero. At least one cell
therefore has positive volume, which gives the strict
sum inequality even without a nondegeneracy assumption.
Take c = (ε/3)v. On a sufficiently fine partition a
common limit would place both sums within c/2 of
itself, contradicting their separation.

PDF 129:39–47. Every point of oscillation at least
ε > 0 is a discontinuity. This gives measure zero
by the hypothesis of continuity almost everywhere.
To supply the closedness argument, take any point
outside the level set. By §9.6 a relative ball about
it has oscillation below ε. It is a neighborhood
of every one of its points, so the whole ball misses
the level set. The interval is compact, hence so is
this relatively closed set.

Use the finite interior cover in the proof of
Lemma 3(b) with tolerance ε. Keeping only boxes with
strict inequalities between the endpoints on each
axis preserves the cover, since every discarded
interior is empty. Their total volume remains below ε.
The retained boxes admit the center dilations used
in the next passage. An empty family is allowed when
the level set is empty.

PDF 129:47 and 130:3–6. The trailing OCR fragments on
page 129 belong to the estimate on line 32. Write C₁
for the union of the covering intervals, and C₂ and C₃
for the unions after dilating each interval about its
own center by factors two and three.

Use the nondegenerate intervals retained in the previous
step. Each dilation to the next scale moves both
endpoints strictly outwards on every axis. Thus C₁ lies
in the interior of C₂, and C₂ in the interior of C₃.
Compactness of C₂ gives a positive margin even in the
coordinate maximum metric. Euclidean distances dominate
that metric, so the same margin bounds from below all
distances from a boundary point of C₂ to one of C₃.

The distance in §9.1 takes a real infimum for nonempty
sets. For empty boundaries use the uniform margin
directly. In particular, an empty covering family
needs no chosen boundary point.

PDF 130:7–10. Supply the application of Lemma 1
using its common subdivision for both families of
intervals. Every midpoint that belongs to one of
these intervals lies in its interior. Thus a grid
cell counted by the family with disjoint interiors
is counted exactly once by that family, and at least
once by the covering family. Summing and using the
factor 3ⁿ for dilation proves the estimate without
requiring disjointness of the covering boxes.

PDF 130:11–14. Removing the boundary of C₂ from C₂
gives its interior. Deleting this open set from I
gives a compact remainder K.

To supply the proof, suppose the subset contains
a point x inside the interior of C₂ and another point
y outside C₃. The segment from x to y meets the
boundary of C₂ at some a. Otherwise the interior
and exterior separate the connected segment.
Since a is in the interior of C₃, the segment
from a to y meets the boundary of C₃ at some b.
The Euclidean distance from a to b is at most that
from a to y and hence at most that from x to y.
This contradicts the diameter hypothesis. Neither
segment needs to be contained in the subset.

PDF 130:15–17. The doubled cover contains the level
set in its interior. Every center in the compact
remainder K therefore has point oscillation below ε.
Use Lemma 4 with centers in K and balls relative
to the entire domain I. The difference of two values
in such a ball is less than 2ε. Euclidean distance
dominates the coordinate maximum distance. Taking
half the common radius for δ allows the printed weak
inequality on the distance, including equality.

PDF 130:18–26. The mesh restrictions on the two
partitions are used in the estimates that follow.
The subdivision identity holds for any two partitions.
Take coordinatewise maxima of lower endpoints and
minima of upper endpoints for each nonempty intersection.
For a fixed first cell these intersections cover the
cell and inherit disjoint interiors from the second
partition. Apply Lemma 1(b) to this finite family,
then interchange the roles of the partitions.

The family retains nonempty intersections even when
they are shared faces of volume zero. Use the lower
corner of each intersection as its distinguished
point, which gives the same tag in either order.
To sum over all pairs, give empty intersections weight
zero. The maximum of the two lower corners still lies
in the original interval and its function value does
not affect the sum. No empty set is treated as a
coordinate interval.

PDF 130:27–39. In the display on line 27 the original
tags ξ′ belong to P′, as specified on lines 23–24.
Read the first sum there as σ(f,P′,ξ′). The other
sum uses the common subdivision P. In line 37 both
tags ξ′ᵢ and ξᵢⱼ belong to I′ᵢ, since Iᵢⱼ is the
intersection of I′ᵢ with I″ⱼ. The printed I′ⱼ uses
the column index in place of the row index.

Expand each original cell volume as a row sum.
After the triangle inequality, split the rows
according to containment in the tripled cover.
On those contained in the cover, the factor 2M
times the total volume of the tripled boxes bounds
the first sum. Keep this total before replacing the
original covering volume by ε.

For the remaining rows, apply the diameter alternative
to the original cells, whose mesh is below d. Every
such cell lies in K and has diameter below δ, so
the difference between the values at its original tag
and each intersection tag is less than 2ε. Empty
intersections have zero weight. Additivity bounds
the total remaining volume by that of I.

PDF 130:40–47. Choose a positive bound M, enlarging
any given bound B to |B| + 1 if needed. The strict
cover volume bound then gives a strict inequality
in the comparison with the common sum. Use the smaller
of the diameter and oscillation thresholds. For empty
boundaries use the positive uniform margin instead of
taking a real infimum over an empty family. Symmetry
of the intersection tags and volumes makes the two
comparison sums identical. The triangle inequality
gives the factor 4(3ⁿM + |I|).

To apply the Cauchy criterion of §9.6 in the complete
real line, divide half the requested tolerance by
that positive factor. The supremum of differences
of the fine sums is then at most half the tolerance.
This proves sufficiency without a restriction on I.

PDF 128:46–47. Combining this with the proof of
almost-everywhere continuity and the corrected
Proposition 1 gives the full criterion on nondegenerate
intervals. Keep the printed assertion and its flat
counterexample separate from this correction.

PDF 131:3–6. The real scalar action suffices since
each volume is real. Point oscillation, relative
balls and compact level sets use only a metric on the
target. For a normed space, the norm of an intersection
volume times a difference of values equals the volume
times the norm of the difference. Volumes are nonnegative.
The two sums therefore admit the same estimates as
before. Reversing the order of the partitions leaves
the common sum unchanged, and the triangle inequality
gives the same Cauchy bound. Completeness is used to
deduce a limit from the Cauchy criterion of §9.6.

The real statements remain available by taking the
norm to be absolute value. The necessity argument
that orders a pair of real values on each selected
cell is separate from this extension.

PDF 131:4–6. Supply an example for the parenthetical
qualification about necessity. Take the complete
space of bounded real families indexed by the points
of [0,1], with the supremum norm. Map x to the vector
equal to one in coordinate x and zero elsewhere.
All vectors have norm one. Two different points give
vectors at least one unit apart in norm, and moving
a short distance towards the opposite half gives
a distinct neighbor even at an endpoint. The whole
unit interval is the discontinuity set, and Lemma 2(d)
shows it does not have measure zero.

In the sum for a tagged partition, coordinate x is
the combined length of the subintervals tagged at x.
If the mesh is less than d, these subintervals lie
in [x−d,x+d]. Their interiors are disjoint, so the
covering bound for finite families gives a total
length at most 2d. This also holds for coordinates
not used by the tags. The common bound tends to
zero, proving convergence of the sums in norm.

PDF 131:10–26 and 35–37. The text first assumes
boundedness in Theorem 2. For the unrestricted real
functions in Definition 10 and Lemma 5, take extrema
in the extended real line. Every cell contains its
lower corner, so an infimum can never be positive
infinity and a supremum can never be negative infinity.
A zero volume gives zero weight. This agrees with
the actual contribution for every possible tag.

For part (a), supply the simultaneous approximation
step using the definition of the greatest lower bound
and least upper bound. Each endpoint lies in the
closure of the cell values. Taking the finite product
allows independent choices of tags, even when cells
meet. Weighted summation is continuous at either
vector of endpoints. Each volume is a fixed finite
scalar, and all partial sums avoid the opposite
infinity. Thus both endpoint sums lie in the closure
of the actual tagged sums. Monotonicity supplies
the two bounds, and closed half-lines give optimality.
