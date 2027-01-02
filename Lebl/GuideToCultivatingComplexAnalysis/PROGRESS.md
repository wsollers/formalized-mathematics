# Guide to Cultivating Complex Analysis: coverage

**Build status**

Lake includes this book in the [default build](../../BUILD.md).
The build target for all 274 modules and the book aggregate is
`lake build Lebl.GuideToCultivatingComplexAnalysis`. The [issue register](coverage/issues.json)
tracks statements that remain unresolved as printed. The notes below
describe the original source inventory.

## Source inventory

`implemented` counts
authored definitions and proof scripts, `referenced` counts direct reuse
and `open` counts unresolved source items. These are source records, not
results of proof checking.

| Unit | PDF | Exercise headings | Implemented | Referenced | Open | Total |
|---|---:|---:|---:|---:|---:|---:|
| Introduction and Chapter 1, The Complex Plane | 6–25 | 33 | 186 | 13 | 0 | 199 |
| Chapter 2, Holomorphic and Analytic Functions | 26–51 | 61 | 200 | 19 | 4 | 223 |
| Chapter 3, Line Integrals and Rudimentary Cauchy Theorems | 52–90 | 97 | 266 | 15 | 1 | 282 |
| Chapter 4, The Logarithm and Cauchy | 91–121 | 52 | 194 | 6 | 2 | 202 |
| Chapter 5, Counting Zeros and Singularities | 122–147 | 76 | 205 | 8 | 4 | 217 |
| Chapter 6, Montel and Riemann | 148–164 | 39 | 131 | 6 | 3 | 140 |
| Chapter 7, Harmonic Functions | 165–194 | 65 | 199 | 13 | 3 | 215 |
| Chapter 8, Weierstrass Factorization | 195–207 | 19 | 101 | 5 | 2 | 108 |
| Chapter 9, Rational Approximation | 208–219 | 25 | 105 | 3 | 2 | 110 |
| Chapter 10, Analytic Continuation | 220–230 | 23 | 94 | 9 | 4 | 107 |
| Appendix A, Metric Spaces | 231–265 | 79 | 205 | 82 | 6 | 293 |
| Appendix B, Results From Basic Analysis | 266–293 | 38 | 59 | 131 | 6 | 196 |
| Appendix C, Basic Notation and Terminology | 294 | 0 | 1 | 21 | 0 | 22 |
| Cumulative | 6–294 | 607 | 1946 | 331 | 37 | 2314 |

Chapter 1 includes §§1.1–1.5, including the optional cross ratio. There
are 8, 5, 9, 7 and 4 exercise headings respectively. The 36 exercise
records separate 1.1.5(a–c) and 1.1.8(a–b). The preliminary strip
argument for 1.2.4 and independent hint claims are not extra headings.
The [manifest](coverage/manifest.json) and [issues](coverage/issues.json)
record the individual items and exclusions. No known mathematical gaps
remain in this unit; the proof scripts still require a separate Lean pass.

For the real Riemann integral inequality on p. 12 (`p012_l43`), the
Guide now uses its own step functions from Appendix B, p. 270. Cut
values are unrestricted. If l and u enclose f, the step functions
|l| ± (u − l) enclose |f|. Both l and −u lie below |f|, which proves
the integral estimate by letting the gap tend to zero.

Proposition 1.1.4 now uses the same step envelopes for both components.
The sum of the two step gaps bounds the error in the modulus, giving
its Riemann integrability. Following Exercise 1.1.4, take the common
partition of the two lower step functions and apply the triangle
inequality to the complex sum of their weighted values. Letting both
gaps tend to zero gives the stated estimate. The right-endpoint sum
estimate on p. 12 now uses the Guide's own interval partitions.
Exercises 3.1.5(c) and 3.1.14 use repeated bisection to obtain such
partitions of arbitrarily small mesh.

Chapter 2 includes §§2.1–2.4, including conformality. The four sections
have 8, 23, 12 and 18 exercise headings, respectively, represented by
9, 28, 14 and 19 exercise records. All 61 headings have drafts. The
four open records concern two potentially misleading pointwise readings
of derivative notation on page 33 and two informal asymptotic claims
about Airy solutions on page 49. The separate counterexamples and
correction do not count as additional exercises. The initial-value
problem itself has a series construction for arbitrary complex data.
These drafts have **not** been compiled or checked by Lean.

Chapter 3 covers §§3.1–3.5: paths and chains, primitives and Cauchy's
formula, consequences for analytic functions, limits and parameter
integrals, and Schwarz's lemma and automorphisms. The sections have
14, 27, 36, 10 and 10 exercise headings, respectively, represented by
19, 32, 41, 12 and 17 exercise records. All 97 headings have drafts or
direct references. Only the derivative bound using the domain alone
(page 72) remains open. It has a counterexample for a fixed order and
a corrected asymptotic estimate for large orders.

For the Riemann integrability argument on p. 53 (`p053_l45`), take
the continuous extension of each component on each closed arc.
Uniform continuity makes the oscillation small on fine intervals.
The lower and upper step functions take the actual integrand value
at the cuts, so no derivative is required at a corner. Join the step
bounds across all arcs. Both the Darboux and interval integral values
lie between their areas, which proves equality as the gaps shrink.
The real, complex and vector integral interfaces in Chapter 1 and the
line integral bridge now use only this Guide and Mathlib.

The footnote to Proposition 3.1.7 on page 57 (`p057_l112`) now has
a supplied proof. Factor the holomorphic derivative at each critical
point on the trace and use the divided difference of the path to
separate a power of elapsed time from a continuous nonzero velocity.
Integrate that power separately on the two sides, with sign and scale
chosen to preserve order and fix the endpoints. A finite subdivision
then gives a regular parametrization of the same traversal. This uses
analyticity of holomorphic functions and isolation of zeros, developed
later in the book.

The gauge version of the endpoint formula in the p. 61 footnote
(`p061_l66`) now has a local proof. Each tag supplies a radius from
the derivative estimate. The errors for the two ends of a cell add
to at most the prescribed tolerance times its length. Summing these
estimates leaves only the endpoint difference. This supplied proof
also constructs a fine subdivision for any positive gauge and proves
uniqueness of the integral. Applying the formula to each real linear
projection recovers the complex formula on each path piece.

The supplied counterexample `p061_l64` uses the same derivative as
`p061_l65`. It has a gauge integral on [0,1]. Any two Darboux step
bounds would give an integrable majorant of its absolute value.
The derivative is measurable, so the harmonic variation estimate
in `p061_l65` rules out those bounds. Both comparisons now use the
Guide's own gauge and Riemann definitions.

Lebl mentions continuous nowhere differentiable functions on p. 74
without giving a construction. The supplied example `p074_l27` sums
cosines with amplitudes 2⁻ⁿ and frequencies growing by a factor of
twenty. Geometric domination gives continuity. On each interval of
the grid of width 20⁻ᵐ, all frequencies above m have zero increment.
The mth term dominates the earlier terms, so the absolute slope is
at least 10ᵐ. A derivative at any point would bound these slopes on
the shrinking grid intervals containing it.

Exercise 3.3.8(a) now uses a local difference-quotient proof.
For any real phase u, the absolute value of the quotient at zero for
x² sin(u(x)) is bounded by |x|. For the phase 1/x, the derivative at
1/(2π(n + 1)) equals −1, whereas the derivative at zero vanishes.
Part (b) uses the same bound at zero and the same phase samples.

Chapter 4 covers §§4.1–4.7, including homotopy, Green's theorem and
piecewise regular boundaries. The sections have 9, 6, 10, 9, 6, 5 and 7
exercise headings, represented by 10, 8, 12, 12, 7, 5 and 7 exercise
records. All 52 headings have drafts or direct references.

Exercise 4.7.7 (page 121, `exercise_4_7_7`) now has a supplied
proof of the converse. The forward implication and finiteness of the
boundary components were already established. In each component,
maximize the number of endpoints of a fixed finite chart cover visited
by an injective arc. At its tip continue on the unused side of the
chart. Reaching a new endpoint contradicts maximality, so the arc
closes a simple loop at the first return. In a local coordinate the
intermediate value theorem then makes the loop relatively open in
the frontier. Compactness makes it closed, hence it fills the component.

A supplied proof of Green’s theorem in §4.6 (page 114, `theorem_4_6_1`)
uses Exercises 4.6.1–2 to reduce both forms to the scalar identity.
First cut off the data beyond a neighborhood of the compact filling
and trace. For compactly supported data integrate in polar coordinates
about a point of the curve. The angular derivative contributes zero
and the radial derivative recovers the value at the center. The simple
pole is locally integrable, with a uniform bound over each compact
track. Fubini now gives exactly the winding factor. The trace has area
zero, leaving the integral over the index-one region.

The Cauchy–Pompeiu formula in §4.6 (pages 115–116, `theorem_4_6_3`)
now applies scalar Green to every excised cycle in the existing
reduction. The extension to plane tracks preserves the trace, all
integrals and all winding numbers. The circle and area limits are
the earlier proofs, now used without a conditional Green assumption.

Exercise 4.6.5 (page 116, `exercise_4_6_5`) follows by applying
scalar Green in the existing exterior-pole reduction. The deleted
point is already outside the trace and filling, so the quotient has
no singularity on a neighborhood of the integration set.

Theorem 4.7.5 (page 121, `theorem_4_7_5`) now follows from scalar
Green and the existing identification of the index-one filling with
the open set. It retains the neighborhood hypothesis, leaving the
weaker boundary regularity in Exercise 4.7.5 separate.

Exercise 4.7.5 (page 121, `exercise_4_7_5`) now has a supplied proof
using the Lebesgue integral and the neighborhood theorem as requested.
Bisect each boundary arc and multiply smooth cutoffs that vanish near
the small pieces. The integral of the norm of the barred derivative
is bounded independently of the subdivision. Apply Green to a cutoff
times the difference from a smooth approximation and pass to the limit
by dominated convergence. The resulting area error and the Chapter 3
line integral error both tend to zero with the uniform error.

The new proof of the single transverse crossing in §4.7 (page 119,
`p119_l04`) supplies Lebl's choice of height by excluding the finitely
many joins and the null set of critical values on each arc. The height
derivative isolates the leftmost crossing directly. Compactness leaves
room for the ray origin just to its right. Splitting at the crossing
keeps the original basepoint and gives the same logarithm jump as
Exercise 4.1.9. The new local separation proof (Lemma 4.7.2, pages 117–118,
`lemma_4_7_2`) uses Lebl's two ordered graphs in polar coordinates
instead of rectangular coordinates. The positive inner product of
velocity and secant makes the radius a valid coordinate on each short
arc. Compactness excludes reentry by distant arcs. Cutting each circle
at the first branch places the second strictly between the ends of
the angular interval, even at a cusp. Sweeping out the two angular
intervals proves connectedness and gives both boundary limits.
Exercise 4.7.1 (page 118, `exercise_4_7_1`) extracts the stronger disc
conclusion from this same construction.

The Jordan curve theorem for piecewise regular paths (Theorem 4.7.3,
pages 118–119, `theorem_4_7_3`) now follows from the single crossing
and local separation. The chart through the seam joins the last and
first arcs and excludes the distant trace. Lebl's frontier propagation
then bounds the number of complementary components by two. The
nonzero index of the crossing point separates its component from
the unique exterior, where the index vanishes.

The new adjacency proof on page 120 (`p120_l10`) uses exterior
access to put precisely one of the two local sides in the open set.
The choice of adjacent component is locally constant along the loop.
Each component inherits the boundary loops touching it, and the
finite set of loops accounts for all components.

The new outer boundary calculation in §4.7 (page 120, `p120_l17`)
identifies the side opposite the connected domain at every loop.
It is a whole component of the complement of the closure, since
it is open, connected and disjoint from the domain. Each such
component touches a loop and is uniquely determined by the local
exterior side there. The unique unbounded component therefore gives
the outer loop. Taking its positive orientation and reversing the
other positive orientations gives index one in the domain.

The new cancellation proof on page 121 (`p121_l03`) identifies the
unique boundary loop of each complementary component. Inside the
outer loop, the one hole containing an exterior point contributes
minus one. Beyond the outer loop all contributions are zero.

Proposition 4.7.4 (pages 120–121, `proposition_4_7_4`) now assembles
the oriented boundary for every such open set. Each loop occurs once
with coefficient one or minus one. Summing by adjacent component gives
index one in the set and zero outside its closure. The index is only
used off the trace, in accordance with the definition on page 120.

The supplied proof for Figure 4.7 in §4.5 (`p111_l76`, pages 111–112)
uses a piecewise regular commutator around −1 and 1. Opposite traversals
cancel in the projected integrals. For the obstruction, lift along
`w ↦ w²/2 − 1`. The two traversals around 1 lift to circles about
different points, so the lifted loop winds once about −2. A free
contraction would lift on the homotopy rectangle and preserve that
index, contradicting the zero index of a constant.

Two literal zero cases also remain open.

Chapter 5 covers §§5.1–5.6: zeros, isolated singularities, residues,
counting via contours, open mappings and holomorphic inverses. The sections
have 7, 28, 10, 20, 6 and 5 exercise headings, represented by 9, 31, 14,
25, 7 and 10 exercise records. All 76 headings are accounted for. Of these,
74 have direct drafts or references. Exercises 5.2.24 and 5.2.25 remain
open as printed: a singleton segment may be omitted, and a constant
sphere map can have an infinite zero fiber. Both have counterexamples
and separately stated corrections.

Two other literal assertions remain open, with counterexamples. Placing
the integration line beyond the singularities alone does not guarantee
Bromwich convergence (page 135). A function may vanish on a component
without vanishing globally (pages 136–137); the countability correction
excludes such components. Both requested inversion examples and the
finite support needed for contour counts have independent drafts.
The two Picard remarks and the square-root criterion also have drafts.

Chapter 6 covers §§6.1–6.3, including the optional topology sections.
All 39 headings (13, 10 and 16) are accounted for in 49 exercise records
(14, 14 and 21). There are drafts or references for 47 of the 49 parts.
For 6.1.4 the no-subsequence argument needs positive interval length;
for 6.2.6(c) the real infimum needs a nonempty interpolation class.
Both literal readings have separate counterexamples and corrected drafts.

The other open record concerns the smooth boundary extension.

Definition 6.1.1 and Proposition 6.1.2 now have local declarations.
Follow Lebl's diagonal argument on p. 149. Enumerate the points and
choose a further subsequence at each point by compactness of a closed
ball. Every later row is nested in each earlier row. The diagonal
indices strictly increase, and the tail at any fixed point converges
because it stays in the row chosen for that point. An empty domain
uses the original sequence. A finite nonempty domain can be listed
with repetitions.

The radius tests for Definition 6.1.3 use the metric formulation of
equicontinuity in Mathlib and express the distance between complex
values as the modulus of their difference. In `p150_l13` the same
radius controls every pair of points and every function in the family.

Proposition 6.1.4 follows Lebl's contrapositive argument. If uniform
equicontinuity fails, take pairs less than 1/(k + 1) apart whose
images under a selected function remain at least ε apart. Compactness
gives a convergent subsequence of the first points. The second points
approach the same limit. Equicontinuity there bounds each half of
the triangle by less than ε/2.

For Exercise 6.1.6, the supplied proof first finds a common radius
for the finitely many initial functions at a given point. On the tail,
uniform convergence gives errors smaller than ε/3 at both points.
Continuity of the limit bounds the third term. Proposition 6.1.4
then makes the radius uniform on the compact space.

For Proposition 6.1.5, use compactness at each radius 1/(n + 1)
to select a finite ball cover as on p. 151. The union of their finite
sets of centers is countable. Every neighborhood of a point contains
a center once the radius is sufficiently small.

Theorem 6.1.6 now uses the two finite covers from pp. 151–152.
The first gives a uniform bound one greater than a common bound at
the centers. For the second, use centers in the countable dense set
of Proposition 6.1.5. The diagonal subsequence from Proposition 6.1.2
converges there. A single cutoff then bounds the middle term in the
triangle inequality by ε/3 at every center. Uniform equicontinuity
bounds both outer terms by ε/3, so completeness of ℂ gives the limit.

The supplied solution of Exercise 6.1.9 uses the mean-value inequality
for complex-valued functions on the real interval. The common derivative
bound gives a common Lipschitz constant, hence equicontinuity. Apply
Theorem 6.1.6 to the restrictions to [0, 1]. The uniform limit is continuous.

For Exercise 6.1.10, the supplied solution bounds the absolute value
of t/(1 + t²) by 1/2 using (|t| − 1)² ≥ 0. At fixed x ≠ 0, divide
the numerator and denominator by (n + 1)² to get the pointwise limit.
The value at 0 is always 0. At 1/(n + 1) the value stays at 1/2,
excluding uniform convergence and equicontinuity at 0.

The supplied solution of Exercise 6.1.13(a) factors the wave into
the continuous function t ↦ exp(2πit) on [0, 1] and the constant
phase exp(in). The second factor has norm one. It preserves distances,
so the radius for the first factor works for all n.

For the Kronecker density hint in Exercise 6.1.13, use the irrationality
of 1/(2π) to show that the integer multiples of one radian are dense
modulo 2π. In the compact angle group every point of that closure is
a cluster point of the forward sequence. Select a subsequence, drop
its first term to ensure positive indices and map to the unit circle.
Every point of the circle occurs as a limit by taking its argument.

The supplied solution of Exercise 6.1.13(b) takes that subsequence
for the prescribed phase exp(iδ). Factoring out exp(2πit) leaves
the same error at every t, so convergence is uniform on [0, 1].
This removes the last direct import from another textbook in Chapter 6.

Remark 6.3.2 (`remark_6_3_2`) mentions the Schwarz–Christoffel formula
without a proof. The supplied argument starts with the normalized
Riemann map. Connectedness of the polygonal boundary gives simple
connectivity by Proposition 4.3.7. Extend the map continuously by the
Jordan case of Remark 6.3.3. At a corner of angle aπ, straighten the
sector by a power and reflect the logarithm of the modulus. The same
reflection lemma now serves the real analytic boundary argument below.
Schwarz's lemma on an internally tangent disc gives a nonzero derivative
in the straightened coordinate. Its local inverse gives the power
description of the inverse Riemann map g, so each prevertex has its
own vertex as inverse limit. Compactness gives all the prevertices.

On an edge the straightened coordinate takes real values on the circle.
Two tangential differentiations show that 1 + z g″/g′ is imaginary
there. Subtract the terms (a − 1)z/(z − ξ) for the prevertices ξ.
The simple zeros of the local coordinates give a continuous remainder
even at the prevertices. Its real part on the circle has only finitely
many possible values, hence is constant. Apply the maximum principle
to the exponential of the remainder and of its negative. The value
at zero fixes the remainder at one. Taking logarithmic derivatives of
the finite product and integrating along a radius now gives the
Schwarz–Christoffel integral and its global inverse property.

The supplied proof of the Jordan case of Remark 6.3.3
(`remark_6_3_3_jordan`) works for an arbitrary continuous simple
closed curve. Lebl refers the reader to advanced literature. First
show that points sufficiently near a boundary point lie in a single
component of the domain cut by a prescribed small ball. For two such
points x and y, continue a logarithm of (z − x)/(z − y) on the frontier
by moving one point through the domain. Match it along the long arc
away from the boundary point with a branch off a smaller ball. If a
component separated x and y, Tietze extension would allow us to replace
z − x inside it by a nonvanishing function, contradicting the change
of argument around a large circle.

Next suppose two cluster values have different real parts, rotating
if necessary. Every vertical chord in an intervening strip must come
arbitrarily close to that boundary point under the inverse map g.
On the preimage of a ball of radius r about the point, integrate
c + |g′|²/(cr²). The Jacobian estimate from conformality bounds the
second term's integral by π/c. The first tends to zero for fixed c.
Yet every chord costs at least 1/2 by integration up to the first
crossing of the circle of radius r/2. Fubini gives a contradiction.
Compactness now gives a unique limit and a continuous extension.

For the smooth case of Remark 6.3.3, Lebl refers the reader to more
advanced literature. The supplied step `p158_l34_flatten` takes a finite
Taylor polynomial of the boundary parametrization in the imaginary
direction. In its conjugate-linear derivative all but the last term
cancel. The normal derivative of the signed graph height at the origin
is one plus the square of the slope. Comparing each point to its real
projection shows that the upper side maps into the domain. The smooth
extension of the Riemann map itself remains open.

For the real analytic case of Remark 6.3.3 (`remark_6_3_3_analytic`),
Lebl refers the reader to more advanced literature. This supplied proof
uses his later complexification and harmonic reflection arguments.
In local coordinates the domain lies above a real analytic graph.
Complexify the graph parametrization and use its nonzero derivative
to straighten the boundary. The inverse Riemann map takes smaller
closed discs to compact subsets of the domain, so the modulus of the
original map tends to one at every boundary point. Reflect the logarithm
of the modulus and lift it locally as the real part of a holomorphic
function. The exponential agrees with the map up to a constant of
modulus one by the maximum principle. Shrinking all extension discs
by a factor of three guarantees that intersecting discs have original
discs meeting inside the domain. The identity theorem gives a single
holomorphic extension on a neighborhood of the entire closure.

The supplied example for Remark 6.3.6 (`remark_6_3_6`) uses covering
spaces and group theory beyond the planar development. Label distinct
real sequences by the elements of the alternating group on five
letters. Slide the coordinates to the right, then put fixed distinct
labels in the vacant coordinate while shrinking the rest. This contracts
the configuration space. The free relabeling action gives a quotient
whose fundamental group is isomorphic to the nontrivial perfect group
of labels. To see directly why integral one-cycles bound, assign each
edge its class modulo boundaries of filled triangles. On based loops
the assignment factors through the trivial abelianization. Closing any
edge by chosen routes to its endpoints now expresses its class as the
difference of the endpoint classes, which cancel on a cycle.

The alternative construction for Lemma 6.3.7 on page 160 (`p160_l44`)
now has its own proof, independent of the inverted-chart argument.
Choose the closed squares meeting the compact set and cancel each
shared side. An exposed edge cannot meet the compact set even at a
vertex, since then the adjacent closed square would also be selected.
The endpoint sums cancel, so the remaining sides join into closed paths.
The two logarithm branches compute the index on open cells. Local
constancy extends the computation to the grid off the surviving sides.

The converse announced at `p102_l66` is proved in §6.3.3: a disconnected
spherical complement gives a cycle of index one at an omitted point,
contradicting simple connectivity. Theorem 6.3.8 reuses this argument.
The loop contraction argument for §4.5 (`p113_l04`, p. 113) was extracted
from Corollary 6.3.5 (pp. 159–160), not proved a second time. The whole
plane admits radial contraction directly; a proper domain uses the
Riemann map to transport the contraction of the disc.

Chapter 7 covers §§7.1–7.4, including subharmonic functions and Radó’s
theorem. All 65 exercise headings (13, 26, 11 and 15) are accounted for
in 83 exercise records (18, 33, 14 and 18). Three literal assertions
remain open, each with a counterexample and a corrected draft. In
7.2.7(c) and 7.4.2 one must exclude the empty set. In 7.4.13(c) the
potential is continuous at its poles in the specified order topology.
With dense atoms it is discontinuous at every finite value; the
minus-infinity set is dense but has area zero.

Exercise 7.2.10(a) uses nonnegative geometric weights summing to one.
Each term is nondecreasing, and its weight gives a lower bound for
the jump at its threshold. The supplied proof of Riemann integrability
uses the Guide's step functions from Appendix B. On a dyadic subdivision
the difference of the endpoint sums is the cell width times the total
rise. This tends to zero.

For the primitive in part (b), `p176_l47` applies the same bounds to
each initial interval [0, x], including x = 0. The Guide's comparison
in Chapter 3 traps both Riemann area and the interval integral between
the same step areas, proving equality. The dyadic construction now
uses that chapter's lemma for joining two pairs of step bounds.

The supplied Perron proof in §7.4 (`p194_l14`) constructs the solution
before invoking Exercise 7.4.15. On each interior disc take continuous
subharmonic minorants approaching the supremum at its center and lift
them by the Poisson formula. Taking the maximum with any competitor
and lifting again gives a nonnegative harmonic difference. Harnack’s
inequality controls that difference on compact sets by the error at
the center. This proves local uniform convergence to the envelope.
For boundary attainment, Lebl’s proviso about enough subharmonic
functions is made precise by barriers for both signs of the data.
A logarithmic barrier proves the condition when an exterior disc
touches only at the point in question. Exercise 7.4.15 then identifies
the supremum over the full upper semicontinuous class.

For the Poisson kernel remark in §7.2 (`p175_l15`), Lebl specifies
neither a measure nor precise boundary regularity. The supplied
existence proof uses the later Perron construction on bounded
connected open sets with barriers for every continuous datum.
Evaluation is a positive linear functional by uniqueness and
comparison. Riesz representation gives harmonic measure. Harnack’s
inequality makes every such measure absolutely continuous relative
to the one at a fixed interior point. The resulting Radon–Nikodym
density is a nonnegative normalized kernel. These measure theoretic
tools go beyond the sketch in the text.

A second proof follows Lebl’s conformal transport suggestion on
page 194. For a conformal chart with regular inverse trace, dividing
the unit disc kernel by the boundary speed gives the density for
arclength. No such chart is presumed in the general construction.
The submean criterion has drafts for both the upper Darboux and
extended Lebesgue conventions.

For the warning on p. 189, `p189_l08` retains the interval example
and now gives a function on the plane. Compose the upper semicontinuous
example from `p189_l07` with z ↦ min(1, |Im z|). On the unit circle
this map takes every value in [0, 1]. A lower step bound for the
angular trace would give a lower bound for the interval example.
This removes the last direct import from another book in Chapter 7.

Chapter 8 covers §§8.1–8.2: ordered and absolute products, compact
convergence, differentiation, Weierstrass products for plane and open-set
divisors, the sine product and meromorphic quotients. All 19 exercise
headings (5 and 14) are accounted for in 23 exercise records (7 and 16),
separating 8.1.1(a–c) and 8.2.6(a–c). There are drafts for 22 parts.

Two literal statements remain open, both with counterexamples and
corrected drafts. In 8.2.6(a), a noninteger parameter can place a pole on
the rectangle; the residue formula covers parameters strictly inside or
outside, and the limit uses only sufficiently large rectangles. On page
206 a denominator can vanish identically on a component even without
common zeros; the quotient statement needs isolated denominator zeros.

Chapter 9 covers §§9.1–9.4: polynomial approximation, Runge approximation
with prescribed poles, polynomial hulls and Mittag-Leffler synthesis.
All 25 exercise headings (4, 7, 8 and 6) are represented by 31 exercise
records (4, 12, 8 and 7), separating 9.2.1(a–c), 9.2.4(a–b),
9.2.7(a–c) and 9.4.6(a–b). There are drafts for 29 parts.

Two literal statements remain open, each with a counterexample and a
corrected draft. In 9.2.7(a), one large disc can reach the exterior
without detecting an isolated puncture. The correction asks for an
exterior point in every plane complementary component. In 9.4.3, a
zero principal part cannot prescribe a genuine pole; the construction
uses a nonzero leading coefficient at the actual order.

Chapter 10 covers §§10.1–10.2: Schwarz reflection, continuation of
function elements along paths, monodromy and holomorphic covers. All
23 exercise headings (6 and 17) have drafts in 26 exercise records
(9 and 17), separating 10.1.6(a–d). The derivative-bound hints are
recorded separately.

Four items remain open. A returning endpoint obstructs the suggested
passage from a regular injective analytic parametrization to a single
univalent chart; the counterexample has a separate draft. The general
existence of a universal covering domain, its plane-or-disc form and
the disc case for targets omitting two values need a construction.
Normalization given an existing cover, uniqueness, and the explicit
examples are separate from existence.

The footnote on page 229 (`p229_l51`) now has a supplied topological
proof. Lebl leaves “reasonably nice” unspecified. We use the standard
conditions of path connectedness, local path connectedness and
semilocal simple connectedness. Take endpoint-fixed path classes from
a base point. A small open set allows paths to be extended inside it,
and sheets over such a set are separated by the small-loop condition.
Following the initial subpaths of a path proves path connectedness.
A lifted path remembers its projected class through its two endpoints,
giving simple connectedness. The construction supplies no holomorphic
coordinate or plane realization for the total space.

Appendix A covers §§A.1–A.5: distances, topology, convergence,
completeness and compactness, and continuous functions. The 79 exercise
headings (9, 17, 14, 17, 22) give 108 exercise records (16, 21, 19,
20, 32). Of these, 105 have direct drafts or matching references to
Basic Analysis I, Chapter 7. The remaining three have corrected versions
and counterexamples, counted separately from the exercise records.

Definition A.1.1 and Example A.1.2 now use the Guide's own metric
conditions. For the distance |x − y|, the first three laws follow
from the properties of absolute value. Lebl's proof of the triangle
inequality on p. 232 splits x − z as (x − y) + (y − z).

Lemma A.1.3 follows the expansion on p. 233. Each square in the
double sum is nonnegative. The identity in `p233_l03` gives twice
the difference between the product of the two square sums and the
square of the scalar product. Canceling two gives the inequality.

For Example A.1.4, expand the squared distance from x to z through y
as in `p233_l92`. Apply Lemma A.1.3 to the two displacement vectors.
Their scalar product is bounded above by the product of their lengths,
which completes the square. Taking square roots proves the triangle
inequality. All four metric laws now follow from the coordinate formula.
At n = 1 the sum has a single term. Its square root gives exactly
the absolute difference of Example A.1.2 (`p233_l89`).

For Example A.1.5, identify z with its pair of real coordinates.
Expanding the squared modulus shows that this map preserves
distances. Injectivity and Example A.1.4 in dimension two give
the four metric laws on ℂ.

For Example A.1.6, the continuous absolute difference has compact
range, hence a finite upper bound. The supremum dominates every
pointwise difference. This proves separation and, with Example A.1.2
applied at each point, the triangle inequality on the function space.

Lebl omits the great-circle triangle proof in Example A.1.7. In the
supplied argument the sum of two angles bounds the third immediately
if the sum is at least π. Otherwise project the two endpoint vectors
perpendicular to the middle radius. Their lengths are the sines of
the two angles. Cauchy–Schwarz bounds their inner product from below,
giving the cosine addition estimate. Cosine decreases on [0, π].

For Proposition A.1.8, restrict each metric law to points of the
subset. The inclusion is injective, which gives separation. The
proof also covers the empty subset. Definition A.1.9 uses the
metric induced by the inclusion.

The two distances on the real line in `p235_l14` use the local
center bound from Definition A.1.10 and the discrete distance
from `p235_l15`. For the usual distance, given a center p and a
bound B, the point p − (B + 1) is at distance |B + 1| > B.
For the discrete distance, center zero and radius one suffice.

For Exercise A.1.1 verify the metric laws for any set, including the
empty set. In the supplied solution, if the first two points agree,
the triangle inequality reduces to equality. Otherwise the first leg
already has length one, which bounds any direct distance.

The statement on p. 235 that any discrete space is bounded remains
open as printed. Exercise A.1.1 permits the empty space. In the
counterexample `p235_l16_counterexample`, extracting the center
required by Definition A.1.10 yields a point of the empty set.

For the correction `p235_l16_corrected`, assume the space is
nonempty and choose a center. Its distance from itself is zero,
and every other point has distance one from it. The same real
bound one therefore works for the whole space.

For `p235_l20`, the proof `diameterIsLeastUpperBound` verifies the
formula for diameter by showing that each pair distance lies below
the nested suprema and that every upper bound for the pair distances
bounds those suprema. Working in the extended nonnegative reals
gives the empty set diameter zero and allows infinite diameter.

The supplied proof of Exercise A.1.6(a) moves a bound `B` about
`c` to any center `p` by the triangle inequality. The new bound
`|d(p,c) + B| + 1` is positive even when the subset is empty and
`B` is negative. Conversely, nonemptiness of the ambient space
supplies a center to which the given condition applies.

For Exercise A.1.6(b), use the least upper bound formula directly.
If a bound about one center is `B`, the triangle inequality bounds
each pair distance by `B + B`. For the converse choose a point of
the nonempty subset as center. Since the diameter is finite, its
real value bounds every distance from this center to the subset.

The criteria on p. 235 follow the printed reference to Exercise
A.1.6. Part (a) applies to every subset, while part (b) assumes
the subset is nonempty. Lebl notes that diameter is usually defined
only for nonempty sets. For the empty subset we use extended diameter
zero and a center in the nonempty ambient space with bound zero.

Exercise A.1.2 uses the Guide's metric conditions directly. The
assumptions on the transforming function give nonnegativity and
separation, and symmetry follows from the original distance.
Monotonicity carries the triangle inequality through the function.
Subadditivity then bounds the result by the sum of the transformed
distances.

Exercise A.1.3(a) uses the sum of the two distances on the
factors. Since each is nonnegative, a zero sum implies equality
in both coordinates. Adding the triangle inequalities and grouping
the terms by the two legs proves the product triangle inequality.

Exercise A.1.3(b) takes the maximum instead. Each coordinate
distance is bounded by this maximum and vanishes if the maximum
does. Apply each triangle inequality and increase the two terms to
the maxima for their legs. This bounds both coordinate distances
between the endpoints, hence also their maximum.

Exercise A.1.4 uses a continuous positive weight on the closed
unit interval. In the supplied proof the integrand is continuous and
nonnegative. A point of disagreement gives a strictly positive
integral, even if the point is an endpoint. Integrating the weighted
triangle inequality from Example A.1.2 gives the last metric law.

For the formulas of Exercise A.1.5 on p. 236, the sets have
points and center bounds as in Definition A.1.10. These hypotheses
ensure finite Hausdorff distance. Each directed supremum of
infima lies below that distance. Conversely their maximum bounds
every point-to-set distance in both directions.

For the note on p. 236, line 20, use extended nonnegative reals.
The suprema and infima in `extendedHausdorffFormula` need no
boundedness assumption. The formula includes all nonempty subsets
and extends to empty sets by the complete lattice conventions.
On the original nonempty bounded sets, `extendedHausdorffAgrees`
proves agreement with the real distance using finiteness.

For Exercise A.1.5(a), choose a point of the middle set within
`ε` of the infimum for each initial point. Estimate the distance
to the last set and let `ε` decrease to zero. Reversing the roles
of the first and last sets proves the other directed bound. The
maximum gives the triangle inequality without a nearest point
assumption. This proves the pseudometric laws only.

The supplied example for Exercise A.1.5(b) verifies that both
`{0}` and `[0,1]` are nonempty and bounded. The directed distance
from the singleton to the interval is zero. In the other direction
all point distances are at most one, and the right endpoint attains
this bound.

In Exercise A.1.5(c), the open and closed unit intervals share
a center bound but differ at zero. One inclusion gives point-to-set
distance zero on the open interval. In the reverse direction use
that the closed interval is its closure, a forward reference to
Definition A.2.17. Both directed suprema are zero.

Exercise A.1.7(a) uses the enumeration `n ↦ n + 1` from Lean
indices to Lebl's natural numbers, which start at one on p. 8.
The supplied proof pulls back the real metric of Example A.1.2.
For any proposed center and bound, a natural number larger than
their sum contradicts the bound.

Exercise A.1.7(b) instead uses the discrete metric of Exercise
A.1.1. Index zero represents the positive integer one. Choosing it
as center gives distance zero to itself and one to every other
point, so one is a bound.

For Exercise A.1.7(c), enumerate all the rationals without
repetition. Measure distance by the absolute difference of the
assigned real values. Given an index and a positive radius, choose
a rational strictly between its assigned value and that value plus
the radius. The index of this rational is distinct and lies within
the required distance.

Exercise A.1.8 uses the Guide's nondegenerate interval convention.
Uniqueness of the derivative within the interval shows that the
continuous derivative in a pair is determined by the function.
Use the sum metric from Exercise A.1.3(a) and the uniform norm
formula of Example A.1.6 on each component, then restrict to
these pairs.

For the definition of ℓ² on p. 236, index `i` represents term
`i + 1`. Specialize the general summability criterion to exponent
two and use `|x|² = x²` for each real term. This proves both
directions of `SquareSumCondition`.

For Exercise A.1.9(a), the larger of the two absolute values
bounds both factors, so each absolute product is bounded by the
sum of the two squares. This gives absolute convergence. Apply
Lemma A.1.3 to the first `n` terms of each sequence. Taking limits
of the three partial sums gives the infinite Cauchy–Schwarz
inequality.

The hint to Exercise A.1.9(b) requires convergence of the series
under the square root. In `FiniteSquareDifferenceSum` expand
`(xᵢ − yᵢ)²` into the two squares minus twice the product.
The square series converge by definition and the cross term
converges absolutely by part (a).

Exercise A.1.9(b) retains the convergence assertion in the metric
theorem. Each squared difference is nonnegative and bounded by the
sum, so distance zero forces equality in every coordinate. The
triangle inequality holds for all initial segments by Example A.1.4.
Continuity of the square root lets us pass to the limit.
The module `AppendixA/Distances.lean` and its dependencies now
use the Guide and Mathlib alone.

For Definition A.2.1, the radius is positive as stated on p. 237.
Metric symmetry moves the center to the first argument of the
distance in the open and closed ball membership conditions.

In Example A.2.2, splitting the strict and weak absolute-value
inequalities gives the respective open and closed intervals with
endpoints `x − δ` and `x + δ`. The argument applies to all real
radii, including every positive radius in the printed example.

Example A.2.3 treats zero as a point of the closed unit interval.
The distance of a point from zero is its nonnegative coordinate.
The subtype inclusion therefore maps the ball of radius one half
onto `[0,1/2)`. Example A.2.2 gives `(−1/2,1/2)` in the ambient
real line.

For Definition A.2.4, an open set is a neighborhood of each
member, so it contains a ball there. Conversely, each such
positive-radius ball makes the set a neighborhood of its center.
For closedness, take complements in the ambient metric space.

The open neighborhood on p. 237, line 34, is an open set
containing the point. The proof `openAroundPoint_iff` verifies
that this means membership in the neighborhood filter together
with openness, using Definition A.2.4 to obtain a ball.

For the general neighborhoods of p. 237, lines 35–36, the
interior supplies a contained open neighborhood. This use of
interior anticipates Definition A.2.22. In the other direction
the neighborhood filter contains every superset of one of its
members. Lebl normally uses the open-neighborhood convention.

Figure A.3 points out that the radius can depend on the center.
In the supplied illustration on the positive real ray, the ball of
radius `x` about `x` lies in the ray. A proposed common radius
`r > 0` fails because zero belongs to the ball about `r/2`.

On p. 238, the boundary criterion uses the description in
Definition A.2.22 directly. A member that fails to be interior
belongs to the boundary. For the closed-set criterion apply
Definition A.2.4 to the complement. The radius of a contained ball
about each outside point is the desired lower bound on distances,
and a positive lower bound gives such a ball.

Example A.2.5 follows Lebl's radii `x` and `−x` on the two
open rays. In the argument at zero choose a point strictly between
`−r` and zero. At one choose a point strictly between
`max(0, 1 − r)` and one. The first point rules out openness
of `[0,1)`, and the second rules out openness of its complement.

For the negative center on p. 238, line 9, the calculation
`NegativeCenterRadius` makes the endpoints explicit. Example
A.2.2 gives `x − (−x) = 2x` and `x + (−x) = 0`, so every point
of the ball is negative.

The endpoint witnesses on p. 238, lines 10–13, use the Guide's
real-ball formula directly. With radius `r > 0`, take `−(r/2)`
in the ball about zero. At one, take `1 − min(r,1)/2`. Capping
the step before halving keeps the second point above zero even
when the radius is large.

Proposition A.2.6 follows the proof on p. 238. At a point of a
finite intersection, choose one positive radius per set and use
the smallest. With no sets to intersect, any positive radius
works. For a point in an arbitrary union, take the ball supplied by
one member of the family that contains the point.

For the counterexample on p. 238, lines 37–39, the positive
integers are indexed by `n + 1`. Each interval is open, and a
nonzero point is excluded once the radius is smaller than the
point's absolute value. The supplied proof shows that every ball
about zero contains the nonzero point at half its radius.

Proposition A.2.7 is the task in Exercise A.2.1. The supplied
solution applies Proposition A.2.6 to the complements of the
closed sets, then uses De Morgan's identities. The exercise
refers directly to this proof.

For Proposition A.2.8 the triangle inequality shows that every
ball of radius `r − d(x,y)` about an interior point `y` stays
in the original open ball. In the supplied solution of Exercise
A.2.2 the radius `d(x,y) − r` keeps points outside the closed
ball. The exercise refers to the closed-ball conclusion.

On p. 239, lines 24–26, the preimage of `[0,1/2)` in the
unit interval is the open ball of Example A.2.3. In the real line
every ball about zero contains a negative point. Every ball of
radius `r > 0` about `1/2` contains the point
`1/2 − min(r,1/2)/2` in the half segment, so its complement
also fails to be open.

For Proposition A.2.9 the supplied solution of Exercise A.2.3
writes the bounded intervals as balls of radius `(b − a)/2`
about the midpoint. At each point of either open ray the distance
to the endpoint gives a ball in that ray. The two remaining rays
are closed by taking complements.

For Proposition A.2.10 the preimage under the inclusion of
`Y` expresses the trace on the subspace. The proof on p. 240
restricts an ambient ball to `Y` without changing its radius.
For the converse, the supplied proof takes one such radius per
point of the relatively open set and unites the ambient balls.
This also works when the set is empty.

The example on p. 240, lines 3–4, uses the open interval
`(−1/2,1/2)` in the real line. Comparing the endpoints shows
that its intersection with `[0,1]` is exactly `[0,1/2)`.

On p. 240, line 7, the inclusion of the subspace preserves
distances. For the reverse inclusion in the ball equality,
a point in the intersection already has the membership proof
needed to regard it as a point of the subspace.

Exercise A.2.4 asks for the ambient set in the image formulation.
Take the union of ambient balls with the chosen radii. Each point
of the given open set is a center. For the other inclusion, the
trace of each ball lies in the image by the equality on line 7.

Proposition A.2.11 follows the printed intersection argument
for an open subspace. The supplied proof for Exercise A.2.5
writes the relative complement as the trace of an open set
`W`. The original set is then the intersection of the closed
subspace with the complement of `W`. The exercise refers to
this second part of the proposition.

The supplied solution of Exercise A.2.6 takes one singleton
per point. Each singleton is closed by the positive distance
from any other point. The union is the original set, even for
the empty set, and openness is unnecessary.

Exercise A.2.7 uses the Guide's metric conditions for both
distances. `OpenForDistance` writes the ball criterion of
Definition A.2.4 with the distance as an explicit argument.
For `a d ≤ e ≤ b d`, multiply a radius for `d` by `a` to
get one for `e`, and divide a radius for `e` by `b` in
the opposite direction.

Exercise A.2.8(a) uses a bar over the open ball for its
closure. Definition A.2.17 on p. 243 gives the interpretation
as an intersection of closed supersets. The closed ball is
one such set by Proposition A.2.8 and the implication from
strict to weak inequality.

For Exercise A.2.8(b), the natural numbers have the metric
induced by the real line. Distance from zero is the number
itself. Only zero is in the open unit ball at zero, and this
singleton is closed. One is in the closed ball.

The correction to Exercise A.2.9 caps the distance at one.
The cap is nondecreasing and subadditive, so Exercise A.1.2
applies. Radii at most one describe the same open balls.
In a nonempty space any point serves as a center with bound
one. Definition A.1.10 requires such a point, so the original
statement for all metric spaces remains open.

For the counterexample to Exercise A.2.9, apply Exercise A.1.1
to the empty set. Changing its metric cannot create the center
required by Definition A.1.10. This obstruction holds even
without requiring the new metric to preserve open sets.

For Exercise A.2.10, the sum of squared coordinate distances
bounds every individual square. Conversely, a box of radius
`δ` gives squared distance at most `n δ²`. Inside a ball of
radius `r` take `δ = r / (√n + 1)`. Every point of that box
has distance less than `r` from the center, even in dimension
zero.

For Definition A.2.12 the book's criterion is proved directly
in the subspace. A clopen set and its complement form a
disjoint open cover. Conversely, when two disjoint open sets
cover the subspace, each is the complement of the other.
The criterion retains Lebl's nonemptiness condition.

On p. 241, lines 14–17, disconnection requires a point of
the space. The supplied equivalence with the existence of a
nontrivial clopen subset recovers such a point from the
subset itself.

For the whole space on p. 241, a disjoint open cover with
both sets nonempty contradicts connectedness. Conversely, in
the absence of such a partition, each open cover by two
nonempty sets has a point in their intersection. This argument
uses the open cover definition directly.

Proposition A.2.13 applies the preceding criterion to the
subspace itself. Following p. 242, use Proposition A.2.10 to
lift each part to an ambient open set, preserving the cover
and disjointness on the subspace. Conversely, take the two
preimages under the inclusion. Overlap outside the subspace
is allowed.

For Figure A.5 the supplied example takes the two points
zero and one on the real line. The rays below one and above
zero overlap at one half. Each contains exactly one of the
two points, so their traces on the pair are disjoint.

The footnote on p. 241 is formalized by
`emptySubspace_unique_clopen` and `EmptySetConventions`.
There is only one subset of the empty subspace and it is
clopen. An open cover cannot meet the empty set in even one
point. Lebl's two classifications each require such a point.

In the same footnote Lebl compares this convention with the
status of the number one. A prime exceeds one. A product of
two natural numbers greater than one cannot equal one, since
its first factor would have to divide one.

To finish the footnote on p. 241, `CountClopenSubsets`
distinguishes the empty and whole subsets using a point of
the subspace. In the connected case `connected_clopen_pair`
identifies the family of clopen subsets with that two-element
set. Disconnection supplies at least one more clopen subset.

Example A.2.14 uses the two open rays at the missing point
`z` as on p. 242. The given points `x` and `y` witness
nonempty traces, and each member of the set lies strictly
on one side of `z`.

For Proposition A.2.15, `RealInterval` includes the four
bounded forms with distinct endpoints, the four rays and the
whole line. Singletons are separate. Example A.2.14 rules out
gaps, and the proof uses the infimum and supremum to spell
out which endpoints occur. For the converse, as on p. 242,
let `z` be the infimum of the second open set on `[x,y]`.
If `z > x`, a ball in the second set at `z` would reach a
smaller point of that set in `[x,y]`. Hence `z` belongs to
the first set, as it also does when `z = x`. A ball there
meets the second set by the defining property of the infimum.

The contact argument on p. 242 is stated separately in
`ContactWithSecondOpenSet`. For every permissible radius
`δ`, it gives a common point `w` on the segment satisfying
`z ≤ w < z + δ`. Proposition A.2.15 uses this result after
handling equal endpoints directly.

Example A.2.16 uses the discrete distance on a pair of
distinct points. At radius two the ball is the entire pair.
At radius one each ball is a singleton. By Proposition A.2.8
both singletons are open, giving Lebl's disjoint open cover.

Exercise A.2.11 assumes the topology is discrete. A chosen
point and its complement form a disjoint open cover, so
connectedness forces the complement to be empty. Conversely,
the whole space is then a singleton and is connected.

For Exercise A.2.12, the supplied proof chooses an irrational
number between the two rational points and takes the preimages
of the open rays at that number. They cover all the rationals
because none equals the cut. If the first given point is the
larger one, interchange the two sets.

For Exercise A.2.13, number the sets from zero. In any cover
by two open sets meeting the union, the common point lies in
one of the two. Take a member of the family meeting the other
one. The cover meets this member on both sides, so connectedness
gives a point of overlap there.

Definition A.2.17 takes the intersection of all closed
supersets. To identify this set with Mathlib's closure, use
its metric membership criterion. A ball disjoint from the
set gives a closed superset missing its center. Conversely,
a point outside a closed superset has such a ball.

Proposition A.2.18 uses Lebl's intersection proof. The whole
space belongs to the family of closed supersets. By Proposition
A.2.7 their intersection is closed. It contains the original set
and is contained in that set whenever the latter is closed.

In Example A.2.19 an omitted endpoint would have a ball in
the complement of the closed superset. At zero, choose a point
strictly between zero and `min(r,1)`. At one, choose a point
strictly between `max(0,1−r)` and one. Each choice gives a
contradiction. Intersecting the closed supersets gives `[0,1]`.

Example A.2.20 works in the positive ray. The complement of
`(0,1]` is relatively open by Proposition A.2.10. A relative
ball about one still meets `(0,1)`, so every closed superset
contains one. Their intersection is exactly `(0,1]`.

Proposition A.2.21 follows both contrapositives on p. 244.
Outside the closure a ball misses the set. A ball missing
the set has a closed complement containing the set but
excluding its center. Here and in Proposition A.2.18 the
intersection of closed supersets is the definition of
closure, so neither proof needs the metric criterion used
for the separate comparison at Definition A.2.17.

For Definition A.2.22, an open subset containing the point
supplies an included ball by Definition A.2.4. Conversely,
such a ball is itself open by Proposition A.2.8 and contains
its center. The boundary formula agrees with the definition
of `frontier`.

For Example A.2.23, the supplied proof uses Example A.2.19
to force zero into each closed superset of `(0,1]`. Every
ball about one extends past it, while every point strictly
between zero and one has an included ball. Subtracting the
interior from the closure leaves both endpoints.

In Example A.2.24 every unit ball contains only its center.
The supplied proof uses this at a point of the closure to
force equality with the singleton's point, and at that point
to show it is interior. The boundary is empty. The printed
pair is a special case since the proof works for any space
whose distinct points are at distance one.

Proposition A.2.25 uses the two balls from p. 244. A point
of the first ball has a ball inside it by Proposition A.2.8
and Definition A.2.4. Hence the first ball lies in the
interior. Thus the interior is open and its complement is
closed. Intersecting that complement with the closure gives
the boundary.

Proposition A.2.26 uses Proposition A.2.21 to meet the set.
A ball missing its complement would put the center in the
interior. For the converse a point off the boundary is
either interior, with a ball missing the complement, or
outside the closure, with a ball missing the set.

Corollary A.2.27 combines the two propositions named on
p. 244. Separate the ball conditions from Proposition A.2.26
and apply Proposition A.2.21 to the set and its complement.
Both closure conditions then hold at the same point.

In the supplied solution of Exercise A.2.14(a), a closed set
contains all its boundary points since it equals its closure.
Conversely, each point of the closure lies in the interior
or on the boundary. If both lie in the set, the set equals
its closure and is closed by Proposition A.2.18.

For Exercise A.2.14(b), passing to the complement exchanges
the two factors of the intersection in Corollary A.2.27,
leaving the boundary unchanged. The supplied solution then
applies part (a) to the complement. It contains the boundary
exactly when the boundary misses the original set.

For Exercise A.2.15(a), every point of an open set has an
included ball by Definition A.2.4. This puts the point in
the interior by Definition A.2.22. The supplied solution
uses openness of the interior from Proposition A.2.25 for
the converse.

For Exercise A.2.15(b), the supplied proof takes a ball at
each point of the open subset. The ball lies in the larger
set, so Definition A.2.22 puts its center in the interior.

The supplied solution of Exercise A.2.16(a) restricts a
proposed separation of the closure to the original set.
Each open set meeting the closure contains a ball centered
there, so it meets the original set by Proposition A.2.21.
Connectedness forces an overlap already in the original set.

Exercise A.2.16(b) suggests the plane. The supplied example
uses the maximum metric on `ℝ × ℝ` as in REPRESENTATION.md.
Opposite closed quadrants are connected products of rays
and share the origin. Both open quadrants lie in the interior
of the union by Exercise A.2.15(b). At `(0,y)`, every ball
of radius `r > 0` contains a point outside both quadrants.
Take `(−r/2,y+r/2)` if `y ≥ 0`, or `(r/2,y)` if `y < 0`.
Thus the left and right open half-planes separate the
nonempty interior.

For Exercise A.2.17, the supplied solution takes the
interior itself as one of the included open sets. Conversely,
each such open set lies in the interior by Exercise A.2.15(b).
This completes the removal of the Basic Analysis I dependency
from the Guide's §A.2 modules.

Definition A.3.1 applies Definition A.1.10 to the range of
the sequence. The same center and bound work for all terms
and for every point of the range. In `IsSubsequence`, Lean
index `i` denotes the Guide's term `i + 1`. Strict increase
of the index map amounts to comparing each index to the
next one, as on p. 246.

Definition A.3.2 uses the strict inequality on p. 246 and
includes the term at the threshold index. The proof turns
a positive tolerance into a ball about the proposed limit.
In reverse, a ball contained in a given neighborhood supplies
a single tail lying in that neighborhood.

On p. 246, lines 16–17, convergence means that there is a
limit. The supplied proof `divergence_iff_every_tail_fails`
negates Definition A.3.2. For each proposed limit some fixed
positive tolerance fails at arbitrarily late indices. In
reverse, this contradicts the tail for that tolerance.

For Figure A.8 the supplied sequence realizes the indicated
ball memberships on the real line. Lean index `n` denotes
term `n + 1`. Use `1/(n + 1)` at the second term and from
the seventh onward, and `n + 2` elsewhere. For each tolerance
choose a sufficiently small reciprocal and start the tail
at the later of its index and six.

Proposition A.3.3 follows Lebl's choice of half the tolerance
for each proposed limit. Use the larger threshold to obtain
one term satisfying both estimates. The triangle inequality
bounds the distance between limits by less than every positive
tolerance, including that distance itself if it were positive.

Lebl leaves Proposition A.3.4 to Exercise A.3.1. The supplied
proof takes the limit as center. A radius of one bounds the
tail, and induction enlarges the radius by successive maxima
to cover the earlier terms. The exercise refers to this proof.

For Proposition A.3.5 and Exercise A.3.2, take the real
sequence of distances to the proposed limit. Its terms are
nonnegative, so their absolute values are the same distances.
Conversely, once the absolute value of a termwise upper bound
falls below the tolerance on a tail, so do the distances.
The exercise links to this supplied proof.

For Proposition A.3.6 the supplied solution of Exercise A.3.3
first proves by induction that a strictly increasing index
map sends each position to at least that position. The same
threshold therefore works for the subsequence. In part (ii),
a threshold `M` for the tail starting at the Guide's term
`K + 1` gives threshold `M + K` for the whole sequence.

For Example A.3.7 the supplied proof uses the metric of
Example A.1.6. Each pointwise absolute difference is bounded
by the supremum distance. Conversely, use the simultaneous
estimate in Definition B.1.2, to which Lebl points on p. 247,
with half the tolerance. Taking the supremum gives a weak
bound by half the tolerance, enough for strict inequality.

The supplied solution of Exercise A.3.4(a) uses Exercise A.1.2.
Truncation at one is increasing, nonnegative, and zero only
at zero. If either summand reaches one, its truncated value
bounds the truncated sum. Otherwise neither summand changes,
so subadditivity follows in both cases.

For Exercise A.3.4(b), use the tolerance `min(1, ε)` in the
truncated metric. The constant one cannot fall strictly below
that tolerance, so the ordinary distance must. In reverse,
the truncated distance never exceeds the original one. This
supplied argument works for each proposed limit.

Exercise A.3.4(c) uses the positive integers as the supplied
example. Their truncated distances from zero are at most one.
By part (b) any convergent subsequence would converge in the
ordinary metric and be bounded by Proposition A.3.4. Yet
each selected index is at least its position, so a term can
exceed the sum of any proposed center and radius.

The supplied proof of Exercise A.3.5 allows any injective
index map. For a fixed tolerance take the preimage of the
finite set of indices before the threshold. It is finite by
injectivity. Past an upper bound for that preimage every term
of the reindexed sequence satisfies the required estimate.

The supplied solution of Exercise A.3.6 takes tolerance one
in Definition A.3.2. Every term from the resulting threshold
`K` onward equals the limit because distinct points are at
distance one. In particular each such term equals the term
at `K` itself.

Exercise A.3.7 uses all rational tuples. This family is
countable since only finitely many coordinates are involved.
Given a point and a radius, use Exercise A.2.10 to place
a box inside the ball about the point. Choosing one rational
in each interval gives a member of the family inside the
ball. Proposition A.2.21 proves density, completing the
supplied argument.

The density equivalence on p. 247 uses Lebl's shrinking
balls from Proposition A.3.12 on p. 249. The argument here
uses Proposition A.2.21 directly. Take a term in the ball
of radius `1/(n + 1)` for each Lean index `n`. Conversely,
a tail lying in a prescribed ball supplies a point of the
set in the ball.

For the opening definition of Exercise A.3.8, assign the
coordinate `x/(1 + |x|)` to each real point and the coordinates
`−1` and `1` to the two infinities. The supplied verification
checks all four displayed cases by taking the absolute
difference. This interpretation gives symmetric values for
the reversed pairs and zero at each endpoint paired with
itself, which the text leaves implicit.

For Exercise A.3.8(a), the supplied solution computes
`1 − |t| = 1/(1 + |x|)` at the coordinate of any finite
point `x`. This is positive, and `t/(1 − |t|)` recovers `x`.
The coordinates `−1` and `1` recover the infinite endpoints.
The map is therefore injective, so Example A.1.2 gives all
four conditions for the distance to be a metric.

The supplied solution of Exercise A.3.8(b) chooses a natural
number `k` with `1/(k + 1) < ε`. On the tail with `xₙ ≥ k`,
the coordinate is nonnegative. The identity from part (a)
gives distance `1/(1 + xₙ)` to the upper endpoint. This is
at most `1/(k + 1)`.

For Exercise A.3.8(c), convergence to a finite point in the
extended metric is ordinary convergence of the compressed
coordinates. The supplied proof applies the real quotient
limit law to the coordinate and its inverse. The forward
denominator is positive everywhere. For the inverse, part (a)
shows that `1 − |t|` is positive at the proposed finite image.

For Exercise A.3.9, Proposition A.3.6 shows that the first
subsequence itself suffices in the forward direction. For
the converse, suppose a fixed tolerance fails on every tail.
After each selected index, choose a later one whose term is
still outside the ball. No further subsequence can meet the
limit condition for this tolerance. This gives the supplied
proof by contradiction.

Proposition A.3.8 uses the two estimates proved on p. 248.
For positive dimension use the largest coordinate threshold
at tolerance ε/√n, as in Lebl's proof. The zero-dimensional
case follows from the empty sum. The existing coordinate
bounds and the proof assembling a tuple from coordinate
limits now use the Guide's own metric and limit results.

Example A.3.9 applies Proposition A.3.8 in dimension two.
The distance formulas in Examples A.1.4 and A.1.5 identify
the distance between complex numbers with the distance
between their pairs of real and imaginary parts.

For the maximum in the opening lines of Exercise A.3.10,
the supplied proof chooses an index with the largest absolute
difference and checks both distance bounds. Positive dimension
ensures the list has an entry. This identifies the displayed
formula for d″ with the product distance on real tuples.

Exercise A.3.10(a) asks for the two constructions from
Exercise A.1.3. The supplied induction separates the first
coordinate and equips the remaining tuple with its metric
from the preceding step. Addition gives the sum of the
absolute differences. Taking the maximum gives the product
distance, with the empty tuple as the initial case.

For Exercise A.3.10(b), the supplied proof takes one threshold
for all the coordinates at tolerance ε/(n+1). Their absolute
errors then sum to less than ε. The maximum is at most the
sum, and convergence in the maximum distance gives convergence
in each coordinate. Proposition A.3.8 completes the cycle.

Proposition A.3.10 follows the proof on p. 249. An open
neighborhood of the limit contains a ball about it, so it also
contains a tail of the sequence. Conversely, apply the given
neighborhood condition to each open ball of positive radius.

Proposition A.3.11 uses Lebl's contrapositive argument.
If the limit belongs to the open complement, Proposition
A.3.10 puts a whole tail there. Its first term already
contradicts membership of every term in the closed set.

Proposition A.3.12 uses the same shrinking balls as the
density statement on p. 247. The shared construction on
p. 249 applies Proposition A.2.21 and keeps the explicit
radius `1/(n + 1)` in Lean. For the reverse implication left
as Exercise A.3.11, apply Proposition A.3.11 to the closure,
which is closed and contains every term. The exercise
references this direction of the proposition.

For Exercise A.3.12, the supplied counterexample uses the
discrete natural numbers. Keep zero and all numbers greater
than n in the nth open set. These sets decrease strictly and
intersect in the singleton {0}. The selected term n+1 lies
in its own set but never in the open neighborhood {0}.

For Exercise A.3.13 the supplied proof applies Proposition
A.3.10 to the open complement if the limit lies there.
All visits to the closed set would precede the resulting
tail, contradicting the infinitude of their indices.

In Exercise A.3.14, all terms are in the union, so the
supplied proof puts the limit in its closure by Exercise
A.3.11. If the limit lay in the kth open set, every term
from some index M onward would be in that set. Taking
n = max(k, M) puts the nth term in the nth set, contrary
to its prescribed position in the next layer.

The opening remark on p. 231 says that metrics do not cover
all kinds of limits. As a supplied illustration, take all
real functions on a nondegenerate segment. Unit spikes at
distinct sites tend pointwise to zero. At each positive
distance from zero, only finitely many sites could support
spikes at least that far away. The reciprocal thresholds
would then cover the segment by countably many finite sets.

Definition A.4.1 uses the same inclusive threshold for both
indices. To connect the definition to Lean's Cauchy condition,
the supplied verification takes a tail inside a set of close
values. In reverse, the image of that tail is itself a set in
the sequence filter with all pairwise distances below ε.

Proposition A.4.2 follows Lebl's argument on p. 250.
Take the threshold for convergence within ε/2 of the limit.
The triangle inequality through the limit bounds the distance
between any two terms of this tail by less than ε.

Definition A.4.3 expresses completeness using sequences.
For the supplied comparison with Lean's definition, choose
a set in the Cauchy filter at each reciprocal tolerance,
then take the nth term in the intersection of the first n+1
sets. This sequence is Cauchy. Its limit is a limit of the
filter by the triangle inequality at tolerance ε/2.

Proposition A.4.4 (proposition_A_4_4, p. 250) now uses
the Guide's own Cauchy and completeness criteria. The
square root estimate in Proposition A.3.8 gives the same
Cauchy tail for each coordinate. Real completeness gives
the coordinate limits, which Proposition A.3.8 assembles
into the Euclidean limit. This removes the last dependency
of AppendixA/Compact.lean on Basic Analysis I.

For the example after Proposition A.4.4 the supplied details
use Lebl's reciprocals, indexed in Lean by `1/(n + 1)`.
Their real limit is zero. The Cauchy inequalities carry over
to (0,1] unchanged. A limit there would also be a real limit,
contradicting uniqueness because the interval excludes zero.

The supplied proof of Proposition A.4.5 follows the suggestion
on p. 250. Pass to the ambient Cauchy sequence, take its limit
by completeness and apply Proposition A.3.11 to see that the
limit lies in the closed subspace. The subspace distance is
unchanged. Exercise A.4.1 references this proof.

Example A.4.6 cites Corollary B.1.8 on p. 269, whose proof
is Exercise B.1.10. The supplied proof treats the closed
interval directly. Take pointwise real limits and pass the
uniform Cauchy inequalities to the limit with half the
tolerance. The three ε/3 bounds of Theorem B.1.7 then give
continuity. Example A.3.7 gives convergence in the uniform
distance. This argument uses no import from Appendix B.

Definition A.4.7 and the open cover terminology on p. 251
use open sets in the ambient space. To compare Lebl's
criterion with Lean's filter definition, the supplied proof
chooses a point missed by each finite family if no finite
subcover exists. In the other direction, a filter on the
set with no cluster point there gives a cover by complements
of closures of filter members. A finite subcover contradicts
the nonempty intersection of those members with the set.

Example A.4.8 uses Lebl's expanding symmetric intervals on
the line and the intervals (1/n, 1 − 1/n) starting at n = 3
on (0,1). An endpoint of a containing member escapes each
finite family. One member covers the singleton. For the
forward reference to Example A.4.12, apply that example's
compactness conclusion directly.

For Exercise A.4.2 the supplied proof repeats the singleton
argument of Example A.4.8 at each point. The selected indices
form a finite set, empty when the given set is empty.

Exercise A.4.3(a) asks for a direct proof from the definition.
The supplied cover consists of open rays with reciprocal
endpoints. Every reciprocal lies to the right of a smaller
one, and any finite subfamily misses the endpoint of a ray
containing it, as in Example A.4.8.

Exercise A.4.3(b) also calls for the open cover definition.
The supplied proof reuses the real limit of the reciprocals
from p. 250. A cover member containing zero contains a tail
by Proposition A.3.10. Adjoin a member for each earlier term.

For Exercise A.4.4(a), the supplied proof applies the finite
subcover criterion to each compact set. The finite union of
the chosen index sets gives a subcover of the full union.
This argument also applies to the empty family.

The supplied example for Exercise A.4.4(b) uses all real
singletons. Each is compact by Exercise A.4.2. Their union
is the real line, which is noncompact by Example A.4.8.

For Proposition A.4.9 the supplied counterexample concerns
boundedness. By Exercise A.4.2 the empty subset of the empty
metric space is compact. Definition A.1.10 requires a center
in that space, so the choice of a point at the start of the
printed proof can fail. The unrestricted claim remains open.

The corrected Proposition A.4.9 follows both covers on
pp. 251–252. First fix a center and select finitely many
integer-radius balls. A single ball contains them all.
The closedness argument works even in an empty space.
At a missing closure point use the complements of closed
balls of radius 1/n. Each finite family misses a point of
the set in a sufficiently small ball. Both cover records
reference these steps of the proof.

In the open interval example on p. 252 the entire subspace
is relatively closed and lies within distance 1/2 of its
midpoint. Restrict the cover from Example A.4.8 to see that
it is noncompact. For incompleteness the supplied proof drops
the initial term 1 from the reciprocal sequence on p. 250.
The remaining terms have the same real limit zero.

For the next example on p. 252 the supplied proof follows
the hint in Exercise A.4.9 on p. 256. On any segment with
a < b, start the peak at b and halve its distance from a at
each step. Each continuous tent lies between zero and one,
reaches one and vanishes at every later peak. Thus their
uniform distances from zero and from each other are one.
No finite family of open balls of radius 1/2 covers them.
Example A.4.6 supplies completeness. The restriction a < b
matters, since a one-point segment gives just the real line.

The sequential compactness definition on p. 252 uses the
Guide's subsequences and limits. The supplied verification
writes a subsequence by its strictly increasing index map
and recovers the selected terms from that map. Both forms
retain the requirement that the limit belong to the set.

Lemma A.4.10 follows Lebl's contrapositive argument on p. 253.
Select a failing center at each reciprocal radius. Near each
point of the set, the half-radius inclusion of Figure A.10
excludes all sufficiently late centers. This rules out a
subsequence converging to any point of the set. The two
intermediate claims reference these steps of the proof.

In the example on p. 253 (p253_l33), Lebl splits each
unit interval at its midpoint to find a cover member for
the half-radius ball. The supplied proof for the second
cover doubles both the center and the test point. A ball
about 1/4 of radius greater than 1/4 contains both 0 and
1/2, which cannot lie together in any one of the rescaled
open intervals.

Theorem A.4.11 (theorem_A_4_11, pp. 253–254) follows both
of Lebl's constructions. A finite union of balls with finitely
many visits misses an index. At the resulting recurrent point,
choose successively later visits at reciprocal radii and apply
Proposition A.3.5. Conversely, use Lemma A.4.10 and Figure A.11
to select a point missed by the cover members chosen so far.
If the process never stops, its separated sequence has no
Cauchy subsequence. By Proposition A.4.2 this precludes the
convergent subsequence promised by sequential compactness.
The five intermediate claims share this proof in OpenCovers.
Its declarations precede Example A.4.8 for the forward
reference on p. 251.

Example A.4.12 (example_A_4_12, pp. 254–255) applies
Bolzano–Weierstrass to a sequence in a closed interval.
Both endpoint inequalities hold at the subsequence limit.
Theorem A.4.11 then gives compactness. The supplied proof
of the cited real sequence theorem (p254_l49) generalizes
the monotone subsequence argument first used in Example
A.4.8 to any sequence bounded about a point.

Proposition A.4.13 (proposition_A_4_13, p. 255) uses the
closedness argument of Proposition A.4.9, which works even
in an empty space, and Proposition A.2.11 to identify the
relative and ambient readings. Theorem A.4.11 supplies a
subsequence converging in the compact set. Proposition
A.3.11 puts the limit in the closed subset, so Theorem
A.4.11 gives compactness of the subset.

Theorem A.4.14 (theorem_A_4_14, p. 255) follows Lebl's
Heine–Borel argument. On the real line use Bolzano–Weierstrass
directly. In the plane extract for the first coordinate, then
refine for the second and use Proposition A.3.8. The supplied
extension to arbitrary dimension inducts over a finite set
of coordinates. Each refinement preserves the earlier limits
by Proposition A.3.6. Proposition A.4.13 gives compactness of
the closed subset of the box. Exercise A.4.5 references this
direction of the equivalence.

Proposition A.4.15 (proposition_A_4_15, pp. 255–256) uses
Lebl's contrapositive. If the intersection is empty, select
a finite subcover of the first set by the open complements.
An upper bound for its indices gives an empty term. Taking
the supremum in the natural numbers also covers the case
of an empty subcover. Only the last step needs nonemptiness
of all the sets.

Example A.4.16 (example_A_4_16, p. 256) now has a supplied
proof within the Guide. A Cauchy tail for tolerance one is
constant. Open unit balls are singletons, so they show that
each complement is open and a compact subset must be finite.
The bound uses a center in the infinite space. Every smaller
positive radius gives a ball contained in whichever cover
member contains the center. Exercise A.4.6(a,b) references
the completeness and compactness arguments, which do not
require the space to be infinite.

Remark A.4.17 (remark_A_4_17, p. 256) has a supplied proof
from the finite subcover criterion and Proposition A.3.10.
For the distinction about Cauchy sequences, restrict the
metric of Exercise A.3.8 to finite points. Its finite limits
agree with ordinary limits. A point with no suitable ball
would yield a sequence of counterexamples at reciprocal
radii, so the open sets also agree. The natural numbers
approach the missing upper endpoint in the compressed
coordinate. They are Cauchy in this distance and have no
real limit.

The supplied proof of Exercise A.4.7 (exercise_A_4_7, p. 256)
uses Theorem A.4.11 to find a subsequence with a limit in
the compact set. Choose one selected term far enough along
both tails and split the tolerance equally in the triangle
inequality. The subspace distances are the ambient distances,
so the argument needs no completeness of the ambient space.

For Exercise A.4.8 (exercise_A_4_8, p. 256), compression
embeds the line in [−1,1]. Inclusion gives the other
injection, so Schröder–Bernstein provides a bijection. The
supplied proof measures distances between the images and
uses Proposition A.2.10 to represent each transported open
set by an ambient open set. Example A.4.12 supplies a
finite subcover whose indices work on the line.

The supplied solution of Exercise A.4.9 (exercise_A_4_9,
p. 256) uses the hint with tents centered at successive
reciprocals. Their heights and pairwise distances are one.
The range is closed because every convergent sequence in
it has a constant tail. The tents themselves have no Cauchy
subsequence. Proposition A.4.13 therefore rules out compactness
of the entire closed unit ball.

For Exercise A.4.10 (exercise_A_4_10, p. 256), the supplied
proof uses the three values at 0, 1/2 and 1 to bound each
coefficient in absolute value by eight. The compact box
argument from Theorem A.4.14 gives a subsequence of triples
converging in Euclidean distance. Three times that distance
bounds the uniform error, so the limiting polynomial lies
in the closed unit ball. This includes all lower degrees.

For Exercise A.4.11 (exercise_A_4_11, p. 256), the supplied
proof uses finite covers by balls of radius 1/(2(n+1)).
At each step one ball contains infinitely many of the
remaining terms, counted by index. Choose a later index
from each successive infinite set. Nestedness gives the
Cauchy estimate, completeness gives a limit and closedness
keeps it in the set. The converse takes a finite subcover
at the prescribed radius. The centers may lie anywhere
in the ambient space.

For Exercise A.4.12 (exercise_A_4_12, p. 257), take the open
interval of radius 1/k at each positive integer k. No other
interval contains k. Once 1/k falls below the proposed
radius, the ambient ball contains the right endpoint of
the only candidate, ruling out a uniform radius. Lemma
A.4.10 then rules out sequential compactness.

The supplied solution of Exercise A.4.13 (exercise_A_4_13,
p. 257) puts the bounded sequence in the compact box from
the proof of Theorem A.4.14. Theorem A.4.11 then gives a
subsequence with a limit in that box.

For Exercise A.4.14 (exercise_A_4_14, p. 257), the supplied
proof uses both directed distances from Exercise A.1.5.
Every nonempty compact set provides a center for the bound
in Proposition A.4.9. A point outside the other compact set
has an open ball missing that set. This contradicts zero
Hausdorff distance. Reversing the roles gives equality.
The final equivalence is also stated for the original sets
without any extra boundedness hypothesis.

The supplied proof of Exercise A.4.15 (exercise_A_4_15,
p. 257) takes the closure of the range of a Cauchy sequence
without a limit. A ball contains the tail. Enlarging it to
a closed ball containing the initial terms bounds the whole
closure. If the closure were compact, Exercise A.4.7 would
give convergence there, hence also in the ambient space.

The supplied solution of Exercise A.4.16 (exercise_A_4_16,
p. 257) applies Theorem A.4.11 on both sides. The sequence
in the subspace and its image in the ambient space have
the same distances to the selected limit. The same indices
and tail bounds therefore give convergence in either space.

For Exercise A.4.17 (exercise_A_4_17, p. 257), the supplied
proof chooses points of the set within reciprocal distances
of successive terms of a sequence in its closure. Exercise
A.3.11 places the selected limit in the closure. The triangle
inequality transfers convergence to the original terms at
the selected indices. The printed version assumes a complete
space. The proof establishes the same criterion for every
metric space and retains the printed version as a corollary.

Definition A.5.1 (definition_A_5_1, p. 257) is formalized
in ContinuityCriteria. The supplied comparison with Lean's
definition takes the preimage of a ball about the image
point. In the other direction a ball inside the given
target neighborhood supplies the required source ball.

For the second clause of Definition A.5.1 (p257_l27,
p. 257), the supplied comparison uses the neighborhood
criterion for openness of preimages. The general topological
equivalence gives the printed metric formulation by applying
the first clause at every point. The radius can depend
on the point as well as the tolerance.

Six literal items remain open. The claim on page 235, Exercise A.2.9 and
Proposition A.4.9 need a nonempty ambient space for a center bound.
A.5.6 needs two nonempty factors to obtain a minimizing pair. The
claim on page 265 and A.5.22 need the cluster point in the domain
before the function can be evaluated there.

Appendix B covers §§B.1–B.3: convergence and interchange of limits,
parameter integrals, and real multivariable differentiation through
the inverse function theorem. Its 38 exercise headings (15, 10, 13)
give 67 exercise records (18, 16, 33). All have drafts or direct
references.

The page 272 counterexample repeats x² sin(1/x): its derivative takes
the values −1 and 1 along reciprocal multiples of π tending to zero.
For the page 274 example, each positive-area block of a partition has a
point off the middle segment, so lower sums vanish, and a strip of width
2ε around the segment bounds an upper sum by 2ε.

Six source items remain open. The continuous-map extension on page 268
needs a domain qualification; a metric domain works, an indiscrete one
does not. Page 272 cannot retain a C¹ conclusion after dropping
derivative continuity. Lemma B.3.8 needs distinct ordered endpoints.
These three have corrections and counterexamples. B.3.18 has two open
global polynomial inverse questions (real and complex) and an unsupported
claim of counterexamples from dimension three onward under the **constant**
nonzero Jacobian condition. Local inverse germs and the scalar polynomial
case are separate drafts.

Appendix C records the scalar, set, map and limit conventions on page
294. It distinguishes a frontier from its positive traversal, a fibre
from an inverse value, and restriction from point evaluation. The
sequence limit draft relates positive indices to the shift used in
Appendix A. There are no exercises or open records in this appendix.

**Book coverage:** All 607 source exercise headings match the manifest.
Their 771 exercise records comprise 642 implemented, 116 referenced
and 13 open. Those 13 affect distinct headings, leaving 594 headings
with no open exercise part. The remaining 24 open records concern other items,
including the boundary and covering results and the global inverse
questions described above. Corrections do not close the original items.

The source pass ends here. Page 295 is further reading, pages 296–300
the index and pages 301–304 the notation list. There is no further
chapter or appendix.
