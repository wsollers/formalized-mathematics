# Tasty Bits of Several Complex Variables: coverage

**Build status**

Lake includes this book in the [default build](../../BUILD.md).
The build target for all 411 modules and the book aggregate is
`lake build Lebl.TastyBitsOfSeveralComplexVariables`. The
[issue register](coverage/issues.json) tracks the 82 source records
that remain open.

## Source inventory

Implemented entries contain an authored definition or proof. Referenced
entries reuse an existing result. The [manifest](coverage/manifest.json)
counts each source item once. Separately tracked supporting results,
including the two estimates for Theorem B.31, count as implemented
entries in their own right. Routine helper lemmas and aliases have
no separate entries.

| Unit | Reviewed scope | Implemented | Referenced | Open |
|---|---|---:|---:|---:|
| Chapter00 | Introduction and §0.1, PDF/printed 5–12 | 66 | 5 | 0 |
| Chapter01 | Holomorphic functions in several variables, §§1.1–1.6, PDF/printed 13–46 | 254 | 8 | 3 |
| Chapter02 | Convexity and pseudoconvexity, §§2.1–2.6, PDF/printed 47–103 | 346 | 18 | 16 |
| Chapter03 | CR functions, §§3.1–3.4, PDF/printed 104–129 | 167 | 5 | 11 |
| Chapter04 | The ∂̄ problem, §§4.1–4.6, PDF/printed 130–156 | 206 | 5 | 17 |
| Chapter05 | Integral kernels, §§5.1–5.3, PDF/printed 157–166 | 122 | 2 | 0 |
| Chapter06 | Complex analytic varieties, §§6.1–6.8, PDF/printed 167–202 | 279 | 17 | 10 |
| AppendixA | Basic notation and terminology, PDF/printed 203 | 3 | 11 | 0 |
| AppendixB | Results from one complex variable, PDF/printed 204–215 | 148 | 13 | 5 |
| AppendixC | Differential forms and Stokes, PDF/printed 216–224 | 164 | 3 | 9 |
| AppendixD | Algebra, PDF/printed 225–228 | 55 | 3 | 1 |
| AppendixE | Real analysis, §§E.1–E.3, PDF/printed 229–235 | 93 | 17 | 7 |
| **Total** | **371 of 371 exercise headings** | **1903** | **107** | **79** |

## Chapter00

All eight pages reviewed, including the continuation of the derivative
estimates. There are three numbered theorems and no exercise headings,
subparts or solution lists in this unit. The drafts cover complex and real
coordinates, smoothness, holomorphy and Wirtinger calculus, the two maximum
principles, harmonic conjugates and the higher-dimensional contrast, the
disc formulas, uniform series bounds, coefficients, derivatives and compact
convergence.

[Continuous partial derivatives](Chapter00/Foundations.lean) on p. 6
(`p006_l46`) now have a proof within this book. Change one coordinate
at a time. The mean value theorem bounds each linearization error by
the variation of the corresponding partial derivative times the
coordinate increment. Summing gives the real differential. Induction
on the order and separation into real and imaginary components give
the criterion for complex-valued functions.

[Theorem 0.1.1](Chapter00/Jordan.lean) on pp. 8–9
(`theorem_0_1_1`) has a supplied proof of the Cauchy integral formula
for a positively oriented piecewise smooth Jordan boundary. Following
Lebl’s reference to Green’s theorem, integrate the compactly supported
plane formula of Chapter 4 along the path and exchange the integrals.
The resulting area integral is weighted by the winding number. To see
why an exterior point cannot have the interior index, equal indices
would give a logarithm of the ratio of the two linear factors on the
trace. Extending that logarithm would produce a nonvanishing plane map
of index one on a large circle, which is impossible.

For data continuous on the closure, cover the boundary by discs whose
total radii stay bounded. Smooth cutoffs replace the function near each
center by its boundary value. The area integral of the barred derivative
is bounded by a constant times the oscillation on the doubled discs.
The oscillation tends to zero, so the original boundary integral
vanishes. Apply this result to the divided difference. The separate disc
argument and estimates remain independent of this proof.

## Chapter01

All 66 exercise headings are accounted for, including the 12 lettered
parts under five headings. The 75 exercise records count those parts
individually and separately record a correction and counterexample to
Exercise 1.5.10. No extra headings are counted for those two records.

The drafts cover local boundedness and coordinate derivatives, polydisc
integrals, Taylor and Laurent expansions, compact convergence, continuation,
Jacobians and implicit functions, proper maps, automorphisms, extension,
zero sets and injectivity. The plane mapping argument uses a normal family
maximizing separation of two points. The group comparison uses square roots
of involutions, independently of the proper-map obstruction.
For the Fatou–Bieberbach example the draft linearizes a polynomial
automorphism at zero and extends the coordinates to its attracting basin.

[Hartogs’s theorem on separate holomorphy](Chapter01/Separate.lean)
(`p014_l45`) is cited without proof in the footnote to Definition 1.1.2
on p. 14. The supplied proof fixes one coordinate and uses induction on
the remaining variables. Baire’s theorem gives a uniform bound on a
smaller product neighborhood near the chosen point. To reach the
point itself, expand along complex lines from the smaller neighborhood.
Cauchy’s estimates give a common exponential bound on the scaled
coefficients and a stronger pointwise bound. Taking roots permits
dominated convergence on the parameter circle. Poisson comparison
from §2.4 then gives a geometric majorant on an entire neighborhood
of the chosen point.

**Open:** The global quotient theorem for meromorphic functions on
domains (p. 27) remains unproved. Two assertions fail in their
stated generality. The relative compactness reformulation on p. 33
needs separation hypotheses, and
Exercise 1.5.10 needs connectedness. The drafts include counterexamples
and versions for Hausdorff spaces and bounded domains, respectively.

## Chapter02

The 380 records cover all 122 exercise headings, including 32 lettered
parts under 13 headings. The 159 exercise records also distinguish separate
claims, corrections and counterexamples. Of those records 146 have proof
drafts, four reuse other results and 9 are open.

The drafts distinguish continuation on a common patch from extension on
the entire original set. They include Hartogs figures and the triangle,
tangent spaces and curvature under changes of defining equation, harmonic
comparison, holomorphic pullback, disc deformation and the four Hartogs
criteria. The Cartan–Thullen argument uses the rotated polydisc and
multi-index Cauchy estimates from the text. For complete
Reinhardt domains the drafts relate logarithmic convexity, a single power
series, domains of holomorphy and Hartogs pseudoconvexity.

The [scaling hint for Exercise 2.6.19](Chapter02/Reinhardt.lean) on
p. 102 (`p102_l56`) remains open as false. The existing counterexample
uses a zero product. The new proof (`p102_l56_corrected`) identifies
exactly when the hint works. If every coordinate with positive weight
is nonzero, divide the threshold by the product to get a factor above
one. Otherwise a zero coordinate has a positive rounded exponent for
every positive index, leaving just the constant term. A coordinate
of weight zero does not affect either case.

[Exercise 2.1.6(a)](Chapter02/Domains.lean) on p. 48 uses the
suggested principal root. On the closed right half-plane the real
part of the reciprocal root is at least half its modulus. The
exponential therefore decays faster than every power, even after
repeated differentiation. A norming functional takes the prescribed
boundary point to one. Along that radius any analytic continuation
would have to vanish to infinite order without vanishing nearby.

The [rotated polydisc](Chapter02/CartanThullen.lean) in Figure 2.17
(p. 100, `p100_l12`) uses a unitary frame with one axis along the
displacement from a hull point to a nearer boundary point. Enlarge
all moduli of this axis vector by one common positive amount. By
continuity its corner is still inside the available Euclidean radius.
The translates of the closed box over the closure of K form a compact
subset of the domain.

The [Cauchy estimates](Chapter02/CartanThullen.lean) on pp. 100–101
(`p100_l41`) use one bound per function on the compact union of closed
translates. The hull inequality transfers the estimates for all mixed
derivatives to the hull point. The geometric series in the coordinate
ratios gives absolute convergence in the rotated box. Chapter 1 gives
normal convergence on compact sets and agreement on a smaller box
common to all functions. Theorem 2.6.3 (i) ⇒ (ii) now applies this
continuation at the boundary point selected in Figure 2.17.

The [Hartogs figure integral](Chapter02/Hartogs.lean) on pp. 49–50
(`p049_l35`) runs once around each axial circle. The proof differentiates
under each integral using Chapter 1, recovers the data on the thin arm
by Cauchy's formula and uses uniqueness along transverse lines. For
Theorem 2.1.4 the proof takes every radius a < c < 1. With two axial
variables a point can have one modulus below a and another above c
while lying outside the thin arm. One fixed box then leaves a gap.
The integrals for different radii agree on their overlaps by the same
uniqueness argument.

[Exercise 2.1.10](Chapter02/Hartogs.lean) on p. 51 uses a quadratic
change of coordinates centered at an arbitrary point of the real
plane. Both arms of the figure avoid the plane. The filled bidisc
contains the chosen point and agrees with the data on every fibre
with nonreal first coordinate. Limits from these fibres give a single
extension, holomorphic near every point of the plane.

[Exercise 2.1.12(b)](Chapter02/ThinSets.lean) on p. 51
(`exercise_2_1_12_b_counterexample`) has a supplied counterexample
to the assertion about the given factors. Multiply both coordinates
by exp(z₁z₂) on punctured two-space. The quotient is still z₁/z₂,
and there are no common zeros. On the lines (1,w) and (w,1) the
respective factors are exp(w), which cannot be polynomial by the
differential equation on p. 6.

[Rationality in Exercise 2.1.12(b)](Chapter02/ProjectiveQuotients.lean)
on p. 51 (`exercise_2_1_12_b_corrected`) has a supplied proof for
every open set meeting every complex direction. Restrict to lines through
a regular point. On a generic line the quotient is meromorphic, and a
regular direction gives a finite limit at infinity. Clear the finitely
many poles and apply Liouville to successive difference quotients. The
resulting rational function gives a recurrence for the homogeneous terms
of the Taylor expansion on p. 37. Baire's theorem lets one choose the
direction away from the exceptional sets for all possible degrees.
Elimination then gives polynomial coefficients in the direction. Continuing
the identity along the lines gives polynomial representatives on the
original open set, even when that set is disconnected. The assertion
about the given factors remains open as a source error.

[Example 2.1.6](Chapter02/ThinSets.lean) on p. 52 exchanges Im z₁
and Re z₂. This real-linear involution preserves the squared Euclidean
norm and identifies the complements. Exercise 2.1.10 gives extension
on the first side. On the second side Exercise 2.1.4 applies to a
line times a punctured line. Any continuation of 1/z₂ from a patch
would still satisfy z₂ F = 1 throughout its connected open set.

[Exercise 2.1.15](Chapter02/CartanThullen.lean) on p. 52 takes the
slit condition on z(1−i|w|²). The logarithm of that product minus the
logarithm of the second factor is locally a branch of log z. Restricting
to a w-slice rules out simultaneous extension by Remark 2.1.3. The
vertical discs over −1+it for t decreasing to zero give the common
continuation patch by Theorem 2.1.7.

[Exercise 2.6.2](Chapter02/HullExamples.lean) on p. 99 now identifies
the entire planar hull. The proof carries out the approximation step
in the Runge hint for simple poles. In the uniform closure of the
holomorphic restrictions to K, the coordinate spectrum contains the
hull and has boundary in K. Reciprocal functions exclude every point
outside the domain from this compact spectrum. A component meeting
the hull away from K must therefore be relatively compact. The maximum
principle fills every such component. The same compact enclosure for
the closure of any relatively compact set gives holomorphic convexity.

The [counterexample to Exercise 2.1.16](Chapter02/CartanThullen.lean)
(p. 53, `exercise_2_1_16_counterexample`) uses the open parameter
disc as printed. The first coordinates z(1−z) and z(1−z)² tend to
zero at 1. The third coordinate z(exp(−i log(1−z))−1) vanishes
on a sequence approaching 1 and excludes circles on either side
of each return. A continuous test on the image separates a return
from the origin for every polydisc of radius below one half. The
printed connectedness claim remains open as false.

The supplied proof of [Exercise 2.1.17](Chapter02/CartanThullen.lean)
(p. 53, `exercise_2_1_17`) keeps the points of one approximating
disc in the agreement patches of Theorem 2.1.7. Injectivity on the
closed disc and compactness make nearby image points correspond to
nearby parameters. A short parameter segment carries agreement from
one center to the next, and the identity theorem on the intersection
of two balls gives compatible local functions. The shrunk balls cover
the whole limiting image. Those centered on the rim lie inside the
original open set and give one neighborhood of agreement.

The [smooth division proofs](Chapter02/SmoothDivision.lean) give the
coordinate graph criterion, the local quotient by a regular equation
and the description of point derivations on smooth functions. They
use joint smoothness and compactness to differentiate an integral over
a segment at every order. The [global equation](Chapter02/GlobalDefiner.lean)
combines oriented local equations by a smooth partition of unity.

The [boundary calculations](Chapter02/BoundaryExamples.lean) relate the
unit normal to the tangential Hessian. A cubic graph shows that weak
convexity can fail arbitrarily near an inflection point. Strong convexity
fails at the four axial points of the quartic ball and only at the origin
of the radial quartic graph.

The [normal graph](Chapter02/NormalGraph.lean) in Proposition 2.2.9 uses
the tangent plane and the inward unit normal as coordinates. Differentiating
the graph equation gives the horizontal tangent plane. A second differentiation
identifies the positive factor relating the two Hessians in Exercise 2.2.9.
The Taylor calculation checks the value and both derivatives of the remainder.

In Exercise 2.2.10 both signs force the graph Hessian to vanish throughout
a small ball. Its first derivative is constant there, so the graph coincides
locally with the tangent plane. The proof allows each side to use its own
defining function.

The supplied proof of [Exercise 2.2.11](Chapter02/NormalGraph.lean)
(p. 62, `exercise_2_2_11`) normalizes half the horizontal Hessian.
Its diagonal signs are all positive by Exercise 2.2.9, so it is
linearly equivalent to the squared Euclidean norm. Rescaling only
the horizontal variables preserves the interior side of the graph.
The chain rule preserves all three vanishing jets of the remainder.

The supplied proof of [Exercise 2.2.12](Chapter02/Curvature.lean) (p. 62,
`exercise_2_2_12`) deduces boundary convexity from geometric convexity.
A negative second derivative along a tangent line would put both ends of a
short chord inside the domain while leaving its midpoint on the boundary.

The [converse](Chapter02/NormalGraph.lean) on p. 62 (`p062_l16`)
has a supplied proof. In a fixed graph chart the tangential curvature
condition gives a nonnegative Hessian at each nearby point. Two mean
value arguments along a radius put the graph above its tangent plane.
A segment in the closure joining interior points cannot first touch
the boundary. Its supporting functional would attain a local maximum
at contact and be constant on the line, contradicting strict support
at nearby interior points. For a fixed starting point, visibility is
therefore closed in the domain. Compactness of the parameter interval
makes it open, so connectedness gives every endpoint.

The [complexified tangent basis](Chapter02/Levi.lean) in §2.3 (p. 62,
`p062_l63`) now has a supplied proof. It gives each real coordinate field
a complex coefficient and inverts the change to Wirtinger coordinates.
The dual pairings from p. 16 identify the resulting basis vectors.

The [hypersurface tangent decomposition](Chapter02/Levi.lean) in §2.3
(p. 64, `p064_l103`) now has a supplied proof. The complexified defining
differential has a kernel of dimension 2n−1. Choose a transverse direction
whose rotation is tangent. Its two lifts have the same differential, so
their difference spans the line left over after splitting off both tangent
types. The proof checks that all three summands form a direct sum.

[Proposition 2.3.3](Chapter02/NormalGraph.lean) on pp. 65–66
takes the inward normal as the last imaginary axis. Rotate it by
−i to obtain the last real axis and choose an orthonormal basis
in the complex orthogonal complement. The real graph theorem gives
a smooth graph with zero value and differential at the origin.
In both types the last complex coordinate must vanish. In the
remaining complexified direction both real vectors are multiples
of the last real axis.

For [Remark 2.3.4](Chapter02/Levi.lean) on p. 66, the supplied proof
complexifies an arbitrary real tangent plane. Conjugation exchanges
the two types. The real dimension calculation therefore gives equal
complex dimensions. For the graph w = (Re z)² in complex two-space
the defining map is a submersion and the real tangent plane always
has dimension two. A nonzero complex tangent exists at the origin.
At (1,1) the two tangent equations force both components to vanish.

The [full Hessian calculation](Chapter02/Levi.lean) on p. 67
(`p067_l111`) checks all four blocks of the Wirtinger change of
basis. In this case the inertia law follows directly from the
orthogonality of the rows, each with squared norm one half.
Cycling the factors in the characteristic polynomial reduces
the calculation to halving the real Hessian. The sign multiset
therefore retains all three multiplicities.

The [linear change of variables](Chapter02/Lines.lean) on p. 68
(`p068_l14`) acts by the original matrix and its conjugate on the
two types. Pulling back both arguments of the full form gives star
congruence on the mixed block. For an invertible change, project the
positive eigenspace in one diagonalization onto the positive coordinates
of the other. Injectivity gives one dimension inequality and reversing
the change gives equality. Negating the forms treats negative eigenvalues.
The remaining eigenvalues are zero, so all three multiplicities agree.

The [horizontal Levi block](Chapter02/Lines.lean) on p. 69
(`p069_l11`) is computed in the given normalized graph coordinates.
The tangent equations force both parts of the last coordinate to
vanish. Restricting the Hessian to the horizontal inclusion gives
the matrix acting on the remaining coordinates of Proposition 2.3.3.

The [sphere chart](Chapter02/Cayley.lean) on p. 70
(`p070_l10`) puts an arbitrary chosen boundary point at the origin
by a unitary rotation followed by the Cayley map. The transformed
height is the squared Euclidean norm. Its mixed form restricts to
the standard inner product on horizontal tangents, so the Levi matrix
is the identity. Differentiating the local inverse gives an invertible
complex differential and carries strict positivity back to the sphere.

The [pure chain rule](Chapter02/Definers.lean) on pp. 70–71
(`p071_l03`) retains the term involving the second derivative of the
coordinate change. Choose a vector on which the complex extension
of the real differential takes value one. Adding the difference of
the target and original quadratic forms along this vector prescribes
the symmetric pure block and its conjugate. The first derivative is
the identity, so the inverse theorem gives local coordinates.

The supplied proof of [Exercise 2.3.12](Chapter02/Definers.lean)
on p. 71 (`exercise_2_3_12`) sets that target to zero. Both pure
blocks vanish, and the mixed block stays fixed. The smoothness
in the preceding discussion on p. 70 supplies the two derivatives.

The [mixed chain rule](Chapter02/Definers.lean) on pp. 71–72
(`p071_l207`) differentiates the product of the first derivatives.
Complex bilinearity cancels the second derivative of the holomorphic
map in the mixed block. An invertible differential transports the
positive and negative subspaces in both directions. For the radical,
pulling back each test vector preserves the vanishing of the pairing.

[Theorem 2.3.8](Chapter02/Transport.lean) on p. 72
(`theorem_2_3_8`) works on the two given coordinate neighborhoods.
The inverse maps transport closure membership, so the pulled-back
defining equation cuts out the correct frontier with the correct
interior sign. Definer independence and the mixed chain rule then
give all three inertia indices and both pseudoconvexity tests.

The supplied solution of [Exercise 2.3.13](Chapter02/Transport.lean)
on p. 72 (`exercise_2_3_13`) shears the unit ball in every dimension
at least two. Pulling back the radial equation proves smoothness and
the mixed chain rule gives a squared norm in the Levi test. The inverse
maps the closed ball to a compact set. The points with first coordinate
±1/2, second coordinate 1 and all other coordinates zero lie inside,
but their midpoint maps to the unit sphere.

The [last-coordinate change](Chapter02/NormalGraph.lean) on pp. 73–74
(`p073_l19`) uses the mixed row L directly, including L = 0. The
real part of 2L is the mixed row of the Hessian. Half the second
derivative in Re w gives a. The correction iaw² + 2iwLz has zero first
derivative. On the real tangent plane its imaginary part cancels
the terms involving Re w to second order. Solving again along the
imaginary axis recovers the graph and its interior side. Two
differentiations of the level equation identify the new Hessian,
so the Taylor remainder has vanishing derivatives through order two.

The supplied proof of [Exercise 2.3.14](Chapter02/Levi.lean)
(pp. 74–75, `exercise_2_3_14`) symmetrizes the pure matrices
in (2.2). Evaluating at z, iz and (1 + i)z separates the pure
and mixed quadratic values. Polarization recovers the entries,
and conjugating the expansion gives the stated reality conditions.

The [holomorphic quadratic shear](Chapter02/Levi.lean) on p. 74
(`p074_l20`) gives both directions of the coordinate change (2.3).
Its imaginary displacement cancels the two pure blocks. The real
displacement changes the argument of the remainder. Differentiating
the composition twice proves that the remainder still vanishes
through order two.

The [Hermitian normalization](Chapter02/Levi.lean) on p. 74
(`p074_l52`) realizes the sign form in Sylvester’s law explicitly.
Rescale each nonzero eigendirection by the inverse square root of
the absolute eigenvalue and keep the kernel fixed. Indexing by the
original eigenvalues retains multiplicities, and reversing the normal
negates the diagonal. This calculation is independent of the specific
Hessian change of basis on p. 67.

[Lemma 2.3.9](Chapter02/Cayley.lean) on pp. 73–75
(`lemma_2_3_9`) combines these three steps. After a unitary
change, a positive rescaling of the last coordinate normalizes
the first derivative and keeps the horizontal frame orthonormal.
The shear uses i times the pure Hessian, which equals twice i
times the holomorphic quadratic in (2.3). The remaining matrix
represents the original Levi form on that frame. Its positive
and negative eigenvalues index the two sums of squares, with all
coordinates retained. The chart has a local holomorphic inverse
and preserves the side of the boundary.

The supplied proof of [Narasimhan’s lemma](Chapter02/Transport.lean)
on p. 75 (`lemma_2_3_10`) uses the quadratic change from the hint to
Exercise 2.3.15. The [tangent calculation](Chapter02/Definers.lean)
eliminates mixed terms involving the final real direction while keeping
its positive square. Working directly on the defining equation avoids
the need to solve for a graph or diagonalize the Levi form. The local
inverse fixes the point, and the compact-sphere argument from
[Exercise 2.2.5](Chapter02/Curvature.lean) gives strict curvature
nearby on the same patch.

[Exercise 2.3.15](Chapter02/Transport.lean) on p. 75
(`exercise_2_3_15`) asks for exactly this proof and now refers
to the supplied construction of the coordinates.

The supplied proof of [Exercise 2.3.16](Chapter02/Transport.lean)
on p. 75 (`exercise_2_3_16`) uses the same tangent square for the
weak inequality. Conversely, the sum of the real second derivatives
on a complex tangent and its rotation is nonnegative in any convexifying
coordinates. Transport of the Levi test brings the inequality back to
the original boundary. The assertion concerns the given point.

The [contact discs](Chapter02/CompactHoles.lean) on p. 76
(`p076_l15`) now start with a negative Levi direction. After
removing the pure terms, the [second derivative test](Chapter02/Transport.lean)
on every rotation of the selected direction gives an entire punctured
closed disc inside the domain. This uses the quadratic step of the normal
form without diagonalizing the unused directions. The existing inward
translation calculation now applies on a local patch. Compactness of
the circle and the closed disc gives the two uniform thickenings.

The [Hartogs figure](Chapter02/CompactHoles.lean) on p. 76
(`p076_l38`) uses a nonzero two-row minor to complete the tangent
and inward directions to a basis. As the extra widths shrink, the two
arms approach the rim and translated disc. Compactness gives a single
width for both arms. The boundary point lies in the filled polydisc,
and Theorem 2.1.4 applies to a standard figure inside the printed arms.

The [tomato can principle](Chapter02/CompactHoles.lean) on pp. 75–77
(`theorem_2_3_11`) uses Lebl’s alternative finish on p. 77
(`p077_l22`). Composing the translated discs with the chart keeps
them nonconstant and gives uniform convergence by compactness.
The continuity principle supplies one common open patch of agreement
for all functions. Running it on the intersection with a prescribed
ball also keeps the extension neighborhood inside that ball, by
Exercise 2.1.7.

The supplied proof of [Exercise 2.3.17(a)](Chapter02/BoundaryExamples.lean)
(p. 77, `exercise_2_3_17_a`) projects onto the real quartic graph
of Exercise 2.2.7. The horizontal speed of a nonzero complex tangent
cannot vanish. The Levi form has its only degeneracy over zero.
Translation in the imaginary direction identifies the domain as
a continuous image of a connected half-space.

The supplied proof of [Exercise 2.3.17(b)](Chapter02/BoundaryExamples.lean)
(p. 77, `exercise_2_3_17_b`) solves both real tangent equations.
The mixed terms give the sign of Re w times (1 − |z|⁴). The
boundary is weak where the product vanishes and strong where it is
positive. A negative value at (0, −1) rules out pseudoconvexity.

The supplied proof of [Exercise 2.3.17(c)](Chapter02/BoundaryExamples.lean)
(p. 77, `exercise_2_3_17_c`) evaluates the mixed trace on the tangent
line. Its sign is opposite to the sign of Re z times Re w. The
boundary point (1, 1 + i) has a negative Levi value.

The supplied proof of [Exercise 2.3.18](Chapter02/Transport.lean)
on p. 77 (`exercise_2_3_18`) peaks on the nearby closure, including
the other boundary points. In convexifying coordinates the unit
sphere gives a uniform alternative between positive slope and
positive second derivative for non-inward directions. Two applications
of the mean value theorem give strict support. Exponentiating the
complex extension of the supporting covector gives the peak.

The supplied proof of [Exercise 2.3.19](Chapter02/Transport.lean)
on p. 77 (`exercise_2_3_19`) parametrizes the supporting zero set
by the inverse function argument behind the implicit function theorem.
In these coordinates the defining function has a minimum along the
kernel of the supporting differential. First variation identifies the
kernel with the complex tangent. Second variation and the quarter trace
give nonnegative Levi form.

The supplied proof of the [support claim](Chapter02/CompactHoles.lean)
following Exercise 2.3.19 (p. 77, `p077_l41`) also covers singular
zeros. A negative Levi direction would continue the reciprocal across
the zero inside a ball of holomorphy of the supporting function. The
identity theorem makes their product one throughout the continuation
ball, contradicting its value at the zero.

The supplied proof of [Exercise 2.3.20](Chapter02/Levi.lean) (p. 78,
`exercise_2_3_20`) lifts a smooth planar defining function to the product.
Every complex tangent projects to zero in the planar coordinate, so both
real Hessian terms in the Levi form vanish.

The supplied proof of [Exercise 2.3.22](Chapter02/Levi.lean) (p. 78,
`exercise_2_3_22`) uses the imaginary part of the holomorphic function as
a local defining function. Its differential stays nonzero near the regular
point. The complex second derivative changes sign when both arguments
are multiplied by i, so the Levi form vanishes there.

The supplied proof of [Exercise 2.3.23](Chapter02/Collars.lean) (p. 78,
`exercise_2_3_23`) works for all complex lines through the point.
An isolated intersection would put a punctured disc on one side
by connectedness. Levi flatness gives the graph calculation of §2.5
on either side. Translate the disc along the inward normal. The rims
stay in a compact subset where the logarithmic barrier is bounded.
Comparison with a constant contradicts divergence at the centers.

The [correction to Exercise 2.3.24](Chapter02/Collars.lean) (p. 78,
`exercise_2_3_24_higher`) follows the hint. A nonempty bounded open
set has a farthest boundary point. In complex dimension at least two,
the complex line through that point in a direction perpendicular to
its radius meets the frontier only there, contradicting Exercise 2.3.23.
The argument also works without openness. The printed statement stays
open because the empty set and the [planar disc](Chapter02/Levi.lean)
(`exercise_2_3_24_counterexample`) violate the conclusion.

The supplied proof of the [interval comparison criterion](Chapter02/Comparison.lean)
in §2.4 (p. 78, `p078_l36`) derives the affine form of a harmonic function
from its zero second derivative. Comparison with affine upper bounds at the
endpoints still allows the value −∞. For finite functions, testing the chord
through the two endpoints gives the equivalence with ordinary convexity.

The supplied proof of [Exercise 2.4.5(a)](Chapter02/DiscTests.lean) (p. 80,
`exercise_2_4_5_a`) passes from the kernel to the Poisson integral. Its
complex kernel gives twice a Cauchy integral minus a constant. This function
is holomorphic by the Cauchy power series, and taking its real part gives
the desired harmonic extension. Boundary convergence is a separate step.

The supplied proof of [Exercise 2.4.5(b)](Chapter02/DiscTests.lean) (p. 80,
`exercise_2_4_5_b`) measures angles from each boundary point and uses
all three estimates in Exercise 2.4.4. Uniform continuity controls the
error on a short arc, and the kernel tends uniformly to zero off that arc.
The resulting radial limit is uniform in the boundary point.

The supplied proof of [Exercise 2.4.5(c)](Chapter02/DiscTests.lean) (p. 80,
`exercise_2_4_5_c`) projects an approaching interior point to the circle.
The radial error tends uniformly to zero, and continuity of the boundary
data gives the unrestricted limit from inside the disc.

The [unit-disc Dirichlet theorem](Chapter02/DiscTests.lean) (p. 79,
`theorem_2_4_2`) now combines those supplied proofs as Lebl directs.
The interior limit and continuity along the circle give continuity on
the closed disc, with the original boundary values.

The supplied proof of [Exercise 2.4.6](Chapter02/DiscTests.lean) (p. 80,
`exercise_2_4_6`) transports this solution to a disc of positive radius.
The angular integral uses the normalized radius. Composing a holomorphic
representative with the affine coordinate change preserves harmonicity
of its real part.

The [higher-dimensional Poisson kernel](Chapter02/SphericalPoisson.lean)
on p. 80 (`p080_l52`) has a supplied proof following the plan of
Exercises 2.4.4–6. Two differentiations under the integral reduce
harmonicity to the vanishing Hessian trace of the kernel. The
integral against constant data is radial by orthogonal invariance.
The maximum principle on smaller balls then gives total mass one.
Near a boundary point, continuity controls the variation of the
data. Away from that point the denominator stays bounded below
and the numerator tends to zero. Translation and dilation give the
formula on any ball of positive radius.

The supplied converse for [Proposition 2.4.3(i)](Chapter02/DiscTests.lean)
(p. 81, `proposition_2_4_3_i`) uses the harmonic replacement suggested
in Exercise 2.4.8. A small quadratic perturbation proves the continuous
submean comparison in each direction.

The supplied proof of [Proposition 2.4.3(ii)](Chapter02/DiscTests.lean)
(p. 81, `proposition_2_4_3_ii`) follows the hints in Exercise 2.4.8.
Continuous boundary majorants decrease to the given data by subtracting
increasing Lipschitz approximations of the deficit. Poisson extension
and monotone convergence prove the extended Lebesgue submean inequality.
For the converse, perturbing an interior excess by a small quadratic
term contradicts the inequality on a circle about its maximum.

The supplied proof of [Exercise 2.4.8](Chapter02/DiscTests.lean)
(p. 81, `exercise_2_4_8`) deduces part (i) from part (ii) as suggested.
For real integrable data the ordinary submean gives the extended one.
Both a function satisfying the mean identity and its negative are
subharmonic, forcing agreement with the Dirichlet replacement.

The supplied proof of [Proposition 2.4.5](Chapter02/DiscTests.lean)
(p. 82, `proposition_2_4_5`) applies the proof of part (ii) at the
maximum of the perturbed comparison difference. A radius can always
be chosen below the bound at that individual point.

[Exercise 2.4.11](Chapter02/DiscTests.lean) (p. 82, `exercise_2_4_11`)
asks for the proof of Proposition 2.4.5. It links to the preceding
proof, which uses the hint to revisit Proposition 2.4.3.
Part (ii) uses the preceding contradiction argument.

The supplied proof of [Exercise 2.4.14](Chapter02/DiscTests.lean) (p. 82,
`exercise_2_4_14`) gives the converse in Proposition 2.4.6. The two
coordinate second derivatives are nonpositive at a local maximum. If the
Laplacian were negative on a disc, applying this test to the harmonic
replacement minus the function would force equality by comparison.

The [Laplacian criterion](Chapter02/DiscTests.lean) in Proposition 2.4.6
(p. 82, `proposition_2_4_6`) now includes Lebl's forward argument.
Subtract the harmonic comparison function, then add a positive multiple
of the squared norm minus its maximum on the closed disc. The maximum
test applies before the coefficient tends to zero. Exercise 2.4.14
supplies the converse.

The supplied proof of [Exercise 2.4.16](Chapter02/Lines.lean) (p. 83,
`exercise_2_4_16`) uses the planar addition and scaling lemmas from
Exercise 2.4.24. A bound for the omitted terms makes the sums decrease
on a relatively compact disc. Their infimum is upper semicontinuous.
A finite cover of the boundary circle gives one sum below any strict
harmonic majorant. The tail bound tends to zero even when the series
itself tends to minus infinity.

The supplied proof of [Exercise 2.4.17(a)](Chapter02/Lines.lean)
(p. 83, `exercise_2_4_17_a`) bounds the translated logarithms from
above on compact sets and applies Exercise 2.4.16 with dyadic weights.
The bound needs only boundedness of the poles, allowing the boundary
pole used in part (b).

The supplied proof of [Exercise 2.4.17(b)](Chapter02/Lines.lean)
(p. 83, `exercise_2_4_17_b`) keeps the first pole at 1, on the
boundary of the unit disc. The series at zero converges absolutely
by comparison with a weighted geometric series. At every pole all
sufficiently large partial sums are minus infinity. The remaining
poles approach zero inside the disc, ruling out continuity there.

The supplied proof of [Exercise 2.4.17(c)](Chapter02/Lines.lean)
(p. 83, `exercise_2_4_17_c`) follows the polar-coordinate hint.
The area factor r makes the radial integrand r log r continuous at
zero. Translations of this integrable kernel control all weighted
partial sums and imply absolute convergence almost everywhere.
Every finite value is a point of discontinuity when poles are dense.

The supplied proof of [Exercise 2.4.18](Chapter02/Lines.lean) (p. 84,
`exercise_2_4_18`) uses the line Laplacian to recover the diagonal
values of the complex Hessian. Polarizing twice, once with a rotated
direction, recovers every mixed entry. The same line calculation gives
the converse.

The supplied proof of [Exercise 2.4.19](Chapter02/Lines.lean) (p. 84,
`exercise_2_4_19`) traces the line Laplacian over a real orthonormal
frame. The two traces agree because multiplication by i is an isometry.
For the converse, the difference of squares from p. 10 has zero trace
but fails the harmonic minimum principle on the first coordinate line.

The supplied proof of [Exercise 2.4.20](Chapter02/Lines.lean) (p. 84,
`exercise_2_4_20`) follows the hint. The mixed derivative criterion
makes the complex differential closed with holomorphic coefficients.
Its integral along a segment gives a primitive on a ball. The chain
rule along any C¹ path yields the same integral for the same endpoints.
The real part recovers the original function after scaling and adding
the value at the center. The converse follows by restriction to lines.

The proof of [Proposition 2.4.9](Chapter02/Lines.lean) (p. 85,
`proposition_2_4_9`) follows Lebl's diagonalization argument. Testing
each eigenvector line at its base point gives nonnegative eigenvalues.
For the reverse implication, the chain rule computes the Laplacian at
every parameter on every complex line.

The supplied proof of [Exercise 2.4.24](Chapter02/Lines.lean) (p. 85,
`exercise_2_4_24`) splits a strict boundary bound into two continuous
majorants on each circle. The Poisson extension of one majorant and
its difference from the harmonic upper bound allow separate comparisons.
Positive scaling preserves each comparison, including at minus infinity.

The normalization in [the smoothing proof](Chapter02/Lines.lean)
(p. 86, `p086_l16`) uses the reciprocal of the integral of the
unscaled bump with coefficient one. Compact support and positivity
at zero justify the choice. Changing variables in real dimension
2n then gives integral one at every positive scale.

The convolution in [the smoothing proof](Chapter02/Lines.lean)
(p. 86, `p086_l71`) has both integral representations. A slightly
larger closed ball bounds the truncated data. Extending by zero
outside that ball leaves the integrand unchanged near the chosen
center. Differentiation under the integral now gives smoothness
throughout the inner region.

The [submean step for the convolution](Chapter02/Lines.lean)
(p. 87, `p087_l03`) recovers the ordinary circle inequality for
truncated data by taking the exact deficit from a constant majorant.
On each translated line the circle lies in the original domain.
Integrability on the product of the angle interval and the support
ball justifies Fubini, and the kernel is nonnegative.

The [pointwise bound for the convolution](Chapter02/Lines.lean)
(p. 87, `p087_l37`) applies the submean inequality in one coordinate
angle at a time. Each rotation fixes the integration ball, its volume
and the radial kernel. With no coordinates left the integral is the
truncated central value times the mass one.

The [pointwise limit](Chapter02/Lines.lean) (p. 87, `p087_l82`)
uses the majorant for its lower estimate. The upper estimate from
Exercise 2.4.29 only needs upper semicontinuity. The extracted
argument bounds both the samples and the moving cutoff, so it applies
also at minus infinity without subtracting infinite values.

[Theorem 2.4.10](Chapter02/Lines.lean) (pp. 85–87, `theorem_2_4_10`)
assembles these proofs for one normalized family. Each point lies
in the inner regions for all sufficiently small radii. On those
regions the functions are smooth, plurisubharmonic and majorize
the original function, with pointwise convergence as the radii shrink.

The supplied proof of [Exercise 2.4.26(a)](Chapter02/DiscTests.lean)
(p. 88, `exercise_2_4_26_a`) compares concentric means by harmonic
replacement on the outer disc. The hint suggests Green's theorem
for smooth data. The comparison proof handles upper-semicontinuous
data directly and uses the same monotone approximation as Proposition
2.4.3(ii) to include infinite deficits.

The supplied proof of [Exercise 2.4.26(b)](Chapter02/Lines.lean)
(p. 88, `exercise_2_4_26_b`) dilates both integrals to the unit
ball. Averaging over the common phase of all coordinates gives
circle means on complex lines. Both the cutoff and the means
increase with the radius, and the remaining weight is nonnegative.

The supplied proof of [Exercise 2.4.27](Chapter02/Lines.lean)
(p. 88, `exercise_2_4_27`) follows the smooth approximation hint
independently of the proof in Corollary 2.4.11. A holomorphic curve
is harmonic, so the chain rule yields the Laplacian on its tangent
line. On each neighborhood in a common inner region the smooth
pullbacks decrease to the composition. Harmonic comparison passes
to their infimum by compactness of the boundary circle.

The supplied proof of [Exercise 2.4.28](Chapter02/Lines.lean)
(p. 88, `exercise_2_4_28`) applies the repeated circle estimates
to the function and its negative. A constant shift on the support
ball avoids the cutoff, and mass one cancels the shift. Choosing
one shift near each point identifies the original function locally
with a smooth convolution minus a constant.

The supplied proof of [Exercise 2.4.29](Chapter02/Lines.lean)
(p. 88, `exercise_2_4_29`) uses a common neighborhood of the
compact closure to place all centers in the inner region. Continuity
bounds the samples for nearby centers and small radii. Integration
preserves these bounds, and compactness gives uniform convergence.
The proof includes both the real-valued case and continuous data
attaining minus infinity.

The supplied proof of [Exercise 2.4.30](Chapter02/Lines.lean)
(p. 88, `exercise_2_4_30`) uses a smooth spatial cutoff to extend
the data near each point. The truncation is inactive for small radii.
Differentiation moves through convolution, so the unit mass estimate
of Exercise 2.4.29 applies to each successive derivative. This gives
uniform convergence in the multilinear operator norm through order k.

The [logarithmic comparison in Radó's proof](Chapter02/Lines.lean)
(p. 89, `p089_l44`) uses a positive constant larger than every
modulus on the closed disc. The two signed errors against the
Poisson replacement are harmonic off the zero set. Adding a
positive multiple of the normalized log modulus gives functions
equal to minus infinity at the zeros. Local comparison and the
maximum principle give both inequalities on the entire disc.

The [harmonic reconstruction in Radó's proof](Chapter02/Lines.lean)
(p. 89, `p089_l70`) sends the logarithmic coefficient to zero.
The open set of disagreement with a replacement lies inside the
zero set, so the error is harmonic there and zero on its boundary.
The maximum principle gives equality everywhere. After choosing a
conjugate on the disc, the proof matches its imaginary constant on
a nonzero patch and applies harmonic uniqueness. If the patch does
not exist the function vanishes throughout the disc.

[Radó's theorem](Chapter02/Lines.lean) (pp. 88–89, `theorem_2_4_12`)
now applies the disc argument around each point of a planar open
set. Exercise 2.4.31 then gives holomorphicity in every coordinate
slice, and continuity supplies local boundedness.

The [escaping discs](Chapter02/CompactHoles.lean) on p. 96
(`p096_l14`) give the forward direction of Theorem 2.5.8.
The translated family in the proof of Theorem 2.3.11 now records a
compact set containing all rims, including the limiting rim. The
centers converge to the original boundary point. This contradicts
the second continuity principle, so a Hartogs pseudoconvex domain
with smooth boundary must be Levi pseudoconvex.

The [graph definer](Chapter02/Potentials.lean) on p. 96
(`p096_l48`) has slope −1 along the fixed unit inward normal.
Moving by the signed graph height takes a nearby point to the
boundary. The first and second derivatives agree at both points,
so the boundary Levi test gives (2.5) throughout a neighborhood.

For [the normal estimate](Chapter02/Potentials.lean) on pp. 96–97
(`p096_l88`), project onto the complex normal. The vertical slope
bounds the norm of the holomorphic differential below by one third.
This proves (2.6). Each of the three terms in (2.7) involving the normal
component costs at most the local bound times the lengths of the
component and the original vector. Together the estimates give the
factor nine in the lower bound for the complex Hessian.

The [logarithmic barrier](Chapter02/Potentials.lean) on p. 97
(`p097_l112`) has three terms in its complex Hessian. Differentiating
the logarithm twice gives the squared holomorphic differential divided
by the squared definer and the mixed Hessian divided by the absolute
definer. The quadratic adds the last term. The normal estimate and
the discriminant calculation on p. 98 give nonnegativity whenever
the quadratic coefficient is at least 81 M²/4.

The [small-ball exhaustion](Chapter02/Collars.lean) on p. 98
(`p098_l77`) takes the maximum of the graph barrier and the rescaled
ball barrier of Example 2.5.4. The ball term keeps each sublevel closure
off the sphere. On that closure the opposite of the definer is bounded
below by the exponential of minus the sublevel height. The small ball
cut is star-shaped about a point halfway along the inward radius,
as follows from the local Lipschitz bound on the graph remainder.
Lemma 2.5.7 then gives Hartogs pseudoconvexity of the whole domain.

[Theorem 2.5.8](Chapter02/CompactHoles.lean) on pp. 96–98 now
combines both directions. The escaping discs exclude a negative
Levi direction on a Hartogs pseudoconvex domain with smooth boundary.
Conversely, the ball exhaustions and Lemma 2.5.7 turn the boundary
Levi condition into Hartogs pseudoconvexity.

Exercise 2.5.16 (p. 98) allows a negative multiplier. The
[sign calculation](Chapter02/Potentials.lean) then places the argument
outside the domain of the real logarithm. The printed claim stays open.
In the [supplied proof for a positive multiplier](Chapter02/Collars.lean)
(`exercise_2_5_16_positive`), the change adds a smooth negative logarithm
to the barrier. Its Hessian is locally bounded, so increasing the quadratic
coefficient absorbs this error uniformly in all complex directions.

**Open:** The implication from a Hartogs exhaustion to
holomorphic convexity remains open. The ledger also retains problematic
assertions, including missing
nontriviality and dimension hypotheses in Exercises 2.1.5, 2.3.24, 2.5.3
and 2.5.11, separately from their counterexamples.

## Chapter03

The 183 records cover 42 exercise headings (10, 13, 10 and 9 by section),
including both parts of 3.2.9, 3.2.11 and 3.4.6. The 66 exercise records
include separate implications, constructions and counterexamples. There are
58 proof drafts, two direct references and six open records.

The drafts develop complexification on real and conjugate slices, analytic
regular levels, intrinsic CR derivatives, local and global Severi extension
and uniqueness from a boundary patch. Separate arguments cover flat
traces, a smooth nonextendible sphere trace, matrix Gaussian integrals,
uniform limits on moving slices, uniform decay on parameter cylinders,
extension by filling discs and continuous removability across a smooth
hypersurface.

The [analytic nonuniqueness question in Exercise 3.2.2](Chapter03/Counterexamples.lean)
on p. 111 (`exercise_3_2_2_corrected`) has a supplied local proof and
a criterion for an arbitrary fixed neighborhood. Exercise 3.1.8 gives
a regular defining equation. Adding its multiples prescribes any
transverse derivative on one patch, so the resulting germs stay distinct
on every smaller neighborhood. On a prescribed larger neighborhood a
second analytic representative exists exactly when a nontrivial real-valued
analytic function vanishes on the trace set. For necessity, take a nonzero
real or imaginary component of the difference. The original unrestricted
assertion still fails at an omitted accumulation point.

The [distributional CR equations in Remark 3.2.4](Chapter03/DistributionalCR.lean)
on p. 111 (`p111_l22`) have a supplied construction. Pair the continuous
trace with minus the divergence of each smooth compactly supported
antiholomorphic vector density. The pairing is complex linear in the test
and bounded by its first derivatives on a fixed compact patch. For smooth
traces the absolute Jacobian gives the change of coordinates. Uniform
approximation on the supports gives the same result for continuous traces.
For C¹ traces integration by parts gives the classical action. Conversely,
the implicit graph and the normalized transverse vector from p. 64 give
local fields through every antiholomorphic tangent. Testing their scalar
multiples recovers all the pointwise equations. The approximation claim
on p. 117 still requires a separate argument.

The [antiholomorphic frame on p. 113](Chapter03/Reflection.lean)
(`p113_l03`) comes from the derivative of the reflected graph equation.
It vanishes on every real tangent vector and hence is a multiple of
the real conormal. Combining the directions v and iv isolates the
conjugate derivatives. The conjugate height direction shows that the
multiple is nonzero. Projection onto the independent coordinates
then proves independence and gives the coefficients of each tangent.

[Proposition 3.2.8](Chapter03/NormalCoordinates.lean) on pp. 112–113
aligns the real normal with the last imaginary axis. Retraction along
that axis shows that the graph from Proposition 2.3.3 is real-analytic.
Its height has zero first derivative, which persists after polarization
because the real slice and its imaginary multiple span the complex
parameters. The implicit equation has differential dω − dw, giving
the required first derivatives of Φ. The centered reality criterion
then yields the reflected inverse identity.

[Exercise 3.4.1](Chapter03/Extensions.lean) on p. 128 now gives a
strongly convex core. Chapter 2 derives segment convexity from the
boundary test. Contracting about an interior point by a factor close
enough to one puts the closed obstruction inside the new domain.
Affine invariance transports the strict tangent Hessian inequality
to its boundary. Its compact convex closure stays inside the original
domain, as needed for Exercise 2.1.8.

The [gluing step on p. 128](Chapter03/Extensions.lean)
(`p128_l12`) starts with local inward extensions continuous up to
the boundary. Halve the radii of the boundary balls. When two smaller
balls intersect, an original centre lies in both larger balls.
Boundary uniqueness gives agreement near that centre, and the
identity principle propagates it across the convex interior overlap.
The glued function is continuous up to the whole boundary. Removing
the open collar from the closed domain leaves a compact subset of
the interior.

[Corollary 3.4.2](Chapter03/ConvexExtension.lean) on p. 128
(`corollary_3_4_2`) now follows Lebl’s printed proof. Strong convexity
implies strong pseudoconvexity. In dimension at least two there is a
nonzero complex tangent and hence a positive Levi direction. Orient
the equation on Lewy’s patch with the negative side inside the domain.
Theorem 3.4.1(i) supplies the extensions for the gluing step. Enlarge
the obstruction using Exercise 3.4.1 and fill the convex hole by
Exercise 2.1.8. Agreement near the boundary preserves continuity
and the prescribed trace.

The supplied proof of [Exercise 3.4.3](Chapter03/BallFormula.lean)
on p. 128 (`exercise_3_4_3`) applies the corollary to the Euclidean
two-ball. The [radial Cauchy integral](Chapter03/Spheres.lean) then
recovers the extension on every complex radius. The formula uses the
first coordinate disc at the origin. Every unit direction gives the
same value there, since each integral recovers the same filling.

The [normal slices on p. 126](Chapter03/Contact.lean) (`p126_l26`)
use Lemma 2.3.9 and the signed Hermitian congruence to select a
positive axial coordinate. The graph remainder vanishes through order
two. On the chosen axis the real Hessian at the origin is twice the
squared norm. Compactness of the unit circle preserves positivity
uniformly on nearby slices. On each segment the derivative is strictly
increasing. The central slice therefore has strict minimum zero and
a positive rim. The coordinate chart also identifies the negative
side of the original defining equation.

The [slice observation on p. 127](Chapter03/Contact.lean)
(`p127_l42`) shrinks the parameter disc and the transverse neighborhood
together until the signed graph equation holds on their product.
Every resulting negative-side slice is a strict sublevel of a convex
function on a disc. It is open and convex, so every nonempty slice
is contractible and simply connected.

The [smooth graph chart on p. 120](Chapter03/Cylinder.lean)
(`p120_l50`) is attached to the cylinder parametrization. Proposition
2.3.3 supplies the unitary coordinates. Reading the real parts and
all but the final imaginary part inverts the chart on the graph.
The missing height has zero first jet, and the derivative of the
imaginary column vanishes in every horizontal direction. A small
closed parameter box fits inside any prescribed neighborhood of the
point. The reduced box has compact image and contains a relative
neighborhood on the hypersurface. Explicit affine substitution
returns holomorphic polynomials to the original coordinates.

The [Stokes comparison on p. 121](Chapter03/Forms.lean)
(`p121_l45`) uses the cylinder coordinates after pullback along the
transverse segment. The cutoff vanishes at and beyond the wall.
Expanding the exterior derivative, integration by parts in each real
coordinate gives zero for every spatial derivative. The fundamental
theorem of calculus in the segment parameter leaves the top face
minus the bottom face, with the time column first as in (3.1).

The [weighted cylinder form](Chapter03/Cylinder.lean) in `p122_l03`
vanishes on the wall. On each face the real coordinate vectors have
zero transverse component, so the determinant uses only horizontal
derivatives. The two whole-space integrals give (3.1) with the top
face first. Translation by the real part of a graph point puts its
top integral in the displacement coordinates of `p124_l10`.

The new proof of the [Baouendi–Trèves approximation theorem](Chapter03/BaouendiTreves.lean)
on pp. 117 and 120–125 (`theorem_3_3_1`) fixes a compact relative
neighborhood before choosing the smooth CR trace. In the normalized
chart, wedging the differential of a local representative with the
holomorphic volume form gives zero on tangent tuples by the CR equations.
The differential of the holomorphic Gaussian also wedges to zero.
Stokes’ theorem therefore expresses the difference of the two face
integrals by the cutoff derivative alone. Claim 3.3.6 shows that this
error tends uniformly to zero. On the same patch the horizontal
Jacobian gives the normalization in Claim 3.3.7, so the moving integral
converges uniformly to the trace. Truncating the Taylor series of the
entire bottom integrals and undoing the affine change of coordinates
gives holomorphic polynomials in the original variables.

The new proof of [Lewy’s theorem, part (i)](Chapter03/LewyExtension.lean)
on pp. 126–127 (`theorem_3_4_1_i`) applies Baouendi–Trèves on one compact
patch. The maximum principle on the translated discs transfers convergence
of the approximating polynomials to the negative side, including its
relative boundary. The resulting limit is holomorphic on the open side
and continuous up to the hypersurface. To choose the neighborhood before
the defining equation, take a small ball in the intersection of the two
patches obtained from opposite orientations. By Exercise 2.2.2(a) the
ratio of two equations extends across the hypersurface and stays nonzero.
Its sign is constant on the ball and determines which patch to use.

The new proof of [Lewy’s theorem, part (ii)](Chapter03/LewyExtension.lean)
on p. 126 (`theorem_3_4_1_ii`) applies part (i) to the negative of
the defining function. The Levi direction changes sign, and the open
and closed negative sides become the corresponding positive sides.
The neighborhood and the values of the trace are unchanged.

The new proof of [Lewy’s theorem, part (iii)](Chapter03/LewyExtension.lean)
on pp. 126–127 (`theorem_3_4_1_iii`) keeps the reference equation from
part (i) to extend first to the negative side. A negative Levi direction
then gives a contact disc on that side. The tomato can argument on p. 77
translates the disc inward and applies the continuity principle to get
a common continuation ball. This local proof avoids imposing smoothness
on the outer edge of the patch. Inside sufficiently small balls the
negative side is star-shaped, so the identity theorem propagates agreement
from the initial open overlap. Continuity along inward normals recovers
the trace. The combined result `lewyCommonNeighborhood` gives a single
neighborhood for all three parts before the equation and trace are chosen.

The supplied proof of [Exercise 3.4.5](Chapter03/LewyExtension.lean)
on p. 128 (`exercise_3_4_5`) transfers the two Levi signs to the equation
on Lewy’s patch. Part (iii) provides a holomorphic extension for each
smooth CR function there. Restricting scalars gives the real-analytic
representative required by Definition 3.2.1 at every point of the patch.
The earlier conditional result for approximable traces remains separate.

The [Hartogs–Bochner theorem](Chapter03/HartogsBochner.lean) on p. 128
(`p128_l03`) now has a supplied proof including the C¹ footnote. Lebl
states the general result without proof and points out that it needs
a different argument from the strongly convex corollary. We use the
compact support theorem of §4.2. The CR equations give
[weak compatibility](Chapter03/WeakClosure.lean) after extending the
coefficients of ∂̄ by zero. Smooth the coefficients and solve. The plane
formula in each coordinate gives [compact convergence of a subsequence](Chapter03/RegularizedSolutions.lean).
The limit vanishes on the connected exterior and hence on the boundary.
Subtracting the limit from the original C¹ representative gives the
desired extension. The smooth case follows by restricting regularity.

The supplied proof of [Exercise 3.4.6(a)](Chapter03/Saddle.lean) on
p. 128 (`exercise_3_4_6_a`) sends (z₁, z₂, w) to (tz₁, tz₂, t²w).
For small positive t the image of any given compact subset of the
saddle quadric fits in the approximation patch at the origin. Compose
the trace with the inverse dilation and apply Baouendi–Trèves there.
Substitution in the resulting polynomials gives uniform approximation
on the original compact set. The [CR pullback lemma](Chapter03/Traces.lean)
is shared with the two-ball formula.

[Exercise 3.4.6(b)](Chapter03/Saddle.lean) on p. 128
(`exercise_3_4_6_b`) now supplies the approximation input for the
existing coordinate-disc argument. Choose one polynomial on each
successive compact patch using part (a), with errors tending to zero.
The maximum principle on the discs gives convergence on increasing
balls to one entire function restricting to the given trace.

**Open:** The real-analytic graph normalization and explicit tangent
frame are incomplete. No unresolved Chapter02 extension or normal-form
claim is used as a theorem.

The ledger distinguishes local from arbitrary fixed neighborhoods in
3.2.2, missing connectedness in 3.2.4 and 3.2.11(a), the centering
condition in 3.2.9(a), and global versus germ nonconstancy in 3.4.4.
For 3.4.8 the proposed converse fails: the circle tests miss non-CR
functions that are constant on each Hopf orbit.

The assertion about characteristics in [Remark 3.4.3](Chapter03/Lewy.lean)
on p. 129 (`p129_l21`) fails at stationary points. The earlier radial
example (`p129_l19_counterexample`) has nonzero forcing at the origin.
The new counterexample (`p129_l21_counterexample`) takes the real field
x²∂/∂x and forcing x. Both vanish along the same line. On each
horizontal characteristic with x positive the real part of a solution
would have derivative 1/x. By the mean value theorem its change on
[x/2,x] exceeds one half, contradicting continuity at x = 0.
The printed claim stays open. This example concerns the singular
line only and leaves Lewy’s nowhere-solvable equation unresolved.

## Chapter04

The 228 records account for 57 exercise headings (4, 4, 8, 23, 12 and 6
by section), including both parts of 4.1.3, 4.2.3, 4.3.7 and 4.6.1.
The 81 exercise records include 73 drafts, one direct reference and 7
open records. They distinguish individual conclusions, restricted versions
and counterexamples from the unqualified claims.

[Theorem 4.1.1](Chapter04/Pompeiu.lean) on pp. 130–131
(`theorem_4_1_1`) now has a proof of Cauchy–Pompeiu for the positive
boundary cycle described on p. 205. The cutoff argument from
[Chapter 0](Chapter00/Jordan.lean) now estimates the integrated error
in the barred derivative for bounded continuous interior partials.
Green’s formula on the region outside a small disc therefore applies
to the quotient even when the boundary values are only continuous.
Subtract the inner circle, let its mean tend to the center value and
pass to the limit in the integrable area term. Appendix B constructs
the required cycle from local boundary arcs (`p205_l55`).

The [Stokes comparison on p. 131](Chapter04/Pompeiu.lean)
(`p131_l11`) extracts the excision step of Theorem 4.1.1 and
supplies the intermediate exterior derivative calculation. Evaluating
the differential of the quotient form on the real basis 1 and i
cancels the unbarred terms. The remaining density is 2i times the
barred derivative of the quotient, with a positive sign because the
barred differential comes first.

[Exercise 4.1.4](Chapter04/Pompeiu.lean) on p. 132
(`exercise_4_1_4`) has a supplied proof for a pole outside the
closure. A disc around the pole misses the entire closure, so
the same quotient estimates now hold throughout the domain.
Green’s formula gives the boundary integral without subtracting
an inner circle. After normalization, the area term cancels it.

The drafts derive compact plane reproduction by polar integration and
use a fixed singularity for parameter differentiation. They cover compact
support and uniqueness in higher dimension, Hartogs filling, analytic
boundary data, the local and global polydisc arguments, first cohomology
obstructions, coordinate hyperplane extension, a Bézout proof of the
intermediate-vanishing criterion, and the two Cousin problems.

[Exercise 4.4.5](Chapter04/Columns.lean) on p. 139 uses the
[exterior algebra of coefficient columns](Chapter04/Forms.lean).
Pulling back one barred coordinate differential gives one row of the
conjugate Jacobian. Each pulled coordinate blade is closed by induction,
using the product rule and ∂̄² = 0. The chain rule then makes pullback
commute with ∂̄, so it preserves cycles and boundaries. For the requested
vector space isomorphism the same operation applies in every unbarred
slot.

[Theorem 4.4.2](Chapter04/AffineExtension.lean) on p. 139
(`theorem_4_4_2`) now states the full equivalence for domains. In
the forward direction, specialize the supplied scalar vanishing proof
from the work on p. 146 to 1 ≤ q ≤ n−1. This uses the compact hull
argument preceding the affine extension result. In the reverse direction,
use [Theorem 4.5.6](Chapter04/Vanishing.lean) as the author indicates.
The coordinate Bézout identity at a missing point cannot persist through
a common holomorphic continuation to that point.

The [claim following Theorem 4.4.2](Chapter04/AffineExtension.lean)
on p. 139 (`p139_l42`) concerns every unbarred degree p and every
positive barred degree q on a domain of holomorphy. The supplied proof
uses the scalar vanishing obtained by exhaustion before restricting
to intermediate degrees in the theorem. Exercise 4.4.6 applies that
result to each coefficient indexed by the unbarred differentials.

[Exercise 4.4.11](Chapter04/Obstruction.lean) on p. 140 uses the
negative eigendirection at zero in Theorem 2.3.11. The ball and
common patch it supplies pass directly to the two-coordinate Cousin
obstruction. The argument works for any two chosen coordinates
without a simultaneous zero in the open set.

The supplied proof of [Exercise 4.4.16](Chapter04/BallCuts.lean)
on p. 144 (`exercise_4_4_16`) transfers the Dolbeault–Grothendieck
lemma to two nested Euclidean balls. Start with a polydisc containing
the smaller ball. At each point outside the larger ball, a norm-one
functional gives an inequality |f| < 1 that keeps the smaller ball
and excludes a neighborhood of that point. Compactness of the part of
the closed polydisc to be excluded gives finitely many inequalities.

The exercise gives no method. To keep the product argument of
Theorem 4.4.5, add one disc variable for each cut. Exercise 4.4.5
transports vanishing to the region |t + f(z)| < 1. We use the
coordinate case of the later Corollary 4.5.4 to descend vanishing
to t = 0. Restrict the resulting primitive to the smaller ball in
each unbarred slot. The independent proof of Theorem 4.4.5 on
pp. 144–145 starts with the polydisc case of Lemma 4.4.7.

The supplied proof of [Exercise 4.4.17](Chapter04/BallExhaustion.lean)
on p. 145 (`exercise_4_4_17`) follows the hint. Exhaust the Euclidean
ball by strictly increasing concentric balls and use Exercise 4.4.16
for each local primitive. In degree one, cover the smaller closed ball
by polydiscs centered at the common center and contained in the next
ball. Their Taylor coefficients agree, so compactness gives one finite
Taylor sum for each prescribed error. Subtract those sums to obtain
the geometric error bounds of Theorem 4.4.5. In higher degrees solve
for a primitive of the discrepancy, multiply by a cutoff, and add its
barred exterior derivative. The resulting primitives agree on each
earlier ball and glue.

The supplied proof of [Exercise 4.4.18](Chapter04/PuncturedProducts.lean)
on p. 145 (`exercise_4_4_18`) uses the punctured products of
Exercise 1.2.4. Write f for the product of the selected coordinates
measured from their centers. On the graph tf = 1, multiplying t by
the other factors gives each reciprocal needed for Laurent monomials.
This permits a different route from the hint about local primitives.
We use Lebl's extension and restriction argument from §4.5 to apply
Theorem 4.4.5 on the full product times ℂ. Extend a closed column
from a neighborhood of the graph using vanishing in degree q+1, then
solve in degree q. In the coordinates t − 1/f, the tangential trace
commutes with barred differentiation and gives the desired primitive.

The supplied proof of [Exercise 4.4.19](Chapter04/PlaneExhaustion.lean)
on p. 145 (`exercise_4_4_19`) gives first Dolbeault vanishing on
every plane domain. The whole plane is covered by Theorem 4.4.5.
For a proper domain intersect the disc of radius k+1 with the set
of points at distance greater than 1/(k+1) from the complement.
Lemma 4.4.6 solves on each such open set using data from the next.
An outward ray joins any point beyond the disc to infinity.
A point removed by the distance condition lies in a closed disc
centered in the complement that misses the entire stage. Thus each
component of the spherical complement meets the allowed poles.
Runge's theorem (B.30) supplies rational corrections holomorphic
on the whole domain. The geometric estimate on p. 145 then gives
the global primitive.

The supplied proof of [Exercise 4.4.20](Chapter04/PuncturedProducts.lean)
on p. 145 (`exercise_4_4_20`) uses the Hartogs triangle coordinates
from [Exercise 2.6.10(a)](Chapter02/Triangle.lean). The inequality
|w| < |z| ensures that z is nonzero and |w/z| < 1. The map (z,w) ↦
(z,w/z) thus identifies the triangle with the product of a punctured
unit disc and an ordinary unit disc. Its inverse is (z,u) ↦ (z,zu).
Exercises 4.4.18 and 4.4.5 give vanishing in every positive barred
degree on the product and then on the triangle.

The supplied [counterexample to Exercise 4.4.21](Chapter04/Localization.lean)
on p. 145 (`exercise_4_4_21_counterexample`) takes q = 1 in ℂ³.
Remove the points (0,0,t) with |t−3| ≥ 1. In the unit polydisc about
the boundary point zero, the first two coordinates have no common
zero on the domain. Moving a circle in the first coordinate gives
a continuation patch at zero, so Exercise 4.4.11 obstructs vanishing.

On the whole domain take primitives a, b and c on z ≠ 0, w ≠ 0 and
|t−3| < 1, respectively. Subtract the regular Laurent parts in z of
b−a and c−a from b and c. Where both are defined, their difference
b−c is entire in z, so the corrected primitives agree. The discrepancy
with a now agrees with its regular part in w over the tube |t−3| < 1.
The identity theorem extends this agreement over the connected overlap,
giving a global primitive. The cutoff in the hint produces an extra
derivative term. The printed implication (`exercise_4_4_21`) remains
open as false. The example does not settle the smooth boundary case
in Exercise 4.4.22.

The supplied [local step of Exercise 4.4.22](Chapter04/LeviSlice.lean)
on p. 145 (`exercise_4_4_22_local`) uses the indicated obstruction
from Exercise 4.4.11. Project onto the negative eigendirection of
the Levi form and form the Levi polynomial from the linear and pure
quadratic terms of the defining equation. On the common zero set
their normalized chord directions approach the positive tangent
subspace. Compactness of the unit sphere and two applications of
the mean value theorem exclude nearby interior points from that
zero set. The negative direction supplies the continuation patch.
Thus the first group is nonzero on the intersection with every
sufficiently small polydisc centered at the boundary point.

The global assertion (`exercise_4_4_22`) remains open. The proposed
last step applies the implication disproved by
[`exercise_4_4_21_counterexample`](Chapter04/Localization.lean).
It remains to prove a global obstruction using the smooth boundary
and the specified signature.

The [affine extension claim on p. 146](Chapter04/AffineExtension.lean)
(`p146_l16`) now has a supplied proof for every domain of holomorphy.
The author states the result here without proof. The argument uses the
holomorphic convexity criterion in §2.6 and the exhaustion on pp. 144–145.
It also uses the coordinate extension and descent results of §4.5 and
the additive Cousin construction of §4.6.

For a compact holomorphic hull choose a compact neighborhood. Adjoin
finitely many holomorphic functions separating its boundary from the
hull to the ordinary coordinates. In the ambient polydisc the resulting
[compact graph](Chapter04/GraphHull.lean) equals its hull for entire
functions. Indeed, if the hull grew, a capped measure of the graph
defect times a strictly convex exponential weight would attain a
positive maximum off the graph. Multiply a component of the defect,
or the constant one where the cap is active, by a holomorphic
exponential to obtain a strict local peak. This contradicts
the [local maximum principle](Chapter04/HullMaximum.lean), proved by
splitting a family of poles depending on one disc variable.

On the graph use [approximation by entire functions](Chapter04/GraphApproximation.lean)
and solve the two-patch Cousin problem on a surrounding region cut
out by finitely many entire inequalities. Pull both results back to
the original domain. A [minimal compact obstruction](Chapter04/CompactPrimitives.lean)
to a primitive splits into two smaller pieces. The Cousin construction
handles their holomorphic discrepancy in degree one, and induction
handles higher degrees. Exhaustion gives scalar vanishing in every
positive barred degree. The existing flag argument from Exercise 4.5.11
then extends the intrinsic function one coordinate at a time. The
left inverse of the chart gives the required dimension bound.

For [Example 4.5.2](Chapter04/Examples.lean) on p. 146
(`p146_l36`), expand the squared Euclidean length of (z, w) − (0, 1).
The inequality |z|² + |w−1|² < 4 specifies the radius-two ball.
Exercise 4.4.17 in bidegree (0, 1) gives the cited vanishing on this
whole ball, including points whose first coordinate lies outside
the radius-√3 section.

The [Cousin II counterexample](Chapter04/Logarithms.lean) on p. 155
(`p155_l22`) uses opposite slits in the first punctured line. A full turn
in the second line changes a logarithm of the transition by zero below
the slits and by 2πi above them. Continuous local factors would force
these changes to agree.

On a convex refinement, [the same data](Chapter04/Logarithms.lean)
(`p155_l31`) admit skew holomorphic logarithms. If all triple defects
vanished for any continuous choice, the logarithms would be holomorphic
and form an additive cocycle. Lemma 4.6.4 would give smooth potentials.
Their exponentials descend to the impossible continuous splitting.

[Theorem 4.5.3](Chapter04/Hyperplanes.lean) on p. 147 changes
both blocks of indices. The constant minors of the linear part act
on the unbarred block and the conjugate Jacobian acts on the barred
block. Their inverse identities carry a coordinate extension back
to the ambient domain and give exactly the prescribed trace.

[Exercise 4.5.5](Chapter04/Hyperplanes.lean) on p. 148 first
extends each prescribed form in its own frame. The normal coordinates
are defining functions for the two hyperplanes. The simultaneous
correction by their product preserves each ambient coefficient on
the corresponding zero set, and therefore preserves both traces.

[Corollary 4.5.4](Chapter04/Hyperplanes.lean) on p. 149 extends
the specified coordinate identification of the hyperplane to a
linear automorphism, then translates by the chart origin. Exercise 4.4.5
transports the two vanishings to these coordinates. The coordinate
proof extends a closed form and restricts its ambient primitive.

[Corollary 4.5.5](Chapter04/Hyperplanes.lean) on p. 149 applies
Corollary 4.5.4 to degrees j and j+1 for each positive j below the
intrinsic dimension of the hyperplane.

[Exercise 4.5.7](Chapter04/Flags.lean) on p. 149 adapts the
ambient frame to all k coordinates at once. The remaining coordinates
give a flag of hyperplanes. Vanishing descends through the flag and
a holomorphic function extends in reverse order. Composing the
extension with the inverse frame recovers the original coordinates.

[Exercise 4.5.11](Chapter04/Flags.lean) on p. 150 holds for k ≤ n.
Vanishing through degree n−k suffices to extend functions from a
k-plane. Take a plane through the center and point of contact of the
ball in Exercise 4.5.8. Extend a function from its section component
by zero on the other components, then extend to the domain. A common
continuation would restrict to a continuation past the contact point
in that plane. For k = 0, Theorem 4.5.6 applies directly. The original
record retains the counterexample with k = 3 and n = 2.

[Remark 4.5.8(viii)](Chapter04/AffineExtension.lean) on p. 151
(`remark_4_5_8_viii`) is a direct reference to Theorem 4.4.2.
The domain hypothesis, scalar degree and range 1 ≤ q ≤ n−1 agree
in both places. This link records both directions of the criterion.

[Remark 4.5.8(ix)](Chapter04/AffineExtension.lean) on p. 151
(`remark_4_5_8_ix`) now gives both directions of the line extension
criterion. A nonzero direction v makes the linear map t ↦ tv
injective. Give this map a linear left inverse, apply the extension
theorem on p. 146 to the translated chart and read the result in the
parameter t. The reverse direction uses the pole at a point of contact
in [Theorem 4.5.7](Chapter04/Affine.lean).

The [plane case of Cousin I](Chapter04/CousinDomains.lean) on
p. 153 (`p153_l03`) uses Exercise 2.1.1 to recognize every plane
domain as a domain of holomorphy. Apply the vanishing statement on
p. 139 in bidegree (0, 1), then use the smooth splitting and common
primitive of Theorem 4.6.5 later in §4.6. No restriction on the cover
or on the complementary components is needed.

For [Cousin I in several variables](Chapter04/CousinDomains.lean)
on p. 153 (`p153_l04`), the domain of holomorphy hypothesis gives
vanishing in bidegree (0, 1) by the claim on p. 139. Theorem 4.6.5
then splits every holomorphic additive cocycle on the given cover.

The [continuous criterion for Cousin II](Chapter04/CousinDomains.lean)
on p. 155 (`p155_l24`) uses the same vanishing in bidegree (0, 1).
Lebl omits the proof. The [local logarithm argument](Chapter04/Logarithms.lean)
in `p155_l25` refines the given continuous solution, solves the
additive problem for logarithmic differences and descends the resulting
holomorphic units to the original cover.

The supplied [counterexample to Exercise 4.6.5](Chapter04/AnnularDivisor.lean)
on p. 155 (`exercise_4_6_5_counterexample`) takes the component of (1,1)
in the product of two annuli with radii 3/4 and 5/4. Coordinate poles
give a domain of holomorphy and hence first vanishing. The part of
z + w = 1 with Im z > 0 is a smooth hypersurface M. Each local reduced
equation divided by g = max(Im z, 0)(z + w − 1) extends as a continuous
unit near M by Exercise 4.6.4. Yet g vanishes at (1,1) outside M, so
the logarithms in the hint need not exist on a cover of the domain.

If F defined M globally with nonzero differential there, F/(z + w − 1)
would extend as a unit along the upper semicircle in z, while F would
be a unit along the lower one. Their quotient, taken with F in the
numerator, would deform the loop w into w − 2 without passing through
zero. Their winding numbers are one and zero. The printed claim
(`exercise_4_6_5`) remains open as false. The existing [corrected result](Chapter04/Logarithms.lean)
(`exercise_4_6_5_corrected`) uses unit factorizations on a cover of all U.

The [footnote on singular hypersurfaces](Chapter04/SingularDivisor.lean)
on p. 155 (`p155_l44`) removes the differential hypothesis from the
local equations in Proposition 4.6.8. The supplied proof uses Chapter 6.
On a proper zero set, Theorem 6.5.9 gives pure codimension one locally.
Take each component once in the product of §6.6. At every point in
the cylinder, recenter the distinguished polynomial and compare orders
to see that the new preparation differs by a unit. Division now shows
that the product generates the vanishing ideal throughout the patch.

The quotients of those generators are holomorphic units on overlaps.
Lebl’s Cousin II argument gives a global generator with the prescribed
zero set. Its differential is nonzero wherever a regular local equation
exists. An arbitrary pair of initial equations, such as z and z², can
have incompatible multiplicities, so taking their ratios directly
would fail.

The [second footnote on p. 155](Chapter04/IntegralCorrection.lean)
(`p155_l45`) gives a sufficient topological condition for Cousin II
on a domain of holomorphy. The supplied proof follows Lebl’s
logarithm construction. Refine by balls and take skew logarithms.
Their triple sum divided by 2πi is an integer constant on each
triple overlap. At each point, use the ball centered there as the
third chart. This gives integer functions on double overlaps with
the prescribed triple defect.

The [cubical comparison](Chapter04/Cubical.lean) takes differences of
these functions at the endpoints of small edges. The resulting local
cochains have a common coboundary on small squares. Subdivide arbitrary
singular squares, correcting the outer edges so that the values on
small squares stay fixed. A Lebesgue number on each parameter cube
gives eventual stabilization. Internal faces cancel, so the resulting
integer 2-cochain is closed on every singular cube.

Vanishing of H²(U, ℤ) gives a global primitive. Subtract it on each
ball, then contract paths to the center to write the remaining closed
edge cochains as endpoint differences. The resulting integers on
double overlaps are constant and have the required triple defect.
Changing branches by their multiples of 2πi gives additive Cousin
data. Solve by the result on p. 153 and descend the exponentials
to the original cover.

The parenthesis in [Exercise 4.6.6](Chapter04/PlaneCousin.lean)
on p. 156 (`p156_l03`) states that Cousin II is always solvable on
a plane domain. The supplied proof uses Exercise 4.4.19 and the
continuous splitting criterion on p. 155. On an overlap the ratio
of two local solutions is a single holomorphic unit.
[Approximate it](Chapter04/PlaneUnits.lean) on a compact set by a
rational function with relative error below one, using Runge’s
theorem (B.30). The quotient of the approximation by the unit
has a principal logarithm. Extend that logarithm by Tietze and
exponentiate. This leaves only linear factors to consider.

To join two compact pieces, thicken them within their solution
neighborhoods. Each linear factor without a zero on the intersection
is a unit on at least one piece. Dividing out the two factors of
the ratio gives matching continuous solutions. Upgrade them to a
holomorphic solution and repeat by compact induction.

Exhaust the domain by closed discs with a shrinking collar of the
complement removed. On each stage, a linear factor whose zero lies
outside the stage differs from a global unit by a factor having a
continuous logarithm. Move the zero to the complement or absorb
it into a constant when it lies beyond the disc. Thus the ratios
between successive solutions extend to continuous units on the
domain. Accumulate these corrections to obtain exact agreement on
earlier stages, then apply the continuous criterion once more.
This supplies the hypothesis used by `exercise_4_6_6` without invoking
the Weierstrass theorem the exercise asks us to deduce.

**Chapter02 cross-references:** `Chapter04/Hartogs.lean` now supplies
`theorem_4_3_1` for `p050_l45` and `p135_l11_shell` for `p050_l49`.
The latter uses `p135_l11_convex`, which also addresses Exercise 2.1.8
on general open sets without the suggested exposed-point argument.
[Chapter02/CompactHoleReferences.lean](Chapter02/CompactHoleReferences.lean)
exposes all three results under their earlier source names.

The supplied proof of [Exercise 4.3.4](Chapter04/InwardCollar.lean)
on p. 137 (`exercise_4_3_4`) uses the inward Lewy extensions on
strongly pseudoconvex patches. Shrink to a finite cover. At a boundary
point only patches whose closures contain the point matter, and
boundary uniqueness makes their extensions agree locally. This gives
a continuous trace and a holomorphic inner collar. Connectedness puts
the whole boundary in the unbounded component outside the compact
hole, so Exercise 4.3.2 preserves the collar values near the boundary.

The [note after Exercise 4.3.4](Chapter04/InwardCollar.lean) on p. 137
(`p137_l10`) is a direct reference to the smooth case of the
[Hartogs–Bochner theorem on p. 128](Chapter03/HartogsBochner.lean).
Connectedness and smoothness of the boundary remain in force. The
compact support argument works without a sign condition on the Levi form.

The [counterexample to Exercise 4.3.6](Chapter04/MovingCut.lean)
on p. 137 (`exercise_4_3_6_counterexample`) adapts the moving slit
of Exercise 2.1.15. In U = ℂ² × ℂ* retain the points (z,t) for which
t(1 + i‖z‖) lies in the slit plane. Changing the last coordinate to
this product gives a homeomorphism from the remaining domain W onto
ℂ² times the slit plane, so W is connected. For fixed nonzero t the
omitted points must satisfy Re(t)‖z‖ + Im(t) = 0, which confines the
closed omitted set to a single compact sphere when it is nonempty.

On W the difference of principal logarithms
log(t(1 + i‖z‖)) − log(1 + i‖z‖) is continuous with exponential t,
hence holomorphic. At z = 0 it is the principal logarithm of t.
Remark 2.1.3 rules out even a continuous extension to U. The printed
assertion (`exercise_4_3_6`) remains open as false.

**Open:** Malgrange vanishing, invariance under general coordinate
changes and the topological classification of multiplicative
obstructions remain incomplete.

The ledger flags the omitted dimension bound in 4.3.2, the empty compact
set in 4.4.8, the overlarge section dimension in 4.5.11 and the need to
control the continuous definer away from the hypersurface in 4.6.5.

## Chapter05

The 124 records cover 18 exercise headings (5, 10 and 3 by section).
All 30 exercise records, including alternatives and intermediate
results, have proofs. Separate part records cover 5.1.4,
5.2.2, 5.2.3 and 5.2.4. The three requirements of 5.2.5 are conjuncts
of a single characterization.

The drafts derive compact Martinelli reproduction by regularization,
then use a smooth radial cutoff for the ball mean and maximum principle.
They distinguish the boundary current from the surface formula under a
regular Gauss law. A conjugate coordinate on the sphere gives a transform
that is not holomorphic. Further drafts cover Bergman completeness and kernel
expansion, biholomorphic change of variables, the polydisc and punctured
disc, and the Hardy trace closure. The ball computations use Gaussian
moments, degree regrouping and unnormalized sphere measure.

[Theorem 5.1.1](Chapter05/BochnerMartinelli.lean) on pp. 157–160
(`theorem_5_1_1`) follows Lebl’s proof of the Bochner–Martinelli
formula by excision. The [boundary frames](Chapter05/GraphFrame.lean)
come from the oriented graph of Proposition 2.2.9. The frame sends
the positive last direction to the outward normal. A finite
[partition of unity](Chapter05/GraphAtlas.lean) localizes the integral
to graph patches and interior patches. The supplied proof of
[Stokes on a patch](Chapter05/GraphPatch.lean) flattens the graph
by vertical translation. Tangential derivatives integrate to zero.
The vertical derivative contributes the value at the upper endpoint,
with the signed projected area of the graph.

Choose a small closed ball about the pole inside the domain. Subtract
the same compactly supported copy of the function near the pole in
both applications of Stokes. Their difference is the original bulk
integral on the annulus. On the sphere the denominator is constant,
so apply Stokes to the numerator. The ball volume gives the central
value with coefficient one. The remaining terms have norm at most
2Mr by the uniform derivative bounds of p. 159. Let the radius
decrease to zero and use integrability of the bulk term.

The surface integral uses oriented charts directly, with no assumed
Gauss law. `atlas_independent` proves independence of the partition,
charts and neighborhood used for a given function. The earlier
current and conditional flux results remain separate.

The [holomorphic specialization](Chapter05/BochnerMartinelli.lean)
on p. 157 (`p157_l28`) keeps the hypothesis of smoothness on the
closure from Theorem 5.1.1. At each interior point, complex
differentiability makes every barred derivative vanish. The bulk
integrand is therefore zero and the outward boundary integral
alone recovers the value, for every choice of atlas.

[Exercise 5.1.3](Chapter05/BochnerMartinelli.lean) on p. 160
(`exercise_5_1_3`) has a supplied proof by Stokes. The pole lies
outside the closure, possibly in the neighborhood on which the
extension of f is given. Cut off the extension near that point
in a closed ball disjoint from the closure. This leaves the
boundary trace and all interior derivatives unchanged. The regular
field now gives the same integral on the boundary as the bulk
term, with no inner sphere.

[The higher-dimensional example](Chapter05/ThinBoxes.lean) on p. 161
(`p161_l60`) has a supplied construction. The footnote cites Wiegerinck
and the text gives no proof. In every dimension at least two, a countable
family of sheared polydiscs covers a dense family of complex lines and
has summable volume. On each line, the estimate from the proof of
Lemma 5.2.1 grows more slowly than the disc radius. Schwarz's lemma
forces constancy along the line. Continuity then gives constancy on
the whole domain. Finite volume makes the constant one a basis.

[Exercise 5.2.3(b)](Chapter05/Puncture.lean) on p. 161
(`exercise_5_2_3_b`) has a supplied proof of removal across a
holomorphic zero set. Parallel transverse discs have compactly
contained rims off the zero set. Fubini gives finite square integral
on almost every disc. Part (a) removes the isolated singularities.
A strict violation of the common rim bound would persist on an open
set of centers, contradicting the maximum principle on those discs.
Theorem 1.6.1 now gives a holomorphic extension. A second application
of Fubini shows that the zero set has volume zero, so the extension
preserves the norm.

[The planar Bergman dichotomy](Chapter05/PlanarDimension.lean) on p. 161
(`p161_l61`) has a supplied proof. Lebl gives a citation. Fix a nonzero
square-integrable holomorphic function f and a point p where f(p) ≠ 0.
If the complement has positive area, choose a bounded subset of positive
area and integrate (w − p)²/(w − z) over it. This bounded holomorphic
multiplier has nonzero derivative at p, so its powers times f are
independent. For a null complement, subtract a multiple of the divided
difference at p from each divided difference at a to cancel the 1/z
term at infinity. Recording that multiple in an extra scalar coordinate
makes any dependence give an identity Qf = P with polynomials P and Q.
At an index with nonzero coefficient, Q is nonzero. The quotient P/Q
is square-integrable off the zeros of Q in the plane. Exercise 5.2.3(b)
extends it with unchanged norm, contradicting Exercise 5.2.2(a). Both
exercises and the evaluation map on p. 162 come later in the book.
Their proofs are independent of this dichotomy.

[Surface measure for the Hardy space](Chapter05/SurfaceMeasure.lean)
on p. 165 (`p165_l18_area`) has a supplied construction. Lebl uses
ordinary surface area without detailing it. Normalize Euclidean
Hausdorff measure in dimension 2n − 1 by matching Lebesgue volume
on flat hyperplanes. Propositions 2.2.6 and 2.2.9 give local graphs.
The graph map is Lipschitz on a compact coordinate disc, so a
neighborhood in the boundary has finite area. Compactness gives
finite total mass. Projecting a relative neighborhood onto the
base gives a neighborhood there. The Lipschitz projection therefore
forces positive area on the original neighborhood. These two properties
apply to the boundary measure in the Hardy space of any bounded
smooth domain.

[Poisson reproduction](Chapter05/Dirichlet.lean) on p. 165
(`p165_l35`) now has a supplied proof for all bounded smooth domains
in positive complex dimension. Lebl gives an overview of the kernel
argument and states harmonic reproduction without proof.

1. [Harmonic measure](Chapter05/HarmonicMeasure.lean) represents
   interior evaluation on continuous harmonic traces by a positive
   measure. The maximum principle makes evaluation a contraction in
   the supremum norm. A norm-preserving extension fixes constants and
   is positive, so Riesz–Markov applies. The same module derives a
   uniform exterior sphere radius from the smooth defining functions.
2. [Surface domination](Chapter05/SurfaceDomination.lean) moves a pole
   distance r into a tangent exterior ball of radius R. The resulting
   exterior Poisson kernel is at least Rr/(2r)²ⁿ on the boundary cap of
   radius r. At an interior point it is bounded in terms of the distance
   to the complement. Reproduction bounds the measure of the cap by a
   constant times r²ⁿ⁻¹. Hausdorff coverings give domination by surface
   area and hence bounded evaluation in the L² trace norm.
3. The [representing vector](Chapter05/Dirichlet.lean) lies in the
   closure of the continuous harmonic traces. The ball formula on p. 80
   controls the oscillation of harmonic functions on interior balls.
   Applied to the unit ball of the trace space, it proves continuity
   of the representing vectors in L². Pairing against those vectors
   reproduces every harmonic function continuous on the closure.

The argument shares the line derivative and maximum principle calculation
with the [ball formula](Chapter02/SphericalPoisson.lean).

[Equation (5.2)](Chapter05/SzegoExpansion.lean) on p. 166
(`equation_5_2_general`) has a supplied proof for every smoothly
bounded domain in positive complex dimension. Use the L² densities
constructed on p. 165 to extend the basis functions holomorphically
to the interior. Integrating continuous holomorphic traces against
any two reproducing densities gives the same values. By density the
Hardy evaluations, Riesz vectors and Szegő kernels agree. Apply
the abstract expansion `equation_5_2` to these evaluations. Reflecting
the second coordinate takes each compact subset of U × U* to a
compact subset of U × U, so the series converges uniformly there.

The initial review used text and images. The graph, Bochner–Martinelli,
Bergman dimension, surface measure, Poisson and Szegő proofs have
also been checked locally in Lean. No Chapter 5 records remain open.

## Chapter06

The 294 records cover 66 exercise headings (9, 11, 4, 7, 9, 8, 11 and 7
by section). The 89 exercise records include subparts, alternatives,
counterexamples and intermediate claims: 86 drafts, 3 open. The distinct
exercise labels across Chapters 1–6 match the source: 66, 122, 42, 57, 18
and 66. This is an inventory, not a count of solved exercises.

On pp. 170–171, `p170_l34` uses Theorem B.25 on the vertical discs.
The new proof differentiates the logarithmic derivative integral on the
base. Its integer values and connectedness give the constant count as
in the text. The central fiber with an isolated zero of order k gives
the starting count by `centralOrder`.

The contour construction of the Weierstrass polynomial on page 172
(`p172_l17`) now follows Lebl's argument. Assign a label to each copy
of each zero independently on every fiber. The power sums equal the
integrals with monomial weights. Differentiating on the base gives
holomorphy, and Exercise 6.2.1 expresses each elementary symmetric
function as a polynomial in those sums. The coefficient formula then
gives the Weierstrass polynomial, including its central specialization.
The earlier implicit construction of the preparation theorem remains
available independently.

Exercise 6.2.2 (p. 173, `exercise_6_2_2`) now has the requested
double induction. Carry a degree bound for every larger number of
variables so that lifting the same polynomial expression preserves
the bound. After specializing one variable to zero, lift and subtract.
Symmetry gives divisibility by each variable. Dividing by their
product leaves a symmetric polynomial of strictly smaller degree.
The earlier leading-term argument remains a separate alternative.

Exercise 6.2.3 (p. 174, `exercise_6_2_3`) applies the polynomial
theorem to each sum of permuted monomials. Use the universal monic
family with alternating, reversed coefficients to realize all small
elementary tuples by small roots. Absolute convergence at one diagonal
point then gives uniform convergence of the transformed polynomial
series. Its holomorphic limit has a convergent Taylor expansion.
Averaging over the permutations recovers the given germ.

The supplied proof of Exercise 6.2.4 (p. 174, `exercise_6_2_4`)
uses root confinement and the result of Exercise 6.2.3. No continuity
of the enumeration is assumed. The elementary functions are signed
coefficients and vanish at the origin. The holomorphic composition
with those coefficients therefore agrees with the desired germ.

The global ordering after Proposition 6.3.2 (p. 177, `p177_l33`)
now has a supplied proof of the analytic continuation step. Disjoint
tubes identify the graph locally with a product with a discrete set.
Lift the inclusion from each initial zero. If two lifts ever coincide,
uniqueness from that point forces agreement back at the initial point.
Every branch agrees locally with the holomorphic root in its tube.

The contour selection in Theorem 6.3.3 (p. 178, `p178_l16`) now
uses two concentric circles at each distinct zero. Separate the closed
outer discs and apply the earlier confinement proof to the open inner
discs. Both cycles miss every nearby zero, wind once at each such zero
and have zero index outside the domain. This supplies the winding
argument using Appendix B cycles for the outer contour in Figure 6.4.
It also covers the empty central fiber by the empty cycle.

Exercise 6.3.4 (p. 180, `exercise_6_3_4`) follows the perturbation
hint. Join nearby regular values in small balls with the discriminant
removed, choose a root near the prescribed initial zero and lift along
the regular covering. The supplied limit argument takes a cluster
point in the product of copies of the compact closed fiber domain.
The boundary hypothesis keeps the limiting zeros in the domain.
Separate the finitely many zeros over any fixed time. Connectedness
traps each sufficiently close lift on a short interval in the chosen
root neighborhood, so the limit is continuous even at collisions.

The drafts cover germs and convergent series, preparation by an implicit
coefficient system, analytic division, root confinement and local sheets.
For the discriminant, translated monic factors record all multiplicities.
A symmetric sum over choices of root positions gives the geometric difference
product up to a constant on the maximum-count locus. This argument is
independent of Radó's theorem. The source's positive-index convention
excludes zero-free families. A corrected version allows count zero.

Further drafts treat local Noetherianity, finite equations, homogeneous
cone ideals, the principal-ideal Nullstellensatz, regular-locus density
and dimension, irredundant decompositions of analytic germs, the cusp,
crossings, quadrics and a globally irreducible nodal curve with reducible
germ. Segre results include independence of regular connected
complexifications, local fiber regularity, reciprocity and extension of
regular germs. The ledger separates the empty-set exception in 6.5.10,
the obstruction to fixed-parameter interpolation in 6.7.8
and the counterexample to the converse in 6.7.9.

Lebl states Theorem 6.5.11 on p. 187 without proof. The supplied
[dimension argument](Chapter06/SingularDimension.lean)
(`theorem_6_5_11_dimension`) extends the patch argument of Exercise
6.6.4 to arbitrary codimension. Flatten a regular patch in the
singular locus and tilt a transverse line while fixing the patch.
Project along the line. A regular graph downstairs lifts on a smaller
open set, as in `p194_l39`, so a bound on regular dimensions descends.
If the bound were the dimension of the patch, induction and separation
of the sheet of height zero would make the patch agree locally with
the whole variety somewhere. That point would be regular.

The [projection step](Chapter06/CriticalProjection.lean)
(`theorem_6_5_11_projection`) uses the finite sheets of pp. 189
and 194. Fix an adapted projection at an irreducible germ. At a
point where it is locally injective on X, exactly one sheet tends
to the point along a convergent subsequence of labeled fibers.
[Interpolation](Chapter06/SheetDifferentials.lean) prescribes a
first derivative there and separates the other limiting values.
Taking the product over the sheets gives an equation on the whole
cylinder with the desired vertical derivative.

These equations complete the projection to a local biholomorphism.
The inverse theorem and openness of projection then give a flat
chart. Hence the failure of local injectivity is cut out on X by
the Jacobians of all holomorphic completions. One such critical
locus can include regular points.

The [irreducible case](Chapter06/TiltedProjections.lean) of Theorem
6.5.11 (`theorem_6_5_11_irreducible`) now gives equations for the
singular locus at every point where the germ is irreducible. The
supplied proof starts with the pure representative from p. 194 and
one finite projection π. For each choice P of k free coordinates,
apply elimination to πz = tPz on X with t as parameter. Each point
coordinate satisfies a monic polynomial in a common neighborhood.
Thus small tilts π − tP still have isolated central fiber.

Choose k + 1 such tilts for each P. On a regular graph with free
coordinates P, the derivative loses rank only when t is an eigenvalue
of the derivative of π on that graph. At least one tilt therefore
projects the graph injectively near the point. The finite intersection
of the critical loci on X cuts out precisely the singular points
near the center.

The [branch argument](Chapter06/SingularBranches.lean) completes
Theorem 6.5.11 (`theorem_6_5_11`) in all dimensions. Apply Proposition
6.7.3 to the germ at a point. A regular germ of the union lies in
one branch by primality. If a second branch met the first there, it
would be locally contained in the first. On a representative of the
second branch with connected regular locus, this containment would
extend back to the center, contradicting irredundancy. Away from
all other branches a regular chart is already a chart of the union.
Thus the singular locus near the center is the union of the singular
loci of the branches and all their pairwise intersections.

The supplied proof uses the independently proved decomposition and
local projection results of §6.7. The topology and chart comparison
proved earlier give relative nowhere density and the dimension drop.
For each nonempty locus the regular dimensions have an attained
maximum by Lemma 6.5.10 and the ambient dimension bound.

On pp. 171–172, the literal boundary assertion `p171_l52` stays open.
The function z(4 + (z − 1) exp(1/(z − 1))) has just one simple zero
in the unit disc and extends continuously to its closure. Its logarithmic
derivative on the circle cannot be integrable, since that would make
1/(z − 1) integrable too (`p171_l52_counterexample`). The supplied
inner-circle interpretation `p171_l52_inner` works for the printed
hypotheses. The preparation setting already gives holomorphy around
the closed disc, and `p171_l52_powers` gives the stated formula there.

Exercise 6.4.7 (p. 182, `exercise_6_4_7`) now has a supplied
proof. Neither factor can vanish identically on the vertical axis.
Prepare both factors as in the proof of Theorem 6.4.2. To compare
their product with the original polynomial, the proof uses uniqueness
of Weierstrass division. The polynomial remainder has analytic quotient
and remainder zero as its other description, so every coefficient
vanishes. Irreducibility in the smaller polynomial ring finishes.

Theorem 6.4.2 (p. 182, `theorem_6_4_2`) follows Lebl's induction
on dimension. Translate to zero and choose a regular vertical direction.
A monic factor specializes to a monic divisor of a power of X, hence
to the power of its own degree. Split until irreducible and apply
Exercise 6.4.7. For uniqueness choose one direction for the entire
product and prepare each germ in both decompositions. Uniqueness of
division gives mutual divisibility of the two polynomial products.
Unique factorization over the smaller local ring then matches the
factors up to order and units. The induction starts in dimension zero
with the constant germs, which also proves the one-variable case.

The two discriminants for an irreducible Weierstrass polynomial
(p. 180, `p180_l17`) agree. Lebl points ahead to the component
exercises. This supplied proof extracts only the needed generic
simplicity using the local ring theorem on p. 182. Over its field of
fractions the polynomial and derivative are coprime. Clearing the two
denominators gives a nonzero germ. Where it does not vanish the
specialized roots are simple, so the maximum geometric count equals
the degree. The label products agree there by permutation invariance
and vanish together at every collision. This proof does not assume
the later connectedness assertion in Exercise 6.6.2.

Exercise 6.6.1 (p. 189, `exercise_6_6_1`) uses the connected
regular locus criterion of Exercise 6.7.3. The supplied proof of
nonredundancy confines both factors' roots near zero and takes a
simple fiber there. Positive degrees give a root on each side and
simplicity prevents either from belonging to the other factor.
The two proper zero sets would decompose the hypersurface.

The component identification on p. 194 (`p194_l18`) now uses
the UFD property as in the text. For any nonzero defining germ,
primality of the vanishing ideal forces an irreducible subgerm into
the zero germ of one factor. By the principal Nullstellensatz that
factor generates its entire vanishing ideal. This proves maximality
and its converse. `sameHypersurfaceComponent` proves that two such
zero germs coincide precisely for associate factors. The argument
at the germ level is independent of the representative and
connectedness arguments of Exercise 6.6.2.

The simultaneous face condition in Theorem 6.6.5 (p. 191,
`p191_l10`) stays open as printed. The supplied [four-line
counterexample](Chapter06/FourLineGenerator.lean) (`p191_l10_generator`)
verifies the hypotheses at the origin. The zero set of zw(w − z)(w − iz)
is a pure hypersurface by Theorem 6.5.9. The polynomial generates its
whole vanishing ideal there. Divide a vanishing germ by one linear
factor at a time. Each quotient vanishes on the other lines away from
the origin and hence also there by continuity along those lines.
Any frame avoiding both open faces would make
the weighted squared coordinate norms agree along all four lines.
Polarization gives equality everywhere, impossible for an invertible
map (`p191_l10_counterexample`). Once each vertical direction has
its own isolating circle, compactness gives separate boxes with a
common smaller neighborhood (`p191_l10_separate`). This repairs
the boundary step only.

Example 6.8.2 (p. 197, `example_6_8_2_levi`) now has a supplied
calculation of the Levi form. Differentiating the defining polynomial
gives the complex tangent equation. The two free coordinate vectors
lift to tangent directions of opposite sign. Pairing a radical vector
with both lifts forces its first two coordinates to vanish, and
tangency then forces the third to vanish.

Exercise 6.8.1 (p. 198, `exercise_6_8_1`) has a supplied proof of
Levi degeneracy. The derivative of the graph embeds the free
directions into the complex tangent. The mixed Hessian chain rule
makes that image totally isotropic. Above half dimension its
annihilator is too small to receive an injective pairing, so the
radical contains a complex line.

Exercise 6.8.2 (p. 198, `exercise_6_8_2`) reuses the isotropic
graph tangent from Exercise 6.8.1. In this supplied proof, any
nonzero mixed pairing would allow a multiple of a graph direction
to be added to a test vector to make the diagonal value minus one.
Nonnegativity rules this out and gives the full nullity bound.

Exercise 6.5.8 (p. 186, `exercise_6_5_8`) has a supplied proof
of the equivalence between regularity and biholomorphic flattening.
Subtracting the graph and translating the free variables gives
the forward map and its local inverse. In the reverse direction,
independent coordinate rows of the parametrization differential
give a square invertible minor. The local inverse theorem on that
projection recovers a graph in the original coordinates.

Exercise 6.6.4 (p. 190, `exercise_6_6_4`) follows the projection
hint in every neighborhood of the patch. After flattening, a local
equation must be nontrivial somewhere in the box, since otherwise
the analytic set would have interior. A smaller box on that vertical
slice has no zeros on its circular face. Off the discriminant the
tube containing the zero section has just that one sheet. This
gives local agreement with the whole analytic set there, hence
with its regular part.

Exercise 6.8.5 (p. 200, `exercise_6_8_5`) has a supplied proof
of isolation in the Segre fiber. Subtracting the two pure slices
of the polarization leaves a critical function with Hessian twice
the Levi form. On a chord to another intersection point, Rolle's
theorem gives two zero directional derivatives and a zero second
directional derivative, possibly at three different points.
Compactness of the sphere and strict positivity on the complex
tangent rule this out for all sufficiently short chords.

Exercise 6.8.6 (p. 200, `exercise_6_8_6`) uses Proposition
6.8.4 and Exercise 6.8.5 as requested. Shrink the parameter disc
into a single patch. Its image lies in the Segre fiber and hence
is locally constant by isolation. The identity theorem then
extends constancy over the original domain.

Example 6.8.7 (p. 202, `example_6_8_7_general`) now covers
every positive horizontal dimension. The imaginary vertical
derivative of the graph equation is one. A horizontal slice is
a closed ball in its plane, and its diameter is twice its radius.
The same continuation argument used in dimension two forces a
point outside the slice if the local germ extends inside the
hypersurface in one fixed neighborhood.

The [quadric cone](Chapter06/QuadraticCone.lean) supplies the
obstruction on p. 197 (`p197_l09_obstruction`). The parametrization
(u,v) ↦ (u²,uv,v²) of xz = y² covers the surface. Pullback gives
global irreducibility by the identity theorem and local irreducibility
at the vertex by primality of the kernel on germs.

For an injective holomorphic map from an open subset of the plane
ℂ² into the cone, the first and last coordinate germs at a preimage
of zero cannot have a common nonunit factor. Its zeros would be
isolated, contrary to Exercise 1.2.21. By Theorem 6.4.2 and the
existence of square roots of units, the map lifts through the
parametrization. The lift is injective, so its image contains a
neighborhood of zero. Opposite nonzero points there would have the
same image on the cone.

The broader resolution statement (`p197_l09`) remains open. The
quadratic map identifies opposite points even away from the vertex,
so it does not give a resolution.

Example 6.8.1 (p. 197, `example_6_8_1`) follows the printed
normalization at an arbitrary point. Flatten the regular holomorphic
level and rotate the last coordinate. In these coordinates the real
hypersurface has a smooth graph with zero first derivative. Smooth
division by the remaining real coordinate gives the stated factor.
Restricting to the horizontal plane gives the zero germ, and the
mixed Hessian chain rule transports vanishing on all complex
tangents back to the original coordinates.

Example 6.6.2 (p. 189, `example_6_6_2`) now has a supplied proof
that the matrices of rank below two form a pure four-dimensional
subvariety. The three minors give global equations. The row and
column through any nonzero entry give a local graph. A hypothetical
regular chart at the origin would meet these graphs along a punctured
coordinate axis, so would also have dimension four.
The supplied proof of the singularity assertion (p. 189,
`example_6_6_2_singular`) rules out such a chart. An omitted
coordinate axis would violate the local graph identity.

For the last assertion on p. 189 (`example_6_6_2_generators`),
Lebl gives no proof. The supplied [argument](Chapter06/RankEquations.lean)
applies the local analytic Nullstellensatz to the proposed pair
and the three minors x, y, z. Equality of the radicals would let
us express equal powers of the three minors using two rows of
coefficients. Compare this presentation with the diagonal one,
replacing a row at a time. Expanding by cofactors forces (xyz)^m
into the ideal generated by the three (m+1)-st powers.
The [differential pairing](Chapter06/MinorPairing.lean) rules this out.
Substitute the six commuting partial derivatives in the same product
of minors and evaluate at zero. This kills the whole ideal and gives
a nonzero value on (xyz)^m.

The component step in the proof of Theorem 6.6.1 (p. 188,
`p188_l23`) now includes the argument that a component selects
entire local sheets. In a root tube meeting the component, take
a nearby regular point of the pure hypersurface. Its chart has
the full base dimension and projects injectively. Holomorphic
inversion gives an open piece of the sheet, which extends by
the identity theorem. Connectedness puts the whole sheet in
the component. Its number of sheets is locally constant, hence
constant and positive on the discriminant complement.

The component product on p. 188 (`p188_l32`) is now a
Weierstrass polynomial. The locally ordered roots give bounded
holomorphic coefficients independent of the ordering, so Lebl’s
Riemann extension theorem applies. Translate a given root to zero and isolate it on a small disc.
The argument principle preserves its positive count for nearby
coefficients. Regular fibers therefore approach every zero. This
proves the closure assertion and forces every central root to vanish.

The last component step of Theorem 6.6.1 (pp. 188–189,
`p188_l54`) gives the finite product on the adapted cylinder.
A single fiber bounds the number of components by the degree.
Exercise 6.6.4 rules out an open regular patch over the discriminant,
since it would contain part of a vertical line. Regular points are
dense, so taking the finite union of component closures recovers
the full hypersurface. The product of their equations is holomorphic.

Exercise 6.6.3 (p. 190, `exercise_6_6_3`) now has a supplied
proof for every pure hypersurface germ. The identity theorem
produces a nonzero equation from the local equations. Tilt its
vertical direction, prepare it on a small product, and form the
component product. Distinct components have disjoint roots off the
discriminant, so this product has only simple roots there. Divide
an arbitrary vanishing germ. The low-degree remainder vanishes on
each nearby simple fiber and its coefficients vanish by continuity.
Transport the generator back to the original coordinates. The empty
germ has unit ideal.

Theorem 6.6.1 (p. 188, `theorem_6_6_1`) now combines the
principal ideal from Exercise 6.6.3 with the local zero germ
recovery of Exercise 6.5.2. The same equation defines the original
analytic germ and generates its full vanishing ideal.

Lebl mentions higher codimension before Corollary 6.6.3 without
giving the argument. The supplied [simultaneous preparation
step](Chapter06/SimultaneousPreparation.lean) (`p189_l31_preparation`)
starts with an isolated vertical plane as in `p194_l39`. Eliminate
one variable at a time to get [analytic projected germs](Chapter06/ProjectedGerms.lean).
Keeping the graph of each vertical coordinate gives a Weierstrass
polynomial over the same base. On a regular chart, separate the
coordinate roots in turn. Projection becomes injective on a smaller
patch, hence has open image there. This proves that the projected
germ fills a neighborhood and that regular points above any dense
subset of the base are dense upstairs.

The supplied [regular sheet argument](Chapter06/RegularPieces.lean)
(`p189_l31_sheets`) adapts the hypersurface argument on pp. 188–189.
Take the product of the discriminants of all the coordinate polynomials.
Away from its zero set, [order the roots locally](Chapter06/VectorSheets.lean).
If a tuple of branches meets the variety, projection of a regular patch
and the identity principle put its entire graph in the variety. Each
connected component meets a fixed finite fiber. Their relative closures
cover the representative and have pure dimension and connected regular
loci.

The supplied [higher-codimension decomposition](Chapter06/AnalyticPieces.lean)
on p. 189 (`p189_l31`) finishes the proof. For each entire test
function, take the product of the differences of its values at the
given point and at the points of a component fiber. The product is
bounded on the cylinder and extends by Theorem 1.6.1. It vanishes on
the relative closure of the component. Conversely, approach a point
outside this closure through regular fibers. Pass to a subsequence
on which all sheet values converge. A product of coordinate differences
separates the point from every limit. The corresponding equation
therefore excludes the point, even when some limits coincide. This
gives analytic pieces in one common neighborhood in every dimension.
The empty germ uses the empty family.

Corollary 6.6.3 (p. 189, `corollary_6_6_3`) uses the same
finite component factors. Near a point off the discriminant, a
connected graph patch stays in its component. Each component is
therefore contained in the regular locus of its own factor and
is dense there. This gives both the dimension and the connected
regular locus after returning to the original coordinates.

Exercise 6.6.2 (p. 189, `exercise_6_6_2`) now has a supplied
factorization proof. In each disjoint root tube the exponent of
the linear factor is the vertical multiplicity. It is constant
on a connected component away from the discriminant. The component
polynomials raised to these powers reproduce the root multiset of
the original prepared polynomial. Continuity extends that identity
across the discriminant. The preparation unit stays nonzero on the
same product neighborhood.

Exercise 6.6.6 (p. 190, `exercise_6_6_6`) now has a supplied
proof for the closure relative to the ambient open set. A regular
chart supplies a connected neighborhood within its component.
In each adapted cylinder select the sheet components mapping into
the chosen component. Their factors give a local product equation.
The same argument applies to any union of regular components and
purity follows by comparison at nearby regular points.

Exercise 6.7.3 (p. 193, `exercise_6_7_3`) now includes the
reverse implication. Take relative closures of one regular
component and the union of all the others. Their union is the
hypersurface by density. Each misses the other’s regular patches,
so a separation would give a global analytic splitting.

Exercise 6.7.2 (p. 193, `exercise_6_7_2`) now supplies the
small representatives in the forward implication. Restrict first
to the requested neighborhood where both representatives agree.
Apply the local construction of Corollary 6.6.3 there. The prime
vanishing ideal contains the intersection of the finitely many
factor ideals, so one piece already has the whole germ. Its regular
locus is connected. The reverse implication uses the previously
proved restriction of a hypothetical splitting.

Page 194 (`p194_l03`) extends the global criterion of Exercise 6.7.3
to every nonempty analytic subvariety. Lebl omits the general proof. The
supplied argument uses the finite germ decomposition of Proposition
6.7.3 and the isolated vertical plane from the proof on pp. 194–195.
These forward references are independent of the criterion.

The [simultaneous polynomial equations](Chapter06/PureEnvelope.lean)
enclose each germ in a pure analytic germ of the same local dimension.
For an [irreducible germ](Chapter06/IrreduciblePatches.lean), primality
selects a single piece from the construction on p. 189. A maximal
regular chart gives agreement on an open patch. The equations of the
original germ then propagate along the connected regular locus.

Given a [separation](Chapter06/RegularSeparation.lean) of the regular
locus, take a connected sheet dense in each irreducible germ. Away
from the other components its points are regular on the full variety.
Inside a graph chart a single equation of the other components gives
a dense connected nonzero locus whenever the chart meets their
complement. This forces each local component to one side. The
relative closures of the sides are finite analytic unions locally.
Together they would give a global splitting. The opposite implication
is the previously proved general direction of Exercise 6.7.3.

The no-separation formulation on p. 194 (`p194_l03_preconnected`)
extends the criterion to every subvariety. If the variety is empty,
each member of any decomposition is empty and its regular locus
admits no separation. Otherwise Lemma 6.5.10 gives a regular point,
so the stronger connectedness result `p194_l03` applies.

The [local parametrization theorem](Chapter06/LocalParametrization.lean)
on p. 194 (`theorem_6_7_4_corrected`) has a supplied proof in every
dimension. Take the isolated vertical plane of pp. 194–195. Prepare
the coordinates of the irreducible germ over one base as on p. 189.
All limiting heights satisfy the same monic equations, whose roots
lie strictly inside the vertical ball. This excludes the vertical
boundary and makes the full projection proper.

Over the complement of a common discriminant, primality selects one
analytic component closure near zero. Every sheet component projects
onto the regular base, and all its heights tend to zero at the origin.
It therefore meets the selected closure and belongs to that component.
The resulting manifold is dense in the whole representative. Local
orderings give holomorphic inverse branches and a fixed positive fiber
size. The sheet index is locally constant, giving a covering chart.
Parts (i) and (ii) (`theorem_6_7_4_i`, `theorem_6_7_4_ii`) reference
these conclusions in the same proof. The independent proof of
part (iii) also applies to reducible germs.

The printed `theorem_6_7_4` stays open as incorrect at dimension zero.
The germ of the origin alone is regular of dimension zero by p. 185
and hence irreducible. Its base is a point, which has no nonempty
strict analytic subset as required on p. 182 (`p182_l42`). The proof
shows this obstruction and uses the empty exceptional set in exactly
this case. In positive dimension a coordinate hyperplane can be added
to ensure a nonempty proper discriminant before selecting the sheets.

Exercise 6.7.4 (p. 194, `exercise_6_7_4`) now proves local
parametrization in pure codimension one. The adapted cylinder
records both the linear change at the origin and avoidance of the
vertical boundary. Every distinguished factor specializes to a
power at the origin. Consequently all the components off the
discriminant meet every neighborhood there. The single factor
given by primality therefore accounts for every sheet. The
projection is a covering off the discriminant and is proper on
the entire restricted variety.

The continuation argument of Theorem 6.7.6 (pp. 195–196,
`p195_l31`) now constructs the permutation of a finite covering
and the common power substitution. A translated logarithm on each
successive sector tracks the sheet. The resulting branches are
bounded and extend at zero, where the central fiber determines
the value.

Exercise 6.7.5 (p. 196, `exercise_6_7_5`) now uses exactly
the degree of the irreducible Weierstrass polynomial. The
exceptional germ in the Bézout identity has isolated zeros in
one variable. Thus the punctured disc has all the sheets, and
primality makes their union connected. The lifted images are
open and any two meeting images agree, so one lift covers the
whole punctured curve. Evaluation identifies the cyclic group
with a fiber. Its order is the degree, and two logarithms
lifting to the same point differ by complete cycles. This gives
injectivity. Every point over the disc occurs, including zero.

Exercise 6.7.6 (p. 196, `exercise_6_7_6`) now supplies the
product for a general one-dimensional plane germ. Prepare
one containing equation after a single linear change. Factor
the distinguished polynomial and apply Exercise 6.7.5 to each
irreducible factor. Restrict the remaining equations to each
disc. Each disc lies in the variety near the origin or meets
it only at the origin. Local dimension one excludes an isolated
point. All determinations of each fractional power occur in the
product over roots of unity.

Exercise 6.7.11 (p. 197, `exercise_6_7_11`) now treats the
image at every parameter of a nonconstant analytic disc. Apply
preparation to one nonconstant coordinate and divide the other
coordinate equation by the prepared polynomial. Their resultant
vanishes exactly at simultaneous solutions. Shrinking the target
keeps the roots inside the parameter disc. A transverse slice
meets the image only at the central value, so the hypersurface
trichotomy gives dimension one.

Theorem 6.7.6 (pp. 195–196) now has a proof for local
dimension one at the origin and a counterexample for global
dimension one alone. In higher codimension Lebl invokes local
parametrization without proof. The supplied reduction eliminates
one vertical coordinate at a time. Prepare one defining equation
and divide the others by its polynomial. A combination of the
remainders detects simultaneous roots because the bad scalar
parameters form a finite union of finite sets. The resultants
cut out the projection. Root confinement preserves the isolated
central fiber. Each lift uses the plane branches already obtained
by continuation and removal. If every branch failed some
equation away from zero, the downstairs curve would have no lift.

Page 184 (`p184_l32`) gives the full analytic Nullstellensatz.
The supplied proof reduces to a prime ideal and projects along
a prepared coordinate. Resultants detect simultaneous roots of
the divided equations. The projected vanishing ideal is the
contraction of the prime by induction. A monic relation then
recovers the prime upstairs.

The correspondence on p. 184 (`p184_l37`) is an equivalence
on membership germs. A finite presentation of each radical ideal
provides its inverse image by the Nullstellensatz.

The structure sheaf on p. 184 (`p184_l62`) uses functions
on relative open sets that are locally restrictions of ambient
holomorphic functions. Restriction preserves ring operations,
compatible sections glue uniquely, and restriction of germs
identifies the quotient local ring with the stalk.

In Exercise 6.6.7(a) (`exercise_6_6_7_a`), straightening the
lines preserves the local division property of a reduced equation.
Comparing with the reduced sheet product in both directions gives
the full vertical order as the generic root count. Compactness
excludes additional zeros in the rest of the prescribed disc.

Exercise 6.6.7(b) (`exercise_6_6_7_b`) keeps the simple root at
the pivot. Around each other root, scale the pivot height to one
and apply part (a) to the local prepared polynomial. Choose the
tilt in the finite intersection of these dense open families.
The resulting disjoint sets of intersections exhaust the count
with multiplicity.

For Example 6.6.4 (`p190_l28`), the discriminant inverse
image contains every singular point. If nonempty it has
codimension two. A sheet over a regular base patch of maximal
geometric count gives the lower dimension bound. Exercise 6.6.4
rules out a patch of full hypersurface dimension.

Theorem 6.6.5 (`theorem_6_6_5`, pp. 191–192) uses discriminants
in a finite spanning family of preparation directions. Each direction
has a separate cylinder as required by the four-line example.
The discriminant is holomorphic jointly in intercept and tilt.
On a common smaller neighborhood, every regular point admits a
nonvanishing discriminant and all singular points annihilate all
of them. Exercise 6.6.4 bounds the dimension of the singular locus.

The [finite selection on p. 192](Chapter06/FiniteDiscriminants.lean)
(`p192_l25_finite`) distinguishes the generators of the vanishing
ideal from a family of equations cutting out the singular locus.
Noetherianity supplies the former. For the latter the supplied proof
retains actual tilted discriminants from Theorem 6.6.5. In each family
choose finitely many generating its ideal of germs. Every other test
then vanishes on their common zeros near the point, initially on a
neighborhood depending on the tilt. Baire gives a common radius on
an open patch of tilts. The identity principle propagates vanishing
to the whole parameter ball. Intersect the neighborhoods from the
finite spanning family.

The supplied [basis construction](Chapter06/BasisDiscriminants.lean)
(`p192_l25_frame`) sharpens this bound. One discriminant per basis
vector suffices if each direction has its own prepared disc and
linear height function. Start with the regular locus. At each step
[choose a direction](Chapter06/GenericProjection.lean) transverse
to countably many regular points dense in the remaining analytic set.
The tilt argument of Exercise 6.6.7(b) and Baire give one projection
detecting a dense subset while avoiding the span of the previous
directions. Its zeros in the remaining set have strictly lower
dimension by the agreement argument used for Theorem 6.5.11.
After as many cuts as the ambient dimension no regular point remains
near the center.

The supplied [coordinate correction](Chapter06/CoordinateDiscriminants.lean)
(`p192_l25_coordinate`) uses the dual coordinates of that same basis.
[Translate the heights](Chapter06/RecenterDiscriminant.lean) on each
parallel line and shrink the disc to isolate the central root.
Off the old discriminant the roots have continuous local labels.
The new boundary avoids all roots, so the number inside stays locally
constant. Density of the new regular base then gives the full new
count. Every regular point detected by an old test is still detected
by its coordinate replacement. Conversely, a nonzero coordinate
discriminant gives a regular graph on the hypersurface.

Thus one frame and one generator of the hypersurface ideal suffice
to cut out the singular locus **on the hypersurface**, using one
discriminant per coordinate. The radii may vary with the coordinate,
as required by the face obstruction on p. 191. The printed assertion
that every initial frame can fail (`p192_l25`) stays open as incorrect
on this reading. The proof establishes existence. It leaves open
genericity of the successful frames and makes no claim that the
discriminants generate the ambient vanishing ideal.

Exercise 6.8.3 (`exercise_6_8_3`) uses two crossing lines in a
smooth real hypersurface. The maximum principle on discs and
finite projection of arbitrary contained germs show that the
crossing contains every such germ through the origin.

Corollary 6.8.6 (`corollary_6_8_6`) uses the double Segre
construction on discs selected through nonisolated points by
successive finite projections and branch lifting. The maximum
argument uses the closure of the disc locus. This proves the
corollary independently of the general singular-germ extension.

Theorem 6.8.5 (`theorem_6_8_5`) extends every contained
germ in one polarization patch. For each irreducible component,
a holomorphic parametrization of a smaller patch tests inclusion
in analytic subsets of the prescribed neighborhood. Finite
projection and prime contraction prove this even at a singular
center. Polarize on each patch, take the double Segre set and
unite the finitely many resulting extensions.

The direction choice on pp. 194–195 (`p194_l39`) now holds
in arbitrary codimension. A base graph lifts locally to one
of the separated sheets, giving the dimension bound needed
to choose the remaining coordinates by induction.

Part (iii) of Theorem 6.7.4 (`theorem_6_7_4_iii`) now
constructs the product neighborhood and proves properness
on the whole restricted subvariety in arbitrary dimension.

The analytic disc on p. 195 (`p195_l07`) is now constructed
for locally irreducible curves in every ambient dimension.
The map is a topological embedding even at a singular point.

Exercise 6.7.7 (p. 196, `exercise_6_7_7`) uses the local
parametrization theorem as requested. Fix its product neighborhood
and [lift a line](Chapter06/LineLift.lean) through the projected
center and target. The projection remains open at each point by
repeating preparation with the same vertical plane. Thus the lift
has no isolated points, even when the line lies in the discriminant.

To select a [component through the target](Chapter06/CurveComponents.lean),
the argument on p. 194 now retains a regular point whose side of any
separation accumulates on the chosen local germ. Take the relative
closure of its regular component. The line coordinate has finite
fibers, so Exercise 1.2.21 rules out regular dimension two or more.
Properness gives a minimum of its modulus over the component. At a
positive minimum its reciprocal would have a maximum on the disc
of p. 195. Constancy would contradict finite fibers. The unique
point over zero is therefore on the curve.

Exercise 6.7.8 (`exercise_6_7_8_counterexample`) fails even
when the representative can be unbounded. On the surface
xy(x−1) = 1, with a free third variable, every eligible disc
omits x = 0 and x = 1. The Schottky estimate of Appendix B
bounds the x projection of all values at parameter one half.
The bounded-set obstruction then forces x to be constant.
The exercise remains open as printed.

Exercise 6.7.9 now has both a proof of the forward implication
and a counterexample to its converse. A class of points reachable
by finite chains of discs and its complement are both subvarieties.
Global irreducibility then forces any nonempty class to be all of X.
Exercise 6.7.10 propagates an attained maximum along the resulting
chain using harmonic comparison and the disc maximum principle.

The general resolution assertion on p. 197 remains open.

## AppendixA

Page 203 has no exercises. The drafts relate positive and zero-based
indices, identify the fiber of a bijection with the singleton of its
inverse value, and express compact support using closure in the domain.
The other records reuse standard facts and definitions. Purely typographic
conventions are noted in the exclusions. No new gaps were identified.

## AppendixB

Pages 204–215 cover B.1–B.38 and the surrounding definitions, claims and
examples, with no exercise headings. The drafts include winding numbers
and Cauchy integrals on cycles, Morera, Taylor and Laurent expansions,
maximum principles, normalized Riemann maps and disc automorphisms,
normal families, poles and residues, the weighted argument principle,
Rouché and Hurwitz, holomorphic reflection, and infinite product criteria.

The [interior winding claim](AppendixB/Interior.lean) on p. 205
(`p205_l53_interior`) has a supplied proof for any bounded component
of the complement of a simple closed path. Translate the point to
zero and lift the path to a continuous logarithm. A zero index would
make the logarithm single-valued on the trace. Extending it over the
component and exponentiating would contradict the large-circle
argument in [Chapter 0](Chapter00/Jordan.lean).

For nonzero index k, divide the logarithm by k and exponentiate.
The new loop winds once and must meet each rotation of itself.
Otherwise its index on a disjoint rotated copy would be constant,
yet the closest and farthest points have indices one and zero.
For the rotation through 2π/k, taking kth powers sends the two
meeting points to the same point of the original path. Simplicity
forces the rotation to be trivial, so k is 1 or −1. The proof
works independently of the number of complementary components.

[Jordan separation](AppendixB/Separation.lean) on p. 205
(`p205_l50`) has a supplied proof for the simple closed piecewise
regular paths of Appendix B. A smooth function supported near one
regular point gives a line integral with positive real part. Green’s
identity for smooth tests then forces a nonzero index off the trace,
so some component is bounded. The connected exterior of a large disc
meets every unbounded component, giving a unique one.

To rule out two bounded components, use the index calculation just
proved separately for each. Equal indices give a logarithm on the
trace of the quotient of the two linear factors. Opposite indices
give one for the product. Either logarithm would allow a continuous
removal of a single zero inside one component, contradicting the
large-circle argument.

The [boundary decomposition](AppendixB/BoundaryLoops.lean) on p. 205
(`p205_l55`) has a supplied proof. Cover the compact frontier by finitely
many arcs. In each component choose an embedded arc meeting a maximal
set of chart endpoints. Following its unused side must close a loop,
since otherwise we reach a new endpoint. In local coordinates the two
branches of the loop cover a neighborhood of each of its points, so the
compact loop fills the component. Every component meets the finite set
of endpoints.

To orient the loops, first separate points of U from points outside
its closure by their lists of winding numbers. Equal lists would give
a logarithm of the quotient of two linear factors on the frontier,
contradicting the large-circle argument. Near a given loop the other
indices stay fixed. Its two indices differ by one up to sign, so choose
the direction giving a jump of one into U. The total index minus the
indicator of U then extends locally constantly across every loop and
vanishes near infinity.

The [inside approximation](AppendixB/InsideApproximation.lean)
on pp. 205–206 (`p205_l59`) supplies Lebl’s proposed Green argument
for the Cauchy formula. Keep every closed [mesh square](AppendixB/InnerMesh.lean)
contained in U. The interior of their union eventually contains any
given compact subset of U. Real first derivatives of a C¹ function
on U are bounded on each of the resulting compact closures.

For the [integral estimate](AppendixB/MeshIntegrals.lean), orient each
square counterclockwise and cancel the shared sides. Every exposed
side has a missing neighbor and lies close to the original frontier.
A cover of that frontier by discs of mesh radius with bounded total
radius gives a uniform bound for the remaining length. For smooth
data apply Green on the squares and pass to the limit in the area
integrals. Smooth approximation and the length bound then give
convergence for every continuous function on the closure. The same
limit holds with the Cauchy kernel since a small disc about the pole
misses every sufficiently fine frontier. In particular holomorphic
data have zero integral, and applying this to the divided difference
as on p. 206 yields the Cauchy formula.

[Theorem B.2](AppendixB/Green.lean) on p. 206 (`theorem_B_2`) now
has a supplied proof of Green’s theorem for the positive boundary
cycle of p. 205. Following Lebl’s reduction, apply the formula for
one coefficient to f and to the conjugate of g. Conjugating the
second identity gives the integral against the barred differential.
The two area densities add to the exterior derivative evaluated on
the real basis 1 and i.

[Theorem B.3](AppendixB/Green.lean) on p. 206 (`theorem_B_3`)
has a supplied proof for the same positive boundary cycle. Interior
holomorphy makes the barred derivative zero. This is the only
derivative bound the cutoff estimate requires, so the integral
vanishes even when the ordinary derivative grows near the boundary.

[Theorem B.1](AppendixB/Green.lean) on p. 205 (`theorem_B_1`)
now follows from Theorem B.3 by the equivalence on p. 206.
The divided difference has zero boundary integral, and the total
index of the oriented cycle at the interior point is one. This
recovers the value there, including when the open set has holes.

The [simple-loop criterion](AppendixB/SimpleLoopCriterion.lean)
on p. 207 (`p207_l33`) has a supplied proof. Suppose every simple
closed piecewise regular loop contracts in the domain. When an
embedded arc [leaves a closed disc and returns](AppendixB/SimpleExcursions.lean),
the excursion and its return chord form such a loop. Thus one can
replace that excursion by the chord up to homotopy in the domain.
Nearby contacts also admit this replacement in a small convex
neighborhood. A last successful contact before a first failure
would leave a single excursion between them. This rules out failure
even with infinitely many excursions.

Consequently, when a path in the disc is appended to an embedded
arc, the part from first contact to the new endpoint can be replaced
by one straight segment. Having an embedded piecewise regular or
constant representative is therefore locally constant as the endpoint
moves along any continuous path. It holds at the start and hence at
the end. A loop cannot have an injective representative on the whole
closed interval, so it contracts.

`circle_count_near` gives an alternative local count by Rouché.
Chapter 6 uses `circle_moment` for the constant weight on page 170,
for the inner-circle correction on page 171 and for the power weights
in the preparation argument.

[Theorem B.33](AppendixB/Reflection.lean) on p. 214 solves the
disc Dirichlet problem centered at a real point. Boundary uniqueness
gives odd symmetry and hence zero values on the diameter. Comparing
on the upper half-disc gives the original function there. Reflection
then identifies the solution on the lower half-disc as well.

[Theorem B.28](AppendixB/Examples.lean) on p. 213 normalizes two
omitted values to zero and one. Divide a logarithm by 2πi, then use
the reciprocal roots of the quadratic for the inverse hyperbolic cosine.
The resulting entire function omits all preimages of integers under cosh.
Every disc of radius ten meets that array. Schwarz's lemma and the
minimum modulus principle bound the derivative of the lift by a
constant divided by the available radius, so the lift is constant.

[Theorem B.27](AppendixB/Examples.lean) on p. 212 uses the local
derivative bound from the proof of Theorem B.28. Casorati–Weierstrass
gives points arbitrarily close to the puncture where the normalized
map is close to one. Exponential coordinates carry a fixed disc to
a neighborhood of the circle through each such point. A uniform bound
on these circles fills the intervening annuli by maximum modulus,
contradicting essentiality by Proposition B.22(i).

For [the infinite preimage claim](AppendixB/Examples.lean)
(`p212_l53`) remove a finite fibre from its punctured neighborhood.
If this were possible for two distinct values, intersecting the
resulting neighborhoods would contradict Theorem B.27. The single
possible exception is independent of the neighborhood.

[Runge’s theorem](AppendixB/Runge.lean) on p. 213
(`theorem_B_30`) has a supplied proof. Work in the uniform closure
of rational functions on K with poles in A. A geometric series
moves a simple pole to any nearby point off K. At infinity, use
the coordinate function and the expansion of 1/(b−z) for large b.
Thus each allowed pole gives approximation of the kernels near
its whole complementary component. Take the class of the divided
difference (f(z)−f(b))/(z−b) modulo that closed space. On U it is
holomorphic in b, even through the diagonal. Near the complement
the term containing f(b) drops out. The class is therefore entire
and vanishes at infinity. Apply the normed-space form of Liouville’s
theorem (B.6), then multiply by b and pass to infinity to recover
the vanishing of the class of f.

[Mergelyan’s theorem](AppendixB/Mergelyan.lean) on p. 213
(`theorem_B_31`) has a supplied proof, including the case of empty
interior. Lebl observes that Runge’s theorem alone does not suffice.
A [kernel estimate](AppendixB/MergelyanKernel.lean)
(`theorem_B_31_kernel`) handles singularities near the boundary.
Given a disc centered at a outside K, start with the square root
z−a of (z−a)². Move the second branch point b off K until it reaches
the circle. A nearby move changes the square root by a factor
defined using the ordinary logarithm. The connected complement
therefore forces continuation to reach the circle. Choose the sign
on the exterior of the doubled disc so the root stays close to z−a.
A quadratic correction gives a holomorphic replacement for the Cauchy
kernel with error decaying as the inverse cube of the distance.

The supplied [smoothing lemma](AppendixB/MergelyanSmoothing.lean)
(`theorem_B_31_smoothing`) extends the continuous data as in the
polygonal approximation on p. 205. Cut off far from K and average
at radius r/2. The derivative of the average of a constant is zero,
so local oscillation controls the derivative times r. On each open
r-disc in K, differentiating the integrand in the complex center
shows that the conjugate derivative of the average vanishes at
the center. This puts every nonzero value within r of the complement.

Apply the integral formula on p. 133 to the smoothed function. Cover
the support of its conjugate derivative by finitely many discs of
radius 2r centered off K. Remove overlaps as each disc is used.
The kernel replacement is affine in the pole, so each resulting
integral needs only two coefficients and is holomorphic near K.
Within distance 8r the error is controlled by a simple pole and a
constant times 1/r. Farther away use the inverse cube estimate.
Rescaling area by r² cancels the two factors of 1/r from the kernel
and the derivative. The resulting uniform error tends to zero.

The new holomorphic function is defined on a neighborhood U of K.
To shrink U, join small closed discs covering the bounded part of
its complement by paths in the complement of K to the exterior
of a large disc. Removing this closed connected union leaves a
neighborhood of K inside U whose spherical complement is connected.
Apply Runge’s theorem with infinity as the only allowed pole. The
approximants are polynomials, and the two errors add to less than ε.

[Koebe’s quarter theorem](AppendixB/Koebe.lean) on p. 214
(`theorem_B_35`) has a supplied proof. First prove an
[area estimate](AppendixB/KoebeArea.lean) for an injective function
1/z + h(z) omitting zero on the punctured disc, with h holomorphic
on the whole disc. The image of the circle of radius r has index −1
at zero. Jordan separation and Green’s formula give nonpositive
signed area. The pole contributes −π/r² and the two mixed terms
vanish by Cauchy’s theorem. The contribution from h is at least
πr²|h′(0)|² by integrating |h′(z)−h′(0)|² on the disc. Let r tend
to one to get |h′(0)| ≤ 1.

Write f′(0)/(f(z)−f(0)) as g(z)/z with g(0) = 1. Use the holomorphic
logarithm of B.16 to choose a square root S of g with S(0) = 1.
Then S(z²)/z is odd and injective, and its first regular coefficient
is S′(0). The estimate gives |g′(0)| ≤ 2. If w is omitted by f,
subtract c = f′(0)/(w−f(0)) from g(z)/z. The same argument bounds
|g′(0)−c| by two. Thus |c| ≤ 4, which proves the inclusion.
The [sharp example](AppendixB/Examples.lean) (`theorem_B_35_sharp`)
already showed that the factor one quarter cannot increase.

[Theorem B.36](AppendixB/Products.lean) on p. 214
(`theorem_B_36`) has a supplied proof of the Weierstrass product
theorem. Near the boundary, replace z/a by (a−b)/(z−b), where b is
a nearest exterior point to a. On any compact subset, all but
finitely many of these arguments and the ordinary linear arguments
lie in the half-disc. For the primary factors defined on p. 215,
choose each genus to keep the errors summable after taking the
prescribed powers. Splitting
off a chosen factor leaves a product nonzero there. Dividing the
products for the two disjoint sets gives the exact zero and pole
orders, including when either set is finite or empty.

[Theorem B.37](AppendixB/Products.lean) on p. 215
(`theorem_B_37`) has a supplied proof of Weierstrass factorization.
On any fixed compact set the ratios z/aₖ eventually lie in the
half-disc. Taking pₖ = k with indices starting at zero, the first k
terms of the logarithm cancel and the error in the primary factor
is at most 2·(1/2)ᵏ. This proves uniform convergence of both the
ordered product and its absolute convergence test. At each point,
split off the finite product through the last occurrence of that
zero. The tail is nonzero there, so the multiplicities agree after
including the power at the origin. Remove the common powers locally
and apply Theorem B.16 to the resulting entire quotient.

[Theorem B.38](AppendixB/Products.lean) on p. 215
(`theorem_B_38`) has a supplied proof of the Mittag-Leffler theorem.
For a principal part P of order k, subtract P(1 − qᴺ)ᵏ using the
arguments q from the proof of Theorem B.36. This correction extends
holomorphically across the center since q is one there. Choose N
separately at each pole so the differences have summable bounds on
each compact set apart from finitely many terms. At each center,
remove its term to see that the remaining sum is holomorphic there.
The prescribed leading coefficient gives the exact pole order.

Five records flag the constant-function case in B.18, ambiguous pole
order, empty principal part and two vanishing-weight exceptions.
The corrections and counterexamples have their own drafts.

## AppendixC

Pages 216–224 cover C.1–C.6 and their surrounding claims. There are no
exercise headings or subparts. Drafts include full-rank charts, boundary
restriction, orientation signs, exterior algebra and coordinate calculus,
subordinate partitions and compact-support integrability, and the circle, domain and
hemisphere computations. The Stokes work includes a full-space cancellation,
an outward-first upper-half-space formula, a lower-regularity box reference,
and the compact coordinate-band calculation via Fubini and the fundamental
theorem. The last calculation gives a signed sum of graph integrals.

The ambient window in Figure C.1 on p. 217 can equal the chart
image for the full-space identity patch (`p217_l08_equal`), so
`p217_l08_strict` remains open as a false universal reading. The
[local criterion](AppendixC/Charts.lean) (`p217_l08_corrected`)
proves strict inclusion at boundary points and in positive
codimension. If the manifold contains an ambient neighborhood of
the point, the inverse extension used for the transition maps on
p. 218 agrees with the chart inverse throughout a neighborhood.
Differentiating makes both differentials injective, so the
dimensions agree. The inverse function theorem then transfers
neighborhoods to the parameter space and back.

The [abstract manifold construction](AppendixC/Abstract.lean) on
p. 217 (`p217_l34`) uses Lebl’s inverse parametrizations in the
subspace topology. Translate a neighborhood of each interior point
into the open half-space. Keep the upper charts and reflect the
terminal charts on curves. These maps give a common boundary model.
On overlaps the transition is the smooth map of p. 218 expressed
in the new coordinates. Transferring interior neighborhoods through
the coordinate changes identifies the manifold boundary with the
one defined by the embedded patches.

The example on p. 217, lines 47–49, needs the closure of the
domain. The inclusion chart gives the open domain empty intrinsic
boundary (`p217_l47`), so `p217_l49_original` fails whenever the
frontier is nonempty (`p217_l49`). The supplied
[closure theorem](AppendixC/DomainClosure.lean)
(`p217_l49_corrected`) keeps the inclusion on the interior.
At a frontier point choose a transverse vector with last
coordinate one. Project along it onto the horizontal plane and
replace the last coordinate by the negative of the signed
defining function of Definition 2.2.1. The derivative is invertible
near the point. Restrict the inverse to the closed upper half-space
to obtain the required chart, with the point on the wall.

The [induced orientation](AppendixC/Orientation.lean) on p. 218
(`p218_l20_induced`) comes from restricting the given atlas to the
wall. The transition carries wall tangents to wall tangents and has
nonnegative derivative in the inward coordinate. Expansion along
the last row shows that the tangential determinant is positive.
For the outward-first convention, multiply one boundary coordinate
by (−1) raised to the dimension of the original manifold.

The [endpoint signs](AppendixC/Orientation.lean) on p. 218
(`p218_l25_exists`) are consistent on overlaps. If a chart on the
initial ray met a terminal chart at zero, its transition would be
nonpositive immediately to the right of zero. Its right derivative
is the positive transition determinant, which forces positive values
on that same interval. Thus every incident chart gives the same sign.

The [single-chart case](AppendixC/ChartChange.lean) of p. 218,
lines 37–38 (`p218_l37_single`), uses the integral defined on
p. 221. On each overlap the chain rule holds up to the boundary
because each parameter model is convex with nonempty interior.
Project the derivative to the rows of one coefficient. The
corresponding minor acquires the positive transition determinant,
which gives the Jacobian in the change of variables formula.
The coefficients vanish off the common chart image. This proves
independence of a single patch, with no compactness assumption.

For [compactly supported forms](AppendixC/AtlasRefinement.lean),
`p218_l37_compact` gives one complex integral common to every
division of the orientation. Multiply each weight of one division
by each weight of the other. On the compact support, local
finiteness from p. 219 gives a finite double sum. Every piece is
integrable and changes charts by the preceding overlap formula.
Summing in either order recovers the two original atlas values.
Without compact support, convergence of the original patch sums
alone does not justify interchanging sums in the common refinement.

The supplied [counterexample](AppendixC/PatchSums.lean)
(`p218_l37_noncompact`) tests the sufficiency of `p221_l41`.
On disjoint open intervals of equal length let the coefficient of
the one-form alternate between 1 and −1. Pair consecutive intervals
starting with the first, or leave the first alone and pair the rest.
Both divisions use identity parametrizations in the same orientation.
Example C.4 on p. 222 computes their integrals. In the first division
all patch values vanish. In the second the only nonzero value is
the length of the first interval. Each localized density is integrable,
and both sums of patch values have finite support.

Pages 219 and 221 ask that the sum exist. They do not explicitly
require summability of the integrals of the absolute values.
The coefficient in the example fails global absolute integrability,
so it gives no objection to a reading with that additional condition.
The unqualified statement `p218_l37` remains open.

The supplied [curve criterion](AppendixC/CurveDirections.lean)
(`p218_l38_direction`) reduces orientability on p. 218 to a continuous
choice of unit tangent direction. In dimension one the determinant
of the transition derivative relates the velocities in the two
parameters. Normalize the velocity in each oriented chart. These
directions agree on overlaps and give a continuous field. Conversely,
given such a field, reflect the parameter when necessary, exchanging
the initial and terminal rays. Continuity keeps the chosen direction
on a smaller neighborhood.

For the supplied construction on p. 218,
[consecutive marked arcs](AppendixC/ConsecutiveArcs.lean)
(`p218_l38_arcs`) pair the directions at their ends that point
into the interval. Two such arcs starting at the same mark in the
same direction meet in their interiors by the positive one-sided
transition derivative. An interior is open on the curve and closed
away from the marks. Connectedness forces both interiors to agree,
so the arcs reach the same next mark. Their normalized velocities
remain equal because the distance between them is always zero or two.
This proves uniqueness of a partner whenever one exists.

The supplied [finite choice](AppendixC/FiniteDirections.lean)
(`p218_l38_finite`) follows each arc and continues forward at
the next mark. A chain returning in the opposite direction would
have to retrace its first arc at the end. Remove those two arcs
and repeat. Neither an empty chain nor a single arc can return
in the opposite direction. Thus the sets of directed marks
reachable in the two orientations are distinct. A well-order
chooses one of them consistently. Splitting at interior marks
extends the agreement to every chart interval with marked ends.

The supplied proof of [orientability of curves](AppendixC/CurveOrientation.lean)
on p. 218 (`p218_l38`) now takes a cluster point of the finite
choices in the compact product of two-point spaces. Given any
chart interval, fix the choices at both ends in a neighborhood of
the cluster point and require both ends to be marked. This proves
agreement on every chart interval. The sign is locally constant
in each parameter, including at endpoints, so the selected unit
tangents form a continuous field. The criterion gives a positive
atlas without any connectedness or compactness assumption.

The supplied [Möbius strip construction](AppendixC/MobiusStrip.lean)
on p. 218 (`p218_l40_strip`) embeds the strip in four real
coordinates. The base circle turns through twice the angle of the
fiber direction. The parametrization of the closed rectangle
identifies exactly the two ends by reflection. Compactness makes
it a quotient map onto the surface. The half-angle formula gives
a smooth inverse on an angular slice. Its derivative gives full
rank, and the reflected identification carries the upper edge to
the lower one for the boundary charts.

The supplied [nonorientability proof](AppendixC/MobiusOrientation.lean)
on p. 218 (`p218_l40`) assumes an oriented atlas and follows the
middle circle. In each chart the inverse composed with the strip
parametrization has an invertible derivative. The positive transition
determinant makes its sign independent of the chart. This sign is
continuous, but differentiation of the end identification multiplies
it by −1. The intermediate value theorem (`p218_l40_seam`) would
force the sign to vanish.

On p. 219 the supplied [ambient extension proof](AppendixC/AmbientExtension.lean)
(`p219_l03_interior`) gives the equivalence for every embedded
manifold without boundary. Project the parametrization to tangent
coordinates. The inverse stays smooth on a common neighborhood
because the derivative stays invertible there. Compose the chart
expression of the function with that inverse. To glue the local
extensions, use a smooth partition of unity as on p. 221, taken on
the open union of their windows. The manifold need not be closed.
The same argument (`p219_l03_patches`) reduces the general case
to simultaneous smooth extension in the parameters at boundary
points.

The supplied [reflection coefficients](AppendixC/ReflectionMoments.lean)
(`p219_l03_moments`) reproduce every mixed derivative at the face.
Use a row of the inverse Vandermonde matrix to correct one moment
at a time. Dilating the negative nodes makes every lower absolute
moment of the new block small enough for a geometric bound. In a
multilinear derivative, group terms by the slots containing normal
components and apply the corresponding moment identity.

The [half-space extension](AppendixC/ReflectionSeries.lean)
(`p219_l03_reflections`) uses a smooth cutoff in the given window.
Each derivative of the resulting map is bounded on the closed
half-space by compactness. On the opposite side sum the reflected
maps. Differentiate in the interior and pass to the boundary by
continuity using the uniform bounds from the absolute moments.
The matching derivatives glue at every order, giving a single
smooth extension near the chosen point.

The [ambient extension equivalence](AppendixC/SmoothAmbient.lean)
(`p219_l03`) now includes manifolds with boundary. Apply the
half-space construction to the parametrization and the function in
the same parameters, using the last coordinate as height or its
negative for a terminal curve chart. The patch argument gives one
smooth ambient function on an open neighborhood of the entire
manifold. The converse is the restriction result `p219_l02`.
Lebl states the equivalence without proof on p. 219. The forward
argument here is supplied.

The [parameter measure](AppendixC/ParameterMeasure.lean) on
p. 221 is the product of `k` one-dimensional Lebesgue measures,
as the text's specification of standard measure on ℝᵏ requires.
The printed parenthesis ends at `dtₙ`. If `k < n`, these two index
sets cannot be put in bijection, and boxes of side two have volumes
2ᵏ and 2ⁿ respectively. The corrected formula and obstruction are
proved in `p221_l39_corrected`. The literal `p221_l39` stays open.

The [general partition of unity](AppendixC/Integration.lean) for
`p221_l42_general` uses the union of all ambient chart windows.
This union is open and the windows cover it. Restricting its smooth
partition to the embedded set gives relative support in each chart
and only finitely many active weights on each compact subset. The
construction works even when the support is not ambiently closed.

[Omitting null sets](AppendixC/Integration.lean) on p. 221
(`p221_l69`) uses local smooth extensions of the inverse charts.
Each is Lipschitz on a smaller neighborhood. A countable subcover
then transfers Hausdorff nullity to Lebesgue nullity in the parameter
space. Each term of the atlas sum is unchanged.

The [intrinsic de Rham complex](AppendixC/Intrinsic.lean) on p. 223
(`p223_l43`) uses compatible families of forms in all parametrizations.
The supplied coordinate check expands the wedge of tangent vectors
in the exterior-power basis. Expanding each determinant along its
first row gives Lebl's rule with the new differential on the left.
Differentiating the transition produces second derivatives that
cancel by symmetry under alternation. As on p. 223, the same
cancellation gives d² = 0. Density of the interior and uniqueness
of relative derivatives include points on a boundary face. The
initial image is zero and all forms above the dimension vanish.
This construction uses complex-valued forms with real-linear arrows.

For the real coefficients on p. 223, the supplied [real-part
projection](AppendixC/RealForms.lean) (`p223_l58_real`) commutes
with changes of coordinates and with the differential. In particular
a complex primitive of a real form gives a real primitive by taking
its real part. The projection passes to the quotient of closed forms
by exact forms and retracts the inclusion in every degree.

In [degree zero](AppendixC/DeRhamZero.lean) the supplied proof of
`p223_l58_zero` identifies the two real cohomology groups by evaluation
on points. A closed zero-form is constant on small convex parameter
neighborhoods by the mean value inequality, also at the boundary.
Its values therefore agree at the ends of every continuous path.
Conversely, singular cocycles are constant along the images of local
parameter segments and give closed zero-forms. The initial images in
both complexes vanish.

The [single-chart Stokes identity](AppendixC/FaceStokes.lean)
(`p224_l03_patch`) on p. 224 applies to an intrinsic form supported
in a compact subset of the chart image. Extend its omitted-coordinate
coefficients across the face and cut off their extensions. Evaluate
the alternating derivative on the coordinate axes and integrate
one derivative at a time. The full-space integral vanishes. An upper
chart gives the outward-first sign and subtracting the positive
ray from the whole line gives the positive terminal endpoint.
The supplied proof checks absolute integrability on both sides.

The [partition argument](AppendixC/StokesPartition.lean)
(`p224_l03_partition`) uses p. 221 to split the form on a compact
manifold into finitely many smooth pieces supported within charts.
Each differential has the same support bound. Their sum is the
differential of the original form. Both sums of local integrals
agree by the single-chart result.

The [intrinsic integral](AppendixC/TopIntegral.lean)
(`p224_l03_atlas`) of a top form on a compact oriented manifold is
independent of the finite decomposition into chart pieces and the
compatible oriented atlas. The supplied proof uses the determinant
of the transition derivative and a common partition of unity.
`interiorSumIntegral` identifies the sum of the differentiated
pieces with the integral of the exterior derivative.

The [boundary restriction](AppendixC/BoundaryTrace.lean)
(`p224_l03_restriction`) pulls a smooth intrinsic form back to
the boundary. In the boundary patch of p. 218 it inserts a zero
in the final coordinate of each argument. The supplied proof shows
smoothness and independence of the charts for any embedded inclusion.

The [oriented boundary integral](AppendixC/OrientedBoundary.lean)
(`p224_l03_boundary`) proves Theorem C.6 when the boundary dimension
is positive. The supplied argument proves the boundary compact,
uses a second partition there and applies the outward-first sign
to compare the restricted charts with the induced atlas. Both
integrals exist and have the same unique value.

[Theorem C.6](AppendixC/GeneralStokes.lean) (`theorem_C_6`) is
proved in every degree. For curves, a chart meets at most one
endpoint and its nonempty face has mass one. The induced sign is
negative at an initial point and positive at a terminal point.
Summing over the partition gives the signed point integral of
p. 219. This completes the supplied proof for smooth compact
oriented embedded manifolds with boundary.

The [classical specialization](AppendixC/ClassicalStokes.lean)
(`p224_l15_corrected`) applies Theorem C.6 to the one-form of a
smooth vector field in three-space. Its boundary density is the
field paired with the tangent. Its derivative pairs curl with the
oriented area vector. The printed degree two remains recorded as
incorrect in `p224_l15_original` because a two-form would give
divergence and a three-dimensional integral.

The [open-domain correction](AppendixC/OpenBand.lean)
(`p224_l20_open`) uses strict fibers. The printed inclusive endpoints
contradict openness (`p224_l23`). Fubini gives integrability of the
partial derivative on almost every fiber. Integrating from the
midpoint extends the coefficient to both ends on those fibers.
The signed integral of the trace difference gives the signed
partial integral. The separate geometric issue of identifying a
graph sum with a boundary integral remains in `p224_l54_boundary`.

The [closed-band obstruction](AppendixC/BandFrontier.lean)
(`p224_l54_obstruction`) applies to every nonempty compact band in
ambient dimension at least two with smooth bounds on its entire
projection. At the upper end of a horizontally extremal fiber,
a putative smooth frontier chart would have a projected derivative
both injective and nonsurjective in equal dimensions. Thus neither
the frontier nor the region has the required smooth structure.
This argument does not address piecewise smooth chains or bounds
smooth only over an open projection.

**Open:** The comparison between real de Rham cohomology and singular
cohomology remains open in positive degrees (`p223_l58`).
Separate records distinguish the printed domain, orientation, dimension
and integration-variable conventions from the corrections or obstructions.

## AppendixD

Pages 225–228 cover D.1–D.6 and the intervening claims, with no exercise
headings or subparts. The drafts include the group and ring constructions,
the noncommuting plane automorphisms, holomorphic units, polynomial degrees,
ideal generators, the minimum-degree proof of the Hilbert basis theorem,
unique factorization up to units and permutation, and polynomial inheritance
of the UFD property. The Hilbert proof allows zero divisors.

**Open:** The unrestricted holomorphic ring example on page 226 conflicts
with D.2 on the empty open set. Separate drafts give the counterexample
and prove that nonemptiness is exactly what is needed for `1 ≠ 0`.

## AppendixE

Pages 229–235 cover §§E.1–E.3, including E.1.1–E.1.8, E.2.1–E.2.6
and E.3.1–E.3.3. There are no exercise headings or subparts. The drafts
include finite-support approximation, convergence and differentiation,
construction by rectangle covers, Tonelli and Fubini, the integral
inequalities, separation, density of exposed points, the ordinary hull
of extreme points, relative affine support and smooth partitions of unity.

The [simple approximation criterion](AppendixE/SimpleLimits.lean)
(`p230_l72_iff`) gives a necessary and sufficient condition for the
claim on p. 230. All measurable real functions, or all measurable
complex functions, admit pointwise simple approximations exactly
when the measure is σ-finite. For a single function only its nonzero
set needs a countable cover by sets of finite measure.

The [rectangle-cover proof of E.1.6(i)](AppendixE/FubiniCovers.lean)
(`theorem_E_1_6_i_covers`) works with arbitrary factors and a real
integrand in L¹ of the completed rectangle-cover product. Cover the
finite-mass superlevel sets by rectangles of finite price. Removing
the null strips leaves σ-finite restrictions on which the usual
section theorem applies. This proves integrability of almost every
section in each direction for the product constructed on p. 231.

For [E.1.6(ii)](AppendixE/FubiniCovers.lean)
(`theorem_E_1_6_ii_covers`), integrate first in one variable on
the same σ-finite restrictions. Extend by zero in the other variable.
The resulting integrable function agrees almost everywhere with
the original inner integral. Exchanging the factors gives both orders.

For [E.1.6(iii)](AppendixE/FubiniCovers.lean)
(`theorem_E_1_6_iii_covers`), completion leaves the integral unchanged.
The two discarded strips are null by the rectangle rule. The product
integral and the two iterated integrals therefore reduce to the same
σ-finite subproduct. This proves all three parts of E.1.6 for the
completed product built from countable rectangle covers.

**Open:** Two unrestricted simple-function claims fail on an infinite
atom. The three clauses of E.1.6 need more than completeness and the
rectangle rule to hold for every choice of product. The section-based
examples show the failure of this unrestricted reading. Two existence
claims for exposed points miss nonemptiness. The seven original
records remain open with their witnesses and qualified results linked.

## End of book

The source pass covers pages 5–235. Pages 236–248 are further reading,
index and notation, not another unit. The 2,089 ledger records include
corrections and counterexamples. Exercise headings count once across
parts (66 + 122 + 42 + 57 + 18 + 66). Neither count measures proved results.

Appendix E supplies exposed points for nonempty compact convex sets, not
the suggested successive extension argument. Its partition theorem
does not show that the patched defining function in `p055_l08` has a
nonvanishing oriented normal. In `corollary_3_4_2`, the one-sided CR
extension and collar gluing precede the compact-hole filling.
Likewise, ambient partitions do not settle the manifold steps of C.6.
