# Analysis II representations

## Sequences and real limits

On PDF 16 lines 5–9, `p016_l05` retains the weak ε bound and the
printed order of subtraction. The local proof `realConvergenceOnIntegerTail`
allows any integer starting index m. It compares a sequence on
`Set.Ici m` with any total map on ℕ agreeing at the common indices.
Starting the comparison at the larger of zero and the given integer
threshold avoids the negative prefix. Conversely, beyond a natural
threshold each integer converts back to the same natural index.
This justifies the representatives used on PDF 19–20.

The proof of `realConvergence_iff` uses ε/2 in one direction and
raises the threshold to at least `m.toNat` in the other. It recovers
`Filter.Tendsto u Filter.atTop (𝓝 x)` from the local definition.

## Metrics

On PDF 17 lines 9–20, `MetricLaws d` keeps the nonnegative range of the
curried real-valued distance as a separate field. This permits testing each
of (a)–(d) independently in Exercise 1.1.3. `SeparationCriterion` uses
nonnegativity in the reverse implication. `asMetricSpace` bundles the
same distance and `distLaws` recovers the printed laws for an existing
`MetricSpace`. Like Bartle and Sherbert §11.4 we keep d explicit so the
same set can carry several metrics. Subsets use `Subtype.val`, with no
nonemptiness assumption. Integer points use their injective real cast.

## Metric limits

`ConvergesIn d m u x` is Tao’s weak ε bound with an explicit distance.
On PDF 20 lines 6–9 the distance tends to zero, as shown by
`DistanceLimitCriterion`. For a registered pseudometric, `convergenceBridge`
gives the same `Tendsto` expression as in Analysis I. The swapped interval
distance on PDF 22 uses `Equiv.swap` on the two endpoints of `Set.Icc 0 1`.
Its reciprocal sequence has natural indices starting at 1, so the value of
Lean’s totalized division at 0 never enters the argument.

## Finite coordinates

On PDF 17–19, position j of a real n-tuple corresponds to index j − 1 in
`Fin n → ℝ`. The book assumes n ≥ 1. The sum and square root formulas
and their proofs also work on empty tuples. The supremum and comparisons
involving division by √n retain `[NeZero n]`. The three distance formulas
agree with `PiLp` by `LpSpecializations`. For the ordinary Pi type the
registered distance is the sup distance by `supDistance_eq_dist`. Tao’s
default Euclidean distance is therefore named explicitly.

Exercise 1.1.5 expands the determinant squares to give `LagrangeIdentity`,
then discards their nonnegative contribution to give `CauchySchwarz`.
The vector triangle inequality is obtained by expanding the squared sum
and bounding its cross term. The supplied argument for Proposition 1.1.18
chains the metric comparisons and the finite product limit criterion.

## Absolutely summable sequences

Exercise 1.1.15 uses `Summable (fun i => |a i|)` on ℕ, with the inner
sequence beginning at zero. The outer sequence starts at one. Its nth
term has value 1/n at coordinates 0 through n − 1 and zero thereafter.
The sup distance to zero tends to zero while the sum distance stays one.
If any sum limit existed it would be a second uniform limit, contradicting
uniqueness together with the mass calculation.

## Shortest paths

For Example 1.1.12, the sphere is the norm-one subtype of
`EuclideanSpace ℝ (Fin 3)`. A continuous curve on [0,T] has length
`eVariationOn`, the supremum of the sums of Euclidean chord lengths.
Allowing infinite length admits nonrectifiable curves. `ShortestSphericalArc`
gives a minimum, including coincident and antipodal endpoints.

Tao omits the great-circle minimization proof. The supplied proof uses
the triangle inequality for angles and the intermediate value theorem.
A curve turning through a total endpoint angle θ has to cross successive
angle levels kθ/n from its starting point. Every step costs at least
2 sin(θ/(2n)) in Euclidean length. The cubic lower estimate for the sine
lets the lower bound approach θ. An orthogonal unit direction gives an arc
with Lipschitz constant at most one on [0,θ], attaining this bound.

Example 1.1.13 uses an undirected `SimpleGraph` with unit edge lengths.
A connected graph ensures finite shortest walks. The two-hop example
requires distinct vertices, since a vertex has distance zero to itself.
Acquaintance links use the same metric. The six-link question asks for
the model and gives no universal upper bound. The driving-time example
reuses the two-point directed costs in Exercise 1.1.3(c).

## Balls and point-set topology

In §1.2, `OpenBall d x r` retains the argument order d(y,x) < r.
The formula also describes the empty ball when r ≤ 0, as in Remark 1.2.4.
`InteriorOf`, `ExteriorOf`, `BoundaryOf` and `ClosureOf` use the printed
ball tests. For a registered metric, `ballBridge`, `interiorBridge`,
`boundaryBridge` and `closureBridge` identify the corresponding Mathlib
sets. The exterior is the complement of the closure. The interval in
Example 1.2.7 is `Set.Ico 1 2`, with 1 included and 2 omitted.

For the comparison on PDF 25 lines 40–41, `RealAdherentTo E x` asks for
a point y in E with |x − y| ≤ ε for each positive ε. The set of such x
is `realClosureByAdherence E`. In `RealAdherenceAgreement`, a point of
E in the open ε-ball automatically satisfies the weak bound. Conversely,
choosing a witness at ε/2 puts it strictly inside that ball. Extensionality
then identifies the two closures.

`OpenIn` and `ClosedIn` use Tao’s boundary tests. Their equivalences to
`IsOpen` and `IsClosed` appear in `openBridge` and `closedBridge`. These
allow ordinary topological operations after installing `asMetricSpace hd`
locally. Proposition 1.2.10 chooses points at distance less than 1/(n+1)
to give a natural sequence whose required tail starts at one. The closed-set
criterion retains the arbitrary starting index. The finite and arbitrary
families in Proposition 1.2.15(f,g) include empty families.

## Relative topology

For §1.3 the sets Y and E are both represented in the ambient space.
`RelativelyOpen d Y E` and `RelativelyClosed d Y E` include E ⊆ Y and
test the preimage under the subtype inclusion with the restricted metric.
The forward part of Proposition 1.3.4(a) selects a radius for each x ∈ E
and takes the union of the corresponding ambient balls. This also covers
E = ∅. Part (b) uses relative and ambient complements.

`AxisIsometry` witnesses the claimed isometry by a bijection preserving
the actual Euclidean distance on the subspace. The point (0,r/2) witnesses
failure of any positive planar ball to fit inside the segment in Example
1.3.1. Example 1.3.2 uses the ambient closed ray [0,∞).

## Subsequences, Cauchy sequences and completeness

Definition 1.4.1 explicitly allows increasing integer labels above an
integer m. As in Analysis I §6.6, the sequence u is stored by offsets, so
u k denotes term m+k and a selector φ k represents label m+φ k in
subsequence position k+1. `integerSelectorOffsets` proves this accounts
for every allowed selector, also when m is negative. The full range of u
therefore contains precisely the terms on the prescribed tail. For a stream
already stored this way `ConvergesIn d 0` imposes no extra cutoff.

`LimitPoint` uses a weak bound and `CauchyIn` a strict one. The bridges `cauchyBridge` and `completeBridge` identify
`CauchySeq` and `CompleteSpace` for a registered metric. Proposition 1.4.5
uses a strictly increasing extraction with errors at most 1/(k+1).
In Example 1.4.8, `rationalPi n` is the integer floor of 10ⁿπ divided
by 10ⁿ in ℚ. The local cast identity `piDecimalCast` lets us work in ℝ.
On PDF 31 line 9, `InitialPiDecimals` uses 3.1415 < π < 3.1416 to locate
each scaled value between consecutive integers. Dividing the five floors
by the respective powers of ten gives the displayed sequence.

For Example 1.4.11, take the tolerance 1 in the Cauchy condition.
All terms from an index N onwards lie between u(N) − 1 and u(N) + 1.
These two bounds make the limit superior a real cluster point.
Choose a subsequence converging to it and use Lemma 1.4.9 to obtain
convergence of the entire sequence. The rational half applies the
failure of convergence from Example 1.4.8 to the same Cauchy sequence.

## Completion by formal limits

Exercise 1.4.8 uses a quotient of Cauchy streams under `formallyEqual`,
the stated convergence of pairwise distances to zero. The distance between
streams is chosen only after proving existence of a real limit. Uniqueness
and the triangle inequality imply invariance under both substitutions,
which allows the distance to descend to `FormalSpace`. The map
`constantPoint` embeds X by constant streams. The proof takes (d) and (f)
before (e), then uses density in (c) to approximate each formal point of a
Cauchy sequence within 1/(n+1). Its approximating sequence in X defines the
required limit class. These arguments also cover X empty.

## Compactness

In §1.5, `CompactIn d` means sequential compactness of a space and
`CompactSubset d Y` applies this test to the restricted distance.
`compactSubsetCriterion` expresses convergence in the ambient space with
a limit in Y. The bridges `compactBridge`, `boundedBridge` and
`totalBoundedBridge` identify the standard Mathlib predicates.
Boundedness keeps the requirement that each center work, with a radius
depending on that center. Total boundedness uses a finite set of centers.

For Remark 1.5.4 and Exercise 1.5.1, `HasSymmetricBound Y` means that
Y lies in [−M, M] for some positive M. Choosing the center 0 gives
such an interval from a bounding ball. Conversely, given an interval
bound M and a center x, `RealBoundedAgreement` uses the radius
M + |x| + 1. The extra unit puts even the endpoints inside the open ball.

The real compactness criterion on PDF 33 lines 19–21 is proved locally
in `RealHeineBorel`. For a convergent sequence in a compact set,
a subsequence has its limit in the set. Uniqueness gives closedness.
If no symmetric bound exists, choose the nth term with absolute value
greater than n. No subsequence can eventually lie within one unit
of a fixed limit. Conversely, a bounded sequence has a subsequence
converging to its limit superior, and closedness retains this limit.

For Theorem 1.5.7 and Exercise 1.5.3, `RealBoundedAgreement` and
`RealHeineBorel` give compactness of [−r, r] in the real metric.
For each new coordinate `simultaneousExtraction` selects a further
subsequence converging in that interval. Composing the index maps
preserves convergence for all preceding coordinates. Proposition 1.1.18
then handles the three metrics, and closedness puts the limit in E.

For Theorem 1.5.8, `coverRadius` and `commonRadius` live in ℝ≥0∞.
A zero infimum contradicts the ball about a subsequential limit.
The positive finite case uses half that infimum and the infinite case
uses one. Both use the recursive construction `nextOutside` to rule
out a sequence of uniformly separated points. Exercise 1.5.11 uses a
cover indexed by the original points. `CompactIffFiniteSubcover` gives
the equivalence for all families indexed in the space’s universe.
The forward theorem also permits an independent index universe.

In Corollary 1.5.9, taking ambient complements and covering K₁ amounts
to covering K₁ by the relative complements, as in the hint. In Exercise
1.5.10(c), nested infinite sets of indices implement the successive
subsequences and the diagonal selector is strictly increasing. In Exercise
1.5.13, ordered pairs are two-coordinate vectors as in Example 1.2.2.
The supplied proofs in Exercise 1.5.8 establish completeness by passing
finite error sums through coordinate limits and infinite dimension by
independence of the unit vectors.

Tao notes the distinction from sequential compactness in general
topology. The supplied example uses one Boolean coordinate for each
subset of ℕ. Whatever subsequence is selected, the coordinate indexed
by the set of labels in its even positions witnesses divergence.

## §2.1 Continuity

The strict epsilon-delta conditions use both specified metrics. The
bridges to registered metrics unfold Mathlib’s pointwise and global
epsilon-delta tests. Supplied exercise proofs use the original distance
conditions directly. In Theorem 2.1.4 failure at one tolerance yields a
sequence with distances below 1/(n+1) and images uniformly separated
from the putative limit. The neighborhood criterion uses open balls in
each direction. Theorem 2.1.5 transfers this criterion to open
preimages, then takes complements. Corollary 2.1.7 uses the sequence
and preimage criteria in turn.

Single-point spikes and constant functions supply all three composition
examples. Each example omits at least one premise of the composition
theorem. Restriction of a spike to its support also refutes the converse
in Exercise 2.1.6. Domain restriction uses the inclusion map. Codomain
restriction uses the original distance on subtype values, so the two
conditions agree by definition.

## §2.2 Pairing and arithmetic

The pair on the plane uses indices 0 and 1 and Euclidean distance. The
coordinate test uses Proposition 1.1.18 and Theorem 2.1.4, including a
separate empty-coordinate case for the extension to dimension zero.
The supplied proof of Lemma 2.2.2 follows the hint in Exercise 2.2.2.
Theorem 2.1.5 reduces continuity to a test on convergent sequences.
`euclideanLimit` separates the two coordinate limits. The real
sequence limit laws for `Filter.Tendsto` then give all seven cases.
Division uses the subtype of pairs with nonzero second coordinate,
so the limit point also has nonzero denominator. The next two exercises use the maximum formula for
absolute value and composition with a coordinate projection.

Corollary 2.2.3(a) on PDF 41 line 21 says the quotient is continuous.
The same global wording occurs for the sum in the proof on line 30.
The hypotheses at x₀ yield only continuity at x₀, by the printed pairing
and composition argument. Restricting the target of the entire pair to
the subspace where coordinate 1 is nonzero implements the restriction
of the second coordinate without changing the Euclidean metric.
`GlobalArithmeticCounterexample` disproves both global readings by
taking x₀ = 0, f the indicator of {1}, and g identically 1. The pointwise
statements, including the corrected quotient, are proved separately.
In (b), x₀ is free. Applying (a) to each x₀ proves the global claims.

## §2.2 Polynomials and products

In Exercise 2.2.5 the coefficient array uses Fin (n+1) and Fin (m+1)
to include both endpoints of each index range. The proof derives finite
sum and monomial continuity from the coordinate and arithmetic results.
In Exercise 2.2.6, `Fin.append` gives the two consecutive coordinate
blocks. The reverse implication holds by recovering each block of
coordinates. Exercise 2.2.7 uses this observation in the induction step
from k factors to k+1. The coefficients have domain the finite set of
exponent vectors, and the two sample polynomials have explicit witnesses.
Exercise 2.2.8 proves the metric laws and both continuity equivalences
with the sum distance, independently of the registered product metric.

## §2.2 Iterated limits and separate continuity

The definitions on PDF 43 include the center in every interval. Upper
and lower limits therefore use full neighborhoods and the extended
real line, since a large interval can have unbounded image. A basis
calculation verifies the printed formulas. For the supplied proof of
Exercise 2.2.9, bound the image on a product neighborhood by a smaller
interval around the joint value. For each nearby first coordinate,
choose a positive radius in the second variable where the bound holds.
Taking the infimum over that interval gives a lower bound on the
printed lower limit. Its supremum gives an upper bound on the printed
upper limit. The common center shows the lower limit is at most the
upper one. Exchanging the coordinates gives the other two limits. The
outer limits even hold on full neighborhoods.
Ordinary iterated limits use punctured neighborhoods in both variables.
The inner limits must exist on some punctured neighborhood of the outer
point. The same argument passes the bounds directly to these limits
and avoids equating a punctured limit with a full-neighborhood envelope.

The cross-reference to Example 1.2.7 concerns the unequal limits in
Analysis I. The example with that number in this volume concerns a
half-open interval. For `squaredCoordinateRatio`, fixing x ≠ 0 makes
the denominator positive at y = 0, giving inner limit one. Fixing y ≠ 0
gives inner limit zero at x = 0. These constant outer limits contradict
the equality required by joint continuity. The value assigned at the
origin by total division does not enter either iterated limit.

The oscillating example uses reciprocal phases 2πn and
π/2 + 2πn on each horizontal slice. The vertical slices have limit zero.
Exercises 2.2.10–12 test first the coordinate lines, then the diagonal
and the parabola. The three explicit formulas use total real division.
The accompanying case identities verify their assigned values on axes
or at the origin.

## §2.3 Compact images, extrema and uniform continuity

The supplied compact-image proof chooses preimages, uses sequential
compactness on the original subset and applies the same continuity
estimate as Theorem 2.1.4 for sequences indexed from zero. A compact
image gives the bound even for the empty domain. For nonempty domains,
the proof of Proposition 2.3.2 follows the hint to adapt Analysis I
Proposition 9.6.7. Choose values within 1/(n+1) of the supremum and
pass to a convergent subsequence of their arguments. Apply the same
argument to the negative function for the minimum.

Theorem 2.3.5 uses the printed half-radius cover, the two triangle
inequalities, and Theorem 1.5.8. On the empty space any positive
radius suffices, avoiding a minimum over an empty index set.

For Exercise 2.3.3 on PDF 45 lines 14–16, the supplied example uses
Corollary 2.2.3(b) to prove continuity of the square. For ε = 2 and
a proposed uniform radius δ, take a positive integer x with 1/x < δ.
The inputs x and x + 1/x are close enough, but the difference of
their squares is 2 + 1/x². This also proves the claim at `p044_l19`.

For the product in Exercise 2.3.6, the supplied proof takes two
identity factors and works directly with ε = 1. For each proposed
δ > 0, take x = 1/δ and y = x + δ/2. Their distance is less than δ
while the product changes by 1 + (δ/2)².

For the quotient on PDF 45 lines 28–29, choose the constant one and
the identity on (0,2). For δ > 0, let t = min(δ,1). Both t/2 and t
belong to the domain and their distance is less than δ. Their
reciprocals differ by 1/t ≥ 1. This gives the supplied counterexample
without a zero of the denominator.

## §2.4 Connectedness

The printed definition uses two nonempty relatively open parts. The
ambient test `connectedTest` follows by passing through the induced
topology. A cover by two open sets meeting the subset cannot separate
it, so their intersection must meet it as well. This permits direct use
of open preimages for Theorem 2.4.6. Empty spaces satisfy neither
connectedness nor disconnectedness under the author’s convention.

The proof of Theorem 2.4.5 separates at a missing real point in one
direction. Conversely it takes the supremum of the part of [x,y] in
the first open set. Membership of the supremum in that side allows a
larger point unless we have reached y. On the other side, an open
neighborhood contains a point of the first part by the supremum
property.

In Exercise 2.4.3, `RealInterval` compares the real set embedded in
`EReal` with the four intervals [a,b], [a,b), (a,b] and (a,b). Its
infimum and supremum can be infinite. Every point strictly between them
lies between two points of the set, so the segment condition puts it
in the set. Membership of each endpoint determines its bracket. In
the converse direction the left and right inequalities pass from the
two given points to any point between them in all four cases.

The supplied proofs of Exercises 2.4.1–10 include the converse
questions. For 2.4.7 the text states the converse fails without giving
a construction. Take the graph of sin(1/x) for x positive and add only
the origin. This preserves connectedness since the origin is in the
closure. A path from the origin to the graph at x = 1 would have a
compact and hence closed image. Its first coordinate takes every
intermediate value, forcing the missing limit point (0,1) into that
image. For 2.4.8 the punctured line has connected closure. For 2.4.9
each component is the union of connected sets containing a fixed
point. Its closure is connected and thus lies in that same component.
Exercise 2.4.10 includes the exact endpoint formula of Corollary 9.7.4.

## §2.5 Topological spaces

The family of open sets satisfies the empty-set, whole-space, finite
intersection and arbitrary union laws. `topologyOfLaws` builds the
registered topology from these laws. `topologyLaws` recovers all
four laws from any registered topology. Neighborhoods in this book
are open. The bridges to Lean’s neighborhood filter use an open
neighborhood inside an arbitrary member of the filter. The induced
family on E uses preimages under inclusion. Its image back in X gives
the printed intersections with E. The open cover definition quantifies
over index types in the space’s universe. The bridge to compactness
also yields finite subcovers for covers indexed in other universes.

The statements about the absence of metric structure on PDF 50 mean
that the open sets alone do not determine the metric notions discussed.
The supplied example compares real distance with its pullback by
x ↦ x/(1+|x|). The inverse y ↦ y/(1−|y|) on the image gives the
same opens. Only the compressed metric is bounded, only ordinary
distance is complete, and the positive integers form a Cauchy sequence
only in the compressed metric. The identity from the compressed line
to the ordinary line cannot be uniformly continuous, since it fails
to preserve that Cauchy sequence. These examples concern general
spaces. They do not assert failure of Theorem 2.3.5 on compact domains.

In Exercise 2.5.1 the original arbitrary set can be empty, in which
case it cannot be connected by Definition 2.4.1. If the preceding
more-than-one-point hypothesis also governs the last sentence, the
connectedness criterion here implies that reading. In Exercise 2.5.4
the trivial topology on a singleton is Hausdorff. A trivial space
fails Hausdorff separation precisely when it has two distinct points.
Both literal exceptions and exact corrected criteria are recorded.
The direct two-ball and common-tail arguments prove Hausdorff
separation for metric spaces and uniqueness of limits.

## §2.5 Supplied exercise proofs

The order topology uses exactly the interval, one-sided ray and
whole-space alternatives. At a least or greatest element the proof
uses a ray, and when an ordered pair has no point strictly between
its members the separating rays are cut at the two members themselves.
The infinite-limit tests use the lower and upper limits in EReal.

For Exercises 2.5.6 and 2.5.7 the topologies are constructed directly
from the ideal of finite or countable subsets. In the cofinite case
one open set leaves finitely many points to cover. A countable family
of neighborhoods cannot isolate a point, whereas metric balls of
reciprocal radius would. In the cocountable case, take an infinite
sequence of distinct points and use a cover whose members each cover
only one of these points.

Exercise 2.5.8 adapts the finite subcover contradiction from Exercise
1.5.11 and extracts a subsequence in successive finite intersections
of base neighborhoods. In the cocountable topology a convergent
sequence must be eventually constant. Remove its countable range
except for the proposed limit to see this. It supplies both requested
failures in Exercises 2.5.9 and 2.5.15, including the pointwise failure
of the converse at every point for the identity into a discrete target.

Exercise 2.5.10 uses neighborhoods and complements. For 2.5.12–13
separate an exterior point from a compact set by finitely many pairs
of neighborhoods. The remaining claims follow from covers by
complements, extending covers by a complement, or combining finite
subcovers. In 2.5.16 the real image has a finite subcover by bounded
intervals and is closed by Hausdorff separation. Its supremum lies
in its closure, so it is attained. Apply this to the negative function
for the minimum. The connected image and intermediate value arguments
also extend to topological domains.

## §3.1 Limiting values

The limit relation on E takes a function with domain the subtype E.
It includes the adherence hypothesis. Its separate distance test is
vacuously true outside the closure as explained in Remark 3.1.7.
On the whole space this test recovers continuity at a point when the
limit is the actual value there. The chapter introduction’s comparisons
and interchange questions on PDF 53 lines 9–35 preview the later
pointwise and uniform convergence arguments.

The supplied proof of Proposition 3.1.5 follows the hint to use the
method of Theorem 2.1.4. The values of a bad sequence stay separated
from the proposed limit. For the fourth condition the extension at the
added point always has the prescribed limiting value. If the point is
already in E, agreement with the original function is separately
required. Remark 3.1.6 applies the sequence test and uniqueness of
limits to a sequence obtained from adherence.

The topological exercise separates the part using Hausdorff separation
from the implications valid without it. The two-point trivial space
gives both the failure of uniqueness and failure of agreement at the
center. The natural-number embedding uses a subtype of EReal, and every
open neighborhood of positive infinity contains a tail of its values.
The composition proof uses the actual image of the first function for
the outer limit. Exercise 3.1.6 follows the hint to apply Corollary
2.2.3 to the two extensions and then restrict. Both the denominator’s
nonvanishing on E and its nonzero limiting value are retained as in
[Analysis I Proposition 9.3.14](../Analysis1/Chapter09/Limits.lean).

## §3.2 Pointwise and uniform convergence

`PointwiseIn` uses Chapter 1 sequence convergence at each argument.
`UniformLimitIn` uses one strictly positive threshold with strict tail
indices. Both take the target distance as a parameter and apply to any
domain type. In Exercise 3.2.1 the shifts are indexed from zero, and
passing to their positive tail leaves convergence unchanged.

The power examples use the whole closed segment for differentiability
within a set and the half-open segment for the left limit at one.
Example 3.2.4 treats x = 1 separately. For 0 ≤ x < 1, the supplied
proof takes the limit L of the decreasing, nonnegative powers.
The sequence shifted by one place converges both to L and to Lx,
so L = 0. Every neighborhood of the right endpoint contains
a point where the limiting value differs from its endpoint value by
one. This excludes continuity and hence differentiability there.

On PDF 57 lines 27–35, `p057_l27` uses Example 3.2.5 twice. The
neighborhood of 1 within [0,1) is its left neighborhood. With n fixed
the inner limit equals one, so the resulting sequence is constant.
With x fixed in [0,1), the inner limit equals the endpoint function,
whose limit from the left is zero. The argument identifies each
`limUnder` value using the corresponding convergence proof.

The counterexample on PDF 59 lines 3–5 uses this same left limit.
For each n some x in (0,1) has xⁿ > 1/2, while the pointwise
limit from Example 3.2.4 is zero at x. Remark 3.2.8 fixes the only
possible uniform limit. Taking n = N+1 contradicts any proposed
uniform threshold N. This argument concerns [0,1]. Exercise 3.2.2(b)
uses the same witnesses on (−1,1).

Example 3.2.6 uses a local Darboux definition of the Riemann integral
on a closed interval. `StepArea` calculates a finite step function’s
area from open cells by height times length, joining adjacent pieces.
Their finitely many endpoints can have arbitrary values. Equivalently
one can include each endpoint as a singleton cell of length zero.
`StepArea.cut` inserts a partition point without changing the sum.
`StepArea.mono` uses these cuts to compare step functions on different
partitions. `RiemannArea` requires boundedness and the same real number
as the least upper bound of lower step areas and greatest lower bound
of upper step areas. Both comparisons include the endpoints. A step
function bounds itself from both sides, so its area is its integral.

For the rectangular pulse, the middle cell has width 1/(2n) and
height 2n. The cells on either side contribute zero. Every fixed x > 0
eventually lies to the right of the support, and zero always lies to
its left for n ≥ 1. The zero limit therefore has integral zero.

The supplied continuous variant on PDF 57 lines 60–62 differentiates
F(x) = x^(n+1)(2−x^(n+1)) on [0,1]. Its derivative is continuous.
To prove `RiemannArea.ofDerivative`, bisect the interval until the
oscillation of the derivative on each piece is less than ε. By the
mean value theorem the secant slope equals a derivative value there.
The step function of slopes has area F(1) − F(0) by cancellation.
Lowering and raising its values by ε gives Darboux bounds with
areas F(1) − F(0) ± ε. For this F the difference is one. The derivative
vanishes at one, and both xⁿ and nxⁿ tend to zero when 0 ≤ x < 1.

For the moving bump on PDF 58, `SymmetricIntegral` uses the local
Darboux integral on [−N,N] with real radii N tending to infinity.
For fixed n, every N ≥ n + 1 includes the whole rectangle [n,n+1].
Its integral is exactly one. For fixed x, every integer n larger than x
moves that rectangle past x. Thus the pointwise limit is zero, whose
integral on every symmetric interval is zero.

The geometric sums in Exercise 3.2.2
start at exponent one. In the open-interval case, restoring the
constant term gives the finite geometric sum. Multiplying by 1 − x
and subtracting the constant contribution leaves x − x^(N+1).
The powers tend to zero for every fixed x in (−1,1). Uniform
convergence would eventually put successive partial sums within
1/4 of the same value at each x, whereas arbitrarily near one their
difference can exceed 1/2. At either endpoint of the closed segment
the absolute difference of consecutive sums is exactly one. A putative
limit would eventually be within 1/3 of both, which is impossible.

## §3.3 Uniform limits and continuity

The proof of Proposition 3.3.3 constructs the sequence of limiting
values on the positive indices. Its zeroth entry repeats the first,
so Chapter 1 completeness applies. The theorem returns that sequence
and its shared limit with the limit function on the original domain.

`BoundedRangeIn` follows Definition 1.5.3 at every possible center.
`BoundedMapIn` requires one covering ball as in Exercise 3.2.4. They
coincide for nonempty targets. Proposition 3.3.6 proves the range
version directly, and Exercise 3.3.6 also proves the covering ball
version and the resulting common bound. Exercise 3.3.5 uses the
powers from Example 3.2.4 and points n/(n+1) approaching one.

## §3.4 The metric of uniform convergence

`BoundedFunctions` is a set of maps defined by range boundedness.
`UniformDistance` takes the supremum of the actual range of distances
when the domain is nonempty. The empty case has distance zero by
definition. The proof of completeness passes from pointwise Cauchy
sequences to a uniform limit using a common tail estimate, then takes
the closed subspace of continuous maps.

The footnote on PDF 63 and the reference in Exercise 3.4.4 name the
power set and specification axioms. The available Analysis I volume
numbers the function-space and specification results 3.10 and 3.5.
For `p063_l44`, specify the total single-valued relations in the
power set of X × Y. Each relation has a unique output at every input.
Taking these outputs gives a map, and the graph of any f recovers f
by function extensionality. Restrict this set of maps to bounded
ranges. The construction also covers empty domains and codomains.

A finite set of pairs of arguments and open target sets specifies
the finite intersection of cylinders, allowing more than one
constraint at the same argument.

## §3.5 Series and the Weierstrass M-test

At count N, `FunctionSum` sums the terms with indices 1 through N
using `Finset.range N` and offset one. The empty sum supports induction.
Remark 3.5.3 tests these same finite sums by convergence at each argument.
`NumericalSeriesConverges` uses a zero-based sequence of terms,
so the terms for the geometric example have exponents i + 1. `SupNorm`
is used with a boundedness proof, and empty domains have norm zero.
The comparison of differences of prefixes is proved by induction in
the ordered case and by symmetry otherwise. In the hint to Exercise
3.5.2, `normPartialSum F N` sums the first N sup norms, with the
same index shift as `FunctionSum`. Lemma 1.4.7 gives the Cauchy
condition for these real sums. The termwise comparison bounds the
distance of the continuous partial sums uniformly in the argument.
For Theorem 3.5.7 the convergence hypothesis uses the same
`NumericalSeriesConverges` as the example following Remark 3.5.3. Theorem 3.4.5 gives
a continuous limit of the partial sums, including the empty sum.
Raising the cutoff from N to N + 1 allows Proposition 3.4.4 to
convert convergence in the uniform metric to uniform convergence
of the series indexed from one. In the formulation immediately
following the theorem, `AbsolutelyConvergentNumericalSeries` asks
for convergence of the series of absolute values. Each sup norm
is nonnegative by `p066_l11`, so the same Cauchy bound applies.
Only boundedness is needed to obtain a uniform limit here.
For Example 3.5.8 the local root test `seriesOfRootBound`
raises the bound on each root to its positive degree and compares
both series of partial sums with the geometric series from
Example 3.5.4. Completeness gives convergence in each case.
At initial label one the degree of each root of r^(i + 1) is
i + 1, so the root is exactly r.

## §3.6 Uniform convergence and integration

The functions are represented on the line. `UniformOnSet`
takes the uniform limit of their restrictions to the integrating set.
Before the comparison on PDF 67, lines 19–24, the Darboux
integrals require boundedness of the limit. The auxiliary
`p067_l19` obtains the bound from a single `RiemannArea`
approximant with error below one. Its helper `uniformLimitBoundedOn`
works on any set, including an empty interval. No common bound
on the approximants is required.

For `p067_l25` the local Darboux integrals on [a,b] are the
supremum of areas of step minorants and the infimum of areas of
step majorants. Constant functions supply both kinds of bounds.
Shifting any minorant of the approximant down by ε gives a minorant
of the limit, with its area reduced by ε(b−a). Shifting majorants
up gives the other inequality. Taking the two bounds uses the
approximant's integrability and also works when a = b.
For `p067_l62` both bounds use index N + 1. The integral of that
approximant cancels in their difference, leaving 2ε(b−a).
For `p067_l75` the error is measured from the lower integral.
The gap estimate for all ε > 0 identifies this with the integral
of the limit. The strict cutoff n > N in Definition 3.2.7 becomes
the inclusive cutoff n ≥ N + 1 in the error estimate.

Theorem 3.6.1 uses `ClosedIntervalArea`. For a ≤ b this is
`RiemannArea`. A positive gap contradicts the estimate at a small
enough tolerance, so the lower integral also bounds the majorants
from below and is their infimum. The same choice of a sufficiently
small tolerance in the error bound gives convergence. These choices
avoid division by b−a, allowing a = b. For b < a the interval is
empty, and every integral in the statement is zero.

For Corollary 3.6.2, `StepArea.add` inserts the cuts from one
subdivision into the other. Adding pairs of minorants and then
pairs of majorants bounds the two Darboux integrals of the sum
on opposite sides by the sum of the integrals. This proves
additivity, hence the integral formula for finite partial sums
by induction from the empty sum. Exercise 3.6.1 applies Theorem
3.6.1 to these partial sums with the same shift by one on each
side of the equality.

Applications still formulated on general sets use the integral from
Analysis I Chapter 11. A map on an interval
can be extended arbitrarily off it, as `Has.congr` preserves the
integral. The estimates use the width of the box, equal to b−a on a
closed interval with a≤b. This also handles singleton and empty boxes.

For the power integrals in Example 3.6.3, the proof by secant
slopes from Example 3.2.6 now works on [l,r] for l < r.
The vertical tolerance ε/(r−l) gives area error ε. The primitive
x^(n+1)/(n+1) vanishes at zero and its derivative is x^n.
The geometric series converges uniformly on [−r,r], so the same
cutoff applies on [0,r]. In `p068_l62` the function at index n ≥ 1
is the power of degree n−1. Corollary 3.6.2 therefore gives the
numerical series starting at degree zero, with the primitive
evaluated at r for each term.

In `p068_l75`, x ≤ r < 1 gives strict positivity of 1−x. The
derivative of −log(1−x) is therefore 1/(1−x), which is continuous
throughout [0,r]. As in the source, this anticipates logarithmic
differentiation in §4.5. The local fundamental theorem then gives
the integral by subtracting −log 1 from −log(1−r).
In Example 3.6.3, uniqueness of the least upper bound of areas
of minorants identifies this value with the result of termwise
integration. The numerical series is expressed as convergence of
its partial sums starting with the degree-zero contribution r.

## §3.7 Uniform convergence and derivatives

The trigonometric counterexample uses the positive square root and
its reciprocal for the two half powers of the positive index.
The chain rule supplies a factor of n. Cancelling against the
positive square root gives √n. Restricting the derivative on the
line to [0,2π] justifies the endpoint calculation at zero.
In the rounded corner example, `DifferentiableWithinAt` at zero
would imply differentiability on the line because zero is interior
to the segment. On the left half-line the absolute value agrees with
negation and on the right with the identity. The two one-sided
derivatives would have to agree, contradicting −1 ≠ 1.
For the oriented increments in Theorem 3.7.1, `IntervalPrimitive`
uses a derivative within [a,b] and requires each point to belong to
the closure of the remaining points. This keeps the accumulation
condition at the endpoints. The secant-slope proof only requires
continuity at the ends of each cell. In its interior, differentiating
within the interval gives an ordinary derivative. A singleton has
zero step area and reversing the endpoints negates the increment.
Later applications still use the corresponding relative slope
predicate `Antiderivative` from Analysis I.

Theorem 3.7.1 follows the two oriented integral identities. In
`p070_l42`, subtracting the integral from a to x₀ from L and adding
the integral from a to x gives the proposed limit. Each integral is
represented by the lower Darboux integral. Restriction preserves the
uniform cutoff for the derivatives on every subinterval. Applying
Theorem 3.6.1 to the increments proves that the two lower integrals
are the corresponding Riemann integrals.

For the rest of Theorem 3.7.1, subtract the limits of increments
measured from a. Uniqueness of the limit identifies the resulting
increment between x and y with the integral of g from x to y.
Translating step minorants shows that integrands within δ have
integrals within δ|y−x|. Comparing g with the constant g(x) and
dividing by |y−x| gives the relative derivative, including at the
ends. Comparing g with the approximating derivatives instead
gives uniform convergence after adding the error at x₀.

The comparison in Exercise 3.7.1 tests every positive sequence of parameters
tending to zero and every closed segment with zero in its interior.
The family x³/(ε²+x²) comes from Example 1.2.10 of Analysis I
(PDF 25–26). Its pointwise limit is x by division for x ≠ 0 and
direct evaluation at zero. The quotient rule gives derivative zero
at the origin for each ε > 0, whereas Theorem 3.7.1 would force
any uniform derivative limit to equal one there.
Exercise 3.7.2 uses the chord estimate from the mean value theorem.
Subtract the two relative derivatives, restrict to the interval
between x and x₀, and evaluate the slope at an interior point.
This argument only needs a pointwise bound on derivative differences.
For bounded derivatives `meanValueFromUniformDistance` supplies it
from the printed uniform distance. Base convergence and the chord
bound make the functions uniformly Cauchy. After taking a limit
in the bound, compare the slope of the limit with a late
approximating slope, then with the corresponding derivative and
finally with g. Each error is at most ε/3, with the middle one
strictly smaller. This proof uses no integral identity.

Corollary 3.7.3 uses the sup norms of the derivatives restricted
to the closed interval. Their nonnegativity removes the absolute
values from the numerical convergence hypothesis. Theorem 3.5.7
gives a uniform derivative sum. Induction gives the relative
derivative of each partial sum, including the empty sum. The
convergence assumption at x₀ now supplies the remaining hypothesis
of Theorem 3.7.1.

## Example 3.7.4 and Exercise 4.7.10

The cosine terms are (1/4)ⁿ cos(32ⁿπx), with indices starting at one.
The proof follows the exercise cited by Example 3.7.4. The M-test
uses exact sup norms. For distinct arguments the mean value theorem
expresses the cosine difference as −sin z times the argument
difference at an intermediate point z. The bound |sin z| ≤ 1
then gives the desired estimate in either order. At consecutive
grid points of spacing 32⁻ᵐ, all
differences above level m vanish by periodicity. The finite geometric
estimate for levels below m and the jump at m give the lower bound
for the full series. Taking j = ⌊32ᵐx⌋ brackets x between grid points
j and j + 1. The grid may extend to negative indices, so j is an
integer. In part (c), if the derivative at x were L, all sufficiently
nearby difference quotients would be within 1 of L. Each increment
from x is then at most (1 + |L|) times the distance in absolute
value, including the zero increment when x is a grid point.
Adding these bounds across the two neighbors gives at most
(1 + |L|)32⁻ᵐ. Part (b) gives at least 4⁻ᵐ, which is impossible
as soon as 8ᵐ exceeds 1 + |L|.
For part (d), on any nondegenerate closed segment each cosine
term has a continuous derivative. The series converges at every
interior point by part (a). If the derivative norm series converged
absolutely, Corollary 3.7.3 would yield a differentiable sum.
Uniqueness of the pointwise limit identifies that sum on the
segment with the function in part (c). At an interior point the
relative derivative gives an ordinary derivative, contradicting (c).

## §3.8 Interval polynomials and compact support

`PolynomialOn` requires a finite coefficient expansion agreeing on the
interval, without conditions off it. `HasDegreeOn` records a witness
with nonzero highest coefficient. This degree is unique when a<b.
On a singleton, 1 and 1+x agree at zero, so the restricted function
alone cannot determine its degree. A proof relates finite expansions
to algebraic polynomial evaluation. For continuity on the interval
we prove the fact recalled on PDF 72 directly. Each power of the
identity map is continuous. Corollary 2.2.3 gives continuity after
multiplication by the coefficient. The finite sum is continuous by
induction, and restriction transfers continuity to the given function.

`CompactArea` in Definition 3.8.4 records continuity and the
Darboux integral on a supporting interval. For existence, bisect
until uniform continuity allows each subinterval to use its left
endpoint value within ε. Translating the resulting step function
by ±ε bounds the Darboux gap by 2ε times the length.

For Lemma 3.8.5 extend an arbitrary minorant on one interval
and an arbitrary majorant on the other by zero to their common
hull. Each extra cell has area zero. Since the function vanishes
off each interval, the two extended steps remain ordered. Taking
the corresponding bounds in both directions proves equality.
An empty support interval forces the function to vanish everywhere.

The approximation to the identity is the normalized
power of 1−x² on [−1,1], extended by zero. For positive n set
u = 1/√n. In Exercise 3.8.2(b) the primitive x − nx³/3 gives
the area 4u/3 under 1 − nx² on [−u,u]. Each lower step function
for this quadratic extends by zero to a minorant of the kernel on
[−1,1], by part (a) on [−u,u] and nonnegativity elsewhere.
The lower Darboux integral is therefore at least 4u/3 ≥ u.
The zero exponent has no real reciprocal square root and is
unnecessary for the normalization.

For Lemma 3.8.8 choose n positive with n(1−δ²)ⁿ < ε. If the
kernel has integral A, then 1/A ≤ √n ≤ n. Scaling the lower
and upper steps by 1/A multiplies their areas by this positive
factor, so the extended polynomial has unit integral. Its values
at both endpoints vanish, ensuring continuity after extension by
zero. The upper bound on 1/A gives the stated tail estimate.
`ApproximationToIdentity` records these conditions as in
Definition 3.8.6. Lemma 3.8.14 uses this same definition.

The discussion of the Dirac delta in Remark 3.8.7 gives motivation for the approximation
and specifies no topology or mode of convergence to a distribution.

## §3.8 Convolution and uniform polynomial approximation

Definition 3.8.9 uses `DarbouxConvolution` for the integral
of y ↦ f(y)g(x−y). For continuous f and g, the product is continuous.
Every supporting interval for f also supports this product.
Thus `p073_l43` needs compact support only for f. Its proof uses
continuous integrability on that interval and Lemma 3.8.5, so the
fallback value for a missing integral never arises on this domain.
For Proposition 3.8.11(a), Exercise 3.8.3 gives a bound M for f
and uniform continuity of g. To prove the exercise, extend a support
interval by one on each side and use the compact domain results there.
Two points less than one apart are either both in the enlarged
interval or both outside the original support interval.

If translating g changes its values by at most η, the product changes
by at most Mη. Comparing the lower sums in both directions shows
that the integral over [a,b] changes by at most Mη(b−a). Outside
[a+c,b+d] the product vanishes, where [c,d] supports g. This proves
continuity and compact support for `DarbouxConvolution`.

For Proposition 3.8.11(b) reflect [a,b] onto [x−b,x−a] by
y ↦ x−y. A constant cell keeps its length, and adjoining two
reflected subdivisions reverses their order. Each lower step
function therefore gives one of the same area for the reflected
integrand. Applying the reflection twice gives the reverse
inequality. Lemma 3.8.5 permits using this reflected support
interval for the reversed product.

For Proposition 3.8.11(c), distribute the product over the
sum in the second factor and apply addition on the same support
interval. Moving a scalar from one factor to the other leaves the
product unchanged. A positive scalar preserves the ordering of
the steps, a negative scalar interchanges majorants and minorants,
and a zero scalar gives a zero integral.

In Exercise 3.8.5 let A be the integral of f over [0,1]. Whenever
1 ≤ x ≤ 2 and 0 ≤ y ≤ 1, the difference x−y lies in [0,2].
Thus the integrand equals c f(y) throughout the support interval
of f. The convolution has the constant value cA on [1,2].
This argument uses continuity of g and its constant value on
[0,2], so the conclusion also holds without a support bound on g.

Remark 3.8.10 lists applications without a mathematical assertion.

For Lemma 3.8.13, the binomial formula gives the powers xᵏ(−y)ʲ⁻ᵏ.
The coefficient `j.choose k` represents j!/(k!(j−k)!) for k ≤ j
and is zero for k > j. Extend each row to 0 ≤ k ≤ n, reverse the
two finite sums, and drop the zero entries j < k in column k.
This gives exactly the inner range k ≤ j ≤ n. Each coefficient of xᵏ
is a continuous function of y, so it has a Darboux integral Cₖ over
[0,1]. Choose all Cₖ before fixing x. On the unit interval the
difference x−y lies in [−1,1], where the second factor agrees with
its polynomial. Taking the constant xᵏ outside each integral and
adding the finite family gives the expansion ∑ Cₖxᵏ. The proof
requires no condition on the values of the second factor outside
[−1,1] beyond continuity.

For the qualification on PDF 74, truncate y(1−y) to [0,1]
and 1−y² to [−1,1], setting both functions to zero elsewhere.
Their convolution vanishes on [3,4], so a single polynomial
representing it outside [0,1] would be the zero polynomial.
At x = −1/4 the integrand is nonnegative and is positive at
y = 1/4. Continuity gives a subinterval on which it exceeds
half that value. The resulting rectangle has positive area,
so the convolution cannot be zero there.

In Exercise 3.8.6(a), inserting a cut into each lower and upper
step function proves additivity on adjacent intervals. Two such
cuts separate the central mass from the tails. Each tail lies
between zero and the area of a rectangle of height ε and width
1−δ. Subtracting both from the unit integral gives the printed bounds.

For Lemma 3.8.14 the estimates hold on the entire line. Continuity
extends the strict bound for |y|<δ to a weak bound at the endpoints.
After the two cuts of Exercise 3.8.6, the central integral
lies between (f(x)−ε)m and (f(x)+ε)m, where m is the mass in
part (a). Thus its error from f(x) is at most εm+M(1−m),
bounded by ε+2Mε. On each tail the absolute integrand is
at most Mε and the length is at most one. Adding these bounds
gives (1+4M)ε.

The three corollaries successively handle supported functions,
functions vanishing at the endpoints and arbitrary functions on the
unit interval. Theorem 3.8.3 composes with the inverse affine map on
proper intervals. The constant value f(a) handles the empty interval
and singleton separately. The density statement uses §3.4's uniform
metric on bounded maps.

The first step of Exercise 3.8.8 uses only the vanishing moments.
For each coefficient, scale the lower and upper step functions,
reversing their roles if the coefficient is negative. Adding the
resulting integrals gives zero. Equality of the two products on
[0,1] suffices because it preserves all lower and upper steps.
For the second step, let the polynomials converge uniformly to f.
Boundedness of f gives uniform convergence of the products to f².
Theorem 3.6.1 yields an integral equal to the limit of the zero
integrals. If f(x) were nonzero, continuity of f² would place a
rectangle of positive area below it, even if x were an endpoint.
This contradicts the vanishing integral.

## §3.8 Further remarks

Remark 3.8.12 gives no proofs. For associativity, evaluate the
compact Darboux integral using a primitive provided by the real-line
integral. Proposition 3.8.11(a) permits repeating the comparison
for nested convolutions. For fixed z the double integrand
f(y)g(x−y)h(z−x) is continuous. If [a,b] supports f and [c,d]
supports h, its support lies in [z−d,z−c] × [a,b] in the (x,y)
coordinates. Fubini therefore applies and the translation x ↦ x−y
gives the inner convolution of g with h.

A point mass at zero acts by integration of translations or by pushing the
mass forward along t ↦ x−t. Applying either operation to the Dirac
mass leaves the original function unchanged.

For the derivative identity let g be a smooth cutoff equal to one
on [−2,2] and zero outside [−3,3]. Let f(x) = g(x)x² sin(1/x²)
away from zero and f(0) = 0. The difference quotient at zero
is bounded in absolute value by |x|, so f′(0) = 0.
For large n, at x = 1/√(2πn) both cutoffs g(x) and g(−x)
are one and f′(x)g(−x) = −2√(2πn). Thus the differentiated
integrand at convolution argument zero is unbounded on [−1,1].
Every compact Riemann integral requires a bound on its support,
and the integrand vanishes off that support.

For C¹ factors, the derivative of g vanishes on the open complement
of its support interval. Exercise 3.8.3 therefore gives uniform
continuity of g′. The mean value theorem applied between x−t and
y−t bounds the error in the linear approximation to g by η|y−x|
for y sufficiently close to x, uniformly in t. If |f| ≤ M on its
support interval [a,b], the Darboux integral comparison bounds the
resulting difference quotient error by Mη(b−a). Letting η decrease
gives the derivative f ∗ g′. Commutativity also gives f′ ∗ g.

Remark 3.8.20 gives the exponential as a counterexample to extending
the approximation theorem to all continuous functions on the line.
The argument bounds each polynomial divided by the exponential at
large positive arguments. Remark 3.8.21 names Stone–Weierstrass and
omits a proof. Its Euclidean specialization uses the algebra of
multivariate polynomial restrictions and the coordinate projections.
The L² product with real factors has the metric of Remark 1.1.10.

## §4.1 Formal power series

The center and coefficient sequence determine a series of functions.
For the question after Example 4.1.2, `NumericalSeriesSumsTo` gives
the limit of the sums over 0 ≤ i < N. At the center, the term for i = 0
is c₀ and every term with positive index is zero. Thus for N ≥ 1 the
sum is c₀ and the sum of the absolute values is |c₀|.

The radius depends only on the coefficients. Entry i of
`coefficientRoots` uses the term of degree 1+i with root degree
i+1. This omits precisely the constant term. The upper limit
`rootUpperLimit` is the infimum of the suprema of all tails in
the extended reals. Each root is nonnegative. Each tail supremum
dominates its first root, so zero bounds all these suprema below
and therefore bounds their infimum below. This permits conversion
to the extended nonnegative reals without changing the value. Taking the reciprocal exchanges
zero with positive infinity, as required on PDF 80. The open
interval of convergence is represented by the strict distance bound,
including the zero and infinite radius cases.

In Example 4.1.5(a), taking positive-degree roots gives
2n^(1/n). For each ε > 0 the sequence n/(1+ε)ⁿ tends to zero,
so eventually 1 ≤ n < (1+ε)ⁿ. The nth roots of n therefore
tend to one. To pass from a finite limit L to the upper limit,
observe that every real number above L bounds some tail from
above, and each real number below L is exceeded in every tail.
Thus the coefficient roots have upper limit two and radius 1/2.
For part (b), the nth root of q^(n²) is qⁿ when q ≥ 0 and n ≥ 1.
Taking q = 2 makes each tail unbounded above, so the infimum of
the tail suprema is positive infinity and the radius is zero.
For part (c), q = 1/2 makes the roots tend to zero. Their upper
limit is zero by the finite-limit argument in part (a), giving
infinite radius by the other reciprocal convention.

To realize the full range in Remark 4.1.4, take cₙ = qⁿ for
finite q ≥ 0. Every positive-degree root is q, including q = 0.
Part (b) gives the remaining upper limit +∞. Since the extended
reciprocal is its own inverse, every radius also occurs.

For Theorem 4.1.6(a), use the root test as in Exercise 4.1.1.
Outside the radius the distance d = |x−a| is positive. Choose
a real r between 1/d and the upper limit of the coefficient
roots. Every tail has a root above r. Multiplication by d
gives a term root above rd > 1 in every tail. For the divergence
test itself, a convergent series has terms tending to zero by
subtraction of successive partial sums. Eventually each term
then has absolute value below one, making its root at most one.

For part (b), at the center only the constant coefficient remains.
For positive distance d below the radius, choose r above the
upper limit of the coefficient roots and below 1/d. In some tail
the coefficient roots are below r, so the upper limit of the
term roots is at most rd < 1. For the convergence test choose q
strictly between this upper limit and one. Eventually each
absolute term is at most qⁿ, giving the required convergence of
the ordered partial sums of the absolute values.

`terms` has index zero for the constant term. `indexedPowers` uses
Chapter 3's series notation with term one corresponding to index zero.
`PowerSeriesSum` chooses the limit of the partial sums over 0 ≤ i < N
when these sums converge. Uniqueness makes the selection independent
of the convergence witness. This also covers conditionally convergent
endpoints. The value zero assigned in the divergent case serves only
to define a function on the whole real line.

For the positive radius criterion on PDF 80, choose a positive
real r below the radius, even when the radius is infinite.
Absolute convergence at a+r supplies convergence away from a.
Conversely, convergence at x ≠ a implies that |x−a| is at most
the radius by Theorem 4.1.6(a). This allows a convergent endpoint.

For a point inside the radius, Theorem 4.1.6(b) gives convergence
of the series of absolute values. The triangle inequality bounds
each finite tail in absolute value by the corresponding sum of
absolute values. This transfers the Cauchy condition to the original
partial sums. Completeness of the reals then supplies the limit.

For Theorem 4.1.6(c) the absolute term at the right endpoint
a+r bounds the sup norm on [a−r,a+r] because |x−a| ≤ r.
Comparison of ordered sums gives convergence of the series of
sup norms. Theorem 3.5.7 supplies a continuous uniform limit,
and uniqueness at each point identifies it with the sum function.
For any interior x choose a finite r with |x−a| < r < R. Then
[a−r,a+r] is a neighborhood of x, so continuity on this segment
gives continuity at x. The argument includes R = +∞.

For 0 ≤ r < s the bound

    (s−r)(n+1)rⁿ ≤ sⁿ⁺¹−rⁿ⁺¹

controls the differentiated series. Choose s below the radius,
drop the constant term from the absolute series at a+s and
multiply the tail by 1/(s−r). This bounds the absolute derivative
terms at a+r and permits the same M-test as in part (c).
Theorem 3.7.1 applies to original prefixes of length n+1 and
derivative prefixes of length n, with base value c₀ at a.
Uniqueness of the pointwise limit identifies the resulting
primitive with the original sum throughout the smaller closed
interval, and relative derivatives give ordinary derivatives at
interior points. Since |x−a| ≤ r < R implies |x−a| < R, the
derivative on [a−r,a+r] agrees everywhere with the uniform sum
of the differentiated series. The same uniform bound applies to
the error from the ordinary derivative at both endpoints.

For part (e), take the larger of the two smaller radii chosen
at y and z. The full interval [y,z] lies in the resulting closed
segment, so the M-test bound restricts to [y,z]. Evaluate each
monomial by the primitive cₙ(x−a)ⁿ⁺¹/(n+1), using the Riemann
area of a singleton when y = z. Corollary 3.6.2 then identifies
the limit of the ordered sums of these areas with the integral
of the sum. Its label i = n+1 corresponds to degree n.

The criterion on PDF 81 recovers the radius from convergence
strictly within a proposed threshold and divergence strictly beyond
it. If the threshold and radius differ, take a finite r strictly
between them. At a+r the test and Theorem 4.1.6(a,b) then disagree.
This argument covers zero and infinite radii without any hypothesis
on the boundary.

Example 4.1.7 drops the zero coefficient before using the ratio test.
The tail entry i is (i+1)(x−1)ⁱ⁺¹. For x ≠ 1 all these entries are
nonzero, and the ratio of consecutive magnitudes simplifies to
(1 + 1/(i+1))|x−1|. The reciprocal tends to zero, so the ratio
tends to |x−1|. Below distance one, choose q strictly between
that distance and one. Beyond some N, consecutive magnitudes
have ratio at most q. The nth subsequent term is bounded by
the magnitude at N times qⁿ. Compare with the geometric series,
then restore the finite initial segment using the identity
for a sum over a range of length k+n. At x = 1 the center
calculation applies directly.
Above distance one the consecutive ratios eventually exceed
one. The magnitudes from then on are at least the first positive
magnitude in that tail, contradicting the necessary condition
that the summands of a convergent series tend to zero.

For the geometric example in Exercise 4.1.2(a), all coefficients
are one. Every positive-degree root is one. At |x| ≥ 1 the
terms have magnitude at least one, so the series diverges.
Inside the unit interval the convergence theorem applies.

For the second example, take c₀ = 0 and cₙ = 1/n for n > 0.
The roots are the reciprocals of the nth roots of n and tend
to one. At x = 1 the n terms from degree n+1 to 2n have sum
at least 1/2, contradicting the Cauchy condition. At x = −1
multiply an alternating tail by its first sign. Induction on the
length puts the result between zero and the first magnitude.
Those magnitudes tend to zero, so completeness gives a limit.

For part (c), multiply the nth coefficient by (−1)ⁿ. This leaves
its absolute value and hence the radius unchanged. At x every
term becomes the original term at −x, exchanging the two
endpoint conclusions of part (b).

For part (d), choose cₙ = 1/n² at positive degrees. Its nth
roots are the squares of the roots in part (b) and tend to one.
For n ≥ 1 the inequality 1/(n+1)² ≤ 1/n − 1/(n+1) gives a
telescoping majorant. Restore the first term to get convergence
at one. The same positive series bounds the absolute terms at
minus one. The constant coefficient has no effect on either test.

## §4.2 Real analyticity and Taylor coefficients

An `Expansion` retains the domain, center, positive radius and
coefficient sequence. Since r > 0, the interval is a neighborhood
of a inside E. Each x in the interval has ordered partial sums
through degree N−1 tending to f(x). The series radius must be at
least r. Otherwise a finite s strictly between that radius and r
would give divergence at a+s by Theorem 4.1.6(a). The definition
on all of E retains the explicit openness hypothesis.

The geometric example at a≠1 has coefficients (1−a)⁻ⁿ⁻¹.
The positive powers of q sum to q/(1−q) by Exercise 3.2.2(c).
Adding back the constant term gives 1/(1−q). For q = (x−a)/(1−a)
the inequality |x−a| < |1−a| ensures |q| < 1. Multiply by
1/(1−a) to obtain the reciprocal function. The ratios at zero
and two are respectively x and −(x−2). For Exercise 4.2.2,
the complement of the closed singleton {1} is open. Each
center a in it has the positive witness radius |1−a|, so the
same expansion proves analyticity throughout this domain.
At the center 1/2 in Remark 4.2.13, the geometric ratio becomes
2(x−1/2), yielding coefficients 2ⁿ⁺¹. For n > 0 the nth root
of 2ⁿ⁺¹ equals 2 times 2 raised to 1/n. The latter factor tends
to one, giving root limit two and hence radius 1/2.

Remark 4.2.3 mentions complex analyticity without a specific claim.

The sum and the function agree throughout the expansion interval.
Restrict the continuity conclusion of Theorem 4.1.6(c) to this
interval. At each point the same equality holds on a neighborhood,
so Theorem 4.1.6(d) gives the derivative there.

The derivative operator iterates `derivWithin` on the fixed domain.
Order zero returns f, order one gives its derivative relative to E,
and the successor rule applies the same relative derivative to the
preceding function. These identities hold for the operator itself.
The differentiability conditions determine when its values represent
the derivatives in Definition 4.2.4.

Differentiability to order k requires a relative slope at every
point through order k−1. A slope at x requires membership in E,
membership in the closure of E ∖ {x}, and a derivative within E.
The closure condition excludes isolated points. In a neighborhood
of x, an interval ending at x witnesses that condition directly.
For k = 0 the condition on earlier derivatives is empty. For k = 1
it is exactly relative differentiability of the original function.
For k + 1 orders, split off order zero. The remaining requirements
are precisely the first k orders for the derivative, since iterating
j times on f′ agrees with iterating j + 1 times on f. Smoothness
quantifies this condition over all natural orders.

For Proposition 4.2.6, follow Exercise 4.2.3 by induction on the
order k. Differentiate the local expansion by Theorem 4.1.6(d).
Absolute convergence of the derivative series gives convergence of
its ordered partial sums by comparison. Theorem 4.1.6(a) then gives
the radius bound for the next step on the entire original interval.
At interior points restriction to the original domain preserves
slopes. Iterating gives the rising product and factorial formulas.

For Corollary 4.2.7 keep the full domain E at each induction step.
The interval of expansion about a is open and contained in E. At
each point of this interval the derivative within E therefore agrees
with the ordinary derivative. This preserves the same neighborhood
for every order. At the center the existence of a relative slope for
each resulting expansion gives smoothness on E, and those expansions
also show that every derivative is real analytic on E.

Exercise 4.2.1 proves smoothness of c(x−a)ⁿ by induction on the
order of differentiability. The first derivative has coefficient cn
and degree n−1. At n = 0 natural subtraction leaves degree zero
and the coefficient vanishes, so the same induction handles constants.
For k + 1 ≤ n, the new coefficient gains the factor n−k, which is
positive and cancels the leading factor in (n−k)!. This gives
c n!/(n−k−1)! at the next order. At k = n the derivative is n! c.
Differentiating this constant gives the zero function at order n + 1.
Induction starting at that order shows that every further derivative
is also the zero function.

For the coefficient identity in Corollary 4.2.10, evaluate the
differentiated expansion at its center. Every positive-length
partial sum there is the constant term. Uniqueness of the limit
therefore identifies the derivative with that term. By Exercise
4.2.1 this is exactly the derivative of order k of the kth
monomial at the center, hence k! cₖ, also when k = 0. Divide
by the positive number k! at each order to identify the coefficient
sequence with the Taylor coefficients. Substitution preserves the
original radius and the sum at every point in the open interval.
In Corollary 4.2.12 the two expansions may use different radii.
Their nth derivatives at the common center are the same, so
n! cₙ = n! dₙ. Cancel the nonzero factorial for each n.
For Exercise 4.2.5 write x−a = (x−b) + (b−a). Apply the binomial
formula and use m ≤ n in each summand to express the binomial
coefficient as n!/(m!(n−m)!). Neither factor in this denominator
vanishes. This translation precedes the proof of polynomial
analyticity in Exercise 4.2.6. Extend each finite coefficient list
by zeros. Its ordered partial sums stabilize at the corresponding
polynomial. At an arbitrary center b take the common radius 1,
multiply each translated series by its coefficient and add them
inductively. Both operations hold at each finite cutoff and pass
to limits. Apply Taylor’s formula to the resulting expansion of
(x−a)ⁿ at b. This identifies the full sequence, including the zero
tail. At every order m ≤ n, Exercise 4.2.1 also gives the coefficient
directly by dividing the mth derivative at b by m!.
For Example 4.2.5, differentiate |x|³ separately on each side of zero.
The two derivatives are 3x|x| and 6|x|. At zero bound the first
remainder |y|³ by ε|y| for |y| ≤ min(1, ε) and the second
remainder 3|y|² by ε|y| for |y| ≤ ε/3. A derivative of 6|x|
at zero would give one for |x| by multiplication by 1/6.

## §§4.2 and 4.5 Changing centers and flat functions

For Exercise 4.2.7 start with the ordered geometric sum from
Exercise 3.2.2(c), restoring its constant term. For r > 0 and
|x| < r, the ratio x/r has magnitude less than one, and
1/(1−x/r) = r/(r−x). The term (x/r)ⁿ is r⁻ⁿxⁿ. In the
differentiated series, index i represents n−m. Proposition 4.2.6
gives the series for the mth derivative, and the quotient rule
computes that derivative as m! r/(r−x)ᵐ⁺¹. Divide both sides by
m!. Theorem 4.1.6(b) gives absolute convergence because x remains
inside the radius of the scaled expansion. The factorial quotient is the same as in the
translated monomial. The calculation handles every m≥0 and the full
open interval, including negative x.

In Exercise 4.2.8(a), s > 0 makes the inner interval nonempty.
Inclusion gives a−r ≤ b−s and b+s ≤ a+r. These bounds give
|a−b| ≤ r−s, and s > 0 gives r−s < r. We may therefore take
a real radius strictly between the center distance and the original
radius. In part (b) evaluate the expansion at a + (r−ε). The terms
tend to zero, so eventually their magnitudes are below one. Add one
to the sum of the earlier magnitudes to obtain a common positive
bound C. Division by (r−ε)ⁿ gives the coefficient estimate.

For part (c) fix R strictly between |b−a| and r and use part (b)
with ε = r−R. After writing n = i+m, the absolute value of each
term is at most C times term i of Exercise 4.2.7 with x = |b−a|
and radius R. Compare the ordered partial sums to obtain absolute
convergence. This justifies using the unordered sum for the value
of each new coefficient. The triangle inequality for finite sums
passes to the limit and bounds that value by C R/(R−|b−a|)ᵐ⁺¹.
For part (d) use R = r−ε with 0 < ε < s. Part (a) gives
R−|b−a| ≥ s−ε > 0, so C R/(s−ε) is a single positive constant
multiplying (s−ε)⁻ᵐ for every m. In part (e) insert zero entries for m > n. The absolute row totals
come from the binomial formula applied to |b−a|+|x−b|. Since this
displacement is strictly below r, Theorem 4.1.6(b) gives convergence
of their sum. Fubini for the resulting absolutely summable array
equates the sums by rows and by columns. Each row gives one term
of the original expansion. Dropping the first m zero entries of
column m gives the translated coefficient times (x−b)ᵐ. The column
sums form an absolutely convergent series whose ordered partial sums
therefore tend to f(x).

For part (f), any b in the original open interval satisfies |b−a| < r.
Choose s = r−|b−a|. The triangle inequality puts every x with |x−b| < s
in the original interval and hence in E. Part (e) supplies a convergent
expansion on that neighborhood, giving real analyticity at b.

The flat function cited by Remarks 4.2.9 and 4.2.11 uses the usual
real exponential. In Exercise 4.5.4 differentiate the product of the flat function
and p(1/x). On the negative half-line this is locally zero.
On the positive half-line the product and chain rules replace p
by X²(p−p′). At zero the difference quotient has polynomial factor
p(X)X, and exponential decay gives limit zero. Induction from the
constant polynomial one shows that every derivative has this form
and vanishes at zero. For Remark 4.2.11, every Taylor coefficient
and every partial sum at the center zero vanishes. Thus the series
has sum zero for every x. In any interval (−r,r) the value at r/2
is strictly positive. Uniqueness of the limit rules out equality
with the Taylor series there.

## §4.3 Abel’s theorem

For the hint to Exercise 4.3.1, add the two finite sums at each
index n. The combined term is aₙ₊₁bₙ₊₁ − aₙbₙ. Summing over N
terms leaves aₙbₙ at the endpoint n = N minus a₀b₀. The printed
sums through index N therefore use N + 1 terms.
For Lemma 4.3.2 the boundary expression tends to AB − a₀b₀.
Subtracting the first partial sum, which tends to L, gives
convergence of the second series to M = AB − a₀b₀ − L. The
equivalent equation L = AB − a₀b₀ − M keeps the first sum on
the left as in the printed formula.
In Remark 4.3.3, F and G denote the printed functions, and f and g
their respective derivatives. Work on [0,x] for x > 0 with relative
derivatives, including at the endpoints. Requiring a punctured-domain
limit point on [0,0] would make the hypotheses impossible, so treat
that cutoff separately using zero Riemann area.

The finite formula needs no continuity assumption on f or g. For
bounded Riemann integrable factors use lower and upper steps whose
area difference is arbitrarily small. Clip one lower step at the
negative of its absolute bound. The two approximation errors then
control the product error, giving integrability of Fg. Compare each
lower and upper step for (FG)′ with the increment of FG by the mean
value theorem on each open cell. The product rule and linearity now
give the area of Fg as the boundary difference minus the area of fG.
Take limits of the boundary term and the given integral as x tends
to infinity. The endpoint proof keeps the original order of the series,
so it also applies to conditionally convergent boundary values. Signed
rescaling by q = R or q = −R implements the two endpoint
substitutions. For dₙ = cₙqⁿ and y = (x−a)/q, the identity
q y = x−a gives dₙyⁿ = cₙ(x−a)ⁿ term by term. Thus the ordered
sum is unchanged. In the second case dₙ = ((−1)ⁿcₙ)Rⁿ.
For the normalized series subtract D from the sum over 0 ≤ n < N.
This gives S₀ = −D. The partial sums tend to D, so Sₙ tends to zero.
Adding the next summand yields dₙ = Sₙ₊₁ − Sₙ.
Since the series of coefficients converges, its terms have a common
absolute bound M. For |y| < 1 the geometric series with terms M|y|ⁿ
bounds the absolute terms of the power series. Apply Lemma 4.3.2 to
Sₙ and yⁿ. Both tend to zero, so the boundary contribution is
−S₀y⁰ = D and the series of Sₙ₊₁(yⁿ⁺¹ − yⁿ) sums to D − ∑ dₙyⁿ.
Adding k successive weights yⁿ − yⁿ⁺¹ from degree K leaves
yᴷ − yᴷ⁺ᵏ. The last power tends to zero for |y| < 1. Starting
at K = N + 1 and multiplying by ε gives εyᴺ⁺¹. This controls
the tail of the absolute error after the terms through degree N.
For 0 ≤ y < 1 the weights are nonnegative. A common bound M on
|Sₙ| gives the summable majorant M(yⁿ − yⁿ⁺¹). Thus the series
of absolute values converges. The triangle inequality on the finite
sums passes to the limit and bounds |∑ dₙyⁿ − D| by this series.
Choose N using Sₙ → 0 before fixing y. In the sum of N + 1 + k
terms, retain the terms through N. For the next k terms replace
|Sₙ₊₁| by its upper bound ε. Letting k tend to infinity gives the
same cutoff N for every y in [0,1).
For each fixed n, yⁿ and yⁿ⁺¹ both tend to one. Thus the finite
sum tends to zero. Adding εyᴺ⁺¹ gives an upper bound tending to ε.
The weighted error is nonnegative and eventually below this bound
on [0,1), so its upper limit there is at most ε.
With ε = 1 this comparison also gives a finite upper bound near one.
Hence the upper limit is nonnegative. Were it positive, taking ε
strictly between zero and that upper limit would contradict the
bound just proved. Thus the upper limit is zero.
For every ε > 0 the zero upper limit puts the error below ε
sufficiently near one. Since the error is nonnegative, this bounds
its distance from zero, proving ordinary convergence on [0,1).
Every y in (−1,1) sufficiently near one is also in [0,1).
On that interval the distance from the power series sum to D
lies between zero and the weighted absolute error. Squeezing gives
the normalized limit D throughout the original approach to one.
For q = R > 0 the inequality |x−a| < R gives |(x−a)/R| < 1.
The rescaled variable tends to one as x approaches a + R.
Composing with this substitution proves the right endpoint limit
using only convergence of the ordered series ∑ cₙRⁿ.
For the left endpoint apply this right endpoint result to (−1)ⁿcₙ.
The map x ↦ a + (a−x) preserves the interval and sends a−R to a+R.
The reflected term ((−1)ⁿcₙ)(a−x)ⁿ is exactly cₙ(x−a)ⁿ, so
composing with the reflection recovers the original series.
For Theorem 4.3.1 the radius hypothesis is R > 0 with the
extended radius equal to the image of the real number R.
This gives convergence to the sum function throughout (a−R,a+R).
At each endpoint, convergence of its own ordered series identifies
the value of that function there by uniqueness of limits. The two
endpoint implications are stated separately.

## §4.4 Multiplication of power series

Fix x in (a−r,a+r). From the convergence of each expansion throughout
the interval we obtain r ≤ R for each radius R by Theorem 4.1.6(a).
Since |x−a| < r, Theorem 4.1.6(b) gives finite sums C and D for the
absolute values of the two sequences of terms.
The first array has rows indexed by the second sequence. The row
estimate is valid even when the first absolute sum is interpreted as a
totalized infinite sum. The subsequent summability argument uses both
absolute convergence hypotheses. Write U and V for the two ordered
sums. For each n, summing uₘvₙ over m gives U vₙ. Multiplying the
partial sums of v by the constant U shows that the ordered sum
of the rows is U V.
For the first use of Fubini, identify
the ordered row sum with the sum of the absolutely summable array.
The interchange proved for Exercise 4.2.8(e) gives the same limit
for the ordered series of column sums. After the change of index to total degree, a condition
on the indices implements extension by zero. The first m terms of
shifted row m are zero. The tail has the same terms as column m
of the original array, so both its value and its absolute sum are
preserved. This gives absolute summability of the shifted array and
justifies the second use of Fubini. Its columns vanish beyond the
total degree. In degree n every term of the finite diagonal
has the factor (x−a)ⁿ, since m + (n−m) = n for 0 ≤ m ≤ n.
Collecting this factor leaves the convolution coefficient eₙ.
Thus the ordered power series with these coefficients converges
absolutely and sums to f(x)g(x). The recentering theorem gives
analyticity throughout the interval.

## §4.5 Exponential series and Euler’s number

The exponential is the sum function for the coefficients 1/n! at
center zero. The nth term simplifies to xⁿ/n!. Uniqueness of limits
identifies the sum of this ordered series with the defined value
whenever it converges. Theorem 4.5.2(a) supplies convergence for
every real x. For x ≠ 0 use (n+1)! = (n+1)n! to cancel |x|ⁿ and n!
in the consecutive absolute ratios. This gives |x|/(n+1) → 0.
At zero all positive-degree terms vanish. Otherwise the ratio test
of §4.1 compares the tail with a geometric series. Absolute convergence
at all points forces the radius to be infinite. For any real x,
expand about zero on the interval of radius |x|+1 and apply
Exercise 4.2.8(f) at x. This proves analyticity.
Theorem 4.1.6(d) permits differentiation at every real x. Its
derivative coefficient (n+1)/(n+1)! reduces to 1/n!, giving
exp′(x) = exp(x) and hence continuity. To integrate on [a,b] use
Theorem 4.1.6(e). The integral of the nth term is
(bⁿ⁺¹−aⁿ⁺¹)/(n+1)!. The first k integrated terms sum to the
difference of the first k+1 terms at b and a because their
constant terms cancel. Taking limits proves the formula for
Riemann area, including when a = b.

On −2 < t < 2 expand exp(xt) and exp(yt) in powers of t.
Their product has the convolution coefficients by Theorem 4.4.1.
Apply the finite binomial formula of Exercise 4.2.5 at x+y
with centers zero and y. Dividing by n! identifies each
convolution coefficient as (x+y)ⁿ/n!. At t = 1 the same
ordered series therefore sums to exp(x+y) and exp(x)exp(y).
Since exp(0) is the constant coefficient 1, the addition formula
gives exp(x)exp(−x) = 1. In particular exp(x/2) cannot vanish.
Squaring it gives exp(x) > 0. Dividing the product identity by
this positive value gives the formula for exp(−x).
For x > 0, split each partial sum of length at least two after
its linear term. The tail is nonnegative, so the partial sum
is at least 1+x. Passing to the limit gives exp(x) ≥ 1+x > 1.
Now if x < y, multiply exp(y−x) > 1 by the positive exp(x).
Addition identifies the larger product with exp(y). The resulting
strict monotonicity on the real line also gives the converse.

Exercise 4.5.1 assembles the six statements in order with the same
ordered sums and Riemann area as the individual proofs. Uniqueness of
the limit then identifies the sum function with `Real.exp`, which
also appears in the earlier flat example.

Definition 4.5.3 uses the value at one of the same exponential
series. Positivity holds by Theorem 4.5.2(e). With x = 1 each
numerator xⁿ is one, including at degree zero. Theorem 4.5.2(a)
therefore gives the ordered sum e of the reciprocal factorials
as well as absolute convergence. By uniqueness of the limit, the
finite sum over 0 ≤ k < N plus the tail from N equals e.
For irrationality the reciprocal factorial tail lies strictly between
zero and the reciprocal of the last included factorial. Multiplication
by n! clears all denominators of the sum through degree n since
k! divides n! for k ≤ n. If the resulting integer is u, then the
scaled tail for n ≥ 3 gives u < n!e < u+1, excluding any integer
value for n!e. The same tail
estimate with n = 13 checks the rounded decimal in the text and rules
out its literal interpretation as a prefix.

To prove the exponent identity, first fix x and induct on n.
At n = 0 both sides equal 1. The step from xn to xn+x multiplies
the value by exp(x) by the addition formula. Thus exp(xn) = exp(x)ⁿ,
which at x = 1 gives exp(n) = eⁿ. For a negative integer −(n+1),
the reciprocal formula gives exp(−(n+1)) = 1/exp(n+1) = e⁻⁽ⁿ⁺¹⁾.
For a rational exponent q = m/n with n > 0, write e^q using
the real power operation at the cast of q. The natural multiple
identity gives exp(q)ⁿ = exp(m) = eᵐ. The exponent laws give
(e^q)ⁿ = eᵐ. Both quantities are positive, so injectivity of the
nth power on nonnegative reals gives exp(q) = e^q.

Given real x, take a rational qₙ with x < qₙ < x + 1/(n+1).
Squeezing gives qₙ → x. By Theorem 4.5.2(c), exp(qₙ) → exp(x).
Since e > 0, continuity in the exponent yields e^qₙ → e^x.
The rational identity identifies these sequences term by term,
so uniqueness of limits proves Proposition 4.5.4.

## §4.5 Logarithm, growth estimates and joint continuity

For any real bound B, take a natural n > (B − 1)/(e − 1).
Bernoulli’s inequality gives B < 1 + n(e − 1) ≤ eⁿ. For x ≥ n,
monotonicity gives exp(x) ≥ exp(n) = eⁿ. As x tends to −∞,
exp(−x) tends to +∞, so exp(x) = 1/exp(−x) tends to zero.

For a positive target y choose a and b with exp(a) < y < exp(b)
by the two limits. Strict increase forces a < b. Theorem 2.4.5
gives connectedness of [a,b], so by Corollary 2.4.7 there exists
c ∈ [a,b] with exp(c) = y. Strict increase also gives uniqueness.
The exponential is positive, so its range is precisely (0,∞).

In Definition 4.5.5, `seriesLog` uses `Function.invFun` to
select a preimage under the exponential. Each y > 0 has such
a preimage, so exp(log y) = y. Substitution of y = exp(x) gives
exp(log(exp x)) = exp(x). Injectivity now gives log(exp x) = x.
Lean uses a total function, and neither identity requires any value
of the logarithm at a nonpositive argument.

The inverse preserves strict order on the positive ray because the
exponential preserves and reflects it. To prove continuity at y > 0,
take a < log y < b. Then exp(a) < y < exp(b). Every z in this
open interval is positive and satisfies a < log z < b by strict
increase and the inverse identities. This proves the two neighborhood
bounds required for continuity.

To apply the inverse derivative rule, first prove it locally.
Suppose f(g(z)) = z near y and g is continuous at y. As z tends
to y with z ≠ y, g(z) tends to g(y) and stays distinct from g(y).
The slope of f from g(y) to g(z) thus tends to f′(g(y)). When
this limit is nonzero, taking reciprocals gives the limit of the
slopes of g from y to z. For the exponential, the derivative at
log y equals exp(log y) = y > 0. Hence log′(y) = 1/y.

For 0 < a ≤ b the reciprocal is continuous on [a,b], since t ≥ a
there. The local fundamental theorem in `areaByPrimitive` gives
the Riemann area log b − log a from the derivative just proved.
For a = b this uses the singleton area and the difference is zero.

For x, y > 0, Theorem 4.5.2(d) gives
exp(log x + log y) = exp(log x) exp(log y) = xy.
Taking the logarithm and applying the other inverse identity gives
log(xy) = log x + log y. Since exp(0) = 1, the same inverse
identity gives log 1 = 0. For x > 0 the reciprocal formula in
Theorem 4.5.2(e) gives exp(−log x) = 1/exp(log x) = 1/x.
Taking logarithms now gives log(1/x) = −log x.

For a positive x and any real y, write x = exp(log x) = e^(log x)
by Proposition 4.5.4. Since e > 0, the real exponent law gives
x^y = (e^(log x))^y = e^(y log x) = exp(y log x).
Another application of the inverse identity gives log(x^y) = y log x.

For −1 < a ≤ b < 1, Theorem 4.1.6(e) identifies the Riemann area of
the geometric series with the ordered sum of
(b^(n+1) − a^(n+1))/(n+1) for n ≥ 0. Example 4.2.2 gives the
integrand 1/(1−t). Since 1−t > 0 on [a,b], the chain rule and
Theorem 4.5.6(a) give the primitive −log(1−t). Uniqueness of the
Riemann area identifies the sum with −log(1−b) + log(1−a).
For 0 ≤ x < 1 take a = 0 and b = x. Since log 1 = 0, the positive
powers of x divided by their exponents sum to −log(1−x).
For −1 < x ≤ 0 integrate from x to zero, giving the negatives of
the desired terms. Negating each finite partial sum and passing to
the limit gives the same formula.

For 0 < x < 2 substitute 1−x and negate the sum. Since
1−x = −(x−1), the coefficient of (x−1)^n is (−1)^(n+1)/n
for n ≥ 1. The zero constant term means that the sum of terms
of degrees 0 through N equals the negated sum of the N original
terms. The index shift therefore preserves the limit log x.

The expansion converges on (0,2), so its radius about 1 is at
least 1. If it were larger, Theorem 4.1.6(b) would give absolute
convergence at 2. Dropping the constant term leaves the harmonic
series, since |(−1)^(n+1) (2−1)^n/n| = 1/n for n ≥ 1.
The block estimate in Exercise 4.1.2(b) rules this out.

At x = 2 the signs alternate and the positive-degree magnitudes
1/n decrease to zero. The test from Exercise 4.1.2(b) starts with
a negative term. Negating each partial sum gives the signs of the
logarithm coefficients, and restoring the constant term preserves
convergence. Write L for the sum of the coefficients.
Multiplying each coefficient by 1^n preserves this sum. The right
endpoint form of Abel’s theorem with center 1 and radius 1 gives
the limit L of the power series as x approaches 2 from (0,2).
On this interval the power series equals log x, so the left limit
of the logarithm at 2 is also L. The logarithm is continuous at
2, so uniqueness of the limit gives L = log 2. The partial sum
of the first N+1 coefficients equals the sum of the first N
terms of 1 − 1/2 + 1/3 − ⋯ since the constant coefficient is zero.

For the growth result a unit-step ratio bound is iterated from an
entire unit interval. This controls every sufficiently large real
argument.

In Exercise 4.5.10 both projections are continuous on (0,∞) × ℝ.
Composing the first with the logarithm and multiplying by the
second gives a continuous function (x,y) ↦ y log x on the product.
By Theorem 4.5.2(c) the exponential is continuous, so composing
gives joint continuity of x^y = exp(y log x).

The optional proof avoids logarithms. For c > 1 choose a natural n > 0
so c^n exceeds both a and 1/a. For |nt| ≤ 1, monotonicity in the
exponent bounds (a^t)^n by max(a,1/a), so a^t < c. Applying the same
estimate to −t yields the lower bound and proves a^t → 1 as t → 0.

Now let (x,y) tend to (a,b), where a > 0, and choose an integer
m > |b|. Eventually x > 0 and |y| < m. The factor (x/a)^y lies
between (x/a)^m and its reciprocal, both tending to 1. The other
factor a^(y−b) tends to 1 by the preceding estimate. Multiplication
by a^b gives x^y → a^b.

## §4.6 Complex pairs and limits

The two fields of Lean’s complex number structure give Tao’s pair
model. Addition and multiplication match the defining formulas by
reduction. The arithmetic and conjugation proofs compare the two
coordinates. The squared modulus, conjugate product and bounds on
the mixed term give the triangle inequality. The source reciprocal and
quotient require explicit nonzero hypotheses and are identified with
the corresponding field operations on that domain.

The coordinate bijection preserves the Euclidean metric of Chapter 1.
In Lemma 4.6.14 apply Lemma 4.6.13 to both sequences. Add and
subtract the corresponding components. For multiplication take
the limits in ac − bd and ad + bc for pairs (a,b) and (c,d).
A constant first factor gives scalar multiplication. Conjugating
preserves the real part and negates the imaginary part.

For nonzero denominators converging to a nonzero limit, the sum of
the squares of their components converges to a positive number.
Take real reciprocals of these sums and multiply by the conjugate
sequence, as in Definition 4.6.12. This gives convergence of the
reciprocals and hence of the quotients.

The sign argument keeps all four proposed axioms.
Trichotomy, negation and multiplicativity already force the
contradiction.

## §4.6 Complex power series

For f : X → ℂ the real component at x is Re(f(x)), and the
imaginary component is Im(f(x)). Applying the reconstruction
identity of PDF 98 at every x gives f = Re f + i Im f by function
extensionality. This uses no topology on X.

For each x, Lemma 4.6.13 characterizes convergence of Fₙ(x) to f(x)
by convergence of the real and imaginary parts. Remark 1.1.15
identifies these real limits with limits for the real metric.
Quantifying over x gives precisely Definition 3.2.1 in both
directions. The index at which the error becomes small may depend
on x.

For uniform convergence, Lemma 4.6.11 bounds each component error
by the complex error, so the same index works for both components.
Conversely, choose indices N and M giving errors below ε/2 for the
real and imaginary parts on the whole domain. After max(N,M) the
complex error is at most the sum of those errors and is below ε
for every x.

For a complex series consider the partial sums with indices
0 ≤ n < N. Their real and imaginary parts are the corresponding
partial sums of the two real series. Apply Lemma 4.6.13 to the
sequence of partial sums to characterize convergence to z by
convergence to Re z and Im z. This argument imposes no absolute
convergence requirement.

For a complex power series centered at a, the nth term has modulus
‖cₙ‖ ‖z−a‖ⁿ. Apply Theorem 4.1.6(b) at the real point ‖z−a‖
with center zero and coefficients ‖cₙ‖. Inside the disk this gives
a summable series of moduli. Lemma 4.6.11 bounds each component
by the modulus, so each real series converges by comparison. Pair
their sums to obtain the limit of the ordered complex series.

If the series converged at a point of distance d = ‖z−a‖ beyond
the radius, its terms would tend to zero and have moduli bounded
by some M. Choose r strictly between the radius and d. At this r
the real series with coefficients ‖cₙ‖ has terms
‖cₙ‖ rⁿ = ‖cₙ‖ dⁿ (r/d)ⁿ ≤ M (r/d)ⁿ. Since 0 ≤ r/d < 1,
geometric comparison gives convergence, contradicting Theorem 4.1.6(a).

For the ratio test assume each uₙ is nonzero. The modulus of
uₙ₊₁/uₙ is ‖uₙ₊₁‖/‖uₙ‖. Take the upper and lower limits of
these ratios using suprema and infima on closed tails, allowing
infinite values. If the upper limit is below one, choose q
strictly between it and one. On a tail starting at N the ratios
are below q, so induction gives ‖uₙ₊ₖ‖ ≤ ‖uₙ‖ qᵏ for n = N.
Geometric comparison gives absolute convergence, and summing
the real and imaginary parts gives ordered convergence.

If the lower limit exceeds one, all sufficiently late ratios
exceed one. The moduli increase from a positive value on that
tail. They cannot approach zero, as either kind of convergence
would require.

After absolute convergence has been proved, a diagonal product of sums
and the complex binomial identity yield the exponential addition law.
Conjugation acts on the partial sums. The bridge to `Complex.exp`
comes after these arguments.

On PDF 100 Tao mentions that one can define a^z for a positive real a.
We supply the construction exp(z log a) using the real logarithm
and its inclusion into ℂ. No choice of complex logarithm is involved.
Since e = exp(1) in the real theory, the inverse identity gives
log e = 1, and substituting this base gives exp(z).

For a real exponent x, the product x log a is real. Each partial sum
of its complex exponential series is the image of the corresponding
real sum. Continuity of the inclusion and uniqueness of limits give
the same relation for the two exponentials. The formula used to
prove Theorem 4.5.6(d) identifies the real value with a^x.

For the logarithm about a nonzero center a take any constant b and
positive-degree coefficients (−1)^(n+1)/(n a^n). To compute the
radius, use the real series with coefficients given by the moduli.
At a real displacement x, removing the constant gives precisely
the magnitudes of the real logarithm terms at 1 + x/‖a‖. These
sum for |x| < ‖a‖ by Theorem 4.5.6(e). At x = ‖a‖ they give
the harmonic series at the real endpoint two. A larger radius
would force absolute convergence there by Theorem 4.1.6(b).
Thus the radius is exactly ‖a‖ for every b.
The book leaves the global theory of complex logarithms aside.

## §4.7 Trigonometric functions and the construction of π

The two complex functions are defined by imaginary exponentials.
Splitting each series into even and odd terms gives the trigonometric
series. Their real restrictions are identified with the usual real
functions. To apply the ratio test on PDF 103 use degrees 2n and
2n+1 for cosine and sine respectively. At x ≠ 0 each step advances
two degrees, so its ratio of magnitudes is a product of consecutive
ratios from the exponential series. Both factors tend to zero by
Exercise 4.5.1. At zero all positive-degree terms vanish.

To include every degree for the real expansions, factor iⁿ out of
the nth term of exp(ix). Its real and imaginary parts are the terms
with coefficients Re(iⁿ)/n! and Im(iⁿ)/n!, respectively. Each projection
commutes with finite sums and passage to the limit by §4.6, so the
ordered series sum to cos x and sin x.

At degree 2n the power of i equals (−1)ⁿ. At degree 2n+1 it
equals i(−1)ⁿ. The cosine series therefore has vanishing odd
terms, and the sine series has vanishing even terms. Merge each
absolutely convergent series with its missing zero terms. Since
the resulting series converge at every real x, the radius criterion
of §4.1 gives infinite radii. Their sums give the expansions at
zero on every interval (−r,r) with r > 0.

For any real x choose r = |x|+1. Both expansions about zero
contain x in the interior of their common interval. Exercise
4.2.8(f) gives new expansions about x of radius r−|x| = 1,
so both functions are real analytic everywhere.

To differentiate, the factor n+1 cancels from (n+1)! in each
series. Multiplying iⁿ by i sends its components (u,v) to
(−v,u). Thus the differentiated sine coefficients equal the
cosine coefficients, and the differentiated cosine coefficients
are the negatives of the sine coefficients. Negating the finite
partial sums and passing to their limit gives −sin x. The
infinite radii justify termwise differentiation at every x.

The addition formula and conjugation supply the real
identities. All-degree coefficients with zeros at the opposite parity
permit termwise differentiation and recentering.

For Exercise 4.7.2 suppose f(x) = 0 and L = f′(x) ≠ 0. Choose c > 0
so that the difference quotient at y differs from L by less than |L|
whenever 0 < |x−y| < c. If f(y) were zero, the quotient would be zero,
so the difference would have magnitude |L|, a contradiction.
At the origin sine vanishes and its derivative equals cos(0) = 1.
For positive y the distance |0−y| equals y, so the same c gives
the required interval (0,c) containing no sine zero.

In Lemma 4.7.3 suppose that sine has no positive zero. A zero
of cosine at t > 0 would make sin(t+t) vanish by the addition
formula. Since cos(0) = 1, any nonpositive value at x > 0 would
yield a cosine zero in (0,x] by the intermediate value theorem
of §2.4. Thus cosine stays positive for all x > 0.

The increase of sine near zero also follows independently of the
contradiction hypothesis. Its derivative is cosine, which equals
one at zero and stays positive on some interval (−c,c) by continuity.
For any a < b there, the mean value theorem identifies the difference
quotient of sine with cos(t) at some a < t < b. This gives strict
increase on (−c,c). Comparing with sin(0) = 0 gives positivity on
(0,c).

Now suppose x > 0 and sine has no zero in (0,x]. Choose y
between zero and min(c,x). Then sin(y) > 0, so sin(x) ≤ 0
would give a zero in [y,x] by the intermediate value theorem.
Thus sin(x) > 0. This argument also applies below the first
positive sine zero once its existence has been established.

Under the contradiction hypothesis both sine and cosine are positive
on the positive half-line, so their quotient cot x = cos x / sin x
is positive. The quotient rule gives numerator −sin² x − cos² x = −1
for its derivative. The denominator sin² x is positive and at most
one, so cot′(x) ≤ −1.

On [x,x+s] for x,s > 0 the nonvanishing of sine makes this derivative
continuous. The fundamental theorem for Riemann areas gives the
integral of cot′ as cot(x+s)−cot(x). Monotonicity bounds it by the
integral of the constant −1, namely −s. Hence cot(x+s) ≤ cot(x)−s.

Fix x = 1 and let s tend to infinity. For any real bound B, once
s is positive and at least cot(1)−B, the inequality implies
cot(1+s) ≤ B. Thus cot(1+s) tends to negative infinity. This
contradicts positivity on the positive half-line and proves
Lemma 4.7.3.

The infimum construction of π, Euler’s identity, periodicity and
the zero sets are proved before identifying this infimum with Lean’s
real π. The identity also distinguishes the two arguments needed for
the noninjectivity remark in §4.6.

## §4.7 Polar angles, tangent and the Leibniz series

Exercise 4.7.4 puts x = sin θ and y = cos θ. Since −1 ≤ y ≤ 1,
the intermediate value theorem of §2.4 gives t in [0,π] with
cos t = y. Then sin t ≥ 0 and sin² t = x². If x ≥ 0 take θ = t.
If x < 0 then t ≠ π, since sin π = 0. Hence θ = −t belongs to
(−π,π] and reflection gives the required components.

If two such angles θ and α have equal components, cos(θ−α) = 1.
The double-angle formula gives sin((θ−α)/2) = 0, so θ−α is a
multiple of 2π. The half-open interval forces this difference
to be zero. The polar form then follows by normalization, and
integer powers of the imaginary exponential give de Moivre’s
identities.

The supplied proof for `p104_l23` on PDF 104 defines secant and
cosecant as reciprocals and uses the tangent and cotangent quotients.
Each identity in `ReciprocalTrigonometricIdentities` requires a
nonzero denominator before dividing the unit circle equality.

On the open principal interval cosine is positive. For each real y
the tangent endpoint limits give a,b with tan a < y < tan b.
Strict increase gives a < b and injectivity. The closed interval
[a,b] is connected by Theorem 2.4.5 and contained in the principal
interval. Restrict tangent to this closed interval before applying
Corollary 2.4.7 to obtain a preimage of y. This proves surjectivity.
Take arctangent to be the inverse with values in (−π/2,π/2).
For any a < arctan y choose t between max(a,−π/2) and arctan y.
Then tan t < y, and for all z > tan t strict increase gives
arctan z > t > a. Similarly for b > arctan y use t between
arctan y and min(b,π/2). These two bounds prove continuity.
At arctan y the derivative of tangent equals 1 + tan²(arctan y)
= 1 + y² > 0. The inverse derivative rule proved for the logarithm
in §4.5 applies to the continuous principal inverse. Thus its
derivative is 1/(1+y²) throughout ℝ.

For Exercise 4.7.9 substitute
−t² in the geometric series. Use the monomial integral of Theorem
4.1.6(e) with degree 2n and coefficient (−1)ⁿ. Corollary 3.6.2
gives the integral on any compact subinterval of (−1,1), and
the primitive identifies it with the arctangent difference.
For x < 0, integrate from x to zero and negate the ordered
partial sums. At one the magnitudes 1/(2n+1) are decreasing and
tend to zero as a subsequence of 1/(n+1). Apply the alternating
test of Exercise 4.1.2(b), reversing signs because that test starts
with a negative term. Negation commutes with every finite sum and
with its limit.

Let L be the limit of the ordered alternating sums. As x tends
to one through (0,1), Abel’s theorem applied at x² gives limit L
for the series with terms (−1)ⁿ(x²)ⁿ/(2n+1). Multiply by x,
which tends to one. Distributing through the finite sums gives
terms (−1)ⁿx²ⁿ⁺¹/(2n+1), whose sum is arctan x. Continuity of
arctangent at one therefore identifies L with arctan 1.

Since arctan 1 = π/4, uniqueness of the ordered limit gives
π = 4L. Distributing the factor four into each partial sum
also gives the displayed series 4 − 4/3 + 4/5 − ⋯ with limit π.

Let Sₙ be the sum of the first n terms before scaling. The sign
of Sₙ₊₂ − Sₙ follows from the decrease of the odd reciprocals.
Both subsequences converge to π/4, so S₄ ≤ π/4 ≤ S₃. Evaluating
these two rational sums gives the strict bounds 4 − 4/3 < π < 4.
Only the separate decimal check uses numerical bounds on Lean’s π.

## Chapter 5 opening and §5.1 Periodic functions

For the compactly supported example on PDF 107, fix a closed
bounded interval containing the support. Theorem 3.8.3 gives an
approximation to within ε/2 there. Evaluate the same polynomial
on the whole line, keeping the strict error bound below ε on the
chosen interval. A global uniform approximation would go beyond
the interval assertion in §3.8.

The square root example concerns expansion at zero. Assume that
an extension agrees with the square root near zero on [0, ∞).
An expansion gives a derivative by §4.2, so the product rule makes
the right derivative of its square zero at zero. Yet the square agrees
locally with the identity on the right and has right derivative one.
Uniqueness of the right derivative rules out the expansion.

For the historical remark, the unrestricted pointwise
reading fails by the Baire argument for the indicator of the irrationals.

Periods are strictly positive as in Definition 5.1.1. Translate by
natural multiples by induction, then translate backward by substitution.
For the nonintegral frequency question recover the angle from its sine
and cosine. A quarter turn deals with the sine wave.

The floor is the supremum in Exercise 5.1.1. The fractional part
provides the periodic extension from any half-open unit interval.
On PDF 109 both endpoint values of the closed interval coincide
for a periodic function. Gluing two restrictions proves continuity
there. A periodic fractional part has the one-sided jump described
in the text when the initial interval is half-open.

## §5.1 Continuous periodic function space

Bound the norm on the compact closed unit interval, then translate
the bound to every argument. Uniform limit closure combines the
continuous limit theorem and uniqueness of pointwise limits after
translation. This gives closedness in the bounded function space.
The induced metric is complete by the closed subspace criterion.
The norm of a periodic difference has the same range on a half-open
unit interval as on the whole line, hence the suprema agree.

## §5.2 Complex integration and the inner product

Definition 5.2.1 takes two members of C(ℝ/ℤ; ℂ). The page image
confirms that the second factor is conjugated. Use the lower Darboux
integrals of the two components of their product on [0,1]. Both
components are continuous. Evaluating their primitives gives
Riemann areas, so uniqueness of the lower integral identifies
the pair with the complex interval integral. The comparison
`periodicInnerExtension` shows that `PeriodicInner`, the general
formula used for discontinuous examples, agrees on this space.

Remark 5.2.2 gives `ComplexArea` by applying `ClosedIntervalArea`
from §3.6 separately to the real and imaginary parts. An integral
exists precisely when both parts are integrable. Uniqueness of their
Darboux areas determines the complex number. For b < a, [a,b] is
empty and the integral is zero. The default value zero in
`complexDarbouxIntegral` outside the domain gives no evidence of
integrability.

For the formula on PDF 110, `areaOfDecomposition` first reads
off g and h from f = g + ih on [a,b]. Equality there suffices to
transfer both area witnesses. If g has integral s and h has integral
t then the complex integral is s + it, by uniqueness. Taking g and h
to be the actual projections gives `IntegralOfTwoComponents`.
For 1 + ix on [1,2], the real component has area 1·(2−1) = 1.
The imaginary component has area 2²/2 − 1²/2 = 3/2 by the
primitive formula. Combining them gives 1 + (3/2)i.

For a ≤ b and continuous integrands, the primitive formula on each
component identifies this integral with the complex interval integral.
The earlier `complexIntegral` used in the discontinuous examples
agrees under these hypotheses.

For the primitive in Remark 5.2.2, continuity on [a,b] alone suffices.
Write each component of P(x) as the lower Darboux integral from a
to x. For a ≤ x ≤ y ≤ b, cutting [a,y] at x shows that P(y) − P(x)
has components equal to the areas on [x,y]. Comparison with the
constant value at the point of differentiation gives the relative
derivative by §3.7. When a < b, even the endpoints are accumulation
points of the interval. Uniqueness identifies P(b) with the prescribed
integral.

For the reverse direction, a Riemann-integrable derivative can be
discontinuous. On each proper cell choose a point where the
derivative equals the slope of the primitive. The area of any
lower step function on this cell is at most the increment, and
an upper step gives the reverse bound. Singleton cells have area
and increment zero. When neighboring cells are joined, the endpoint
differences telescope. Taking the supremum of the lower sums and
infimum of the upper sums gives the component formula, and the
two formulas give the complex endpoint difference.

To integrate by parts, take primitives F and G of f and g.
The product argument of Remark 4.3.3 gives an area for each
component product in fG. Apply the finite formula there to the
four pairs of components. Subtract the two like-component
formulas to obtain the real part and add the cross terms for
the imaginary part. If fG has integral z, this proves that Fg
has integral F(b)G(b) − F(a)G(a) − z.

For a nondecreasing substitution φ, pull each cut of a lower
step function back by the intermediate value theorem. A cell
of height c contributes c(φ(y) − φ(x)) on [x,y]. To approximate
this contribution from below, cut a lower step for cφ′ at x and
y. Each discarded part is bounded by its corresponding increment
by the same mean value comparison as above.

Inside a cell, φ′ is nonnegative. If an interior point maps to
an endpoint of the image, φ has a local extremum there and its
derivative is zero. Thus a flat portion needs no choice of an
inverse. The values of a step at its two endpoints can be set
to the actual substituted integrand without changing the area.
Join the approximations at the cuts and repeat for the negative
integrand to bound the upper integral. The two bounds agree
for each component of the complex function.

For a nonincreasing φ, reflect both the real and imaginary parts
of f by taking y ↦ f(−y) on [−φ(a),−φ(b)]. Reflection preserves
the lower and upper step areas in both directions, as in §3.8.
Substitution with −φ recovers f(φ(t)) and multiplies it by −φ′(t).
Negating both components gives the reversed orientation.

In Example 5.2.3 the bar on the exponential changes frequency 1
to −1. For any nonzero integer n, divide the harmonic by 2πin
to obtain a primitive. Project the derivative to its real and
imaginary components and apply the endpoint difference formula
from Remark 5.2.2. The harmonic takes the value one at both
endpoints, so the difference vanishes. Specializing to n = −1
gives the displayed inner product.

In Remark 5.2.4 the product of f with the conjugate of g is
continuous and periodic. Its global norm bound from Lemma 5.1.5
bounds both real components. Apply continuous Riemann integrability
on [0,1] to each and use uniqueness of the lower Darboux integral
to identify the value in Definition 5.2.1. For a constant c paired
with one, each component has constant height on an interval of
length one. Thus every complex number occurs as an inner product.

## §5.2 Inner product and root mean square

For Lemma 5.2.5(a), conjugating f times the conjugate of g gives
g times the conjugate of f. The real component is unchanged and
the imaginary component changes sign. By uniqueness of the two
Riemann areas, reversing the order of the arguments conjugates
their inner product. The same identity transfers to the extended
integral whenever both functions are continuous and periodic.

For the hint to Exercise 5.2.1 translate a nonzero value to y in
[0,1). The squared modulus is continuous, so on a small closed
interval around y clipped to [0,1] it exceeds half its value at y.
Even at zero this interval has positive width. The rectangle of
that height lies below the squared modulus, which is nonnegative
elsewhere. Chapter 3 gives strict positivity of its Darboux area.
The primitive comparison in `continuousComponentArea` identifies
that area with `squareIntegral`.

For Lemma 5.2.5(b), the product of a complex value with its
conjugate is its squared modulus. Uniqueness in Remark 5.2.4
identifies the real component of the self inner product with
`squareIntegral` and the imaginary component with zero. The real
area dominates the zero area. If it vanishes, the hint gives a
contradiction for every nonzero function. Conversely the zero
function integrates to zero. The component formulation avoids
choosing an order on the complex plane.

For Lemma 5.2.5(c) distribute the conjugated factor over the sum
and integrate each real and imaginary component. Multiplication
by a complex number a + ib carries components u and v to
au − bv and av + bu. Apply real scaling and addition to these
expressions, then use uniqueness of the component areas.

In Lemma 5.2.5(d) swap the arguments by Hermitian symmetry
before applying (c). Conjugation distributes across the sum
and across the product. Swapping the arguments back leaves
the conjugate of the scalar outside the inner product.

Exercise 5.2.1 combines these four arguments as a conjunction
of universally quantified statements. In particular the scalar
identities hold for every complex number, and the vanishing
condition means equality to the zero function on the whole line.
The extended integral only enters when transferring the laws for
later applications.

For the definition of the L² norm on PDF 111,
`ContinuousPeriodicNorm` applies the real square root to the real
part of the self inner product. Remark 5.2.4 identifies the
integral of the conjugate product and Lemma 5.2.5(b) makes this
integral real and nonnegative. The extension `PeriodicNorm`
agrees by `periodicNormExtension`. The square wave on PDF 115
uses its own self pairing in `waveRootMeanSquare`.

The last equality on PDF 111, lines 33–42, uses
`continuousInnerSelf` to replace the product with the conjugate
by the squared modulus inside the integral. Positivity from
Lemma 5.2.5(b) gives the hypothesis of `Real.sq_sqrt`. This
also gives both squared identities used in later calculations.
Lines 43–44 name this norm the root mean square. Since the
square root returns a nonnegative real number, the norm is
nonnegative for every member of C(ℝ/ℤ; ℂ).

In Example 5.2.6 conjugating the first harmonic negates its
exponent. The addition law for the exponential gives exp(0)
for the product. Its real component has constant height one
on [0,1], and the imaginary component vanishes. Taking the
square root of this unit area gives one. The same argument
works with any integer in place of the first frequency.

The uniform norm on PDF 111 line 65 uses the range of the
modulus on all of ℝ. The range contains the modulus at zero.
Lemma 5.1.5(a) gives an upper bound for continuous periodic
functions, so `periodicSupIsLeastUpperBound` justifies both
comparison rules used to compute the norm.

For sin(2πx), Theorem 4.7.2(a) bounds the absolute value by
one. At x = 1/4 the angle is π/2, so the hint to Exercise 4.7.3
gives value one. Consequently the range of the modulus has
greatest member one, equal to its supremum.

For the root mean square of the same wave, the double-angle
formula writes the squared modulus as 1/2 − cos(4πx)/2. The
primitive calculation for Example 5.2.3 applies at frequency
two. Its real part gives zero area for cos(4πx). Scale this
area by −1/2 and add the constant area 1/2. Taking the square
root gives 1/√2, distinct from the uniform norm.

The general comparison on PDF 111 uses the constant function
of height ‖f‖∞² as an upper bound for |f|². Its integral over
[0,1] equals that same height. Monotonicity of the two areas
bounds the square of the root mean square. Since the uniform
norm dominates |f(0)|, it is nonnegative and one may compare
the roots.

In Lemma 5.2.7(a) the self inner product vanishes exactly when
the real square of the norm does. A real number vanishes if and
only if its square does, so Lemma 5.2.5(b) characterizes a function
of norm zero as the zero function on all of ℝ.

For the hint in Exercise 5.2.2 put A = ⟨f,g⟩, B = ‖g‖₂² and
P = Bf − Ag. Lemma 5.2.5 gives ⟨P,P⟩ ≥ 0. The first argument
rules give ⟨P,g⟩ = BA − AB = 0 and ⟨P,f⟩ = B‖f‖₂² − |A|².
Expand the second argument of ⟨P,P⟩. The term involving
⟨P,g⟩ vanishes, leaving B(B‖f‖₂² − |A|²). No division by B
occurs in this calculation.

In Lemma 5.2.7(b), if ‖g‖₂ vanishes, part (a) gives g = 0.
Both component integrands then vanish and both areas equal
zero. Otherwise B is strictly positive, so the residual bound
implies |A|² ≤ ‖f‖₂²‖g‖₂². The right side is the square of
the nonnegative product of the norms, giving Cauchy–Schwarz.
For Lemma 5.2.7(c) expand the inner product of f + g with
itself. The cross terms are conjugates, so their sum is
2 Re ⟨f,g⟩. Its upper bound 2‖f‖₂‖g‖₂ follows from part (b).
The resulting bound on the square is (‖f‖₂ + ‖g‖₂)².
Since this sum is nonnegative, the triangle inequality follows.

In Lemma 5.2.7(d) the hypothesis ⟨f,g⟩ = 0 forces its real
part to vanish. Thus the expansion `continuousSumSquare` from
the proof of (c) gives the Pythagorean identity directly,
without an estimate on the cross term.

For Lemma 5.2.7(e), write ‖cf‖₂² as ⟨cf,cf⟩. The second
argument contributes the conjugate of c and the first contributes
c itself. Their product is |c|², so the result is |c|²‖f‖₂².
Both quantities before squaring are nonnegative, giving the
identity even when c or f is zero.

Exercise 5.2.2 states all five conclusions of Lemma 5.2.7
with their separate quantifiers. Only Pythagoras assumes
orthogonality, and the homogeneity law includes every complex
scalar. The proof combines (a) through (e) on the original
continuous periodic domain.

The relation `PeriodicOrthogonal` on PDF 112 means that the
inner product of the two continuous periodic functions is zero.
Reversing their order conjugates zero, so the relation is
symmetric. Applying Lemma 5.2.7(d) gives the Pythagorean
identity that motivates the terminology.

## §5.2 Prescribing norms and comparing metrics

Exercise 5.2.3 takes the root mean square on the continuous
periodic subspace itself. A zero value would force the underlying
function to vanish identically by Lemma 5.2.7(a).
For the converse in Exercise 5.2.3 a triangular function of radius
r has integral r and peak one. A quadratic primitive gives area r/2
on each slope. The two outer intervals contribute zero, including
when an interval is a singleton. Use `RiemannArea.sumAtCut` at each
breakpoint to get the full area, then use the matching endpoint
values to extend the function periodically. Apply the square
root after an affine change of scale. For requested norms A and B use
r = A²/(2B²), giving positive offset and, when A < B, positive
slope. Subtracting c + dr = A² from c + d = B² gives
d(1 − r) = B² − A². Since r ≤ 1/2, equality of the norms forces
d = 0 for this tent. The hint’s positive slope applies when A < B.
For A = B use the constant profile with c = A².

Both metrics use `PeriodicMap`, the continuous periodic subspace
of the bounded functions from §5.1. The map `values` extracts the
underlying complex function. Lemma 5.1.5(b) supplies continuity
and periodicity of the pointwise difference. Its root mean square
defines `MeanSquareDistance`. On this difference the extended
norm agrees by `meanSquareDistanceExtension`.

For PDF 112 lines 14–23 the norm formula applies directly to
f − g. The squared distance is the integral of |f(x) − g(x)|²
over [0,1]. The lemma `meanSquareDistanceArea` gives both real
Darboux bounds for that value.

For Exercise 5.2.4, nondegeneracy of the norm and Remark 1.1.3
give the diagonal and strict positivity laws. Reversing the
difference preserves its pointwise modulus, hence the distance.
As in Exercise 1.1.6, write f − h as (f − g) + (g − h) and use
the norm triangle inequality on these two differences.

Remark 5.2.8 invokes Exercise 5.2.4 for the metric laws. To
compare with the Euclidean metric of Example 1.1.6, square
both distances. The finite-dimensional formula sums the squares
of the absolute coordinate differences. The periodic formula
integrates the squared modulus of the pointwise difference over
[0,1]. The lemma `compareSquaredDistances` exhibits both formulas.

For PDF 112 lines 28–34 the metric criterion from Chapter 3
says that convergence means the distances tend to zero.
Squaring gives convergence of the integrated squared errors to
zero by `meanSquareDistanceSquared`. In the other direction,
continuity of the square root at zero and `p112_l14` recover
the distance limit.

For Exercise 5.2.6(a) apply the norm comparison to f − g.
By the formula for the uniform distance this gives
`meanSquareLeUniform`. Proposition 3.4.4 converts the hypothesis
into convergence in the uniform metric. For each positive ε,
the same index beyond which the uniform distances are at most
ε also controls the mean square distances.

## §5.2 Failure of completeness and comparison of limits

For the discontinuous square wave, `halfPeriodArea` joins lower
and upper step functions from the two half-periods. At the jump
use the bound from the second half. At 1 use the actual endpoint
value. Both changes preserve the step areas because only open
cells contribute. Thus the two closed-interval Darboux areas of
the continuous pieces add up to the squared error integral.
The ramps differ from the target on two intervals of width δ and
at the endpoint. Each interval contributes at most δ, and the
endpoint contributes zero. Taking δ = 1/(n + 4) gives convergence. Squaring
the triangle estimate proves the approximants are Cauchy. A continuous
limit would have zero error, although its midpoint value forces a
strictly positive contribution from at least one half-period.

The fixed peaks have increasing height and shrinking support. They
tend to zero in mean square but fail to converge to zero at the
midpoint. A second family moves toward zero while maintaining norm
one. Each point eventually misses its support.

## §5.3 Trigonometric polynomials

For Definition 5.3.1, `character n` specializes `harmonic` from
Example 5.1.4. The identity `characterExponential` writes its
value as exp(2πinx), with π the least positive sine zero of §4.7.
Casting the integer n into the reals and then into the complex
numbers gives the same value as the direct complex cast.
The membership assertion on PDF 113 means period one and
continuity on ℝ, as in §5.1. Period one need not be the least
period, so this also includes the constant character at n = 0.

Definition 5.3.2 uses integer frequencies and a natural cutoff.
In `trigPolynomialFiniteExpansion`, the cutoff is equivalently
a nonnegative integer N and the coefficients are defined only
on the integers from −N to N. Restriction and extension by zero
preserve the sum at every point. The reverse implication also
checks continuity and period one by finite addition and scaling.

Extend coefficients by zero for addition. For multiplication
expand the two sums and add character frequencies in each product.
For Lemma 5.3.5, `characterFunction` puts each character in
the continuous periodic space of Definition 5.2.1. Conjugating
the second character subtracts its frequency. At difference zero
the constant integrand has area one. Otherwise the exponential
primitive has equal endpoint values. Uniqueness of both component
areas identifies the resulting number with the inner product.
For Corollary 5.3.6, `trigSumFunction` carries the finite sum
together with its continuity and periodicity. Induction on the
finite set of frequencies gives the expansion against any
continuous periodic function. Against a single character only
the matching frequency contributes. The function `truncated`
records both the recovered coefficient and zero outside the band.
For the energy identity of Corollary 5.3.6, use the self inner
product from PDF 111. Expand the first argument against the
polynomial itself. The opposite order in the coefficient formula
calls for conjugate symmetry, leaving the sum of the products
of each coefficient with its complex conjugate. Injectivity of
the real embedding gives the real norm identity.
For the full corollary identify the given function with its
expansion in the continuous periodic subspace. The condition
−N ≤ n ≤ N is exactly membership in `frequencyBand N`, and the
two strict inequalities n > N or n < −N express its complement.

Definition 5.3.7 prints the real input space C(ℝ/ℤ; ℝ).
`RealPeriodicFunction` requires continuity and period one.
`complexifyPeriodic` preserves both properties under the real
embedding. The printed `RealFourierTransform` is the restriction
of `ContinuousFourierTransform`, the same pairing on C(ℝ/ℤ; ℂ)
used in the surrounding discussion. The extension `FourierTransform`
is used in later applications. The discontinuous square wave has
its own component integral in `waveInner`. The equalities
`fourierTransformExtension` and `realFourierTransformExtension`
identify its restrictions to both continuous spaces.
For the integral in Definition 5.3.7, `fourierCharacterArea`
supplies real and imaginary Darboux integrals over [0,1].
Conjugating the second character replaces n by −n, so the
formula for the character gives exactly exp(−2πinx).
In `p114_l42` the real periodic input retains its continuity
and period when embedded. Its Fourier coefficient is complex,
and only f(x) needs the real inclusion in the displayed integral.
The doubly infinite sums use symmetric truncations as on PDF 120.
For PDF 115, lines 3–14, `continuousFourierSum` with the original
cutoff N gives the displayed finite sum. The calculation works
for every M ≥ N. The additional `HasSum` statement uses all
finite subsets of ℤ. Every subset containing the original band
gives exactly f, so the choice of summation order is immaterial.
For a polynomial, `continuousCoefficientEnergy` sums the squared
moduli over the same symmetric frequency interval. When M ≥ N,
the corresponding sum of characters represents f in the continuous
periodic space. Its squared norm is therefore the squared norm
of f, as required for the finite Plancherel identity.
In Remark 5.3.8 the support is contained in the integer interval
from −N to N. The containment allows coefficients to vanish
even at the endpoints. Thus N can be any cutoff in an expansion.
The equality of each partial sum with f holds as an equality of
functions, so the cutoff is independent of the argument. The
Plancherel series has scalar terms. Its eventual equality with
the squared norm also gives equality when viewed as a series of
constant functions.
For the inversion formula in Fourier notation use the identity
of the transform with the character inner products in the
bilateral sum. The uniform error is exactly zero after the
original cutoff. Taking N + 1 as the threshold meets the
positive-index convention of §3.2 even for N = 0.
In `p115_l22`, evaluate finite sums of functions at x before
passing to the limit. The character formula of Definition 5.3.1
identifies every factor with the exponential on PDF 115.
In the Plancherel formula `p115_l28`, the finite energy identity
gives the sum over the original interval of frequencies. Enlarging
that interval to any finite superset adds only zero terms, which
proves the bilateral identity directly.
In `p115_l40`, each real energy is embedded as a constant
complex periodic function to read the three modes of convergence
in Remark 5.3.8 literally for the scalar series as well. The
original frequency bound gives equality everywhere beyond it.
Exercise 5.2.6(a) then applies to both sequences on the unit period.

## §5.4 Periodic convolution and uniform approximation

Definition 5.4.2 restricts the product formula `PeriodicConvolution`
to the pair of continuous periodic functions in the source.
For each fixed x, the integrand t ↦ f(t)g(x−t) is continuous,
so the two Darboux areas of Remark 5.2.2 exist. Their unique
complex value agrees with the interval integral used in estimates.

Exercise 5.4.1 uses the supporting interval in Definition 3.8.4
with complex zero as the value outside it. Given x, choose an
integer k > b−x. Then f(x) = f(x+k) = 0, even at an endpoint
of the support.

Remark 5.4.3 compares Definition 3.8.9 over the whole real
line with Definition 5.4.2 over one period. Its reference to
periodicity also holds for any positive period L. Replacing x by
yL gives a function with period one supported on [a/L,b/L].
Exercise 5.4.1 shows this function vanishes. Evaluating at
y = x/L recovers f(x).

For `p118_l68`, apply Theorem 2.3.5 on [−1,2]. When |x−y| < 1,
subtracting the integer part of x places both arguments in that
interval without changing their distance or function values.
Take δ strictly below both the uniform continuity radius and
1/2 to use |x−y| ≤ δ as in the proof on PDF 118.

The convolution integral runs over one period. For continuity use
a bound M > 0 for f and uniform continuity of g as indicated in
Exercise 5.4.2. The radius for ε/(4M) works for all translated
arguments x−t and y−t. Thus the two integrands differ in norm by
at most ε/4. The real and imaginary Darboux areas on [0,1] each
differ by at most ε/4 by the area comparison from Chapter 3.
Adding gives ε/2 < ε.

For Lemma 5.4.4(a), apply the implication on PDF 44 from
uniform continuity to continuity. Replacing x by x+1 changes
the second argument from x−t to (x−t)+1. Thus the integrands
agree everywhere and the two Darboux integrals are equal.

For commutativity substitute a
reflected argument and move one piece of the interval by a period.
For `p117_l05`, split eₙ(x−y) as e₋ₙ(y)eₙ(x) by the exponential
addition formula. At fixed x the factor eₙ(x) is constant.
Pulling it out by the complex scalar rule in §5.2 leaves the
negative-frequency integral of Definition 5.3.7.
For `p117_l18`, the reference to part (iii) means part (c)
of Lemma 5.4.4. Additivity distributes convolution through
the symmetric finite sum. Scalar linearity extracts each cₙ
before the character identity gives the coefficient f̂(n)cₙ.
This includes N = 0.

Definition 5.4.5 takes a complex-valued function. Nonnegativity
requires a zero imaginary part and a nonnegative real part,
so the norm equals the real part. Unit mass means that the
two component areas on [0,1] are 1 and 0 respectively.
The strict bound applies on the closed region δ ≤ |x| ≤ 1−δ.

Expand the squared character sum against its conjugate. The last
row and column add one term for each frequency in the preceding band,
giving the triangular Fejér weights. For nonintegral arguments telescope
and factor at half angles. At integer arguments sum ones directly.
For `p118_l35`, finite additivity and scalar linearity give the
displayed sum of the weighted character integrals. The integral
of e₀ is one. All other terms vanish by the character calculation
in Lemma 5.3.5. The identity holds for every printed N ≥ 1.
Lean also gives one at N = 0 because division by zero gives
zero, a convention unused in the approximation argument.
The closed tail estimate
includes both endpoints, with strict slack in the choice of cutoff.

For the approximation theorem split the weighted error at δ and 1−δ.
Use uniform continuity at each end, translating the final segment by
one, and smallness of the kernel in the middle. Rescale by 2M+2 to
obtain the requested tolerance and the closure formulation.

## §5.5 Fourier and Plancherel theorems

Uniform polynomial approximation supplies a comparison function.
For `p120_l36`, write Fₙ for the finite Fourier sum and form
f−Fₙ in the space of continuous periodic functions. For each m
in the band, expand the inner product with eₘ in the first slot.
Lemma 5.3.5 leaves only the term at m, which cancels f̂(m).
The Fourier residual is therefore orthogonal to the full frequency band.
For `p120_l43`, give every missing frequency of P coefficient
zero before subtracting P from the Fourier sum. This gives the
linear combination in the proof on PDF 120. Swap the arguments
by Hermitian symmetry to expand the combination in the linear
slot and apply the preceding calculation to each character.
For `p120_l46`, add the two orthogonal functions f−Fₙ and
Fₙ−P to recover f−P. Lemma 5.2.7(d) turns this decomposition
into the displayed equality of squared norms.
In `p120_l51`, omit the nonnegative square of the second norm
and use nonnegativity of the comparison norm to pass from
squares to norms. As on PDF 120, the uniform bound ε implies
the same bound for the root mean square by `p111_l70`.
In Theorem 5.5.1, fix the polynomial from Theorem 5.4.1
before choosing the Fourier cutoff. If its expansion uses
frequencies from −M to M, then M+1 is a positive threshold
even for a constant polynomial. Symmetry of the metric allows
the error to be written in the order f−Fₙ of PDF 120.
The distance criterion on PDF 53 gives `p120_l17`, the
displayed limit of the residual norms. For each continuous
ramp this also controls its approximation by Fourier sums.

For the M-test on PDF 121, subtract the sums over the smaller
frequency band from those over the larger band. Separate the
remaining frequencies at zero, which lies in the smaller band
even at cutoff zero. Each of the two tails has norm at most
the sum of its coefficient norms since characters have modulus
one. Adding the bounds gives a single estimate independent of x.
The estimate applies to arbitrary coefficients, in particular
to `ContinuousFourierTransform f` in `continuousFourierTailBound`.
For `p121_l28`, apply the proof of Theorem 3.5.7 to complex
coefficients. The symmetric sums of the majorants form a Cauchy
sequence, so the preceding estimate works for any two sufficiently
large cutoffs. Use completeness for bounded maps from §3.4 with
the complex plane of §4.6. Lemma 5.1.5(iii) then supplies continuity
and periodicity of the limit F. By symmetry its distance to the
partial sums is the supremum norm with F first, as on PDF 121.
In `p121_l44`, Exercise 5.2.6(a) uses the comparison of norms
to give convergence in mean square. Symmetry puts F first in
the printed distance limit on PDF 121. The same sequence of
partial sums converges in that metric to f by Theorem 5.5.1.
Proposition 1.1.20 gives equality of the continuous periodic
functions, and hence equality of their values everywhere.
Theorem 5.5.3 substitutes that equality in the uniform convergence
statement of the bilateral M-test. The hypothesis is summability over
all integer frequencies of the nonnegative coefficient norms. The
conclusion uses the symmetric sums from −N to N, as on PDF 121.
For the closing display `p121_l60` the same substitution F = f
in the norm limit of `p121_l28` gives the supremum norm of f minus
the symmetric sum, in the printed order.

For Plancherel, `p122_l20` writes f as the residual plus the
partial sum, then writes the partial sum as the opposite residual
plus f. Symmetry in the mean square metric gives equal norms for
the two residuals, and `p120_l17` makes each smaller than ε
eventually. Applying Lemma 5.2.7(c) to both decompositions gives
the two printed bounds. For `p122_l31`, apply Corollary 5.3.6
to a polynomial with arbitrary coefficients. Nonnegativity of
the norm permits taking square roots. Specializing to the
coefficients of f gives the displayed identity for every N.
The lower inequality needs a sign check before
squaring. At the zero function the norm vanishes by Lemma 5.2.7(a).
Cauchy–Schwarz therefore makes every Fourier coefficient zero,
so the finite energies and their limit superior are all zero.
For any ε > 0 the printed lower bound on PDF 122 is then ε²,
strictly positive. In particular ε = 1 would require 1 ≤ 0.

In `p122_l47_corrected` replace the lower estimate by its
maximum with zero. The partial sum norm dominates both terms
of that maximum. Both inequalities are now between nonnegative
quantities and hence survive squaring. The square of the
norm is the coefficient energy by `p122_l31`, since the
sum of squared coefficient norms is nonnegative.

For `p122_l52` increasing the cutoff adds only nonnegative
terms. Fixing the tolerance at one supplies an upper bound for
the tail and hence for each earlier sum. The resulting increasing
bounded sequence tends to its supremum, which equals its limit
superior. Pass the corrected bounds to this limit for each fixed
positive tolerance. In `p122_l59`, regard the limit superior as
constant in ε. As ε tends to zero through positive values, both
bounds tend to the square of the norm. The maximum in the lower
bound tends to the norm by nonnegativity, even when that norm
vanishes. The squeeze test gives the claimed value.

For Theorem 5.5.4, substitute this value into the limit of
the finite energies. Every finite sum over integer frequencies
is bounded above by all sufficiently large symmetric sums,
as all terms are nonnegative. Hence the series over the integers
converges, and its sum agrees with the symmetric limit. Taking
absolute values does not change the terms.

## §5.5 Pointwise and uniform inversion

Remark 5.5.2 leaves its three assertions without proof. For the first,
extend sin((2N+1)πx) from [0,1] periodically. These functions have
supremum norm at most one. Product-to-sum and the Darboux integral
of the derivative of a cosine give two positive contributions to
each real coefficient in the frequency band. At frequency N−k one
of them is 1/((2k+1)π). Thus the real part of the Nth partial sum
at zero, multiplied by 2π, dominates the first N+1 harmonic terms.
The block argument of Exercise 4.1.2(b) rules out a uniform bound.

If each input had bounded sums at zero, the sets of inputs with
common integer bounds would cover the complete space of Exercise
5.1.3. Cauchy–Schwarz gives continuity of the coefficient maps, so
these sets are closed. The Baire category theorem gives a ball
with one common bound. Add each odd half-wave times half the
radius to the center. Comparing the sums there and at the center
by linearity contradicts the harmonic growth. This gives a single
continuous periodic function with unbounded sums at zero.

Apply Theorem 5.5.1 to that same function for convergence in mean
square. If there were a pointwise limit, the norms of the sums at
zero would form a convergent real sequence and therefore be bounded.
This contradicts their construction. Uniform convergence would imply
pointwise convergence by Exercise 3.2.2(a).

At a point of differentiability divide the change in the input by the
change in the first character, filling each removable singularity by a
derivative ratio. Multiplying this continuous quotient by the first
character shifts its coefficients by one, since the two Darboux
integrands agree. For the constant value at the base point only
the zero frequency contributes. Subtract that term and telescope.
The two boundary terms involve frequencies −N−1 and N of the
quotient. Both sequences of frequencies are injective, so Plancherel
makes both coefficients tend to zero. Their character factors have
norm one. Differentiability at the base point alone therefore
suffices for convergence there.

For Exercise 5.5.4, differentiating f(x+1) = f(x) gives equality of
the translated derivatives by uniqueness. For both the input and
the negative frequency character the real and imaginary components
are primitives of their respective derivatives in the sense of §5.2.
Apply `p110_l36_parts` to the two complex derivatives.
The endpoint products cancel. Moving the derivative from f to
the character contributes a minus sign which cancels the one in
the frequency −n, giving the multiplier 2πin. The argument includes
the constant character since it never divides by n.

For the last assertion in Remark 5.5.2, at each nonzero frequency
the original coefficient norm is at most the derivative coefficient
norm times 1/|n|, since 2π exceeds one. The product is bounded
by the sum of the squares. Plancherel for the derivative and
convergence of the reciprocal square series thus give absolute
summability, as the single term at zero does not affect convergence.
Theorem 5.5.3 yields the asserted uniform limit.

## §5.5 Applications

The trigonometric coefficients in Exercise 5.5.1(a) use the factor
two on both complex Darboux integrals. Expand the characters
inside those integrals. The positive and negative coefficients
are (aₙ−ibₙ)/2 and (aₙ+ibₙ)/2. Pair the two signs at every
positive frequency k+1. At zero the two coefficients coincide,
so the unpaired constant is a₀/2. This gives equality of partial
sums for every cutoff, and Theorem 5.5.1 gives convergence in
the mean square metric.

For Exercise 5.5.1(b) the series in the assumptions start at one.
Restoring the initial coefficient preserves summability. Apply the
two coefficient formulas from part (a) separately on nonnegative
and nonpositive frequencies. This gives absolute summability over
the integers. By Theorem 5.5.3 the exponential sums converge
uniformly to f, and their equality with the trigonometric sums
transfers that conclusion.

For Exercise 5.5.2(a) the endpoint values of (1−2x)² agree.
Its periodic extension therefore supplies a continuous input to the
Fourier transform. The constant term is 1/3 by the fundamental theorem.
The line 1−2x has unequal endpoint values, so use `unitCoefficient`
for the complex Darboux integral against the negative character on [0,1].
This agrees with the Fourier transform on continuous periodic inputs.
Apply Remark 5.2.2 twice on the interval. The quadratic contributes
no boundary term, while the line contributes −2. For n ≠ 0 the two
opposite coefficients are both 2/(π²n²). Hence the sine coefficient
vanishes and the cosine coefficient is 4/(π²n²). The reciprocal
square series converges, so Exercise 5.5.1(b) applies.

In part (b), evaluate the series at zero to sum the reciprocal squares.
In part (c), each cosine of frequency n ≥ 1 splits into the characters
of frequencies n and −n with equal weights. Each exponential coefficient
is therefore 2/(π²n²). The two together contribute 8/(π⁴n⁴) to the
sum of squared moduli. The constant term contributes 1/9 just once.
By `p111_l33` the squared norm of the periodic quadratic is the integral
of (1−2x)⁴ on [0,1], which is 1/5. Theorem 5.5.4 identifies this value
with the limit of the symmetric sums. Subtract 1/9 and multiply by π⁴/8
to get π⁴/90.

The first assertion of Exercise 5.5.3 uses the given expansion
of P on the band from −N to N. Lemma 5.4.4(a) puts f ∗ P in the
same continuous periodic space. The formula on PDF 117 gives the
expansion of f ∗ P by multiplying each coefficient by the corresponding
Fourier coefficient of f. Apply Corollary 5.3.6 to both expansions.
At every frequency outside the band both coefficients are zero.

For the second assertion, fix n and choose a positive bound M for
the modulus of f. Use Theorem 5.4.1 to approximate g within
δ = ε/(M + |f̂(n)|) by P. The convolution error at each x is
the integral of a function bounded in modulus by Mδ. To justify
the corresponding estimate on this integral z, treat zero separately.
Multiply the integrand by the conjugate of z. Its real part has
Darboux integral |z|² and is bounded by |z|Mδ, so |z| ≤ Mδ.
By Cauchy–Schwarz and the comparison of norms, taking a Fourier
coefficient increases neither uniform error bound. Apply the
polynomial identity, then add the bounds Mδ and |f̂(n)|δ to get ε.

The first display of Exercise 5.5.5 on PDF 124 conjugates g and its
coefficient. Evaluate the Plancherel identity at f+g and at f−g.
Subtract and divide by four. In the function space, conjugate symmetry
and linearity give the real part of the inner product. At each frequency
the same calculation gives the real part of the product of the two
coefficients, with the second conjugated. The modulus of that product
is at most the sum of their squared moduli. Plancherel thus gives a
convergent complex series, so its real part equals the sum of the real
parts. This places the real part outside the series as printed.

For the second identity, replace f by i f in the real series formula.
Lemma 5.2.5(c) multiplies both the inner product and every Fourier
coefficient of f by i. Since Re(i z) = −Im(z), negating this series
identity gives the sum of the imaginary parts. Combine it with the
real series identity to get convergence to the inner product in ℂ.
Writing this inner product as an integral gives the display on PDF 124.

Exercise 5.5.6(a) assumes L > 0 as part of `Periodic L f`.
The function t ↦ f(Lt) is continuous with period one. Apply the
increasing substitution of Remark 5.2.2 with x = Lt and constant
derivative L. The factor L cancels the 1/L in the coefficient
formula and the characters have argument t. The partial sums at
Lt therefore agree with the unit period sums at t. Applied to the
continuous squared error, the same substitution gives L times the
squared norm of the unit period residual. The residual norm tends
to zero by Theorem 5.5.1, so the unnormalized squared error integral
on [0,L] tends to zero as printed.

In part (b), absolute summability of the given coefficients transfers
to the Fourier coefficients of t ↦ f(Lt) by the identity from part (a).
For each ε > 0, Theorem 5.5.3 provides one threshold independent of t.
Set t = x/L. Since L is positive, Lt = x for every x, so the same
threshold gives the desired uniform bound on the real line.

In part (c), Theorem 5.5.4 for t ↦ f(Lt) sums the squared
moduli of the coefficients over all integers. By `p111_l33` the
result is the integral of |f(Lt)|² from zero to one. Apply the
real substitution from part (a) to the continuous function |f|².
Its integral on [0,L] is L times this value, and L > 0 allows
cancellation against the printed factor 1/L.

The square wave extension on PDF 115 is supplied here. Define
`waveInner` by integrating the square wave times the conjugate
of its second argument. The real and imaginary Darboux areas
are obtained by joining the two half-periods as in Exercise 5.2.5.
The singleton at 1 has zero area. For a continuous second
argument only the first half contributes. Taking a character
gives `waveCoefficient`, the Fourier coefficient with the
negative frequency in the integrand. The projection minimizes
the squared error by the same inner product calculation as in
the continuous case. The ramps of
Exercise 5.2.5 and their trigonometric approximations make this
minimum tend to zero. Subtracting the squared error from the
energy of one half gives the projection energy. By finite Plancherel
this is the sum of squared coefficient norms in a symmetric band.
Every finite set of integers eventually lies in such a band, so
nonnegativity bounds all finite subsums by one half. The sum over
the integers thus exists and agrees with the symmetric limit.

## §6.1 Linear transformations

The index k of Fin n is the printed index k+1. Dimensions are
positive. Rows use EuclideanSpace with its distance identified with
the coordinate metric from §1.1. Columns have a distinct n by one
matrix type. The transposition is an invertible additive and
homogeneous map. Matrix products are defined by the finite sums,
and the action on a row passes through its column transpose.

Linearity is the conjunction of the two stated laws. The matrix of
basis images gives the correspondence. A family with unique
coordinates is a basis. Scaling the standard family by distinct
positive integers gives infinitely many examples. Scaling only the
source changes even the matrix representing the identity.

The estimate in Exercise 6.1.4 follows from the triangle inequality
and Chapter 1 coordinate bounds. The sum in the hint is zero for the
zero matrix. Increasing it by one gives the requested strict positivity.
The resulting distance estimate gives continuity directly.

## §6.2 Differentiability

Ambient functions represent maps with restricted domains. Both
membership and accumulation are explicit as in Volume I. The
relative error uses the actual Euclidean length of the increment.
A bridge to HasFDerivWithinAt adjoins the base point with zero
error. The square example uses the printed remainder and triangle
inequality. The uniqueness argument uses a ray witnessing the
difference between maps, as in Exercise 6.2.2.

The singleton example on PDF 135 concerns two ambient maps
agreeing on the specified set. Their derivatives can differ.
For functions defined only on the singleton, Definition 6.2.2
rules out an intrinsic derivative because the point is isolated.
For the boundary issue within the definition, the zero map on
the vertical axis has both zero and plane projection as derivatives.

## §6.3 Partial and directional derivatives

Directions use positive parameter limits. Partials combine two rays,
with sign reversal for the negative direction. The domain restriction
holds eventually for interior points. Differentiating along the
diagonal uses both coordinates. Its derivative differs from the first
partial for every nonzero parameter.

For Theorem 6.3.8 the finite minimum of the coordinate radii yields
a ball on which every partial varies by at most ε/(nm). A coordinate
path is indexed by its set of completed steps. Even the intermediate
points on each edge remain inside the ball. Apply Volume I Corollary
10.2.9 to each scalar component, sum over the target coordinates,
and telescope over the source coordinates by finite induction.
This also handles negative and vanishing steps.

One-component rows encode scalar values. The gradient formula
returns the usual real quotient limit. The cubic quotient has value
zero at the origin by the convention for division by zero, checked
explicitly. Failure of additivity excludes a derivative and therefore
the joint partial continuity hypothesis. Exercise 6.3.4 uses the
one-dimensional mean value theorem on segments. Local constancy
and §2.4 connectedness settle the extra challenge.

## §6.4 Chain rule

The sequence test of Proposition 3.1.5 is applied to the normed
remainder. The two linear estimates of Exercise 6.1.4 control the
inner displacement and the second map applied to the first remainder.
The formula recovering absolute remainder from relative error holds
even at zero displacement. This handles sequences revisiting the
intermediate base point and also proves the rule on relative domains.

The one-dimensional specialization converts a real domain to the
corresponding set of one-component rows. This proves the full relative
version from Volume I. The same construction handles a curve with
arbitrary target dimension. For scalar gradients the matrix for a
pair stacks the two rows. Multiplication, addition, subtraction and
division after that pair all use the proved chain rule. Division is
differentiated on the open set where its second coordinate is nonzero.
In Exercise 6.4.5 apply the curve rule to squared distance and then
take the ordinary derivative of the positive square root.

## §6.5 Second partials

The array H i j stores the derivative in direction j of the first
partial in direction i. The rectangular difference is taken at the
given base point, which implements the translation in the proof.
The fundamental theorem along the two parallel sides gives a
Riemann integral of a difference. A transverse mean value point
gives the estimate at each parameter, with no continuity assumption
on the choice of intermediate point. The reversed estimate uses
the same rectangle and the same radius. Uniqueness transfers the
result to arbitrary representatives of the first partials.

For Exercise 6.5.1 the totalized quotient has its prescribed value
zero at the origin. Axis restrictions give both first derivatives
there, the bounds by |y| and 3|x| give continuity, and the mixed
values one and zero rule out continuous second partials.

## §6.6 Contraction mapping

Use the arbitrary metric of Chapter 1 and retain both meanings of
contraction. Strictness requires a single constant in (0,1). The
orbit estimate compares successive distances with the geometric
sequence. The difference of scaled partial sums bounds every
finite tail, so Analysis I, Lemma 7.3.3 gives the Cauchy criterion.
Continuity identifies the limit of the shifted sequence.

The stability comparison in Exercise 6.6.8 is proved directly for
given fixed points. The inference that these exist needs the
nonemptiness hypothesis from Theorem 6.6.4, as shown by the empty
complete space. For Lemma 6.6.6 the closed invariant ball has
radius twice the norm of the target. In Exercise 6.6.1 the bound
uses Analysis I, Exercise 10.2.6, proved by applying the cited
mean value theorem to subsegments. Exercise 6.6.2 uses the relative
derivative, so endpoints are included and isolated points have
no derivative.

The proof of Remark 6.6.5 is supplied here. A map with neither
kind of point gives a nonvanishing tangent field by orthogonal
projection. Stereographic charts yield two continuous complex
coordinate functions whose ratio, after conjugation and a sign
change, would extend the square map of the equator to a nonzero
map on the plane. A continuous logarithm and the intermediate
value theorem exclude this extension.

## §6.7 Inverse function theorem

For the one-variable recollection the inverse of a differentiable
bijection of the line is continuous by strict monotonicity. Apply
Analysis I, Theorem 10.4.2 with that hypothesis verified. For the
local claim the sign of the derivative persists on a small closed
interval. Its interior maps onto an open interval. In Exercise 6.7.1
the perturbation has slope one at zero and negative slopes at
points where the reciprocal fourth power is a whole number of turns.

For maps of row vectors the field of total derivatives evaluated on
each fixed vector is continuous exactly when the partials are, on
open domains. This follows from §6.3 and finite sums. All local
inverse statements keep the two open sets, both range conditions,
both inverse identities and the total derivative on the target.
The chain rule applied to the identities determines that derivative.

Translate the output and input, then compose with the inverse of
the initial derivative. Subtracting the identity gives the
remainder with derivative zero. Retain the estimates 1/(2n²)
on each partial and ‖v‖/(2n) in direction v. The straight-segment
fundamental theorem is applied componentwise as a Riemann integral.
The resulting half bound permits Lemma 6.6.6. The source is the
intersection of the ball with the preimage of the half ball.
For a sequence tending to zero, the inverse images tend to zero
and the ratio of lengths is bounded by two. This proves the inverse
error limit. Undo each of the three reductions separately.

Exercise 6.7.4 keeps the inverse already given. Restrict the source
to its nonsingular points and take their open image. Apply the
local theorem anew at every such point. Matrix inversion is
continuous at each nonsingular matrix, giving continuous inverse
partials on the smaller target.

## §6.8 Implicit function theorem

The coordinate selected for the dependent variable is an arbitrary
index i. The other variables remain in order via Fin.succAbove.
Taking i to be the last index recovers the printed theorem, and
changing i gives the variant used at regular points. For one ambient
variable the independent tuple is empty. The separate endpoint result
uses the actual singleton Euclidean space of empty tuples and gives
the zero Fréchet derivative of its constant graph function.

The constraint map replaces coordinate i by the scalar constraint.
Its derivative has the unchanged identity rows and the gradient
row. Solving the remaining linear equation gives both inverse
identities and the entries of the inverse matrix. Apply Theorem 6.7.2,
restrict its inverse to the zero slice, and prove both graph
inclusions. The chain rule on the graph gives Equation (6.1).
For Exercise 6.8.1 first shrink the constraint map as in Exercise
6.7.4. A fiber comparison then transfers the new conclusions to
the original graph function on its smaller domain.

The upper semicircle is a graph over (−1,1). Near each horizontal
endpoint the two branches preclude a graph over x, and the nonzero
partial in x gives a graph over y. The crossing of the two diagonals
admits neither coordinate graph near zero. Remark 6.8.4 uses its
stated local description by continuous graphs. The proof actually
produces C¹ graphs.

## Chapter 7. Integration and limits

On PDF 158 integrability by Riemann sums is read through the Darboux
definition of Analysis I. A finite initial segment of an enumeration
of the rationals gives a piecewise constant indicator. These functions
converge pointwise and differ from the limit on at most a countable set.
Use the Lebesgue L² seminorm for the second claim. It allows a limit
representative outside the Riemann integrable functions. Component
integrals and the integral of one hold for arbitrary measures and do
not depend on the construction of Euclidean volume.

The aside on PDF 159 uses a closed Euclidean unit ball. A rotation is a
real linear isometry with determinant one. The five-piece predicate
requires both families to be pairwise disjoint and all five original
pieces nonempty. Finite additivity and invariance under these motions
would identify the volume of a unit ball with twice itself.

## Section 7.1. The measure axioms

Represent Euclidean coordinates by `Fin n → ℝ`, with the usual finite
product topology. The closed unit cube is the pointwise order interval
from zero to one. An assignment `m` has a value on every set for ease of
application in Lean. The thirteen properties inspect only measurable
sets, including those whose membership follows from the other axioms.
The predicate `H` is kept separate to prove the dependencies between
the axioms. Nonnegative extended sums use `ENNReal`. All countable
families can be indexed in the lowest universe by an injection into ℕ.

## Section 7.2. Countable covers

A box stores ordered endpoints. Its open set is defined by strict
coordinatewise inequalities. A strict inequality in the product
partial order alone would allow a point on a face. Keep the real
product of widths and pass to nonnegative extended reals for costs.
The infimum ranges over a set of possible prices. Each price is
witnessed by an arbitrary countable index type and a family of boxes,
including the empty family for the empty set. Translation invariance
uses the original cover and the cover shifted back. For subadditivity
use a numbering starting at zero and charge the error at index j
at most ε times 2 to the power −(j+1). A dependent sum combines all
chosen covers.

## Section 7.2. Closed and open boxes

For (7.1) use the Riemann integral of Analysis I. Every indicator in
the finite sum vanishes outside one common closed interval. Extend by
zero on that interval, commute the finite sum with the integral and
use monotonicity. In dimension one each interval carries weight one.
The induction step assigns the volume of the first n coordinates as
weight and selects the boxes meeting the chosen last coordinate.

The lower bound for a countable covering uses Theorems 1.5.7 and
1.5.8 for the sup distance, which agrees with the metric on the
coordinate product. For the upper bound enlarge all sides by a common
margin. For an open box with positive widths a single sufficiently
small margin also shrinks each side strictly inside the box.

## Section 7.2. Examples and products

Use the inverse image under the unique coordinate projection to
represent a subset of the real line. For the explicit rational cover,
center the jth interval at the jth enumerated rational and allot it
width ε divided by 2 raised to j+2. The sum is ε/2. In the plane
the x-axis is covered by horizontal segments of zero outer area.

Products in Exercise 7.2.2 use concatenated coordinate vectors.
For a fixed box in one factor its cost is finite, so take the
infimum in the other factor. For the second infimum the multiplier
can be infinite. Choose the order to leave a finite multiplier in
that step whenever possible. When both factors have infinite outer
measure the upper bound is immediate. A zero multiplier is handled
separately using the existence of a countable cover.

## Section 7.2. Consequences of the thirteen axioms

Index the monotone sequences in Exercise 7.2.3 from zero. For
continuity from above, the first set is the reference set of finite
measure. For Exercise 7.2.4 the grid of open cells packs into the
unit cube. It misses internal grid faces, so use the closed cells for
the covering argument. The upper and lower bounds agree once the
boundary is known to have measure zero. Cover each coordinate face
by a single layer of closed grid cells of side 1/(2q), enlarge them
to open cubes of side 1/q and bound the total cost by 2ⁿ/q.

A common denominator handles rational widths, and translation allows
arbitrary origins. For real widths use lower and upper rational grids
whose widths differ by 1/q. None of these arguments presupposes the
existence of a measure with the thirteen properties.

## Section 7.3. Cosets and finite reassembly

Use the set of rational cosets to index representatives in the
closed unit interval. The selector is a parameter in the additivity
obstructions. The choice step itself is separate. Countable additivity
is tested on all rational shifts in [−1,1], finite additivity on
exactly 3n shifts. To rule out the introductory all-subsets assignment
in higher dimensions, attach the open unit cube in the other
coordinates. Compactness bounds the measure of the resulting union
by the cost of finitely many translated open unit cubes.

The remark on models without choice concerns formal set theory.
The selector argument supplies the obstruction within the present
analysis but does not construct a different universe of sets.
For the rigid-motion aside, null measurability for the usual Borel
volume means membership in its Lebesgue completion. If all initial
pieces were measurable in this sense, rotation and translation
would preserve their measures. Subadditivity on the new pieces
already suffices for the contradiction.

## Section 7.4. Carathéodory splitting

A set is measurable when every test set splits additively across it.
The dependent measure requires this proof. Identities involving several
sets use the outer assignment and retain the needed hypotheses. In the
half-space test clip zero to the selected interval and bound both parts
by their closed boxes. The four-piece identity gives binary unions and
intersections. For countable additivity take the supremum of finite
partial sums. All finite subsets lie in some initial segment of a
numbering, so this also handles a finite or empty family. General unions
use successive differences as in Exercise 7.4.8.

Rational boxes are represented by endpoint data. The Euclidean ball
argument uses the bound by taxicab distance from Chapter 1. Combining
these facts establishes all thirteen properties for Theorem 7.1.1.
For uniqueness, on a box the upper bounds on a measurable subset and
its complement force equality of their measures. Increasing boxes
exhaust the space. This gives agreement on all shared measurable sets.

For the stronger product assertion on PDF 168, bundle the splitting
predicate and the resulting countably additive assignment locally.
A countable cover by product boxes gives each first coordinate the
sum of active second-box costs. On the first set this sum is at least
the second set’s outer measure. The measurable superlevel set therefore
contains the first set. Integrating the sum and using the box volumes
proves the reverse inequality without assuming either set measurable.

## Section 7.5. Measurable functions

Ambient functions are tested only on Ω. Definition 7.5.1 forces Ω
to be measurable by the preimage of the whole space. For extended
real functions Definition 7.5.9 only tests rays, so Ω's measurability
is supplied separately when used. The ray and limit lemmas work
even without it. The one-dimensional box test is transported along
the single-coordinate map. Lemma 7.5.10 uses a rational strictly
between the threshold and the infimum. This avoids treating a mere
pointwise strict inequality as a uniform strict bound. Tail limits
use the reindexing of positive integers by the naturals.

The counterexample on PDF 177 puts the indicator of the selector
from §7.3 on a horizontal null line. Its pullback by the continuous
embedding recovers the nonmeasurable indicator. This supplies an
instance of the choice construction mentioned on PDF 179. The
informal terms “artificial” and “most” there give no quantifiers.
The absolute integrability qualification of PDF 176 is addressed
with the signed integral in Chapter 8.

## Section 8.1. Simple functions

The finite image in Definition 8.1.1 is taken on the specified
domain. The level-set decomposition indexes the pieces by the finite
type of attained real values, allowing it to be empty. The image
description in Example 8.1.2 needs a nonempty domain, as verified in
the issue ledger. Simplicity itself holds without this assumption.

Nonnegative extended values use ℝ≥0∞ embedded into the extended
real line of Definition 7.5.9. Exercise 8.1.3 keeps the printed cap
and mesh. At stage k the greatest grid value is also greatest among
all admissible integer multiples, including negative ones. The
finite search can omit negative candidates because zero is admissible.
An open ray pulls back to a finite union of closed superlevel sets.
Between any two finite nonnegative levels one can fit a grid point
by taking the next integer above the scaled lower level. This proves
pointwise convergence also when the target is infinite.

## Section 8.1. Integral of simple functions

A finite-support sum extends by zero away from attained positive
levels. On every simple function this is the displayed finite sum
in Definition 8.1.6. Only the nonnegative case is used to define
the integral. For Lemma 8.1.9 the pieces are grouped by their
coefficient and finite additivity applies to each group. The
coefficient zero contributes zero even for an infinite level set.
The common refinement in Proposition 8.1.10 retains the zero fibre
of each function whenever attained, so no additional empty piece
is needed. Almost everywhere means that the exceptional set has
outer measure zero, which implies measurability by Lemma 7.4.4(f).

For Remark 8.1.8 the subgraph uses strict inequalities between
height zero and the function. A vertical cylinder is measurable
by splitting the base of each test box. Intersecting the cylinder
with an open horizontal slab gives a measurable prism. Its volume
is the product proved on PDF 168. Summing over the level sets
then identifies the subgraph volume with the simple integral.

## Section 8.2. Supremum of simple minorants

Definition 8.2.2 uses the set of actual integral values of the
minorants. The formula is total, so results requiring only an
ordering of minorants hold without a measurability premise. For
measurable nonnegative functions this is Tao's definition. The
comparison in Remark 8.2.3 uses the least upper bound from
Analysis I for bounded functions on an interval.

For Exercise 8.2.1 the vanishing test first bounds each positive
superlevel by integrating a scaled characteristic function. The
reciprocal integer thresholds cover the support. The restriction
identity is proved on simple functions before passing to their
minorants. A set indicator applied to a function means that it
is extended by zero, including where the ambient value is infinite.
Changes on a null set leave the measure of every level unchanged.
The proof of Exercise 8.2.2 takes the two suprema directly and
uses only addition of simple minorants.

## Section 8.2. Monotone convergence and addition

The comparison domains in the monotone convergence proof use
c = 1 − ε. They are measurable by splitting into the finitely many
level sets of the minorant. For positive levels the strict gap
gives eventual domination, and zero levels are included from
the start. For each fixed level, Exercise 7.2.3(a) supplies the
measure limit. A finite sum of these limits gives the desired
integral limit. Letting c increase to one is valid even at infinity.

For addition, diagonal suprema commute with the addition of two
increasing sequences. This is used for values and again for their
integrals. The printed citations on PDF 189 lines 4 and 10–11
are read as Proposition 8.1.10(b) and (d) respectively, the
simple addition and monotonicity results. Induction and increasing
partial sums give the finite and countable sum formulas. The
signed warning in Remark 8.2.12 refers to Exercise 8.3.4.

## Section 8.2. Fatou, finite values and Borel–Cantelli

Lemma 8.2.13 uses measurability without stating it. The corrected
proof applies monotone convergence to the increasing tail infima.
The literal omission is material. Even if one extends the formula
of Definition 8.2.2 to arbitrary functions, finite unions of rational
translates of the Chapter 7 selector give a counterexample on
the unit interval. The finitely many shifts have a positive gap
between any two distinct shifts. Therefore sufficiently small
distinct rational translations produce disjoint copies of each
stage inside a bounded interval. Every measurable subset of that
stage must have measure zero. Thus each indicator has lower
integral zero although their increasing limit has integral one.

The null-set example on PDF 190 needs extended values. The
real codomain fails on a singleton. The extended version follows
by the almost-everywhere zero test after establishing measurability.
For Borel–Cantelli, integrate the full series of indicators and
use Lemma 8.2.14 to rule out infinite visits outside a null set.

## Section 8.2. Exercises 8.2.6–10

The denominator q is k + 1. A window outside the numerator
range 0 to q contributes no additional points of the unit interval
once both endpoints are included. For a fixed q only finitely
many integer numerators qualify. This connects the infinite-pair
condition to infinitely many denominator events. Analysis I
Corollary 11.6.5 supplies the power tests at p and p − 1.
The factor two in the interval lengths is retained. For the
Diophantine conclusion use exponent three, discard the rationals,
and shrink a positive rational constant over the finitely many
exceptional pairs. Countably many integer translates cover the line.

For Exercise 8.2.8 the exceptional thresholds are 1/(ε 2ⁿ).
In Exercise 8.2.9 the literal hint with every n ≥ N is automatic
from pointwise convergence. The stronger condition with some
n ≥ N gives decreasing tail events with empty intersection.
Continuity from above and the geometric series bound prove the
uniform claim. Intervals moving off to infinity refute it on the
whole line. A moving unit entry gives the discrete example.

## Section 8.3. Signed integration

The magnitude of an extended real is valued in ℝ≥0∞, with both
infinities sent to positive infinity. The positive and negative
parts use the same codomain. Their integral values are finite
under Definition 8.3.1. The signed integral takes their difference
in ℝ. The agreement theorem converts the signed value back to
the nonnegative extended line when the earlier integral is finite.
The nonmeasurable selector indicator settles the choice warning
on PDFs 158–159. The restriction to absolute integrability on
PDF 176 refers to the signed theory in Definitions 8.3.1 and 8.3.2.

The real-valued specialization of Proposition 8.3.3 uses
f⁺ and f⁻ as clamps of f and −f. For addition, the pointwise
identity (f + g)⁺ + f⁻ + g⁻ = (f + g)⁻ + f⁺ + g⁺ is integrated
with Lemma 8.2.10 before cancellation. The equality case for
ordered integrands follows by applying the vanishing test to
the nonnegative difference. For Exercise 8.3.4 the terms at
each point have finite support. Telescoping leaves the first
indicator although every term integrates to zero. A checked
negative value accounts for the failure of Corollary 8.2.11
without the sign hypothesis.

## Section 8.3. Limits and envelopes

The dominator and its integral may use extended nonnegative values.
Theorem 8.3.4 first bounds the limit by closed inequalities and deletes
the null locus of infinite domination from the domain. On the remainder,
real representatives retain the original integrals. Adding and subtracting
from the dominator gives the two applications of Fatou. Order reversal
explains the change of the lower limit to an upper limit.

Both Lebesgue envelopes take values in the complete extended real line.
The approximants in Lemma 8.3.6 use denominators k+1. The first pair
guarantees finite bounds for the pointwise extremal functions on the
domain. The difference has integral zero, so Exercise 8.3.3 yields
agreement almost everywhere. Transfer across a null set supplies the
previously unknown measurability and absolute integrability.

## Section 8.4. Comparing the two integrals

Use the bounded interval and Riemann integral of Analysis I, Chapter 11,
transported to one coordinate. The common refinement of two step
bounds gives the partition in Proposition 8.4.1. A cell can include
either endpoint. The open and closed intervals have the same measure,
so squeezing proves the assertion for every cell, including singletons.
The empty cell contributes zero. Finite sums of real multiples of
indicators allow either sign of each extremum.

The rational indicator on the closed unit interval has unequal
Riemann envelopes from Analysis I and is null almost everywhere.
Finite rational hits show that even bounded monotone convergence
can fail to yield a Riemann integrable limit. A separate indicator
on the line uses the nonmeasurable selector from Chapter 7.

## Section 8.5. Complementary envelopes

A Boolean parameter fixes the order of coordinates throughout the proof.
Inner integrals of indicators initially use upper and lower envelopes
because the individual sections might fail to be measurable.
The constant one bounds their upper integrals on the finite interval.
For functions whose sum dominates an integrable function, subtracting
majorants gives the complementary lower estimate. Equality of the
sum gives the exact exchange of upper and lower envelopes. Applying
Lemma 8.3.6 twice then comparing integrals shows the gap is zero
almost everywhere.

The covering argument uses countable series, extended by zero to
sequences, and real majorants. If a nonnegative majorant has finite
integral, its infinite locus is null. There the maximum of the real
representative and the function being bounded supplies a genuine
everywhere majorant with unchanged integral.

## Section 8.5. The covering estimate

A rectangle can extend beyond the fixed square. The restricted
iterated integral in the proof of (8.2) equals the product of the
two clipped lengths. For the one-box cover of the closed square
of radius one by the open square of radius two, the corresponding
values are four and sixteen. Even an allowed cover need not give
the two printed equalities. The inequalities suffice, and integrating
over the full line twice recovers the full areas exactly.

The proof applies Corollary 8.2.11 to each section and then to the
outer integral. Each covered point contributes at least one to
the summed indicator. This majorant yields (8.2) by using a cover
within an arbitrary positive error allowance. Both coordinate
orders are included.

## Section 8.5. Nonnegative reductions

For a measurable set in a square, the two estimates from (8.2)
give matching upper and lower section integrals. Their nonnegative
gap has integral zero. The inner criterion yields an integrable
section for almost every outer variable. Extension by zero to the
full line gives an integrable representative for the outer integral.

The predicate `Iterates` retains measurability of the integrand,
almost every section, and the inner integral as a function of the
outer variable. Values on exceptional sections use the total
nonnegative integral formula. Completeness and the null-change
theorem ensure those values cannot affect the result.

The reductions use finite sums over nonzero levels, increasing
dyadic approximants with bounded support, and then the increasing
restrictions to squares of radius k+1. Countable unions of null
sets suffice to pass to both increasing limits.

## Section 8.5. Signed Fubini

For each nonnegative part, its iterated integral is finite. By
Lemma 8.2.14 the inner integral is therefore finite almost everywhere.
Take real representatives there, subtract the two functions and
integrate by Proposition 8.3.3. Exceptional sections remain outside
the assertion about existence of the inner integral. The displayed
iterated formula uses the total integral operation, whose value on
exceptional sections is immaterial.

The vertical axis is a null product. Tao’s sign example vanishes
off this axis, yet its section at zero has absolute value one
except at the origin and so has infinite absolute integral.
