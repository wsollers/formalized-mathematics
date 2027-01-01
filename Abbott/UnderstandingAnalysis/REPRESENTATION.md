# Representation

Use ordinary Lean theorems and Mathlib definitions for real analysis. Prefer
Mathlib's real and rational numbers, typed sets, functions, sequences, filters,
topological and metric notions, derivatives and integrals. Import specific
Mathlib modules. Do not recreate first-order logic or encode these mathematical
proofs as data. These results are in Lean's foundations, not assertions of
derivability from a restricted collection of source axioms.

Preserve the book's domains, hypotheses and conclusions. When its vocabulary
differs from Mathlib, prove an equivalence or representation bridge once and
record the choice. Abbott's natural numbers start at 1: use positive naturals
or explicit positive-index hypotheses where that distinction matters. Do not
silently use sequences starting at zero as if they had the same indexing.
Use Mathlib's rationals; the source fraction description has a nonzero denominator.

Keep original identifiers, stable page/line IDs for unnumbered items, and direct
PascalCase aliases. Record precise source spans, summaries, dependencies,
Mathlib references and source-review evidence. A result is verified only after
the Abbott build and declaration/alias axiom audit pass. The permitted compiler
axioms are `propext`, `Classical.choice` and `Quot.sound`.

Do not use proof placeholders, new axioms, `native_decide`, unsafe code,
implementation overrides or saved proof-search tactics. Record false or
ambiguous source statements in the issue register; do not silently strengthen
hypotheses, weaken conclusions or count a disputed statement as verified.

Work in book order. Maintain chapter entry points and cascading build scripts.
Scope implementation and checker changes to Abbott; preserve other authors,
the pinned Lean/Mathlib versions, and the empty root README. Source materials
remain outside Git. Keep coverage claims distinct from successful compilation.

Section 1.1: commensurability uses positive real lengths; the historical claim
that every pair of lengths is commensurable is not adopted. Field assertions
refer to the ordinary operations, using IsField for the rationals, integers and
ZMod 5. Positive naturals lack an additive identity with their ordinary addition.
The source inclusion chain is expressed by cast ranges inside the reals. Decimal
approximation uses an explicit floor-truncation error bound; the higher-root
examples use real powers of positive bases. Rhetorical questions announcing later
topics are not counted as already asserted or proved results.

Section 1.2: Example 1.2.1 uses subsets of the rationals so the casts of positive
naturals and the rational square-condition set can be intersected. Example 1.2.2
uses upper intervals in the positive naturals. Functions between source sets
are Lean functions between subtype types, with Mathlib ranges and indicators.
Dirichlet's function is the indicator of the rational cast range. Absolute value
and real distance reuse Mathlib. The discussion of contradiction, contrapositive
proofs and equivalence is expressed directly in Prop, without syntax or proof
objects. Example 1.2.7 uses PNat.recOn, preserving the initial index 1.

Exercises 1.2.1-1.2.13: false proposed assertions are answered with explicit
counterexamples, not asserted as theorems. The finite nested-set result uses
Mathlib's compactness theorem for finite closed subsets of the reals. The
infinite partition is given by fibers of a positive-natural pairing equivalence.
The integer bijection composes standard Mathlib equivalences; its actual maps
are available through that equivalence. Images and preimages use Set.image and
Set.preimage. Negations are proved equivalent to formulas with reversed
quantifiers and inequalities. The recursive sequence starts at one. Finite
unions/intersections are indexed by positive naturals bounded by n; infinite
De Morgan is proved separately, and positive-natural tails demonstrate that
nonempty finite intersections do not imply a nonempty infinite intersection.

Section 1.3: the source axiom of completeness is proved for Mathlib reals using
isLUB_csSup; no additional axiom is declared. Rational inclusion is an injective
cast preserving arithmetic and order. Upper/lower bounds and least/greatest
bounds are upperBounds, lowerBounds, IsLUB and IsGLB. Supremum notation
uses sSup only with nonempty and bounded-above hypotheses when identifying
it with the source least-upper-bound predicate.

Example 1.3.3 uses Set.range over positive naturals for the reciprocal set.
Both order predicates (IsLUB and IsGLB) and the sSup/sInf equalities are
proved. Although the book defers the proof that the infimum is zero, this
checkpoint proves it using the existing PositiveReciprocalSmall lemma and
records that dependency explicitly. No new axiom or placeholder is used.

Definition 1.3.4 uses IsGreatest and IsLeast, preserving the requirement that
an extremum belongs to the set. Example 1.3.5 uses the real intervals Ioo 0 2
and Icc 0 2. The least-upper-bound predicates and supremum equalities are
proved for both intervals, and the open interval gives an explicit nonempty
bounded set with no maximum.

Remaining section 1.3 and section 1.4: the rational square cut uses a rational
set and its cast image in the reals. Cut-property completeness is derived from
an explicit hypothesis, not assumed from the real instance in that direction.
Finite unions preserve positive indices. Infinite unions need an upper bound
for a real supremum; negative scaling needs boundedness below. Nonempty closed
intervals are explicit in the nested-interval theorem, including a bridge from
successive inclusions. Hyperreal.omega witnesses the prose assertion about an
ordered field with an infinite element. Root existence uses Mathlib real powers.

Section 1.5: AbbottCountable means Nonempty (PNat equivalence alpha); its
bridge is Countable alpha and Infinite alpha. The rational blocks use Mathlib's
canonical reduced numerator/denominator, including zero in block one. The
integer odd/even formula and the triangular diagonal array are proved explicitly.
The interval map is the source x/(x^2-1), with an algebraic inverse proof.
Exercise 1.5.7 uses canonical base-ten digits interleaved with separator zeros,
which prevents ambiguous trailing-nine expansions; the resulting map is proved
injective and not surjective. The half-open/open interval map shifts reciprocals
and fixes the complement. Bernstein layers use zero internally for source A1,
with an explicit positive-index union bridge. Algebraic means IsAlgebraic over
integers. The rational NIP counterexample uses rational slices of closed real
intervals around sqrt(2); real and rational intersections are distinguished.

Sections 1.6-1.7: Real.ofDigits and Real.digits implement the actual decimal
diagonal argument. Digits two and three have no alternative expansion; prove
this using strict bounds on every tail. Fin 3 and Fin 4 represent the finite
power-set examples; Bool represents the two-element set. Binary graph subsets
transport through a countable equivalence to give an uncountable antichain.
Cardinals use Mathlib Cardinal. The continuum hypothesis is only defined.
The informal CH-independence and incompleteness reports are recorded unproved
with missing metatheoretic hypotheses; they are not replaced by axioms. The
halting assertion uses Mathlib Nat.Partrec.Code and ComputablePred.

Sections 2.1â€“2.2: conditionally convergent series use limits of ordered partial
sums. The actual two-positive/one-negative permutation is proved, with
R(3n)=A(4n)+A(2n)/2 and convergence of every residue class. Geometric sums
use HasSum. Decimal approximations mean explicit rounding-error bounds.
The double array has row sums zero and column sums summing to minus two.
Sequences use positive-natural indices and Mathlib Tendsto, Metric.ball and
Filter eventual/frequent predicates. Epsilon-N definitions are equivalent
to these. Exercises requesting definition-based proofs use explicit thresholds.
The sparse square-indexed zeros give arbitrarily long runs of ones and
unbounded gaps between zeros. Verconvergence is equivalent to boundedness.

Section 2.3: boundedness is Mathlib Bornology.IsBounded of the sequence range,
with the positive absolute-value bound equivalence. Shuffled sequences have
explicit odd/even index identities. Cesaro means count exactly the first n
positive-indexed terms. Joint double limits use Tendsto on the product order,
proved equivalent to the bookâ€™s common-threshold definition. Joint and iterated
limits are distinguished, including the oscillatory counterexample with no
inner limits. Rational approximants are explicit chosen rational points in
shrinking intervals; their convergence supplies the irrational-limit example.

Section 2.4: monotonicity is Mathlib Monotone/Antitone with successor bridges.
The ordered-series definition is Tendsto of positive partial sums; equivalence
with HasSum/Summable is proved under nonnegativity. Condensation retains its
zero-based condensed index and positive original index. Recursive examples use
function iteration with initial-term and successor identities. Exercise 2.4.4
takes MCT explicitly as a premise and proves Archimedean/NIP consequences.
Newton iteration covers every nonnegative radicand, including zero separately.
AGM sequences preserve the source paired recurrence. Tail extrema converge to
Mathlib limsup/liminf. Infinite products use finite partial products; exponential
bounds prove equivalence to nonnegative series convergence. The strict harmonic
power bound is restricted to k>=2, with a global weak bound and divergence proof.

Section 2.5: subsequences use strictly increasing positive-natural index maps.
A bridge identifies subsequential limits with Mathlib MapClusterPt. The primary
Bolzanoâ€“Weierstrass theorem uses compact real intervals. The peak-term exercise
constructs a monotone subsequence directly and gives the alternate MCT proof.
Regrouping uses actual finite consecutive blocks with telescoping partial sums.
Exercise 2.5.4 constructs midpoint intervals with non-upper-bound left endpoints
and upper-bound right endpoints; its named NIP and geometric-decay assumptions
produce the least upper bound, without using a supremum existence theorem.

Section 2.6: use Mathlib CauchySeq and its epsilon equivalence. Sum and
product proofs use direct estimates, not the Cauchy convergence criterion.
Pseudo-Cauchy and quasi-increasing predicates retain the source quantifiers.
The Cauchy-subsequence construction bisects intervals containing infinitely
many terms and selects increasing indices; geometric decay is an explicit
assumption, and the Cauchy criterion is applied only after that construction.
Completeness equivalences in CompletenessRelationships concern Mathlib reals,
not relative derivability over an unspecified field theory. The non-Archimedean countermodels use Mathlib Hyperreal. A direct countable
saturation argument proves nested interval intersection and a positive lower
bound for every positive sequence. With the order uniformity, CauchySeq implies
eventual constancy and hence convergence. This is sequential Cauchy completeness,
as in the source, rather than an assertion about arbitrary Cauchy filters.

Sections 2.7–2.8: conditional convergence remains convergence of ordered partial
sums; it is never replaced by Mathlib Summable. Absolute convergence is proved
equivalent to Summable before using unconditional sum and permutation lemmas.
The geometric-series iff assumes a nonzero coefficient, with the zero exception
proved separately. Alternating-series exercises include Cauchy, nested-interval,
and monotone-even/odd arguments. Summation by parts yields Abel and Dirichlet.
Double sums use finite rectangles, explicit Nat/PNat bridges, and finite
antidiagonals; diagonal index k is the book's k+2. The rectangle Cauchy proof
bounds signed differences by absolute differences. Row-limit error bounds are
passed through finite sums. The epilogue's one-absolute-factor product theorem
uses Mathlib's cauchy_product estimate and ordered convergence of both factors.

Exercise 2.7.11 constructs positive antitone sequences as sums of finite constant
blocks with geometrically separated cutoffs. Each parity has divergent total
mass, while overlap estimates make the pointwise minimum summable.

Section 2.9: the Riemann rearrangement theorem enumerates the nonnegative and
negative supports and greedily merges them across the target. Cofinality of both
counts proves that every term is used exactly once; shrinking terms and crossing
estimates prove ordered convergence. Zero terms are included in the nonnegative
support. Cauchy-product counterexamples use explicit alternating root-reciprocal
and harmonic coefficients. Abel limits show that whenever both factors and
their Cauchy product converge in order, the product limit is the product of the
factor limits. Formal power series use Mathlib PowerSeries and its coefficient
convolution identity. No conditional series is treated as unconditionally
summable.

## Chapter 3

The middle-thirds construction uses Mathlib preCantorSet and cantorSet. Stage
n has a family of intervals indexed by Fin (2^n), with distinct left endpoints,
length (1/3)^n and endpoints in the limit set. The removed-length series and
zero Lebesgue measure are separate results. Dimension means the similarity
equation from Figure 3.3. The middle-fourth variant retains two copies scaled
by 3/8. Its length is computed by the limit of the total stage lengths.

Limit points use derivedSet and AccPt. Isolated points are the difference
between a set and its derived set. Sequences use natural indices with shifts
for positive indices. Countably infinite examples prove both countability and
infinitude. Sequential compactness is related to IsCompact and the finite
subcover criterion. Arbitrary intersections of compact sets require a nonempty
index type, since the empty intersection is the whole real line. Maxima in
Exercise 3.3.6 require nonempty sets. The bisection and supremum arguments
are proved separately, and the Cantor sum uses nested compact sets of witnesses.

Abbott's connectedness allows the empty set and corresponds to IsPreconnected.
SeparatedParts records disjointness from the other set's closure. A partition
theorem relates the book's total disconnection criterion to gaps between points.
For Exercise 3.4.9, the complement of the rational balls has an uncountable
closed part in [0,3] by a measure bound. It contains a nonempty perfect subset.
An explicit enumeration can isolate a prescribed irrational. Replacing repeated
rationals with unused distant ones makes that enumeration bijective while
preserving the isolated point.

FSigma is defined by IsGδ of the complement, with the countable closed union
equivalence proved. Complete metric spaces are assumed nonempty in the
second-category assertion. For the epilogue, Paths is the space of continuous
real-valued functions on [0,1] with the uniform metric. Differentiability at a
point means differentiability within [0,1] of an agreeing real function, so the
endpoints have one-sided derivatives. Differentiability implies a local slope
bound with integer constant n and radius 1/(n+1) for some n. Each such class
is closed by compact projection and has empty interior by a small sine
perturbation. Thus the nowhere differentiable paths form a dense residual set.

## Chapter 4

Functions on a subset of the real line use total real functions restricted
by sets. A functional limit at c uses `𝓝[A \ {c}] c` and continuity uses
`𝓝[A] c`. The book discusses punctured limits at accumulation points.
The filter equivalences also hold for empty punctured neighborhoods.
Sequential criteria can use eventual membership. Theorem P129L018 proves
the version with every term in the set by dropping a finite prefix.
Composition lemmas carry the domain condition through `MapsTo`.

Thomae's function uses the positive reduced denominator of a rational,
including denominator 1 at zero. For each finite denominator bound the
corresponding integer grids are avoided in a punctured neighborhood.
The real cube root is the inverse order isomorphism of cubing. The sharp
radius problems use `IsGreatest`. Lean's division is total, and the bounds
for the reciprocal floor are witnessed away from zero denominators.
Contractions and Lipschitz functions use nonnegative real constants.

The connected image theorem uses `IsPreconnected`, including empty sets.
The two completeness proofs use the supremum of the nonpositive sublevel
set and recursively bisected nested compact intervals. Reciprocal chords
require positive n. For distance 2/5 the counterexample is
`x + cos (5πx) / 2`.

Increasing and decreasing mean non-strict monotonicity. Jumps use the
two one-sided limits on the real line. The exceptional set for a fixed
oscillation threshold is closed. Thresholds 1/(n+1) recover the full
discontinuity set as a countable union of closed sets.

For Young's converse select a countable dense subset of each closed
piece and sum the indicators with weights 2^(-(n+1)). The complement
of their union is dense, and each piece has a positive lower bound on
its selected subset. For monotone functions the same summable weights
multiply indicators of open right rays. Repeated points permit finite
nonempty jump sets, and the identity handles the empty set.

## Chapter 5

`HasDerivWithinAt` and `OnInterval` express relative derivatives. At
endpoints the shifted quotient uses the nonzero increments that stay in
the domain. Uniqueness of a specified relative derivative uses
`UniqueDiffWithinAt`. On open neighborhoods the proofs use `HasDerivAt`.
The register includes both formulations of Exercises 5.2.6(a), 5.2.9(c)
and 5.3.8.

For Exercise 5.2.7(a), the exponent is 3/2 with Mathlib's real power
convention on negative arguments. The derivative is unbounded in absolute
value already on the positive side. Exercise 5.3.1(b) retains the
continuous derivative assumption from part (a). The L’Hôpital results use
punctured or one-sided filters. The example in 5.3.10 is evaluated away
from zero. The symmetric second difference in 5.3.12 only needs the
second derivative to exist at the center.

The tent function is the distance to the even integers. The series starts
at index zero and has maximum 4/3 on [0,2]. The proof of nowhere
differentiability uses second differences on aligned grids. Exercise
5.4.7(a) also gives the general bracketing secant lemma. For the two
variants in 5.4.8 the ternary grid still gives an obstruction, whereas
the faster decay gives summable slope bounds at nondyadic points.

For Hardy's cosine series, center the frequency index at n and divide
second differences at scale 1/bⁿ by aⁿ. Differentiability would force
these sums to tend to zero for each fixed translation. A polynomial in
symmetric translations preserves the central frequency and contracts
each other one. Summable bounds on both tails justify isolating that
frequency. Translations by zero and π/2 would then force both cosine
and sine to tend to zero.

The epilogue reuses the Chapter 3 residual-set result on [0,1]. Weighted
absolute values give a continuous strictly increasing function with
corners at every prescribed sequence element after adding the identity.
Lebesgue's theorem is expressed as almost-everywhere differentiability
for real volume. Integrating a step function gives the absolute value
example.

## Chapter 6

Pointwise convergence uses a separate filter limit at each point.
Uniform convergence and the uniform Cauchy condition use Mathlib's
uniform structures restricted to the stated domain. A series is tracked
by the sum over `Finset.range n`, so the partial sum with highest power
N has N + 1 terms. Series starting at one use a shift or a vanishing
zeroth term. Conditional convergence uses limits or the Cauchy property
of these ordered partial sums. `HasSum` and `Summable` over the naturals
are used for unconditional sums. This distinction matters at the
endpoints in Abel's theorem and for the alternating harmonic series.

Derivatives on closed intervals are relative to the interval. Taylor's
remainder formulas use the unordered segment between the center and
the argument. For smooth functions, uniqueness of derivatives on a
nondegenerate segment identifies the coefficients with ordinary
iterated derivatives. The proof handles a zero-length segment separately.
The function flat at the origin is Mathlib's expNegInvGlue applied to
x². A pair of polynomials describes each derivative, including at zero.
The binomial expansion supplies the inverse square root and square root
inside the radius. At the boundary the absolute values of the square
root coefficients telescope.

A polygonal function is described by finitely many consecutive affine
segments. The zero-segment case represents a singleton. Continuity is
proved from agreement at the joins. The direct approximation proof
uses uniform continuity to construct an interpolant, writes it as a
constant plus finitely many hinge functions and approximates each
hinge using the square-root series. The independent library proof uses
Mathlib's Weierstrass theorem. Graph questions are represented by
formulas, node equalities, extrema and error comparisons.

The epilogue's polynomial algebra and its family of polygonal functions
have different closure properties. The latter fails closure under
multiplication even for the identity function squared. The interpolation
remark also depends on the choice of grids. The grid example proves
persistence of a node for grids with 4(n + 1) equal subdivisions, without asserting the
divergence theorem for the full sequence of even degrees.

## Chapter 7

The partition, tagged sum and Darboux sum definitions are in
Chapter07/Partitions. A partition has a positive number
of strictly increasing cells. The tagged definition of HasRiemannIntegral
therefore uses a < b. The Darboux criterion and the arbitrarily small
upper-minus-lower sum criterion give Abbott’s equivalent formulations.
Chapter07/AlmostContinuity shows that integrability is almost everywhere
continuity of a bounded function, and identifies the resulting value
with Mathlib’s interval integral. The latter also handles reversed and
coincident endpoints. Lebesgue integrability alone does not imply
Riemann integrability, as the example of Dirichlet’s function shows.

The bounded-function convention applies to Exercise 7.3.5(b). For
Exercise 7.4.7, a sequence of shrinking closed intervals visits each
point of [0,1] infinitely often. The indexing uses pairs of natural
numbers with zero functions at unused indices. Bounded convergence
follows from dominated convergence. The power substitution proof
uses change of variables to show that positive integer powers pull
null sets back to null sets on [0,1].

Continuity and oscillation on a closed interval use relative
neighborhoods. The disjoint cover consists of finitely many connected
components of an open set, with length measured by volume. For
Exercise 7.6.13(b), continuity on the range suffices when the composition
is bounded. The reciprocal counterexample shows why this condition
matters when the range omits a limit point.

The construction in Exercises 7.6.15–17 uses a smooth oscillating
function on each gap from Chapter07/GapWaves. Stages activate
successive gaps in a listing. The square bound gives zero derivative at
Cantor points. For Abbott’s modified deletion lengths, the remaining
length tends to 2/3. The separate existence proof for a bounded
nonintegrable derivative uses a positive-measure Cantor set from the
same module.

In the epilogue, finite rational prefixes converge pointwise to
Dirichlet’s function and the Lebesgue integral of the limit is zero.
For the improper integral example, the primitive is x² cos(π/x²)
extended by zero. Sampling at 1/√(n+1) produces alternating values of
magnitude 1/(n+1). Absolute summability of integrals on the disjoint
intervals between these points would contradict harmonic divergence.
