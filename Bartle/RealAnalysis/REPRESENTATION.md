# Introduction to Real Analysis: conventions

The [source map](SOURCE.md) defines page and line coordinates. Book items
use a chapter namespace such as `Bartle.RealAnalysis.Chapter01`, source labels
or stable `pNNN_lNN` anchors, and direct readable aliases. Manifest
dependencies name other book records, including those used through helpers.
An open record points to its obstruction's module; its declaration and alias
are null. The [issues](coverage/issues.json) link the corrected statements.

## Chapter 1

- Use `Set`, subtypes and products. Diagrams are specified by exact
  membership tests, regions, projections or enumeration order. A graph
  with one output over **each** input determines a unique ordinary map
  (`p017_l10`). `graphOn`, `BijOn`, `InvOn` and explicit domain conditions
  keep excluded points out of rational and square-root formulas. A preimage
  needs no inverse map; the inverse of an injection acts on its range.
- Positive numbers use `ℕ+`, `Ici 1`, `Ioi 0` or an explicit lower bound.
  In a zero-based enumeration, position `i` represents label `i+1`;
  `p028_l46` and `p030_l09` give the finite and infinite shifts.
  `Fin 0` supplies the empty enumeration. `p028_l60` connects enumeration
  length to `Set.ncard` **with** finiteness. `definition_1_3_6_b` identifies
  finite-or-denumerable with Mathlib countability, including the empty set.
- Ordinary sums over `Finset.range n` begin with the term at label one;
  the geometric sum instead uses exponents zero through `n`. Divisibility
  involving subtraction uses integers, avoiding truncated subtraction.
  The averaging sequence ignores index zero. Its bound uses strong induction
  on the positive indices. The power-set count uses finite insertion
  induction, splitting off subsets containing the new element.
- The lattice rank first compares coordinate sums and then first coordinates.
  Both coordinates and ranks are shifted down by one. The positive rational
  list allows repetitions; the proof of denumerability uses countability
  and an infinite subset. `Set α` is the power set of a carrier `α`;
  `𝒫 S` denotes the subsets of an ambient set `S`.

## Chapter 2

- Use `Bartle.RealAnalysis.Chapter02` and Mathlib's ordered fields. The
  field laws are properties of `ℝ`. Rational reals are in the cast range
  of `ℚ`; `Irrational` excludes that range. Powers use natural exponents,
  except for negative powers (`ℤ`) and positive roots (`ℝ`). The common
  reduced-fraction proof detects a prime occurring exactly once. The
  intermediate field in Exercise 2.1.9 has explicit rational coefficients.
- Distances use `Real.dist_eq`, neighborhoods use `Metric.ball`, and
  sketches give exact loci, including the axes, endpoints and branches.
  `IsLUB` and `IsGLB` specify bounds without arbitrary defaults. Sets whose
  extremal values are taken are nonempty and bounded on the relevant side.
  This includes the two constituents in Exercise 2.3.9; boundedness of
  the union alone needs neither nonemptiness condition. Function domains
  can be types (use the subtype for a specified set). Independent sums
  use `Set.image2`; common-input sums use `Set.range`.
- The Archimedean proof uses the supremum of the positive natural image.
  Square and cube root constructions use a strict cut with nonnegative
  inputs and explicit small reciprocal perturbations. The rational cut
  distinguishes its real supremum from a rational least upper bound.
- Finite endpoints use `Ioo`, `Ico`, `Ioc`, `Icc`; infinite directions
  use rays or `univ`, never a real endpoint. For interval families and
  digit streams index `i : ℕ` denotes position `i+1`. The exclusion
  construction starts at depth zero with `[0,1]` and retains an outer
  quarter missing the current listed point. The second proof uses the
  decimal diagonal and excludes ambiguous tails.
- Fractional digits have type `ℕ → Fin b`. Prefix length `n` counts
  exactly `n` digits, including the first; zero gives the whole unit
  interval. `p060_l69` identifies the nested closed-interval convention
  with `Real.ofDigits`. `numeral` reads an integer prefix. `block b a m`
  repeats `a` at width `m`, and `word b p k a m` prepends `p` at width
  `k`, retaining leading zeros. Thus binary `block 2 1 2` repeats `01`.
  `p061_l45` uses `k` for the number of **preceding** digits. Remainder
  zero is a state; the initial numerator is state number zero. Decimal
  rationality applies to the given expansion, not just a preferred one.
  The integer part is separate; a negative sign applies to the whole
  magnitude. Four-decimal accuracy means a uniform absolute truncation
  error at most half of `10⁻⁴`, not a guarantee of identical rounding.

## Chapter 3

- `definition_3_1_1` uses `ℕ+ → ℝ`. For calculations `SeqR` extends the
  labels to `ℕ` (`p065_l17`); zero is padding, not the first term. Bounds
  and recurrences use positive labels. `Lim` is `Filter.Tendsto` at
  `atTop` into a neighborhood. `definition_3_1_3` gives the positive
  epsilon cutoff; `p068_l87` covers the strict version. For 0.8ⁿ below
  0.01, 21 is sharp; both 25 and the conservative 400 suffice. A zero
  denominator is not a defined book quotient, even though Lean division
  is total. In quotient limits with nonzero limiting denominator, only the
  eventual values matter.
- Monotonicity is weak on `Ici 1`. `upper` and `lower` take suprema and
  infima of tail images, not of the prefix. A subsequence uses `StrictMono`
  on natural indices and agrees on positive labels. A positive selection
  can take label zero to zero. The nested-interval proof starts its
  auxiliary boxes at depth zero, selects index one and then uses least
  later hits. The signed-reciprocal example uses the initial interval
  [−1,1]. Prefer the left closed half when both recur. The odd labels
  alone work for convergence but not for this least-hit construction.
  The periodic sine bands use period counter `k` starting at zero:
  `bandIndex d k` is the least integer in band `k+1`, with displacement
  `d = 0` for the upper band and `d = π` for the lower one.
- `CauchySeq` is related to both common-cutoff conventions. A contraction
  constant `r` is explicit in `definition_3_5_7`; `p096_l23` quantifies
  over it. Heron iterates and the two cubic examples count the seed as
  term one. Decimal accuracy is stated with rational error bounds; the
  cubic calculation distinguishes an increment, an estimated limit error
  and the actual error. `Real.exp 1` is the limit of the Euler sequence.
  Its binomial terms are also written as products indexed from zero;
  the initial factor is one. Termwise comparison and the geometric
  majorant apply for positive sequence labels.
  The factorial-prefix and simultaneous polynomial approximation arguments
  address irrationality and transcendence separately.
- `atTop` and `atBot` in the codomain express the two directions of
  proper divergence. For series, `ps x n` sums labels 1 through `n`;
  `p101_l53 k` handles other starting labels including zero. `ordered`
  means existence of a finite limit of these partial sums. `sumsTo`
  specifies it. Neither demands absolute convergence. `orderedNonneg`
  gives the `Summable` bridge for nonnegative terms; alternating sums use
  the order of the terms. Zero deletion includes the finite remainder
  case. Logarithmic series are considered on tails where all logarithms
  in the denominator are defined and positive. Any earlier values from
  totalized operations are immaterial by Exercise 3.7.2. Condensation
  uses two finite block bounds, then the eventual version for log tails.

## Chapter 4

- `Accum A c` is `AccPt c (𝓟 A)`, not membership in the closure. `Has A c f L`
  is `Tendsto` along `approach A c = 𝓝[A \ {c}] c` into `𝓝 L`.
  `definition_4_1_1` and `definition_4_1_4` give the metric tests.
  Maps on sets have arbitrary extensions; neither changing the center
  value nor deleting the center changes this test. Without accumulation
  it holds vacuously (`p109_l47`), so a book limit requires accumulation.
  Exercises 4.1.6 and 4.1.16 prove the test even for a singleton interval;
  this does not attach a unique limit to an isolated point. `PathTo` uses
  Chapter 3's positive labels and excludes the center on every such label.
- The radius in 4.1.1(b) works for both the printed `1/10⁻³` and `10⁻³`.
  The hint to 4.1.8 also treats the endpoint zero. For 4.1.14(b) the
  center value alone does not disprove convergence: compare the two
  punctured traces. Local boundedness, unlike convergence, includes the
  center when defined. Finite families use `Fin n` with label `i+1`.
  For 4.2.2(a) use the quotient and square-root laws; (b,c) cancel on
  the punctured domain, and (d) uses the conjugate and the quotient and
  square-root laws. Quotients omit poles, including the remote positive
  root of the denominator in 4.2.1(b).
- Read the domain in 4.3.1 as `A : Set ℝ`, as required by the displayed
  intersections. `fromRight` and `fromLeft` restrict to the strict side
  **within** `A`, with separate accumulation hypotheses. Thus §§4.1–4.2
  apply on each side. Figures describe the branches, not values assigned
  at excluded points. `splitPole` rules out finite and both infinite
  limits. In 4.3.5(e,f) the radical covers `x+1`; (e) excludes zero and
  uses both sides in `x > −1`.
- `atTop` and `atBot` in the source represent the two tails; in the
  target they express signed infinite limits. A domain containing a ray
  suffices since each cutoff can be moved inside that ray. Definition
  4.3.13 retains the additional endpoint membership. In 4.3.16 the
  natural exponent and polynomial degree are positive; a constant
  polynomial does not diverge. The polynomial expansion indexes terms
  by ascending exponent before dividing by the leading power.

## Chapter 5

- The center belongs to the domain in Definition 5.1.1. The radius test
  uses `ContinuousWithinAt f A c`; the punctured Chapter 4 test agrees
  at value `f c`, even at isolated points. In Definition 5.1.5 the test
  points range over `B ⊆ A` but the germ still sees all of `A`. Positive
  sequence labels now permit visits to the center. For dense branches,
  compare their limits along rational and irrational paths. The popcorn
  construction uses the reduced positive denominator and excludes a
  finite set of small denominators locally, leaving a strict error margin.
- Arithmetic is pointwise. A quotient uses the subset on which its
  denominator is nonzero; totalized division outside it has no role.
  Composition keeps the image containment hypothesis. Absolute extrema
  include the maximizing or minimizing point's membership. Interval
  images use `OrdConnected`, including singletons; the open and closed
  interval exercises also treat rays. The equator example assumes a
  continuous temperature along a parametrization with equal endpoint
  values.
- Bisection starts with zero cuts; the book's midpoint label `n` uses
  `n−1` completed cuts. A hit becomes a stationary pair. The exponential
  table uses error bounds on the displayed residuals. For Exercises 5.3.7
  and 5.3.8 the residuals are strictly increasing on the numerical search
  segments; a sign bracket certifies each cut. The cosine search uses
  `[0,1]` inside `[0,π/2]`. The logarithmic search gives
  `[1.4765625,1.484375]`, not the bracket in the hint.
- `UniformContinuousOn` uses a single radius for all pairs. Bad paths use
  a fixed positive separation at every positive label. `Lip` uses a
  positive real bound; `p150_l51` bridges to `LipschitzOnWith`. Closure
  extension uses Cauchy images, not a choice of values at poles. A step
  function has a finite interval cover by constant pieces; `p153_l05`
  expresses this by a finite range and a finite union of intervals per
  fiber. Equal meshes sample at right endpoints, including the leftmost
  point in the first cell. Chords agree at shared endpoints. Bernstein
  polynomials use labels `0,…,n` for positive degree parameter `n`;
  the unit-interval sampling bridge gives uniform approximation and
  affine rescaling handles nondegenerate segments. Alternating signs at
  integers rule out a universal degree cap.
- A tagged partition is an ordered list of positive-length closed panels
  with tags in their panels, built by single panels and concatenation.
  `p157_l27` forgets tags to recover coverage and nonoverlap of interiors;
  `p157_l35` identifies interior cuts. Gauges need be positive only on
  the given interval. Fineness is containment in **closed** tag windows,
  not a bound on the mesh alone. Existence uses `a < b` as in the strict
  cut convention. In the supremum proof a selected prefix already ending
  at the supremum needs no extra panel. Exercise 5.5.8 starts with the
  initial interval at index zero. The four gauge proofs use finite tag
  bounds and propagation across panels, not the earlier conclusions.
- Increasing and decreasing here are weak (`MonotoneOn`, `AntitoneOn`);
  their strict forms carry `Strict`. One-sided traces are relative to
  the given interval. For the jump, an absent side contributes the point
  value. The one-sided result referenced near the jump definition is
  5.6.1. Finite sums bound jumps by total rise, including zero rise.
  Functional inverses live on the image; the comparison of horizontal
  intersections in 5.6.8 does not require unique preimages. Principal
  roots use nonnegative inputs; odd roots extend by reflection. Rational
  powers use positive denominators, with strictly positive bases for
  negative powers, including in Figure 5.6.8.

## Chapter 6

- `HasDerivWithinAt` represents the relative derivative. `p170_l39`
  identifies the punctured secant filter with Chapter 4's `Has`; the
  radius formulation uses an accumulation point. `p170_l52` restricts
  the derivative function to its actual domain. At an interior point the
  ambient derivative suffices. Inverse derivatives use the image as
  domain and retain one-sided tests at its ends.
- `oddRoot` is the signed odd root, not a general real power at a
  negative input. In Exercise 6.1.12 the corrected criterion works for
  any extension agreeing on positive inputs and bounded in magnitude
  by the absolute power. The positive side alone gives necessity.
- For the cosine series, `roughTerm` starts at index zero. Second
  differences at even multiples of `π/3^n` separate the resonant
  frequency from the lower frequencies. The resulting lower bound
  contradicts the local secant bound at every prospective derivative.
- `Relative` keeps endpoint derivatives; `Slopes` concerns open
  intervals. Local extrema include eligible domain endpoints. In
  Exercises 6.2.1(b), 2(b), 3(b,c) the statements classify the
  negative function: interchange maxima and minima and reverse the
  monotonicities. A pole is not part of either adjacent interval.
- `J n x` uses the integer-order first-kind representation given by
  the mean of `cos (n*t − x*sin t)` on `[0,π]`. Differentiating in
  `x` and integrating the phase derivative in `t` give the two
  weighted identities. This use of Mathlib's interval integral defines
  an auxiliary special function; it does not identify any of the book's
  integration notions with each other or with that integral.
- The quotient rules use eventual differentiability and eventual
  nonvanishing of the denominator derivative on a side, equivalently
  on some smaller open interval or tail. Both sides combine on the
  punctured neighborhood. Infinite targets are `atTop` or `atBot`;
  an infinite denominator needs no numerator limit. `AtZero`,
  `RightZero` and `Tail` distinguish deleted, right and positive-tail
  limits in the examples.
- A `Jet` lists the original function at zero order and successive
  derivatives. `p196_l03` relates adjacent orders on the given domain.
  `SmoothSegment` requires continuity through order `n` on the closed
  interval but only interior derivatives through order `n+1`. Taylor
  interpolation uses factorial coefficients, with zero error treated
  separately on the diagonal. Decimal approximations are error bounds,
  not identities with truncated decimals.
- `runNewton f D x 0` is the book's first seed. `K*δ < 1` also covers
  zero curvature without dividing by zero. The two long cubic paths use
  rational outward enclosures; each step checks a common derivative
  sign away from the poles and bounds both endpoint images. The starts
  `0` and `−2` reach the positive basin after 15 and 61 updates,
  respectively. The convergence argument then applies to the whole tail.

**Lean was not run and the proofs remain unverified.**

## Chapter 7

- A partition uses the existing strict `Chapter05.Chain` of closed
  panels. Tags may coincide at a common cut. `mesh` is the maximum
  width, `S` the signed sum, `HasR` its limit over **all** sufficiently
  fine taggings, and `R` existence. Ordinary interval assertions use
  `a < b`; orientation and the zero-length convention are separate.
  The normed-vector version specializes to the real one by `vectorReal`.
- In `Criterion`, the right-closed sampling cells avoid double counting.
  Comparing two taggings bounds the measure of each positive oscillation
  set. Conversely, boundedness and almost-everywhere interior continuity
  give convergence of shrinking sample functions by domination.
  `regular`, `regularHasR`, `ii`, `value` and `HasR.val` connect these
  sums to `J`, Mathlib's signed interval integral. Mere
  `IntervalIntegrable` is not taken to imply `R`.
- `Null` uses countably many open intervals with strictly positive
  lengths. `coverNull` relates this definition to zero volume by
  enlarging diameter covers with a geometric allowance. Endpoints and
  countably many cuts are negligible for that criterion, not discarded
  from the relative continuity and derivative hypotheses. The first
  fundamental theorem allows finitely many derivative exceptions.
  Substitution follows the image interval, including decreasing and
  constant paths; inverse differentiation requires nonzero slopes.
- The uniform nodes start at index zero. `trap` reorders the arguments
  of `trapezoidal_integral`; `midpointRule` uses half offsets. `simpson`
  uses `n/2` double cells with a positive even index. `Smooth` relates
  successive derivatives of a `Chapter06.Jet` on the closed segment and
  asks for continuity of its last entry. The error proofs compare
  nonnegative polynomial kernels, add their masses, then realize the
  weighted derivative by the intermediate value theorem. Convexity
  bounds also work at the singular endpoint of a circle. The index
  thresholds in 7.4.4 and 7.4.6 concern the given guarantees, not
  necessary conditions on the unknown errors.
- The eighth-place answers in 7.4.14–20 use absolute errors below
  `5·10⁻⁹`, with 18 evaluated exactly. `MomentBounds` eliminates
  successive integrals of `(1−x^p)^n f(x)` using a differentiated
  product; the remaining positive moment is bounded, not set to zero.
  Integer inequalities enclose the result. The sine radical first
  uses `2 arctan(x²)`. For the continuous extension `Real.sinc` and
  the cosine integral, Taylor bounds include the change from π to a
  rational endpoint where needed. The literal scaled example on PDF
  236 uses polynomial comparison independently of its derivative error.

**Lean was not run and the proofs remain unverified.**

## Chapter 8

- `Family` uses natural indices with zero as padding. Positive cutoffs
  and all termwise hypotheses start at one unless the formula starts
  later. `Pointwise` applies `Chapter03.Lim` at each point of the stated
  domain. `UniformLimit` is `TendstoUniformlyOn` at `atTop`; the two cutoff
  lemmas distinguish the order of the quantifiers. Moving points may
  depend on a strictly increasing subsequence.
- `SupNorm` is the supremum of the absolute image. Its estimates require
  `Chapter05.Bounded`, and the empty-domain value is zero. In contrast,
  `PairControl` bounds only differences on a common tail. This permits the
  derivative interchange argument on bounded intervals that are not closed:
  the anchor controls values and the mean value theorem controls secants.
  `Chapter06.Relative` includes one-sided derivatives at included endpoints.
- Riemann hypotheses use `Chapter07.R` and `HasR`. The integral estimates
  retain the tagged sums; bounded convergence requires integrability of
  the limit as well as the terms, and uses the Chapter 7 bridge. `Oriented`
  and `J` handle reversed and equal endpoints. At zero the continuous
  extension of the sine quotient is one; any finite changes at that endpoint
  preserve each integral. Dini's proof takes a maximum of finitely many
  tag indices for either monotone direction. Empty and singleton intervals
  do not require a partition.
- `ExpSection n` includes the term of degree `n`. Its first book section
  is `1+x`. Finite geometric comparisons precede passage to the limit.
  Standard functions are identified by their series and initial data,
  with uniqueness via Taylor estimates. The inverse in 8.3.8 is on the
  positive image, as in the two displayed compositions: `p255_l13` also
  rules out surjectivity onto the whole real line. Positive-base powers
  agree with the earlier root convention. Exercises 8.3.11–12 reuse the
  individual proofs of 8.3.11–12. In 8.3.9 the normalized displacement
  can be negative; the tangent inequality is proved for every real input
  before taking products, including the equality case.
- `EvenSection s n` and `OddSection s n` have `n` terms, starting with
  `1` and `x`. The sign `s = −1` gives the circular recurrences, `s = 1`
  the hyperbolic ones. `oscillator s f` requires differentiability and
  an actual derivative of `deriv f` equal to `s·f`. The two initial values
  determine a solution by the common jet estimate. Integrating alternating
  polynomial bounds controls the least positive zeros. The sine bisection
  follows midpoint signs; independent finite-section signs identify the
  selected dyadic cell after twelve steps.

**Lean was not run and the proofs remain unverified.**

## Chapter 9

- `ordered` and `sumsTo` still use Chapter 3's one-based partial sums.
  `terms x i = x (i+1)` indexes the same positions from zero. `Absolute`
  means ordered convergence of the magnitudes; `absolute_iff` and
  `absTerms` prove the two `Summable` bridges. No such bridge is used
  for conditionally convergent series. The first term of `logGap` is
  zero padding for the sum starting at two.
- Grouping uses strictly increasing cuts starting at zero. A subseries
  selects strictly increasing positions, a rearrangement permutes them.
  The crossing construction takes entries in order from two queues,
  putting zeros in the nonpositive queue. `p267_l39` separately deletes
  all zeros and proves divergence of both strict sign selections. For
  the iterated sum, position `(i,j)` represents book position `(i+1,j+1)`;
  a bijection with pairs retains multiplicities. `p275_l03` justifies
  inserting zeros in the digit-restricted reciprocal sums.
- `root`, `ratio` and `raabe` measure positive indices. Eventual tests
  ignore finite initial terms; estimates at a specific index retain
  the cutoff. `Improper f a s` requires proper Chapter 7 Riemann
  integrability on each forward truncation and convergence of its
  integral to `s`. The half-line integral bridge is for positive
  decreasing functions, not arbitrary conditionally integrable tails.
- Decrease is weak as in §3.3. Alternating remainders use closed
  brackets. The tests by partial summation keep the endpoint term;
  the growing sign blocks have unbounded prefixes but sublinear growth.
- `pref` feeds ordered partial sums to the Chapter 8 pointwise and
  uniform notions. `zeroFamily` shifts degree zero into the first term;
  `seriesLimit` sums degrees below the prefix length. Differentiation
  on closed intervals uses relative derivatives. Integration through
  zero uses `Oriented` and `J`, including reversed and equal limits.
- `growth` is the extended nonnegative root limsup. `rad` takes its
  reciprocal, exchanging zero and infinity. `p281_l15` recovers the
  bounded real definition, and `p281_l24` identifies the scalar
  multilinear radius. `inside` excludes boundary points, so the center
  at radius zero and all four unit-radius endpoint patterns are checked
  separately. A positive neighborhood is needed to recover coefficients.
- The Taylor remainder is indexed by the degree retained, so its
  Lagrange estimate uses the next derivative. Exercise 9.4.14 uses that
  estimate for nonnegative inputs; `p387_l49` supplies the negative
  argument needed for the inverse square root. The even sine moments
  provide the second factor of `halfProduct` in the elliptic integral.

**Lean was not run and the proofs remain unverified.**

## Chapter 10

- `HasG f a b L` tests the Chapter 7 tagged sum `S` against a positive
  Chapter 5 gauge. The panels of `Chain` have positive length and use
  closed windows. `Path` adds only the empty list when `a = b`;
  `strictG` recovers the nondegenerate criterion. `fineFilter` packages
  the same quantifiers. `G` asserts existence on ordered segments;
  `GO` orders the endpoints and `GI` supplies the oriented value.
  A default value outside the integrable class is not an existence proof.
  `ofR` identifies ordinary Riemann values on proper segments; no
  mesh requirement replaces tag-dependent fineness in the converse.
- For primitives, `Controls` pays local errors with increments of an
  increasing function. Small summable jumps handle countably many
  exceptional tags; the oscillation of prefix sums supplies controls
  for the converse calculus. Derivatives on a segment are relative,
  including at endpoints. Substitution counts exceptional **parameters**
  mapping into the outer exceptional set. The multiplier argument uses
  polynomial approximation of the primitive, not boundedness of its
  derivative. Lobe `n` corresponds to `k = n+1`, and `hits` counts
  closed-panel incidences rather than occurrences in the tag list.
- `improper` requires ordinary integrability of the two truncations
  and separate one-sided limits. Hake's criteria use gauge integrals
  on every proper truncation. In Figure 10.2.1, cell `n` is left closed
  and right open, of width `2^(-(n+1))`, with value zero at the final
  endpoint. `partials` sums the first `n` entries in order. In the
  alternating example it is the **negative** first entry that starts
  the series. Convergence is not replaced by unordered summability.
- `Leb` means `G` for both the function and its modulus. `p302_l35`
  relates this to Bochner integrability against `localVol` by a
  semicontinuous majorant argument in one direction and the derivative
  of an increasing primitive in the other. Theorem 10.2.6(a) is the
  common left side of the two equivalences with (b) and (c). `mass`
  and `gap` act on actual functions: zero distance need not imply
  equality. `gapRep` transfers distance to L¹ for completeness, and
  `telescoped` constructs a representative from a subsequence.
- Infinite endpoints have separate positive radii. `HasRay`, `HasLeft`
  and `HasLine` use finite tagged sums with reciprocal cutoffs and
  weak error bounds. `AtEnds` unifies their limits; `farEnds` is a
  product filter, never a symmetric principal value. A `Region` fixes
  finite endpoints and exhausts its domain by compact segments.
  `valueIff` and the four specialization results identify the criteria;
  `absoluteIff` extends the absolute-integrability bridge. Singular Abel
  and Chartier–Dirichlet multipliers are used on a positive tail, with
  a separate proof on the initial segment.
- Equi-integrability requires one gauge and common tail thresholds for
  all indices. Monotonicity has one direction throughout the domain.
  Almost-everywhere limits and bounds use restricted volume. Subtracting
  the lower gauge bound reduces two-sided domination to absolute
  domination of differences. Mean convergence needs absolute bounds.
  Sequence formulas defined at zero may include an initial index zero;
  `index n = n+1` is used for positive cutoffs and moving intervals.
  `dominatedFamily` tests only the positive indices, so a failure of
  domination cannot be caused by an added zeroth term.
  Singular quotients take the assigned value zero at a zero denominator;
  `Real.sinc` instead uses the continuous value one at zero.
- `BookMeas` uses a.e. limits of finite-interval step functions. The
  continuous approximation and completed-measure bridges are separate
  results. `forward` extends a primitive constantly past the right end
  by clipping its argument. `InSigma` includes containment in the fixed
  segment; `measureB` integrates the characteristic function by `GI`.
  Countable additivity passes through finite disjoint prefixes. The
  parameter theorem uses one null exception for the bounds over the
  full parameter segment, and relative derivatives at its endpoints.

**Lean was not run and the proofs remain unverified.**

## Chapter 11

- A real neighborhood is a member of `𝓝 x`, not necessarily open or
  symmetric. Interior, frontier, closure and the Chapter 4 punctured
  cluster test use the ambient real line. Nonempty, open, order-connected
  components include rays and the whole line. `parts` removes repetitions
  before testing uniqueness. Least rational labels count the components.
  The scan resumes mid-proof on PDF 328. The displayed inclusions and
  Exercises 19–22 determine the half-open cuts `Ioc a x` and `Ico x b`.
  Comparing sets of bounds retains infinite ends without using a numeric
  default for an unbounded infimum or supremum.
  Hint 11.1.3 gives a union step; the exercise itself proves the finite
  intersection result by induction.
- The level-zero Cantor approximant is the unit segment. Appending a
  ternary zero or two gives the retained grid cells; rescaling identifies
  their later stages with `preCantorSet`. Lengths use real volume, and
  Chapter 7 supplies the null-set bridge. Digit positions start at zero
  for the first fractional digit. Ambiguous endpoints use the unique
  representation without ones before halving digits for the binary map.
- Indexed covers allow repeated sets. A `Finset` selects indices, while
  arbitrary subcovers use range inclusion. `idx n = n+1` enumerates
  positive labels. The compactness test is equivalent to the finite
  subcover definition; the gauge comparison uses nondegenerate segments
  and Chapter 5 tagged partitions. Domain-restricted inverse images
  intersect the ambient preimage with the domain. `invFunOn` is tested
  only on the image of an injection.
- `MetricLaws` and `SemimetricLaws` keep the distance explicit and
  induce `MetricSpace` and `PseudoMetricSpace`. Positive sequences can
  be padded at zero, and all book tail tests require positive cutoffs.
  For pairs of reals the Euclidean metric comes from `WithLp 2`;
  coordinate maxima use the usual product distance. The closed unit
  balls in Exercise 8 are described by their boundary inequalities.
  The overprinted passage on PDF 344 is read only as the whole-space
  open-cover criterion, consistent with the hint to Exercise 11.
- `UnitCurve` is the continuous-map type on the closed unit segment.
  Clipping the argument extends a curve for the earlier real-domain
  predicates. `supDist` is the Chapter 8 supremum norm of a difference.
  `areaDist` carries a Chapter 7 ordinary Riemann witness. The ramps
  have the printed formulas for `n ≥ 3`; earlier terms only pad the
  sequence. To exclude a continuous area limit, fixed left and right
  plateaus force incompatible values at the midpoint. A discontinuous
  pointwise limit alone would not suffice.
- In contrast, `meanGap` uses Chapter 10's Lebesgue class and generalized
  integral on a nondegenerate segment. It acts on functions, not classes
  modulo null sets. Its zero pairs are exactly the almost-everywhere
  equal ones. `SeparationQuotient` describes identification for any
  pseudometric.

**Lean was not run and the proofs remain unverified.**

## Appendix A

- `Bartle.RealAnalysis.AppendixA` uses `Prop`, classical excluded
  middle, `Iff`, `Not`, `And`, inclusive `Or` and the ordinary binders
  `→`, `∀` and `∃`. Truth over assignments is expressed by quantifying
  over the context type. The empirical examples interpret supplied truth
  labels, an office entry or proper inclusion of regions; they do not
  establish historical or geographical facts. `p347_l11` establishes
  bivalence of the twin-prime assertion, not either alternative alone.
- The integer cancellation examples retain the two binder orders
  and both successive negations. The symmetric interval has strict
  endpoints and a strictly positive radius. A finite direct argument
  uses intermediate labels `1,…,n`; the auxiliary families in `p352_l33`
  use `Fin` because only a matching pair of indices matters.
- `theorem_a_1` through `theorem_a_6` follow the printed numbering.
  For all integers, shift the `Odd` witness to the form `2k−1`.
  Theorem 3 keeps both nonnegativity conditions and uses `a/2` in
  the contrapositive, unlike the proof of `theorem_2_1_9`. Theorem 4
  uses positive natural inputs with inclusive thresholds 20 and 10.
  Theorem 5 derives `1 ≤ 0` from a nonpositive reciprocal.
- The prime set lives in `ℕ`; every `Nat.Prime` exceeds one.
  `p354_l32_corrected` proves the positive-divisor criterion with
  that lower bound, separately from the signed reading. For Theorem 6,
  the finite-set assumption supplies an actual `Finset` of all primes.
  The product's successor exceeds each entry; a prime factor would
  divide both numbers, hence one. No factorial replaces this product.

**Lean was not run and the proofs remain unverified.**

## Appendix B

- `Bartle.RealAnalysis.AppendixB` uses the §1.3 shift `p028_l46`:
  index `i : Fin n` has label `i.val + 1`. The proof of B.1 starts at
  one. `Fin.castPred` removes an unused output; `Fin.succAbove` skips
  the unique occupant of the last hole, so earlier labels are unchanged.
  B.2 restricts an injection on `Ioi (0 : ℕ)` to the first `n+1` labels.
  The comparison in 1.3.2 uses separate positive lengths; §1.3 already
  records the result with zero included and the nonempty version.
- `layer k` and `triangle k` consist of positive pairs on diagonal `k`
  and through diagonal `k`, respectively. Diagonal one begins at `(1,1)`;
  `ψ(0) = 0` counts the empty prefix. The earlier `diagonalStart` is
  this same `ψ`. `p356_l16_sum` relates its natural count to the real
  sum in 1.2.4(a). `p356_l25` raises both zero-based coordinates and the
  rank by one. The `BijOn` statement restricts the formula to `lattice`.
  For `p ≥ 2`, choose the least `k` with `p ≤ ψ(k)`; equality places
  the point at the end of that diagonal, not the start of the next.
- In B.3, `Nat.nth` at index `k` supplies the value at positive label
  `k+1`. `p357_l34` proves it is the minimum after deleting the image of
  `Iio k`, including the empty deletion. Every member `p` occurs by
  label `p`. B.4 includes finite and empty subsets. In 1.3.9(a) the
  restricted map is bijective onto its **own** image. Part (b) is the
  contrapositive already given in `Chapter01.theorem_1_3_9_b`.

**Lean was not run and the proofs remain unverified.**

## Appendix C

- In `Bartle.RealAnalysis.AppendixC`, C.1(a) is `Chapter07.R` on
  `a < b`. A tagged `Chapter05.Chain` represents the underlying partition
  by its ordered endpoint pairs. C.1(b) quantifies over *both* arbitrary
  taggings of those pairs, not all partitions with the same mesh.
  C.1(c) uses extrema over **closed** panels and the strict bound `2ε`.
  The near-extreme tags need not attain either bound. The two step
  functions use open interiors and restore `f` at every cut. Their
  `HasR` witnesses come from rectangle sums and finite changes, not an
  appeal to the almost-everywhere criterion.
- `W f U` is the real diameter of the image. For bounded `f` on a
  containing domain the signed and absolute pair suprema coincide with
  the difference of bounds. On the empty subset these equalities use
  Mathlib's zero conventions, not a claim that an empty set has a real
  least upper bound. At a domain member, each positive-radius relative
  ball includes its center. `pointOsc` is the infimum over those radii;
  `p360_l60` identifies its nonnegative extended-real value with
  `oscillationWithin`. The limit in (4) is from the right.
- `exceptions` uses `ContinuousWithinAt` even at the two endpoints.
  `p361_l50` uses level `k = n+1` in the union, with a strict threshold
  `1/2^k`. Strictness in the `ε/4^k` budget leaves room for open intervals
  around the missed nodes. `Null` is the Chapter 7 countable open-cover
  test, not a new integration notion. The bound `M` in `Bnd` is positive
  even when the integrand is identically zero.
- For the converse choose radii using the two tag cases, then take
  `Fine` for **half** those radii. This keeps closed cells inside the
  original strict balls. The left-open, right-closed versions of the
  exceptional cells are used only to sum lengths without overlaps;
  all extrema and tags still use closed panels. The gauge produces
  partitions for C.1(c), not a generalized integral in place of `R`.

**Lean was not run and the proofs remain unverified.**

## Appendix D

- `Bartle.RealAnalysis.AppendixD` supplies the growing-panel arguments
  for the three error formulas in §7.4, independently of the fixed
  polynomial kernels. Use the same `Chapter07.Smooth` jets, `a < b`,
  positive `n` and `h = pitch a b n`. Derivatives are relative even at
  the endpoints. The primitive `J` is used with the ordinary Riemann
  bridge: continuity gives `R`, and changes of base retain orientation.
- For trapezoids and midpoints, `i` in `Finset.range n` represents
  label `k = i+1`. The trapezoid grows from `node a b n i` by `t ∈ [0,h]`.
  `p363_l18` specializes Mathlib's signed `trapezoidal_error`; `p363_l21`
  checks the formula. The midpoint window grows about `halfCenter`
  through radius `h/2`. Its sign is **integral minus rule**, opposite to
  the other two. The interior mean-value argument requires `t > 0`;
  `p364_l25_corrected` takes the center at zero.
- Simpson requires even `n`. For `0 ≤ k < n/2`, `oddCenter` is node
  `2k+1` of the fine grid. Its radius `h` reaches two successive nodes
  of the coarser grid (`p364_l49`). Thus the factor `h⁵/90` is counted
  `n/2` times, not `n` times.
- `integrateBand` uses §7.3 and the Riemann power integral at each
  positive radius; the initial data handle zero. `Band` allows any
  enclosing constants of either sign. `p363_l32` gives the attained
  extrema on the full segment for order two or four. After summation
  `Chapter07.realize` applies the closed-range form of Bolzano's theorem
  to the error divided by the positive factor, including equality at
  either extremum.

**Lean was not run and the proofs remain unverified.**

## Appendix E

- `Bartle.RealAnalysis.AppendixE` uses `Metric.infDist` to the range
  of the integer cast. `p366_l20_inf` identifies the real infimum and
  its nearest-integer witness. The two possible nearest integers at a
  half-integer give the same distance. A slope assertion compares
  **all pairs** on one closed cell, not derivatives at its corners.
  For Figure E.1 use local position `t ∈ [0,1]` in tooth `j` and divide
  both axes by `4^m`. The levels start at zero.
- `GoodStep` chooses a sign at each level for the given point. The
  parent of half-cell `k` has index `k / 4` by Euclidean division,
  also for negative indices. The signed quotients can depend on both
  level and step. There are `n+1` nonvanishing terms, and their sum
  has the parity of `n+1`. The tested limit is along `𝓝[≠] 0`.
- `majorized` applies 9.4.6 and 9.4.2 to both examples. `zeroFamily`
  shifts the functions and `pad` shifts the numerical bounds so the
  first term is never lost. Nonnegativity and the summable majorant
  justify the `tsum` values independently of the ordered uniform limits.
- The wave folds `t` to `2 · dist(t/2, ℤ)` and clips the affine ramp.
  Figure E.2 uses absolute offsets from every even integer. The outer
  thirds include the breakpoints. `coordinate r` uses exponents `2k+r`
  for `r = 0,1`. The series extend continuously to the line, but the
  curve is restricted to the closed unit segment. `p368_l31` gives the
  image in pairs and transports it to the §11.4 Euclidean `WithLp 2`
  plane.
- Interleave two §2.5 binary expansions, including the all-ones
  expansion for 1; uniqueness is unnecessary. Double each bit to get
  a ternary digit. `p330_l13` places the code in the Cantor set.
  `p368_l05` proves both the printed `φ(a₀) = a₀` and the needed
  `φ(t₀) = a₀`. `scaleDigits` splits off an even integer prefix;
  the remaining tail begins at index `n`, not `n+1`. In
  `p368_l06_corrected` the half-prefix belongs to Lean's `ℕ`, including
  zero, rather than the book's strictly positive labels.

**Lean was not run and the proofs remain unverified.**

## Selected hints

Line numbers below are on the indicated hint PDF page. Each exercise
number refers to its `exercise_…` record and any matching `hint_…`
record. Repeated conclusions are counted once.

| Section | PDF | Exercise → lines |
|---|---:|---|
| 1.1 | 371 | 1 → 30; 2 → 32–34; 5(a) → 36, 54; 5(b) → 37; 7 → 38; 9(a) → 40; 9(b) → 42; 13 → 44–46; 15 → 48; 19 → 50–52; 20(a) → 58–59 |
| 1.2 | 371 | 1 → 69; 2 → 70; 4 → 72; 6 → 74; 8 → 76; 13 → 78; 16 → 80; 18 → 82 |
| 1.3 | 372 | 1 → 10; 2(b) → 12–16; 3(a) → 18; 3(b) → 20–21; 7 → 23–24; 9 → 26–27; 10(a) → 29; 10(c) → 31; 11 → 33–35; 12 → 37 |
| 2.1 | 372 | 1(a,c) → 57–58; 2(a,c) → 60–61; 3(a–d) → 63–64; 6 → 66; 7 → 68–69; 10(a) → 71; 13 → 72; 15(a) → 74–75; 16(a–d) → 77–78; 19 → 80; 20(a) → 81; 21(a) → 83–85; 22(a) → 87; 24(a) → 89–90 |
| 2.1 | 373 | 25 → 9–10; 26 → 11–13 |
| 2.2 | 373 | 1(a,b) → 27–29; 3 → 31–33; 6 → 35; 7 → 36; 8 → 37; 10 → 39; 11 → 40; 12(a,c) → 41; 13(a) → 43–44; 16(a) → 46; 17 → 48–49 |
| 2.3 | 373 | 1 → 53–54; 3 → 55; 4 → 56; 6 → 57; 9 → 58–61; 11 → 62 |
| 2.4 | 373 | 1 → 64–66; 2 → 67; 4(a) → 68–70 |
| 2.4 | 374 | 4(a) continued → 12–13; 5 → 15–18; 7 → 20–21; 9(a,b) → 23; 11 → 25–29; 13 → 31; 14 → 33–35; 17 → 37–38 |
| 2.5 | 374 | 2 → 49; 4 → 50; 5 → 52–53; 8 → 55; 10 → 57–61; 12 → 63; 13 → 64; 16 → 65; 17 → 66 |
| 3.1 | 374 | 1(a,c) → 76; 3(a,c) → 77; 5(a,c) → 79–81; 6(a–d) → 83–84 |
| 3.1 | 375 | 9 → 3; 11 → 4; 13 → 5–6; 15 → 7 |
| 3.2 | 375 | 1(a,c) → 9; 3 → 10; 6 → 11; 8 → 12; 9 → 13; 11 → 14; 13 → 15; 15 → 16; 18 → 17; 20 → 18; 21 → 19; 22 → 20; 23 → 21 |
| 3.3 | 375 | 1 → 23; 2–4 → 24; 5 → 25; 7 → 26; 10 → 27; 11 → 28–29; 13 → 30; 14 → 31; 15 → 32; 16 → 33; 17 → 34 |
| 3.4 | 375 | 1 → 42; 3 → 43; 7 → 44 |
| 3.4 | 376 | 8 → 3; 12 → 5–6; 13 → 8; 14 → 10–13 |
| 3.5 | 376 | 1 → 17; 3(a,c) → 19–25; 5 → 33; 8 → 35–36; 10, 12 → 38; 13 → 40; 14 → 42 |
| 3.6 | 376 | 1 → 46; 3 → 49; 4(a,c) → 51; 8(a,c) → 53–54; 9(a) → 58–59 |
| 3.7 | 376 | 1 → 63; 3(a) → 64; 6(a,b) → 66–68; 7 → 70–71; 9 → 72; 11 → 73; 12 → 75–77; 14(a) → 79–80 |
| 3.7 | 377 | 15(a) → 3–4 |
| 4.1 | 377 | 1(a–c) → 8–9; 1(d) → 10; 2(a) → 11–12; 2(b) → 13; 5 → 14–15; 8 → 16–17; 9(a) → 18–19; 9(c) → 20; 10(a) → 21–22; 10(b) → 23–24; 11(a,c) → 25; 13(b) → 27; 14(a) → 29–30; 14(b) → 32–33; 16 → 35 |
| 4.2 | 123 | 12 → 26–28 (in the exercise) |
| 4.2 | 377 | 1(a–d) → 39; 2(a–d) → 40; 3 → 41; 4 → 43; 8 → 45; 11(a–d) → 46 |
| 4.3 | 377 | 2 → 50; 3 → 51; 5(a) → 53–56; 5(c) → 58; 5(e) → 59; 5(g,h) → 60 |
| 4.3 | 378 | 8 → 3; 9 → 5–6; 12 → 8–9; 13 → 11–12 |
| 5.1 | 378 | 4(a,b) → 15; 4(c,d) → 16; 7 → 18–19; 8 → 21; 10 → 22; 13 → 24–26 |
| 5.2 | 378 | 1(a,c) → 30; 2 → 31; 4 → 33; 7 → 35; 12 → 37–39; 13 → 43–44; 15 → 46–47 |
| 5.3 | 378 | 1 → 51–52; 3 → 54–55; 4 → 57–59; 5 → 61; 7 → 63; 8 → 65 |
| 5.3 | 379 | 9(a,b) → 14; 10 → 15; 11 → 17–18; 14 → 20; 15 → 22–24; 16 → 26–28; 17 → 30; 19 → 31 |
| 5.4 | 379 | 1 → 42; 3(a) → 47; 3(b) → 49; 6 → 51–52; 8 → 54–55; 11 → 57–58; 14 → 60–62 |
| 5.4 | 157 | 15 → 4–8 (in the exercise) |
| 5.5 | 379 | 1(a,b) → 70–71; 2(a,b) → 73; 3 → 75; 4(b) → 77; 6 → 78–79; 7 → 81–84; 9 → 90–91 |
| 5.6 | 380 | 1 → 16; 4 → 17; 6 → 19–20; 7 → 22–23; 8 → 25–26; 11 → 28; 14 → 30–32; 15 → 34 |
| 5.6 | 167–168 | 8 → 167:39; 13 → 168:13–14 (in the exercises) |
| 6.1 | 380 | 1(a) → 47; 1(c) → 49–52; 4 → 53; 5(a,b) → 55; 5(c,d) → 56; 6 → 58; 8(a,c) → 60–61; 10 → 63–65; 11(a,b) → 67; 11(c,d) → 68; 14 → 69; 16 → 71 |
| 6.1 | 179 | 17 → 88–89 (in the exercise) |
| 6.2 | 380 | 1(a,c) → 77–78; 2(a,c) → 80–81; 3(a,c) → 83–84; 6 → 86; 9 → 88–89 |
| 6.2 | 381 | 10 → 3–4; 14 → 5; 17 → 6; 20(a,b) → 7; 20(c) → 8 |
| 6.2 | 187 | 5 → 47–48; 7 → 52–53; 8 → 59–60 (in the exercises) |
| 6.3 | 381 | 1 → 10; 4 → 11; 6(a–d) → 12; 7(a–d) → 13; 8(a–d) → 14; 9(a–d) → 15; 10(a–d) → 16 |
| 6.3 | 194–195 | 1 → 194:65; 11 → 195:66 (in the exercises) |
| 6.4 | 381 | 1 → 20; 4 → 22–23; 5 → 24; 6 → 25; 11 → 26; 17 → 27; 19 → 28–29; 20, 21 → 30; 22, 23 → 31; 24 → 32 |
| 6.4 | 203 | 8 → 50; 10 → 58–60 (in the exercises) |
| 7.1 | 381 | 1(a–d) → 34; 2(a–d) → 35–36; 5(a) → 37–38; 10 → 39; 12 → 40–41; 13 → 42 |
| 7.1 | 382 | 15 → 11–13; 16(b) → 15; 16(c) → 17; 18 → 19–24 |
| 7.1 | 214 | 15 → 24–26 (in the exercise) |
| 7.2 | 382 | 2 → 36; 3 → 37–38; 5 → 40–41; 6 → 43; 8 → 45–46; 10 → 48; 12 → 50–52; 13 → 54; 16 → 56–59; 19(a) → 61–63; 21 → 65; 22 → 67–69 |
| 7.2 | 221–222 | 11 → 221:47–49; 22 → 222:9 (in the exercises) |
| 7.3 | 382 | 1 → 71–74; 2, 3 → 76; 4 → 78; 7 → 80–83 |
| 7.3 | 383 | 9(a–c) → 18; 10 → 19; 11(a,b) → 21; 13 → 22; 16(a–d) → 24, 26, 28, 30; 18(a–d) → 32, 34, 36, 37; 19 → 39–40; 20(b) → 41–42; 21(a–d) → 43, 45, 46, 48; 22 → 50 |
| 7.3 | 230 | 15 → 22–29; 17 → 53–61; 20(b) → 95–98 (in the exercises) |
| 7.4 | 383 | 1 → 65; 3 → 66; 4 → 68; 5 → 70; 6 → 72; 12 → 74–75; 13 → 77–78; 14, 15 → 80; 16, 17 → 81; 18, 19 → 82; 20 → 84 |
| 8.1 | 383 | 1 → 93; 3 → 94; 5 → 95; 7 → 97 |
| 8.1 | 384 | 9 → 13; 10 → 15; 11 → 17; 14 → 19; 15 → 21; 18 → 22; 20 → 24; 23 → 26–27 |
| 8.2 | 384 | 1 → 31; 4 → 35–38; 6 → 40; 7 → 42–43; 8 → 45; 10 → 47–48; 11 → 50; 13 → 52; 15 → 53; 20 → 55 |
| 8.3 | 258 | 9 → 23–32 (in the exercise) |
| 8.3 | 384 | 1 → 59–60; 2 → 62; 3 → 64–65; 5 → 67; 6 → 69; 7 → 70; 10 → 72–73; 11(c) → 75; 12(b) → 77; 15 → 79 |
| 8.3 | 385 | 17 → 5–6 |
| 8.4 | 263 | 5 → 51–52; 6 → 54–61 (in the exercises) |
| 8.4 | 385 | 1 → 12–13; 4 → 15–16; 5 → 18–20; 6 → 22–23; 7 → 25; 8 → 27–29; 9 → 30–31 |
| 9.1 | 385 | 1 → 35–39; 3 → 43–44; 5 → 45; 6 → 46; 9 → 47–48; 11 → 49; 13(a,b) → 50–52; 14 → 53–57 |
| 9.2 | 274–275 | 15 → 274:72–76; 19 → 275:22–24; 20 → 275:28–29 (in the exercises) |
| 9.2 | 385 | 1(a,c) → 59; 2(a,c) → 60–61; 3(a) → 62 |
| 9.2 | 386 | 3(c,e) → 12–15; 4 → 17–22; 6 → 24; 7 → 25; 9 → 26; 12 → 28–33; 13 → 35–39, 43; 14 → 41; 16 → 45–47; 18 → 49–50 |
| 9.3 | 276 | 2 → 25–28 (note after 9.3.2) |
| 9.3 | 386 | 1 → 60–61; 2 → 63–64; 5 → 66–67; 7 → 69–70; 8 → 72; 11 → 74–75; 15(a,b,d) → 76–80 |
| 9.4 | 386 | 1(a) → 84 |
| 9.4 | 387 | 1(c,d) → 15–19; 4 → 21–23; 5 → 25–27; 6 → 29–30; 8 → 32; 10 → 34; 12 → 36; 13 → 40, 45; 16 → 42–43; 19 → 47; 20 → 49–51 |
| 10.1 | 387 | 1(a,b) → 58–59; 2(b) → 61; 3(a–c) → 63–70; 4 → 72–74; 5(a,b) → 76–77, 85–86; 7(a–f) → 78–80, 92–97; 8 → 99–100 |
| 10.1 | 388 | 9 → 3; 10 → 5–6; 12 → 8; 13 → 9; 15 → 11–12; 16 → 14–15; 17(a–d) → 17–24, 39; 19(a–c) → 25–28; 20 → 30–33; 21 → 35–38; 22 → 41–44; 23–24 → 46–53 |
| 10.2 | 388 | 2(a,b) → 56–58; 3 → 60; 5 → 62–64; 6(a,c) → 66–68; 7(a–f) → 69 |
| 10.2 | 389 | 10 → 15–16; 11(a,b) → 18–21; 13 → 23–27; 16 → 29–32; 18–20 → 34–36 |
| 10.3 | 389 | 1 → 53–55; 3 → 57–61; 5 → 63–69; 6 → 71–73; 8 → 75; 9(a,b) → 77–80; 12(a,b) → 82–84; 13(a,b) → 86–87; 15 → 89; 16(a–f) → 91–92; 17(a,c) → 94–96; 18(a,c) → 98–102 |
| 10.3 | 390 | 19 → 3; 20(a,c) → 5–8 |
| 10.4 | 390 | 1(a,c) → 12–13; 2(a,c) → 15–17; 3(a,c,e) → 19–22; 4(a,b) → 24–27; 6 → 29–32; 7 → 34–35; 10(a–d) → 37–48; 12 → 52–54; 13(a) → 56–59; 14(a–c) → 61–71 |
| 10.4 | 391 | 15(a,c–f) → 7–22; 16(a–d,f,g) → 26–39 |
| 11.1 | 391 | 1 → 61; 3 → 63–67; 5 → 69; 7 → 70; 10 → 72–73; 12 → 75–76; 13 → 78; 15 → 80–82; 19 → 84–85; 21 → 87–88; 23 → 90–91; 24 → 93 |
| 11.2 | 391 | 1 → 100; 3 → 101 |
| 11.2 | 392 | 5 → 9–10; 7 → 12; 10 → 14–17; 12 → 19–20; 15 → 22 |
| 11.3 | 392 | 1(a) → 30–31; 3 → 33; 4 → 34; 8 → 35; 9 → 37–40 |
| 11.4 | 392 | 1 → 50–52; 2 → 54–56; 3 → 58–60; 4 → 62–66; 6 → 68–70; 7 → 72–74; 10 → 76–82; 11 → 84–93 |

The repeated set in the last sentence of the hint to 1.1.2 adds only a
reflexive equality; `theorem_1_1_4_b` proves both intended inclusions.
Exercise 1.1.9(b) uses `example_1_1_8_a_preimage`. The interleaving in the
hint to 1.3.9 is `example_1_3_7_c`; the exercise also treats overlap.
