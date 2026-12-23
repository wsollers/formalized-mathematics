# Basic Analysis I: representation

The book root `Lebl/BasicAnalysis1.lean` directly imports each module.
Names in the manifest are relative to `Lebl.BasicAnalysis1.ChapterNN`.
Numbered items use their source labels; `pNNN_lNN` denotes an unnumbered
item by PDF page and extraction line. Each readable name is a direct
`abbrev`. A multi-part record can prove a conjunction; separate named
exercise parts have separate records. Helpers are not separate book items.

## Chapter 0

- **Numbers and indexing.** `ℕ+` is the book's ℕ. In arithmetic statements
  `ℕ` has an explicit positive bound or the claim also holds at zero. Range
  sums use position `i + 1`, except for the geometric sum beginning at
  exponent zero. `oneBased n` shifts `Fin n` onto the actual segment from
  one through `n`. `Equiv.pnatEquivNat` subtracts one from a positive index.
  The finite tables on pages 15–17 use zero-based indices in source order;
  the labels a through d on page 15 have indices zero through three.
- **Sets.** The source's ordinary subset sign allows equality (`⊆`); use `⊂`
  for proper inclusion. Types model whole universes, `Set α` subsets, `↥A`
  the elements of a subset, `Aᶜ` ambient complement and `A \ B` difference.
  Elements of `Set (Set α)` may themselves be sets. Indexed intersections
  are taken in the ambient type. The empty-index issue for Exercise 26 is
  recorded separately. Figures are represented by their membership data;
  Exercise 7(a) also includes a shaded text diagram.
- **Maps.** Functions are total on their stated domains. Definition 0.3.11
  gives the graph equivalence; a range need not be the codomain. The claim
  about formulas uses any countable syntax and interpretation. The Laplace
  example uses real parameters on the domain of integrability. The integral
  functional takes a continuous map on the closed unit interval and projects
  the integration variable into it; this introductory example does not
  identify general Darboux integrals with measure integrals. Real cube
  roots use a sign split, not a fractional power of negative inputs.
- **Relations and cardinality.** Positive denominators ensure that the
  cross-product relation is the kernel of rational evaluation. The quotient
  equivalence sends each pair to its fraction. `Cardinal.mk`, embeddings
  and equivalences model size, comparison and bijections. Cardinal
  comparisons use a common universe; comparisons to `#ℕ+` use small types.
  `Set A` is the powerset of a type, `𝒫 A` that of a subset. For finite sets
  use `Set.ncard` with finiteness established. The pairing enumeration
  uses increasing sums, then increasing first coordinates, as in Figure 4.
  For rationals, `FreshRank` retains only first occurrences in that order.
  The two copies of these ranks index positive and negative fractions,
  and `none` indexes zero.

## Chapter 1

- **Order and arithmetic.** Use `LinearOrder`, `Field` and
  `IsStrictOrderedRing` together. Closure is part of the types of the
  operations. `LeastUpperBoundProperty` requires a witness only for
  nonempty sets bounded above. Theorem 1.2.1 expresses uniqueness as an
  order-preserving field isomorphism fixing the rational embedding.
  Comparing areas means pulling back a strict order along an injective
  measurement, not asserting geographic facts. The three labels in the
  field-table problem are in `ZMod 3`; `Word` uses `Fin 26` from a to z.
  In the reordered naturals, completed naturals, two chains and countable
  lists, index zero stands for the book's first element.
- **Bounds.** `IsLUB` and `IsGLB` express actual bounds; real `sSup` and
  `sInf` are used with the needed existence hypotheses. Empty and unbounded
  cases use images in `EReal`. The three predicates in `p034_l06` mark
  the specified indeterminate forms rather than adopting Mathlib's total
  arithmetic at those inputs. A real supremum of a rational set takes the
  image under the rational cast. The Dedekind-cut construction uses that
  convention. Rational powers and the cut construction are related to
  Mathlib real powers by explicit equalities; the latter bridge uses
  continuity. Bounded functions have an absolute bound on their domain.
- **Intervals and size.** The nine shapes require distinct ordered finite
  endpoints when there are two; order-connected singletons and the empty
  set are not book intervals. `BijOn` expresses a bijection on a restricted
  domain. The dyadic rearrangement assigns internal boundaries to the
  block on their left. The nested-gap argument uses the least enumeration
  index in each gap, then takes the supremum of the left endpoints.
- **Positional fractions.** `d i : Fin b` is the book's digit in position
  `i + 1`. A prefix of length zero is allowed and equals zero, so adjoining
  it does not affect the supremum. `p045_l29` identifies the truncation
  supremum with `Real.ofDigits`. `residual d n` is the value of the shifted
  stream, not the unscaled error. `regular` excludes zero residuals:
  complementing the usual floor digits of `1 - x` implements the book's
  strict lower bound. `ordinary` excludes residuals of one. Thus a
  terminating interior value has two streams, while zero and one each have
  only one with fixed integer part zero. Finite decimals use a nonnegative
  numerator and natural exponent; `p048_l34` relates this to signed integer
  data. In a period witness `N` counts skipped digits, so repetition begins
  at position `N + 1`. The square code rescales both inputs to `[1/2,1]`
  before interleaving, so neither input needs a special zero convention.

## Chapter 2

- **Sequences.** `Sequence` is `ℕ → ℝ`. A positive position `n` has
  internal index `n - 1`; `idx i` is its real value `i + 1`. Thus `odds`
  and `evens` select internal indices `2*i` and `2*i+1` respectively.
  `Tail x k` drops exactly `k` terms. `Subsequence x y` uses a strictly
  increasing index map. `Monotone` and `Antitone` allow equality.
  `Lim x a` is `Tendsto x atTop (𝓝 a)`; Definitions 2.1.2 and 2.4.1
  give the explicit tail conditions for this and `CauchySeq`.
- **Extrema.** `upper` and `lower` take the supremum and infimum of the
  image of an inclusive tail. The real `high` and `low` results use
  bounded sequences. For unrestricted inputs, `eHigh` and `eLow` use
  `EReal` after coercion; `p080_l20` relates the two conventions. Escape
  to an infinity in the reals uses `atTop` or `atBot`, not a real limit.
- **Series.** `prefixSum x k` adds exactly the first `k` terms.
  `OrderedSum x a` is convergence of these prefixes to `a`, and
  `seriesConv` quantifies over `a`. `p087_l38` removes the empty prefix.
  `absolute` applies the ordered criterion to the magnitudes. For real
  series, `nonnegBridge` identifies nonnegative convergence with
  `Summable`, `absoluteBridge` identifies absolute convergence with
  `Summable`, and `unconditional` upgrades an ordered sum to `HasSum`
  only with an absolute convergence proof. `Conditional` retains the
  ordered limit without that upgrade. Rearrangements precompose with
  a permutation of indices. The `Walk` construction consumes terms of
  each sign in order, assigning zero to the nonnegative side.
- **Power series.** `Power u z` starts at exponent zero, with `z` the
  displacement from the center. `Convolution` starts at diagonal zero.
  The coefficient `rootRate` drops the constant term before taking
  positive-index roots. `Radius` specifies a nonnegative finite radius
  by strict interior and exterior tests, leaving both endpoints separate;
  `entire` means absolute convergence everywhere. Ratio tests require
  nonzero denominators on the relevant tail. At the center, evaluate
  directly instead of using the totalized value of `0 / 0`.
- **Other summation conventions.** Cesàro means average the nonempty
  prefixes, beginning with the first term. Double arrays use `ℕ × ℕ`
  with the positive-position shift on each coordinate. `IteratedSum`
  requires all inner ordered sums and then the outer ordered sum of
  their values. In the nonnegative case an infinite row and divergent
  outer partial sums are distinct possibilities.

## Chapter 3

- **Domains and accumulation.** An ambient `ℝ → ℝ` represents a map on
  `S : Set ℝ`; only values on the indicated domain matter. `MapsTo`,
  `EqOn`, `BijOn` and `InvOn` express restrictions on inputs and outputs.
  `Cluster S c` is `AccPt c (𝓟 S)` and does not require `c ∈ S`.
  `Limit S f c L` is the `Tendsto` predicate on `𝓝[S \ {c}] c`.
  Accumulation is a separate hypothesis so Exercise 3.1.15 can express
  vacuity when it fails. `SideLimit` includes accumulation on the chosen
  strict side, `S ∩ Iio c` or `S ∩ Ioi c`. Samples use Chapter 2's shift.
- **Continuity.** `ContinuousWithinAt f S c` includes the assigned value
  at a domain point. `AmbientOn f S A` tests points of `A` using neighbors
  from `S`, unlike `ContinuousOn f A`. In the oscillation examples,
  reciprocal sine at zero has the indicated zero extension when needed;
  punctured limits never use that value. Thomae's function uses the
  denominator of the reduced rational on the whole line, restricted to
  `(0,1)` for Example 3.2.12. Chord quotients require distinct
  endpoints; `ConvexOn` also handles the coincident case.
- **Extrema and uniform control.** `MinimumAt` and `MaximumAt` include
  membership. The initial bisection bracket has index zero; a midpoint
  with value zero becomes the right endpoint. A continuous extension
  agrees on the open interval and has the two finite limits as endpoint
  values. `SlopeBound` keeps the source's real witness; `slopeNN` relates
  nonnegative witnesses to `LipschitzOnWith`. A positive witness can be
  chosen before dividing by it.
- **Infinite limits.** `EndPoint` selects a finite center or one of the
  two infinities. `approach` punctures only a finite source; `TailTop S`
  and `TailBot S` intersect `atTop` and `atBot` respectively with `𝓟 S`.
  `active` means this source filter is nontrivial. `target` uses ordinary
  neighborhoods for finite values and the appropriate tail for escape.
  Composition requires compatibility at an intermediate point in the
  domain. The periodic change of variables uses the rationalized formula
  `x / (√(x² + 1) + 1)` so its value at zero is explicit.
- **Monotone maps.** Weak increase and decrease use `MonotoneOn` and
  `AntitoneOn`; strict directions use `StrictMonoOn` and `StrictAntiOn`.
  `supAlong` and `infAlong` separate finite bounds from infinite escape.
  Images that qualify as Chapter 1 intervals are nontrivial and order
  connected. Inverse continuity refers to the actual image, even with
  gaps. The staircase includes exponent zero through the floor cutoff;
  the first interior threshold has index two. The rational jump series
  uses summable nonnegative masses and a separate endpoint value at zero.

## Chapter 4

- **Relative derivatives.** `HasDerivWithinAt f d I c` records the slope
  together with its existence. `definition_4_1_1` identifies this with
  Chapter 3's punctured quotient limit. `DerivativesOn f F I` gives the
  derivative values at every member, including the inward derivative at
  a closed end. `InteriorD f F a b` uses `HasDerivAt` only on `(a,b)`.
  A `BookInterval` has no isolated points; `intervalCluster` supplies
  uniqueness when needed. `filledSlope` assigns the derivative at the
  center so a composite can return to that value. Ordinary quotients
  are used off the center.
- **Extrema and limits.** `IsLocalMinOn` and `IsLocalMaxOn` are relative
  to the stated set. A `CriticalPoint` may lack a derivative. Strict
  relative extrema use a deleted open interval about an interior point.
  `Between` is strict and symmetric in the two outer arguments. This
  keeps intermediate points off the center when transferring limits.
  The quarter-phase sequences start at the book's index one. The
  oscillating products at zero have value zero independently of any
  assigned value of the bounded factor there.
- **Higher orders.** `TimesDifferentiable n f I` requires existence of
  the first `n` relative derivatives, not continuity of the last one.
  `ContDiffOn ℝ n f I` expresses the continuous version. Order zero
  gives `f`; `taylorWithinEval` includes exponent zero through order
  `n`. `Remainder` is the function minus that polynomial. The Lagrange
  formula requires the extra derivative only in the interior. The
  smaller Peano error uses just the positive order in question.
  Exercise 4.3.4 uses exact polynomial degree, including nonzero
  constants at order zero. The unstated converse on page 174 is given
  one sufficient interpretation using compatible local polynomials;
  the pointwise approximation alone fails in Exercise 4.3.8.
- **Series.** Taylor coefficients are evaluated on the original
  domain. `TaylorSeriesTerm` is indexed from zero, and `p173_l35`
  relates prefixes to the finite polynomials. Convergence, divergence
  and local equality to the function use Chapter 2's ordered sums.
  The auxiliary tent and cosine series use summable bounds, allowing
  `tsum` for those constructions.
- **Inverses and powers.** `RegularInverse f F g I J` bundles the
  bijection, inverse identities, range restriction and continuous
  reciprocal derivative. The local theorem uses `J = f '' I`, not
  the whole codomain. Integer exponents below zero require a nonzero
  base; the zeroth power is constant. Root orders are positive.
  `root` denotes the nonnegative branch on nonnegative arguments;
  `PowerViaChosenRoot` takes integer powers of that branch on positive
  inputs. `signedRoot` uses negation on the negative half-line for odd
  orders. The derivative formulas exclude zeros of the forward slope.

- **Partitions.** `Part a b` concatenates adjacent closed cells with
  strictly increasing endpoints; `point` has no cells. `Part.realization`
  identifies the possible knot sets for `a < b` with finite subsets of
  `[a,b]` containing both endpoints. Refinement means knot inclusion.
  `Part.knotsDetermine` makes the lower and upper sums independent of
  parenthesization. A cell uses the infimum and supremum of the image
  of the **closed** interval, so a jump at a knot can affect both cells.
  `Grid` counts positive-width cells; right samples run from 1 through n.
- **Darboux and Riemann integrals.** `Bd` supplies actual two-sided
  bounds. `RI f a b` requires `a ≤ b`, boundedness and equality of the
  supremum of lower sums and infimum of upper sums. `Has f a b v` also
  specifies the value. `area` uses the negative of the forward value
  for reversed endpoints; on a singleton it is zero. On positive-length
  intervals only use it as an integral with integrability established.
  `MeshLimit` concerns bounded functions; `TaggedLimit` quantifies
  over all sufficiently fine partitions and independent cell tags, and
  forces boundedness. Exercises 5.1.12–13 relate both to `Has` at the
  same value. `p185_l60` compares that number with Mathlib's interval
  integral **when both exist**; `continuousBridge` discharges both
  conditions for continuous functions. Measure integrability alone is
  never a criterion for `RI`.
- **Primitives and powers.** Derivatives at finite endpoints are relative
  to the closed interval. `COne G g` includes a continuous derivative
  witness, without a monotonicity requirement on the substitution.
  Normalization and the reciprocal integral identify `Real.log` on
  positive inputs; `Real.exp` is its inverse. Real exponentiation uses
  positive bases, and changes of logarithm base exclude one. Power and
  logarithm series use ordered finite prefixes. At zero `expNegInvGlue`
  is the zero extension, not evaluation of the quotient there.
- **Improper integrals.** `AtLeft`, `AtRight`, `HasHead` and `HasTail`
  combine proper integrability on every truncation with a one-sided
  or infinite limit. `Iterated` includes the local proper integrals;
  `Whole` uses independent limits, not a symmetric exhaustion. Infinite
  positive divergence is `Tendsto … atTop atTop`, not a finite value.
  `SampleSum f k` starts at k, including negative integer starting
  indices. `PrincipalValue` deletes equal distances at an interior
  point. Eventual proper integrability of the pieces implies it for
  every deletion fitting the interval (`p225_l46`). The convolution
  notation puts the compact kernel first, while the auxiliary `conv`
  takes the unrestricted function first.

## Chapter 5

- The page 203 obstruction uses Lebl's normalized error function and its
  derivative. In `GaussianObstruction`, `errorFunction_not_rational_gaussian`
  allows an arbitrary additive constant and any ratio of real polynomials
  defined throughout the chosen open interval. The algebraic step
  `noRationalLinearSolution` works over any characteristic-zero field and
  cancels common factors before comparing degrees. These are supporting
  lemmas for an open source claim.

## Chapter 6

- `noRationalFresnelPrimitive` treats positive integer frequencies from
  Example 6.2.5. The identity is stated after clearing a common nonzero
  polynomial denominator. The proof pairs the two real polynomial
  coefficients into a complex numerator and applies the characteristic-zero
  obstruction from Chapter 5. The proof leaves arbitrary elementary
  expressions outside its scope.

- **Domains and limits.** `PW F f S` means convergence of the scalar
  sequence at each point of `S`; `UC F f S` uses `TendstoUniformlyOn`
  with one common tail. Values outside `S` are irrelevant. Uniqueness is
  `EqOn`, not equality of extensions. `JointLimit` has a single lower
  bound on both indices, while `CompactConvergence` tests every closed
  symmetric interval of positive integer radius. Positive indices use
  `idx n = n + 1`; coefficients and the Picard seed start at zero.
- **Bounds.** `Bound S f` is a real bound for the absolute values.
  `supN S f` inserts zero before taking the supremum, giving zero on the
  empty domain and the usual supremum on every nonempty bounded image.
  The norm criterion includes boundedness of the limit: a totalized
  supremum on an unbounded image is not a norm. Uniform convergence
  itself does not require bounded functions.
- **Interchange.** `RI`, `Has`, `area` and `Whole` retain Chapter 5's
  proper and improper conventions. The bounded pointwise result applies
  dominated convergence to measurable lower rectangles for absolute
  differences, not to an assumed identification of the two integrals.
  The L¹ quantity is an integral of absolute values, not a separation
  axiom for pointwise functions. `DerivativesOn` uses relative derivatives
  throughout, including at included endpoints. A bounded interval need
  not be closed; `OrdConnected` and an enclosing `Icc` suffice. Without
  continuity of the individual derivatives we prove differentiability of
  the limit, not continuous differentiability.
- **Series.** `poly u a n` sums the first `n` terms, so a polynomial
  through degree `n` uses `n+1`. `OrderedSum` records the value in the
  original order. The auxiliary `value` uses `tsum` only with absolute
  convergence in the interior. `inside` accepts any smaller working
  radius, including for an entire series; `Radius` and `entire` express
  exact finite and infinite radii separately. `dc` shifts coefficients
  down and `ic` shifts up with constant term zero. Uniformity is on
  closed subintervals strictly inside the radius, not at the boundary.
- **Initial values.** `Solves F I J c y f` packages the range constraint,
  initial value and relative derivative along the graph. The initial
  time belongs to the interval in each application. `UniqueIVP` compares
  solutions only on `I`. `PicardBox` stores the two common bounds, the
  available rectangle and a nonnegative vertical Lipschitz constant.
  `win c h` is the closed interval of radius `h` about `c`. The proof
  uses arbitrary centers and the book's explicit radius and contraction
  factor. The continuous-only result uses delayed approximations with
  a common slope bound and a uniformly convergent subsequence.
  `IntegralSolution` requires integrability along the graph between the
  initial time and each evaluation point, with orientation restored in
  the equation. It need not give a derivative at a jump of the law.

## Chapter 7

- **Metrics.** `MetricLaws d` states the four laws for a proposed real
  distance. `install` gives the corresponding `MetricSpace`; `laws`
  goes back. For two metrics on one carrier, `Opens`, `LimBy`, `CauchyBy`
  and `CompactBy` take the distance explicitly. A subspace is the subtype
  of a set with the induced metric. A relative open is a preimage under
  `Subtype.val`; its image in the ambient space is the corresponding
  intersection. Neighborhoods in the book are open and contain their
  centers. Both connected and disconnected sets must be nonempty.
- **Bounds and covers.** `CenterBound` includes an ambient center even
  when the subset is empty. `boundBridge` uses a nonempty ambient space
  to compare this with `Bornology.IsBounded`. Use `Metric.ediam` before
  establishing finiteness. The Hausdorff formulas use nonempty bounded
  sets; restricting to compact members gives separation. `Covered` uses
  indexed ambient opens and a finite subcover uses a `Finset` of indices.
  `NumberFor` tests full ambient balls. Closedness and boundedness
  characterize compactness in Euclidean space, not in arbitrary complete
  spaces; the complete-space criterion uses total boundedness.
- **Concrete models.** `E n` is `EuclideanSpace ℝ (Fin n)`; coordinate
  rows with the sum and maximum distances are separate models. Pairs
  use the maximum metric for product topology unless otherwise specified.
  The sphere angle uses radius vectors, distinguishing antipodes. For
  the shortest-route statement, a length bound majorizes all finite
  ordered sums of Euclidean chords on a continuous path. `ChordSum`
  allows repeated times and partial samples, which do not change the
  least bound. The upper bound uses a circular arc; the lower samples
  equally spaced angular levels and passes to the limit via `Real.sinc`.
- **Sequences and functions.** Sequence index `n : ℕ` represents position
  `n+1`, so `recip n = 1/(n+1)` and the strips in Example 7.4.8 begin
  at denominator three. Counting spaces use the same shift, an isometry
  onto the positive integers. Fixed-point iterations instead begin at
  the given zeroth seed. `SeqLim` is convergence at `atTop`. The chart
  for the extended reals takes the infinities to the two endpoints;
  its restriction to finite inputs misses both. `LimitAtCluster` uses
  a function on the subtype but an ambient center, which can be outside
  its domain. Evaluation at that center separately requires membership.
- **Operators.** `Segment a b` is the space of continuous real functions
  on the closed interval with uniform distance. `Jet` records the value
  and continuous relative derivative on a nondegenerate segment; the
  first projection is injective. `stretch` clamps real arguments to the
  segment. Integrals use Chapter 5's `area`; on open rectangles the
  bounded integrands receive zero endpoint values and the proof trims
  both ends before passing to a uniform limit. `Slope` permits a real
  bound as in the book; contraction estimates can enlarge a negative
  witness to zero. The Picard self-map acts on the closed subspace of
  paths with values in the allowed interval, using Chapter 6's radius,
  graph estimates and relative derivative convention.

See [SOURCE.md](SOURCE.md) for the edition and location convention.
