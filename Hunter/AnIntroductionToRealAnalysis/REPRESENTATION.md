# Representation

The book import is `Hunter.AnIntroductionToRealAnalysis`. Declarations live in
the chapter namespace. Numbered IDs use the label and kind; `pNNN_lNN` is a
PDF page and extraction line. Each covered declaration has a direct PascalCase
alias. Helpers and bridges are not counted twice.

## Chapter 1

- `Bounds` uses `BddBelow` and `BddAbove` jointly, with `IsGLB` and `IsLUB`
  for optimality and `IsLeast` and `IsGreatest` for membership. Claims about
  `sInf` and `sSup` use the relevant existence hypotheses. The irrational cut
  lives in `ℚ`, with comparisons after casting to `ℝ`.
- `Sequences` uses `Filter.Tendsto` at `atTop`. A sequence indexed from one
  stores its first entry at Lean index zero; `counting i = i + 1` in `ℝ`.
  The strict cutoff in 1.9 applies to `m + 1` and `n + 1`. `reciprocal` begins
  at 1; `tailReciprocal` begins at 1/2.
- `Neighborhoods` bridges centered intervals to `𝓝`, `interior` and
  `frontier`. `RelativeOpen A B` uses an ambient trace; `relativeOpen_iff_subtype`
  connects this to the subtype topology when `B ⊆ A`. A relative neighborhood
  must itself lie in `A`, in addition to membership in `𝓝[A] x`. Open intervals
  in the decomposition are nonempty open order-connected sets, allowing rays
  and the whole line. The nonempty case reuses the repository draft
  `Bruckner.ElementaryRealAnalysis.Chapter04.theorem_4_15`.
- `ClosedSets` relates `IsSeqClosed` and `IsClosed`. `DerivedSets` uses
  `derivedSet` and `AccPt` for sets, distinguishing them from `MapClusterPt`
  for sequences, which permits repeated values. Isolation is membership
  outside the derived set. In 1.32 the endpoints satisfy `a < b`; 1.36 also
  addresses singleton intervals.
- `Compactness` relates `IsSeqCompact` and `IsCompact`. Covers use index
  families; a finite selection uses a `Finset` of indices. `Covers` defines
  `initialUnion U n` on indices 0 through `n` inclusive. The integer bands
  have centers `1` through `n + 1`; the dyadic index really starts at zero.
  `window_formula` identifies the window with the centered radius convention.
  The exact enlarged union distinguishes large radii from the coverage claim.

## Chapter 2

- `Limits` uses total representatives `f : ℝ → ℝ`, but the input filter
  `approach A c = 𝓝[A \ {c}] c` ignores values off the domain and at `c`
  (`p015_l14`). The standing assumption `c ∈ derivedSet A` is equivalent to
  this filter being nontrivial. The neighborhood test permits supersets of
  deleted intervals; exact deletion additionally excludes `c`.
- `approachesIn` requires every term to lie in the deleted domain. The bad
  sequence and the samples in `Counterexamples` use Chapter 1's indexing:
  `counting i = i + 1`. `sample θ` takes reciprocals of arguments spaced by
  `2π` starting at `θ + 2π`. The sign function is `Real.sign`.
- `Directions` restricts `𝓝[>] c`, `𝓝[<] c`, `atTop` and `atBot` by
  intersecting with `𝓟 A`. Definition 2.9 retains accumulation in `A` as
  stated; the side test itself is vacuous on an absent side. `side_neBot`
  gives the exact side-specific conditions, and `tails_neBot` gives the
  corresponding unboundedness conditions. `p018_l19` works for any target
  filter and any countably generated source filter with a domain restriction;
  for all-term one-sided samples use `𝓝 c` with `A ∩ Ioi c` or `A ∩ Iio c`.
  Reciprocal substitutions pull back the domain and preserve nontriviality.
- `InfiniteExamples` treats infinities as filters, never real values.
  `swings` expresses excursions beyond every upper and lower threshold in
  every filter neighborhood. The reciprocal and its product with the sine
  wave have different one-sided behavior.
- `Bounds` uses a nonnegative uniform bound on the specified set, with the
  image criterion also valid for the empty set. `Laws` gives direct error
  estimates for sums and products. A nonzero denominator limit makes zeros
  eventually absent; the quotient limit holds on its natural domain, whose
  deleted filter equals the original one. Order and squeeze require the
  comparisons only on the specified domain.

## Chapter 3

- `Continuity` keeps the original domain in `ContinuousWithinAt f A c`,
  even when testing only points of `B ⊆ A`. `ContinuousAtPointsOf f A B`
  records this distinction from restricting the function to `B`. For
  `a < b` the two endpoint tests on `[a,b]` use `𝓝[>] a` and `𝓝[<] b`.
  The convergent domain consists of zero and the Chapter 1 reciprocals.
- `Discontinuities` uses real (finite) side limits. The predicates are for
  points of the domain in its derived set. Side filters intersect the
  indicated half-line with the domain. A jump or essential discontinuity
  also requires failure of a deleted limit, avoiding spurious jumps from
  a vacuous side. Division at zero in Lean realizes the specified zero
  extensions of the reciprocal and the oscillating examples.
- `DenseExamples` uses `Irrational` and reduced `Rat.den`. For 3.14 the
  explicit zero case takes precedence, the denominator is positive, and
  a nonzero numerator can have either sign. `Operations` uses
  `Polynomial.eval` and pairs a quotient with its nonvanishing domain.
- `Uniform` uses `UniformContinuousOn`, with a single modulus for all
  ordered pairs in the set. The separation criterion quantifies over
  every index. `radii` describes all admissible local choices for one
  tolerance; `IsGLB` avoids treating `sInf ∅` as an actual lower endpoint.
- `OpenSets` uses `A ∩ f ⁻¹' V` and the Chapter 1 `RelativeOpen` predicate.
  `Compact` treats both sequences and finite subcovers, separating
  boundedness from attainment on nonempty domains. The ripple has
  maximum `4/π`; `trough` starts at index zero, not at one.
- `Intermediate` assumes `a ≤ b` for ordered closed segments and requires
  strict crossings for interior witnesses. `bisect` keeps the nonpositive
  endpoint on the left, allowing a root at either end. `IntervalImages`
  uses derivative tests for the cubic, and `Set.OrdConnected` for arbitrary
  intervals. Endpoint image equality alone does not imply monotonicity.
- `Monotone` uses `MonotoneOn` and `AntitoneOn` for the two weak directions,
  `StrictMonoOn` and `StrictAntiOn` for strict ones. Interior and inward
  side limits are ordinary one-sided filters where the domain is a
  neighborhood on that side. The countable exceptional set includes
  endpoints and tests continuity within the original domain.

## Chapter 4

- `Derivative` uses `HasDerivAt` on total real representatives, with
  `InteriorDerivativeDomain` restricting the ordinary derivative to interior
  points of the specified set. `p043_l32` explains why this is independent
  of extension. `Sides` uses `HasDerivWithinAt` on strict half-lines, including
  only the inward test at an endpoint. The base value still enters the slope.
- `Oscillation` constructs the signed real cube root by inverting the order
  isomorphism given by cubing. `ripple` is the quadratic damping of Chapter 2's
  `wave`; `tilt` adds the linear term in 4.33. `Approximation` measures interval
  images by diameter, without assuming that an image is an interval or that
  its extrema occur at the endpoints. `Orientation` separates these questions.
- `Rules` compares ordinary and relative derivatives on open intervals.
  Remainders are actual differences from the affine approximation, zero
  at zero. The linearized substitution in `p051_l58` compares normalized
  errors by subtraction, without assuming a nonzero leading coefficient.
  `Inverse` uses `LeftInvOn` on the source, with inverse domain the image.
  A local inverse satisfies the two inverse identities on neighborhoods.
- `Extrema` pairs `IsLocalExtrOn` or `IsExtrOn` with domain membership.
  Critical points must be interior; stationarity uses `HasDerivAt f 0`,
  not a zero obtained by totalizing `deriv`. `MeanValue` assumes `a < b`
  for a witness in `(a,b)`, continuity on `[a,b]`, and differentiability
  only on `(a,b)`. The rational counterexample uses derivatives over `ℚ`.
- `Taylor` counts orders by `HasOrders f n s`: each iterate with index
  strictly below `n` must be differentiable at every point of `s`. `jet`
  evaluates terms 0 through `n` inclusive; `p057_l35` identifies the
  sum with `taylorWithinEval` on `univ`. Differentiating in the center
  and applying Rolle uses only `n + 1` orders on the open interval.
  The witness lies in `uIoo c x` for distinct points; at coincidence
  choose `c` and the remainder is zero. `TaylorExamples` indexes positive
  logarithm powers by `k + 1`, with the factor `1/(k + 1)`.

## Chapter 5

- `Pointwise` and `Uniform` use total real representatives restricted to `A`.
  `PointwiseOn` permits an argument-dependent cutoff. `TendstoUniformlyOn`
  and `UniformCauchySeqOn` impose a common one. The strict positive-index
  tests compare `N` to `i + 1`, as in Chapter 1. Real thresholds suffice
  because `counting` tends to infinity. The logarithmic threshold requires
  positive radius; the zero-radius interval is handled separately.
- `Preservation` distinguishes a separate bound for each term from a shared
  bound. `Differentiation` uses `HasDerivAt` throughout the open interval.
  The secant argument does not require continuous derivatives. The separate
  FTC argument uses oriented interval integrals only on compact segments
  of continuity, where these represent the ordinary Riemann integrals.
- `Series` stores the first summand at index zero. `Prefix F n` includes
  exactly `n` terms. The optional empty prefix has no effect on either
  limit; source terms `m+1` through `n` use `Finset.Ico m n`. For powers
  starting at exponent zero the prefix through exponent `n` has length
  `n+1`. All series tests use ordered prefixes, including the majorant.
  `Absolute` computes the alternating limit from even prefixes and harmonic
  asymptotics, without assuming unconditional summability.
- `CosineSeries` distinguishes `tailWave` (first exponent one) from
  `fullWave` (first exponent zero). `Nowhere` compares symmetric second
  differences on a shrinking grid against the local linear bound required
  by differentiability. The omitted cosine mode is smooth. Formal derivatives
  of individual modes are not identified with the derivative of a sum.
- `Supremum` takes `iSup` in `ℝ≥0∞`, giving zero on an empty domain and
  infinity for unbounded functions. The uniform tests do not require bounded
  terms, limits or initial errors. `ContinuousSpace` uses `C(↥K, ℝ)` with
  `CompactSpace K`; `p075_l21` and `p075_l23` identify its finite real norm
  with the extended supremum. `definition_5_32` states the laws for an
  arbitrary real-valued candidate on a real vector space.

## Chapter 6

- `Ordered` and `UpperLimits` supply §6.7 before the results that use it.
  `Ordered u s` is convergence of the first `n` terms to `s`. In a sequence
  indexed from one, slot `i` stores term `i+1`; hence the tail after `m`
  through `n` is `Finset.Ico m n`. For the root test `a k` keeps its actual
  positive index `k` in the exponent, ignoring slot zero in the limit and
  using `a (i+1)` in the series. Signed upper limits use `EReal`; ratios,
  root rates and radii use `ℝ≥0∞`. No decision is made at test value one.
- `Radius` maps real coefficients to `FormalMultilinearSeries.ofScalars`.
  The radius also equals the supremum of the distances giving ordered
  convergence. `value` uses `tsum` for the absolutely convergent interior;
  its totalized value is not used to define convergence or conditional
  boundary sums. Subradii are finite nonnegative reals. The radius itself
  can be zero or infinite. `Boundary` uses a zero constant term to embed the
  two reciprocal series; their convergent endpoints use ordered limits.
- Example 6.12 (`p082_l41`, printed p. 78, PDF 82:41–61) compares
  three limits, not the individual terms. The absolute coefficient
  quotient tends to one, so its reciprocal does too. The original
  counterexample and correction remain separate pointwise results.
- `Factorials` uses zero insertion for missing powers. The sine summation
  marker on PDF 81 is malformed; the odd-degree pattern and initial linear
  term fix the starting index at zero. `Lacunary` uses the sign indexed by
  the dyadic exponent, not the degree. Its radial argument iterates square
  roots from 3/4 and compares the sum to a cubic with a controlled fourth
  order error, without assuming a general Tauberian theorem.
- `Represents a c R f` means ordered agreement throughout an open ball.
  It need not assert maximal radius; it implies `R ≤ radius a`. Derivative
  coefficients use index `n+1`, so an original prefix of length `n+1` has
  derivative prefix of length `n`. The result follows from uniform derivative
  convergence on interior subintervals, with no endpoint differentiation.
  For 6.17 the neighborhood of zero is retained even at nonzero center:
  the analytic identity principle transports equality to the center.
- `Exponential` uses absolute series products and binomial convolution.
  `Taylor` reuses Chapter 4's jets and separates fixed-degree local error
  from fixed-argument convergence. Real analyticity is compared with local
  ordered representations. `ZeroRadius` sums cosine modes of frequency
  `n²` and amplitude `2⁻ⁿ`: each derivative order has a summable bound, yet
  a single mode at each even order forces divergence away from zero.
- `Flat` uses `expNegInvGlue` with explicit polynomials for all derivatives.
  Its Taylor series has infinite radius but disagrees with the function
  arbitrarily close to zero. `Support` relates `HasCompactSupport` to a
  closed cutoff, constructs finite-order piecewise polynomials and a smooth
  bump, and distinguishes analytic uniqueness from smooth jet freedom.

## Chapter 7

- `Metrics` relates the corrected distance laws to `MetricSpace` without
  requiring an inhabited carrier. Subsets inherit the metric on subtypes.
  For `C(K, ℝ)` the domain can be any compact space. A positive strict
  tolerance works pointwise; attainment requires `Nonempty K`.
- `Radial` uses `spoke x y` for an actual real scalar multiple. This relation
  need not reverse at zero, but the two distance formulas agree there.
  The radial ball is the union of the portion on the center line and an
  origin ball with the center norm subtracted from its radius. A nonpositive
  remaining radius contributes the empty set.
- `Norms` reuses the real norm laws of 5.32. `V p n` is `PiLp` on `Fin n`
  with real coordinates, and `E n` is its Euclidean specialization. For
  metric and norm laws, `p : ℝ≥0∞` satisfies `1 ≤ p`; real powers use
  `p.toReal` only at finite exponents. At infinity use a supremum, with
  an attaining index only in positive dimension. The discrete distance
  obstruction assumes a nontrivial space.
- `Balls` compares coordinate regions on the same underlying tuples by
  pulling back along `coords`. The map `remeasure` changes the exponent
  without changing a coordinate. `Sets` distinguishes a bound with a center
  from `Bornology.IsBounded`: only the former requires an ambient point.
  `Metric.ediam` retains unbounded diameter and is zero on the empty set.
  The example separating closed bounded sets from compact ones uses the
  discrete metric on any infinite type.
- `Sequences` stores term one at index zero; positive strict cutoffs compare
  against `i + 1`. `IsSeqCompact` uses a strictly increasing subsequence
  and a limit in the set. `CompleteSpace` on a real normed space gives the
  Banach property. Uniform Cauchy convergence uses the whole compact domain.
- `Continuity` uses total representatives on `𝓝[≠] c`, where the value at
  `c` is immaterial and accumulation ensures a nontrivial filter. Continuity
  uses the full `𝓝 c`. Compact images and uniform continuity are stated for
  whole domains and for restrictions to compact subsets.
- `Minkowski` uses finite real tuples, with the sum over `Fin n`. The
  absolute dot-product bound includes zero vectors. Only the auxiliary
  normalization by the two lengths needs both vectors nonzero. Applying
  the coordinate inequality to consecutive differences gives the triangle
  inequality in `E n`.
