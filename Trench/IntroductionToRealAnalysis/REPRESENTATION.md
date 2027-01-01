# Introduction to Real Analysis: representation

The book root `Trench/IntroductionToRealAnalysis.lean` imports the individual
modules. Names in `coverage/manifest.json` are relative to
`Trench.IntroductionToRealAnalysis.ChapterNN`. Numbered items keep the source
labels, including exercise letters. Unnumbered IDs use the PDF page and
extraction line, e.g. `p016_l31`. PascalCase names are direct `abbrev`
aliases. Helper definitions and intermediate proof steps are not additional
source records. A conjunction can express several outputs of one part.

## Chapter 1

- **Fields and order.** Use Mathlib's fields and linear orders, with
  `IsStrictOrderedRing` for compatibility. The two-element field is `ZMod 2`.
  The properties of the reals and the Peano properties of their counting
  points are propositions about existing structures, not new assumptions.
  Rational and integer points of the line are ranges of the casts. The
  incomplete cut is considered both in `ℚ` and after embedding in `ℝ`.
- **Bounds.** Use `IsLUB` and `IsGLB` for order-theoretic bounds and
  `IsGreatest` and `IsLeast` for attained extrema. Real `sSup` and `sInf`
  describe endpoints on nonempty sets bounded on the relevant side.
  `UpperEndpoint` and `LowerEndpoint` return `EReal` and use the appropriate
  infinity when the bound is absent. Their total values on the empty set
  have no source interpretation. `IndeterminateForm` records excluded
  operations, not values inferred from Mathlib's total arithmetic.
  Pointwise `S + T` and `S - T` in §1.1 are distinct from `S \ T` in §1.3.
  The cut-to-completeness implication uses the boundary rule as a premise
  and constructs its partition from the upper bounds.
- **Indices.** Positive indices are constrained by `1 ≤ n` or represented by
  `i + 1` for `i : ℕ`. In particular `reciprocal i` has denominator `i + 1`.
  Index zero is retained for iterations starting there. Integer induction
  permits negative initial indices. Prime products use lists, so permutation
  retains multiplicities. The assignment problem uses `Fin n` in increasing
  order, with index zero for the first position.
- **Calculus and coefficients.** The moment in 1.2.18 uses an interval
  integral and the inductive evaluation of the complex beta integral,
  with real exponent greater than −1. The logarithmic primitives are
  differentiated locally on the positive half-line. Binomial coefficients
  use `Nat.choose` with a signed lower-index extension for the left edge;
  Mathlib's factorial identity inducts on the row using Pascal's recurrence.
  The sine identity is first proved without division.
- **Topology.** Ordinary inclusion allows equality. `𝓝 x` and `𝓝[≠] x`
  express neighborhoods and deleted neighborhoods; the radius tests relate
  them to real intervals. `derivedSet`, `frontier`, `closure`, `interior`,
  `isolated` and `Exterior` distinguish accumulation from membership.
  `profile` packages the five sets requested together in 1.3.11; `cuts`
  keeps the exterior separate from the complement of the interior.
  `DenseInside` uses ambient closure and includes the subset condition.
  An open cover is indexed, a subcover selects a `Finset` of indices, and
  the equivalence with closedness and boundedness is proved separately for
  the line and `EuclideanSpace ℝ (Fin n)`.

## Chapter 2

- **Domains and limits.** Real-valued expressions use total Lean functions
  with separate natural domains. Domain membership, not the total value of
  a quotient, logarithm or root, controls admissibility. `Approaches D f F G`
  requires `D ∈ F` as well as `Tendsto f F G`: a full deleted neighborhood,
  side or tail is needed, not just some points of the domain. Use `𝓝[≠]`,
  `𝓝[<]`, `𝓝[>]`, `atBot` and `atTop` for the five approaches. Escape as
  an output is distinct from existence of a finite trace. Extended
  arithmetic uses `EReal` with the indeterminate cases excluded.
- **Envelopes and continuity.** `Bounds` gives both eventual bounds when
  using real `Filter.liminf` and `Filter.limsup`. The half-closed tail
  retains the moving endpoint. A family of intervals in `definition_2_2_3`
  uses `ContinuousOn` on each member. Included ends therefore test the
  inward trace. Continuity across a join and the existence of two finite
  traces are different requirements. The compact interval, uniformity,
  monotonicity and inverse arguments reuse Lebl’s `BasicAnalysis1`
  results when the domains and hypotheses agree.
- **Derivatives.** `HasDerivAt` records a finite derivative; extended
  derivatives use limits of `slope` instead. `segmentSlopes` and
  `segmentSlopeTraces` separate the two inward endpoint conditions from
  ordinary interior derivatives and continuity. `p082_l40` recursively
  requires lower orders in a neighborhood and the final derivative at the
  point itself. This avoids equating a value of `iteratedDeriv` with proof
  that the derivative exists. For 2.3.5 the positive degree is `n+1` in
  `corner n`. Multiplicities are positive counts on a finite set of roots.
- **Derivative ratios and powers.** `Side` allows a one-sided finite
  approach or either infinite tail. The ratio rule also permits an escaping
  denominator without assuming numerator escape. Its proof compares
  secant ratios at distinct arguments. The exponent computations use real
  powers with positive bases near the limit. In 2.4.45 the derivative ratio
  has a finite limit; the vanishing and growing alternatives are separate.
- **Taylor expansions.** `shiftedPolynomial` evaluates in powers of the
  displacement; `Polynomial.degree` gives bottom to zero. `jet` divides
  the derivative by its factorial, whereas `Four` stores the value and
  four unscaled derivatives. Substitution truncates by projecting again
  with `taylorWithinEval`. The endpoint version uses a tower `F k` on
  `uIoo a b` with traces through order `n` at `a`, and continuity of `F 0`
  on `uIcc a b`. Strictly intermediate witnesses require `a ≠ b`.
  Interpolation uses `n+1` distinct nodes in a `Finset`; evaluation at a
  node does not involve division by the vanishing product.
- **Differences.** Iterate `fwdDiff h`, starting with the identity at order
  zero. Quantitative estimates take `h > 0`. A pointwise majorant suffices
  for the interior derivatives; the supremum formulation for a positive
  number of steps uses nonemptiness and boundedness. The sampled endpoint
  values in central differences require continuity through both ends.

## Chapter 3

- **Riemann integrals.** `Lebl.BasicAnalysis1.Chapter05.Part` represents
  a positive-width cell, a point, or adjacent subdivisions joined at a
  common knot. `Part.tag` is a relation on all possible numerical sums,
  not a choice of one privileged tagging. Tags may hit either endpoint.
  `width_lt` relates the maximum width to `Part.fine`. `TaggedLimit`
  quantifies over every sufficiently fine partition and every tagging.
  The bridge `exercise_5_1_13` in Lebl relates this to `Has`, which
  includes `RI` (boundedness and equal Darboux envelopes on an ordered
  interval) and the signed `area` value. Envelope arguments use ordinary
  real suprema and infima with bounds; no Lebesgue integral substitutes
  for the tagged criterion. Reflection, mean-value samples for monomials,
  geometric sums and central trigonometric differences work directly
  with samples.
- **Stieltjes integrals.** `rsTag` uses the same closed cells and mesh,
  but weights tags by signed integrator increments. `Plateau` carries
  endpoint continuity and constant values on the *open* cells; the value
  assigned at an interior knot cancels. `FiniteVariation` bounds sums of
  absolute increments over all subdivisions, and `TotalVariation` is
  their least upper bound when finite. Splitting cells at tags proves
  the dual-sum rule without requiring distinct interior tags. For 3.3.23,
  `linear_remainder` uses the endpoint version of the Taylor formula
  (2.5.5) at each tag so no extension past the endpoints is required.
- **Differentiation and substitution.** Primitives require continuity
  through both ends and derivatives in the interior; `DerivativesOn`
  includes relative derivatives at included endpoints. Ratios for means
  are used only at nonzero mass. For monotone substitutions the image
  endpoints are ordered by `min` and `max`. Both Darboux envelopes are
  transported before assuming integrability. Constant shifts reduce
  signed functions to the nonnegative case, and reflection handles
  decreasing maps. The unsigned Jacobian gives the value on the ordered
  image; the signed derivative gives the oriented integral.
- **Improper integrals.** `LocalOn` requires proper integrability on
  compact subintervals. Missing finite ends use `𝓝[>]` or `𝓝[<]`;
  unbounded ends use `atBot` or `atTop`. `Conv` records a finite limit
  of the primitive and is used with local hypotheses or explicit regular
  data. `RightEnd` packages the ordered terminal segments. `SplitLimit`
  requires independent left and right limits, unlike `PrincipalValue`.
  `EndsAt` expresses the same two-cutoff construction with ordered
  tails, including evaluation at closed ends. Substitution imposes
  regularity on the parameter domain, not the image. The power kernels
  use positive arguments. `ProperAfterFillingEnds` asks for one proper
  extension agreeing on the interior. `StrictlyImproperAtLeft` requires
  a finite cutoff limit and rules out such an extension. In 3.4.4 the
  exercise results give the full cutoff ranges; the answer comparisons
  separately identify the strictly improper ranges for (a), the corrected
  (b), and (d).
- **Convergence questions.** The `parts` field lists the common roman
  questions answered together for each integrand. On rays there is no
  finite proper interval (`p176_l11_unbounded`). In 3.4.12 a zero
  numerator is separated before comparing natural degrees. `Solves`
  carries both the function and its derivative; `BasisPair` retains
  positivity on the open ray, normalized Wronskian, ratio derivative
  and limiting ratio. The forcing terms and coefficient limits use
  independent endpoint estimates, not absolute convergence assumptions.
- **Oscillation and null sets.** Relative oscillation is an infimum of
  extended nonnegative diameters over windows that shrink within the
  domain, so endpoint continuity is one-sided; `oscillation_eq` identifies
  it with Mathlib's `oscillationWithin`. `NullByPrefixes` uses open covers
  with each finite prefix below budget; `prefix_iff` shows that this is
  Lebesgue measure zero. The discontinuity set is the union of superlevels
  at thresholds `1/(n+1)`. In one direction of the Riemann criterion,
  `exceptional_cost` charges each superlevel to the cells it meets. In the
  other, `smallGap` chains cells that lie in a small open cover of the
  discontinuities or have small oscillation. The criterion applies to
  bounded data on nontrivial intervals.

The `answer` and `hint` fields link exercises to the corresponding source
locations. Separate answer records cover independent claims and disputed
interpretations.
Open originals have no Lean declaration; `coverage/issues.json` links them
to witnesses and corrected statements. See `SOURCE.md` for attribution,
license and page conventions.

## Chapter 4

- **Indices and limits.** A sequence has type `ℕ → ℝ`. `p189_l04` shifts
  an integer origin to zero; `idx n` is the positive index `n+1`.
  Convergence and tail tests are invariant under dropping a finite
  prefix. A value at a pole before the regular tail is never used to
  determine the value of an ordered sum. `Lim` and `conv` are finite
  limits; `liftSeq`, `eHigh`, `eLow` and `ClusterValue` use `EReal`
  when escape or unbounded envelopes matter. A subsequence is given by
  a strictly increasing selector. For 4.1.22 the reciprocal limit is
  zero for either escaping denominator, not for a denominator tending
  to zero. Approach filters in 4.4.13 can be one-sided.
- **Series of numbers.** `Lebl.BasicAnalysis1.Chapter02.OrderedSum`
  takes the limit of `prefixSum` over `Finset.range n`, excluding index
  `n`. A tail starting at `m` and ending before `n` uses `Ico m n`.
  `p211_l03` permits extended limits. `absolute` asks for convergence
  of the absolute terms; `absoluteBridge` connects this to `Summable`
  over the reals. Conditional series retain enumeration order through
  grouping, rearrangement and `Convolution`. The forward Raabe expression
  uses the next term divided by the current one, so the threshold is −1.
  Polynomial degrees in a rational weight are compared only after the
  zero-polynomial cases have been separated.
- **Function sequences and series.** `PW` and `UC` distinguish pointwise
  and uniform convergence on a specified set. `p246_l35` is the supremum
  of extended norms, so unbounded functions can have infinite magnitude.
  `FunctionPartialSum`, `PointwiseSeriesOn` and `UniformSeriesOn` are
  defined in `Chapter04/FunctionSums.lean`. `strongAbs` means uniform convergence of the
  series of absolute values, not summability of the individual suprema.
  `p265_l102` separates it from uniform convergence plus absolute
  convergence at every point. The direct integral estimates in 4.4.15–16
  do not use the bounded convergence theorem.
- **Power series.** `Power u z` uses displacement `z = x−a`; a radius
  belongs to the coefficient sequence, not the numerical center.
  `inside` gives absolute convergence strictly within a radius; `Radius`
  also records divergence outside. Neither settles the endpoints.
  `entire` handles infinite radius. Abel limits use the inward filter
  and an ordered sum at the relevant endpoint. `row` retains zero
  coefficients as well as nonzero ones. The product and division
  calculations use `Convolution` and `LongDivision` with local function
  representations, and `sinc` removes the origin singularity in 4.5.27.
  The two geometric sequences in 4.5.28 use complex coefficients; the
  recovered real sum is still an ordered limit.

## Chapter 5

- **Geometry.** `E n` is `EuclideanSpace ℝ (Fin n)`, with coordinate zero
  for the first entry. Real inner products, `dist` and `‖·‖` use the
  Euclidean metric. `line` uses all real parameters; `segment` includes
  both endpoints. `Metric.ediam` allows infinite diameter. The book
  defines diameter and point-to-set distance only for nonempty sets.
  Thus 5.1.19(d) has a nonnegative coordinate bound; `p310_l98` handles
  the empty case separately. In 5.1.25 use the infimum of the pairwise
  distance values `p311_l43`. The punctured ball and the unbounded
  hyperbola isolate the failures of closedness and boundedness.
- **Topology and sequences.** Connectedness is `IsPreconnected`, including
  the empty set. A region contains an open connected core and lies in
  its closure. A polygonal path is a finite chain of segments, not just
  a continuous path. Sequence limits use `atTop`; indices in shrinking
  tolerances are shifted by one. Exercise 5.1.22 uses coordinate
  subsequence selection on nested closed sets with the first bounded.
  Exercise 5.1.23 uses closedness and boundedness directly on decreasing
  uncovered remainders, without passing through `IsCompact` or invoking
  the finite subcover theorem.
- **Limits.** `puncture D x` is `𝓝[D \ {x}] x`. The finite and infinite
  limits of §5.2 require a nontrivial approach. For continuity the point
  also belongs to the domain; `p319_l20` relates this convention to
  `ContinuousWithinAt`. Limits at infinity use the cobounded filter
  restricted to an unbounded domain. Real powers of absolute coordinates
  with exponent zero contribute one. In 5.2.3(c) the last symbol refers
  back to the earlier function; the separate corrected version tests
  the new function on a cubic path. The six 5.2.1 arguments give radius
  estimates on the original domains, using continuous extensions where
  appropriate.
- **Derivatives.** `definition_5_3_1` imposes unit length and a two-sided
  `HasLineDerivAt`; `p327_l15` gives the deleted scalar quotient. A
  partial is a line derivative on a coordinate axis. Existence is
  expressed by `HasPartial`, not by a value of `lineDeriv` alone.
  Total differentiability at a domain interior point uses the Fréchet
  derivative. `p333_l50` and `p335_l14` identify the coordinate and
  scalar-error descriptions. In 5.3.16 direct quadratic error estimates
  give the derivative. `Mixed f j i` differentiates first in `i`, then
  in `j`; lists of derivatives are in order of application. The
  rectangle and square arguments use different regularity hypotheses.
  Order independence uses the plane reduction and induction in 5.3.11,
  and differentiability of the previous layer in 5.3.22.
- **Compositions and Taylor order.** The two routes in 5.4.2 compare
  the differential obtained by composition with differentiation along
  lines after substitution. The integral in 5.4.7 is oriented Riemann
  area. `through k` asks for differentiability through order `k`,
  including the function. `leaves P k` inspects exactly layer `k`.
  `definition_5_4_7` contracts ordered partials with the displacement,
  starting at the function value; grouping by multiplicities uses
  `Nat.multinomial`. The chord formula retains orders zero through `k`
  and evaluates order `k+1` at an interior parameter. The Peano theorem
  uses source order `k+1` with differentiability only through `k` nearby
  and continuity of the next partials at the base. The sign test starts
  at order two. Homogeneous polynomials in the displacement have positive
  degree and a nonzero coefficient, whereas Euler scaling on an open
  domain uses real exponents and positive dilations staying in the domain.

## Chapter 6

- **Columns and matrices.** Retain Chapter 5's `E n = EuclideanSpace ℝ (Fin n)`.
  A printed index `i` corresponds to `i − 1` in `Fin n`. `Mat m n` has
  `m` rows and `n` columns. `act A` sends an input column in `E n` to one
  in `E m`. A scalar differential is a single row. `‖act A‖` is the
  Euclidean operator norm, not a default norm on an array. `p379_l27`
  gives its infimum description; the stretch extrema use the unit sphere
  in positive dimension. Cramer's rule replaces columns in place, and
  the inverse computations in 6.1.21 use the scaled adjugate. `IsUnit`
  is equivalent to a nonzero determinant over the reals.
- **Derivatives.** `D F x` lists component partials by output row and input
  column. `p392_l03` relates its action to the Fréchet derivative at a
  differentiable point. `J F x` is its signed determinant for square maps.
  `Approx` uses a deleted limit with reciprocal displacement length;
  `fit` records the base value, matrix and centered affine approximation.
  In 6.2.20 `checked` gives both the product of the two derivative
  matrices and the derivative after substitution. `p395_l32` requires
  a continuously differentiable extension to an open superset.
- **Inverses.** `Regular` on an open set includes injectivity and a
  nowhere-zero Jacobian. `p415_l05` uses a regular open enlargement of
  an arbitrary set. The inverse function theorem gives an open restriction
  around the chosen point, not global injectivity. `p419_l32` records the
  regular restriction, its exact image and the inverse there. Inverses
  are compared on this image, not on arbitrary values outside it. Positive
  radii and half-open turns select polar representatives; open wedges
  give differentiable charts. The latitude angle is measured from the
  horizontal plane in 6.2.14(b), unlike the colatitude in 6.2.20(a).
  Integer offsets and root signs are pointwise unless connectedness is
  given. The planar notion of analytic in 6.3.17 means the two
  Cauchy–Riemann equations with continuous differentiability.
- **Implicit graphs.** Use `E n × E m` for the parameter and unknown blocks,
  with product neighborhoods. `DX` and `DU` hold the other block fixed;
  `pack` permits a permutation before choosing the unknown columns.
  Theorem 6.4.1 keeps `DU` invertible on the whole local rectangle and
  characterizes every zero there by the graph. Its derivative is
  `−(DU)⁻¹ DX`, evaluated on the graph. `graphFit` records a local graph,
  its affine data and uniqueness nearby; `graphFit.unique` transfers the
  derivative to any continuous solution through that point. In 6.4.18–19
  the requested functions are these continuous local branches, not
  arbitrary discontinuous choices from the fibers. `H g x i j k`
  differentiates component `i` first in `j` and then in `k`.

## Chapter 7

- **Boxes and samples.** `Lebl.BasicAnalysis2.Chapter10.X ι` is a finite
  family of real coordinates. Its maximum metric measures the largest
  edge of a box, not Euclidean distance. `Grid` stores cuts and `Block`
  keeps both faces at each cut. Empty codes contribute zero. `Tags`
  chooses one point per nonempty cell independently; `Fine` tests every
  cell diameter against a strict bound. `Tagged` quantifies over every
  such grid and tagging. Theorem 7.1.11 connects this limit to the
  existing Darboux `Riemann` and `RInt` on positive-edge boxes. Exercise
  7.1.1 treats collapsed boxes separately, without assuming boundedness,
  as required before the convention on PDF 448 takes effect.
- **Content.** `Small` requires finite covers of arbitrarily small total
  box volume. The equivalent test is boundedness and measure zero of the
  **closure**, not just measure zero. `OnRegion` and `RegionInt` use
  zero extension to a containing box. `Jordan` tests the indicator,
  and `Content` is its integral. The measure integral is a calculation
  tool: `bridge` and `regionBridge` require the corresponding proper
  integrability facts. A lower-dimensional parametric image is represented
  by its exact compact parameter set and a smooth map there.
- **Iteration.** `twice` and `triple` list arguments from outer to inner.
  One-coordinate integrals use the proper `RI`, `Has` and `area` of
  Lebl, volume I, Chapter 5. `double` includes the joint integral as
  well as the two stages. Sum types group coordinate blocks. `PrefixData`
  requires each prefix integral for every fixed suffix; `Nested` records
  the successive integrals. `SectionData` similarly keeps the variable
  bounds at every level. An almost-everywhere section result does not
  replace an endpoint hypothesis. The sine quotient in 7.2.24 uses a
  continuous value at zero and a limit of bounded intervals at infinity.
- **Substitution.** `chart` records an open neighborhood, continuous
  differentiability, injectivity and nonzero determinant. In 7.3.15 only
  the interior needs this regularity. The map remains smooth on the
  enclosing bounded open set and the image and cube-image Jordan
  hypotheses are explicit. `substituteInterior` discards the null boundary
  and its image, so an angular seam or zero radius need not be injective.
  `plain` transports the Chapter 6 formulas from Euclidean space; radii
  use sums of squares. The density is the absolute Jacobian, with
  latitude measured from the horizontal. In Example 7.3.7 squaring
  is restricted to `x + y > 0`, which contains the entire closed first
  quadrant of the annulus when the inner radius is positive. Its regular
  inverse is defined on the upper half-ring, including both boundary rays.
  Matrix rows and coordinates are zero-based. For 7.2.19 repeat the
  upper vector's second coordinate in slot zero. For 7.3.24 use the constant lower
  vector for the literal display and the separate endpoints for the
  corrected moment formula.

## Chapter 8

- **Metrics and norms.** `MetricLaws` includes nonemptiness. `asMetric`
  gives a Mathlib structure for a raw distance. `NormLaws` tests a proposed
  real norm without choosing it as the ambient norm. `Comparable` means
  two-sided positive constant bounds, not just identical open sets.
  `OpenFor`, `Goes`, `CauchyFor`, `CompleteFor` and `CompactFor` keep
  competing distances explicit. The Cauchy filter uses both indices at
  infinity. Sequential compactness agrees with compactness on the metric
  factors and countable products used here.
- **Coordinates.** Shift the first positive index to zero, including the
  exponent `n + 1` in 8.1.25(b), the first `n + 1` summands in 8.1.24,
  and window `[0,n+1]` with weight `(1/2)^n` in 8.1.18. `PiLp` and `lp`
  distinguish finite vectors from summable or bounded families. Real
  exponents in `powerSize` are used under explicit summability hypotheses.
  The endpoint pair one and infinity is separate. `increments` inverts
  `prefixSum`, giving bounded partial sums as linear coordinates, not
  replacing bounded partial sums by bounded summands.
- **Completeness and compactness.** `Shrinks` uses uniform control of
  pairs in a stage. On decreasing families this is equivalent to
  convergence of `Metric.ediam` to zero, even if early sets are unbounded.
  Real `diam` is used with boundedness. Read both dummy set names in
  Definition 8.2.1 as the same set. Nets use open balls with centers in
  the ambient space. Internal centers are supplied separately. For the
  polygonal net, `Mesh` stores ordered knots and a closed cell cover.
  `join` pastes affine pieces; lattice spacing `d` with height bound `p*d`
  specializes to the book's vertical grid. A common modulus bounds the
  oscillation on each sufficiently short cell.
- **Functions.** A partial function is a total map plus a specified
  domain. `DeletedLimit` tests the domain minus the basepoint, while
  `ContinuousFromDomain` tests the full domain at every indicated point.
  Uniform convergence on the half-line means uniform convergence on
  each bounded interval, not convergence for one global supremum norm.
  Bounded functions on an arbitrary set use `lp` at infinity, without
  imposing continuity or measurability on that set.
- **Integration.** `SegmentMap` uses the closed interval subtype;
  `extendAlong` clamps real arguments to the interval. Lebl's Chapter 5
  `RI`, `area` and `continuousBridge` give the Riemann interpretation.
  A positive interval length is required for the integral norm. The
  powers of 8.1.25(b) alone do not witness incompleteness; (c) uses
  continuous ramps at an interior point. The Fredholm estimate uses a
  positive kernel bound and `|λ| M (b − a) < 1`. In 8.3.8 the distance
  ignores values off the interval, and the integral is independent of
  the integrable representative chosen there.
