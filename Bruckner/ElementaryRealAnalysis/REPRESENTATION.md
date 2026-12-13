# Reading the comparison

This is an independent Mathlib treatment, not a dependency of `Aim`. Module
paths are relative to `validation/mathlib`, whose manifest pins Mathlib
`520045ab14e26149ee970e2e617ca04b09bde5d6` (v4.32.1). The two `Bruckner`
import lists are separate from the existing `AimMathlibValidation` library.
They are not new Lake targets. A green build of the existing targets does
not establish that these files elaborate.

Look up a book label in `coverage/manifest.json`, then compare the statement,
its domain and its hypotheses before comparing proofs. `file` is relative to
this directory. Add `Bruckner.ElementaryRealAnalysis.` and the chapter name
to a local declaration name. A PascalCase alias names the same declaration;
aliases and proof helpers do not increase coverage counts. Dependencies are
book items; `mathlib` records library names rather than book dependencies.

- Counting starts at one. Use `ℕ+`, a positive hypothesis, or an explicit
  index shift. For subtraction and exact division in §1.2 the test is
  solvability of an equation, not Lean's truncated operations.
- Fractions use `ℚ`, with positive denominators for cross multiplication
  and nonzero divisors for division. Integer and rational inclusions are casts.
- A decimal is an integer floor plus a fractional digit series. Index 0
  means tenths. A zero tail is periodic. Existence of a representation is
  not uniqueness: the maximal repeating digit can also encode a carry.
- `ℝ` supplies the ordered field. Real completeness concerns **nonempty,
  bounded-above** sets. Neither unboundedness nor an empty set licenses
  treating the arbitrary real `sSup` value as a least upper bound.
- The nine algebraic laws by themselves allow the one-element ring.
  `p030_l27_trivial` exhibits the difference from `IsField`; `p030_l27`
  gives the comparison on a nontrivial commutative ring. For bounds, compare
  `example_1_6` with `example_1_8`: the same open interval has no maximum
  but does have a least upper bound.
- `SupsInfs.extSup` and `SupsInfs.extInf` take bounds in `EReal` when
  infinities are allowed. `p035_l12` connects the finite values to `IsLUB`
  and `IsGLB`. Exercise 1.6.22 uses the same quadratic subfield as Note 1.
  Exercise 1.11.3 uses one order-preserving ring isomorphism for all parts.
- `RootTwoIterate n` means the book's term `x_(n+1)`. The Newton table
  uses exact fractions and compares the displayed decimals to within one
  last-place unit, not exact equality or nearest rounding. In particular
  the fourth and fifth displays are not nearest roundings. The proof of
  convergence bounds the absolute error by `(1/2)^n` for every `n`.
- A sequence is a function `ℕ → ℝ` with the first book term at index zero
  unless a positive index is explicitly given. `p061_l22` equates
  `Set.Countable` with being empty or the range of a sequence. Decimal
  diagonalization uses digits 5 and 6 to avoid carries; Note 14 reuses
  Appendix A's Note 387 for the two representations of one half.
- Finite limits use `Filter.Tendsto` at `atTop`; an infinite limit is not
  a real limit. In Definitions 2.24–2.27, increasing and decreasing mean
  `StrictMono` and `StrictAnti`; their weak variants are `Monotone` and
  `Antitone`. Exercise 2.9.1 distinguishes a fixed point from a strictly
  decreasing Newton tail.
- Subsequences use strictly increasing index maps. `p107_l05` translates
  `CauchySeq` into the two-index tail condition. `seqUpper` and `seqLower`
  take `limsup` and `liminf` **after** embedding each real term in `EReal`.
  Definitions 2.44 and 2.45 identify them with the extremal eventual
  strict bounds, including the cases where the sets of bounds are empty.
- A finite sum over `Finset.range n` has exactly `n` terms. In a series
  starting at one, `a 0` represents the book's first term. `OrderedSum a x`
  (Definition 3.6) means convergence of these prefixes to `x`. `p143_l06`
  removes the empty prefix. `p143_l09` identifies this with `HasSum` for
  `SummationFilter.conditional ℕ`. Plain `HasSum` is unordered and implies
  ordered convergence, not conversely.
- `p135_l20` expresses unordered convergence by one finite set whose
  every finite superset gives the required accuracy. Theorem 3.4 instead
  controls sums on finite sets disjoint from that set. Theorem 3.5 bounds
  the support, not the cardinality of the ambient index type.
- Definition 3.13 uses inclusive blocks with distinct endpoints. `p156_l29`
  compares both prefixes to a later one, so it needs no singleton blocks.
  For real terms, `definition_3_15_iff` identifies absolute convergence
  with `Summable`. Conditional convergence does not give that implication.
- Exercises 3.6.21–24 use the real upper-endpoint limit of the integral.
  The finite error is measured through `n + 1`, not `n`. Note 58 brackets
  Euler's constant tightly enough to distinguish truncation from rounding.
  In Exercise 3.6.24 the derivative at one is from the right; monotonicity
  already gives interval integrability, so continuity of the derivative is
  not required.
- Power series start at degree zero. `PowerRadius` uses `ℝ≥0∞`; the
  interior and exterior tests do not decide the two endpoints. A
  rearrangement permutes positions, including positions with zero terms.
  `RearrangementsGreedy` contains only the construction used by the
  Riemann rearrangement proofs, not extra book items.
- `FormalProduct` is the finite diagonal convolution, not a limit over
  squares. Theorem 3.53 uses the proof deferred to Theorem 3.60. Cesàro
  means include the zeroth partial sum `a 0`, and Abel limits approach
  one from the left. The double-series predicates distinguish squares,
  rectangles, disks, both iterated orders and the unordered family.
- `OrderedProduct` first removes a finite prefix, then requires nonzero
  factors and a nonzero limit of the remaining partial products. The
  prefix is multiplied back in, so a zero factor can give a zero value
  but cannot conceal divergence of the tail. `AbsoluteProduct` applies
  the absolute value to the increments in `1 + a k`.
- In Exercise 3.2.16 the numerator contains a free `r`. The literal result
  holds for every fixed `r`; `_index` separately solves the variant with
  the running index. The trigonometric sums treat zero denominators
  separately, rather than interpreting a quotient at a singularity.
- Cantor's uniqueness statement keeps `a₀/2` separate. Index `n` in
  each sequence gives frequency `n + 1`; there is no unused `b₀`.
  `CosineUniqueness` is a proof helper. Only the twice-integrated series
  needs an absolute majorant, not the original pointwise ordered sum.
- The four point classes are `interior E`, `E \ derivedSet E`,
  `derivedSet E` and `frontier E`. Ordinary intervals use `a < b` as in
  Appendix A. Open components may be rays or the whole line. Their
  family is unique up to enumeration. A word of length `n` selects a
  Cantor gap removed at step `n + 1`; both ternary expansions of each
  endpoint are retained.
- `LocallyBoundedOn f E` restricts the estimate to points of `E`, unlike
  `BoundedAtPoint` in Exercise 4.4.8. Compactness uses `IsCompact`, with
  separate sequence, nested-set and cover arguments. A Cousin cover
  contains sufficiently short closed subintervals about each point;
  the conclusion gives a strictly increasing partition with contiguous
  pieces, not just a finite subcover.
- A real function on `E` is represented by any total extension. Limits
  use `𝓝[E \ {x}] x` with `x ∈ derivedSet E`; membership of `x` in `E`
  is not required. Without accumulation the filter is bottom, so every
  candidate would satisfy `Tendsto`. One-sided limits require the
  corresponding side to accumulate. Infinite limits use `atTop` or
  `atBot`, not real values chosen to represent infinity.
- Algebraic combinations use the intersection of the domains. For a
  quotient we require a nonzero limiting denominator and restrict to its
  nonzero locus. A real square root also needs the nonnegative part
  of the domain to accumulate at the center.
- Function upper and lower limits use `EReal`. Relative continuity
  uses `ContinuousWithinAt` at a domain member, including isolated
  points. For composition, `MapsTo` ensures that the inner values
  are in the outer domain. They may equal the limiting value.
- `IntermediateValueOn` uses ordered arguments and the strict interval
  between their values in either order. The domain is an interval in
  applications. The digit-mean example uses canonical decimals and
  realizes nine without a tail of nines.
- The Chapter 5 integral previews concern ordinary Riemann sums.
  `p345_l11` uses constant mesh control on a one-coordinate box.
  `p329_l11_integral` uses two tag selections on the same arbitrarily
  fine partition, with sums zero and one half. Neither identifies a
  gauge integral with an ordinary or improper integral.
- `RemovableAt`, `JumpAt` and `EssentialAt` require domain membership.
  A jump is signed (right minus left) and requires two nontrivial
  approaches. An absent side does not constitute an essential failure.
  In `p362_l08`, both countable classes matter: a monotone function
  can have a removable discontinuity at an included endpoint.
- An inverse in Exercise 5.10.6 is prescribed only on the image.
  Values assigned below the image change just a finite prefix.
  In Exercise 5.10.7, extension to the closure and extension to all
  of `ℝ` are separate conclusions.
- `DenseIn A B` means `B ⊆ closure A`, not density of the trace
  `A ∩ B` in the subtype. Thus rational points are dense in irrational
  points. Relative nowhere density in Exercise 6.3.6 uses the trace.
  The category game uses nondegenerate closed intervals. First category
  is `IsMeagre`; residual sets belong to the filter `residual ℝ`.
- `NonemptyPerfect` adds nonemptiness to Mathlib's `Perfect`.
  `IsRealCantorSet` also requires boundedness and nowhere density.
  The middle-third construction uses the Chapter 4 gap addresses;
  halving ternary digits identifies the two ends of each gap.
- `IsFσ` means the complement is `IsGδ`. `OscillationWithin` uses
  `Metric.ediam` in `ℝ≥0∞`, intersecting the domain with an open
  interval without deleting the center. Its sublevels are open in the
  ambient line before restriction and relatively open after restriction.
- `IsNullSet` uses countably many open intervals with summable lengths
  below each positive budget. `definition_6_30_iff` proves equivalence
  with zero Lebesgue outer measure. Requiring finite covers instead
  characterizes sets with compact null closure (Exercise 6.8.14).
- `HasExtendedDerivativeWithin` uses the `EReal` limit of `slope` on
  a nontrivial punctured domain. Finite values correspond to
  `HasDerivWithinAt`; infinite slopes do not count as differentiability.
  `HasRightDerivativeOn` and `HasLeftDerivativeOn` require the indicated
  approach to exist. Higher derivatives keep the original domain.
- Magnification uses the diameter of the **whole image** of a
  nondegenerate closed interval. `ShrinkingIntervalsWithin` allows
  both endpoints to vary while the interval contains the center.
- The chain rule distinguishes inner values that repeat the central
  value from those permitting cancellation. `dslope` extends the outer
  quotient in Exercise 7.3.14. Inverse slopes retain the image domain;
  a signed infinite slope is not a finite inverse derivative. The
  general real power rule is stated on the positive half-line.
- The four Dini derivatives are one-sided `EReal` limsups and liminfs
  of secant slopes. Derived numbers are subsequential limits of those
  slopes, allowing infinity but never using the center as a sample.
  Local extrema use neighborhoods; relative endpoint variants are
  distinguished from the book's interior notion.
- For strong differentiation use `HasStrictDerivAt`, equivalently a
  limit off the diagonal in the product neighborhood. Strict straddling
  is a different test. Denjoy–Young–Saks uses almost-everywhere
  statements for volume without requiring a measurable function.
- The Taylor remainder uses ordinary differentiability of the last
  required order, not continuity of that derivative. For the integral
  form use Chapter 8's arbitrary tagged sums, negating the value when
  the limits reverse and assigning zero when they coincide.
- Chapter 8 reuses §4.5 partitions on `a < b`. Tag `i` belongs to
  `[x i, x (i+1)]`. Cauchy's first method adds continuity to the same
  mesh test as Definition 8.12. Theorem 8.1 has both a nested-bounds
  proof and an interval-integral comparison by rectangle errors.
  Darboux sums use bounded cell images; weighted oscillation instead
  takes values in `ℝ≥0∞` so unbounded cells cannot appear finite.
- Cauchy's second method takes limits of proper continuous truncations.
  Separate the unboundedness in Definition 8.10 from the existence of a
  truncation limit. At an interior singularity or on the whole line the
  two limits must exist independently; symmetric cancellation is not enough.
- Theorem 8.17 tests relative discontinuities on the entire closed
  interval. A partition node need not inherit either adjacent cell's
  oscillation bound. Endpoint pairs have zero volume in the necessity
  proof; sufficiency removes a measurable null hull before integration.
  `theorem_8_17_value` identifies any ordinary tagged value with the
  interval integral. Step brackets bound the integrand even at the cuts.
- Improper Riemann integrals require ordinary integrability of the
  truncations, not their continuity. Definition 8.30 instead compares
  **each whole cell width** to a positive radius at its tag. Cousin's
  lemma supplies partitions; local chord errors give the integral of a
  derivative without a uniform radius. Cauchy extension is proved for
  gauge-integrable truncations themselves, not only for continuous data.
  Keep the literal infimum of lower sums in 8.10.1 distinct from the
  supremum used for Darboux equivalence.
- Chapter 9 uses index zero for the first function. `FunctionPartialSum F n`
  adds the first `n` terms, so length zero gives zero. `PointwiseLimitOn`
  allows a separate threshold for every point. `UniformLimitOn` and
  `UniformlyCauchyOn` require one threshold throughout the specified set.
  Apply these tests to prefixes for series, including conditional endpoints.
- Theorems 9.26 and 9.29 distinguish continuity from ordinary Riemann
  integrability. Uniform convergence on compact truncations in 9.33
  works with a common integrable majorant. Theorem 9.37 needs convergence
  of the primitives at just one point and no continuity of the derivatives.
- Sections 9.7–9.8 use a signed cube root, a
  geometrically weighted series starting at index one, and its inverse
  **on the image interval**. Continuity and category for a derivative
  on an open interval are measured on the interval subtype. Difference
  quotients use positive steps small enough to stay in the domain.
  `BaireOneOn` requires continuous approximants on the actual domain;
  its strict rays are Fσ in that subspace. Problem 9.9.3 uses an
  extended nonnegative supremum so unbounded errors are infinite and
  the empty domain has zero error.
- Chapter 10 translates the ordered series of Chapter 3 by the center.
  The extended radius controls the open ball and the exterior, not the
  endpoints. Uniform convergence on the segment to a convergent endpoint
  permits oriented Riemann integration even for a conditional sum.
  Differentiation is on the open ball. A local ordered representation
  becomes a Mathlib analytic germ by shrinking to an absolutely convergent
  ball; the normalized derivatives then determine every coefficient.
  Smoothness alone does not imply representation, even locally.
- Fourier coefficients are ordinary Riemann integrals divided by π.
  The constant mode has half weight. Both partial sums and their arithmetic
  means include index zero. The finite kernel sums define the removable
  values in the quotient formulas. Fejér convergence requires matching
  endpoints on the closed period. Residual divergence is a category
  statement, not a positive-measure assertion.
- Chapter 11 uses `EuclideanSpace ℝ (Fin n)` with `i : Fin n` indexing
  coordinate `i + 1`. The sum and maximum norms are separate functions.
  `AccPt` permits points outside the set, unlike the member-only wording
  on PDF 674. Limits use deleted relative neighborhoods; continuity also
  covers isolated points. Connected means `IsPreconnected` (no separation),
  which agrees with polygonal connectivity on open Euclidean sets.
  Cross products are normal in the zero-inner-product sense even when
  degenerate. Area in three-space is two-dimensional Hausdorff measure.
  `PlanarFourColorStatement` is a `Prop`, not a theorem. Its finite graph
  has distinct vertices and injective edge paths with disjoint interiors
  avoiding all vertices. The five open sets in `p705_l19_counterexample`
  satisfy only the informal adjacency rule, not a drawing hypothesis.
- Chapter 12 uses `HasLineDerivAt` for partials and unit directional
  derivatives. `Partial` returns a value, not evidence of existence.
  Read mixed subscripts left to right: `12` takes the first partial,
  then its second-coordinate derivative. The first partial must exist
  nearby. `HasFDerivAt` is equivalent to the coordinate expansion with
  a vanishing **relative** error; the Euclidean, sum and maximum norms
  give the same condition. On open sets, existence and continuity of
  all first partials are equivalent to `ContDiffOn ℝ 1`. Parameter
  integrals use the oriented Chapter 8 bridge, including endpoint terms.
  A vector derivative is a continuous linear map, not necessarily onto.
  The Jacobian has output coordinates as rows and input directions as
  columns. The chain rule multiplies these matrices in composition order.
  Implicit solutions are unique in the indicated local box, not on
  arbitrary sheets of the equation. Area ratios use absolute determinants.
- Chapter 13 uses `MetricSpace` for an installed distance and `MetricLaws`
  for comparing candidate distances without changing instances. Definition
  13.6 adds `Nonempty` explicitly. Sequence coordinate zero is the book's
  first coordinate. Sup distance on `C(Icc a b, ℝ)` is distinct from the
  integral metric, which needs `a < b`; on a singleton the latter cannot
  separate functions. Arbitrary bounded maps need not be continuous.
  Topological equivalence does not identify Cauchy sequences. An onto
  distance-preserving map is an `IsometryEquiv`; an embedding only needs
  `Isometry`. Completeness is used for existence in the contraction
  theorem, not for uniqueness. For the implicit graph on `[a,b] × ℝ`,
  the step `1/β` gives the uniform factor `1 − α/β` by the vertical
  mean-value estimate. No continuity of the vertical derivative is used.
  The sequential definition of compactness is `IsSeqCompact`; its metric
  equivalence with `IsCompact` is `definition_13_88_iff`. Peano existence
  uses Euler polygons and Arzelà–Ascoli, not the Lipschitz assumption
  used for Picard uniqueness. Typical means membership in the residual
  filter of the specified space. In Theorem 13.121 that space consists of
  nonempty compact subsets of `[0,1]` with Hausdorff distance. Problem
  13.15.16 uses `lp` at infinity indexed by the entire metric carrier,
  so its embedding does not require separability.
- Appendix A takes intersections in the ambient type, not inside a
  particular minuend. The empty union is empty, but the empty intersection
  is universal. Compare `p968_l14_counterexample` and `p968_l14_corrected`.
  The induction exercises referenced by Exercise 1.8.3 are `exercise_A_8_1`
  through `exercise_A_8_9`.
