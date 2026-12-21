# Representation

Satish Shirali and Harkrishan L. Vasudeva, *Metric Spaces* (2006).
Each chapter uses its own `Vasudeva.MetricSpaces.ChapterNN` namespace.
Each non-open source ID has a direct PascalCase abbreviation. Supporting
constructions and private lemmas are not extra inventory items.

## Chapter 0

- **0.1–0.2.** A type supplies the ambient set; `Set X` supplies its
  subsets. Unrestricted comprehension is tested separately by a diagonal
  argument for an arbitrary membership relation. Finite lists are ranges
  over `Fin n`; a tuple uses the corresponding dependent product. Fibres
  are preimages of singletons and the inverse of an injection has domain
  `Set.range f`. The common-block relation recovers the inhabited blocks
  of a pairwise disjoint cover, even if some indices label empty sets.
- **0.3.** The named number systems use Mathlib carriers; the counting
  numbers are `ℕ+`. Completeness determines an ordered field up to an order
  ring isomorphism, not literal equality of carrier types. Statements about
  real suprema and infima retain nonemptiness and the appropriate bound.
  Real pairs use `ℂ` through the coordinate equivalence, not the product
  ring. Complex absolute value is the norm.
- **0.4–0.6.** Lean index `n : ℕ` denotes source index `n+1`, including in
  the rational construction. A partial sum through this term uses
  `Finset.range (n+1)`; convergence of these ordered sums need not be
  absolute. A subsequence uses `StrictMono`. Increasing and decreasing
  sequences are weakly monotone. Real limit bounds are used for bounded
  sequences, and `EReal` handles infinite values. A function on a subset
  is represented by an ambient map considered only on that subset. Deleted
  limits use `𝓝[S \ {a}] a`; uniqueness requires accumulation. A sequence
  testing continuity converges to a point of the domain. Interleaving that
  point with the sequence shows that convergence of the images alone
  forces the correct limit. Uniformity moves the threshold outside the
  quantifier over points.
- **0.7.** Real intervals are order-connected sets. Finite subcovers use
  finite sets of indices; `AccPt` does not require membership. Compactness
  in the real line identifies closed bounded sets with those satisfying
  the infinite-subset test. Closed intervals with extrema have `a ≤ b`.
- **0.8.** `HasDerivWithinAt` retains the permitted side at endpoints.
  `TaggedIntegral` uses a `Unit`-indexed real box and
  `BoxIntegral.IntegrationParams.Riemann`, with arbitrary tags in the
  closed cells, a common mesh bound and no distortion restriction.
  `TaggedSumBridge` expands each summand to a sampled value times the cell
  width. Equal endpoints give integral zero. `RiemannData` bundles sufficient
  conditions for identifying this limit with the usual interval integral.
  It is not an extra hypothesis on the tagged comparison, primitive or
  uniform-limit theorems. The primitive is extended to the endpoints by
  the same integral rule. Its continuity uses one short tagged subinterval;
  differentiability uses the local oscillation bound there. Substitution
  uses oriented interval integrals for continuous integrands.
- **Approximation.** The existence statement uses polynomial approximation
  with decreasing tolerances. The separate kernel construction removes the
  affine chord, extends the residual by zero, normalizes a compactly
  supported kernel, and identifies its averages with moment polynomials
  **on** `[0,1]`. The kernel exponent is the actual positive integer, not
  a shifted denominator. A global modulus bound and geometric decay give
  the uniform estimate.
- **0.9–0.11.** `CauSeq ℚ abs`, its setoid and `Real.mk` implement the
  quotient. A sequence not tending to zero need not have a rational limit;
  a finite prefix is replaced by ones before taking reciprocals.
  Strict eventual positive separation is equivalent to Mathlib's weak
  separation by shrinking the positive constant. The real completeness
  argument approximates term `n` to within `1/(n+1)` and constructs the
  limiting class. The grid proof takes `k+1` as the first positive
  numerator and `k` as its predecessor. The latter may be zero.
  The two displays numbered (0.3) are distinguished by `_kernel` and
  `_rational`.

## Chapter 1

- **1.1.** Finite vectors use `Fin n`. A Hölder pair is expressed by
  `Real.HolderConjugate`; the real powers in the sum estimates have
  nonnegative bases. Infinite sums include summability or a proof of it.
- **1.2.** `IsMetric` and `IsPseudometric` state laws for a supplied
  real-valued distance, including nonemptiness. The `.space` constructors
  install local Mathlib instances, so several distances on one carrier do
  not compete. `SeparationQuotient` identifies points at distance zero.
  `Tuple p n` is `PiLp` and `PowerSpace E p` is `lp` on `ℕ`; the finite
  exponent formula uses `1 ≤ p` and `0 < p.toReal` to exclude infinity.
  Exponent infinity gives the uniform norm, including on arbitrary bounded
  maps. The normed codomain can specialize to real or complex scalars.
- Continuous functions have the closed interval itself as domain. Area
  uses the integral of the pointwise norm difference, extending a curve
  by clamping arguments to its endpoints. Separation needs `a < b`. The
  Riemann example uses Chapter 0's `RiemannData` representation (interval
  integrability, boundedness and almost-everywhere continuity). The two
  ambient functions differ **on** the interval, not just outside it.
  `EReal` has two ends. `Option ℂ` has a single pole `none`; stereographic
  projection uses `WithLp 2 (ℂ × ℝ)`. The real chord example uses half the
  distance inherited from that sphere.
- **1.3–1.4.** `Approaches`, `CauchyIn` and `CompleteFor` retain an
  explicit distance. For the ambient metric use `Metric.tendsto_atTop`,
  `Metric.cauchySeq_iff` and `SequentialCompleteness`. Series metrics
  combine bounded pseudometrics with positive summable weights; their
  componentwise limits use dominated convergence. `cutoff m` keeps
  indices below `m`. Except where noted, index `i` means printed `i+1`.
  The step transition starts at printed 2, so its slope is `i+2`.
- **1.5.** A completion is a complete codomain and an isometry with
  sequentially dense range. The class of a Cauchy path is sent to its
  limit in `UniformSpace.Completion`; equality there is exactly the
  zero-distance limit relation. This gives the quotient its metric,
  completeness and dense constant-path embedding. Comparison isometries
  fix the embedded space and preserve limits of representatives. These
  arguments use the existing complete real numbers; they do not construct
  that field independently of Chapter 0.
- **1.6.** Fractional powers below one use separate rooted and unrooted
  distances. Partition membership is a discrete coordinate. In the rail
  metric, changes of height pass through the vertical axis. Windows for
  continuous maps on the line have radii `i+1`. Continuously differentiable
  functions on the unit interval are a closed graph of function/derivative
  pairs with the sum norm. The integral criterion and uniqueness of the
  derivative use `HasDerivWithinAt` at both endpoints. Exercise 13 alone
  uses the printed positive indices directly, with the zeroth term unused.

## Chapter 2

- **2.1.** Use `Metric.ball`, `Metric.closedBall` and Mathlib's
  topological operations. `CenteredNeighborhood` means an actual ball,
  while the neighborhood filter is used for limits. `stepRadius n` is
  the reciprocal of `n+1`. `UnitDiscrete` fixes every off-diagonal
  distance at one. Plane calculations use `Tuple p 2` or the Euclidean
  coordinates of `ℂ`. The first and fourth figures are represented by
  the disk and uniform-band statements. Open interval components are
  nonempty open order-connected sets, allowing rays and the whole line.
  Their finite frontier points are outside the open set but in its
  closure, which retains every valid upper and lower bound. The hull
  construction uses `sInf` and `sSup` only with inhabited bounded sets.
  Use `Metric.ediam` to allow infinity and `Metric.diam` for bounded
  computations. Nested families are antitone and start at index zero.
- **2.2–2.3.** Subspaces are subtypes. Traces are preimages under
  `Subtype.val`, and ambient images give the converse direction.
  Relative closure and relative balls use the same inclusion. A base
  explicitly excludes the empty set. Covers retain the selected index
  set so minimality and proper subcovers can be distinguished. Dense
  rational tuples use `PiLp`; rational polynomials are mapped into
  continuous functions on the unit segment. The real `lp` examples use
  rational finite heads for finite exponents and a separated binary
  subspace for exponent infinity.
- **2.4.** First category is `IsMeagre`; the countable union description
  is proved with equality. The Baire conclusion uses the inhabited
  convention of Chapter 1. Primitives have derivatives within the closed
  unit segment. A side derivative requires an available side, encoded by
  a direction of absolute value one and a positive interval of admissible
  increments. The cosine argument compares centered second differences
  on a ternary grid with the local linear bound from differentiability.
  The periodic tent is distance to the nearest integer. Its displacement
  changes a decimal digit using the floor modulo five; the series starts
  at zero. `equation_2_3_decimal` distinguishes the slope computation
  from the second use of the same equation number in Exercise 16.
  Extended oscillation permits unbounded images of bounded intervals;
  `FiniteOscillationFormula` recovers the usual width for bounded images.
- **2.5.** The uniform and area metrics on continuous curves are kept
  separate, as are ordinary and detour distances. The ternary grid uses
  integer offsets and level `n+1`. A derivative chain records consecutive
  within-segment derivatives. A polynomial of degree below `n` is
  represented by a sum of powers indexed by `Finset.range n`. The
  variable-order exercise requires chains of every length. It uses Baire
  on the closed set lacking a local uniform tail of zero derivatives,
  then compactness to bound the order globally.

See `coverage/issues.json` for literal source claims that fail, their
counterexamples, and the corrected statements used in the proofs.
