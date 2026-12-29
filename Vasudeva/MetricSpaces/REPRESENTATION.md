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

## Chapter 3

- **3.1–3.3.** Relative limits and continuity use ambient maps and the
  relevant neighborhood filters. Deleted limits remove the center;
  `AccPt` supplies the nontriviality condition. Extension means agreement
  after restriction. A dense domain includes all isolated points of the
  ambient space. For the staircase, `mass n` assigns weight `2^(-(n+1))`
  to the enumerated point. Strict and weak cuts give the two one-sided
  sums. The irrational trace detects every interior jump, not a failure
  of a one-sided limit at the ends. The plane is `ℂ` for Euclidean
  coordinates, and `ℝ × ℝ` with its usual product topology for local
  continuity tests. The integral operator works on continuous curves
  with values in a complete real normed space, including `ℂ`.
- **3.4–3.5.** Use `UniformContinuous`, `Homeomorph`, `Isometry` and
  `IsometryEquiv` separately. An embedding need not be onto. Distance
  to a set uses `Metric.infDist`; the separator handles empty sets by
  constants. Metric equivalence is agreement of `Approaches` for each
  sequence and proposed limit. Local instances for the two distances
  give the identity continuity and topology tests. The finite chart
  of Chapter 1 models the sphere minus its north pole.
- **3.6.** Natural index `n` normally denotes the positive index `n+1`.
  `partialSum` keeps `n+1` terms; in the geometric boundary example its
  first exponent is zero. Pointwise and uniform convergence apply on
  arbitrary domains. The real supremum formulation assumes bounded
  errors only eventually. The translated peaks use a dense range and
  a center inside the interval in question. For Tietze extension use
  `IsGLB` and `IsLUB` for actual bounds, and strict bounds off the domain
  when the extrema differ. The unbounded case uses the open arctangent
  range.
- **3.7.** A contraction has a strictly positive `ContractingWith`
  coefficient; a smaller nonnegative estimate can be enlarged below one.
  Iteration zero is the identity. The three finite affine estimates use
  the maximum, sum and Euclidean metrics. Time intervals are
  `OrdConnected` and derivatives are within the interval. For Picard
  iteration a closed subtype of continuous maps enforces the vertical
  constraint. Clamping only supplies ambient representatives for the
  integrals. Equality and uniqueness concern the restricted curves,
  and convergence uses their uniform metric. A zero field bound permits
  the full horizontal radius.
- **3.8.** The compression homeomorphism takes values in an open segment;
  the circle parametrization uses a half-open turn. The shift prepends
  zero in `lp`. Subtracting the profile of a base point gives bounded
  continuous distance differences, whose image closure is a completion.
  Real extensions retain a nonnegative bound. On bounded complementary
  intervals a second construction joins the endpoint values by chords;
  no endpoint at infinity is required. The Baire argument uses closed
  tail sets and meagre frontiers. The integration operator and the
  sine-weighted example share one estimate: the primitive of the weight
  raised to the iterate number and divided by its factorial. A constant
  unit input difference attains this bound.

## Chapter 4

- **4.1.** `Separation` keeps the two inhabited sides, their cover and
  both cross-closure conditions. `ConnectedSpace` includes nonemptiness;
  for a subset use `IsConnected`, equivalently a connected subtype.
  Real intervals are inhabited `OrdConnected` sets, including singletons.
  The discrete two values are `false` and `true`. Point components use
  `connectedComponent`, and components inside a set use
  `connectedComponentIn`. The finite chain is indexed from 1 through `n`.
- **Remark 4.1.12(ii)** (printed 161, PDF 168, lines 4–7).
  `remark_4_1_12_ii` uses `ContinuousOn` and `MapsTo` on the closed
  unit ball of `EuclideanSpace ℝ (Fin n)`. The supplied proof composes
  with the radial retraction `y ↦ (max 1 ‖y‖)⁻¹ • y` and uses the
  coordinate test of Example 3.1.13(i) on the surrounding sup-norm cube.
  `CubeParity.mixed_cell` sums successive labeled face differences
  modulo two. Each face of codimension two occurs twice; telescoping
  leaves total weight one. A cell with nonzero weight has both labels
  in every coordinate. Opposite boundary faces have prescribed labels
  even when displacement vanishes. Uniform continuity on a sufficiently
  fine grid then contradicts a positive minimum displacement.
- **4.1–4.2.** Plane graphs use real coordinate pairs with the product
  topology. For numerical radii `fanBall` pulls the Euclidean ball back
  along `Complex.equivRealProdCLM.symm`. Spoke `n` has slope `1/(n+1)`;
  away from the vertex the quotient of the two coordinates is continuous
  and takes values in a countable set. The horizontal part excludes its
  left endpoint in 4.1.19(ii) but includes it in 4.2.2(iii). A connected
  open basis excludes the empty set, as in Chapter 2.
- **4.3.** `JoinedIn` describes a path with both endpoints and image
  constrained to the given set. No injectivity is required. Pairwise
  joining is vacuous on the empty set; the bridge to `IsPathConnected`
  assumes nonemptiness. Open Euclidean sets use Mathlib's inhabited
  connectedness and path connectedness on both sides. On the completed
  sine graph, a path touching the limiting segment must stay there:
  nearby parameter intervals miss a height attained arbitrarily close
  to the axis.
- **4.4.** Separating each distinct pair by complementary open sets is
  `TotallySeparatedSpace`; this implies `TotallyDisconnectedSpace`.
  For the uniform distance reuse Chapter 1's `UnitCurve`. The punctured
  Euclidean plane is `ℂ`. The rotation matrices are flattened row by row
  into `EuclideanSpace ℝ (Fin 4)` with the induced distance.

## Chapter 5

- **5.1.** `CompactSpace X` and `IsCompact S` are linked by the subtype
  criterion. Open covers retain the index family; a `Finset` selects the
  subcover. `FailsFiniteSubcover` includes openness and coverage, not just
  the negative assertion. An ε-net uses a strict inequality. Ambient
  ball centers need not lie in a subset, so `p182_l05` selects representatives
  in occupied half-radius balls. `stepRadius n` is `1/(n+1)`; increasing
  covers that start at the second reciprocal use `stepRadius (n+1)`.
  Gaussian coordinates represent the Euclidean plane.
- **5.2.** `HasSubsequenceLimits` uses a strictly increasing index map.
  Accumulation is `AccPt x (𝓟 S)` and does not require `x ∈ S`. Countable
  covers use natural-number indexing. A Lebesgue number controls whole
  open balls, not just sets of a specified diameter.
- **5.3–5.4.** Existential extrema and fixed points retain the book's
  inhabited-space convention. The one-turn map uses `Circle.exp` on the
  half-open unit interval. Compact neighborhoods are closures of open
  balls, not assumed equal to closed balls. `Metric.thickening` agrees
  with the strict `infDist` test on nonempty sets. `OpenExhaustion` puts
  each closure inside the next open set.
- **5.5.** A family of Chapter 1 `UnitCurve`s has a common uniform modulus
  and a common absolute bound precisely in the senses of Definitions
  5.5.1 and 5.5.3. Both predicates extend vacuously to empty families.
  Sample convergence uses a countable product of compact intervals;
  Cauchy convergence of the samples suffices for the uniform argument.
  In `PowerSpace ℝ p` the first coordinate has index zero. `cutoff n`
  retains the first n terms and `tail n` subtracts the cutoff. The
  criterion requires finite `p ≥ 1`. Finite tuples use `PiLp`, including
  the maximum metric at infinity.
- **5.6.** Set distance retains the two nonemptiness arguments from
  Definition 2.1.41. Strict contraction only compares distinct points;
  no common factor below one is assumed. The initial iterate is at zero
  and the requested positive iterates start at one. Equicontinuity for
  indexed families is `UniformEquicontinuous`. `AnchoredJet` records
  within-interval derivatives, including at the endpoints; the argument
  for the quadratic remainder does not assume a continuous second
  derivative.

## Chapter 6

- **6.1–6.2.** Tuples are dependent functions; boxes use `Set.pi` and
  projection is evaluation. A cylinder restricts the same tuple at one
  index. Finite products use `Fin n` or an arbitrary finite index type.
  The maximum is the standard Pi distance, with a nonempty index set
  for a maximum attained in the family. The sum and quadratic distances
  pull back `PiLp` at exponents one and two. Equivalence concerns limits,
  Cauchy sequences and uniform continuity, not equality of distances.
  Plane figures use real pairs with the maximum metric.
- **6.3.** At index `i : ℕ` the weight is `(1/2)^(i+1)`. The standing
  diameter bound is a pointwise bound by one, not `Metric.diam ≤ 1`
  without boundedness. The construction reuses Chapter 1's `Components`.
  `productMetric` keeps the ordinary product uniformity: a single positive
  summand controls a projection, and dominated convergence gives the
  reverse comparison. No global metric instance is installed. Prefix
  index `m` includes entries zero through `m`; the ball cutoff instead
  counts the number of constrained entries. A one-coordinate update
  scales distance by its weight. In the diagonal argument each row is
  obtained by a strictly increasing extraction from the preceding row.
- **6.4.** Boolean values represent ternary digits zero and two with the
  unit discrete metric. Level zero is the whole unit segment. The cells
  are ordered from zero, so an even index denotes an odd printed interval
  and gives digit zero. The digit at index `i` is read from level `i+1`.
  The series is identified with `Real.ofDigits` and the inverse of
  `cantorSetEquivNatToBool`. Only the two allowed digits are used, even
  at endpoints. `Perfect` requires closedness and accumulation at every
  member.
- **6.5.** Binary products use `Prod`; the derived rectangle has a
  closure in the coordinate not being punctured. The closed graph
  converse needs compactness of the target. Factor recovery uses the
  inhabited-space convention of Chapter 1 for surjective projections.
  The remark after Exercise 6 distinguishes the ordinary product
  topology from the raw distance series without diameter control.

See `coverage/issues.json` for open source claims, counterexamples and
the corrected statements used in the proofs.
