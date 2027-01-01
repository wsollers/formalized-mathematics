# Representation

E. T. Copson, *Metric Spaces* (1968). The [default build](../../BUILD.md) includes `Copson`.
Chapters use `Copson.MetricSpaces.ChapterNN`. Each source declaration
has a direct PascalCase abbreviation. Internal constructions are not
additional coverage. See `SOURCE.md` for the visual row convention.

## Chapter 1

- Sequences use `ℕ → X`, with `n` denoting position `n + 1`. The same
  shift applies to both coordinates of the diagonal enumeration, to the
  least-index limsup construction, and to digit positions. Natural
  numbers themselves include zero. Series and factorial sums start at
  the displayed exponent or factorial index zero.
- Real and complex convergence use `Filter.Tendsto`; a null sequence
  tends to zero. Finitely many exceptional **indices**, not distinct
  exceptional values, are expressed with `Filter.cofinite`. The
  extended plane is `Option ℂ`, with `none` the north pole. `Chord`
  uses Euclidean distance in `EuclideanSpace ℝ (Fin 3)`; no competing
  metric instance is installed on the complex numbers.
- For functions on the interval use the subtype `Set.Icc a b`.
  `C(Set.Icc a b, ℝ)` gives the continuous-function space. The
  general supremum-error criterion requires actual least upper bounds.
  `Set.projIcc` extends the arguments only to give `intervalIntegral`
  a total integrand. No continuation of the interrupted scan is assumed.
- Ordinary pairs and triples use products. A set is a `Set X`, with
  `X` its ambient universe. Proper inclusion is `⊂`, not `⊆`.
  `DenumerableSet` excludes finite sets; the bijection with `ℕ` is
  proved explicitly. Reduced rational numerators and denominators
  come from `Rat`; the ordering codes sort the *range* of the codes,
  so gaps never insert spurious terms.
- A graph is a set of ordered pairs. Keep left totality and
  nonemptiness separate. `Setoid` and `Setoid.IsPartition` represent
  equivalences and their classes. The conic example uses a symmetric
  polar form in homogeneous coordinates; the everyday examples are
  predicates on abstract data, not claims about particular people.
- `Field`, `LinearOrder`, `IsStrictOrderedRing` and
  `ConditionallyCompleteLinearOrder` express the ordered field laws.
  `SupremumProperty` is the explicit nonempty bounded-set statement.
  `StrictUpperBounds` is not `upperBounds`. See `coverage/issues.json`
  for the distinction at an attained supremum.
- A canonical decimal has no tail of nines. Its integer part is the
  floor, also for negative numbers. Rational cuts use nonempty bounded
  lower sections without a greatest element, distinct from the
  endpoint-inclusive section in `p019_l27`. The Cauchy representation
  reuses `Real.ringEquivCauchy`. `TransportRealSystem` pulls field
  operations and order back along a value equivalence and transports
  the Archimedean and least-upper-bound properties.
- Limsup and liminf are `Filter.limsup` and `Filter.liminf` with
  explicit bounds. The Cauchy criterion is proved for strict index
  pairs; passing to a subsequential limit gives a weak error bound.
- Graphs use `Set.graphOn`, extensions use a proper subtype and
  `Set.restrict`. Complex power series use `FormalMultilinearSeries`
  and its extended radius. The continuation region is connected and
  open and properly contains the disc; the geometric series gives a
  concrete finite-positive-radius instance.

## Chapter 2

- `IsMetric` tests a curried real-valued function. Only separation and
  the common-origin triangle law are inputs. Symmetry and nonnegativity
  are proved, then `metricOfLaws` builds a `MetricSpace`. The converse
  and the open-ball characterization allow several distances on one
  carrier without changing global instances. `EquivalentMetrics`
  compares open sets, not distances.
- `Diameter` is `Metric.ediam` in `ℝ≥0∞`, including zero on the empty
  set. `SetDistance` is the real `sInf` of `Set.image2 dist A B`,
  not the Hausdorff metric. Real `IsLUB` and `IsGLB` statements require
  nonempty distance sets. Exercise 7 keeps Chapter 1's strict inclusion.
- `EReal` has two endpoints. The signed, angular and square-root
  coordinates are separate functions. Exercise 5 proves both one-sided
  limits and the joint limit using the product of `atTop` and `atBot`.
  In contrast the complex plane has just one added point; use Chapter 1's
  `spherePoint` and `Chord`. `Fin n` coordinates correspond to positions
  1 through n. The real dimension comparison is a linear isometry.
- `Real.HolderConjugate` encodes the reciprocal relation and positivity.
  The two equality repairs require a nonzero second array, not positivity
  of every entry; a zero first array is allowed. Integrals use Lebesgue
  measure restricted to the real points strictly between ordered `EReal`
  endpoints. Endpoints have measure zero. `MemLp` expresses finite
  power integrals and measurability; signs need only hold almost everywhere.
- `RCLike` covers real and complex entries. The weighted metric uses all
  sequences, with index zero representing position one for both values
  and weights. `lp` at infinity or at `ENNReal.ofReal p` gives the other
  two carriers. Membership and the formula for the actual metric are
  stated explicitly. Positive real exponents in the power space exceed one.
- Exercise 3 uses functions on `Icc a b` itself. `projIcc` only supplies
  a total argument for `derivWithin`, taken relative to the interval.
  The continuous derivative trace and value at the left endpoint form
  injective data, including for a degenerate interval. The quadratic
  product in Exercise 6 uses `WithLp` for metric spaces, not vector spaces.

## Chapter 3

- Copson's spherical neighborhoods are `Metric.ball`, not `Metric.sphere`.
  The latter is the equal-distance surface. Both strict and closed ball
  statements keep positive radii. The Euclidean plane has `Fin 2`
  coordinates; the ordinary pair metric is the maximum. The compression
  and plane comparisons use Chapter 2's `EquivalentMetrics`.
- Adherence means membership in `closure`. `IsolatedPoint` combines
  adherence with a ball excluding all other members. Accumulation uses
  `AccPt x (𝓟 A)` and `derivedSet A`, with an explicit punctured-ball
  equivalence. `IsDiscrete` restricts the no-accumulation condition to
  members, not the ambient space. Relative density of A with respect
  to B means `B ⊆ closure A`; density in itself is `Preperfect A`.
- `Exterior A` is `interior Aᶜ`. Keep `frontier A` distinct from the
  book's `Boundary A = A ∩ frontier A`. Exercise 18 uses the two
  composites of interior and closure, not general hull operators.
- Relative statements use subtype sets, with `Subtype.val` images for
  comparisons in the ambient space. The ray example adjoins `n + 1`
  for `n : ℕ`. The shrinking intervals and growing segments likewise
  use denominator `n + 1`, retaining the first interval.
- Distances to sets use real `Metric.infDist`, whose empty-set value
  is zero. The adherence criterion and Exercise 10's containments
  need nonempty sets. The openness and separation assertions do not.
  Exercise 19 keeps the bounded ambient metric, takes the supremum
  **over B of distances to A**, and proves the metric laws on the
  subtype of nonempty closed subsets. This is not `SetDistance`.
- Exercise 20 constructs a metric from the stated asymmetric inputs
  and derives `IsUltrametricDist` before using its ball theorems.
  Exercise 21 uses the maximum product metric. Closure factors even
  for empty rectangles; the closedness criterion includes both empty
  factor alternatives explicitly.

## Chapter 4

- `Tendsto`, `CauchySeq` and `CompleteSpace` describe the ambient metric.
  `CauchyFor` and `CompleteFor` state the same sequential criteria for
  specific distance functions without changing a carrier's instances.
  Positions still start at `n + 1`. Finite oscillation in the bounded
  metric case is persistent separation at a fixed positive scale, with
  a finite upper bound on all pair distances.
- `StrictNest` uses proper inclusion of the closed balls themselves.
  Shrinking radii alone do not ensure proper inclusion. The sufficiency
  argument extracts a cofinal strict subnest or finds a stationary tail.
  The closed-set version uses weak inclusion. `IsMeagre` is related to an
  exact countable union, and the Baire conclusion requires an inhabitant.
- The map `represented` takes Cauchy sequences to their limits after
  embedding in `UniformSpace.Completion`. Its kernel is precisely
  `Asymptotic`. The quotient equivalence, representative distance limit,
  original copy and characterization of new points identify the forms of
  completion without treating equivalent sequences as literally equal.
- `SquareSequences` uses `lp` at exponent two. Finite support is a
  subtype, not a restriction on the length of an array. Factorial
  products use the original distance of each coordinate. The real
  function case uses windows of radius `n + 1` and glues their limits.
- Continuous interval functions use `C(Icc a b, ℝ)`. For the derivative
  distance reuse Chapter 2's `SmoothInterval`, including the one-point
  interval, whose derivative trace is zero. Polynomial incompleteness
  and the integrated-square metric concern nondegenerate intervals
  (`a < b`); on a singleton all traces are constant and the integral
  cannot distinguish them. The root integral from Chapter 1 is the
  pullback of `Lp ℝ 2` distance for Lebesgue measure on the interval.
  The ramps have arbitrary interior transition point, with the exact
  two-integral formula specialized to zero on `[-1,1]`.
- Exercise 10 identifies Chapter 3's metric with Hausdorff distance.
  Take the intersection of **closures** of the successive tail unions.
  In Exercise 11 the analytic function is extended by zero outside the
  open disc solely to represent a function on that disc uniquely.
  `Radius` includes zero and excludes one; `circleAverage` is related
  to the symmetric angular integral with its normalization explicit.
  Exercise 12 uses the corresponding metric in each coordinate, and
  the exact completeness criterion accounts for either factor being empty.

## Chapter 5

- `Separated` requires both cross-intersections with closure to vanish.
  Complete normality of metric spaces gives the equivalent `SeparatedNhds`
  formulation. This does not require a positive `SetDistance`. The
  criterion with disjoint ambient **closed** sets fails for the punctured
  line. It works for closed subsets; Exercise 6 only requires disjointness
  on the subset and works in general.
- Section 40 on printed page 63 defines `DisconnectedBySeparation` using
  two nonempty pieces. `ConnectedIffNoSeparatedSplit` identifies its
  negation with `IsPreconnected`, so the empty set qualifies. `IsConnected`
  adds nonemptiness, needed when asserting existence of a component.
  `LinkedIn` compares subtype points; `Components`
  collects `connectedComponentIn` only at members. `IsTotallyDisconnected`
  restricts preconnected subsets to subsingletons. Products use `WithLp`
  for the sum and quadratic distances and the ordinary pair metric for max.
- Intervals are `OrdConnected` sets of reals. Extended extrema are taken
  in `EReal` after coercion. A half-open interval needs ordered, distinct
  endpoints to be neither open nor closed. Bisection starts at index zero
  (position one) with ordered endpoints; interchange the closed sets if
  needed. A step can retain either endpoint, so the proved bounds use
  `Monotone` and `Antitone`, distinct from the strict Chapter 1 terminology.
  The two zero cuts refute strictness of the update rule alone, not the
  conditional under the impossible hypothesis of a disjoint nonempty
  closed partition of the real line.
- Open components include the whole line. Countability includes finite
  families. In the unit interval `volume.real` measures component length.
  `lengthBand` takes the first reciprocal threshold with denominator at
  least two, so even the whole unit interval belongs to the first band.
  The natural rank counts predecessors; sorting its range enumerates
  infinite families without gaps. A point chosen in each interval orders
  ties, with an all-points comparison. The affine transform of `Real.tanh`
  carries components to components. Isolation uses Chapter 3's ball test.

## Chapter 6

- An `OpenCover` is indexed. The finite and infinite variants count
  distinct members via `Set.range`; a finite selection uses a `Finset`
  of indices. `CompactSpace` and `SeqCompactSpace` have explicit cover
  and subsequence tests. The subset predicates are related to the
  corresponding subtype classes. Relative compactness takes ambient
  closure first. `BolzanoWeierstrass` uses Chapter 3 accumulation.
- `EpsilonNet` uses open balls and internal centers. `MeshRadius n`
  is the reciprocal of `n + 1`. The diagonal selects increasing indices
  within each previous row, not just values in its range. This suffices
  without nested balls. A separate joint selection in a complete space
  gives nested balls with a common center. `FiniteIntersectionProperty`
  tests every finite set of indices, with closedness and infinitude of
  the index type stated separately in the criterion.
- The two-factor metric uses `WithLp 2`. Finite products use `PiLp`
  at two, one and infinity, with the coordinate homeomorphisms comparing
  their open sets. The plane uses two Euclidean coordinates. Exercise 3
  equips Chapter 1's `ExtendedPlane` locally with Chapter 2's chordal
  metric, including the distance to the added point.
- `EquicontinuousFamily` means `UniformEquicontinuous` of evaluations
  indexed by members of the family in `C(Icc a b, ℝ)`. The compactness
  criterion uses the isometric identification with bounded continuous
  functions. Equal subdivisions require `a < b`; sample vectors use
  `Fin k` with coordinate zero for the first cell. A single cell on
  `[-1,1]` with error three suffices for the fixed-mesh counterexample.
- Section 48 sets infinite spaces and subspaces as the standing case.
  Proofs that also hold for finite carriers do not require infinitude.
  Exercises 6, 7 and 8(i) retain nonemptiness where needed for attaining
  extrema and for Chapter 2's real `SetDistance`. Exercise 7 also states
  the result for the extended `Diameter`. Exercise 8(ii) keeps strict
  inclusion separate from ordinary neighborhood separation.

## Chapter 7

- `Mapping` uses inhabited carriers. Images and preimages are set
  operations, not inverse functions. The inverse of an injection acts
  on its range. The twelve properties of section 57 distinguish `⊂`
  from `⊆`. A univalent map is injective on the indicated analytic
  domain and bijective onto its own image.
- Real and complex sequences use `RCLike`. Matrix indices are shifted
  by one in each direction. `MatrixTransform` uses ordered partial
  sums, so conditional convergence is allowed. The mean at index `n`
  averages `n + 1` entries. Sequence distances reuse Chapter 2 and
  `CompleteFor` from Chapter 4. The power exponent may equal one.
- The coefficient sequence starts at **zero**, then uses positive and
  negative frequencies in pairs. `PrintedCoefficientSequence` retains
  the extra factor of pi in the phases. It reads the lower endpoint of
  the odd integral as minus pi, although the scan shows no minus sign;
  the scan loses other small marks on that page. Zero padding to a period of eight and selecting
  every fourth frequency prove square summability without changing
  the formulas. `NormalizedFourierSequence` instead uses period `2π`
  with normalized Haar measure. `PeriodicSquareData` is the L² quotient;
  lifting to the interval and ignoring one endpoint gives the stated
  root mean square distance. This repair is separate from the three
  corrected originals on PDF 93–94.
- `LimitAlongPuncturedSet` excludes the center even at an isolated
  adherent point. The repaired extension criterion uses the neighborhood
  filter pulled back to the dense subtype, including the center where
  present. Thus a point defect is not lost, and isolated values cannot
  be chosen arbitrarily. The oscillation example deletes just zero.
- Topological equivalence compares open sets; uniform equivalence uses
  both center-independent radius controls. Connectedness is expressed
  by `IsPreconnected` except where nonemptiness is required. Polygonal
  joins use reflexive transitive closure of the segment relation. An
  arc is an interval image, not necessarily injective.
- `BoundedMaps` uses the discrete source topology solely to represent
  arbitrary bounded functions with the supremum metric. Continuity
  hypotheses elsewhere use the original metric topology. The first good
  tail uses the least natural index. In the real extension construction
  a missing closed side has gauge one; with both sides nonempty the
  separator is the distance quotient. The initial approximation is zero
  at stage zero. Strict exterior control needs a positive bound.
- Exercise 14 uses continuous real maps on the unit interval, its
  Lebesgue measure and powers starting at exponent one. Exercise 15
  distinguishes ambient continuity from continuity on the subset.
  Exercise 16 indexes the first closed set by zero. Exercise 18 starts
  both orbits at zero, selects strictly increasing positive indices and
  distinguishes a tolerance-dependent fixed base from consecutive
  index differences. The latter give positive return times.

## Chapter 8

- The extended plane is the Chapter 1 carrier. The homography uses
  homogeneous numerator and denominator, including at infinity.
  A quadratic pair can have a repeated member. The affine case keeps
  the identity and translation separate.
- Local maps are total functions with hypotheses and conclusions
  restricted to the stated sets. `ball` is open, `closedBall` closed.
  The orbit at zero steps is the seed, at one step its image.
  `ContractionOn` uses a positive ratio less than one. A zero Lipschitz
  bound may be increased to a positive one. The local power argument
  checks that the original map does not take the power's fixed point
  outside the uniqueness domain. Newton quotients use genuinely
  nonzero denominators, not Lean's totalized division at zero.
- Finite complex columns use `Fin n` and either the function maximum
  norm or `EuclideanSpace`. Spectral energy sums the multiset of
  characteristic roots, not just distinct eigenvalues. A unitary
  change of coordinates isolates one eigenline at a time. Infinite
  rows and columns start at zero. Ordered partial sums express the
  original equations; absolute summability justifies `tsum`. Outputs
  are separately bundled in the bounded and square-summable spaces.
- For initial data the time argument comes first. `window` is closed;
  derivatives there are relative and are ordinary on its interior.
  The strict field estimate is for distinct states. The vector field
  maximum is obtained on the finite-dimensional cylinder before
  reducing the half-width. Order `n + 1` is represented by the chain
  of `n + 1` jet coordinates with a final scalar equation.
- An anchored curve on the unit interval is represented by its
  continuous slope. Its primitive recovers the position isometrically
  for the **derivative** metric, not the position metric. The boundary
  solution includes both pointwise bounds, both zero endpoints and
  one-sided derivatives at the ends. The two smallness inequalities
  give a contraction of an invariant complete closed ball.
- Interval functions carry the supremum distance. Fredholm kernels
  are continuous on the square; Volterra kernels need continuity only
  on the closed triangle. Clipping outside these regions supplies
  continuous extensions for integration, not extra assumptions on the
  data. `IteratedKernel K n` denotes kernel number `n + 1`; operator
  powers start at the identity. The Volterra expansion uses the
  variable upper endpoint for every term.
- The parameter theorem uses common state and parameter balls, with
  uniqueness only in the state ball. Inverse secants exclude equal
  arguments. The implicit system is ordered `(parameter, state)` so
  the second derivative block acts on state increments. Euclidean
  product coordinates are given separately; the equivalent maximum
  product metric describes neighborhoods. Rowwise Rolle witnesses
  may differ; convergence of their evaluation points as increments
  vanish does not require continuous choices.

## Chapter 9

- `AddCommGroup` and `Module` supply the algebra. The scalar laws use
  `RCLike` for the real and complex cases. `NormLaws` is `NormedSpace.Core`:
  no metric is needed to state it. The induced distance satisfies
  Chapter 2's `IsMetric`. `IsBanach` and `IsHilbert` use `CompleteSpace`
  with the norm and inner product structures respectively.
- Real and complex triples use `EuclideanSpace` with coordinates
  `0, 1, 2`. Sequence index `n` represents position `n + 1`. Reuse the
  bounded, power and square spaces of Chapters 2 and 4 and the Chapter 7
  power membership test, including exponent one. In `p144_l03_corrected`
  the summand is the **p-th power** of the modulus. The display without
  that exponent is separately open.
- `IsInnerForm` takes a scalar embedding into `ℂ`. It is linear in its
  **first** argument, so the standard complex example uses `inner ℂ y x`
  for the pair `(x,y)`. The diagonal is real by conjugate symmetry.
  `complexCore` reverses arguments; `realCore` also takes the real part.
  Neither presupposes a norm. For a real scalar action, the stated laws
  permit an imaginary alternating part. The real-part versions of
  Schwarz and its equality criterion apply even then. Dependence means
  failure of `LinearIndependent` for the two indexed vectors, including
  either zero vector.
- Continuous traces on `Icc a b` have their usual uniform norm. Their
  integral pairing is a separate form obtained via `ContinuousMap.toLp`,
  definite on actual traces for `a < b`. `projIcc` only supplies total
  integrands. `IntervalSquareClasses` uses Chapter 4's `intervalVolume`
  and `Lp ℂ 2`; equality and operations on representatives are almost
  everywhere. Every class has a measurable representative. A null
  interval gives one class, unlike the unquotiented continuous traces.
- `IsTopologyFamily` uses a set of sets and `Set.sUnion`, including the
  empty family. Its bridge constructs `TopologicalSpace` with exactly
  those opens. Metrizability compares all opens for a candidate metric
  with those of the given topology. The indiscrete topology on `Bool`
  supplies the nonmetrizable example, without changing global instances.
