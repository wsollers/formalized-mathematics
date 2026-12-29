# Representation

Mícheál Ó Searcóid, *Metric Spaces* (2007). Modules use
`OSearcoid.MetricSpaces.ChapterNN`, `OSearcoid.MetricSpaces.AppendixA`
or `OSearcoid.MetricSpaces.AppendixB`.
Source identifiers and direct PascalCase abbreviations are paired in
the manifest. Helpers do not add coverage. These are uncompiled drafts.

## Chapter 1

- `IsMetric d` packages the explicit laws on a curried real function so
  several metrics can coexist on one type. `metricDist` and
  `definition_1_1_1.toSpace` connect it to Mathlib `MetricSpace`. No
  inhabitant is assumed unless needed. A subset is its subtype; its
  complement is the other summand in the two-anchor extension.
- `Euclidean n` is `EuclideanSpace ℝ (Fin n)`. For competing metrics use
  the raw coordinates `Fin n → ℝ`; their instance distance is the maximum,
  **not** the Euclidean distance. Coordinate 0 corresponds to printed 1.
  `sumDistance` and `squareDistance` also handle dependent products.
  The proof of Q 1.4 inducts over the finite coordinate set. Circles
  and spheres for arc length are in center-relative coordinates, with
  minor arc length defined as radius times the angle in `[0, π]`.
- Counting numbers are `ℕ+`, with `Option.none` for the additional
  infinity point. Polynomial exponents are `ℕ` including zero;
  `Polynomial.funext` justifies using polynomials for polynomial functions.
  The rational prime norm is cast into `ℝ` and uses the matching
  absolute value on scalars. Its incompatibility with the ordinary
  rational scalar norm is recorded separately.
- `uniformGap` uses a real indexed supremum with a separate boundedness
  proof for each pair. This does not require bounded point functions.
  `Pointlike` states nonnegativity explicitly; a zero or a specified
  center supplies nonemptiness. `Isometry` need not be onto; `≃ᵢ`
  represents an onto isometry.
- `IsNorm` tests an explicit length against a specified normed scalar
  field. The basis construction takes the maximum of the coefficient
  sizes together with zero. This preserves the maximum for a nonempty
  basis and gives zero in dimension zero. A choice of basis supplies
  the separate unrestricted existence result.
- For Q 1.7 a missing letter counts as a mismatch; the recursion works
  for any alphabet with decidable equality. For Q 1.13 continuous maps
  have domain `[0,1]`; projecting onto the interval only supplies a total
  integrand to `intervalIntegral`. The endpoint spike uses pointwise,
  not almost-everywhere, equality. The countermodel for ancestry uses
  synthetic depth data, not a reconstruction of historical evidence.

## Chapter 2

- `Diameter` takes its supremum in `EReal` so the empty diameter is
  negative infinity. For nonempty sets, `diameter_nonempty` identifies
  it with the cast of `Metric.ediam`. `upperEnd` and `lowerEnd` also
  use `EReal`, including infinite endpoints. The affine-line distance
  assumes a nonzero normal, expressed by positive squared length.
- `PointDistance` is `Metric.infEDist`. `SetDistance` is an infimum
  over cross-pairs, not the Hausdorff gap (`Metric.hausdorffEDist`).
  All three take values in `ℝ≥0∞`. In particular the infimum over no
  candidates is infinite. `Nearest` requires both membership and actual
  attainment, not merely zero distance to the set.
- `IsolatedPoints` requires membership; `AccumulationPoints` does not.
  Both use the punctured point distance. `accumulation_eq_derivedSet`
  relates the latter to Mathlib. `Subtype.val` transfers subspace
  points to the ambient space. For the real counting and reciprocal
  sequences the natural index `n` represents the printed integer `n + 1`.
- A metric superspace is represented by an `Isometry` into an ambient
  type and the range of that map. Theorem 2.8.3 tests embeddings in
  the same universe, enough to include the Chapter 1 profile extension.
  `nearestFromMinima` also applies to ambient types in other universes.
  Pointlike minima are required on inhabited domains only, respecting
  the book's domain convention. `Option X` models adjoining one point.
- The real-line construction fixes a single candidate before varying
  the error. Q 2.11 proves why restricting the supremum to tolerances
  below half the error is then legitimate: these smaller tolerances
  give the same supremum. Without that independence, approximations
  for each tolerance would not establish attainment by one point.
  The usual and maximum metrics on the complex plane contrast uniqueness
  on the same real axis.
- For Q 2.9–2.10 the index type is finite and nonempty. `productLimits`
  and `productIsolated` install the supplied conserving metric, leaving
  the coordinate metrics unchanged. In the two-coordinate examples
  `cross` omits the origin and `markedCross` includes it. Only the latter
  answers the converse questions with the membership premise intact.

## Chapter 3

- `Boundary` abbreviates Mathlib `frontier`; `definition_3_1_1` gives
  the equivalent two-distance criterion with `PointDistance` from
  Chapter 2. `closure` and `interior` keep their Mathlib meanings;
  `Exterior` is the complement of closure. Subsets of a subspace are
  preimages under `Subtype.val`; images along the same map compare
  relative and ambient frontiers. The empty-boundary criterion alone
  corresponds to `PreconnectedSpace` because the space may be empty.
- The planar curves use `Euclidean 2`, with coordinates 0 and 1. The
  oscillating graph in Q 3.4 uses the displayed positive abscissas, not
  the larger domain mentioned in passing. The distinct negative branch
  is witnessed in `p069_l30_counterexample`. Complex segments use
  `Complex.reProdIm` with imaginary component zero.
- `preCantorSet` starts at the closed unit interval, and `cantorSet`
  is the intersection of all stages; including stage zero changes
  nothing. At stage `n` the lower endpoints are separated by at least
  twice the width, giving gaps of at least one width. Digit index `i`
  means place `i + 1` after the radix point. `Real.ofDigits` admits
  either expansion at a carry; the criterion in Q 3.8 is existential.
- `ReducedThird` uses positive natural exponents and numerators, an
  upper bound of three to the exponent and nondivisibility by three.
  Q 3.9 keeps the Cantor intersection on **both** sides. Its proof
  separates a distinct pair into different branches after finitely
  many steps, and constructs a pair in the reverse direction by
  induction on the grid depth. The digit argument is recorded
  separately, including the restriction to matching extreme tails.
- Q 3.7 uses all self-maps, not just continuous maps, with the uniform
  metric from 1.1.17. Q 3.11 installs the conserving metric only on
  the product. Projecting a complement is distinct from complementing
  a projection. The two negative examples use the Euclidean metric
  on raw coordinate pairs via `p034_l04`, not the default maximum.

## Chapter 4

- `IsOpen`, `IsClosed`, `Dense`, `Perfect` and `DiscreteTopology` are
  related to the book's criteria by equivalences. `IsNowhereDense` and
  `TopologicalSpace.SeparableSpace` are used directly. In Q 4.27 and
  4.30 the dense subset belongs to the **subtype** itself. Ambient
  `IsSeparable` is used only with the metric-space bridge.
- `MetricTopology` records the open family for a specified metric;
  `TopologicallyEquivalent` compares these families, not the distances.
  Halving and compression each differ from the original on nontrivial
  spaces but can coincide with each other. In 4.3.9 `none` is infinity
  and `some n` is the positive integer with reciprocal coordinate `1/n`.
- Relative sets are preimages along subtype inclusion. Their images
  compare relative and ambient openness or closedness. For 4.1.12
  `ambientGraph` keeps both real coordinates. The sine example records
  both the positive branch of Chapter 3 and the punctured-line version.
- Products use a finite nonempty index type and dependent coordinates.
  `ProductTopology` is defined by arbitrary unions of open boxes;
  `boxTopology` identifies it with the usual finite product topology.
  `denseFor` and `separableFor` install the supplied product metric only
  on the product. The plane examples in Q 4.24–4.25 use `p034_l04`.
  The forward projection result requires inhabited factors, not merely
  an inhabited index set. For Q 4.28 the natural index zero denotes the
  first term and `uniformGap` uses the supremum, not the product topology.
- Universal closedness quantifies over isometric copies in the same
  universe, sufficient for `UniformSpace.Completion` and the bridge
  `universalIffComplete`. A tagged sum separates the attached positive
  ray from the original carrier. `Nest` is a nonempty family of nonempty
  sets linearly ordered by inclusion. `Shrinks` uses `Metric.ediam` in
  `ℝ≥0∞` since members are nonempty. The extra point in 4.7.1 is `none`;
  its distance profile is a supremum, proved finite before conversion
  to real distances. `CompactByClosedNests` records the unrestricted
  nest criterion introduced just before the exercises.

## Chapter 5

- `PositiveRadiusOpenBall` and `PositiveRadiusClosedBall` carry a positive
  real radius witness and reduce to `Metric.ball` and `Metric.closedBall`.
  A sphere is the distance level set, not automatically the frontier.
  The split-line and raised-plane examples use subtype distances. Images
  under `Subtype.val` compare those balls with ambient traces.
- `ballFamily` forgets center and radius labels for a supplied distance
  function. The four-point example compares the ranges of balls for each
  fixed radius separately. `LabelledBallsRecoverDistanceByInfimum` uses
  `IsGLB` on positive real radii. For products, `ballBoxes` uses one real
  radius per box on a finite nonempty index type. The canonical product
  distance is the maximum; other product metrics enter via Chapter 4.
- `Diameter`, `PointDistance` and `SetDistance` retain Chapter 2's extended
  conventions. For real radii obtained from `Metric.infDist`, the clearance
  constructions distinguish empty complements and empty opposite sets.
  The plain metric on `Ray` is inherited from the line, so the infinite
  diameter statement for `reciprocalBall` uses the ordinary distance.
- `IntervalMap` contains all self-maps of the closed unit interval.
  `graphGap` is the Chapter 1 supremum metric; `graphTube` is instead a
  subset of the coordinate plane. `interpolate` performs pointwise
  interpolation while retaining the interval codomain.
- Normed-space statements use real convex combinations. In the converse
  problem `UnitShape` lives on an algebraic real module with no chosen
  norm. Its symmetry field means closure under negation. Convexity then
  gives Mathlib's `Balanced`; bounded nonempty `radialTimes` justify
  `sSup`. For a nonempty candidate the gauge supplies a Chapter 1
  `IsNorm`. The illustrated plane shapes use original linear pullbacks,
  not measurements from the picture. `Fin 3 → ℝ` carries the maximum
  norm, `Euclidean 3` the Euclidean norm, and `sumNorm` the absolute sum.

## Chapter 6

- Lean index `n : ℕ` represents position `n + 1`, including the first
  term in every series. `SequenceTail x m` is the image of `Set.Ici m`.
  In `weave`, indices `2*n` and `2*n+1` therefore represent odd and even
  positions respectively. A subsequence uses a `StrictMono` index map.
  Visits count distinct indices, not distinct range values.
- `Filter.Tendsto` at `atTop` represents convergence. `infiniteCore`
  intersects closures along every infinite index set, whereas closure
  of every tail characterizes `subsequenceLimit`. `convergesFor` and
  `cauchyFor` select a particular metric on a fixed carrier. Finite
  products distinguish product topology from conservation; `Cube` uses
  the explicit supremum metric on countably many copies of `Segment`.
- `UpperLimit` and `LowerLimit` apply `Filter.limsup` and `Filter.liminf`
  to the pointwise `EReal` coercion. Tail identities connect them to the
  book's extrema. Escape uses `atTop` or `atBot` on the real line.
  `roots x n` has exponent `1 / (n + 1)`. For positive real series,
  `positiveSeriesByPartialSums` relates `Summable` to ordinary partial
  sum convergence, not to a convention about divergent `tsum` values.
- `approximation` restricts the joined profiles to continuous functions
  on `Segment`. The Chapter 1 area metric uses `intervalIntegral`.
  The inverse square root is interval integrable by the real power
  integral with exponent `-1/2`; changing one endpoint does not affect
  the integral. `extendedArea endpoint` adjoins one function at a time
  as `none : Option Curves`, never an entire family at zero distance.
- The general one-point extension also uses `Option`, with `some` the
  isometric embedding. Closed shrinking tails use Chapter 4's `Nest`,
  `Shrinks` and `commonLimits`. Universal closedness retains its
  original meaning via `universalIffComplete`; the simultaneous
  extension preview uses a dense embedding into Mathlib's completion.

## Chapter 7

- `Bornology.IsBounded` is compared with the Chapter 2 extended diameter,
  including its empty-set value. `Metric.diam` is used for finite real
  estimates on bounded sets. `TotallyBounded` admits either open or closed
  finite covers at each positive scale. Comparisons between metrics pass
  the chosen `MetricSpace` explicitly.
- `ClosedBoundedSets` excludes the empty set. Its distance is
  `Metric.hausdorffDist`, with a separate finiteness proof and a formula
  using the two directed real suprema. The finite nets in Q 7.8 are
  nonempty, so no convention about distance to an empty set is needed.
- `BMap X Y` restricts arbitrary maps by bounded range, not continuity.
  `UniformLimit` requires a finite bound on the errors at **every** index
  as well as convergence of their real suprema. `note_7_7_7` compares
  this with `TendstoUniformly`. Continuous ramps on `Segment` use the
  Chapter 1 integral metric and the isometric inclusion into `BMap`.
  Positive indices start at `n + 1`; derivative values in Q 7.12 use
  `HasDerivWithinAt` on the closed interval, including the endpoints.
- `lp` with exponents infinity, one and two supplies the sequence
  spaces. The two convergence subspaces use inherited supremum distance.
  `unitVector` and `p139_l24` identify the coordinate spikes exactly.
- `NearestPointProperty` uses the Chapter 2 convention: the empty
  space qualifies; pointlike minima are tested only on inhabited domains.
  Superspaces are represented by isometric copies. The equivalence with
  `ProperSpace` is proved, not assumed. Projection within a single Hilbert
  space is weaker. Q 7.23 inducts on a finite spanning family, skipping
  dependent generators; the scalar field is proper, covering both the
  real and complex cases. The induction does not use norm equivalence.

## Chapter 8

- `ContinuousAt`, `ContinuousWithinAt`, `ContinuousOn` and `Continuous`
  distinguish continuity at a point of the ambient domain, relative
  continuity and continuity of restrictions. An ambient representative
  of a partially defined function is tested only on its specified set.
  `PuncturedLimit` requires an accumulation point as well as `Tendsto`
  within the domain with the point deleted.
- `GoodRadii` uses strict ball membership. The monotonicity statement
  takes an extended supremum. `radiusRatio` uses the real supremum for
  bounded, inhabited radius sets and zero for an infinite supremum;
  claims about its limiting behavior use positive tolerances. The
  staircase uses overlapping closed dyadic bands with agreeing endpoint
  values. For the isometric example, a point at the stated radius is
  an explicit sufficient condition for sharpness.
- `IsOpenMap` and `IsClosedMap` keep the codomain, including for a
  restriction. The inverse of an injection has domain `Set.range f`.
  `Plane` is Euclidean; binary products compare a specified metric's
  opens to the ordinary product topology, and finite families use
  `definition_4_5_2_metric`. Metric superspaces use isometric copies.
- `ContinuousPart` is a subset of Chapter 7's `BMap`. A sequence on
  the positive integers is indexed by `n + 1`, with `none` reserved
  for the extra point in `CountingWithInfinity`. The inverse metric
  is local to the extension argument. The bounded-range field in
  `Convergent` imposes no further restriction (`p161_l15`).
- Q 8.7 uses nonempty order-connected intervals, including singletons.
  The range and graph assertions of Q 8.8 are distinct. Q 8.23–8.25
  use derivatives within the closed interval at its endpoints. The
  differentiable subspace inherits **only** the function supremum
  metric, not a norm involving derivatives. Q 8.24 uses
  `TendstoUniformlyOn` and the interval fundamental theorem of calculus;
  on a singleton `HasDerivWithinAt` does not assert uniqueness.

## Chapter 9

- `UniformContinuousOn` uses two inputs in the subset. In contrast,
  Theorem 9.1.5 requires continuity on the entire ambient space.
  `CompactSpace` agrees with boundedness plus Chapter 7's
  nearest-point property. A proper subspace here means one satisfying
  `ProperSpace`, not necessarily a strict subset.
- The Cantor parametrization concatenates finite covers of radii
  `reciprocal n = 1/(n+1)`. Positions start at zero, and repeated
  balls retain their positions. `Real.ofDigits` assigns ternary digit
  two to membership and zero otherwise. The modulus belongs to the
  inverse on the image, not to the membership encoding.
- The chapter's Lipschitz constants are positive reals; `controlsOn`
  restricts both inputs. The self-map definition of strong contraction
  permits zero as well. Q 9.9.3 separates the literal all-pairs
  quantifier from strict decrease on distinct pairs. Iteration uses
  `Function.iterate` and includes the identity at index zero.
- Conserving product metrics use `definition_1_6_2` and a local metric
  instance. Q 9.6 uses a one-factor product of the positive ray,
  with the metric pulled back along inversion. Q 9.8 uses isometric
  embeddings, not necessarily surjections. Q 9.9 inverts only on the
  range and does not assume continuity of the forward map.
- Linear maps use `RCLike` scalars. Area is the signed interval
  integral on `C(Segment, ℝ)`, using the earlier clamping convention.
  Interval derivatives are within the interval, including endpoints.
  Q 9.10 uses `BMap` for the original functions and Mathlib's bounded
  continuous maps for evaluation on the family, so even the empty
  family is allowed. Q 9.12–9.13 retain Chapter 7's `UniformLimit`.

## Chapter 10

- `CompleteSpace` is the common side of five equivalences. A subset
  uses `IsComplete`, a nest uses Chapter 4's `Nest` and `Shrinks`,
  and shrinking sequences use extended diameters to include unbounded
  initial sets. Sequence index zero represents the first printed term.
  In the dyadic extraction, index zero of the index sequence denotes
  the initial seed, before the first tail choice.
- The Hausdorff space uses Chapter 7's `ClosedBoundedSets` and its
  isometric embedding in `TopologicalSpace.Closeds`. Supremum metrics
  use `BMap` and `ContinuousPart` on inhabited domains; Mathlib's
  bounded continuous maps also handle the empty domain. The dual is
  the real continuous linear map space with the operator norm; open
  unit ball restriction is an isometry. `nullSequenceSpace` bundles
  Chapter 7's null sequences as a real submodule. Its dual identification
  uses the series pairing, finite sign vectors and sup-norm convergence
  of the truncations. Q 10.16 uses real `lp` at 2.
- Exact real bounds are `IsGLB` and `IsLUB`, not attainment claims.
  They require nonempty real ranges. Tietze stage zero represents the
  first correction. The closed Cantor subset retraction has a separate
  nearest-point construction with ties resolved by reduced ternary
  numerators. Fractal plane coordinates use the maximum distance;
  the fern family and its union are distinct maps.
- `StrongContraction` permits factor zero; `Function.iterate` starts
  at the identity. Displayed cosine decimals use a half-unit rounding
  tolerance, estimated via the real part of the exponential series.
  Q 10.12 uses `C(Icc 0 r, ℝ)` and clamps the
  integrand outside its domain. Q 10.13 keeps the squared formula;
  a separate statement treats the unsquared map of Q 9.14.
- `Profile X` carries point functions and virtual profiles with the
  supremum distance. The literal enlargement of the carrier is represented
  by a tagged sum to keep the original points distinct from the added
  functions. Q 10.15 transports addition and scalar multiplication from
  `UniformSpace.Completion` and proves compatibility with the given
  metric and original embedding, without presupposing linear structure
  on an arbitrary completion.

## Chapter 11

- `PreconnectedSpace` and `IsPreconnected` include the empty space
  and empty set. `Bool` is the two-point discrete test space. The
  intermediate value statement uses Chapter 2's extended real bounds.
  `Chained` means finite reachability between family members under
  nonempty overlap, allowing zero steps for identical members.
- `Component` means maximal by inclusion, so on an empty carrier the
  empty set itself is a component. For inhabited spaces these are
  exactly the sets `connectedComponent x`. `AllComponentsAreSingletons`
  is equivalent to `Nonempty X ∧ TotallyDisconnectedSpace X`. In
  Q 11.5 the closed obstacle is treated as a closed subset of the real
  line (the ambient unit interval is closed), and `connectedComponentIn`
  gives the component of a specified complementary point.
- A path is a map in `C(unitInterval, X)` or its endpoint-indexed
  `Path`. Pairwise `Joined` and `JoinedIn` preserve the empty cases
  without adding the nonemptiness required by `IsPathConnected`.
  Chapter 3's Euclidean `Plane` is used for the sine graph and cusp.
  The unbounded branch in 11.8.3 and the truncated branch of Q 11.8
  have separate closure statements.
- `DeletedThird` starts with the central gap and iterates the two
  outer-third embeddings. Its enumeration uses zero-based naturals.
  Agreement, surjectivity and continuity on each closed gap are
  distinguished from continuity on the whole interval. A compact comb
  in the real product metric shows why the latter need not follow.
  The square-filling path instead extends both real coordinates and
  clamps them to the unit interval.
- A polygonal connection with `n` edges uses the first `n + 1` entries
  of a vertex sequence, indexed from zero. Zero edges encode a
  one-vertex connection. The finite reachability formulation is proved
  equivalent for points in the set. Segment containment uses only the
  real module structure; normed topology enters the path construction
  and open-set criterion.

## Chapter 12

- `CompactSpace` and `IsCompact` are linked to the book's bounded
  nearest-point criterion, the latter property alone corresponding to
  `ProperSpace`. `OpenCover` uses ambient opens; the finite intersection
  test quantifies over **nonempty** finite subfamilies. Compactification
  by a metric extension requires an isometry, unlike the topological
  embedding into the Stone–Čech compactification.
- Extended distance handles the empty complement. Real supremal
  clearance is used only when each member of the cover is proper.
  A uniform cover radius need not equal the sharp minimum.
- A compact neighborhood contains an open neighborhood. The ball tests
  use positive radii. For families of maps, evaluation is bundled in
  `S →ᵇ Y` because the point evaluations on `S` are continuous; its metric
  is the same supremum metric as for bounded maps without continuity.
  Finite evaluation codes avoid choosing a different subsequence at each
  tolerance and treating it as a single Cauchy subsequence.
- `PrefixLength` is extended metric variation on a closed prefix of
  `unitInterval`; `PathLength` takes the full interval. Partitions use
  `n + 1` vertices for `n > 0` edges, may repeat vertices and extend
  constantly beyond the last vertex when needed. `distanceRun` uses
  real variation only with a finiteness hypothesis in the length
  arguments. The infimum over paths retains infinite lengths. Pushing
  partitions through the normalized clock gives the missing lower bound
  in 12.9.7, including clocks with constant stretches.
- The exterior-disc example uses paths in the complex plane whose
  values all have norm strictly greater than one. After normalizing
  speed, a small interpolation toward the straight chord stays in
  the exterior by compactness and reduces the speed bound. This
  proves nonattainment without presupposing an exact infimum.
- Example 12.9.4, printed p. 218 (PDF 234:15–28), gives the sharp
  value without a proof. `example_12_9_4_infimum` takes `pathInfimum`
  in the exterior subtype. Folding angles across the real axis allows
  either route and any backtracking. The endpoint distances are at
  least `√3` each; for angular steps `h` the intervening chords cost at
  least `sin h` each. `Real.sin_ge_sub_cube` gives the limiting lower
  bound. For the reverse inequality the two contact points move radially
  to radius `r > 1`. The segments and arc have speed at most `r` over
  total time `π/3 + 2√3`, so Q 12.15 applies after rescaling to `[0,1]`.
- Normed dimension results use `RCLike` for the real and complex fields.
  `PowerNorm` uses a real exponent on ordinary `Fin n → ℝ` tuples, even
  below one; the supremum case uses the existing product norm. `Memℓp`
  and `lp` use extended nonnegative exponents and zero-based indices.
  Harmonic roots and reciprocal logarithms have harmless initial zero
  entries using Lean's total inverse. The surviving coordinates in
  12.11.1 are those with **nonzero** interpolated value. The answer
  to Q 12.24 requires distinguishing these from their complement.
- Example 12.11.4, printed p. 224 (PDF 240:52–56), cites the duality
  assertion without proof. `p240_l53` supplies one: `lp.dualPairing`
  gives the contraction for `q = p/(p−1)`. Testing a functional on the
  signed `(p−1)`st powers of finitely many coefficients gives the reverse
  norm inequality. Since `q` is finite, agreement on the coordinate
  vectors suffices for equality on all of `ℓᵠ`. Completeness in `p240_l52`
  remains independent of this argument.

## Chapter 13

- Metric comparisons use explicit source and target instances. A
  stronger source admits a continuous, uniformly continuous or
  Lipschitz identity into the target. `TopologicallyEquivalent` is the
  Chapter 4 equality of open families. Space equivalences instead allow
  any bijection; `Homeomorph`, `UniformEquiv` and two positive bounds
  on an `Equiv` distinguish the three cases. Subsets carry induced
  metrics. Connectedness still includes the empty set.
- The counting numbers start at zero in Lean: the discrete ball
  centered at the first index is centered at zero. The series uses
  weight `2⁻⁽ⁿ⁺¹⁾` at index `n`. Whole-space members have constant zero
  clearance cost. A geometric majorant controls the compressed sum;
  the uncompressed reciprocal series is treated separately. Complete
  metrizability is expressed by a homeomorphic complete copy and by
  a countable intersection in any isometric dense completion.
- Finite products use a nonempty finite index type. The estimates
  retain exact coordinate distances only for conserving metrics;
  the comparison results specify when uniform equivalence suffices.
  Real or complex norms are explicit `IsNorm` witnesses over `RCLike`,
  converted to normed structures locally for linear map theorems.
- In Q 13.9 a puncture distinguishes the line. To distinguish the
  plane, encode two coordinates by a complex number and compare
  images of opposite points on a cap in the higher-dimensional space.
  A continuous logarithm of a nowhere-zero difference would violate
  the antipodal condition on the unit circle. Q 13.12 uses Chapter 12
  variation, taking the extended infimum before passing to real
  distances under the hypothesis of a finite path for every pair.

## Appendix A

- `ProofFromAssumptions` expresses truth preservation for indexed
  hypotheses in any situation. Its proof is a Lean term, not a new
  syntax of derivations. The connectives are those of `Prop`, with
  classical reasoning where needed. `SufficientFor P Q` means `P → Q`;
  `NecessaryFor P Q` reverses that arrow. The minimum-arrow argument
  concerns direct comparisons between three labels, not the cost of
  arbitrary proofs.
- Bounded quantifiers use `Set` membership, with no nonemptiness
  convention. Population and paint examples are conditional deductions,
  not empirical assertions. Colors are single-valued and the relevant
  inequalities between colors are explicit.
- `Int.leInduction` maintains all the assertions on `[start, k]`, not
  only the last one. A rational countermodel to the same successor rule
  and a predicate failing just past any chosen integer prefix illustrate
  why the domain and the inductive step both matter.
- The conclusion of `Exists.elim` does not depend on the local witness.
  `Classical.choose` fixes one without uniqueness. To illustrate the
  distinction between existence and an algorithm, the draft constructs
  a total Boolean answer function for every partial-recursive program at input
  zero. `ComputablePred.halting_problem` excludes every computable answer
  function, not the existence of a mathematical function.

## Appendix B

- Ordinary subsets use `Set X`. For nested membership and the absence of
  a universal set, `ZFSet` allows the same object to be a set and an
  element. Complements are relative to the specified ambient set.
  A relation is a set of ordered pairs; a single-valued graph determines
  a function on its actual domain, not an arbitrary larger type.
- `ℕ+` indexes the counting numbers. A length `n` tuple uses `Fin n.val`,
  shifting printed index `i` to `i - 1`; dependent products use `Set.pi`.
  Ordinary sequences and partial sums use the same shift to `ℕ`. The
  factorial recurrence instead has an explicit initial value at zero.
- `WellOrderedByMinima`, `EnumerativelyOrdered` and
  `OrderCompleteForNonemptyBoundedSets` separate three order properties.
  The enumerative condition forces each closed bounded interval to be
  finite: a least bad right endpoint would have a predecessor in the
  interval. Counting intervals on each side of a fixed origin then
  distinguishes points.
- Extended endpoints use `EReal` and Chapter 2's `lowerEnd` and `upperEnd`.
  Partial addition and multiplication return `none` for opposite infinite
  summands and zero times infinity. A real interval is nonempty and
  order-connected; a singleton is an interval, the empty set is not.
- Chains use Chapter 11's reflexive transitive closure of overlap, plus
  nonemptiness of the family. A path of length zero permits a singleton
  family containing the empty set. Axis copies use Chapter 1's `Slice`;
  replacing the first `m` coordinates means replacing exactly the indices
  whose zero-based values are less than `m`.
- Cardinal comparisons use embeddings and equivalences. Continuous
  real-valued functions on `[0,1]` are determined by countably many
  samples, while constant functions embed `ℝ` in that function space.
  The choice principles use sequences of inhabited sets and serial
  graphs. A dependent path can start at a later index; finite selection
  fills the omitted prefix. For the other construction, countable choice
  selects rows of increasing finite length, then a least unused entry
  supplies each new term. Neither argument is a model of choice-free ZF.
- The algebra laws require no multiplicative identity. Closure uses
  `Submodule` and `NonUnitalSubalgebra`. Copies use order, ordered-ring
  or linear equivalences as appropriate. Minimal spanning sets are
  identified with independent spanning sets; the empty basis is allowed.
- Evaluation embeds `ℝ[X]` in the real function algebra. Degree `⊥`
  belongs to zero, and `degreeLT ℝ (n + 1)` includes degree `n`. Only a
  positive bound admits the square counterexample. Coefficients live in
  `ℕ →₀ ℝ`, not `ℕ → ℝ`: the monomial basis is countable, whereas the
  full sequence space has at least continuum rank. In bounded degree,
  the coordinates are indexed by `Fin (n + 1)`.
