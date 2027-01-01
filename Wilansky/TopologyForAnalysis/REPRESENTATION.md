# Representation

The source namespace is `Wilansky.TopologyForAnalysis.ChapterNN`. Each
inventory declaration has a direct PascalCase abbreviation. Helpers and
aliases do not count as extra source items.

## Chapter 1

- A type is the ambient space. Its subsets are `Set X`; collections can be
  sets of sets or indexed families. The book's inclusion symbol allows
  equality; its **proper** subset must also be nonempty. A meet at a point
  does not imply uniqueness. For `(a,b]` the literal union with `{b}` is
  retained and identified with `Ioc` only for `a < b`.
- A function's designated target is its codomain, not its actual image.
  `Equiv` bundles a map and its two-sided inverse. Problem 1.1.11 keeps
  the given return map as a fallback, not as a presumed inverse. Without
  any return map an injection from the empty type to a singleton would
  fail that implication. Empty intersections equal the ambient universe.
- Positive integers and sequence indices are `ℕ+`. The exponent greater
  than two is a natural number. The small-base bound uses a direct
  comparison with the next power, not a general impossibility theorem.
  Countability uses `Countable X`, equivalently `Set.Countable` on a
  subtype, and is related to a finite carrier or an equivalence with `ℕ+`.
- `RealSpace n` is `EuclideanSpace ℝ (Fin n.val)` for positive `n`.
  Coordinate `i` in Lean represents printed coordinate `i+1`. The maps
  to one coordinate and to ordered pairs are equivalences of carriers,
  not norm identifications with a product sup norm. Zero extension uses
  the initial segment inclusion. Dot products are real inner products.
- The decimal hint uses a bijective change of coordinates from the line
  to `[0,1)`, not truncation to the fractional part. The selected decimal
  expansion has no tail of nines. The alternating decimal with nines in
  the second stream witnesses failure of surjectivity. Schröder–Bernstein
  combines the shuffle injection and the horizontal axis inclusion.
  Binary sequences use `Bool`; the real embedding reindexes them and
  uses ternary weights. A cardinal inequality records both directions
  of the injection test.
- A reversed `Icc` is empty under the literal interval definition, so
  it can be adjoined without changing a union. The corrected partition
  problem uses nonempty pieces, allowing singletons. Their left endpoints
  would form a densely ordered set containing the supremum of a
  nondecreasing sequence escaping every listed endpoint. This rules out
  a countable partition with two or more pieces.
- Plane figures use ordered real pairs. The L's have two unit segments
  extending in the positive coordinate directions. `ContainsT` allows
  more than a straight T: a continuous graph with a stem leaving from
  an interior point to one side. A straight crossbar is an affine graph
  after swapping axes if vertical, and reflection puts the stem below.
  A rational interval bounds the first stretch of the stem. Another
  rational interval and level separate its tip from the bar. Two figures
  with the same data must intersect by intermediate values. Straight
  T's spaced three units apart realize the countable bound.
- The forbidden shifts are pairwise differences, **not** a set difference.
  For sequences, choose a shift for each coordinate projection.
  Algebraic structures are standard Mathlib instances, with
  `Multiplicative` only to state one common group property.

## Chapter 2

- `IsTopology` uses a family of subsets, including the empty set separately
  from the nonempty-union axiom. `OpenFamilyCharacterization` connects
  this to `TopologicalSpace`. Mathlib orders topologies by reverse
  inclusion of opens, so `FinerThan first second` means `first ≤ second`.
  Thus `⊥` is discrete, `⊤` indiscrete. Nonstandard topologies are local
  instances or explicit arguments, never global replacements.
- `TopologyCount n` counts **labeled** families on `Fin n`, not spaces
  up to homeomorphism. Finite subsets and families use `Finset`. Decoding
  is bijective, and the finite union/intersection test is equivalent to
  the family axioms. Complement stability expresses equality of the
  open and closed families. Numerical proofs through three points use
  `decide`. For the note to §2.1 Problem 201 (printed p. 12, PDF 32,
  lines 25–26), `p032_l25_four` splits a family into opens containing a
  fixed point and opens omitting it. Each half is closed under binary
  unions and intersections. In a mixed pair the union must belong to the
  first half and the intersection to the second. `Finset.card_bij'`
  identifies the resulting count with `TopologyCount 4` before the
  kernel checks the finite enumeration. More generally, `countByPoint`
  transports a decidable condition on the whole family along this
  bijection. Chapters 4 and 5 test separation of distinct points and
  absence of nontrivial clopen sets **after** reuniting the halves.
  For five to seven points `count_eq_preorderCount` sends a family to the
  relation "every member containing `x` contains `y`", whose inverse
  takes upper sets. `preorderCount true` adds antisymmetry, which is T0.
  Relations are Boolean matrices; rows are natural-number bit masks only
  inside the kernel computation. For seven points a table lists
  five-point relations up to relabeling; distinct keys and the proved
  five-point count show that it omits none.
- Wilansky's **semimetric** is a nonnegative symmetric real function
  satisfying the triangle inequality and vanishing on the diagonal.
  Distinct points may have distance zero. The unbundled predicate
  `IsSemimetric` gives a `PseudoMetricSpace` via `asSpace`; the stronger
  `IsMetric` adds separation. `IsometryInto` requires injectivity, since
  Mathlib's `Isometry` alone allows collapse on a pseudometric domain.
  `IsometryOnto` also requires surjectivity.
- `Cell`, `Disc` and `Circumference` correspond to `Metric.ball`,
  `Metric.closedBall` and `Metric.sphere`, with arbitrary real radius.
  Diameter uses `Metric.ediam` to allow infinity. Real point and set
  distances use `Metric.infDist` and an infimum over a product of subtypes.
  The real empty infimum is totalized at zero; use `Metric.infEDist`
  for a closure test including the empty set.
- `DistanceTopology` tests all points with **incoming** cells (`d y x`
  at center `x`), so §2.3 Problem 106 remains meaningful without symmetry.
  Stronger distances induce finer topologies; equivalence compares
  topologies, not uniform structures or numerical bounds. A reciprocal
  indexed by `n : ℕ` means `1 / (n+1)` and enumerates all positive
  reciprocals. The integer natural metric is the real absolute difference.
- Plane subsets use real pairs and the ordinary product topology.
  For topology alone, rectangular neighborhoods suffice. Problem 2.3.202
  instead uses explicit Euclidean length inside the directed gap; curves
  are boundaries of compact centrally symmetric convex sets with interior.
  Open intervals in the disjoint decomposition may be unbounded; they
  are represented by open order-connected sets.
- `DeletedNeighborhood` excludes the center and becomes a neighborhood
  after reinsertion. `AccPt` and `derivedSet` require a distinct witness,
  while closure need not. In the three-point example the points are
  numbered 0, 1, 2; only the whole space is open around 2. Both derived
  set and closure are given to disambiguate cluster terminology. A
  perfect set need not be inhabited.
- A local base need not consist of opens; a global base must. The
  subbase construction includes the empty finite intersection, equal to
  the entire space. `RightHalfOpenTopology` uses `Ico`, i.e. left endpoint
  included. `ZeroDimensional` asks only for a clopen base, with no extra
  separation hypothesis. For §2.6 Problem 201(b) the inclusive and
  exclusive rational-coordinate conditions are distinguished explicitly.
- Arithmetic progressions have an integer index in both directions and a
  nonzero integer step. Allowing step zero as a generator would introduce
  all singletons and invalidate the nonclosed-union argument. Positive
  primes are `Nat.Prime`, including two, cast into the integer carrier.

## Chapter 3

- `Sequence X` has index `n : ℕ` standing for positive integer `n+1`.
  `RealThresholdForEventuality` translates real cutoffs to natural
  tails. Subsequences use `StrictMono` reindexings. Sequence, filter
  and net limits name a point; the three uniqueness predicates add a
  separate condition. Equality of convergent filters without specifying
  their limits is a weaker test.
- `FirstCountableAt` means countable generation of the neighborhood
  filter. `ClosureSequential` is `FrechetUrysohnSpace`; it is stronger
  than `SequentialSpace`. The reciprocal-tail line tests ordinary
  neighborhoods away from zero and eventual containment of positive
  reciprocals at zero. The compact T4 example uses ultrafilters on the
  naturals; alternating disjoint layers of basic sets show that every
  convergent sequence is eventually constant.
- The density count uses `Finset.Ioc 0 n`, excluding the special point.
  The measure variant requires null complement at the special point;
  accumulation there is equivalent to nonzero mass away from it.
  In the fan, a neighborhood omits finitely many points **in each**
  block, not necessarily finitely many in total. The dyadic blocks
  enumerate positive odd multiples of each power of two. The other
  construction uses `Option ℕ+`, with `none` the added point.
- A convergence rule need not come from a topology. The four laws of
  §3.1 Problem 206 are distinct predicates; subsequence stability already
  gives a closed-set construction. For Problem 207 the functions are
  actual measurable real functions, not equivalence classes modulo null
  sets. The proofs use any finite measure space, including the unit
  interval with length measure.
- `IsProperFilter` corresponds to `Filter` with `NeBot`. Larger families
  are **smaller** in Mathlib's filter order, so convergence is `F ≤ 𝓝 x`.
  A filterbase is nonempty, has nonempty members and refines pairwise
  intersections. `DirectImages` takes the raw family of images; the
  filter it generates is `Filter.map`. These are not interchangeable
  for nonsurjective maps. Subspaces use subtypes with induced topology.
  Duplication uses `Option X` with `some x` and `none` the two copies.
- The book's poset is a `Preorder`, not a `PartialOrder`. Directedness
  alone is pairwise; net indices additionally have `Nonempty`. Chains
  compare distinct elements strictly, excluding mutual ties in a preorder.
  The sibling examples use distinct people with a shared parent, making
  the required existence of a sibling pair explicit. Words are lists
  over `Fin 26`, ordered lexicographically with the least letter numbered
  zero. In §3.3 Problem 201 the infima are ambient, including that of
  the empty family. Problem 203 gives a full `OrderIso` in addition to
  recording the book's injective monotone map convention.
- Nets use `atTop`, including the threshold itself. For a filterbase,
  later indices mean **smaller** sets. An associated net chooses one
  element per member. A canonical index stores both the member and
  any point of it, comparing only members. This recovers the generated
  filter exactly, whereas a selection may strictly refine it. Upper
  and lower limits are predicates on finite real candidates, not
  totalized extrema.
- Partitions of `[0,1]` are finite subsets containing both endpoints.
  The Riemann value uses an independent mesh test over all admissible
  tags. The net uses **refinement**, with arbitrary tag choices for each
  partition. Sawtooth indices instead include *all* finite subsets.
  Summing triangular tents on adjacent gaps gives the value zero outside
  their union, including the empty and singleton cases.
- The Fréchet series starts with weight `1/2` and compresses nonnegative
  coordinates by `r/(1+r)`. Complex division is required to be defined
  eventually, not just totalized. In the scalar-action problems the
  scalar field has its usual topology; the vector carrier has an
  independent topology with no continuity assumptions unless specified.
  For §3.5 Problem 103, opening `[0,1]` itself is an extra generator,
  distinct from the literal exterior-singleton refinement.

## Chapter 4

- `RegularSpace`, `NormalSpace` and `CompletelyRegularSpace` do **not**
  include closed points. The equivalences for T3, T4 and Tychonoff
  (`T35Space`) explicitly add T1. Symmetry is `R0Space`. The finite
  kernel order puts `x` below `y` if every neighborhood of `y` contains
  `x`; the equivalent closure test reverses the arguments. Counts use
  labeled families on `Fin n`, filtered by the T0 distinction test.
- Neighborhood separation is disjointness of the two set-neighborhood
  filters. Complete separation uses a continuous real function bounded
  between zero and one with values zero on the first set and one on the
  second. A bump at a point puts the point on the **one** side. A zero
  set here is a property of a subset witnessed by a continuous function,
  rather than the zero fiber of a supplied function as in Chapter 1.
- In the grid, isolated cells join countably many row ends to uncountably
  many column ends. Each end sees all but finitely many cells on its arm.
  Clopen arms need not glue to a normal space. Alternating rows separate
  by opens but not by a real function. In the tower, adjacent levels
  share columns, and neighborhoods of the final point include every
  sufficiently high level. This gives the separate T3 versus Tychonoff
  comparison.
- Function limits use the full neighborhood filter, including the point.
  Net tests use directed nonempty preorders; the canonical net of a
  proper filter suffices for the reverse implication. An embedding into
  a space need not be onto. Retractions land in the actual subtype and
  fix each of its points. Baire class one uses ordinary pointwise limits;
  lower semicontinuity allows positive but not negative infinity.
- Continuous real function rings use `C(X,ℝ)` with pointwise operations.
  For the T3 comparison take ultrafilters on the finite subsets of
  `Set ℕ`. The smaller space consists of the images of one fixed free
  ultrafilter under all sequences. It contains all principal points.
  Unbounded values there would give a sequence diverging along that same
  ultrafilter; bounded values extend via a compact interval. Restriction
  is therefore a ring isomorphism. Finite truncation encodes every
  family of subsets of the naturals in the larger space.
- Uniform net convergence uses the extended supremum of pointwise
  distances, so no prior global bound is needed. Dyadic levels include
  both endpoints; entry values are infima inside the final open and one
  outside. The nested opens are obtained from a continuous separator,
  while the entry-value continuity proof uses only nesting and openness.
- Zero gap means pairs at arbitrarily small positive distances. Thus
  empty sides are not at zero gap, in contrast to the totalized real
  `Metric.infDist` convention in a distance ratio. The non-u discrete
  metric extends the exact positive reciprocal distances by giving each
  remaining point a separate discrete coordinate. Alternating terms
  then form disjoint closed sets at zero gap.

## Chapter 5

- `Homeomorphic X Y` means `Nonempty (X ≃ₜ Y)`. Homeomorphisms onto
  images use actual subtypes. Continuous bijections between subsets in
  Problem 5.1.206 pair `ContinuousOn` with `Set.BijOn`; no continuity
  away from the source subset is required. The topology order in Lean is
  reversed: smaller means finer. The semimetric convention remains
  `PseudoMetricSpace`, with injectivity required of an isometry.
- Connectedness allows the empty space, hence `PreconnectedSpace` and
  `IsPreconnected`. Separation of two subsets is mutual avoidance of the
  other's closure. Finite topology codes from Chapter 2 are filtered by
  the clopen test and, for the restricted count, by T0 distinguishability.
  Complementing every member acts on whole families, not on point labels.
- Problem 5.2.114 uses a continuous complex logarithm on the plane and
  compares antipodal values on a circle. The planar line-removal hint is
  recorded separately; the proof does not assume a general result on
  complements of embedded lines.
- Problem 5.2.206 uses the closed Euclidean disk in product coordinates.
  Three oscillating graphs are strictly ordered on the open interval.
  Selected limit points on the vertical axis join the outer graphs to
  one another and the middle graph to a segment on the left.
- The coprime-progression space uses positive integers; an index of zero
  selects the initial term. The tangent-disk construction uses the closed
  upper half-plane, ordinary neighborhoods above its edge, and at the edge
  an open tangent disk together with its point of contact. D-separability
  concerns **closed** discrete sets. The continuum hypothesis is an
  explicit extra premise only in the corrected countability statement;
  the tangent-plane non-normality argument does not use it.
- In Problems 5.3.4 and 5.4.114 the prescribed forms of opens govern
  nonempty opens; the empty set is open by the topology axioms.
- Compactness and countable compactness carry no separation assumption.
  `CompactSetsClosed` is KC and `Pseudofinite` says compact subsets are
  finite. `LocallyCompactSpace` requires arbitrarily small compact
  neighborhoods. The comparison on p. 84 uses compact neighborhoods and
  open neighborhoods with compact closure, in both the single-neighborhood
  and neighborhood-basis formulations. Adjoining one point to the
  rational subspace yields a compact T1 extension without imposing
  Hausdorffness on the extension.
  Problem 5.4.203 counts accumulation points **in** the example subspace;
  its ambient closure has many more.
- Character and the book's point weight are cardinal infima over local
  bases and families of opens with singleton intersection, respectively.
  The latter permits the empty family. On a singleton this gives zero,
  while a neighborhood base must be inhabited.

## Chapter 6

- The book orders topologies by inclusion of their opens. Mathlib's
  order is reversed: `t ≤ u` says `t` is **finer**. Thus `SupTopology`
  uses `⨅`, a binary join uses `⊓`, and common opens use `⊔` or `sSup`.
  `WeakBy` is `TopologicalSpace.induced`; `WeakFamily` takes the join
  of these pullbacks, with different target types allowed. A simple
  extension adds just one open generator.
- Product points are dependent functions. Projection is evaluation,
  the ordinary product has finite-support basic boxes, and `BoxTopology`
  permits unrestricted open sides. Surjectivity of projections and
  inheritance by factors use inhabited factors; axes use a chosen tuple.
  The finite support in a neighborhood may include coordinates whose
  projection of the whole open set is full. Countably many coordinates
  use `ℕ`, the first position being zero.
- `QuotientTopology` uses `TopologicalSpace.coinduced` along an onto
  map. `IsQuotientMap` includes surjectivity. `Quotient` handles setoids;
  `Quot` takes generating seam pairs, including both pairs of sides at
  a corner. The interval wraps via `AddCircle` with period one. The
  cylinder has coordinates in `(ℝ × ℝ) × ℝ`; the torus has two circle
  coordinates. Disks are closed complex unit balls and `Circle` is the
  boundary. The projective disk identifies boundary antipodes. An odd
  radial homeomorphism carries the rectangle boundary to the circle;
  adding reversed pairs to the generating seams preserves the quotient.
  For the sphere-to-plane problem the sphere is the locus
  `‖z‖² + t² = 1` in `ℂ × ℝ`. The target of a pseudo-open map supplies
  the neighborhood filter, not the subtype topology on its range.
- In the countable power problems the irrational line is the subtype
  `IrrationalNumbers`, distinct from the closed `unitInterval`. The
  integer code uses nested partitions by nonempty clopens of decreasing
  diameter. Their ambient closures exclude each listed rational in turn,
  so completeness of the **real** line suffices. The countable metric
  classification instead refines paired clopen neighborhoods while
  preserving finite matches in both directions.
- The symmetric identification and the zero-distance identification
  use `SeparationQuotient`. Connectedness without an inhabitedness
  condition is `IsPreconnected` or `PreconnectedSpace`. The graph is
  in domain–codomain order. A continuum-sized index set is represented
  by `ℝ`. For nonnormality of the discrete natural power, a reindexing
  reserves coordinates for vertices and ordered pairs. Distinct edge
  marks on monochromatic pairs define disjoint closed sets whose
  projections agree somewhere on every countable set of coordinates.
  This argument uses no continuum hypothesis.

## Chapter 7

- `CompactSpace`, `CountablyCompactSpace` and `SeqCompactSpace` are
  different predicates. For a set the corresponding `Is...` predicates
  require the selected point to belong to that set. `AmbientClusters`
  does not. `OmegaAccumulation` counts distinct points, whereas a net
  cluster uses frequent visits, allowing repeated values. The translation
  to ordinary accumulation for infinite sets assumes closed singletons.
- Net indices are nonempty directed preorders. `Subnet` uses a selector
  tending to `atTop`; it need not be monotone. A selection from filter
  members and the canonical net are kept separate. The latter recovers
  the filter exactly. `Filter.NeBot` excludes the improper filter.
  Surjectivity in Theorem 7.3.4 concerns literal direct images of sets,
  not the existence of `Ultrafilter.map`.
- Semimetrics use `PseudoMetricSpace`; self-isometry problems use
  `MetricSpace`. Separation in §7.1 Problem 6 is required for distinct
  indices, avoiding the impossible positive lower bound at equal indices.
  The planar rotation acts on `ℂ` with its Euclidean metric. Problems
  118 and 120 retain surjectivity of the approximating maps.
- The equicontinuity test uses extended diameters even for unbounded
  images. The pointwise supremum takes values in `EReal`; for a nonempty
  subset the supremum of negative distances is minus its real infimum
  distance. For the empty subset use Mathlib's constant zero convention.
  Continuous convergence uses the same directed set for inputs and maps.
  The Dini test uses the decreasing form in Problem 106.
- Finite character applies to subsets of a fixed carrier. A Hamel basis
  uses `Module.Basis` with subtype inclusion, hence finite support and
  unique coordinates. Maximal chains and choice are theorems within Lean's
  classical foundation, not independence results. Weston refinement
  compares identities; a join of source topologies is a Lean `sInf`.
  Rational transversals use `NullMeasurableSet` for Lebesgue measurability.
- Countably supported binary functions give a sequentially compact
  nonclosed subspace. A continuum-sized coordinate family can instead
  encode all subsets of the naturals, obstructing subsequence convergence.
  No sequential obstruction alone is used to disprove countable compactness.
  Local compactness of products requires inhabited factors for necessity.
- In the Frolík remark, `¬ Nonempty (I ↪ J)` expresses that the exponent
  `J` is smaller than the threshold `I`, including the empty power. The
  supplied construction takes `I` to be `Fin n` for positive `n` or `ℕ`.
  Its points are pairs in `OnePoint ℕ × Beta ℕ`. Each remainder point
  is omitted above one tag; all natural points and the entire fibre at
  infinity remain. For a finite family of sequences the same proper
  filter gives all coordinate limits, not just unrelated cluster points.
  At the threshold the open cylinders force a common value in every
  tagged fibre, hence a natural point, which isolation rules out.
- Subseries use Boolean masks indexed from zero; the first ternary term
  is `2 / 3`. The classification uses continuous maps on the mask space
  with independent additive increments. Sawteeth are continuous real
  functions restricted to the unit interval, affine on a finite rational
  partition with alternating endpoint values. Only the restriction matters:
  a continuous interval function extends by constant endpoint values.
  The integral excludes a zero limit; the separate oscillation argument
  rules out convergence to *any* pointwise limit for the chosen sequence.

## Chapter 8

- `OnePoint X` is defined even for compact or non-Hausdorff `X`. At
  infinity use complements of **closed compact** sets. The canonical
  image is dense for a noncompact source; otherwise infinity is isolated.
  Local compactness and separation are explicit in Hausdorff assertions.
  `NoPointExtension x` first removes `x`; `restore x` is a bijection,
  not automatically continuous. The figure eight is modelled by two
  disjoint lines with a single shared infinity.
- `Cube A` is the product of unit intervals indexed by `A`. The
  canonical `Beta X` is the closure of the joint evaluation image for
  all continuous interval tests; `eta` is the map into that closure.
  It is an embedding for a Tychonoff space. The normal-space sequence
  obstruction uses T4, whereas the obstruction to countable character
  already holds for Tychonoff spaces. The two assertions are not
  interchangeable.
- For `p169_l04` (printed p. 149), nonmeasurability means failure of
  `NullMeasurableSet` for real volume, not merely failure to be Borel.
  Extend n ↦ 3ⁿx modulo one over βℕ. At a fixed tail cluster, parameters
  differing by 1/(2·3ⁿ) always give antipodal values. Countably many
  arcs of radius 1/8 cover the circle. Some preimage has positive outer
  measure; a measurable core of positive measure would realize a
  forbidden difference.
- `Compactification e` records compactness of the codomain, embedding
  and dense range. `HausdorffCompactification` adds T2. `Dominates`
  requires a continuous **surjection** commuting with the maps of the
  same source; `EquivalentOver` uses a homeomorphism with this same
  compatibility. Homeomorphic ambient spaces alone do not suffice.
  Remainder sizes always refer to complements of ranges. In the
  Hausdorff order, comparison maps carry remainders onto remainders.
  The proof only uses Hausdorffness of the source compactification;
  the indiscrete example shows why it cannot simply be dropped.
- `Bohr.Hull A` is the closure of the evaluation image for all continuous
  additive characters into `ℝ/ℤ`. The canonical homomorphism has dense
  range; injectivity is equivalent to separation by characters, not an
  extra axiom. On the real line it is injective but not an embedding.
  `BohrLine` in Tables 7 and 24 is the **image** with the subspace
  topology, not its compact closure. The sequence argument uses real
  frequencies and is only asserted for the line.
- Real-valued tests are `ContinuousMap`s. `CStarEmbedded` restricts
  the tests to bounded ones; `CEmbedded` does not. `KEmbedded` and
  `RKEmbedded` quantify over compact Hausdorff and realcompact
  Tychonoff targets respectively. Normality alone does not include T1.
  The absolute retract test is for closed embeddings in T4 spaces.
- `ExtendedRealTest` uses `OnePoint ℝ`, not a signed infinity.
  `Upsilon X` is the subspace of `Beta X` where all those tests are
  finite; the original copy is `upsilonMap`. Realcompactness compares
  this locus with `range eta`. The two-end test in `EReal` and the
  right-open interval test give the same locus. A zero family consists
  of actual zero sets and need not be upward closed. A remainder
  excluding zero sets is interpreted with **nonempty** zero sets.
- In §8.6 Problem 201, point weight is the minimum size of a family
  of opens isolating a point, not its local base size. The example
  adds the all-true vertex to the countably supported part of a binary
  cube indexed by the subsets of the reals. Singleton coordinates
  isolate the vertex there, while any neighborhood base must cover all
  coordinates. Realcompactification makes this example compact.

## Chapter 9

- A semimetric space is a `PseudoMetricSpace`. `CauchyBase` uses the
  extended diameter of members of a proper Chapter 3 filterbase. Its
  generated filter is Cauchy exactly under that condition. Nets use the
  tail filter on an inhabited directed preorder. `CompleteSpace` asks
  for existence of limits, not uniqueness. In particular a contractive
  orbit in a nonempty complete space gives a point at zero distance
  from its image; an actual fixed point follows in the metric case.
- `LocallyComplete` asks for a base of complete neighborhoods.
  `TopologicallyComplete` means that *some* compatible semimetric is
  complete. For metric spaces the analogous existence of a complete
  metric is equivalent to Chapter 8's `CechComplete`. Neither condition
  forces the original distance to be complete.
- `Completes` specifies a dense injective distance-preserving map into
  a complete semimetric space. `MetricCompletion` requires separation
  of the target. `CauchyWords` retains the sequences themselves, with
  distance pulled back from the limits in Mathlib's separated completion.
  The paired-distance limit identifies this distance; constant words
  still distinguish the original points. The separation quotient is
  taken only for the metric construction.
- `HCompletion` instead asks for a dense topological embedding into a
  complete semimetric space. Pullback changes the source distance but
  not its topology. The comparisons use Chapter 8's `Dominates`:
  continuous surjections commuting with the given embeddings.
- `FirstCategory` and `SecondCategory` refer to the specified ambient
  space; intrinsic category uses the whole subtype. `SecondInItself`
  includes the empty space by convention. Residuality is membership
  in the residual filter. `Pseudocomplete` uses successive pseudobases
  and nested closures, not a chosen distance. In the countable
  one-limit classification `LayerFan` has countably many infinite
  discrete rows and a point whose neighborhoods contain all sufficiently
  late rows.
- For §9.3 Problem 203 the plane is `ℂ`, the disc is a closed ball and
  cells are open balls as in Chapter 2. The zero-radius exception and
  the positive-radius incidence claims are separate. Planar incidence
  is not assumed invariant under homeomorphisms of the remainder.

## Chapter 10

- Semimetrizability is `TopologicalSpace.PseudoMetrizableSpace`.
  `IsInducing` on joint evaluation records equality with the weak
  topology without claiming injectivity. Under T0 this becomes an
  embedding. The local-base code consists of descending open
  neighborhoods with an explicit center; T0 makes that center unique.
  Index `n : ℕ` corresponds to the book's position `n + 1`.
- A coarser topology `s` on a carrier with topology `t` satisfies
  `t ≤ s` in Lean. The one-point extension and dominance relation use
  Chapters 8–9, including the possibility of an isolated infinity.
  The graph examples use real pairs. The dense connected graph meets
  each closed set whose horizontal projection has size continuum;
  its construction does not require CH.
- `LocallyFinite` counts indices. For a collection of distinct sets
  the family is `Subtype.val` on the collection, not an enumeration
  with repeats. Family discreteness bounds the local number of hits
  by one. The sigma conditions use a sequence of collections, allowing
  empty layers. Pasting tests closures in the ambient space.
  `RegularParacompact` includes regularity explicitly.
- Well-ordered pieces carry supported non-strict relations. End
  extensions cannot add predecessors of old elements. Initial orders
  use strict segments. In §10.2 Problems 203–204 the continuum
  hypothesis is an argument, not an axiom. The decomposition of real
  three-space uses embedded copies of `Circle`, indexed via a
  well-founded selection of disjoint planar images.
- `SummableSpace S` is real `lp` at exponent one. Absolute summability
  accounts for repeated values by summing over indices; its equivalence
  to the countable-support formulation is explicit. The product
  comparison gives a continuous injection into the real-coordinate
  power, not an equality of the norm and pointwise topologies.
  Layer pairs index the summable-valued maps in the metrization proof.
  For §10.3 Problem 202 the layers instead use finite incidence
  patterns of closed refinements on the given cover pieces.

## Chapter 11

- A connector assignment is a relation containing the diagonal.
  In a fixed uniform space a uniform connector is an entourage.
  `UniformityLaws` includes properness of the filter, as in Chapter 3;
  the converse basis and diagonal-filter tests use a nonempty carrier.
  `UniformSpace` itself can also describe empty subspaces.
- `ball x U` fixes the first coordinate. `Expansion U A` takes the union
  of these sections over `A`. Mathlib's `U ○ V` traverses `U` first;
  `ConnectorComposition U V` traverses `V` first. Vertical closure
  closes each section, not the relation in the product. In the slit
  example the expanding metric strip is open at its radius.
- `u ≤ v` means `u` is uniformly finer. Topological strength compares
  only the induced topologies, and equivalence in this chapter means
  their equality unless explicitly qualified. Thus `SupUniformity`
  uses an infimum, and `WeakUniformFamily` takes an infimum of pullbacks.
  The final uniformity instead tests maps out of a quotient.
- Cauchy bases use the Chapter 3 generated filter. A Cauchy net uses
  `atTop`; a one-point-per-member selection is not the canonical net
  indexing both members and points. `ChainBounded` counts positive
  lengths by `n + 1`, with ambient finite centers. It is distinct from
  both total boundedness and boundedness for one chosen distance.
  For the converse real-function test, a coarser gauge detects failed
  finite chain covers and disjoint regions support unbounded peaks.
- Alpha and beta pull back along the one-point and Stone–Čech maps.
  `RealUniformity` uses all continuous real tests, not just bounded
  ones. The corresponding completions use Chapter 8's canonical
  embeddings, including the map into `Upsilon`.
- A semimetric is a `PseudoMetricSpace`. Countable generation concerns
  the entourage filter, not a basis for the underlying topology. In
  the dyadic construction the universal relation is level zero and
  `levels n` is level `n + 1`. Finite chains use lists of intermediate
  vertices; the two endpoints are supplied separately.
- A completion is a dense **uniform embedding** into a complete space.
  Pure Cauchy filters and the closed image in a product of Chapter 9
  sequence completions retain distinct inseparable points. `Gamma`
  is reserved for the separated case, where comparison equivalences
  agree on the source. Neumann completeness tests closed totally
  bounded subsets, independently of sequential completeness.

## Chapter 12

- `Group` and `IsTopologicalGroup` do not imply commutativity or
  separation. Normality belongs to the subgroup when cosets carry a
  quotient group law; the underlying coset space needs no such law.
  Hausdorffness is tested at the identity. Neither compactness nor a
  compatible pseudometric is taken to imply it.
- `LengthLaws` allows nonidentity zeros. `AbsoluteValueFunction` adds
  preservation of null sequences under each fixed conjugation. Left
  and right differences are `x⁻¹ * y` and `x * y⁻¹`; swapping coordinates
  reconciles the right connector with Mathlib's basis. The bilateral
  structure takes the infimum in Lean's uniformity order. Completeness
  is always relative to the indicated structure.
- The separated completion uses a dense group embedding. Nonseparated
  completion constructions retain the original points. For bilateral
  completeness of a first-countable quotient, the proof instead tests
  the separated image in its completion and pulls completeness back
  along a surjective uniform inducing map.
- For §12.3 Problem 104, reflecting the Cauchy property of a prescribed
  filter differs from finding any lift. In the latter counterexample,
  finite integer tables are observed on finitely many whole rows and
  a variable finite prefix of every row. The quotient remembers row
  sums; no lift can eventually stabilize all the required entries.
  For Problems 201–202 the two copies of a central extension carry
  different topologies. Fixed commutators obstruct a common Hausdorff
  group topology even when the identification graph is closed.
- Scalar multiplication is over `ℝ`. A `Paranorm` has a sequential
  joint scaling law, not absolute homogeneity. `WeakSpace` tests all
  continuous linear forms, `WeakDual` tests evaluations, and
  `RestrictedWeakStar` tests only a specified nonempty subset.
  The unit interval representation pulls evaluations back to the
  Cantor set, then interpolates across its gaps with the same weights
  for every function.
- Sequence coordinates use `ℕ`, starting with zero; `Finset.range n`
  selects the first `n` terms. Problem 12.4.121 distinguishes the
  printed bound on the input from the stronger coefficient bound.
  `VectorBounded` uses dilates of zero neighborhoods. Chapter 11's
  `ChainBounded` instead measures steps in the ambient space. In the
  counterexample, steps supported on short intervals have small outer
  volume regardless of amplitude; functions need not be measurable.

## Chapter 13

- `read : F → X → Y` gives the functions represented by a parameter
  type. Separation statements require `read` to be injective. `Window`
  uses `MapsTo`; `SetOpen` generates a topology from windows, and
  `CompactTests` chooses all compact supports. `PointTopology` is
  induced by `read` into the product. In Lean's topology order finer
  means smaller, so the coarsest joint topology is an `IsGreatest`.
- `Joint` is continuity of evaluation on `F × S` with the relative
  topology on `S`. Continuous convergence takes two nets over a common
  filter. `TestUniformity` pulls back `UniformOnFun`; directedness and
  nonemptiness justify the single-test basis. Compact-open `C(X,Y)`
  and product-subspace `PointwiseMaps X Y` are distinct constructions.
- `Hemicompact` retains Chapter 8's **closed** compact tests.
  `CompactCobase` uses all compact sets. For entire functions the index
  `n : ℕ` represents radius `n+1` and weight `2⁻⁽ⁿ⁺¹⁾`; disk norms are
  sup norms of bundled restrictions. The vector space uses real scalars.
- Closure by sequences means Fréchet–Urysohn, not merely sequential.
  `relativeHull` intersects product closure with the continuous maps.
  `weakBy` induces the argument topology by a chosen set of functions.
  `Commutes` requires both iterated limits and each inner limit.
  `WeakSpace` on the norm dual in 13.4.202 uses **all** continuous
  linear forms on that dual, rather than only the weak-star probes.

## Chapter 14

- `ExtremallyDisconnected` imposes no separation condition.
  `TrivialConvergence` requires eventual equality to the given limit;
  the indiscrete counterexample even fails eventual constancy.
  `ConditionalJoins` asks for a least upper bound only for nonempty
  bounded families. On clopens the empty and universal sets supply
  both bounds. The Boolean spectrum uses two-valued characters in a
  product, with an order isomorphism onto its clopens.
- `MinimalMap` compares the image of every closed restriction with
  the actual range. It does not require surjectivity. Gleason covers
  use the Chapter 8 `Beta` of a discretized dense carrier, keeping
  the retraction as well as the minimal surjection.
- Composition `f ≫ g` applies `f` first. Subobjects and quotients refer
  to specified arrows. `CategoricalRetract` uses a split epimorphism,
  not a fixed subspace. Hausdorff and Tychonoff categories are full
  subcategories of `TopCat`; `ProductBy` retains the projections and
  unique mediator. The adjoint sought in 117–118 is a **left** adjoint.
- `RealBanach` uses operator norm at most one. For 14.3.201 the hom-set
  into the real line is only the closed unit ball (`ballPull`); the
  full norm dual gives a different, Banach-valued functor (`pullDual`).
  Both readings are treated separately. Extension along isometries is
  distinct from categorical injectivity against all monomorphisms.
- `DiagonalFilter` is defined before imposing uniformity laws.
  `RegularParacompact` includes regularity. Finer filters are smaller
  in Lean's order. `UniformlyCompletable` is existential over compatible
  uniformities; it does not assert completeness in a prescribed one.
- `CountableOrdinals` and `ClosedOrdinalInterval` are the strict and
  inclusive initial intervals at `ω₁`. `OnePoint CountableOrdinals`
  is identified with the latter by a homeomorphism. The closed plank
  uses `OnePoint ℕ` in the first coordinate and this compactification
  in the second; `Plank` removes only their joint endpoint.
- For `p343_l42` use real ℓ¹ indexed by the power set of the real
  sequences. Linear tests from a Hamel basis of the continuous dual
  give a dense evaluation image by finite-dimensional duality. A
  maximal disjoint family of basic boxes in one open set has countable
  total support. Two unit vectors agree on those tests by Cantor's
  theorem, and so does their midpoint. The two closed sets impose
  total mass one and coordinate values in {0,1} and {0,1/2} respectively.
- The final comparison uses Chapter 4 complete separation and Chapter 8
  zero sets. In Example 3 the unseparated normal case is tested using
  nonempty finite subsets of the naturals with downward-closed opens.
  Its corrected normal statement adds T1, without changing the separate
  completely regular result.

## Appendix

- Table statements use the property's name as the conclusion. `⇒`
  records an implication; `⇏` asks for a witness satisfying the left
  side and failing the right. Negative entries for named spaces refer
  to that specific space. The abbreviation key is read in the rotated
  scan. Locators use the text-layer line of the hypothesis, example or
  note body rather than a detached number or reference. Suffixes such
  as `_a` distinguish claims sharing an anchor.
- Table 22 (`p370_l82`) cites Example 5.3.3. Its corrected contrapositive
  uses `𝔠 < 2 ^ ℵ₁`, a consequence of CH by Cantor's theorem. The
  power-set encoding alone does not give this strict inequality.
- Table 32 (`p380_l21`) says “weak Σ”. The key defines Σ, not the
  qualifier. The βℕ counterexample concerns any reading implied by
  separability. The separate sufficient condition uses a sequence of
  continuous real functions distinguishing points, not a dense sequence
  of points. It is not attributed to the cited review.
- Tables 3 and 39 (`p354_l63`, `p384_l08`): the rotated key on
  printed p. 330 reads CC as convex closure. We use `closedConvexHull`,
  not the possibly nonclosed algebraic hull. Bounded completeness is
  `QuasiCompleteSpace ℝ E`, using von Neumann boundedness. The original
  algebraic hull lemma is the first step of the Table 39 proof.
- Table 23 (printed 351, PDF 371:10): `p371_l10` uses a continuous
  closed surjection and the book's regular paracompactness. Symmetry
  descends by taking images of point closures, and normality descends
  by Table 22. In the supplied proof, Michael's closure-preserving
  refinement argument uses only closedness of subunions downstairs.
  At a point the least index attained across all stages is the unique
  index at the next stage. No Hausdorff or perfect-map premise is added.
- Tables 23 and 38 (`p371_l39`, `p383_l22`): the first entry explicitly
  says the locally compact pieces are closed; the second does not.
  The key on printed p. 331 gives CPK as countably paracompact:
  `refineCountable` asks for a locally finite open refinement of each
  countable open cover, as in `p359_l36` and `p382_l34`.
  Finite lists of vertical opens label horizontal covers. Theorem 10.2.6
  makes the lists countable over a compact set in the metrizable case.
  All shrinkings take place in the ambient product, not only in a piece.
- Table 30 (`p378_l82`): as in the cofinite entry in the same column,
  local compactness does not include Hausdorff separation. The supplied
  witness uses Problem 5.1.209 and the continuous map to the weak space
  from Chapter 12. It is not a claim about locally compact groups.
- Table 22 (printed 350, PDF 370, line 29): in `p370_l29` the
  Lindelöf hypothesis belongs to `C₀(X, ℝ)`, not to its domain. The
  supplied argument works for any domain, in particular a locally
  compact group. It covers `WeakSpace ℝ C₀(X, ℝ)` and the norm
  topology separately; no transfer of Lindelöfness is assumed.
- Table 22 (printed 350, PDF 370:74): `p370_l74` uses just three
  properties of a free topological group: an embedding of the generators,
  algebraic generation and extension of continuous real functions to
  continuous additive characters. These are weaker than full freeness.
  The proof constructs a closed support for each word by induction and
  applies the ambient-closure argument of Problem 4.1.6. It does not
  assume closedness of the generators or assert existence of a free group.
- Table 3 (`p355_l27`) quantifies over metrics giving the specified
  topology. The disjunction is **inside** that quantifier: one metric
  must be both incomplete and unbounded to contradict it. Table 4's
  compatible-distance correction (`p356_l09_compatible`) changes the
  distance. `p356_l09_quotient` handles indistinguishable points by
  pulling back from the separation quotient.
- In Tables 1, 21 and 30, `StrictLF` uses strictly increasing closed
  Fréchet subspaces with their induced topologies and the universal
  property for linear maps to locally convex spaces. `BornologicalVectorSpace`
  uses the seminorm criterion: a seminorm bounded on every bounded set
  is continuous. The finite sequences carry the topology of **all**
  seminorms, not the topology inherited from the product of lines.
- Table 30 uses a local base at the identity ordered by inclusion.
  The group in Table 24 (`p372_l81`) is abelian, so the right uniformity
  used in the statement agrees with the left one.
- Tables 29 and 30 use the pointwise closure of the functions
  `t · 1_[q,∞)` for rational `q` and `0 ≤ t ≤ 1` (`p377_l46`,
  `p377_l57`, `p378_l56`). This is a supplied example. The countable
  set of coordinates determining one function can depend on that
  function; it is not a countable list for the whole space.
- Table 3 (`p355_l66`) allows the zero subgroup. The corrected criterion
  concerns compactness alone: a nonzero subgroup need not be closed.
- Tables 3, 7 and 9 do not silently add Hausdorffness to a group. On
  the integer plane with topology induced by the first projection,
  real tests are constant on fibers. The unit fiber is compact and
  contained in every unit neighborhood. Table 7's separate Hausdorff
  correction uses a totally bounded unit neighborhood. In Table 12
  the compact subgroup is not assumed normal; the proof of the
  corrected Table 9 statement uses a space of cosets, not a quotient
  group. The scalar tests in §14.4 and the corrections concern either
  one-sided group uniformity, not an arbitrary compatible uniformity.
- In Table 24 (`p373_l16`), a maximal ideal of `C(X,ℝ)` is real if every
  residue class is represented by a constant. There is no requirement
  that the ideal be closed in a function-space topology.
  Closedness instead controls separation of the quotient.
- In Tables 2 and 3 minimality compares topologies on the same carrier.
  Lean's `t ≤ s` means that `s` is coarser. In the T2½ row only
  Hausdorffness must survive coarsening; in the completely regular T3
  row the comparison class is T3. The minimal T3 category conclusion
  uses the empty-space convention of Chapter 9.
- Table 4 and Note 3 (`p356_l52`, `p356_l62`) use the additive
  uniformity of the weak-star topology on the dual of real c₀, not the
  norm uniformity of ℓ¹. The coefficient bijection and series pairing
  specify this identification. Bounded completeness tests closed
  von Neumann bounded sets; §11.5's von Neumann completeness tests
  closed totally bounded sets. Neither requires convergence of a
  general Cauchy net.
- In Table 4 and Note 4, completeness of the real function space uses
  uniform convergence on compact sets. The interpolants form a net
  indexed by finite subsets ordered by inclusion, not a sequence of
  functions indexed by points.
- For the two bornological implications (`p374_l15`, `p386_l15`), use
  the same seminorm criterion as in Table 30. Evaluation means evaluation
  of the unique real extension to the finite locus. For the reverse
  argument, a neighborhood in β can be erased if a fixed multiplier
  vanishes on its trace without decreasing the seminorm of any test.
  Outside the finite locus, a sequence supported in shrinking tubes of
  a zero set has locally finite supports. One plus the sum of their
  absolute values bounds all the tests. Such an order interval is
  bounded on compacta, so the seminorms cannot grow without bound.
  The nonerasable points form a compact subset of X when X is realcompact.
- Note 4 (printed p. 366, PDF 386:15–17) explicitly says the space need
  not be barreled. In `p386_l15_a_counterexample` use the same real
  compact-open space and the lower semicontinuous seminorm criterion
  for barrels. Pull each seminorm back by multiplication by a strictly
  positive continuous function on the Banach space of bounded continuous
  functions. Division by that function lifts every test in the order
  interval to the unit ball. Only the auxiliary space needs completeness.
- The `n.CII` example in Table 4 (`p356_l64`, printed 336) instead
  uses the supremum norm on bounded real sequences, modeled as bounded
  continuous functions on discrete ℕ. The hyperplane inherits this norm.
  Meagreness in the hyperplane would imply meagreness of its image in
  the ambient space, contradicting Problem 12.4.203.
- In Table 7 absolute sequential closedness tests the embedded copy in
  Hausdorff superspaces. The proof needs only the universe of the
  original space: the extension has carrier `Option X`.
- Table 19 compares two topologies on one carrier. The identity goes
  from the finer to the original topology. Its extension can take a
  new point to an original point; only inclusion of the target
  remainder in the image of the source remainder is used.
- Table 24 takes the closure of the same open set in two different
  spaces, X and its realcompactification. In the two augmentation
  entries, density of S in the remainder means S lies outside the
  original copy and its ambient closure contains the entire remainder.
  The augmented space carries the subspace topology of βX.
- In Table 20 and Note 13, connected neighborhoods need not be open
  (§5.2). Global local connectedness supplies connected open refinements
  at every point. Their traces on the original copy are connected by
  bounded extension, not by density alone. At a single point,
  `connectedNeighborhoodsInBeta` gives ascent by taking closures;
  it does not assert the reverse implication.
- In Note 32, `naturalBoundary` is the remainder of βℕ, not the whole
  compactification. The same point is deleted from each space. The
  identification of the full remainder with the compactification of
  its puncture commutes with the inclusion and uses no CH assumption.
- In Tables 7, 24, 26 and 38, `Psi s` has isolated natural-number
  nodes and one tip for each member of an almost-disjoint family.
  A neighborhood at a tip contains the tail of its branch. The binary
  branches used in Table 31 admit continuous digit readings, which give
  the realcompact example in Table 38. Extending the family by Zorn's
  lemma gives the pseudocompact example instead: arbitrary new branches
  need not admit those digit readings. The nodes in `p374_l80` are not
  closed, so this argument does not settle `p374_l83`.
- The ordinary deleted plank suffices for `p359_l96`, but its short
  edge is not C*-embedded (Problem 14.6.3). For `p372_l70`, replace
  the first factor by βℕ and retain only the original naturals over
  the ordinal endpoint. The lower rows are dense and countably compact.
  An extension on βℕ pulls back by the first projection; no extension
  of an unbounded test is asserted.
- Table 26 (printed p. 354, PDF 374) uses the Tychonoff setting of
  §8.6. In the paracompact entry, regularity is part of paracompactness
  and closed points give Hausdorff separation. In the inverse-image
  entry the ambient target need only be Hausdorff; its realcompact
  subspace carries the induced topology. Baire sets belong to the
  σ-algebra generated by continuous real zero sets, not necessarily
  the entire Borel σ-algebra. The local cutoff for the union and
  refinement arguments vanishes before the edge of its domain, so
  it imposes no boundedness assumption on a real coordinate.
- `NonmeasurableSize` excludes free ultrafilters with the countable
  intersection property. For an ultrafilter this is equivalent to
  countable completeness: if the intersection were not a member,
  adjoining its complement would contradict the intersection property.
  The proof only has common zeros for countably many large zero sets.
  It passes to arbitrary sets of labels by separating a closed shrinking
  from the outside of the corresponding open sets. Point finiteness
  then reduces a failed intersection to finitely many missed indices.
- The measurable-size assertion `p365_l55` is conditional; it does
  not assert that a measurable cardinal exists. A point outside the
  finite locus is cut out by a zero set missing the original space,
  which excludes a limit of a countably complete ultrafilter there.
  Conversely, for `p365_l48` the discrete version of the domain is
  realcompact by Problem 8.6.111, so its size is nonmeasurable.
- Both deleted grids have an uncountable discrete edge. In `p365_l48`
  compact levels leave only countably many exceptions to constancy
  on this edge. Successively shorter column tails make an infinite
  selection from it unbounded. In `p374_l76` neighborhoods at either
  endpoint instead omit countably many indices. A single column avoids
  all row exceptions by choosing its coordinates separately. The NS
  example uses no measurable-cardinal assumption.
- In `p367_l71` the base is the entire pseudocompact deleted plank,
  not its short edge. The other pieces are countably many singletons.
  Taking the closed subspace of the plank times a convergent sequence
  preserves local compactness. A compact neighborhood of the base's
  closure in the finite locus would bound every real test on its
  original trace, contrary to interpolation on the attached sequences.
- The quotient in `p374_l78` uses a discrete copy of the countable
  ordinals as labels, not their order topology. Its cardinality is at
  most the continuum without CH. In `p374_l89` only the singleton
  endpoint is added to the opens; the complement keeps its old topology.
- Table 16 (printed p. 345, PDF 365:8,35) uses the Gδ embedding of
  Problem 8.4.105 for Čech completeness and the compact-subspace test
  of Problem 8.1.115 for k-spaces. The sequence in `p365_l08` need not
  converge to the chosen closure point. Compactness supplies a cluster
  point in the intersection of the closed neighborhoods.
- Note 14 (p. 366, PDF 386:38–42) separates existence of a quotient
  presentation (`p386_l38`) from restriction of a given presentation
  (`p386_l40`). The former requires a correction: the disjoint union
  of compact subspaces works for Hausdorff spaces passing the compact
  test. In the counterexample only the whole space is open around the
  extra point, yet the open complement fails that test.
- In Tables 22 and 27 (PDF 370:85 and 375:43), the finite closed
  cover can overlap. The complement of the union of the relative
  closed complements gives the simultaneous open set from Chapter 10.
  For regularity the singleton trace can be empty or a singleton;
  compactness of that trace uses no separation axiom.
- In Tables 27 and 35 (PDF 375:53 and 381:53,78,94), intersection
  means common opens. A decreasing sequence of open families therefore
  gives a `StrictMono` sequence in Lean's reverse order. At stage `n`
  the first end sees tails in rows `i < n`; the other end sees entire
  late rows. For complete real norms the two copies are identified by
  a linear equivalence. Distinctness concerns the induced topologies,
  not just different norm values.
- Table 36 (PDF 382:34,38) uses the countable open-cover refinement
  convention of Table 7, with no regularity assumed. The key (PDF
  350) expands LpK as locally peripherally compact. The proof only
  needs arbitrarily small neighborhoods with compact boundary, not
  necessarily open ones. The counterexample satisfies the stronger
  open-neighborhood condition `CompactFrontierBasis`.
  The Hausdorff hypothesis is printed here but not in Table 42 (PDF
  385:49). Under this reading the latter fails: Note 28's doubled limit
  has relatively compact neighborhoods, hence compact frontiers after
  taking interiors, and clopen sets cannot separate the two limits.
- Table 31 (printed p. 359, PDF 379:87, `p379_l87`) lists CH. The
  supplied example uses the topology generated by all seminorms on
  real families of finite support indexed by the reals. If the union
  of supports of a bounded set were infinite, choose distinct active
  coordinates and weight one value on each to grow like its index.
  A single seminorm dominates these tests. In the resulting finite
  coordinate subspace every subset is second countable.
- Tables 40 and 42 (printed pp. 364–365, PDF 384:62 and 385:78) use
  the closed subgroup of real ℓ¹ with coordinate n in (1/(n+1))ℤ.
  In `p385_l78` the sum of the coordinates increases by the length
  of each step. A walk inside the unit ball therefore has summable
  steps. Closedness keeps the limit inside a proposed clopen set,
  and openness there contradicts the steps tending to zero. For
  `p384_l62` use the contrapositive of `p385_l38` instead of the
  stronger example invoked by Note 26: this source is not itself
  zero dimensional.
- Table 40 (p. 364, PDF 384:41,44) uses `StronglyZeroDimensional` for
  clopen separation of completely separated pairs, not merely a clopen
  base. The clopen set extends by its characteristic map to `Fin 2`.
  In Table 42 (p. 365, PDF 385:59) the intermediate subspace is the
  original copy together with the particular point under consideration.
  The clopen bases on different enlargements need not agree.
- Table 42 (p. 365, PDF 385:61) prints **FD**. The key (p. 331, PDF
  351) distinguishes finite dimensional from finite. The counterexample
  tests dimension of the real linear span of the range. The separate
  correction asks for finite image and uses the uniform metric on
  `C(X,ℝ)` for compact Hausdorff `X`. Neither resolves the ambiguity.
- Note 33 (printed p. 367, PDF 387:59–62) allows a sequence anywhere
  in the punctured compactification. For `p387_l59` the intermediate
  space is the range of the map from `X ⊕ ℕ` listing the original copy
  and the terms. The argument does not need total disconnectedness,
  but the statement retains it. Table 7 specializes this to the rational
  line as a subspace of the reals.
- In Stone's Table 3 criterion (`p354_l61`), absolute closedness
  concerns every closed subspace, including the whole space. For a
  point outside a member of a chain, find an ambient open set whose
  closure misses the point and whose trace is dense in that member.
  Finite intersections remain nonempty by removing the largest member
  first. The open-filter test rules out an empty chain intersection.
  Zorn's lemma then applies to closed sets meeting all closed members
  of the given filter.
- Table 3 (p. 334, PDF 354:92,106) uses two different constructions.
  The simple extension opens the complement of a punctured slice in
  βℕ × βℕ. The unique-limit example instead doubles a remainder point
  of βℕ, not the limit of an ordinary convergent sequence. In Tables
  17 and 35 the two open copies supply arbitrarily small compact
  neighborhoods. In `p381_l76` and `p381_l76_a` the local hypotheses
  likewise require neighborhood bases, not just one neighborhood.
- Table 21 (p. 349, PDF 369:28,33,35,54,56) concerns subspace covers,
  not necessarily open covers. In `p369_l35` one countably compact
  neighborhood per point suffices: every subset is Lindelöf, so those
  neighborhoods are compact. Pairing the pieces makes the square
  hereditarily Lindelöf too. Pulling its Gδ diagonal back to the compact
  neighborhoods permits Problem 6.7.209. The separable case `p369_l33`
  includes the repeated entry on line 56. Without separability the
  discrete part of a one-point compactification can be uncountable.
  Without Hausdorff separation the cofinite naturals refute line 54.
- Table 21 (PDF 369:18,22,37,42,45,47) uses arbitrary compatible metrics
  on the closed pieces, with no agreement on overlaps. At each scale
  the finite patterns of incident closed sets give a locally finite
  open layer. For a perfect image the same argument uses the images of
  small closed sets and a uniform tube about the compact fiber. In the
  closed open case only isolated values may have noncompact fibers.
  A Moore space is regular T₁ with a sequence of open covers whose
  stars give a neighborhood base at every point; the covers need not
  be nested. Local separability needs just one separable neighborhood
  at each point. In `p369_l58` pointwise paracompactness requires
  point-finite open refinements, not locally finite ones. Distinct
  basis elements meeting a common basis neighborhood get distinct
  numbers, even when the whole basis is uncountable.
- Table 21 (printed p. 349, PDF 369:49, `p369_l49`) needs neither a
  closed map nor compact fibers. A refined patch is contained in the
  image of its sheet, not necessarily equal to it. Over each point,
  the unions of the incident sheets decrease. Finitely many balls at
  each earlier level cover all later lifts, giving total boundedness.
  Completeness supplies a convergent subsequence, and closed points
  keep the limit in the fiber. A clopen basis gives regularity.
- For `p369_l69` the quotient need not be open or closed. For an open
  union of balls V and the compact nonisolated set K, keep the image
  of V minus the image of K outside V. At an isolated representative
  openness is automatic. At a representative in K the discarded image
  is closed. A layer includes the missed singletons only when its open
  set covers the entire image of K.
- In Tables 18 and 23 (`p366_l89`, `p366_l24`, `p371_l74`) the closed
  copy of `W` is coded by clopen initial segments in a power of `ℕ`.
  Each point of a dense sequence in that power gets infinitely many
  isolated tags. Only the ordinal copy lies over the point at infinity;
  the endpoint of `W₊` is not part of the example.
- Note 16 (`p371_l18`) uses the graph of the dense embedding. The
  separator vanishes over points missed by the ambient opens and is one
  on the graph. A ball of radius one half in the range of its sections
  therefore needs just a finite cover of the centre's compact half-level
  set. The proof does not require density beyond the stated setting.
- In Table 38 (`p383_l24`) first countability is needed only on the
  second factor. A lifted sequence in the first need only cluster, not
  converge along a subsequence. For `p383_l64`, one point is selected
  from each disjoint branch trace, not the whole Stone–Čech remainder.
- Table 18 (`p366_l44`) uses paracompactness in the weak topology,
  not in the norm topology. The countable chain condition uses the
  real product argument from §14.7, not separability of the Banach space.
- Table 21 (`p369_l14`) gives each dual the topology of uniform
  convergence on bounded sets. If Uₙ is a decreasing local base at
  zero, the functionals bounded by n on Uₙ form a strongly bounded
  set. These sets are cofinal among strongly bounded sets of functionals;
  no norm or completeness assumption on the original space is needed.
- In Table 25 (`p373_l36`) dispersion character above one excludes
  open singletons. Weston maximality makes every dense set open, so
  each subset of a set with empty interior is closed. The nonempty
  space needed for Problem 2.5.202 is the interior of a hypothetical
  infinite compact subset, not an extra premise.
- In Tables 18 and 23 (PDF 366:64, 371:55) the tests sending a basic
  open set into a basic open set need not be compact-open neighborhoods.
  They generate a finer second countable topology. The identity onto
  the compact-open space transfers Lindelöfness, not second countability.
- Uniform local compactness (PDF 371:49, 376:58) means that the compact
  subsets form a uniform cover: one entourage works at every point.
  The auxiliary metric space identifies points at semidistance zero;
  this matters for the metrizable-image hypothesis in Table 18 (PDF
  366:46). Table 23 (PDF 371:62) says only that diagonal neighborhoods
  form a uniformity. Problem 11.1.109(a) shows why the corrected
  assertion also requires that it induce the given topology.
- In Table 23 (PDF 371:20,32,53,58) the Fσ pieces need not be locally
  finite. Closed neighborhoods in the ambient space cut off later
  refinements. In the product test the set of noncompact indices may
  be empty. Perfectness in Problem 7.1.209 requires continuity,
  closedness and compact fibers, not regularity of the domain. The
  refinement property pulls back, but regularity in Problem 10.2.122
  does not. The regular-domain correction is separate from the claim.
- Table 24 (p. 352, PDF 372:76) uses `W × ℝ` in `p372_l76`: the first
  projection has a continuous section at zero, and the second maps
  onto the line. In Table 28 (p. 356, PDF 376:62), `p376_l62` allows
  arbitrary infinite index types and varying factors. A noncompact
  factor cannot be empty. A left inverse to the selected sequence of
  indices assigns a compact projection to avoid at every coordinate.
- Table 23 (p. 351, PDF 371:72): `p371_l72` labels points by sets of
  naturals. Other points are finite families of collections and are
  isolated. Countably complete ultrafilters on the label set are principal
  because this passes from a set to its power set. No assumption about
  measurable cardinals is needed.
- Table 24 (p. 352, PDF 372:27): `p372_l27` assumes no separation axiom
  on the groups. Limit points are taken along one free ultrafilter in
  every factor, and no group completion is used.
- Table 29 (p. 357, PDF 377:21) omits the T₂ hypothesis printed in
  Problem 6.7.209 (pp. 119–120, PDF 139:63–140:4). The original
  problem supplies the correction. In `p377_l21_counterexample` even
  the whole square of the countable KC extension of ℚ is countable
  and T₁, so every subset of that square is Gδ.
- Table 38 (p. 363, PDF 383:62,74,76) uses `W × W₊`, not the deleted
  plank. The separation and C*-extension proofs apply to all countable
  closed subsets, including the countably infinite ones in the table.
- Lowercase `i` means invertible: for every nonempty open `G` a
  self-homeomorphism sends its complement into `G`. It need not be
  an involution. In the Ryeburn entries the bar over `G` denotes
  **closure**, not complement. Tables 3, 7, 23 and 32 impose compactness,
  countable compactness, paracompactness and sequential compactness,
  respectively, on that closure. Tables 18, 24 and 28 impose
  Lindelöfness, pseudocompactness and σ-compactness on `G` itself.
  A regular open subspace in Table 27 has the regularity separation
  property; the hypothesis is not `G = interior (closure G)`.
- In Tables 19, 27, 29 and 35 a decomposition is represented by the
  fibers of a quotient map. Upper semicontinuity means each open set
  containing a fiber admits a smaller open neighborhood of that fiber
  whose intersecting pieces all lie in the original open set. Closedness
  of the projection is proved, not assumed.
- Note 8 (printed p. 366, PDF 386:22–23) and Table 2 (p. 334, PDF
  354:46) do not require Hausdorffness. Section 12.4, Problem 2 admits
  the indiscrete vector topology. The same real sequence carrier with
  its ordinary product topology is the completely metrizable witness
  in Table 28, not the indiscrete counterexample to Note 8.
- A repeated statement, its contrapositive, or an example already
  covered by a stronger witness is an exclusion with `dependencies`
  pointing to the canonical inventory IDs. Such a link is not a proof;
  it can point to an open problem. A materially different hypothesis or
  missing step is tracked separately. A refutation or repair has its own
  declaration and leaves the original assertion open.
- As in the chapters, connectedness allows the empty space, regularity
  and normality need not include T1, and a semimetric is a pseudometric.
  `ZeroDimensional` uses a clopen base without extra separation.
  `CompactSetsClosed` is the KC condition. `Hemicompact` tests **closed**
  compact subsets, so a cobase need not cover the carrier. The column
  example tests this distinction against Lindelöfness and σ-compactness.
- For Table 1 (`p353_l18`), take the rationals times the naturals with
  initial segments open. This first-countable product has no nonempty
  closed compact subset. Continuous real functions are constant on
  each vertical fiber, so restriction at zero identifies the compact-open
  space with the meagre one on the rationals. The repair uses Chapter
  13's `CompactCobase`, which tests all compact subsets instead.
- In Table 1 (`p353_l42`), second countability belongs to the factors,
  not to the entire product. A countable subproduct is chosen separately
  for each sequence of dense opens and each starting open set. Outside
  those coordinates the starting point is kept fixed.
- Table 1 (`p353_l58`, printed p. 333, PDF 353:58) cites Oxtoby
  without giving the construction. The supplied witness uses two-sided
  sequences over the discrete reals. Label each countable range injectively
  by natural numbers. If no label class split the space into two nonmeagre
  parts, the residual labels would inject all reals into the naturals.
  Shifts preserve ranges and separate finite supports. This makes the
  subspace where the zeroth coordinate signals the chosen class Baire.
  In its square, the tests requiring each coordinate of one sequence to
  occur somewhere in the other are dense and open in both directions.
  Their intersection misses a nonempty rectangle with opposite signals.
- The Table 2 witness (`p354_l29`) is a real normed subspace of ℓ¹
  with rows of lengths 1, 2, 3, … . Each vector has its own finite bound
  on the number of nonzero entries in any row. Barrelledness uses the
  lower semicontinuous seminorm criterion, not an assumption of Baire
  category for the subspace.
- In Table 1 (`p353_l55`), the Tychonoff hypothesis is on the product.
  Only a nonempty product is used to infer complete regularity of its
  factors. The realcompactification comparison uses the original copy
  inside `Upsilon X`, not a general assertion about dense subspaces.
- `CompactlyCoherentSpace` is the compact-subspace closedness test.
  Note 11's `ClosedCompactContinuityTest` uses restrictions to closed
  compact sets and arbitrary targets. Allowing the compactly coherent
  modification itself as a target prevents the proposed counterexample.
  In Note 41 closure by sequences means `FrechetUrysohnSpace`, not
  merely `SequentialSpace`.
- Table 7 tests countable paracompactness by locally finite open
  refinements of countable open covers. In the normal product argument,
  a coordinate is successively specialized into compatible point
  closures. A subsequential limit preserves all these choices. This
  permits disjoint closed sets to be selected without assuming T1.
- In Table 24 the norm of a compact slice bounds its values even on an
  empty factor. On a pseudocompact k-space the positive parts of the
  selected slices above successive integer thresholds sum to a finite
  sum on each compact subset. This argument needs no separation of the
  other pseudocompact factor, so it also handles the sequential case.
- In Tables 4 and 11 `NormReflexive` means that the canonical map to
  the continuous strong bidual is onto, without assuming completeness.
  `C*(X)` uses the supremum norm on bounded continuous real functions.
  For `p361_l62` finite interpolation is on βX, not just on X. The
  weak-star compact unit disc used for interpolation is in the bidual;
  the evaluation map from Note 15 takes values in the dual.
- Table 9 (`p360_l78`, printed p. 340, PDF 360:78) uses all continuous
  real functions with the compact-open topology. Only surjectivity onto
  the strong bidual is needed. The bounded-function inclusion is continuous
  by joint evaluation, so precomposition is continuous on the strong
  duals. Restricting the interpolation test for βX to evaluations on X
  gives the indicator of a singleton complement without local compactness.
- Table 10 uses an extremally disconnected neighborhood, not necessarily
  open. For both C*-embedding criteria the same test domain is open and
  dense: remove the frontier of the given open set. Tables 9 and 11 use
  hereditary extremal disconnectedness on the copy of βℕ minus ℕ.
- A `PPoint` has a neighborhood filter closed under countable
  intersections. Table 11 uses the Tychonoff P-space convention of its
  Gillman–Jerison reference. Table 32 makes no separation assumption:
  a term lying in every neighborhood of a cluster point need not equal it.
- The joins in Tables 7, 18, 19 and 22 are `t ⊓ u` in Mathlib order.
  Adjoining a single open set is the join with the topology generated
  by that set. A point outside the generator has only the whole space
  as an open neighborhood, giving compactness and normality of that
  second topology without a closed-point assumption.
- In Tables 22, 30, 35–37 the rational extension is the line with the
  rationals made open, not the line refined by all countable deletions.
  For Table 35 the map goes *out of* this line, collapsing a closed set;
  the other quotient examples map *onto* it from the metric code space.
- Tables 12 and 30 use the integer span of a countable dense sequence
  in the real power (`p362_l46`, `p378_l49`). Taking closures of a base
  at zero works because the span is dense and the ambient power regular.
  The closed quotient in `p362_l56` identifies only the row limits;
  each row may have a different finite set of exceptions.
- In Table 31 (`p379_l43`), a countable dense real sample is rounded
  only after prescribing finitely many open intervals. This does not
  assume floor is continuous. For `p379_l102` the printed nonindiscrete
  hypothesis permits a dense singleton in each factor. Two disjoint
  nonempty opens per counted factor make the traces distinguishable;
  the product must also be nonempty.
- The join in `p379_l96` is Lean's `⊓`. On pairs `(x,v)` with `v` of
  countable support, the two initial vector topologies see `x` and
  `x + v` respectively. Neither must be Hausdorff under §12.4. The join
  sees `v`, which ranges over the nonseparable subspace of `p379_l83`.
- Tables 14 and 31 use the same remainder `naturalBoundary`. Chapter
  14's trace argument now allows finite intersections, not just a single
  common term, so it applies to all binary branches (`p379_l115`).
- The group in Note 34 is a subgroup of a binary product indexed by
  natural-number rows and real columns. Beyond a finite initial segment
  every row has countable support. Its dense subgroup with countable
  total support supplies the compactness tests. Note 15 extends
  evaluation into the weak-star unit disc on the bounded continuous
  functions; interval-valued coordinates separate the points of `Beta`.
  These are different from the compact-open spaces of all real
  continuous functions in the category and countability tables.
- Table 2 (p. 334, PDF 354:35) and Note 1 use the Mackey topology of the
  algebraic dual. `p354_l35_a` defines it by all seminorms and proves
  that it is the finest locally convex topology and that every linear
  functional is continuous.
- Tables 3 and 37 (PDF 354:118, 382:71) and Note 36 (PDF 387:66) print no
  construction. In the supplied plank chain an integer index records the
  plank or the shared edge of a point. Both endpoints are needed for
  minimality. In `p387_l66` the joined space is an inductive type, open
  when every attached copy meets the set in an open set; the spaces are in
  `Type 1` because the planks use ordinals.
