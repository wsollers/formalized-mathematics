# Representation

E. T. Copson, *Metric Spaces* (1968). The `Copson` library is opt-in.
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
