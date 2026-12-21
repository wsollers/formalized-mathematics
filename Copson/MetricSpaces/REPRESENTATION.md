# Representation

E. T. Copson, *Metric Spaces* (1968). The `Copson` library is opt-in.
Chapter 1 uses `Copson.MetricSpaces.Chapter01`. Each source declaration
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
