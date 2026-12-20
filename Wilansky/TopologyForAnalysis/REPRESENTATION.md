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
  `decide`; they have not been evaluated.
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
