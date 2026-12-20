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
