# Representation

- The carrier is a Lean type; an order is a `PartialOrder`, not an extra set of pairs. A selected portion carries the induced subtype order. A graph is a `SimpleGraph`. Empty carriers are allowed unless a hypothesis excludes them.
- `OrderHom`, `OrderIso` and `OrderEmbedding` distinguish monotonicity, invertible comparison and comparison reflection. `Monotone` permits equality in the image. `CovBy` is strict, and `Relation.TransGen` does not add diagonals. Reconstruction with the diagonal uses `Relation.ReflTransGen`.
- Cover reconstruction uses Mathlib's more general `LocallyFiniteOrder`; on a finite carrier use `Fintype.toLocallyFiniteOrder` with decidable comparison. No such assumption is made for the dense counterexample.
- Source labels name the mathematical items; PascalCase abbreviations are direct aliases. A suffixed proof isolates one implication or subclaim, not the entire parent item.
