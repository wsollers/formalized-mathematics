# Basic Analysis II: representation

`Lebl/BasicAnalysis2.lean` imports the book modules individually. Names in
the manifest are relative to `Lebl.BasicAnalysis2.ChapterNN`. Numbered
items retain Lebl's numbering. `pNNN_lNN` identifies an unnumbered item
by page and extraction line. PascalCase names are direct `abbrev` aliases.
The ledger records source items rather than internal lemmas or aliases;
dependencies name other records in this volume. `mathlib` lists selected
library references, not a complete import graph. The edition and locator
conventions are in [SOURCE.md](SOURCE.md).

## Chapter 8

- **Coordinates and dimension.** `E n` is `EuclideanSpace ℝ (Fin n)`.
  The first axis has index zero; `plane x y` is the Euclidean pair in
  source order. An indexed family can have repeated entries, whereas
  `LinearIndepOn ℝ id s` tests a set. Independent finite family sizes
  characterize both finite dimension and infinite dimension; `finrank`
  alone would give zero in the latter case. `degreeLT ℝ (n+1)` includes
  degree `n`. Monomials are indexed starting at zero.
- **Spaces of functions.** `Curves` bundles continuous real functions on
  the subtype `[0,1]`. `Functions` uses the first volume's `area` and
  `stretch`, hence its Riemann integral, not an unrelated integral on a
  different domain. It uses `Chapter07.Parameters.kernelMap` with swapped
  kernel arguments so integration is in the first variable. Its
  continuity and integral linearity come from Volume I, Chapter 7 and
  Chapter 5 respectively. `IsPreconnected` allows the empty set.
- **Norms.** Algebraic linear maps can be unbounded; `ExtendedOperatorNorm`
  takes the supremum in `ℝ≥0∞` (zero on an empty sphere). The ratio formula
  uses only nonzero inputs. `UnitSupremumBridge` identifies the finite
  value on continuous maps with their operator norm. Ordinary finite
  functions use the maximum norm only where intended; `Taxi n` is `PiLp 1`.
  Distinct normed copies of one vector space are compared through a linear
  equivalence and transported bases. The closed convex body's norm uses
  `gauge`; an open unit ball is a strict sublevel.
- **Matrices.** `Mat m n` has `m` rows and `n` columns; `op` acts from
  `E n` to `E m`. The bounds on the sum of squared entries compare the
  Euclidean array norm with the operator norm. The matrix coordinate
  equivalence uses the entry topology. Determinants are signed, including
  in dimension one; absolute values enter volume change. A transvection
  in position `(k,j)` adds row `j` to row `k` with the indicated multiplier.
  Spectra are complex, with the Euclidean complex operator norm. Existence
  of a spectral point and a nearest singular perturbation use positive
  dimension. Positive powers use `k + 1`.
- **Derivatives.** A function on an open set is represented by an ambient
  map with pointwise or `On` hypotheses. `HasFDerivAt` requires a single
  continuous linear map for all increments. `HasPartial` uses
  `HasLineDerivAt` in one coordinate direction. The selectors `part`,
  `Gradient`, `Jacobian` and `Mixed` do not constitute existence proofs.
  In §8.4 the staircase estimate derives total differentiability from
  existing, continuous partials; separately, the entrywise continuity
  criterion assumes total differentiability. The direct increment exercises
  8.3.3–4 use remainder estimates, not formal differentiation of the answers.
  Totalized real division gives the specified zero branches of several
  examples; the derivative at a singular point is justified separately.
- **Charts.** `BijOn`, `MapsTo`, `LeftInvOn` and `RightInvOn` scope inverse
  identities to the chosen neighborhoods. An invertible derivative is
  represented by a continuous linear equivalence. The split domain of the
  implicit function theorem uses a product for Mathlib's block calculus:
  `SplitCoordinates` transports the `WithLp 2` pair to the product and
  `JointEuclideanNorm` gives the squared length. This is a continuous
  linear identification, not an assertion that the maximum and Euclidean
  norms agree. The slit annulus uses `ℂ` as the real Euclidean plane.
  Polar coordinates admit signed radii; the principal sector uses a
  positive radius and `[0,2π)`. The function descended through the polar
  map is required to be smooth only off the origin.
- **Higher derivatives.** `Mixed f i j` differentiates in `j` first.
  `IteratedPartial` lists the indices in execution order, with permutations
  modeled by `List.Perm`. `CoordinateSmooth` requires existence at every
  stage, with continuous functions at order zero. `SmoothnessBridge`
  compares it with `ContDiffOn` on open sets. Four-corner differences use
  nonzero side lengths and real punctured limits. The Hessian argument
  normalizes by an invertible linear change, controls the error uniformly
  over directions and pulls back the strict minimum. Its relative error
  bound is strict only away from the center.

An open record has null declaration and alias. A counterexample and a
corrected statement, when present, have separate source IDs and are linked
in `coverage/issues.json`. The Jacobian conjecture is recorded as a
proposition to be decided, not asserted as a theorem.
