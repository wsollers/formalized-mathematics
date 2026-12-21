# Representation

Satish Shirali and Harkrishan L. Vasudeva, *Metric Spaces* (2006).
`Vasudeva.MetricSpaces.Chapter00` is the common namespace for this unit.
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

See `coverage/issues.json` for literal source claims that fail, their
counterexamples, and the corrected statements used in the proofs.
