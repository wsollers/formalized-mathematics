# Analysis I: mathematical conventions

Use the repository's pinned Mathlib. `Tao.lean` and `Tao/Analysis1.lean`
collect imports without changing the Lake configuration. A record's `file`
is relative to this directory. The namespace for Chapter 1 is
`Tao.Analysis1.Chapter01`. Each readable alias refers directly to the
source-labelled declaration; helpers and aliases do not add records.

## Chapter 1

- A series in a specified order is a limit of initial sums over
  `Finset.range n`, not an unconditional sum. The matrix in Example 1.2.5
  has finite support in each row and column. Both **iterated** sums exist;
  no joint summability is assumed.
- Compact interval integrals compute truncations. The improper integrals
  use `Tendsto` with independent cutoffs at the two ends of the real line.
  In Example 1.2.6 the reversed outer integral is independent of the value
  assigned to the divergent slice at zero.
- A punctured limit ignores the assigned value at its center. `limUnder`
  in an iterated limit is justified by convergence of the relevant inner
  limits, at least eventually in the outer variable.
- Coordinate derivatives use one-variable restrictions. Total
  differentiability on the plane is stronger, as shown by the diagonal
  test for the first partials in Example 1.2.11.
- In Example 1.2.13 the ambient plane is `EuclideanSpace ℝ (Fin 2)`.
  The Hausdorff bound concerns whole polygonal traces, while length is
  the sum of individual Euclidean edge lengths.

## Chapter 2

- In `Tao.Analysis1.Chapter02`, `ℕ` includes zero and `ℕ+` starts at
  one. `Generated` witnesses membership by a chain from zero. A model's
  carrier, point and total self-map encode the first two Peano requirements.
  `PeanoLaws` adds the other three, with induction over all predicates.
  This full induction, not a first-order fragment, supports the proof
  that arbitrary such presentations are isomorphic.
- The four-cycle and the five-state counters have different successors.
  Unsigned two-byte arithmetic wraps modulo 65536. The half grid uses
  `ℕ × Bool`, with the second coordinate selecting the extra half.
- `AddByCounting` and `MultiplyByAdding` recurse on the **left** input;
  `PowerByMultiplying` recurses on the exponent and starts at one even
  for base zero. Right-input laws connect the operations to Lean's
  ordinary arithmetic. `Positive` means nonzero. `GapLe` and `GapLt` use
  an additive witness, with distinct endpoints for strict comparison.
- `DivideByCounting q n` counts up to the dividend `n` with a carry at
  `q`. The reconstruction and remainder bound require a positive divisor.
  The comparison with `n / q` and `n % q` follows the independent proof.
- `Illustrations` is not an input to the arithmetic development. It
  handles the opening decimal questions by positional lists (units
  first) and limits of ordered truncations. For the aside on infinity,
  a p-adic number can have an unending digit expansion, not infinite
  norm. Induction by adding one fails on the full p-adic field.
