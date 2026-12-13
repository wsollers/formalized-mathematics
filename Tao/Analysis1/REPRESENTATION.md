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
