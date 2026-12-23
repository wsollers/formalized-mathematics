# Representation notes

## Chapter 9

For §9.1.1 Definition 1 (printed p. 1, PDF 18:9–24),
`definition_9_1_1_printed` preserves all three printed conditions.
The scan at line 17 reads d(x₁,x₂) = d(x₂,x₂). The first clause then
implies x₁ = x₂ for arbitrary points. The real line in Example 1
already refutes this reading, as proved in `p018_l17_obstruction`.
The word “symmetry” and the return trip at lines 25–28 determine
the intended exchange of arguments in `definition_9_1_1`.

Distances are explicit functions on a carrier so the same type can
have several distances. `definition_9_1_1.toMetricSpace` equips the
carrier with the resulting Mathlib metric structure.
`definition_9_1_1.ofMetricSpace` reads the three axioms from that
structure. The proof of `p018_l25` derives nonnegativity from the
corrected clauses before the examples use it.

For §9.1.1 Examples 1–2 (printed p. 2, PDF 19:4–25), the upward
convexity convention describes a graph strictly above its chords.
This is `StrictConcaveOn ℝ (Ici 0)`. The scan includes zero in the
domain of the function. Decreasing secant slopes imply strict increase
by nonnegativity on the unbounded ray (`p019_l16`). Applying the
strict chord inequality separately at a and b gives `p019_l18`
for any positive lengths, including the printed range a ≤ b. These
two properties prove the triangle inequality in (9.2) (`p019_l09`).
For the bounded example `p019_l21` computes the secant slopes directly.

Examples 3–6 (printed pp. 2–3, PDF 19:26–20:20) use real coordinates
indexed by `Fin n`. For (9.4) the scan reads p ≥ 1. The proof of
`example_9_1_3` uses `Real.Lp_add_le` for the finite Minkowski
inequality cited from §5.4.2. Formula (9.3) is the case p = 2.
Example 5 uses that same formula without a normalization by the
number of measurements. The OCR text moves fragments of the
formulas to PDF 19:45–46.

For Example 4 a vertex is a Boolean word and an edge changes exactly
one position. The supplied proof of `example_9_1_4` builds a walk
inductively and compares it with every other walk. For (9.5) we
require positive dimension so the maximum is attained. The supplied
proof of `example_9_1_6` bounds the power distance between the maximum
coordinate distance and its product with n raised to the power 1/p.
