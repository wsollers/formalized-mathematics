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

Examples 7–10 (printed pp. 3–4, PDF 20:21–21:46) use
`SegmentFunction a b`, the continuous real functions on the subtype
[a,b]. Compactness gives attainment in (9.6) (`p020_l24`).
`onSegment` extends values to the line solely for integration and
differentiation within the interval. The operations depend only on
the original values. The uniform distance allows a = b. For the
integral distance and derivatives we take a < b as in the Riemann
integral of Volume I. On a singleton every integral distance vanishes.

For (9.7), `p021_l03` uses Volume I §6.2 Exercise 4(c)
(`exercise_6_2_4_c`, in `Chapter06/Bonnet.lean`). Its proof applies
finite Minkowski to the terms scaled by the appropriate power of
the cell widths and passes to the Riemann sum limits. For the
infinite exponent in Example 8, `p021_l10` takes a level c strictly
below the greatest error M and uses the positive part of the error
above c divided by M − c. This weight lies between zero and one
and has positive integral by §6.2 Exercise 1(a). The weighted lower
estimate and the constant upper estimate give the stated limit.

In Example 9, `Proper` from Volume I is defined by tagged Riemann
sums. The almost-everywhere relation in `p021_l19` uses volume
restricted to the interval. Exercise 1(b) of §6.2 proves the
nonnegative zero-integral criterion used in `p021_l16`.
`p021_l21` lifts the distance to the quotient by proving independence
of both representatives. For Example 10, `p021_l31` uses derivatives
within the interval, including the one-sided derivatives at its
endpoints. Formula (9.8) is the product distance of this list. The
motion interpretation `p021_l36` specializes the bound to order two.
