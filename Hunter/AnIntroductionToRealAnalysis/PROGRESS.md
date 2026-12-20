# Progress

Scope: John K. Hunter, 2012, seven chapters. See [source](SOURCE.md) and
[representation](REPRESENTATION.md). The pinned toolchain compiled all seven
chapters with `lake build Hunter`. The 41 open entries track issues in the
source. Of these, 40 link to corrections. The general gap condition at
`p083_l51` remains unspecified. See [the issue list](coverage/issues.json).

| Unit | PDF | Printed | Numbered labels | Exercise headings | Implemented | Referenced | Open | Records |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Chapter01 · Real numbers | 5–14 | 1–10 | 46 | 0 | 80 | 5 | 5 | 90 |
| Chapter02 · Limits of functions | 15–24 | 11–20 | 25 | 0 | 52 | 2 | 3 | 57 |
| Chapter03 · Continuous functions | 25–42 | 21–38 | 52 | 0 | 106 | 9 | 3 | 118 |
| Chapter04 · Differentiable functions | 43–60 | 39–56 | 42 | 0 | 105 | 7 | 6 | 118 |
| Chapter05 · Sequences and series of functions | 61–76 | 57–72 | 36 | 0 | 107 | 2 | 4 | 113 |
| Chapter06 · Power series | 77–96 | 73–92 | 35 | 0 | 137 | 4 | 8 | 149 |
| Chapter07 · Metric spaces | 97–108 | 93–104 | 55 | 0 | 114 | 5 | 12 | 131 |
| Book total | 5–108 | 1–104 | 291 | 0 | 701 | 34 | 41 | 776 |

The [manifest](coverage/manifest.json) includes all labels 1.1–1.46, 2.1–2.25,
3.1–3.52, 4.1–4.42, 5.1–5.36, 6.1–6.35 and 7.1–7.55,
unnumbered mathematics, and separate refutations and corrected statements.
The five Chapter 1 [open records](coverage/issues.json) are unrestricted readings of
finite and compact extrema, arbitrary open families, the initial reciprocal
in an open interval, and the enlarged dyadic union's upper endpoint.
Chapter 2 has three open statements: exact deletion versus containment, a
changed center in the proof of 2.23, and a strict inequality for a zero
remainder in that proof. Each open item in both chapters has a counterexample
and a correction draft. All numbered Chapter 2 statements have drafts.
The embedded proof requests in §2.2, 2.22 and 2.24 are covered with their
items, including the threshold questions in 2.15 and 2.17. Neither chapter
has separate exercise headings. PDF 24 is blank.

Chapter 3 includes the embedded equivalence and right-limit requests in
§§3.1 and 3.7; there are no separate exercise headings. Its three open
records have counterexamples and corrections: 3.33 needs nonemptiness for
attainment, 3.37 has an incorrect upper bound and maximum, and the converse
suggested after 3.46 fails for a continuous nonmonotone cubic. PDF 42 is blank.

Chapter 4 covers §§4.1–4.5, including the six Taylor computations in
4.35–4.40 assigned inline. There are no separate exercise headings. The six
open readings have separate counterexample and correction drafts: the
endpoint orientation claim on PDF 47, the outward slope in 4.14, a missing
multiplier and two strict inequalities in the chain-rule argument, and the
last coefficient in 4.40. Rolle's theorem and the mean value theorem use
nondegenerate intervals; `p055_l06` records why. The Taylor proof uses
successive derivatives, not continuity of the highest one. PDF 60 is blank.

Chapter 5 covers §§5.1–5.8, including the two index conventions in 5.24,
nowhere differentiability for both sums, the ordered conditional series in
5.25 and the full extended sup-error criteria. There are no separate exercise
headings. Four source readings remain open, each with a counterexample and
correction: the log threshold at zero, the geometric quotient at one, the
majorant sum in 5.23 and the signed scalar in the proof of 5.33.

Chapter 6 covers §§6.1–6.7, including the series appendix and all three
cases of 6.34. There are no separate exercise headings. The count includes
6.14 on PDF 84 once, not its citation on PDF 85. The drafts distinguish
conditional endpoint limits from absolute convergence, derive the derivative
series on the interior, and contrast finite Taylor estimates with convergence
at a fixed argument. Both smooth Taylor failure modes have explicit examples.

The supplied ratio argument for Example 6.12 (`p082_l41`, printed p. 78)
proves that the three displayed limits are one. The existing counterexample
concerns equality of terms, which the display does not assert.

Seven open readings have separate refutations and corrections: two missing
squares, the left-endpoint sign in 6.12, missing dyadic
signs, strict positivity of a scaling factor at zero, the missing coefficient
in the higher derivative formula and the compact-support assertion for the
zero function. The eighth is the general lacunary Tauberian implication, whose
gap hypotheses are unspecified. The specific oscillation and radial limit
in 6.13 have independent proofs.

Chapter 7 covers §§7.1–7.6, including the radial ball question on PDF 102,
all four parts of 7.30, and the Cauchy–Schwarz and Minkowski appendix.
There are no separate exercise headings. The mention of 7.3 on PDF 101
is a citation, not a new example.

The twelve open readings concern the endpoint in 7.1, attainment on an
empty domain, the symmetry argument for 7.12, powers in the maximum norm,
the zero vector space in 7.17, a plane-only ball inclusion, the discrete
ball endpoints in 7.22 and 7.27, the fixed bounding radius, the empty
ambient space in the diameter criterion, and the coordinate inconsistencies
in 7.45 and 7.46. All have correction drafts. Eleven also have counterexample
drafts; the mismatched codomain in 7.45 is not a well-typed assertion.

End of the seven-chapter source at PDF 108, printed 104. There is no next
chapter.
