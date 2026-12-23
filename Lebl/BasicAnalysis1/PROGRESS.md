# Basic Analysis I: coverage

**Build status**

Lake includes this book in the [default build](../../BUILD.md).
The book aggregate imports 142 modules. Its local build target is
`lake build Lebl.BasicAnalysis1`. The 32 open records
track statements that remain unresolved as printed. See the
[issue register](coverage/issues.json).

## Source inventory

Implemented
counts authored definitions and complete proof scripts, referenced counts
directly reused notions, and open counts source statements not established
as stated. Counts are source records, not distinct exercises.

| Chapter | Reviewed scope | Implemented | Referenced | Open |
|---|---|---:|---:|---:|
| 0 | Introduction, §§0.1–0.3, PDF/printed 5–22 | 131 | 16 | 1 |
| 1 | Real Numbers, §§1.1–1.5, PDF/printed 23–50 | 218 | 6 | 1 |
| 2 | Sequences and series, §§2.1–2.6, PDF/printed 51–112 | 333 | 6 | 5 |
| 3 | Continuous functions, §§3.1–3.6, PDF/printed 113–154 | 245 | 24 | 6 |
| 4 | The derivative, §§4.1–4.4, PDF/printed 155–180 | 169 | 19 | 3 |
| 5 | The Riemann integral, §§5.1–5.5, PDF/printed 181–226 | 237 | 5 | 4 |
| 6 | Sequences of functions, §§6.1–6.3, PDF/printed 227–254 | 187 | 10 | 4 |
| 7 | Metric spaces, §§7.1–7.6, PDF/printed 255–300 | 276 | 54 | 8 |
| **Total** | **539 of 539 exercise headings** | **1796** | **140** | **32** |

Chapter 0 covers the 34 labeled results, definitions and examples
0.3.1–0.3.34, all exercises 0.3.1–0.3.27 with subparts and the hint to
Exercise 5, and mathematical claims outside numbered items. The rendered
pages were reviewed through the blank page 22.

Exercise 0.3.26: the first identity fails for an empty index type if the
minuend is smaller than the ambient universe. The draft includes a
counterexample, the nonempty-index result and the unrestricted second
identity. See [issues](coverage/issues.json) and the [manifest](coverage/manifest.json).

Chapter 1 covers all 59 exercise headings (14, 17, 9, 10, 9 by section),
including subparts, the optional decimal section, and mathematical material
in prose, figures, hints and footnotes. Both Cantor arguments, the dyadic
bijections, the order characterization of the reals and the digit arguments
have been checked by Lean. Page 50 has only a running header and number.

Page 34, lines 13–15: the assertion about *all* finite sets omits the
nonemptiness assumption in the cited exercise. The empty set refutes
attainment; the corrected claim is included separately.

Chapter 2 covers 85 numbered results, examples, remarks and definitions,
all 100 exercise headings (23, 16, 20, 9, 17, 15 by section) in 147
exercise records, and unnumbered claims, hints and corrections. The modules
include the nested-interval and peak constructions, the Cauchy criterion,
ordered series and conditional rearrangements, Mertens multiplication,
power series including endpoint examples, Cesàro sums and double sums.

Five source readings remain open, with separate refutations and corrections:
ratios can approach their limit from below (p. 69); tail extrema can be
subsequences (p. 75); Exercise 2.5.13(b) cannot have a nonzero term
limit when the even partial sums converge; and both quotient arguments
on pp. 106–107 require a nonzero argument. The power series themselves
still converge at zero. See the [issue register](coverage/issues.json).

Chapter 3 covers 69 numbered items and all 93 exercise headings
(16, 19, 17, 17, 9, 15 by section), with 31 lettered parts and 110
exercise records. The modules include relative and one-sided limits,
continuity and discontinuity examples, nested bisection, odd-degree
roots, uniform extension, sharp slope bounds, infinite limits, periodic
coordinates and monotone maps with densely distributed jumps.

Six records remain open as printed. The two approximation arguments on
page 126 restrict samples to `(0,1)` without restricting the centers.
The chord formula on page 129 allows equal endpoints, and the radius
argument on page 141 allows a zero divisor. Example 3.6.5 and Exercise
3.6.4 both include a proposed jump at zero, where the staircase is
continuous relative to `[0,1]`. The [issue register](coverage/issues.json)
links the refutations and corrections.

Chapter 4 covers 30 numbered items and all 50 exercise headings
(16, 15, 11, 8 by section), including 15 lettered parts in 58 exercise
records. The modules cover relative derivatives, the mean value and
Darboux theorems, Taylor approximation, and the optional inverse function
section. They include one-sided extension arguments, a continuous nowhere
differentiable function and a smooth function whose Taylor series at zero
diverges at every other point.

Three literal readings remain open. Exercise 4.1.8 uses a reciprocal
at a possible zero of the base when the exponent is zero; the corrected
rule treats the constant power separately. Page 171 needs a degree
upper bound, not equality, for approximation with little-oh error.
Page 177 needs the filled inverse slope at the center, not an ordinary
quotient there. Each [issue](coverage/issues.json) links to a separate
counterexample and correction.

Chapter 5 covers 52 numbered items and all 71 exercise headings
(15, 18, 13, 11, 14 by section), including 36 lettered parts in 93
exercise records. The modules use closed-cell Darboux sums, refinement,
fine meshes and arbitrary tags. They compare values with Mathlib's
interval integral only when both integrals exist. They also cover the
fundamental theorems, logarithms and powers, improper integrals, the
integral test, principal values and convolutions.

Four [issues](coverage/issues.json) remain open. The width formula on
page 183 needs a starting index of one, the exponential secant in
Exercise 5.4.8 needs distinct endpoints, and Exercise 5.5.12 needs local
integrability. Each has a separate refutation and correction. The
non-elementarity of the Gaussian primitive on page 203 (`p203_l43`)
remains open. A new partial proof rules out a constant plus a rational
multiple of the Gaussian on every nonempty open interval. After clearing
denominators, coprimality forces the denominator to divide its derivative.
It must be constant, and the linear coefficient then raises the numerator's
degree. Extending this obstruction to all elementary expressions still
requires a differential-algebraic reduction.

Chapter 6 covers 35 numbered items and all 45 exercise headings
(14, 22, 9 by section), with 28 lettered parts in 62 exercise records.
The modules distinguish pointwise, uniform and compact convergence, and
cover interchange of limits, Riemann integrals, derivatives and power
series. They include the two levels of pointwise approximation of the
rational indicator, Picard iteration at arbitrary initial times, Peano
existence, finite-time blowup and an integral but not classical solution.

Four [issues](coverage/issues.json) remain open as printed. Page 237
asserts both non-elementarity of a primitive and impossibility of a
fixed-index definite integral evaluation. The limit calculation needs
neither assertion. For Example 6.2.5 (`p237_l186`) a supplied partial
proof excludes a constant plus rational multiples of the sine and
cosine with the same quadratic phase. Differentiate the proposed
identity and sample at alternating zeros of sine and cosine. The two
resulting polynomial identities together contradict the rational
differential equation obstruction from page 203. The general reduction
from elementary antiderivatives remains open. This also leaves the
separate question about a definite integral (`p237_l185`) untouched.

On page 239, dropping derivative continuity preserves
differentiability but not the full continuous-derivative conclusion.
On page 246, dependence on time alone does not guarantee a primitive.
The latter two claims have separate counterexamples and corrections.

Chapter 7 covers 89 numbered items and all 94 exercise headings
(13, 18, 14, 20, 18, 11 by section), including 77 lettered parts in 140
exercise records. The modules cover real-valued metrics, sphere paths,
subspaces, connectedness, sequence limits, completeness, compactness,
function spaces, continuity and fixed points. They distinguish Euclidean
closed-and-bounded compactness from the general complete-space criterion
using finite nets. The Picard proof uses a contraction on constrained paths.

Eight literal readings remain open. The centered definition of boundedness
requires an ambient point on page 261, in Exercise 7.2.16 and in Proposition
7.4.9. The negative-center ball on page 265 has a sign error. Page 293 and
Exercise 7.5.16 need domain membership at the cluster point. Exercise
7.5.10(c) requires two nonempty factors, and Exercise 7.6.10 needs a
nonempty carrier to exhibit a constant value. Each [issue](coverage/issues.json)
links to a counterexample and a separate correction.

Volume I ends with further reading (301–302), the index (303–308) and
notation (309–312). These are navigation resources, not additional
exercises. The [manifest](coverage/manifest.json) contains 1,968 source
records across Chapters 0–7. Heading coverage includes open statements.
