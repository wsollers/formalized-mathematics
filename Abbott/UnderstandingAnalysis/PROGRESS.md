# Stephen Abbott: Understanding Analysis

Chapters 2 through 7 have verified entries for all numbered exercises.
Chapter 7 has 153 verified source items, including 112 exercise entries
covering all 57 numbered exercises, and 59 supporting declarations.
All 34 rendered pages (PDF 224–257) have complete audits. The next
section is 8.1.

Chapter 1 contains 360 verified source items and 61 supporting declarations.
All Chapter 1 exercises are verified. All 37 source pages (PDF 14-50) have
complete image reviews. Two epilogue reports remain inventoried but unproved:

- Continuum-hypothesis independence: a formal object theory and relative
  consistency assumptions must be specified and the metatheorem proved.
- Arithmetic incompleteness: effective axiomatizability and sufficient strength
  are missing from the informal wording; a precise metatheorem remains unproved.

Neither report is assumed as an axiom or counted as verified. See coverage/issues.json.

| Chapter | Verified items | Inventoried/unproved | Pending text blocks | Complete page audits |
|---|---:|---:|---:|---:|
| 1 | 360 | 2 | 0 | 37 |
| 2 | 319 | 0 | 0 | 46 |
| 3 | 186 | 0 | 0 | 25 |
| 4 | 213 | 0 | 0 | 34 |
| 5 | 109 | 0 | 0 | 23 |
| 6 | 205 | 0 | 0 | 45 |
| 7 | 153 | 0 | 0 | 34 |
| 8 | 0 | 0 | 691 | 0 |

The scoped build and axiom audit pass for 2,336 declarations (3,881 constants
including aliases). Only propext, Classical.choice, and Quot.sound occur as
axiom dependencies. The full repository lake build passes (5,094 jobs), and
all 19 checker regression tests pass. The saved verification record matches
the current manifest and Lean source hashes.
Remaining text blocks are review units, not mathematical item counts.

Chapter 3 includes the zero measure and perfectness of the Cantor set,
the sum of two Cantor sets, both Heine–Borel arguments, and Baire category.
The epilogue proves that the continuous functions differentiable somewhere
on [0,1] form a meagre set. See REPRESENTATION.md for the endpoint convention.

Chapter 4 includes both completeness proofs of the intermediate value
theorem, the continuous extension theorem, and the classification of
discontinuity sets. The epilogue constructs functions with prescribed
Fσ discontinuity sets and monotone functions with prescribed countable
jump sets.

Chapter 5 includes Darboux's theorem, the mean value theorems, both forms
of L’Hôpital's rule, the sawtooth series and its uncountably many
maximizers, and Hardy's result for the Weierstrass cosine series. The
epilogue covers prescribed corners, almost-everywhere differentiability
of monotone functions and continuous primitives.

Chapter 6 covers uniform convergence, differentiation of limits, function
series, Abel's theorem, Taylor remainders and polynomial approximation.
The interpolation proof constructs polygonal approximants and expands
them in hinges. The issue register records the moving pole in Exercise
6.3.5(c), the dependence on grid choice after Exercise 6.7.3 and a
counterexample to the epilogue's claim about polygonal products. The
grid result does not establish divergence for the full sequence of
even-degree interpolants.

Chapter 7 covers Darboux sums, Riemann integrability, uniform and bounded
convergence, both parts of the Fundamental Theorem of Calculus, and
Lebesgue’s criterion. Exercise 7.6.13(b) includes a proof with a bounded
composition and a counterexample to the unrestricted statement. The
epilogue includes a derivative whose improper integral converges although
the derivative is not Lebesgue integrable. Chapter 8 remains pending.
