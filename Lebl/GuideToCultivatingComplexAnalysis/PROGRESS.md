# Guide to Cultivating Complex Analysis: coverage

**Lean was not run. All drafts remain unverified.** `implemented` counts
authored definitions and proof scripts, `referenced` counts direct reuse
and `open` counts unresolved source items. These are source records, not
results of proof checking.

| Unit | PDF | Exercise headings | Implemented | Referenced | Open | Total |
|---|---:|---:|---:|---:|---:|---:|
| Introduction and Chapter 1, The Complex Plane | 6–25 | 33 | 186 | 13 | 0 | 199 |
| Chapter 2, Holomorphic and Analytic Functions | 26–51 | 61 | 200 | 19 | 4 | 223 |
| Chapter 3, Line Integrals and Rudimentary Cauchy Theorems | 52–90 | 97 | 265 | 15 | 2 | 282 |
| Chapter 4, The Logarithm and Cauchy | 91–121 | 52 | 177 | 6 | 19 | 202 |
| Cumulative | 6–121 | 243 | 828 | 53 | 25 | 906 |

Chapter 1 includes §§1.1–1.5, including the optional cross ratio. There
are 8, 5, 9, 7 and 4 exercise headings respectively. The 36 exercise
records separate 1.1.5(a–c) and 1.1.8(a–b). The preliminary strip
argument for 1.2.4 and independent hint claims are not extra headings.
The [manifest](coverage/manifest.json) and [issues](coverage/issues.json)
record the individual items and exclusions. No known mathematical gaps
remain in this unit; the proof scripts still require a separate Lean pass.

Chapter 2 includes §§2.1–2.4, including conformality. The four sections
have 8, 23, 12 and 18 exercise headings, respectively, represented by
9, 28, 14 and 19 exercise records. All 61 headings have drafts. The
four open records concern two potentially misleading pointwise readings
of derivative notation on page 33 and two informal asymptotic claims
about Airy solutions on page 49. The separate counterexamples and
correction do not count as additional exercises. The initial-value
problem itself has a series construction for arbitrary complex data.
These drafts have **not** been compiled or checked by Lean.

Chapter 3 covers §§3.1–3.5: paths and chains, primitives and Cauchy's
formula, consequences for analytic functions, limits and parameter
integrals, and Schwarz's lemma and automorphisms. The sections have
14, 27, 36, 10 and 10 exercise headings, respectively, represented by
19, 32, 41, 12 and 17 exercise records. All 97 headings have drafts or
direct references. The two open records concern regularizing a holomorphic
image at critical points (page 57) and interpreting a derivative bound
using only the domain (page 72). The latter has a counterexample for a
fixed order and a corrected asymptotic estimate for large orders. Lean
was not run; these drafts remain unverified.

Chapter 4 covers §§4.1–4.7, including homotopy, Green's theorem and
piecewise regular boundaries. The sections have 9, 6, 10, 9, 6, 5 and 7
exercise headings, represented by 10, 8, 12, 12, 7, 5 and 7 exercise
records. Of the 52 headings, 48 have drafts or direct references.
Exercises 4.6.5, 4.7.1, 4.7.5 and 4.7.7 remain open; the last has a
draft of the global-to-local implication and a finiteness argument.

The other open items include two literal zero cases, two deferred
converses about simple connectivity, the twice-punctured-plane
commutator, Green's formula for general unit-index cycles and its
consequences, local separation, the Jordan theorem and constructing
the oriented boundary. Reductions from Green's formula and from local
separation are separate from those missing proofs. Lean was not run;
all scripts, including the regular-slice homotopy, are unverified.

**Next:** Chapter 5, Counting Zeros and Singularities, PDF page 122. The source
inventory has 607 exercise headings in total.
