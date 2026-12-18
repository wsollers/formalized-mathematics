# Guide to Cultivating Complex Analysis: coverage

**Lean was not run. All drafts remain unverified.** `implemented` counts
authored definitions and proof scripts, `referenced` counts direct reuse
and `open` counts unresolved source items. These are source records, not
results of proof checking.

| Unit | PDF | Exercise headings | Implemented | Referenced | Open | Total |
|---|---:|---:|---:|---:|---:|---:|
| Introduction and Chapter 1, The Complex Plane | 6–25 | 33 | 186 | 13 | 0 | 199 |
| Chapter 2, Holomorphic and Analytic Functions | 26–51 | 61 | 200 | 19 | 4 | 223 |
| Cumulative | 6–51 | 94 | 386 | 32 | 4 | 422 |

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

**Next:** Chapter 3, Line Integrals and Rudimentary Cauchy Theorems,
§3.1 on PDF page 52. The source inventory has 607 exercise headings
in total.
