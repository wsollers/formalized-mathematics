# Basic Analysis II: coverage

**Lean was not run. All drafts remain unverified.** Implemented counts
authored definitions and proof scripts, referenced counts direct reuse,
and open counts claims not established as stated. These are source records,
not proof-checking results. See [the manifest](coverage/manifest.json)
and [issues and exclusions](coverage/issues.json).

| Chapter | Reviewed scope | Implemented | Referenced | Open |
|---|---|---:|---:|---:|
| 8 | Introduction and §§8.1–8.6, PDF/printed 5–64 | 327 | 35 | 9 |
| 9 | §§9.1–9.3, PDF/printed 65–90 | 153 | 6 | 5 |
| **Total** | **117 of 276 exercise headings** | **480** | **41** | **14** |

## Chapter 8 — Several variables and partial derivatives

The introduction is course guidance. Chapter 8 contains 63 numbered
non-exercise headings and 83 exercise headings. Counting lettered parts
separately gives 130 exercise records, including the open part 8.6.7(b);
corrections and counterexamples are counted separately. Page 64 has only
the running header and page number.

| Section | Pages | Exercise headings | Exercise records | Implemented | Referenced | Open |
|---|---:|---:|---:|---:|---:|---:|
| 8.1 Vector spaces, maps, convexity | 7–19 | 20 | 21 | 81 | 13 | 1 |
| 8.2 Norms and matrices | 20–34 | 19 | 37 | 103 | 12 | 3 |
| 8.3 Differentiation | 35–45 | 16 | 25 | 48 | 6 | 1 |
| 8.4 Continuity | 46–50 | 10 | 12 | 25 | 1 | 1 |
| 8.5 Inverse and implicit functions | 51–59 | 11 | 25 | 51 | 3 | 2 |
| 8.6 Higher derivatives | 60–64 | 7 | 10 | 19 | 0 | 1 |

Eight literal readings have separate counterexample and correction drafts:
the denominator in a dependence relation (p. 11), the zero-space identity
norm (p. 22), reversed row indices (p. 30), the open-ball hull hint
(p. 31), local inversion without continuous differentiability (p. 42),
the missing interior witness on a singleton interval (Lemma 8.4.1), the
empty-space fixed-point claim (p. 51), and the strict error bound at zero
(8.6.7(b)). The last correction suffices for 8.6.7(c). The ninth open
record is the global polynomial inverse question on p. 54; a separate
draft treats only the local inverse.

## Chapter 9 — One-dimensional integrals in several variables

The 29 numbered non-exercise headings and 34 exercise headings are
accounted for. There are 50 exercise records including lettered parts;
48 have drafts and two have counterexamples instead of proofs. The
optional drawing in 9.2.15(e) is represented by the mathematical trace
and the accumulation of corners, not a rendered plot.

| Section | Pages | Exercise headings | Exercise records | Implemented | Referenced | Open |
|---|---:|---:|---:|---:|---:|---:|
| 9.1 Differentiation under the integral | 65–70 | 9 | 14 | 29 | 0 | 0 |
| 9.2 Path integrals | 71–82 | 15 | 25 | 75 | 3 | 3 |
| 9.3 Path independence | 83–90 | 10 | 11 | 49 | 3 | 2 |

Five records remain open:

- On p. 74, two simple loops with the same image need not start at the
  same point. The draft moves the seam before constructing an interval
  bijection, with a shifted square as the obstruction.
- The extension on p. 77 and its exercise 9.2.14 are separate records.
  Two squares meeting at one vertex allow reversal of just one lobe,
  changing the integral of `y dx` from `−2` to `0`.
- The ordered ball-chain hint for 9.3.7 is not established. The proof of
  the exercise uses normalized potentials on overlapping charts instead.
- In 9.3.10 the distinct intersection count does not bound winding.
  A circle traversed twice meets the cut in only one point. The drafts
  give the integer period and a bound using parameter visits.

**Next:** Chapter 10, PDF/printed p. 91. Chapters 10–11 remain. Lean was
not run; all proofs are unverified.
