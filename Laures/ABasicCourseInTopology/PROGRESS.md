# Formalization progress

Gerd Laures and Markus Szymik, *A Basic Course in Topology* (2025).
Lean was not run and the proofs remain unverified. Counts are source-item
records, not proof checks. Separate counterexamples and corrections do not
close a false original statement.

| Scope | Implemented | Referenced | Open | Total |
|---|---:|---:|---:|---:|
| 1.1 | 58 | 3 | 1 | 62 |
| 1.2 | 34 | 4 | 1 | 39 |
| 1.3 | 32 | 3 | 0 | 35 |
| 1.4 | 26 | 14 | 0 | 40 |
| Chapter01, PDF 12–28, printed 1–17 | 150 | 24 | 2 | 176 |
| Book to date | 150 | 24 | 2 | 176 |

Chapter01 includes the four sections, supplements, figure claims and Exercises
1–23, including all lettered and primed parts. Of 54 records classified as
exercises, 52 have draft solutions and two retain the original statements as
open. The following are recorded with refutations and repairs:

- Exercise 4: the circle restriction is twice the unit discrete distance.
  It induces the discrete topology. Both requested local bases are included.
- Exercise 12: the proposed unions miss the full singleton space. The
  corrected construction uses the usual ray subbasis.

The detailed inventory and exclusions are in `coverage/manifest.json` and
`coverage/issues.json`. Next: Chapter02, PDF 29–49. Chapters 02–11,
including the outlook, are not yet included in the totals.
