# Stephen Abbott: Understanding Analysis

Chapter 2 is fully formalized: all 319 inventoried source items, including all
exercises and epilogue claims, have verified Lean proofs.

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
| 3 | 0 | 0 | 250 | 0 |
| 4 | 0 | 0 | 276 | 0 |
| 5 | 0 | 0 | 277 | 0 |
| 6 | 0 | 0 | 579 | 0 |
| 7 | 0 | 0 | 521 | 0 |
| 8 | 0 | 0 | 691 | 0 |

The scoped build and axiom audit pass for 1,062 declarations (1,741 constants
including aliases). Only propext, Classical.choice, and Quot.sound occur as
axiom dependencies. The full repository lake build passes (3,711 jobs), and
all 19 checker regression tests pass. The saved verification record matches
the current manifest and Lean source hashes.
Remaining text blocks are review units, not mathematical item counts.

The final Chapter 2 constructions include genuine non-Archimedean hyperreal
countermodels, positive decreasing divergent series with summable minimum,
Riemann rearrangement to any real target, and the conditional Cauchy-product
examples and limit theorem. All Chapter 2 source images (PDF 51–96) have complete
reviews and no pending source items. The two Chapter 1 metatheory reports above
remain unproved; Chapters 3–8 remain outside this completed chapter scope.
