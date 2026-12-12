# Stephen Abbott: Understanding Analysis

Chapters 2 and 3 are fully formalized. Chapter 3 has 186 verified source
items, including 104 exercise entries covering all 47 numbered exercises.
All 25 rendered pages (PDF 97–121) have complete audits. The chapter adds
71 supporting declarations. The next section is 4.1.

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
| 4 | 0 | 0 | 276 | 0 |
| 5 | 0 | 0 | 277 | 0 |
| 6 | 0 | 0 | 579 | 0 |
| 7 | 0 | 0 | 521 | 0 |
| 8 | 0 | 0 | 691 | 0 |

The scoped build and axiom audit pass for 1,319 declarations (2,184 constants
including aliases). Only propext, Classical.choice, and Quot.sound occur as
axiom dependencies. The full repository lake build passes (3,807 jobs), and
all 19 checker regression tests pass. The saved verification record matches
the current manifest and Lean source hashes.
Remaining text blocks are review units, not mathematical item counts.

Chapter 3 includes the zero measure and perfectness of the Cantor set,
the sum of two Cantor sets, both Heine–Borel arguments, and Baire category.
The epilogue proves that the continuous functions differentiable somewhere
on [0,1] form a meagre set. See REPRESENTATION.md for the endpoint convention.
Chapters 4–8 remain pending.
