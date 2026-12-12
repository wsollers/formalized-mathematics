# Halmos: Naive Set Theory

Mathlib formalization under Halmos/PROMPT.md. Purged the withdrawn encoding
on 2026-12-10 (7c1c748). Mathlib v4.32.1 binaries are installed.
Sections 1 through 25 are complete. The owner subsequently authorized the four
section 2 syntax definitions; these are implemented independently of the proofs.

| Section | Items | Verified | Cited from Mathlib | Proved here | Documented | Open |
|---|---:|---:|---:|---:|---:|---:|
| 01 | 14 | 14 | 13 | 1 | 0 | 0 |
| 02 | 13 | 13 | 6 | 7 | 0 | 0 |
| 03 | 23 | 23 | 15 | 8 | 0 | 0 |
| 04 | 33 | 33 | 29 | 4 | 0 | 0 |
| 05 | 49 | 48 | 30 | 18 | 1 | 0 |
| 06 | 23 | 23 | 11 | 12 | 0 | 0 |
| 07 | 38 | 38 | 27 | 11 | 0 | 0 |
| 08 | 38 | 38 | 23 | 15 | 0 | 0 |
| 09 | 35 | 35 | 19 | 16 | 0 | 0 |
| 10 | 41 | 41 | 24 | 17 | 0 | 0 |
| 11 | 19 | 19 | 9 | 10 | 0 | 0 |
| 12 | 20 | 20 | 14 | 6 | 0 | 0 |
| 13 | 51 | 51 | 35 | 16 | 0 | 0 |
| 14 | 60 | 60 | 39 | 21 | 0 | 0 |
| 15 | 27 | 27 | 7 | 20 | 0 | 0 |
| 16 | 43 | 43 | 9 | 34 | 0 | 0 |
| 17 | 35 | 35 | 12 | 23 | 0 | 0 |
| 18 | 33 | 33 | 12 | 21 | 0 | 0 |
| 19 | 28 | 27 | 13 | 14 | 1 | 0 |
| 20 | 29 | 29 | 7 | 22 | 0 | 0 |
| 21 | 53 | 53 | 36 | 17 | 0 | 0 |
| 22 | 27 | 27 | 10 | 17 | 0 | 0 |
| 23 | 41 | 41 | 20 | 21 | 0 | 0 |
| 24 | 39 | 39 | 35 | 4 | 0 | 0 |
| 25 | 46 | 45 | 36 | 9 | 1 | 0 |

Validation: full lake build and lake build Halmos pass; the Halmos coverage/axiom
audit checks 1,086 declarations using only the permitted axioms; all 25 checker
tests pass. Inventory IDs and protected review fields are unchanged from the purge.
Current total: 855 verified, 3 documented, 0 open. All 858 inventoried items are
accounted for. The strict Halmos complete-book checker passes. The three documented
items remain metatheorems, as required by the owner prompt.
