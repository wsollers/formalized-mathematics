# Kaplansky formalization progress

On 2026-12-10 the owner ordered the previous hand-built implementation withdrawn.
The purge removes all previous section Lean files and supporting declarations.
Zero items are implemented or verified. All source inventory and completed
audits are retained. Sections 1.1-1.3 are audited and will not be re-audited.
Formalization restarts at Section 1.1 using Mathlib; later sections are audited
immediately before formalization. The diagrams are retained under figures/.

| Section | Items | Verified | Cited from Mathlib | Proved here | Open |
|---|---:|---:|---:|---:|---:|
| 1.1 | 27 | 0 | 0 | 0 | 27 |
| 1.2 | 57 | 0 | 0 | 0 | 57 |
| 1.3 | 70 | 0 | 0 | 0 | 70 |
| 1.4 | 39 | 0 | 0 | 0 | 39 |
| 1.5 | 17 | 0 | 0 | 0 | 17 |
| 2.1 | 27 | 0 | 0 | 0 | 27 |
| 2.2 | 15 | 0 | 0 | 0 | 15 |
| 2.3 | 31 | 0 | 0 | 0 | 31 |
| 2.4 | 4 | 0 | 0 | 0 | 4 |
| 2.5 | 5 | 0 | 0 | 0 | 5 |
| 2.6 | 21 | 0 | 0 | 0 | 21 |
| 3.1 | 29 | 0 | 0 | 0 | 29 |
| 3.2 | 15 | 0 | 0 | 0 | 15 |
| 3.3 | 17 | 0 | 0 | 0 | 17 |
| 3.4 | 6 | 0 | 0 | 0 | 6 |
| 4.1 | 35 | 0 | 0 | 0 | 35 |
| 4.2 | 25 | 0 | 0 | 0 | 25 |
| 4.3 | 40 | 0 | 0 | 0 | 40 |
| 4.4 | 25 | 0 | 0 | 0 | 25 |
| 5.1 | 44 | 0 | 0 | 0 | 44 |
| 5.2 | 19 | 0 | 0 | 0 | 19 |
| 5.3 | 40 | 0 | 0 | 0 | 40 |
| 6.1 | 9 | 0 | 0 | 0 | 9 |
| 6.2 | 11 | 0 | 0 | 0 | 11 |
| 6.3 | 15 | 0 | 0 | 0 | 15 |
| A1 | 13 | 0 | 0 | 0 | 13 |
| A2 | 4 | 0 | 0 | 0 | 4 |
| A3 | 9 | 0 | 0 | 0 | 9 |

Numbered theorems verified: **0/79**.

Validation: `lake build` and the Kaplansky checker pass with zero declarations.
This validates the purge scaffold, not any mathematical statement.
