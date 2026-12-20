# Formalization progress

Albert Wilansky, *Topology for Analysis* (1970). **Lean was not run and
the proofs remain unverified.** Counts describe the source inventory,
not successful proof checks. Wilansky is an opt-in draft library.

| Scope | Implemented | Referenced | Open | Total |
|---|---:|---:|---:|---:|
| 1.1 | 61 | 16 | 1 | 78 |
| 1.2 | 59 | 4 | 3 | 66 |
| 1.3 | 3 | 8 | 0 | 11 |
| Chapter01, PDF 21–28, printed 1–8 | 123 | 28 | 4 | 155 |
| Cumulative | 123 | 28 | 4 | 155 |

Inspected the eight rendered pages and used their text-layer line
numbers for locators. The inventory includes all 27 numbered problems:
§1.1 numbers 1–11 and §1.2 numbers 1–3, 101–104 and 201–209, including
subparts and mathematical hints. Section 1.3 has no problem list.

Four unrestricted claims remain open; each has a separate counterexample
and corrected draft in [the inventory](coverage/manifest.json):

- §1.1 Problem 2(c): an empty intersection can exceed the image.
- §1.2, printed p. 5: the empty set has no real supremum.
- §1.2 Problem 204: a singleton is also equinumerous with its square.
- §1.2 Problem 206: the literal closed-interval formula permits an empty
  piece. The nonempty-piece result includes degenerate singletons.

[Issues and exclusions](coverage/issues.json) distinguish these source
qualifications from proof verification. Chapters 2–14 and the appendix
remain. Next: Chapter02, PDF 29–45, printed 9–25.
