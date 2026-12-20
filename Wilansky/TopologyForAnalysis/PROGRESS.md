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
| 2.1 | 41 | 2 | 4 | 47 |
| 2.2 | 43 | 8 | 0 | 51 |
| 2.3 | 37 | 0 | 0 | 37 |
| 2.4 | 6 | 4 | 1 | 11 |
| 2.5 | 91 | 4 | 2 | 97 |
| 2.6 | 71 | 0 | 1 | 72 |
| Chapter02, PDF 29–45, printed 9–25 | 289 | 18 | 8 | 315 |
| Cumulative | 412 | 46 | 12 | 470 |

## Chapter 1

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

## Chapter 2

Inspected the 17 rendered pages. Locators use text-layer lines, including
the extracted body rather than detached problem labels on multi-column
pages. The 19 modules are **uncompiled, unverified Lean drafts**. The
inventory covers 98 numbered problems (46 ordinary, 39 in the 100 series
and 13 in the 200 series), with 150 implemented and two open records of
kind `problem`. Definitions, hints, refutations and repairs are separate.

| Section | Ordinary | Supplementary |
|---|---|---|
| 2.1 | 1–6 | 101–104, 201–202 |
| 2.2 | 1–10 | 101–104 |
| 2.3 | 1–6 | 101–109, 201–202 |
| 2.4 | — | — |
| 2.5 | 1–17 | 101–110, 201–205 |
| 2.6 | 1–7 | 101–112, 201–204 |

Eight items remain open:

- The note to §2.1 Problem 201 gives four further labeled counts for
  four through seven points. These need certified enumeration beyond
  the small cases in Problems 201 and 202.
- §2.4 Example 1 distinguishes the two integer metrics from their common
  topology; the literal identification is false.
- §2.5 Example 1 needs a nonempty set for real infimum distance. The
  extended-distance draft also covers the empty set.
- §2.5 Problem 202 fails on the empty space.
- §2.6 Problem 201(b) fails for inclusive disjunction. The exclusive
  reading has its own proof draft.

[Issues and exclusions](coverage/issues.json) separate these source
qualifications from proof verification. Chapters 3–14 and the appendix
remain. Next: Chapter03, PDF 46–65, printed 26–45.
