# Introduction to Real Analysis: coverage

**Lean was not run and the proofs remain unverified.** `implemented` counts
written definitions and proof scripts, `referenced` counts reused notions,
and `open` counts original statements not established as written. The
[manifest](coverage/manifest.json) counts source records, not problems.

| Chapter | Reviewed scope | Implemented | Referenced | Open |
|---|---|---:|---:|---:|
| 1 | PDF 13–33 (printed 1–21), §§1.1–1.3; hints PDF 371–372 | 221 | 15 | 7 |
| **Total** | **243 source records** | **221** | **15** | **7** |

Next: Chapter 2, PDF 34 (printed 22).

Chapter 1 includes all 22, 20 and 12 exercises respectively, with their
subparts, the figures, and the independent steps in the selected hints.
Review was textual only. The [seven open readings](coverage/issues.json)
each have a separate obstruction and correction:

- §1.1: uniqueness in a vertical fiber does not supply existence. The full
  definition includes both.
- §1.2: the deliberately faulty maximum argument leaves the positive
  integers; Exercise 18 has equality at one.
- §1.3: the empty set has size zero, not a positive size. Label one gives
  zero, not a negative integer. A listing onto an empty set is impossible,
  both in the three-way countability test and in the row-listing proof.
  The countable-union theorem itself needs no nonemptiness assumption.
