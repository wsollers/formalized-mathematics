# Introduction to Real Analysis: coverage

**Lean was not run and the proofs remain unverified.** `implemented` counts
written definitions and proof scripts, `referenced` counts reused notions,
and `open` counts original statements not established as written. The
[manifest](coverage/manifest.json) counts source records, not problems.

| Chapter | Reviewed scope | Implemented | Referenced | Open |
|---|---|---:|---:|---:|
| 1 | PDF 13–33 (printed 1–21), §§1.1–1.3; hints PDF 371–372 | 221 | 15 | 7 |
| 2 | PDF 34–63 (printed 22–51), §§2.1–2.5; hints PDF 372–374 | 367 | 15 | 4 |
| **Total** | **629 source records** | **588** | **30** | **11** |

Next: Chapter 3, PDF 64 (printed 52).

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

Chapter 2 adds 386 source records. It covers the five sections, their
26, 17, 15, 18 and 17 exercises respectively, including subparts, figures
and selected hints. Both uncountability constructions are represented.
The four additional [open readings](coverage/issues.json) have separate
obstructions and corrected statements:

- PDF 43: equality in the triangle inequality also allows a zero factor.
- PDF 61: the inclusive grid test includes 1, which has only one expansion
  when the integer part stays zero.
- Exercise 2.5.14: a trailing zero changes length but not the finite sum.
- Hint to Exercise 2.4.14: the decrement inequalities give an upper bound
  for the cut, not a member. The exercise itself uses the corrected step.

This is a source and proof-text pass only. **Lean was not run and the
proofs remain unverified.**
