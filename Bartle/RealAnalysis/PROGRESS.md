# Introduction to Real Analysis: coverage

**Lean was not run and the proofs remain unverified.** `implemented` counts
written definitions and proof scripts, `referenced` counts reused notions,
and `open` counts original statements not established as written. The
[manifest](coverage/manifest.json) counts source records, not problems.

| Chapter | Reviewed scope | Implemented | Referenced | Open |
|---|---|---:|---:|---:|
| 1 | PDF 13–33 (printed 1–21), §§1.1–1.3; hints PDF 371–372 | 221 | 15 | 7 |
| 2 | PDF 34–63 (printed 22–51), §§2.1–2.5; hints PDF 372–374 | 367 | 15 | 4 |
| 3 | PDF 64–107 (printed 52–95), §§3.1–3.7; hints PDF 374–377 | 435 | 12 | 16 |
| 4 | PDF 108–130 (printed 96–118), §§4.1–4.3; hints PDF 377–378 | 249 | 3 | 3 |
| **Total** | **1,347 source records** | **1,272** | **45** | **30** |

**Paused after Chapter 4.** If requested, the next location is Chapter 5,
PDF 131 (printed 119).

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

Chapter 3 adds 463 records. The seven sections contain respectively 17,
23, 17, 16, 14, 10 and 15 exercises (112 in all), including subparts.
The review includes the two subsequence constructions, numerical estimates,
ordered series and selected hints. Each of the sixteen additional
[open readings](coverage/issues.json) has an obstruction and a separate
correction. These are issues with the literal statements or proof steps,
not omissions of the surrounding exercises:

- §3.1: a shifted cutoff can be nonpositive; the factorial hint has
  equality at four.
- §3.2: a principal root at zero is nonnegative, not strictly positive.
- §3.3: the first dyadic harmonic lower bound, the upper bound in the
  doubling-block hint and the first Euler lower bound allow equality.
  The quoted harmonic workload is not necessary to exceed 50.
- §3.4: weak increase allows peaks; closed halves need not partition
  later labels; the least-index bisection does not select every odd label.
- §3.5: the last harmonic summand attains its lower bound. The sixth
  cubic increment is larger than quoted; the seventh iterate independently
  supplies the sharper bound on the sixth error.
- §3.6: squaring the root threshold in the hint requires a nonnegative
  threshold.
- §3.7: the first dyadic block and first quadratic comparison give
  equality. The factorial ratio estimate starts at five, not four.

Chapter 4 adds 255 records. The three sections contain 16, 14 and 13
exercises respectively, including their subparts. The pass includes the
seven figures, the two directions of infinite approach and output, and
the selected hints. The three additional [open readings](coverage/issues.json)
have separate counterexamples and corrections:

- Hint 4.1.10(a): at 2 both sides of the strict error bound vanish.
- Hint 4.1.10(b): the first denominator swaps the coefficients of the
  exercise, and the strict bound also fails at −1.
- Theorem 4.2.4(b): read on its own, the denominator hypotheses do not
  give a limit for the numerator. The quotient law carries forward the
  numerator hypothesis from part (a).

This is a source and proof-text pass only. **Lean was not run and the proofs remain unverified.**
