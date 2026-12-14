# Real Analysis: A Constructive Approach Through Interval Arithmetic

**Lean was not run and the proofs remain unverified.** These are source-record
counts, not counts of independent errors or computer-checked theorems.

| Scope | Implemented | Referenced | Open |
|---|---:|---:|---:|
| Introductory claims, PDF 14–17 | 9 | 0 | 0 |
| Chapter 0 proper, PDF 18–26, §§0.1–0.2 and Exercises 1–11 | 108 | 4 | 3 |
| Chapter 0 delivery including introduction | 117 | 4 | 3 |
| Chapter 1 including the Goldbach appendix, PDF 28–85 | 422 | 53 | 6 |
| Cumulative | 539 | 57 | 9 |

**Next: Chapter 2, PDF 86, printed page 69.** The visual and textual review
ends at PDF 85, printed page 68. `coverage/manifest.json` records proof scripts
and new definitions as `implemented`, direct reuse as `referenced`, and
unresolved readings as `open`.

## Chapter 0

The chapter ends at PDF 26, printed page 9. Both projects, the optional
order and absolute-value questions, hints and the overlap diagram are included.
There is no separate appendix here. PDF 27 is blank.

The three open readings are strict intermediates for coincident endpoints,
the two product comparisons in Exercise 2(g), and an independent final rate
in Exercise 9. Each has a counterexample and a separate correction linked in
`coverage/issues.json`. The single-excess version of Exercise 9 is included.
Exercise 11 asks for a flaw; its counterexample answers the question.

## Chapter 1

The pass covers the opening decimal examples, §§1.1–1.8, figures, projects,
exercises and local appendix through its third exercise. The interval
constructions and explicit precision rules are separate from the external
interpretation in Mathlib's reals.

Five original readings have obstructions and separate corrections: a zero
radius used as a divisor (PDF 53–54), an unsorted initial pair and an
unconditional quadratic coefficient (PDF 56), the sign claim about oriented
sixth-power brackets (PDF 58), and an inconsistent summand (PDF 61).
The sixth open record concerns **constructive** weak-sign selection in
Proposition 1.5.26(2) on PDF 66. The classical disjunction is included, as
are the negative formulation, reduction to weak-sign selection, and a version
with a supplied sign. `coverage/issues.json` links the individual records.

The appendix relates the conjecture to equality of a particular presentation
with zero. It does not assert a solution of the conjecture or its undecidability.
