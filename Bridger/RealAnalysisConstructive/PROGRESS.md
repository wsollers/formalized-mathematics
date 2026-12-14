# Real Analysis: A Constructive Approach Through Interval Arithmetic

**Lean was not run and the proofs remain unverified.** These are source-record
counts, not counts of independent errors or computer-checked theorems.

| Scope | Implemented | Referenced | Open |
|---|---:|---:|---:|
| Introductory claims, PDF 14–17 | 9 | 0 | 0 |
| Chapter 0 proper, PDF 18–26, §§0.1–0.2 and Exercises 1–11 | 108 | 4 | 3 |
| Chapter 0 delivery including introduction | 117 | 4 | 3 |
| Chapter 1 including the Goldbach appendix, PDF 28–85 | 422 | 53 | 6 |
| Chapter 2, PDF 86–115, §§2.0–2.4 | 268 | 16 | 20 |
| Cumulative | 807 | 73 | 29 |

**Next: Chapter 3, PDF 116, printed page 99.** The visual and textual review
ends at PDF 115, printed page 98. `coverage/manifest.json` records proof scripts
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

## Chapter 2

The pass covers the introductory diagram, §§2.0–2.4, and all four exercise
sets through Exercise 2.4.2(c). No local appendix follows. The 20 open
readings each link to an obstruction and a separate correction:

- PDF 87–99: unsorted exponent panels below base one, singleton exceptions
  for lower power slopes and upper square-root slopes, the range needed
  for composition, the missing positive negative-side slope, and a negative
  error tolerance.
- PDF 100–105: zero with opposite exponents, root index zero, the zeroth
  power growth claim, division by a vanishing slope, and purported escape
  of endpoints in narrowing brackets of a fixed number.
- PDF 106–110: two product-order errors and a reversed maximum comparison,
  zero to a negative power, missing endpoint signs, strictness of a proposed
  integer multiplier, reversed input endpoints for decreasing exponentials,
  and strict bracketing at base one.
- PDF 114: the eleven-place rounding works; the thirty-two-place value
  misses the stated precision. `NearInteger` gives rational witnesses and
  a corrected rounding. The numerical proof script, like all the others,
  has not been checked in Lean.
