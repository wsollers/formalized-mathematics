# Real Analysis: A Constructive Approach Through Interval Arithmetic

The global Lake build checks the declarations imported by the Bridger book root. These are source-record
counts, not counts of independent errors or computer-checked theorems.

| Scope | Implemented | Referenced | Open |
|---|---:|---:|---:|
| Introductory claims, PDF 14–17 | 9 | 0 | 0 |
| Chapter 0 proper, PDF 18–26, §§0.1–0.2 and Exercises 1–11 | 108 | 4 | 3 |
| Chapter 0 delivery including introduction | 117 | 4 | 3 |
| Chapter 1 including the Goldbach appendix, PDF 28–85 | 422 | 53 | 6 |
| Chapter 2, PDF 86–115, §§2.0–2.4 | 268 | 16 | 20 |
| Chapter 3, PDF 116–154, §§3.1–3.3 and Appendices I–II | 332 | 16 | 36 |
| Chapter 4, PDF 156–181, §§4.1–4.2 and Appendices I–III | 312 | 17 | 29 |
| Chapter 5, PDF 182–201, §§5.1–5.3 | 245 | 12 | 24 |
| Chapter 6, PDF 202–238, §§6.1–6.5 | 309 | 40 | 27 |
| Chapter 7, PDF 240–287, §§7.1–7.5 and local appendix | 412 | 37 | 35 |
| Chapter 8, PDF 288–311, §§8.0–8.3 | 267 | 21 | 22 |
| Cumulative | 2,684 | 216 | 202 |

The source pass ends at PDF 311, printed page 294, Exercise 8.3.6.
There is no next mathematical unit. The 3,102 records count the
introduction and Chapter 0 proper once, not again in their subtotal.
`coverage/manifest.json` records proof scripts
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

## Chapter 3

PDF 116–154 (printed 99–137) covers the three sections, their 16, 9 and 18
exercises respectively, the exponential and logarithm appendix, and the
rearrangements appendix with all three exercises. The 384 records include
the interval-family correspondence, rational completion, numerical error
budgets, the prime reciprocal project and the prescribed-sum permutation.

The 36 open readings each link to an obstruction and a separate correction
in `coverage/issues.json`:

- §3.1 (6): a zero divisor in the product modulus, mismatched indices and
  endpoints, noncofinal subsequences, the sign of ratio growth, and the
  nonzero decaying solutions of the Fibonacci recurrence.
- §3.2 (1): the printed rational function is defined at two and has limit
  zero there. Changing the denominator gives a different, punctured limit.
- §3.3 (23): signs and starting indices, the unit geometric ratio, strict
  versus weak tail estimates, escape versus oscillation, zero denominators,
  a factorial shift, sine at multiples of π, logarithmic normalization,
  pointwise products, strict prime-product comparisons, early sums outside
  later panels, missing contraction-domain conditions and the lower
  boundary in summation by parts.
- Appendices I–II (6): the exponential base threshold, a change-of-variable
  factor, the first root, cancellation in a selected tail, absolute versus
  signed products, and the zero-index reciprocal square root.

## Chapter 4

The 358 new records bring the book total to 1,651. The pass includes both
exercise sets (15 and 9 exercises), the figures and all three local appendices
with their exercises. Open counts refer to the original readings, not the
separate obstructions, comparisons or corrected statements.

| Scope | Implemented | Referenced | Open |
|---|---:|---:|---:|
| §4.1, PDF 156–164 | 103 | 11 | 10 |
| §4.2, PDF 164–173 | 125 | 1 | 10 |
| Appendix I, PDF 174–177 | 50 | 1 | 5 |
| Appendix II, PDF 178–179 | 14 | 0 | 4 |
| Appendix III, PDF 180–181 | 20 | 4 | 0 |

`coverage/issues.json` links each of the 29 open readings:

- §4.1: the repeated exponent, decreasing-base panels, signed versus
  absolute slope bounds, strictness at equal inputs, logarithm at base one,
  two singleton exceptions to root slope failure, the composite's domain,
  weak inner control at the outer radius and the last-index mesh rule.
- §4.2: the coefficient in the removable-hole sample, six degenerate
  density or uniqueness readings (PDF 166, 168, 171 and 172), weak-sign
  selection versus nonmembership, the unbounded cubic oscillatory example
  and unspecified negative inputs for general real powers.
- Appendix I: regularity in the quotient rule, a singleton in the Riemann
  example, classification of π + e, and unrestricted differentiation and
  pointwise limits. The link for π + e is a decision reduction and an
  equivalence, not a classification or a proof of undecidability.
- Appendix II: Theorem 4.2.30, its cross-zero ordering step, the reversed
  radius comparison and the two-sided exercise. A plateau and a downward
  jump show distinct defects. The corrected construction uses positive
  lower bounds on each side and sign preservation.

Appendix III gives finite-precision evaluation, conditional zero locations
and decision reductions, not a solution of Goldbach's conjecture.

## Chapter 5

PDF 182–201 (printed 165–184) covers the three sections, their 7, 5 and
18 exercises, the optional partition comparison and the final Jump project.
There are 281 new records, bringing the book to 1,932.

| Scope | Implemented | Referenced | Open |
|---|---:|---:|---:|
| §5.1, PDF 182–189 | 79 | 2 | 6 |
| §5.2, PDF 189–193 | 31 | 0 | 6 |
| §5.3, PDF 193–201 | 135 | 10 | 12 |

The 24 open records concern original readings. Each has an obstruction
and a separate correction linked in `coverage/issues.json`:

- §5.1: strict width with the uninflated divisor, mismatched partition
  widths, an exhausted side in the induction, the tail underbrace count,
  unrestricted endpoints for Fermat's mesh, and missing normalization
  in the second Mercer estimate.
- §5.2: singleton exceptions to positivity and rigidity, missing regularity
  of the middle function, strict error and division by length at zero
  length, and calling an unscaled sample average a tagged sum.
- §5.3, PDF 193–198: an unbounded interval for the primitive, zero bound
  in the modulus, three consequences of the denominator in Example 5.3.3
  (extension, finite formula and endpoint limit), the cubic pole in
  Example 5.3.21, and missing whole-line regularity in Corollary 5.3.23(2).
- §5.3 exercises: starts outside the given ray (7), the impossible
  nonlimit example under global uniformity (8a), the cosine pole at zero
  (10), tail growth alone in the Laplace question (13a), and ordinary
  powers of negative inputs in 15. The last also has a separate result
  using Mathlib's total real-power convention.

No additional proof was intentionally left unfinished. These counts
describe a source pass, not a successful compilation.

## Chapter 6

The differentiation chapter adds 376 records, bringing the book to 2,308.
PDF 202–238 (printed 185–221) includes the five exercise sets, both
projects, the transform table and the final sine-over-logarithm problem.
No local appendix follows. PDF 239 is blank.

| Scope | Implemented | Referenced | Open |
|---|---:|---:|---:|
| §6.1, PDF 202–208, Exercises 1–10 | 55 | 3 | 5 |
| §6.2, PDF 208–213, Exercises 1–9 | 44 | 4 | 2 |
| §6.3, PDF 213–220, Exercises 1–9 | 53 | 15 | 7 |
| §6.4, PDF 221–227, Exercises 1–12 | 61 | 5 | 7 |
| §6.5, PDF 228–238, Exercises 1–13 | 96 | 13 | 6 |

All 27 open records are original readings with separate obstructions and
corrections in `coverage/issues.json`. No additional proof gap was left
intentionally unresolved.

- §6.1: strictness at unit error, the direction of the logarithmic secant
  bounds, the squared cutoff, the fixed square-root displacement and the
  limit of the cosine error quotient.
- §6.2: the reciprocal difference divisor and the ray for bases below one.
- §6.3: division by a zero bound, a missing intervening segment, uniqueness
  from an empty half-open interval, reversed power comparison, one-sided
  corners, the primitive's missing half and negative inputs to real powers.
- §6.4: strict comparison at the center, the two reversed curvature tests,
  the chord sign and endpoints, zero mass on a singleton, half versus
  double exponents, and differentiating a quotient at a common zero.
- §6.5: the integrated cube, sector orientation, existence of the improper
  function integrals and the majorant's variable, the half-integer gamma
  coefficient, local regularity of transform inputs and the power
  transform's lower endpoint.

The source review recorded the obligations below before the Lean build was repaired.

## Chapter 7

Sequences and series of functions, PDF 240–287 (printed 223–270), adds
484 records, including 24 hints, for a book total of 2,792. The last two
pages contain the local appendix on Raabe's test and binomial series.

| Scope | Implemented | Referenced | Open |
|---|---:|---:|---:|
| §7.1, PDF 240–250, Exercises 1–23 | 96 | 9 | 10 |
| §7.2, PDF 250–256, Exercises 1–9 | 44 | 6 | 1 |
| §7.3, PDF 256–270, Exercises 1–15 | 114 | 10 | 9 |
| §7.4, PDF 270–277, Exercises 1–6 | 68 | 2 | 10 |
| §7.5, PDF 278–285, Exercises 1–11 | 74 | 10 | 4 |
| Appendix, PDF 286–287 | 16 | 0 | 1 |

All 35 open records retain problematic original readings, with separate
counterexamples and corrections linked in `coverage/issues.json`. No
additional proof is intentionally left unfinished. In particular, the
draft for Theorem 7.3.40 uses a one-sided coefficient bound, not an
absolute bound.

- §7.1: the sign threshold, domination of pair distances, separation
  from the Fourier jump, regularity at the seam, the test input for
  blocks, repeated indices, derivative terms, Cesàro parity and the
  cosine harmonic exception.
- §7.2: the second damped sine family has unbounded slopes even at zero.
- §7.3: geometric arguments, negative indices, reciprocal estimates,
  absolute versus conditional convergence, rebased Abel bounds, a
  missing row index, zero polynomial exceptions and a missing exponent.
- §7.4: local versus global uniformity, the center, degree and summation
  in Taylor formulas, the derivative bound, binomial quotients and
  endpoints, and the reciprocal variable in the flat-function example.
- §7.5: the order of oscillator coefficients, translation on restricted
  domains, frequency sign and the arctangent summation index.
- Appendix: the ratio is not defined eventually for a terminating
  coefficient sequence. These finite series include exponent zero.

## Chapter 8

The 310 records include the opening history and examples, four exercise
sets (5, 4, 9 and 6 exercises), the period-rescaling project, four hints
and the graph data. Section totals use the start of each source span.

| Section | Implemented | Referenced | Open |
|---|---:|---:|---:|
| 8.0, string modes and real coefficients | 55 | 4 | 6 |
| 8.1, complex coordinates and series | 33 | 5 | 2 |
| 8.2, complex functions and vectors | 75 | 7 | 5 |
| 8.3, convergence and transforms | 104 | 5 | 9 |

**Proof gap:** `p301_l46` is the assertion of almost-everywhere
convergence of symmetric Fourier sums for L² functions, including
continuous functions. The chapter's Abel estimates do not prove
Carleson's theorem. The separate continuous divergence construction
concerns a single point, not a set of positive measure.

The other 21 open records preserve readings with linked obstructions and
positive replacements, not 21 additional missing proofs:

- §8.0: two historical generality conjectures, both zero-frequency
  diagonals, extraction of the raw constant and silent sine, and the
  unrestricted improper-cell version of oscillatory decay. A single
  endpoint cell has sine moments of magnitude at least 1/8 along
  fourth powers. This does not contradict the interval-integrable case.
- §8.1: the squared denominator of the inverse and the distinction
  between a whole open disk and smaller closed disks.
- §8.2: definiteness on representatives, normalization in Bessel's
  bound, the unweighted subtraction instruction, the complex reading
  of a real minimization argument and normalization of the zero sine.
- §8.3: division at frequency zero, two kernel normalizations, the
  oriented tail outside the period, the tent coefficient sign, a
  singleton at a jump and one-sided concentration in both versions
  of the approximate-identity exercise.

The improper-integral question in Lemma 8.3.11 is handled separately
from the interval-integrable formulas. `p291_l38` transfers a tail
budget to smooth weights, `definition_8_2_10_cells` constructs the
moment certificates and `lemma_8_3_11_cells` splits, reflects and
compares their partitions without imposing absolute integrability.

## End of the source pass

The chapter table follows `SOURCE.md`. The supplements below are already
included in their chapters. No appendix follows Chapter 8.

| Supplement (PDF) | Implemented | Referenced | Open |
|---|---:|---:|---:|
| 1, Goldbach (84–85) | 21 | 0 | 0 |
| 3.I, exponential and logarithm (148–150) | 13 | 3 | 3 |
| 3.II, rearrangements (151–154) | 29 | 0 | 3 |
| 4.I (174–177) | 50 | 1 | 5 |
| 4.II (178–179) | 14 | 0 | 4 |
| 4.III (180–181) | 20 | 4 | 0 |
| 7, Raabe and binomial series (286–287) | 16 | 0 | 1 |

PDF 1–13 is front matter; PDF 14–17 supplies the introductory claims.
PDF 27, 155 and 239 are blank. References and index occupy PDF 312–321.
The `Bridger` import reaches all 176 chapter modules, including 25
in Chapter 8. `coverage/issues.json` links all 202 open IDs and lists
199 excluded spans (44 here), including repeats, headings and context.

Earlier qualifications remain in force. Later results do not supply
uniform weak-sign selection (`p066_l12_constructive`); absence of a
witness is not nonmembership (`p169_l16`). The Goldbach examples are
reductions, not decisions. The unconditional branch at π + e
(`p176_l68_value`) still requires its rationality classification.
The chapter summaries and issue links distinguish these limitations
from counterexamples to printed formulas and corrected hypotheses.

The Bridger book root now builds successfully.
