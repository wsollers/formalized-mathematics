# Introduction to Real Analysis: coverage

The global Lake build checks the declarations imported by the Bartle book root. `implemented` counts
written definitions and proof scripts, `referenced` counts reused notions,
and `open` counts original statements not established as written. The
[manifest](coverage/manifest.json) counts source records, not problems.

| Chapter | Reviewed scope | Implemented | Referenced | Open |
|---|---|---:|---:|---:|
| 1 | PDF 13–33 (printed 1–21), §§1.1–1.3; hints PDF 371–372 | 221 | 15 | 7 |
| 2 | PDF 34–63 (printed 22–51), §§2.1–2.5; hints PDF 372–374 | 367 | 15 | 4 |
| 3 | PDF 64–107 (printed 52–95), §§3.1–3.7; hints PDF 374–377 | 435 | 12 | 16 |
| 4 | PDF 108–130 (printed 96–118), §§4.1–4.3; hints PDF 377–378 | 249 | 3 | 3 |
| 5 | PDF 131–168 (printed 119–156), §§5.1–5.6; hints PDF 378–380 | 361 | 13 | 11 |
| 6 | PDF 169–204 (printed 157–192), §§6.1–6.4; hints PDF 380–381 | 289 | 9 | 9 |
| 7 | PDF 205–238 (printed 193–226), §§7.1–7.4; hints PDF 381–383 | 297 | 8 | 13 |
| 8 | PDF 239–264 (printed 227–252), §§8.1–8.4; hints PDF 383–385 | 253 | 17 | 4 |
| 9 | PDF 265–285 (printed 253–273), §§9.1–9.4; hints PDF 385–387 | 276 | 4 | 10 |
| 10 | PDF 286–323 (printed 274–311), §§10.1–10.4; hints PDF 387–391 | 355 | 0 | 7 |
| 11 | PDF 324–345 (printed 312–333), §§11.1–11.4; hints PDF 391–392 | 251 | 2 | 9 |
| A | PDF 346–354 (printed 334–342), logic and proofs | 71 | 12 | 1 |
| B | PDF 355–358 (printed 343–346), finite and countable sets | 45 | 2 | 3 |
| C | PDF 359–362 (printed 347–350), Riemann and Lebesgue criteria | 51 | 2 | 2 |
| D | PDF 363–365 (printed 351–353), approximate integration | 36 | 1 | 2 |
| E | PDF 366–368 (printed 354–356), two examples | 36 | 1 | 1 |
| **Total** | **3,811 source records** | **3,593** | **116** | **102** |

**End of source traversal.** All eleven chapters, five appendices and
selected hints in the [source map](SOURCE.md) have been processed. There
is no next unit. Chapter rows above include their matching hint records.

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

Chapter 5 adds 385 records. The six sections contain 15, 15, 19, 17,
10 and 15 exercises (91 total), including their subparts. The pass covers
the introduction, figures, selected hints, bisection calculations, mesh
and polynomial approximations, both fine-partition arguments and four
alternate proofs with gauges. Each of the eleven additional
[open readings](coverage/issues.json) has an obstruction and a separately
labelled correction:

- §5.2: the restricted quotient still needs numerator continuity. Finite
  root sets require a nonzero polynomial.
- §5.3: the empty compact set has no extrema. The seventh midpoint is
  first by the worst-case bound, not by actual error. Hint 5.3.8 gives
  a bracket on which the entire residual is negative.
- §5.4: `1/n` starts at the excluded endpoint of `(0,1)`. The first
  binomial formula omits the factorial on `n−k`.
- §5.5: a prefix ending at its start is not a panel under strict cuts.
- §5.6: the large-jump count needs positive total rise. Exercise 5.6.8
  permits plateaus, so its inverses need not be functions. The hint's
  unbound input must be the chosen second preimage.

These are issues with the printed readings, not unfinished proof scripts.
No separate proof gap was identified in the textual review.

Chapter 6 covers all 17, 20, 12 and 24 exercises and their subparts,
the figures, examples, prose claims and matching hints. The drafts include
a second-difference argument for the nowhere differentiable cosine series,
the integer-order Bessel recurrences and zero interlacing, both quotient
rules, Taylor’s theorem with relative endpoints, and the long Newton
transients from zero and −2.

The nine new [open readings](coverage/issues.json) have separate
obstructions and corrected statements:

- §6.1: Exercise 12 needs a real extension on negative inputs for
  exponents with even denominators.
- §6.2: The ascending Bessel identity needs exponent `−n`, not `n−1`.
- §6.3: Vertical chords need a cross-product interpretation. The proof
  estimates need a positive lower coefficient and a smaller neighborhood
  after the comparison point is fixed.
- §6.4: A strictly intermediate Taylor witness requires distinct points.
  The logarithmic remainder has a reciprocal power of `1+c`, and the
  strict truncation bound fails at zero. The geometric Newton estimate
  must allow equality for a seed already at the root.

No additional unfinished proof was identified in the Chapter 6 text pass.

Chapter 7 covers the 18, 22, 22 and 20 exercises, their subparts, examples,
figures and selected hints. It develops the tagged-sum definition, proves
the integral and null-set bridges, treats both fundamental theorems and
substitution, and derives signed errors with derivative witnesses for all
three quadrature rules. The final numerical answers include explicit
error estimates, not just decimal values.

The 13 new [open readings](coverage/issues.json) each have an obstruction
and a separate corrected result:

- §7.1: Small positive reciprocal spikes still contribute to the sum.
- §7.2: Exercise 21 needs control of the function through `a²`.
- §7.3: The integration-by-parts kernel varies with the integration
  variable. The hints to 18(c) and 19(c) have an incorrect constant
  and a missing factor, respectively.
- §7.4: The trapezoid index, final midpoint argument and left label of
  Figure 7.4.1 need corrections. The two convexity comparisons allow
  equality, and the factor of two compares bounds, not actual errors.
  Example 7.4.10 has an extra factor of four in the function; the
  numerical estimates are addressed for both scales. Exercise 11's
  estimate uses cubed length and a doubled Simpson index.

No additional unfinished mathematical argument was identified in the
Chapter 7 text pass. The finite arithmetic scripts are also uncompiled.

Chapter 8 adds 274 records covering 24, 20, 17 and 10 exercises respectively,
including their subparts, all eight figures, examples and selected hints.
The drafts cover pointwise and uniform convergence, derivative and Riemann
integral interchange, Dini's theorem by fine partitions, and the exponential,
logarithmic, circular and hyperbolic functions. The numerical arguments
include error estimates and a sine-sign bisection for π.

The four new [open readings](coverage/issues.json) each have a separate
obstruction and correction:

- PDF 248: an early derivative difference need not have a finite norm.
  A common tail bound suffices for the interchange theorem.
- Hint 8.2.7: closeness to the limit within one need not give a pairwise
  bound of one. Use half the radius or a pairwise cutoff.
- Hint 8.4.1: the six-place value of cos 1 is 0.540302, not 0.549302.
- Hint 8.4.6: the strict finite-tail estimate needs a positive radius;
  at radius zero both sides vanish.

No separate unfinished mathematical argument was identified in the
Chapter 8 text pass.

Chapter 9 adds 290 records for the four sections, their 16, 20, 15 and 20
exercises, all subparts, examples and selected hints. The drafts cover
ordered and absolute convergence, rearrangements, numerical tests and
remainders, summation by parts, uniform limits, power series, Taylor
expansions and termwise integration.

The ten additional [open readings](coverage/issues.json) each have a
separate obstruction and correction. Some concern implicit hypotheses
rather than the intended result:

- Exercise 9.1.15: enumerate index pairs, not distinct values.
- Hints 9.2.4(f) and 9.2.13(c): Gaussian damping overcomes factorial
  growth; the ten-term bound is 0.00023, not 0.000023.
- Example 9.3.6: exclude all integer multiples of 2π for the cosine
  conclusion and for the reciprocal bound in the sine argument. The
  sine series still converges at the excluded points.
- Exercise 9.3.2 and its hint: restore monotone magnitudes and allow
  equality in the brackets and error. The note on PDF 276 does so.
- Hint 9.3.15(d): the transformed term is `1/(n log n)`; the different
  printed expression also gives a divergent series.
- Exercises 9.4.1(d) and 9.4.10: exclude the singular argument −1 and
  require a nonempty interval for the evenness argument, respectively.

No separate unfinished mathematical argument was identified in the
Chapter 9 text pass.

Chapter 10 adds 362 records across the four sections, including all
24, 20, 20 and 16 exercises respectively, their subparts, the dyadic
step diagram and the matching selected hints. The drafts cover the
finite and infinite gauge criteria, calculus, improper and absolute
integrals, convergence, parameter integrals and indicator measure.
The [seven open readings](coverage/issues.json) have separate witnesses
and corrected conclusions:

- Exercise 10.1.3(a): coalescing repeated tags does not remove every
  shared boundary that happens to be a tag. The correction preserves
  fineness and all sums with each tag used just once.
- Hint 10.1.5(a): closed radius-one windows at 1 and 3 can skip tag 2.
  Radius 1/2 at the three distinguished points forces all three.
- Hint 10.1.9: the capped staircase has area `Hₙ`, not `Hₙ₊₁ − 1`.
  Changing its value at zero permits comparison with the reciprocal.
- Hint 10.1.17(b): the substitution gives `2 log 3`, without the extra 4.
- Hint 10.1.19(a): zero is an assigned integrand value, not a derivative;
  along reciprocal integers the secants alternate between 1 and −1.
- Hint 10.1.21: the absolute-sine expression excludes the left cusp of
  each lobe. The function is assigned zero there.
- Hint 10.2.2(b): the reciprocal integral from `c` to 1 is `−log c`.

No separate unfinished mathematical argument was identified in the
Chapter 10 text pass.

Chapter 11 covers the four sections, all 24, 15, 10 and 12 exercises
respectively, their subparts, both figures and the matching selected
hints. The 262 records include the Cantor construction, open covers,
relative continuity, three plane metrics, both continuous-function
metrics and the semimetric quotient. Each of the
[nine open readings](coverage/issues.json) has a separate obstruction
and correction:

- PDF 329: the deleted gap starting at `7/9` rules out the
  proposed power-of-two numerator rule. Use the actual retained-cell
  codes.
- PDF 330: the scan shows `3` before two fractional ternary strings.
  Both represent `1/3`.
- Hint 11.1.21: a weak lower cut can equal the test point, which then
  misses the left-open interval. Choose the cut strictly below it.
- Example 11.2.3(c): a selection with largest index one makes the
  proposed witness one, outside `(0,1)`. Half the reciprocal works.
- Exercise 11.2.8: an empty family intersects to the whole line.
  A nonempty family supplies a compact containing set.
- Proof of 11.3.2: the open witness must be intersected with the domain
  before claiming containment in its relative preimage.
- Application 11.3.5(2): an infinite compact image can have an isolated
  maximum. A missing supremum, however, would be a cluster point.
- Definition 11.4.9: test each point of the proposed open set, not
  every ambient point. Otherwise even the empty real set fails.
- Exercise 11.4.12: the stated radius bound needs a center, so the
  ambient carrier must be nonempty, even for the empty compact set.

No separate unfinished argument was identified in the Chapter 11
text review. The missing and overprinted transitions on PDFs 328
and 344 are recorded as reconstruction limits.

Appendix A adds 84 records. The pass covers the connective examples,
both inline exercises on PDF 349, quantifier order and its negations,
direct and indirect proof methods, and Theorems 1–6. There are no
separate exercise lists, diagrams or selected hints for this appendix.

The [one new open reading](coverage/issues.json) is the prime
characterization on PDF 354. Negative one divides two, and restricting
to positive divisors alone would still allow one. A separate correction
requires a number greater than one and tests its positive divisors.
Euclid's product argument uses `Nat.Prime`. No separate unfinished
argument was identified in this text review.

Appendix B adds 50 records covering B.1–B.4 and the new arguments for
1.3.2, 1.3.3, 1.3.8 and 1.3.9(a,b). They include the two pigeonhole
cases, the positive ranking in Figure 1.3.1, both numerical examples,
the inverse by least diagonal and the least-unused enumeration.
The appendix has no separate exercises or selected hints.

The [three new open readings](coverage/issues.json) concern proof
steps, each with a separate obstruction and correction:

- PDF 355: induction from one needs the step at one, not just at `k > 1`.
- PDF 355: the second enumeration needs domain length `n`, not another
  copy of `m`. The empty-set exception to 1.3.2 remains recorded in §1.3.
- PDF 357: use `kₚ` rather than `kₙ`. At rank five the point is `(2,2)`
  on diagonal three, while rank two is on diagonal two.

No separate unfinished argument was identified in this text review.

Appendix C adds 55 records for C.1(a–c), C.2–C.4 and the two new
arguments for 7.3.12. The forward argument covers each positive
dyadic level by finitely many open intervals, including allowances for
the cuts. The converse uses Gordon's gauge and bounds the lengths of
the discontinuous-tag cells. No exercises, figures or selected hints
accompany this appendix.

Both new [open readings](coverage/issues.json) are proof or prose
issues, each with a counterexample and a separate correction:

- PDF 360: continuity alone does not force small variation on a fixed
  panel. Uniform continuity controls sufficiently short panels.
- PDF 362: a closed gauge window may reach a spike outside the open
  relative ball of the same radius. Use half the radius for fineness.

No separate unfinished argument was identified in this text review.

Appendix D adds 39 records for the proofs of 7.4.3, 7.4.6 and 7.4.8.
The drafts differentiate the three growing-panel errors, integrate
their signed bounds, sum over the grid and recover the derivative
witnesses in §7.4 (4), (7) and (10). There are no additional exercises,
examples, figures or selected hints in this appendix.

The [two new open readings](coverage/issues.json) affect intermediate
steps, not the three conclusions. Each has an obstruction and correction:

- PDF 363: the sum of all `n` trapezoid defects uses `Tₙ`, not `Tₖ`
  with a free `k`. The square on `[0,2]` distinguishes the two counts.
- PDF 364: the midpoint mean-value point is strictly inside the
  symmetric window only for positive radius. At zero use the center.

No separate unfinished argument was identified in this text review.

Appendix E adds 38 records. Figure E.1 and the first example cover
the rescaled integer-distance functions, their uniform sum, and signed
steps on which successive quotients have opposite integer parity.
Figure E.2 and the second example cover the periodic ramp, both
coordinate series, interleaved digits and the exact square image.
There are no separate exercises or selected hints for this appendix.

The [one new open reading](coverage/issues.json) is `p368_l06`.
At the first shift of the all-zero code the prefix cannot be twice
a **positive** integer. The corrected statement permits zero. This
does not affect recovery of either coordinate.

## Book reconciliation

The following breakdown counts by source location instead of folding
hints into chapter totals. Exclusions are separate notes, not records.

| PDF | Records | Implemented | Referenced | Open | Exclusions |
|---|---:|---:|---:|---:|---:|
| 13–345, Chapters 1–11 | 3,200 | 3,035 | 97 | 68 | 106 |
| 346–368, Appendices A–E | 266 | 239 | 18 | 9 | 31 |
| 371–392, selected hints | 345 | 319 | 1 | 25 | 57 |
| **Total** | **3,811** | **3,593** | **116** | **102** | **194** |

Each in-scope page has a record or a specific exclusion. PDFs 64, 169,
205 and 287 have only exclusions for introductions or repeated material.
PDFs 1–12, 369–370 and 393–400 are navigation or publication matter
outside the mathematical traversal. The missing continuation on PDF 328
and overprint on PDF 344 limit reconstruction as noted under Chapter 11.

The book import list reaches all 279 modules, including the auxiliary
`Chapter07/MomentBounds.lean`. Textual review found no import or ledger
dependency cycles. All 102 open readings have linked obstructions and
separate corrections. Later arguments do not justify the literal
versions: for example, Appendix B still needs the empty-set convention
in §1.3, and the shifted ternary code in Appendix E needs a zero prefix.
No independent unfinished mathematical proof was identified in this pass.

This is a source and proof-text pass only. The global Lake build now checks the resulting declarations.
