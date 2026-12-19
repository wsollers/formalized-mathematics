# Introduction to Real Analysis: coverage

**Lean was not run. All proof drafts remain unverified.** Implemented counts
authored definitions and proof scripts; referenced counts directly reused
notions. Open counts original statements not established as printed. The
totals include separate records for corrections and counterexamples.

| Chapter | Scope | Exercise headings | Implemented | Referenced | Open |
|---|---|---:|---:|---:|---:|
| 1 | The Real Numbers, §§1.1–1.3, PDF 10–38, printed 1–29 | 59 | 256 | 7 | 8 |
| 2 | Differential Calculus of Functions of One Variable, §§2.1–2.5, PDF 39–121, printed 30–112 | 173 | 524 | 58 | 34 |
| 3 | Integral Calculus of Functions of One Variable, §§3.1–3.5, PDF 122–187, printed 113–178 | 88 | 300 | 30 | 17 |
| 4 | Infinite Sequences and Series, §§4.1–4.5, PDF 188–290, printed 178–280 | 156 | 495 | 134 | 30 |
| 5 | Real-Valued Functions of Several Variables, §§5.1–5.4, PDF 291–370, printed 281–360 | 98 | 430 | 52 | 38 |
| 6 | Vector-Valued Functions of Several Variables, §§6.1–6.4, PDF 371–444, printed 361–434 | 88 | 333 | 34 | 29 |
| 7 | Integrals of Functions of Several Variables, §§7.1–7.3, PDF 445–527, printed 435–517 | 80 | 271 | 45 | 22 |
| 8 | Metric Spaces, §§8.1–8.3, PDF 528–559, printed 518–549 | 50 | 198 | 52 | 24 |
| **Total** | **3,421 records** | **792** | **2,807** | **412** | **202** |

## Chapter 1

Reviewed the preface (PDF 7–9), the chapter and its selected answers
(PDF 560–561, ending at line 12 on 561). No external manual was used.
The 12, 23 and 24 exercise headings yield 23, 33 and 62 exercise records
respectively, counting lettered parts separately. Of these 118 records,
115 have proof drafts and three are open as printed. There are 42 links
to selected answers. Source locations and declaration names are in
[`coverage/manifest.json`](coverage/manifest.json).

The eight [open records](coverage/issues.json) have separate witnesses and
corrections:

- **1.2.8, 1.2.19(b), 1.3.17:** starting at a fixed point prevents strict
  decrease; row zero does not cancel; the empty set does not attain extrema.
- **1.2.22 and Example 1.3.11:** an unrestricted quotient can be undefined;
  the original grid covers the segment but its first center is inadmissible.
  The drafts include the identity on its domain and a midpoint subcover.
- **Selected answers to 1.3.1(a), 1.3.2(b), 1.3.5(a):** one endpoint is
  included incorrectly, a nested intersection has the wrong lower bound,
  and an extra set expression omits boundary points. The exercises have
  independent answers. In 1.3.5(c) the missing separator in the printed
  negative ray is read as punctuation, with endpoint −3.

## Chapter 2

Reviewed the chapter and the selected answers from PDF 561 line 13 through
PDF 563 line 58. The 616 records include 322 exercise records, counting
subparts and shared questions separately. There are 163 answer links and
21 hint links. The drafts in the 34 modules have not been compiled.

| Section | Headings | Exercise records | Implemented | Referenced | Open |
|---|---:|---:|---:|---:|---:|
| 2.1 Limits | 41 | 102 | 87 | 15 | 0 |
| 2.2 Continuity | 34 | 75 | 68 | 7 | 0 |
| 2.3 Derivatives | 28 | 42 | 38 | 3 | 1 |
| 2.4 L’Hôpital’s rule | 46 | 52 | 51 | 1 | 0 |
| 2.5 Taylor’s theorem | 24 | 51 | 43 | 1 | 7 |

The [34 open originals](coverage/issues.json) have separate witnesses and
correction links. They comprise:

- **One theorem and eight exercise parts.** The subtraction rule in
  2.3.4(b) also affects 2.3.10. In 2.5.3(a), affine contact gives one
  derivative, not two. The remaining corrections address the missing
  constant in 2.5.12(a), the overlapping degree cases in 2.5.19,
  unrestricted endpoint samples in 2.5.20(a,b), the empty supremum in
  2.5.21 and repeated nodes in 2.5.23.
- **Fifteen supporting claims.** These include changes of endpoint in
  envelope arguments, strict inequalities on plateaus, a missing chain
  factor, coincident secant arguments, the first logarithm threshold,
  derivative orders and coefficients in remainders, and degenerate or
  order-zero cases. The partition weights on PDF 118 fail at order two.
  The drafts give the second-order identity and the all-order substitution
  procedure of 2.5.11(a), not an all-order corrected partition formula.
- **Ten selected answers.** The discrepancies concern 2.2.3(g), the
  exceptional sets in 2.2.23(c,f,g), the coefficient in 2.3.5, the sign
  in 2.4.12, the factorials in 2.4.38, the growing case of 2.4.45, and the
  estimates in 2.5.16(b,c). The reciprocal expression and the tangent line
  in the last part have separate bounds.

## Chapter 3

The 39 modules and 347 records cover the chapter and its selected answers
(PDF 563 line 59 through PDF 564 line 87). There are 55 answer links and
31 hint links. The table below counts only the exercises, not supplemental
claims, corrections or refutations. Each lettered integrand in 3.4.4,
3.4.18 and 3.4.25 carries all its shared roman questions.

| Section | Headings | Exercise records | Implemented | Referenced | Open |
|---|---:|---:|---:|---:|---:|
| 3.1 Tagged sums and Stieltjes integrals | 17 | 22 | 21 | 1 | 0 |
| 3.2 Existence and variation | 10 | 15 | 15 | 0 | 0 |
| 3.3 Integral calculus | 23 | 27 | 23 | 4 | 0 |
| 3.4 Improper integrals | 30 | 73 | 71 | 1 | 1 |
| 3.5 Oscillation and nullity | 8 | 8 | 8 | 0 | 0 |
| **Total** | **88** | **145** | **138** | **6** | **1** |

The [17 open originals](coverage/issues.json) comprise:

- **Exercise 3.4.4(b).** The typeset cosine has no unambiguous argument.
  The correction uses the reciprocal phase and gives the proper range,
  truncation range and integral value independently of the answer table.
- **Eleven supporting claims.** These concern reversed tag bounds, the
  distinction between tag choices and numerical values, double-counted
  spikes, an unrelated bound on a step location, a reversed prefix,
  mismatched summand indices, the end used for a reciprocal limit,
  regularity on the wrong interval, a singular square-root derivative,
  and two uses of closed-cell hits in the oscillation criterion.
- **Five selected answers.** The lower and upper values in 3.1.9(a) are
  reversed. The value in 3.1.14 needs an interior cut; the exercise also
  handles exterior cuts. The ranges in 3.4.4(a,b) describe finite cutoff
  limits, not strict improperness as in (d): both derivatives already
  admit proper extensions at order two. The beta exponents in 3.4.11(b)
  must both exceed −1.

These are uncompiled proof drafts, not verified results.

## Chapter 4

The 41 modules cover PDF 188–290 and the selected answers from 564:88
through 567:70. The [659 records](coverage/manifest.json) include 146
links to selected answers and 23 hint links. The exercise counts exclude
independent answer claims, corrections and counterexamples.

| Section | Headings | Exercise records | Implemented | Referenced | Open |
|---|---:|---:|---:|---:|---:|
| 4.1 Real sequences | 35 | 64 | 51 | 13 | 0 |
| 4.2 Subsequences and sequential criteria | 13 | 19 | 16 | 3 | 0 |
| 4.3 Numerical series | 43 | 89 | 78 | 8 | 3 |
| 4.4 Function sequences and series | 31 | 65 | 54 | 9 | 2 |
| 4.5 Power series | 34 | 58 | 52 | 4 | 2 |
| **Total** | **156** | **295** | **251** | **37** | **7** |

The [30 open originals](coverage/issues.json) comprise:

- **Seven exercises.** 4.3.28 and 4.5.4 need nonzero rational functions.
  In 4.3.34 one residue class is unspecified; 4.3.41(b) uses negative
  indices in a one-sided sequence. The correction uses the absolute
  index difference. In 4.4.13(a) the approach must stay inside the
  uniformity set. In 4.4.19(b) even uniform convergence of absolute
  values cannot justify comparing separate suprema. In 4.5.8(f) zero
  parameters can terminate the series or make the quotient undefined.
- **Theorem 4.3.23 and fourteen supporting claims.** Summing at the cut
  indices instead of consecutive block indices can omit mass. Other
  issues include strict estimates at equality, offsets, a phase exclusion,
  domains and endpoint values, and incorrect exponents or signs. One
  proof gap remains distinct from the printing issues: in Example 4.4.9
  the derivative formula and uniform convergence on compact subsets
  are drafted, but divergence of the derivatives is shown only at 1/2.
  The doubling argument does not cover every interior point.
- **Eight selected answers.** The two disputed limits in 4.1.4(b,c)
  are 1 and 0. The series in 4.3.17(d) diverges. The answers for
  4.4.19(b) and 4.5.8(f) inherit the exercise defects. The arctangent
  derivatives alternate in 4.5.17, the degree-five coefficient in
  4.5.24(a) is −1/30, and the stated recurrence in 4.5.28 has complex
  conjugate roots, not the two real roots of the opposite-sign recurrence.

## Chapter 5

The 39 modules cover PDF 291–370 and selected answers 567:71–569:74.
The 520 records include 191 exercise records and 52 transfers of earlier
questions to Euclidean space. The exercises have 113 answer links and
18 hint links. Counts by section below exclude the transfers, separate
corrections and supporting witnesses.

| Section | Headings | Exercise records | Implemented | Referenced | Open |
|---|---:|---:|---:|---:|---:|
| 5.1 Euclidean space | 33 | 62 | 51 | 9 | 2 |
| 5.2 Limits and continuity | 15 | 40 | 35 | 3 | 2 |
| 5.3 Partial derivatives and the differential | 25 | 52 | 46 | 3 | 3 |
| 5.4 Chain rule and Taylor expansion | 25 | 37 | 35 | 0 | 2 |
| **Total** | **98** | **191** | **167** | **15** | **9** |

The [38 open originals](coverage/issues.json) are distinct from the
drafted corrections:

- **Nine exercise parts.** The endpoints of 5.1.9(b) have different
  dimensions as printed; 5.1.19(a) repeats a coordinate and leaves
  another unbound. In 5.2.3(a) the graph must approach through the
  domain; 5.2.13 needs nonemptiness. In 5.3.12(b) word length is the
  total multiplicity. In 5.3.21(a,b) use the same step on both axes
  and take it small enough to include the edges. In 5.4.17 exclude
  the center; in 5.4.21(b) the printed discriminant gives −8, not zero.
- **Five theorems and two corollary parts.** 5.2.8–9 require accumulation
  in the domain used for the limit, and 5.2.12 requires a nonempty
  compact set. 5.4.5 needs distinct endpoints; 5.4.8 needs the actual
  displacement and a nondegenerate chord for a distinct remainder point.
  Both signs of the discriminant in 5.4.11 fail as printed. The
  correction uses the product of the diagonal entries minus the square
  of the mixed entry.
- **Sixteen supporting claims, one equation and one hint.** These
  include the ball and segment conventions, weak diameter bounds,
  repeated coordinates, radial distance estimates, the missing norm
  bar in 5.2.7, existence of partials at extrema, the unspecified
  direction base, strict inequalities at zero, one-sided signs on rays
  and the range of a principal inverse angle.
- **Four selected answers.** The exponent classification in 5.2.7
  needs the single-coordinate case and the all-zero case. In 5.2.9(e)
  a continuous extension exists beyond the domain closure. The mixed
  derivative in 5.3.6(c) lacks a product-rule term. The proposed family
  in 5.3.8 allows cancellation, though one choice gives a valid example.

**Lean was not run; the proof drafts remain unverified.**

## Chapter 6

Reviewed the chapter and the selected answers from PDF 569 line 75 through
574 line 115. The 33 modules have 396 source records. The exercise records
include 94 links to selected answers and 10 to hints. Part counts include
the three identities requested by 6.1.11 and the two sets of transformations
in 6.1.14. The two descriptions in 6.2.1 form one equivalence.

| Section | Headings | Exercise records | Implemented | Referenced | Open |
|---|---:|---:|---:|---:|---:|
| 6.1 Linear transformations and matrices | 22 | 42 | 35 | 6 | 1 |
| 6.2 Continuity and differentiability | 23 | 39 | 26 | 7 | 6 |
| 6.3 Inverse functions | 23 | 43 | 40 | 1 | 2 |
| 6.4 Implicit functions | 20 | 29 | 27 | 0 | 2 |
| **Total** | **88** | **153** | **128** | **14** | **11** |

The [29 open originals](coverage/issues.json) are separate from their
corrections and witnesses:

- **Eleven exercise records.** The constant in 6.1.3(a) prevents linearity.
  The extremum in 6.2.7 and the noninjectivity in 6.3.3 require nonempty
  domains. The conclusion in 6.2.11 names a different map. The limits in
  6.2.12(a–c) and 6.2.15 have an unbound argument, with a vector divisor
  in 6.2.12. In 6.3.18 both derivatives are needed. Exercise 6.4.13 starts
  one coordinate at the wrong value. In 6.4.17 mere existence of iterated
  partials does not justify differentiation along the graph. The issue
  explains the second-order obstruction; the Lean draft treats the
  continuous-derivative version, not that counterexample.
- **One lemma, one example, seven claims and six equations.** These include
  strict estimates at equal points, the radical scale, the inverse
  equation, the square map's determinant, the forward error and where
  to evaluate the inverse derivative. Distinct argument translates need
  a nonempty domain; a single sign relating two root branches needs a
  connected domain. Other corrections address inverse component names,
  implicit indices, higher regularity and a mixed derivative denominator.
- **Three selected answers.** The matrix in 6.1.12(a) has a wrong entry,
  the differential in 6.1.15(a) interchanges two powers, and 6.4.6(c)
  changes the input to a point where the equation has no solution.

**Lean was not run; the proof drafts remain unverified.**

## Chapter 7

The 31, 24 and 25 headings give 41, 52 and 34 exercise records. Of these
127 cases, 106 have proof drafts, 17 refer to earlier results and four
are open as printed. The 43 modules also cover the numbered results,
examples and supporting claims, with 61 answer links to PDF 575.

- **Nine claims and one example.** The disputed claims concern distinct
  sums versus distinct taggings, a cell count, the difference between
  an arc and a half-disc, three indices in iterated integrals, frontier
  coverage at a box edge, a neighborhood mistaken for the null set,
  and the choice of center for normalizing a derivative. Example 7.3.7
  needs ordered radii; positive radii alone allow the empty annulus.
- **Four exercise cases.** The integrand in 7.2.5(c) needs a value at
  the origin. In 7.2.10 the first section has the wrong interval.
  In 7.2.22 the inner integral at zero diverges; the continuously
  extended weighted section has integral 1/2. In 7.3.24(b) the moment
  formula needs row-specific lower endpoints.
- **Eight selected answers.** Fixing the third coordinate in 7.2.8(b)
  gives `z + 3/8` and `z + 5/8`. The negative intersection in 7.2.14(d)
  changes the area. Three formulas for 7.2.19 and the volume in
  7.3.24(a) assume different endpoints from the questions. The wedge
  in 7.3.14(a) has area 2/3, and all four components in 7.3.21 give
  zero by reflection. The original candidates and the calculations
  distinguishing them have separate records.

**Lean was not run; the proof drafts remain unverified.**

## Chapter 8

The 30, 12 and 8 headings give 62, 16 and 11 exercise records. Of these
89 records, 64 have proof drafts, 20 directly reuse results and five
remain open as printed. The three conditions in 8.3.1 form a single
equivalence. The sequence of requests in 8.1.20 is recorded as (i)–(iii);
the scalar bound is used in the vector inequality. The self-reference
in 8.1.22(b) is read as a request to use (a).

All 24 open originals have distinct witness records and links to
corrections or applicable results in [the issue ledger](coverage/issues.json).

- **§8.1 (13).** The real triangle display repeats a leg. Power formulas
  have dimension-one exceptions, zero normalizers and a false assertion
  of homogeneity for an unrooted fractional power. The bisection argument
  needs a decaying width. In the nested-set proof, diameter can be attained,
  a sequence limit need not be an accumulation point, and the final
  triangle estimate must include both radii. Open balls need strict
  cutoffs. Exercises 8.1.6(b) and 8.1.10 need, respectively, a second
  point and a nonisolated ambient point.
- **§8.2 (7).** The number of centers must vary with the net, and the
  countable-cover argument needs a subsequence. The strict separation
  and zero-tail net estimates have endpoint failures. The polygonal
  estimate uses an inequality, not equality. The empty family in 8.2.2(c)
  and the empty compact set in 8.2.5 require nonemptiness qualifications.
- **§8.3 (4).** Theorem 8.3.3 must omit the basepoint in the sequence
  test. The iteration estimate needs the first displacement and permits
  equality at a fixed start. The Fredholm estimate must compare the two
  inputs. In 8.3.3(b) both extrema belong in the nonempty compact domain,
  not an unrelated real interval.

**End of Trench.** All eight chapter lists are accounted for: 792 headings
and 1,440 exercise records. PDF 560–575 has 674 answer links to Chapters
1–7 and no Chapter 8 section. PDF 576–587 is the index. There is no next
chapter in this edition. **Lean was not run; all drafts remain unverified.**
