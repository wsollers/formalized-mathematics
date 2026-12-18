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
| **Total** | **1,234 records** | **320** | **1,080** | **95** | **59** |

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

**Next:** Chapter 4, PDF 188 (printed 178 again). Selected answers resume
on PDF 564 at line 88.
