# Basic Analysis II: coverage

**Build status**

Lake includes this book in the [default build](../../BUILD.md).
The build target for all 112 modules and the book aggregate is
`lake build Lebl.BasicAnalysis2`. The [issue register](coverage/issues.json)
tracks statements that remain unresolved as printed. The notes below
describe the original source inventory.

## Source inventory

Implemented counts
authored definitions and proof scripts, referenced counts direct reuse,
and open counts claims not established as stated. These are source records,
not proof-checking results. See [the manifest](coverage/manifest.json)
and [issues and exclusions](coverage/issues.json).

| Chapter | Reviewed scope | Implemented | Referenced | Open |
|---|---|---:|---:|---:|
| 8 | Introduction and §§8.1–8.6, PDF/printed 5–64 | 327 | 35 | 9 |
| 9 | §§9.1–9.3, PDF/printed 65–90 | 154 | 6 | 4 |
| 10 | §§10.1–10.7, PDF/printed 91–138 | 327 | 19 | 6 |
| 11 | §§11.1–11.8, PDF/printed 139–208 | 423 | 32 | 14 |
| **Total** | **276 of 276 exercise headings** | **1231** | **92** | **33** |

## Chapter 8 — Several variables and partial derivatives

The introduction is course guidance. Chapter 8 contains 63 numbered
non-exercise headings and 83 exercise headings. Counting lettered parts
separately gives 130 exercise records, including the open part 8.6.7(b);
corrections and counterexamples are counted separately. Page 64 has only
the running header and page number.

| Section | Pages | Exercise headings | Exercise records | Implemented | Referenced | Open |
|---|---:|---:|---:|---:|---:|---:|
| 8.1 Vector spaces, maps, convexity | 7–19 | 20 | 21 | 81 | 13 | 1 |
| 8.2 Norms and matrices | 20–34 | 19 | 37 | 103 | 12 | 3 |
| 8.3 Differentiation | 35–45 | 16 | 25 | 48 | 6 | 1 |
| 8.4 Continuity | 46–50 | 10 | 12 | 25 | 1 | 1 |
| 8.5 Inverse and implicit functions | 51–59 | 11 | 25 | 51 | 3 | 2 |
| 8.6 Higher derivatives | 60–64 | 7 | 10 | 19 | 0 | 1 |

Eight literal readings have separate counterexample and correction drafts:
the denominator in a dependence relation (p. 11), the zero-space identity
norm (p. 22), reversed row indices (p. 30), the open-ball hull hint
(p. 31), local inversion without continuous differentiability (p. 42),
the missing interior witness on a singleton interval (Lemma 8.4.1), the
empty-space fixed-point claim (p. 51), and the strict error bound at zero
(8.6.7(b)). The last correction suffices for 8.6.7(c). The ninth open
record is the global polynomial inverse question on p. 54; a separate
draft treats only the local inverse.

## Chapter 9 — One-dimensional integrals in several variables

The 29 numbered non-exercise headings and 34 exercise headings are
accounted for. There are 50 exercise records including lettered parts;
48 have drafts and two have counterexamples instead of proofs. The
optional drawing in 9.2.15(e) is represented by the mathematical trace
and the accumulation of corners, not a rendered plot.

| Section | Pages | Exercise headings | Exercise records | Implemented | Referenced | Open |
|---|---:|---:|---:|---:|---:|---:|
| 9.1 Differentiation under the integral | 65–70 | 9 | 14 | 29 | 0 | 0 |
| 9.2 Path integrals | 71–82 | 15 | 25 | 75 | 3 | 3 |
| 9.3 Path independence | 83–90 | 10 | 11 | 50 | 3 | 1 |

Exercise 9.3.7, Hint 2 (p. 89, `p089_l28`) now has a supplied proof.
On each short smooth piece, the velocity estimate keeps nonconsecutive
balls disjoint. At a corner the two chains share one ball. The existing
proof of the exercise still normalizes potentials by accumulated work.

Four records remain open:

- On p. 74, two simple loops with the same image need not start at the
  same point. The draft moves the seam before constructing an interval
  bijection, with a shifted square as the obstruction.
- The extension on p. 77 and its exercise 9.2.14 are separate records.
  Two squares meeting at one vertex allow reversal of just one lobe,
  changing the integral of `y dx` from `−2` to `0`.
- In 9.3.10 the distinct intersection count does not bound winding.
  A circle traversed twice meets the cut in only one point. The drafts
  give the integer period and a bound using parameter visits.

## Chapter 10 — Multivariable integral

The 53 numbered non-exercise headings and 73 exercise headings are
accounted for. Counting parts separately gives 100 exercise records:
92 authored, six direct references and two open. Corrections and
counterexamples are separate records, not extra exercise parts.

| Section | Pages | Exercise headings | Exercise records | Implemented | Referenced | Open |
|---|---:|---:|---:|---:|---:|---:|
| 10.1 Rectangles and compact support | 91–102 | 13 | 16 | 60 | 3 | 0 |
| 10.2 Fubini and iteration | 103–107 | 9 | 13 | 34 | 1 | 0 |
| 10.3 Outer volume and nullity | 108–116 | 16 | 23 | 60 | 6 | 1 |
| 10.4 Oscillation and integrability | 117–122 | 13 | 15 | 38 | 1 | 1 |
| 10.5 Jordan regions | 123–127 | 9 | 15 | 39 | 5 | 2 |
| 10.6 Green's theorem | 128–133 | 7 | 12 | 62 | 1 | 1 |
| 10.7 Substitution | 134–138 | 6 | 6 | 34 | 2 | 1 |

The new proof of consistent sides in §10.6 (page 128, `p128_l19`)
supplies the omitted argument using local separation and the
piecewise regular Jordan curve theorem. Both are proved in this
book's `Background` modules. In coordinates along the tangent, the ratio of the
two displacements crosses the logarithm cut once. Its jump makes
the left index one greater than the right. The exterior side is
locally connected and the domain is connected, so the interior
side cannot change as the loop is traversed.

The new direction rule on pages 128–129 (`p129_l03`) uses that
index jump to distinguish outer loops from holes. A positive outer
loop has index one on the bounded side, and a positive hole has
index minus one there. If the boundary is connected, it is the
only loop and its bounded side contains the domain.

Theorem 10.6.4 on page 129 (`theorem_10_6_4`) now has a supplied
proof for the full domain class. Lebl gives the graph computation
and suggests cutting the general domain into pieces. The new proof
uses Green's identity for cycles to avoid assuming that geometric
step. That identity is proved in `Background/AreaIdentity.lean`; the
argument follows §4.6 of Lebl's complex analysis guide, but nothing is
imported from that book. The orientation
argument matches each given loop with its signed boundary component.
The coordinate change preserves area and turns the sum of Chapter 9
work integrals into the real form of the cycle integral.

For the type III case on pages 129–130 (`p129_l60`), the new proof
first restricts both graphs to the actual coordinate projections.
Lebl's two fundamental theorem computations give the signed graph
formula. Comparison through the common integral of curl identifies it
with work along arbitrary positive loops, including vertical tangencies
and corners. This last step uses the independently supplied proof
above and does not assume that a graph parameter is regular.

Six records remain open.

- Lemma 10.3.9 needs a positive derivative bound for an open target
  ball. A constant map refutes the zero-bound case.
- The note after 10.4.13 needs positive volume for strict positivity
  of the integral. A point box is a counterexample.
- Proposition 10.5.8 and 10.5.3(b) omit boundedness of the continuous
  strip integrand. The drafts give the reciprocal counterexample, the
  bounded case, and a separate formula with inner Darboux envelopes.
- The proposed cutting argument on page 129 (`p129_l38`) stays open.
  A new counterexample (`p129_l38_counterexample`) rules out a finite
  subdivision into type III domains in the original axes. The top
  graph oscillates across the horizontal axis. No single closed piece
  can cover two peaks without also covering a point above a trough.
  The example leaves open the use of rotations or limiting arguments.
- In 10.7.6 the square-root map has unbounded derivative on the open
  unit interval. The unweighted composition remains proper. The drafts
  separate a bounded weighted integrand from an improper exhaustion
  interpretation of the identity.

## Chapter 11 — Functions as limits

The 77 numbered non-exercise headings and 86 exercise headings are
accounted for. The exercises give 118 records after splitting parts:
100 authored, 13 direct references and five open as stated. The citation
at 157:7 points to Volume I, Exercise 5.4.11. It is not another exercise.
Corrections, counterexamples and independent hints have their own records.

| Section | Pages | Exercise headings | Exercise records | Implemented | Referenced | Open |
|---|---|---:|---:|---:|---:|---:|
| 11.1 Complex numbers | 139–143 | 9 | 12 | 34 | 4 | 0 |
| 11.2 Interchanging limits | 144–152 | 10 | 11 | 44 | 9 | 0 |
| 11.3 Power series and analyticity | 153–162 | 11 | 17 | 58 | 5 | 1 |
| 11.4 Exponentials and trigonometry | 163–168 | 11 | 17 | 50 | 3 | 1 |
| 11.5 Maximum principle and polynomial roots | 169–171 | 7 | 7 | 24 | 2 | 1 |
| 11.6 Equicontinuity and compactness | 172–178 | 11 | 15 | 42 | 2 | 0 |
| 11.7 Polynomial and algebra approximation | 179–191 | 14 | 23 | 86 | 4 | 9 |
| 11.8 Fourier series | 192–208 | 13 | 16 | 85 | 3 | 2 |

Fourteen original claims remain open. The ledger links each to a
counterexample and, where applicable, a separate correction:

- Exercise 11.3.3 needs a nonzero entire function. The angle argument
  on p. 167 must allow angle zero. In Exercise 11.5.3 the puncture must be at
  the specified zero, not necessarily the origin.
- The convolution remark on p. 182 fails for variable coefficients.
  The cardinality comparison in 11.7.3 and the reflection obstruction
  on p. 184 require nondegenerate intervals.
- The closure laws in Definition 11.7.5 permit an empty family. This affects
  Theorems 11.7.12 and 11.7.16 on the empty space and Exercise 11.7.10
  on a singleton.
  The corrected results require a nonempty family, not a unit.
- Both parts of 11.7.13 need continuity. The hint to 11.7.14 needs
  distinct nodes; the construction itself works after deduplication.
- On p. 197 the integral defines a seminorm before quotienting by
  almost-everywhere equality. The p. 205 footnote gives sine amplitudes
  rather than the complex coefficients at the two signed frequencies.

## Volume II endpoint

Chapters 8–11 account for 83 + 34 + 73 + 86 = 276 exercise headings,
or 398 exercise records with subparts. The volume has 1,356 source
records in all, including the 33 open originals. Page 208 has only a
running header; pp. 209–217 contain further reading, index and notation,
not additional exercises or solutions.

**Next:** Lebl, *Tasty Bits of Several Complex Variables*, Chapter 00,
PDF p. 5.
