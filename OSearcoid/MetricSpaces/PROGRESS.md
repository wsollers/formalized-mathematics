# Formalization progress

Mícheál Ó Searcóid, *Metric Spaces* (2007). The source pass was written without
running Lean. `OSearcoid` is now part of the [default build](../../BUILD.md),
and CI compiles every module. Implemented means a declaration with a definition
or a complete proof; referenced means a reused notion. `corrected` counts
printed statements that are wrong, have an entry in [errata.tex](errata.tex) and
have a proved corrected version. They are neither implemented nor open. Counts
refer to source items, including separately identified refutations and repairs.
[OBJECTION.md](OBJECTION.md) has the reasoning for each doubtful passage,
including three that we had misread.

| Scope | Implemented | Referenced | Corrected | Open | Total |
|---|---:|---:|---:|---:|---:|
| 1.1 and introduction | 34 | 0 | 0 | 2 | 36 |
| 1.2–1.6 | 29 | 1 | 0 | 0 | 30 |
| 1.7 | 16 | 0 | 2 | 0 | 18 |
| Exercises and associated definitions/claims | 34 | 0 | 0 | 0 | 34 |
| Independent selected-solution claims | 5 | 0 | 0 | 0 | 5 |
| Chapter01, PDF 20–39 (printed 1–20), 295–296 (279–280) | 118 | 1 | 2 | 2 | 123 |
| 2.1–2.8 and related claims | 71 | 2 | 1 | 0 | 74 |
| Chapter 2 exercises | 18 | 0 | 0 | 0 | 18 |
| Chapter 2 independent selected-solution claims | 9 | 0 | 1 | 0 | 10 |
| Chapter02, PDF 40–53 (printed 21–34), 296–297 (280–281) | 98 | 2 | 2 | 0 | 102 |
| 3.1–3.8 and related claims | 100 | 2 | 2 | 0 | 104 |
| Chapter 3 exercises | 25 | 0 | 0 | 0 | 25 |
| Chapter 3 ancillary exercise claims | 4 | 0 | 1 | 0 | 5 |
| Chapter 3 independent selected-solution claims | 18 | 0 | 1 | 0 | 19 |
| Chapter03, PDF 54–70 (printed 35–51), 297–298 (281–282) | 147 | 2 | 4 | 0 | 153 |
| 4.1–4.7 and related claims | 99 | 0 | 1 | 0 | 100 |
| Chapter 4 exercises | 33 | 0 | 1 | 0 | 34 |
| Chapter 4 ancillary exercise items | 4 | 2 | 0 | 0 | 6 |
| Chapter 4 independent selected-solution claims | 16 | 0 | 1 | 0 | 17 |
| Chapter04, PDF 71–87 (printed 53–69), 298–299 (282–283) | 152 | 2 | 3 | 0 | 157 |
| 5.1–5.4 and related claims | 104 | 4 | 8 | 1 | 117 |
| Chapter 5 exercises | 32 | 0 | 0 | 0 | 32 |
| Chapter 5 ancillary exercise items | 3 | 0 | 0 | 0 | 3 |
| Chapter 5 independent selected-solution claims | 11 | 0 | 1 | 0 | 12 |
| Chapter05, PDF 88–99 (printed 71–82), 299–300 (283–284) | 150 | 4 | 9 | 1 | 164 |
| 6.1–6.11 and related claims | 124 | 2 | 2 | 0 | 128 |
| Chapter 6 exercises | 27 | 0 | 0 | 0 | 27 |
| Chapter 6 ancillary exercise items | 4 | 0 | 0 | 0 | 4 |
| Chapter 6 independent selected-solution claims | 14 | 0 | 0 | 0 | 14 |
| Chapter06, PDF 100–119 (printed 83–102), 300 (284) | 169 | 2 | 2 | 0 | 173 |
| 7.1–7.13 and related claims | 143 | 7 | 2 | 1 | 153 |
| Chapter 7 exercises | 29 | 0 | 0 | 0 | 29 |
| Chapter 7 ancillary exercise items | 2 | 0 | 0 | 0 | 2 |
| Chapter 7 independent selected-solution claims | 23 | 0 | 0 | 0 | 23 |
| Chapter07, PDF 120–141 (printed 103–124), 300–302 (284–286) | 197 | 7 | 2 | 1 | 207 |
| 8.1–8.10 and related claims | 143 | 4 | 3 | 0 | 150 |
| Chapter 8 exercises and separate repairs | 33 | 0 | 1 | 0 | 34 |
| Chapter 8 ancillary exercise definition | 1 | 0 | 0 | 0 | 1 |
| Chapter 8 independent selected-solution claims | 25 | 0 | 3 | 0 | 28 |
| Chapter08, PDF 142–163 (printed 125–146), 302–303 (286–287) | 202 | 4 | 7 | 0 | 213 |
| 9.1–9.9 and recap, including separate repairs | 121 | 1 | 7 | 1 | 130 |
| Chapter 9 exercises | 22 | 0 | 0 | 0 | 22 |
| Chapter 9 independent selected-solution claims | 14 | 0 | 2 | 0 | 16 |
| Chapter09, PDF 164–180 (printed 147–163), 303–304 (287–288) | 157 | 1 | 9 | 1 | 168 |
| 10.1–10.12, including separate repairs | 180 | 0 | 2 | 0 | 182 |
| Chapter 10 exercises | 21 | 0 | 0 | 0 | 21 |
| Chapter 10 ancillary exercise definition, claim and counterexample | 3 | 0 | 0 | 0 | 3 |
| Chapter 10 independent selected-solution claims | 20 | 0 | 2 | 0 | 22 |
| Chapter10, PDF 181–206 (printed 165–190), 304–305 (288–289) | 224 | 0 | 4 | 0 | 228 |
| 11.1–11.9, including separate repairs | 106 | 0 | 6 | 0 | 112 |
| Chapter 11 exercises | 14 | 0 | 0 | 0 | 14 |
| Chapter 11 independent selected-solution claims | 16 | 0 | 2 | 0 | 18 |
| Chapter11, PDF 207–220 (printed 191–204), 305–306 (289–290) | 136 | 0 | 8 | 0 | 144 |
| 12.1–12.11, including separate repairs | 153 | 2 | 6 | 0 | 161 |
| Chapter 12 exercises | 35 | 0 | 0 | 0 | 35 |
| Chapter 12 independent selected-solution claims | 24 | 1 | 3 | 0 | 28 |
| Chapter12, PDF 221–242 (printed 205–226), 306 (290) | 212 | 3 | 9 | 0 | 224 |
| 13.1–13.6, including separate repairs | 156 | 9 | 3 | 0 | 168 |
| Chapter 13 exercises | 24 | 0 | 0 | 0 | 24 |
| Chapter 13 independent selected-solution claims | 15 | 0 | 1 | 0 | 16 |
| Chapter13, PDF 243–260 (printed 227–244), 307 (291) | 195 | 9 | 4 | 0 | 208 |
| A.1–A.3: statements and equivalence | 17 | 1 | 0 | 0 | 18 |
| A.4–A.9: proof methods and induction | 20 | 4 | 0 | 0 | 24 |
| A.10–A.11: existence and assumptions | 6 | 4 | 0 | 0 | 10 |
| AppendixA, PDF 261–266 (printed 245–250) | 43 | 9 | 0 | 0 | 52 |
| B.1–B.8: sets, numbers, order and intervals | 64 | 18 | 0 | 0 | 82 |
| B.9–B.16: products, families, functions, chains and equivalence | 65 | 5 | 1 | 0 | 71 |
| B.17–B.19: cardinality, sequences and choice | 39 | 1 | 1 | 5 | 46 |
| B.20–B.22: algebra, isomorphisms and dimension | 50 | 0 | 2 | 1 | 53 |
| AppendixB, PDF 267–294 (printed 251–278) | 218 | 24 | 4 | 6 | 252 |
| **Book total** | **2418** | **70** | **69** | **11** | **2568** |

## Chapter 1

Both in-text questions (1.3.3 and 1.7.10) and Q 1.1–1.24 are proved.
The 32 exercise records distinguish the two metrics in Q 1.5 and 1.24,
both tasks in Q 1.6, 1.10, 1.13 and 1.18, and all three parts of Q 1.23.

Selected solutions use the same exercise IDs. PDF 295: Q 1.4 (lines
7–57), 1.7 (58–65), 1.12 (66–70). PDF 296: Q 1.14 (3–7), 1.15 (8–9),
1.16 (10–17), 1.17 (18–19), 1.19 (20–26), 1.20 (27), 1.22 (28–30),
1.24 (31–38). The next chapter starts at line 39 on that solutions page.

Open: graph data `p026_l14` and the incomplete pedigree `p027_l17`. Both depend
on a picture that does not give enough data. The scalars in Example 1.7.7 and
the empty basis in Question 1.7.10 are corrected (OSearcoid-001 and
OSearcoid-002).

## Chapter 2

All Q 2.1–2.12 are proved. The 18 records separate the two
parts of Q 2.7, both inclusions and both strict examples in Q 2.8, and
the two directions of each of Q 2.9 and 2.10. Q 2.11 supplies the
tolerance-independent supremum used in 2.8.4. The alternative via
Bolzano–Weierstrass is `p050_l41`. The question on PDF 42 lines 36–40
is covered by 2.2.5(iii).

Selected solutions: Q 2.3 (PDF 296 lines 40–41), 2.5 (42), 2.8
(43–55), 2.9 (56–68), and 2.10 (296 lines 69–71 through 297 line 13).
The two references are `Metric.infEDist` and `Metric.hausdorffEDist`.

Two statements are corrected: the failure of the metric laws for the distance
between sets, which needs two points (OSearcoid-003), and the example in the
answer to Q 2.10, whose point is not in the set (OSearcoid-045).

## Chapter 3

The in-text questions 3.2.2, 3.2.3, 3.5.3, 3.6.7 and 3.7.4 and all
Q 3.1–3.19 are proved. The 25 exercise records distinguish
both operations in Q 3.5 and 3.14, both assertions in Q 3.12, and two
positive implications and two counterexamples in Q 3.11. The two
references are `preCantorSet` and `cantorSet`. The digit criterion on
PDF 58 lines 65–68 is recorded at Q 3.8.

Selected solutions: PDF 297 lines 15–19 (Q 3.1), 20–40 (3.4), 41–62
(3.8), 63–76 (3.9); PDF 298 lines 3–8 (3.11), 9 (3.15), 10–12 (3.19).
The exercise declarations retain the conclusions; independent claims
and discrepancies have separate entries.

Four statements are corrected: the nearest member of an empty set
(OSearcoid-004), intervals with one point (OSearcoid-005), the domain of the
graph in Q 3.4 (OSearcoid-006) and the midpoints in the answer to Q 3.9
(OSearcoid-046).

## Chapter 4

The in-text questions 4.1.12, 4.3.3, 4.3.4 and 4.3.5 and all Q 4.1–4.30
are inventoried. The 34 exercise records separate both tasks of Q 4.12,
4.19, 4.24 and 4.26. Ancillary records include the Q 4.28 metric proof,
the Q 4.24 refutation and repair, and the definitions of perfect, nowhere
dense and separable. The latter two directly reference Mathlib.

Selected solutions: PDF 298 lines 14 (Q 4.2), 15–21 (4.5), 22–24 (4.6),
25–28 (4.7), 29–33 (4.10), 34–39 (4.12), 40–44 (4.13), 45–46 (4.14),
47 (4.15), 48–55 (4.19), 56–58 (4.22); PDF 298 line 59 through PDF 299
line 18 (4.23); PDF 299 lines 19–20 (4.25), 21–22 (4.26), 23–26 (4.27).

Three statements are corrected: an infinite distance used as a real number
(OSearcoid-007), the projections in Q 4.24 when a factor is empty
(OSearcoid-008) and the wrong space in the answer to Q 4.13 (OSearcoid-047).
The converse in Q 4.24 has its own diagonal counterexample.

## Chapter 5

The four in-text questions 5.1.8, 5.1.11, 5.1.12 and 5.4.7 are inventoried,
including the dimension-zero qualification to 5.4.7. All Q 5.1–5.17 are
proved. The 32 exercise records distinguish the six formulas of Q 5.3,
both tasks of Q 5.5, 5.7, 5.9 and 5.10, and the three parts each of
Q 5.15–5.17. Two exercise definitions and the stretching-distance identity
are counted separately. The four referenced definitions specialize
Mathlib balls to positive radii and to unit balls.

Selected solutions: PDF 299 lines 28–29 (Q 5.2), 30–32 (5.4), 33–47
(5.9), 48–69 (5.10), 70–71 (5.13), 72–78 (5.14); PDF 300 lines 3–9
(5.16). For Q 5.9, the exponential graph gives the requested zero-gap
example; two singletons address the distinct nonzero-gap observation.
Q 5.14 retains a common radius within each box, even though the selected
argument first chooses separate coordinate radii.

One claim is open: the nonconvexity of a particular drawn tube (`p097_l20`). The
drawing gives no data; a criterion for a nonconvex chord is proved. Nine claims
are corrected, in OSearcoid-007 and OSearcoid-009 to OSearcoid-013: the radius
about the origin, two pointwise estimates used as uniform ones, two statements
about balls that reach down to zero, two infinite distances, the empty set in
the zero space, and the symmetry of balls with other centres.

## Chapter 6

Both numbered questions (6.5.2, 6.8.7), the uniqueness question in
6.11.2 and all Q 6.1–6.15 are proved. The 27 exercise entries separate
both limits in 6.2, all three parts of 6.3, the outer estimates and
combined chain of 6.4, four assertions in 6.6, convergence and divergence
in 6.7–6.8, domain and limit in 6.9, and implication and failed converse
in 6.11. The two references are the extended-real limit definitions;
the tail formulas have separate proofs.

Selected solutions on PDF 300: Q 6.1 (line 11), 6.4 (12–35), 6.6
(36–40), 6.7 (41–50), 6.8 (51–59), 6.13 (60–61), 6.14 (62–65).
The direct density argument uses the sequential closure criterion.

Two local statements are corrected: the letter in a displayed tail
(OSearcoid-014) and an integral over a single point (OSearcoid-015). Neither
affects the conclusion of its example.

## Chapter 7

Sections 7.1–7.13 and all Q 7.1–7.23 are proved. Q 7.4, 7.11,
7.12, 7.14 and 7.16 have separate part entries. Q 7.8 also records
the cardinality of the limiting set, and Q 7.13 treats the first-index
branch separately. The selected answers on PDF 300:66–302:13 cover
Q 7.2, 7.4, 7.6, 7.9, 7.11, 7.16, 7.18, 7.19, 7.21, 7.22 and 7.23.
Their additional claims include the diagonal separation argument and
the two-stage subsequence extraction used in the spanning-set induction.

Open: `p138_l27` gives no precise meaning to prevalence among closed convex
sets. The projection theorem and a family failing the universal property are
proved. Two steps in the proof of Theorem 7.8.2 are corrected: a covering radius
that can be zero (OSearcoid-016) and a relation that lets a point lie outside the
set (OSearcoid-059). No question is open.

## Chapter 8

Sections 8.1–8.10, including the in-text questions, and Q 8.1–8.26
are inventoried. The exercise records distinguish the extended and
real distance versions of Q 8.6, the directions and graph repair of
Q 8.8, both directions in Q 8.10, the two operations in Q 8.12,
both witnesses in Q 8.18 and both scalar claims in Q 8.26. Selected
answers on PDF 302:14–303:56 cover Q 8.1, 8.3, 8.5, 8.8, 8.9,
8.12–8.14, 8.18, 8.19 and 8.24.

Seven printed claims are corrected, in OSearcoid-017 to OSearcoid-020 and
OSearcoid-048 to OSearcoid-050: the direction of monotonicity in the radius, a
zero tolerance, the continuity of an outer function, the closed range in Q 8.8,
a missing condition in the answer to Q 8.1, and the zero increment and missing
absolute value in the answer to Q 8.24. Q 8.8 is the only exercise here that is
wrong as printed. Its forward direction, a counterexample and the closed-graph
version in the printed answer are proved. Q 8.24 has an independent
interval-integral proof.

## Chapter 9

Sections 9.1–9.9, Q 9.2.4, Q 9.2.6 and both readings of Q 9.9.3
are inventoried. All Q 9.1–9.14 are proved. The 22 exercise records
separate three domains in Q 9.3, four classes in Q 9.8, three
conclusions in Q 9.9 and both implications of Q 9.10. PDF 303:57–304:11
supplies selected answers to Q 9.1, 9.4, 9.6, 9.10, 9.11 and 9.13.

One claim is open: the pictured curve lacks data to verify the areas of its two
lobes (`p173_l11_lobes`). Nine claims are corrected, in OSearcoid-021 to
OSearcoid-023, OSearcoid-025 to OSearcoid-027, OSearcoid-051 and OSearcoid-052:
a strict bound on a diameter, the image of the whole space instead of a compact
subset, signed slopes, the distance of a set from itself, two strict
inequalities at equal points, the missing continuity in the summary, an empty
family, and division by a vector. The sentence about intervals in Example 9.5.2
is correct in its ordinary sense (OSearcoid-024).

## Chapter 10

Both in-text questions and all Q 10.1–10.16 are proved. The 21
exercise records separate closedness and completeness in Q 10.5,
the four implications in Q 10.8 and the contraction and fixed point
in Q 10.12. Q 10.9 distinguishes the empty space explicitly. The
selected answers at PDF 304:12–305:62 concern Q 10.3, 10.5, 10.7,
10.8, 10.10, 10.14 and 10.16.

Four claims are corrected: Baire's theorem in the empty space, twice
(OSearcoid-030), and two steps in the answers to Q 10.8 and Q 10.16
(OSearcoid-053 and OSearcoid-054). Two doubts were misreadings of ours. The book
gives an empty intersection no meaning, so Theorem 10.4.1(i) and the matching
statement in Section 12.4 are proved for nonempty families (OSearcoid-028). The
union sign in the fern function was lost in our text copy (OSearcoid-029).

## Chapter 11

Both in-text questions (11.2.4 and 11.5.4) and Q 11.1–11.10 are
proved. The 14 exercise records separate the two conclusions in
Q 11.4, 11.7, 11.8 and 11.9. Selected answers at PDF 305:63–306:4
concern Q 11.4, 11.5, 11.8 and 11.9.

Eight claims are corrected, in OSearcoid-031 to OSearcoid-033, OSearcoid-055 and
OSearcoid-056. A product metric need not preserve the distances in a slice.
Three statements about components need a nonempty space. The compact comb refutes
both the general claim of Example 11.8.7 and the continuity of its extension.
[SmallPaths](Chapter11/SmallPaths.lean) proves the claim for spaces that are
also locally pathwise connected; the square-filling example has its own
construction. Two statements in the answer to Q 11.9 concern an unbounded
"path" and a segment of length zero.

## Chapter 12

Both in-text questions (12.1.5 and 12.7.5) and all Q 12.1–12.26 are
proved. The 35 exercise records distinguish four planar sets in Q 12.3,
both directions of Q 12.8, both cases of Q 12.11 and 12.14, and both
tasks in Q 12.17, 12.25 and 12.26. Selected answers on PDF 306:5–74
cover Q 12.2, 12.4, 12.9, 12.11, 12.12, 12.15, 12.16, 12.18, 12.20,
12.24 and 12.25. PDF 307 has no Chapter 12 continuation.

The supplied proof of `p240_l53` (Example 12.11.4, printed p. 224)
identifies the whole continuous dual at the conjugate exponent, not
just an isometric subspace.

The supplied proof of `example_12_9_4_infimum` (printed p. 218) in
[Exterior](Chapter12/Exterior.lean) bounds every crossing from below
by successive ray crossings and approaches the bound with two segments
and a circular arc. The earlier strict shortening proof deals separately
with nonattainment.

Nine claims are corrected, in OSearcoid-007, OSearcoid-034 to OSearcoid-038 and
OSearcoid-057. They concern the empty space, an infinite distance, a supremum
that is not attained, a subsequence that depends on the tolerance, the direction
of a length bound, the endpoints in Theorem 12.11.1, and three claims in the
answer to Q 12.24. None is a numbered exercise.

## Chapter 13

All eight in-text questions (13.1.8, 13.1.10, 13.1.11, 13.2.5–13.2.7,
13.4.2 and 13.6.5) and Q 13.1–13.12 are proved. The 24 exercise
records separate both parts of Q 13.4–13.6 and 13.12, the three
intervals in Q 13.8 and 13.11, and three comparisons plus two
generalizations in Q 13.9. The latter extend the line and plane
obstructions to all higher dimensions, not arbitrary pairs of
dimensions. PDF 307:3–56 covers Q 13.2, 13.3, 13.4, 13.6, 13.7 and 13.10.

Four claims are corrected: the empty open set (OSearcoid-039), the empty basis
(OSearcoid-002), the infinite sum in Example 13.1.13 (OSearcoid-040) and the
bound by one function in the answer to Q 13.2 (OSearcoid-058). None is an
exercise.

## Appendix A

All eleven sections are inventoried. There are no numbered exercises
or selected answers for this appendix. Both in-text tasks are covered:
`p264_l26` rules out the proposed counterexample under the empty-domain
hypothesis, and `p266_l20` gives the rule for reasoning with a fresh
witness. The induction result starts at an arbitrary integer and uses
the whole preceding interval. The existence discussion includes a
noncomputable example, distinct from the logical witness rule.

No item is open or corrected.

## Appendix B

All 22 sections are inventoried. There is no numbered exercise list.
The four in-text tasks are proved: `p277_l20` (associativity of
difference), `p287_l14` (dependent to countable choice), `p287_l19`
(distinct terms by countable selection) and `p292_l21` (coordinate
copies). The three selection problems introduced on PDF 285 are counted
at the principles and theorem on PDF 286–287, not twice.

Four claims are corrected (OSearcoid-041 to OSearcoid-044): a chained collection
with one member, the cardinality of the continuous functions on the unit
interval, constant polynomials, and all sequences instead of those with finite
support.

Six foundational claims remain open: `p286_l29`, `p286_l34`,
`p287_l04`, `p287_l13`, `p288_l10` and `p293_l43_choice`. The classical
constructions do not prove independence, necessity of choice, or a bound
on its use across the book.

## Final reconciliation

These disjoint counts regroup the same [manifest](coverage/manifest.json)
records. Chapter totals above already include the selected-solution items.

| Scope | Implemented | Referenced | Corrected | Open | Total |
|---|---:|---:|---:|---:|---:|
| In-text question records | 89 | 1 | 2 | 0 | 92 |
| Exercise records | 344 | 0 | 2 | 0 | 346 |
| Independent selected-solution records | 210 | 1 | 17 | 0 | 228 |
| Other records, including distinct repairs | 1775 | 68 | 48 | 11 | 1902 |
| **Book total** | **2418** | **70** | **69** | **11** | **2568** |

There are 42 numbered in-text questions and seven unnumbered tasks.
Subparts and separate formulations account for the larger record count.
The two corrected question statements, 5.4.7 and 10.11.6, need qualifications
for a zero-dimensional space and an empty space respectively.

All 244 numbered exercises have records. The table links the 108 selected
answers to their original exercise numbers: in chapter `c`, suffix `n`
means `exercise_c_n` and its subparts. The chapter notes give details.
PDF ranges include continuations; printed pages are 279–291. References
inside an answer are not additional answers.

| Chapter | Q numbers | Selected answers (suffixes) | PDF |
|---|---|---|---|
| [1](#chapter-1) | 1–24 | 4, 7, 12, 14–17, 19, 20, 22, 24 | 295–296 |
| [2](#chapter-2) | 1–12 | 3, 5, 8–10 | 296–297 |
| [3](#chapter-3) | 1–19 | 1, 4, 8, 9, 11, 15, 19 | 297–298 |
| [4](#chapter-4) | 1–30 | 2, 5–7, 10, 12–15, 19, 22, 23, 25–27 | 298–299 |
| [5](#chapter-5) | 1–17 | 2, 4, 9, 10, 13, 14, 16 | 299–300 |
| [6](#chapter-6) | 1–15 | 1, 4, 6–8, 13, 14 | 300 |
| [7](#chapter-7) | 1–23 | 2, 4, 6, 9, 11, 16, 18, 19, 21–23 | 300–302 |
| [8](#chapter-8) | 1–26 | 1, 3, 5, 8, 9, 12–14, 18, 19, 24 | 302–303 |
| [9](#chapter-9) | 1–14 | 1, 4, 6, 10, 11, 13 | 303–304 |
| [10](#chapter-10) | 1–16 | 3, 5, 7, 8, 10, 14, 16 | 304–305 |
| [11](#chapter-11) | 1–10 | 4, 5, 8, 9 | 305–306 |
| [12](#chapter-12) | 1–26 | 2, 4, 9, 11, 12, 15, 16, 18, 20, 24, 25 | 306 |
| [13](#chapter-13) | 1–12 | 2–4, 6, 7, 10 | 307 |

Two exercise records are corrected. Q 4.24 needs nonempty factors for the
projection implication. Q 8.8 needs closed graphs, as in its printed answer, not
closed ranges. The 17 corrected solution claims are separate from exercise
status. The 11 open records and 69 corrected records are in
[issues](coverage/issues.json) with their obstructions, counterexamples and
corrections.

No mathematical pages remain in this source pass.
