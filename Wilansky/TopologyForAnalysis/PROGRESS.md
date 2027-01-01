# Formalization progress

Albert Wilansky, *Topology for Analysis* (1970). The source pass was
written without running Lean. Wilansky is now part of the
[default build](../../BUILD.md), and CI compiles every module.

Implemented means a declaration with a definition or a complete proof;
referenced means a reused notion. `corrected` counts printed statements
that are wrong, have an entry in [errata.tex](errata.tex) and have a proved
corrected version. They are neither implemented nor open. Counts refer to
source items. [OBJECTION.md](OBJECTION.md) has the reasoning for each
doubtful passage, including six that we had misread and one that waits
for more evidence.

| Scope | Implemented | Referenced | Corrected | Open | Total |
|---|---:|---:|---:|---:|---:|
| 1.1 | 61 | 16 | 1 | 0 | 78 |
| 1.2 | 59 | 4 | 2 | 0 | 65 |
| 1.3 | 3 | 8 | 0 | 0 | 11 |
| Chapter01, PDF 21–28, printed 1–8 | 123 | 28 | 3 | 0 | 154 |
| 2.1 | 45 | 2 | 0 | 0 | 47 |
| 2.2 | 43 | 8 | 0 | 0 | 51 |
| 2.3 | 37 | 0 | 0 | 0 | 37 |
| 2.4 | 6 | 4 | 1 | 0 | 11 |
| 2.5 | 91 | 4 | 1 | 0 | 96 |
| 2.6 | 71 | 0 | 0 | 0 | 71 |
| Chapter02, PDF 29–45, printed 9–25 | 293 | 18 | 2 | 0 | 313 |
| 3.1 | 88 | 9 | 0 | 0 | 97 |
| 3.2 | 73 | 8 | 0 | 0 | 81 |
| 3.3 | 71 | 11 | 2 | 0 | 84 |
| 3.4 | 56 | 2 | 1 | 0 | 59 |
| 3.5 | 33 | 0 | 4 | 0 | 37 |
| Chapter03, PDF 46–65, printed 26–45 | 321 | 30 | 7 | 0 | 358 |
| 4.1 | 125 | 6 | 3 | 0 | 134 |
| 4.2 | 152 | 9 | 3 | 0 | 164 |
| 4.3 | 57 | 0 | 3 | 0 | 60 |
| Chapter04, PDF 66–84, printed 46–64 | 334 | 15 | 9 | 0 | 358 |
| 5.1 | 51 | 0 | 1 | 1 | 53 |
| 5.2 | 130 | 1 | 0 | 0 | 131 |
| 5.3 | 66 | 3 | 1 | 0 | 70 |
| 5.4 | 144 | 1 | 2 | 0 | 147 |
| Chapter05, PDF 85–108, printed 65–88 | 391 | 5 | 4 | 1 | 401 |
| 6.1 (introduction) | 0 | 0 | 0 | 0 | 0 |
| 6.2 | 65 | 0 | 0 | 0 | 65 |
| 6.3 | 26 | 5 | 0 | 0 | 31 |
| 6.4 | 56 | 15 | 3 | 0 | 74 |
| 6.5 | 72 | 14 | 1 | 0 | 87 |
| 6.6 | 31 | 6 | 0 | 0 | 37 |
| 6.7 | 107 | 8 | 0 | 0 | 115 |
| Chapter06, PDF 109–140, printed 89–120 | 357 | 48 | 4 | 0 | 409 |
| 7.1 | 82 | 7 | 1 | 0 | 90 |
| 7.2 | 36 | 6 | 2 | 0 | 44 |
| 7.3 | 52 | 5 | 2 | 0 | 59 |
| 7.4 | 33 | 0 | 0 | 1 | 34 |
| Chapter07, PDF 141–156, printed 121–136 | 203 | 18 | 5 | 1 | 227 |
| 8.1 | 106 | 9 | 4 | 0 | 119 |
| 8.2 | 32 | 0 | 2 | 0 | 34 |
| 8.3 | 88 | 1 | 0 | 0 | 89 |
| 8.4 | 44 | 0 | 1 | 1 | 46 |
| 8.5 | 64 | 4 | 4 | 1 | 73 |
| 8.6 | 100 | 1 | 3 | 1 | 105 |
| Chapter08, PDF 157–186, printed 137–166 | 434 | 15 | 14 | 3 | 466 |
| 9.1 | 91 | 10 | 6 | 0 | 107 |
| 9.2 | 52 | 2 | 1 | 0 | 55 |
| 9.3 | 99 | 11 | 7 | 2 | 119 |
| Chapter09, PDF 187–204, printed 167–184 | 242 | 23 | 14 | 2 | 281 |
| 10.1 | 53 | 4 | 1 | 0 | 58 |
| 10.2 | 107 | 10 | 7 | 0 | 124 |
| 10.3 | 28 | 6 | 0 | 0 | 34 |
| Chapter10, PDF 205–219, printed 185–199 | 188 | 20 | 8 | 0 | 216 |
| 11.1 | 101 | 18 | 1 | 0 | 120 |
| 11.2 | 44 | 8 | 1 | 0 | 53 |
| 11.3 | 100 | 4 | 0 | 0 | 104 |
| 11.4 | 93 | 11 | 0 | 0 | 104 |
| 11.5 | 69 | 6 | 0 | 0 | 75 |
| Chapter11, PDF 220–256, printed 200–236 | 407 | 47 | 2 | 0 | 456 |
| 12.1 | 180 | 23 | 1 | 0 | 204 |
| 12.2 | 116 | 1 | 0 | 0 | 117 |
| 12.3 | 74 | 2 | 4 | 0 | 80 |
| 12.4 | 117 | 15 | 3 | 0 | 135 |
| Chapter12, PDF 257–297, printed 237–277 | 487 | 41 | 8 | 0 | 536 |
| 13.1 | 51 | 1 | 5 | 0 | 57 |
| 13.2 | 56 | 2 | 1 | 1 | 60 |
| 13.3 | 32 | 5 | 1 | 0 | 38 |
| 13.4 | 56 | 7 | 0 | 0 | 63 |
| Chapter13, PDF 298–318, printed 278–298 | 195 | 15 | 7 | 1 | 218 |
| 14.1 | 61 | 9 | 2 | 0 | 72 |
| 14.2 | 30 | 1 | 0 | 0 | 31 |
| 14.3 | 91 | 27 | 3 | 4 | 125 |
| 14.4 | 42 | 6 | 0 | 1 | 49 |
| 14.5 | 49 | 0 | 1 | 0 | 50 |
| 14.6 | 21 | 0 | 0 | 0 | 21 |
| 14.7 | 13 | 21 | 1 | 1 | 36 |
| Chapter14, PDF 319–348, printed 299–328 | 307 | 64 | 7 | 6 | 384 |
| Tables 1–11, PDF 353–361 | 173 | 5 | 11 | 6 | 195 |
| Tables 12–21, PDF 362–369 | 151 | 9 | 6 | 5 | 171 |
| Tables 22–30, PDF 370–378 | 144 | 12 | 7 | 4 | 167 |
| Tables 31–42, PDF 379–385 | 140 | 12 | 3 | 5 | 160 |
| Notes 1–43, PDF 386–388 | 52 | 1 | 3 | 3 | 59 |
| Appendix, PDF 349–388, printed 329–368 | 660 | 39 | 30 | 23 | 752 |
| Cumulative | 4942 | 426 | 124 | 37 | 5529 |

## Chapter 1

Inspected the eight rendered pages and used their text-layer line
numbers for locators. The inventory includes all 27 numbered problems:
§1.1 numbers 1–11 and §1.2 numbers 1–3, 101–104 and 201–209, including
subparts and mathematical hints. Section 1.3 has no problem list.

Three printed statements are counted as corrected.
[errata.tex](errata.tex) gives the error and the fix for each entry:

- §1.1, Wilansky-001, images of an empty intersection:
  `problem_1_1_2_c`.
- §1.2, Wilansky-002, supremum of the empty set: `p025_l09`.
- §1.2, Wilansky-003, sets with one element: `problem_1_2_204`.

No records remain open.

## Chapter 2

Inspected the 17 rendered pages. Locators use text-layer lines, including
the extracted body rather than detached problem labels on multi-column
pages. The 24 modules include the counts on four to seven points. The
inventory covers 98 numbered problems (46 ordinary, 39 in the 100 series
and 13 in the 200 series), with 152 records of kind `problem`,
all implemented. Definitions, hints, refutations and repairs are separate.

| Section | Ordinary | Supplementary |
|---|---|---|
| 2.1 | 1–6 | 101–104, 201–202 |
| 2.2 | 1–10 | 101–104 |
| 2.3 | 1–6 | 101–109, 201–202 |
| 2.4 | — | — |
| 2.5 | 1–17 | 101–110, 201–205 |
| 2.6 | 1–7 | 101–112, 201–204 |

The proof of the note to §2.1 Problem 201 (printed p. 12,
PDF 32:25–26) counts 355 labeled topologies by splitting opens at a
fixed point (`p032_l25_four`). The [full build](https://github.com/wsollers/formalized-mathematics/actions/runs/52349650317)
verified the original proof. The same bijection now preserves a predicate
on the reunited family for the counts in Chapters 4 and 5.

The counts 6942 and 209527 on five and six points in the same note
(`p032_l25_five`, `p032_l25_six`) use the bijection between finite
topologies and [preorders](Chapter02/PreorderCounts.lean). A preorder is
[counted](Chapter02/FinitePreorders.lean) from its restriction to all
but two points, where each new point is a pair of a lower and an upper
set. The count 9535241 on seven points (`p032_l25_seven`) groups the
five-point restrictions by [isomorphism type](Chapter02/PreorderTypes.lean).
Its [table](Chapter02/SevenPoints.lean) has 139 types, and is complete
because their distinct relabelings number 6942.

Two printed statements are counted as corrected.
[errata.tex](errata.tex) gives the error and the fix for each entry:

- §2.4, Wilansky-005, natural metric of the integers: `p038_l14`.
- §2.5, Wilansky-006, distance to the empty set: `example_2_5_1`.

No records remain open.

## Chapter 3

Inspected all 20 rendered pages. The chapter has 22 modules.
The inventory includes 114 numbered problems:
41 ordinary, 50 in the 100 series and 23 in the 200 series. Subparts
give 158 implemented and six corrected records of kind `problem`; separate
records cover definitions, hints, counterexamples and corrections.

| Section | Ordinary | Supplementary |
|---|---|---|
| 3.1 | 1–12 | 101–110, 201–208 |
| 3.2 | 1–16 | 101–111, 201–203 |
| 3.3 | 1–11 | 101–112, 201–205 |
| 3.4 | 1–2 | 101–109, 201–204 |
| 3.5 | — | 101–108, 201–203 |

PDF 46–64 use extraction-order line numbers, following problem bodies
rather than displaced labels. PDF 65 has no usable text layer for most
of the mathematics. All four entries there use visual rows: the running
heading and folio share row 1; count nonempty text rows, not rules.
Problem 108 occupies rows 2–4, 201 rows 5–8, 202 rows 9–11, and 203
rows 12–13.

Seven printed statements are counted as corrected.
[errata.tex](errata.tex) gives the error and the fix for each entry:

- §3.3, Wilansky-009, indiscrete order on one point: `problem_3_3_3_b`.
- §3.3, Wilansky-010, adjacent words in alphabetical order:
  `problem_3_3_107`.
- §3.4, Wilansky-011, upper bound in the index set of a filterbase:
  `p061_l43`.
- §3.5, Wilansky-012, topology with added singletons:
  `problem_3_5_103_d`, `problem_3_5_103_e`, `problem_3_5_103_f`.
- §3.5, Wilansky-013, setting the radius equal to one:
  `problem_3_5_203_b`.

No records remain open.

## Chapter 4

Inspected the 19 rendered pages. All locators use extraction-order lines,
following the problem text rather than detached numbers. The chapter
has 26 modules. The inventory covers 119
numbered problems: 53 ordinary, 50 in the 100 series and 16 in the 200
series. There are 169 implemented and six corrected records
of kind `problem`; mathematical hints, corrections and counterexamples have
separate entries.

| Section | Ordinary | Supplementary |
|---|---|---|
| 4.1 | 1–13 | 101–124, 201–205 |
| 4.2 | 1–33 | 101–117, 201–208 |
| 4.3 | 1–7 | 101–109, 201–203 |

For §4.1 Problem 106 (printed p. 50, PDF 70:48), the proof
filters the compatible pairs by the T0 test, giving 219 labeled
four-point topologies (`p070_l48_four`). The counts 4231 and 130023 on
five and six points (`p070_l49_five`, `p070_l49_six`) are the counts of
partial orders from Chapter 2. So is 6129859 on seven points
(`p070_l49_seven`), from 63 isomorphism types on five points.

Nine printed statements are counted as corrected.
[errata.tex](errata.tex) gives the error and the fix for each entry:

- §4.1, Wilansky-014, test for the T0 axiom: `problem_4_1_1`.
- §4.1, Wilansky-015, nonregular topology on one point:
  `problem_4_1_8_c`.
- §4.1, Wilansky-016, normal spaces from clopen pieces:
  `problem_4_1_123`.
- §4.2, Wilansky-017, supremum of an empty family of functions:
  `problem_4_2_202`.
- §4.2, Wilansky-018, extending from a dense subspace:
  `problem_4_2_203`.
- §4.2, Wilansky-019, spaces with all permutations continuous:
  `problem_4_2_206_e`.
- §4.3, Wilansky-020, separating an empty set by distances: `p082_l20`.
- §4.3, Wilansky-021, values interchanged in a hint:
  `problem_4_3_6_hint`.
- §4.3, Wilansky-022, target of a map in a hint: `problem_4_3_104_hint`.

No records remain open.

## Chapter 5

Inspected the 24 rendered pages. Locators use extraction-order lines,
following the mathematical bodies where problem numbers are detached.
The chapter now has 28 modules. The inventory
covers 112 numbered problems: 39 ordinary, 46 in the 100 series and 27
in the 200 series. The 183 records of kind `problem` comprise 180
implemented and three corrected items. Definitions, notes, hints, counterexamples
and corrections are counted separately.

| Section | Ordinary | Supplementary |
|---|---|---|
| 5.1 | 1–5 | 101–107, 201–209 |
| 5.2 | 1–9 | 101–115, 201–207 |
| 5.3 | 1–9 | 101–107, 201–203 |
| 5.4 | 1–16 | 101–117, 201–208 |

For §5.2 Problem 205 (printed p. 75, PDF 95:28), the proofs
exclude nontrivial clopen sets after reuniting the two halves. This gives
233 connected topologies (`p095_l28_four`), of which 146 are T0
(`p095_l28_four_tzero`).

The [two-ended example](Chapter05/MinimalHausdorff.lean)
in §5.4 (`p104_l28`, also Table 3) separates the two arms of each
late row. In any coarser Hausdorff topology, separation from the ends
and compactness of finitely many early rows recover all the original
neighborhoods. No finite subcover can cover all the row limits in the
exhibited cover.

Four printed statements are counted as corrected.
[errata.tex](errata.tex) gives the error and the fix for each entry:

- §5.1, Wilansky-023, maps from a cofinite space: `problem_5_1_208`.
- §5.3, Wilansky-024, cardinal arithmetic in the separability test:
  `example_5_3_3`.
- §5.4, Wilansky-025, minimum on an empty compact set:
  `problem_5_4_107`.
- §5.4, Wilansky-026, weight of a single point: `problem_5_4_208_b`.

One record remains open:

- §5.1 `p086_l15` (printed p. 66): no knot obstruction to ambient
  isotopy is formalized.

## Chapter 6

Inspected all 32 rendered pages, using extraction-order line numbers
for the mathematical bodies, including continuations across pages.
The chapter has 33 modules. The inventory
covers 157 numbered problems: 44 ordinary, 68 in the 100 series and 45
in the 200 series. Of 226 records of kind `problem`, 207 are implemented,
17 referenced and two corrected. Definitions, hints, counterexamples and
corrections are separate. Section 6.1 has no problem list.

| Section | Ordinary | Supplementary |
|---|---|---|
| 6.2 | 1–7 | 101–114, 201–205 |
| 6.3 | 1–6 | 101–103, 201–202 |
| 6.4 | 1–6 | 101–112, 201–206 |
| 6.5 | 1–11 | 101–115, 201–213 |
| 6.6 | 1–4 | 101, 201–208 |
| 6.7 | 1–10 | 101–123, 201–211 |

The [Hilbert cube proof](Chapter06/HilbertCube.lean) settles
§6.4 Problem 204 (`problem_6_4_204`). A homeomorphism of the square acts
on neighboring coordinates in turn and pushes a boundary point to the
interior.

Four printed statements are counted as corrected.
[errata.tex](errata.tex) gives the error and the fix for each entry:

- §6.4, Wilansky-027, coordinates that determine an open set:
  `p119_l37`.
- §6.4, Wilansky-028, convergence of decimal digits: `p121_l30`.
- §6.4, Wilansky-029, perfect nowhere dense sets: `problem_6_4_202`.
- §6.5, Wilansky-030, closed maps that are not onto:
  `problem_6_5_212_b`.

No records remain open.

The back-and-forth proof for §6.6 Problem 206 covers nonempty countable
metric spaces.

## Chapter 7

Inspected the 16 rendered pages. Locators use extraction-order lines,
following the mathematical bodies rather than detached problem numbers.
The chapter now has 25 modules. All 104
numbered problems are inventoried: 25 ordinary, 42 in the 100 series
and 37 in the 200 series. The 124 records of kind `problem` comprise
116 implemented, four referenced and four corrected. Definitions, hints,
claims, refutations and repairs are separate.

| Section | Ordinary | Supplementary |
|---|---|---|
| 7.1 | 1–13 | 101–120, 201–209 |
| 7.2 | 1–6 | 101–109, 201–207 |
| 7.3 | 1–4 | 101–103, 201–218 |
| 7.4 | 1–2 | 101–110, 201–203 |

The [power construction](Chapter07/PowerThresholds.lean)
proves the two-factor failure (`p154_l12`) and addresses both thresholds
in the Frolík remark (`p155_l09`, `p155_l09_infinite`). Wilansky cites
the result without a proof. The [joint limit argument](Chapter07/JointLimits.lean)
uses later results from Chapters 8, 10 and 14 to choose simultaneous
limits in βℕ. Below the threshold a tag is always unused. At the
threshold, nonempty open cylinders form a locally finite sequence.

Five printed statements are counted as corrected.
[errata.tex](errata.tex) gives the error and the fix for each entry:

- §7.1, Wilansky-031, sequential compactness of infinite subsets:
  `problem_7_1_12`.
- §7.2, Wilansky-032, closest point of a compact set: `problem_7_2_6`.
- §7.2, Wilansky-033, continuous convergence from uniform convergence:
  `problem_7_2_202_b`.
- §7.3, Wilansky-034, finiteness as a property of finite character:
  `problem_7_3_103_c`.
- §7.3, Wilansky-035, a set that is not measurable:
  `problem_7_3_205_measure`.

One record remains open:

- §7.4 `p155_l40` (printed p. 135): the ultrafilter lemma is weaker than
  full choice over ZF. Lean has choice, so an equivalence over ZF cannot
  be stated this way.

## Chapter 8

The 30 pages use extraction-order locators, including continuations where
the scan groups labels separately from their questions. The 51 modules
include the [Bohr model](Chapter08/Bohr.lean). All 178 numbered problems
are inventoried: 45 ordinary, 109 in the 100 series and 24 in the 200
series. Of 259 records of kind `problem`, 239 are implemented, eight
referenced, eleven corrected and one open. Notes, definitions, refutations and repairs
are recorded separately.

| Section | Ordinary | Supplementary |
|---|---|---|
| 8.1 | 1–10 | 101–132, 201–209 |
| 8.2 | 1–5 | 101–106, 201 |
| 8.3 | 1–5 | 101–125, 201–209 |
| 8.4 | 1–4 | 101–108 |
| 8.5 | 1–13 | 101–116, 201–203 |
| 8.6 | 1–8 | 101–122, 201–202 |

The [ternary winding construction](Chapter08/BetaWindings.lean)
for §8.3 (`p169_l04`, printed p. 149) uses the same tail cluster in
βℕ for all real parameters. A short arc has a nonmeasurable preimage
by the Steinhaus difference theorem.

14 printed statements are counted as corrected.
[errata.tex](errata.tex) gives the error and the fix for each entry:

- §8.1, Wilansky-037, two compactifications with one added point:
  `problem_8_1_107_cofinite`.
- §8.1, §8.4, Wilansky-038, topology of the no-point compactification:
  `problem_8_1_121`, `p172_l16`.
- §8.1, Wilansky-039, connected one-point compactifications:
  `problem_8_1_127`.
- §8.1, Wilansky-040, sequences that escape to infinity:
  `problem_8_1_130`.
- §8.2, Wilansky-041, evaluation map into a square:
  `problem_8_2_101_square`.
- §8.2, Wilansky-042, image of the evaluation map:
  `problem_8_2_101_simple`.
- §8.5, Wilansky-043, normal spaces in which points need not be closed:
  `problem_8_5_103`.
- §8.5, Wilansky-045, absolute retract with one point:
  `problem_8_5_116`.
- §8.5, Wilansky-046, absolute retracts that are not T1:
  `problem_8_5_201`.
- §8.5, Wilansky-024, cardinal arithmetic in the separability test:
  `problem_8_5_203`.
- §8.6, Wilansky-047, empty zero-sets outside the space:
  `p181_l28_literal`, `problem_8_6_121_literal`.
- §8.6, Wilansky-048, empty intersection of realcompact subspaces:
  `problem_8_6_109`.

Three records remain open:

- §8.4 `p172_l18` (printed p. 152): the sequence argument is proved for
  the real line (`p172_l18_real`), not for general groups.
- §8.5 `p178_l66` (printed p. 158): a singleton factor refutes it
  (Wilansky-044); the Glicksberg criterion for infinite factors is not
  proved.
- §8.6 `problem_8_6_201_onto` (printed p. 166): the extension is unique
  with dense range, and onto if either factor is realcompact. The
  general case is unresolved.

## Chapter 9

The 18 rendered pages cover completeness, completions and Baire
category. The inventory uses text-layer lines, checking the detached
labels and page continuations against the renders. All 97 numbered
problems are represented, including their subparts and supplementary
series. Of 156 records of kind `problem`, 131 are implemented, 11
referenced, 12 corrected and two open.

| Section | Ordinary | Supplementary |
|---|---|---|
| 9.1 | 1–11 | 101–120, 201–209 |
| 9.2 | 1–2 | 101–106, 201–204 |
| 9.3 | 1–14 | 101–124, 201–207 |

Fourteen printed statements are counted as corrected. [errata.tex](errata.tex)
gives the error and the fix for each entry:

- §9.1, Wilansky-049, diameter of an interval:
  `example_9_1_1_diameter_literal`.
- §9.1, Wilansky-050, first member of an image filterbase:
  `example_9_1_1_image_literal`.
- §9.1, Wilansky-051, closed and bounded sets in a complete space:
  `problem_9_1_103_note`.
- §9.1, Wilansky-052, Busemann's theorem:
  `problem_9_1_103_busemann_literal`.
- §9.1, Wilansky-053, fixed points in semimetric spaces:
  `problem_9_1_112`.
- §9.1, Wilansky-054, complete and Čech-complete metric spaces:
  `problem_9_1_208_reverse`.
- §9.2, Wilansky-056, open image in a completion: `problem_9_2_102`.
- §9.3, Wilansky-057, open sets that are dense from some index on:
  `problem_9_3_5`.
- §9.3, Wilansky-058, countable connected spaces: `problem_9_3_104`.
- §9.3, Wilansky-059, regular spaces in which points need not be closed:
  `problem_9_3_105`.
- §9.3, Wilansky-060, empty perfect set: `problem_9_3_111`.
- §9.3, Wilansky-061, a residual set in the cube: `problem_9_3_119`.
- §9.3, Wilansky-062, multiples that miss an open set:
  `problem_9_3_202`.
- §9.3, Wilansky-064, category in a larger topology:
  `problem_9_3_204_g`.

Two records remain open:

- §9.3 `problem_9_3_203` (printed p. 183): empty cells can leave a
  circle, which is homogeneous (Wilansky-063).
- §9.3 `problem_9_3_203_positive` (printed p. 183): for positive radii
  the two kinds of points in the hint exist, but their distinction uses
  the embedding in the plane. Nonhomogeneity is not proved.

## Chapter 10

The 15 rendered pages cover separable metrization, local finiteness
and the Nagata–Smirnov criterion. The 216 records include all 69
numbered problems (17 ordinary, 52 supplementary) with subparts,
including the continuations of §10.2 Problems 112 and 125. Of 99
records of kind `problem`, 88 are implemented, six referenced and five
corrected.

| Section | Ordinary | Supplementary |
|---|---|---|
| 10.1 | 1–2 | 101–116, 201–203 |
| 10.2 | 1–11 | 101–125, 201–205 |
| 10.3 | 1–4 | 101, 201–202 |

Eight printed statements are counted as corrected.
[errata.tex](errata.tex) gives the error and the fix for each entry:

- §10.1, Wilansky-065, metrizable one-point compactification:
  `problem_10_1_203`.
- §10.2, Wilansky-066, families of single points: `p210_l27_b`.
- §10.2, Wilansky-043, normal spaces in which points need not be closed:
  `p212_l33`.
- §10.2, Wilansky-067, where a family of intervals is not locally
  finite: `example_10_2_5_zero`.
- §10.2, Wilansky-068, comparing topologies on closed pieces:
  `problem_10_2_9`.
- §10.2, Wilansky-069, regular closed subsets of pseudocompact spaces:
  `problem_10_2_108`.
- §10.2, Wilansky-070, order of the neighborhoods of a point:
  `problem_10_2_119`.
- §10.2, Wilansky-071, bases from refinements: `problem_10_2_121`.

No records remain open.

## Chapter 11

The 37 rendered pages cover uniformities, uniform continuity, Cauchy
filters and nets, uniformization, metrization and completion. Locators
follow the numbered text layer, using the mathematical body when labels
are detached. The chapter has 29 modules.

All 163 numbered problems are inventoried: 65 ordinary, 78 in the 100
series and 20 in the 200 series. The 233 problem records (222 implemented,
11 referenced) count parts separately. Definitions, hints and notes with
independent content have additional records.

| Section | Ordinary | Supplementary |
|---|---|---|
| 11.1 | 1–17 | 101–119, 201–204 |
| 11.2 | 1–10 | 101–112, 201–203 |
| 11.3 | 1–22 | 101–110, 201–208 |
| 11.4 | 1–13 | 101–125, 201–202 |
| 11.5 | 1–3 | 101–112, 201–203 |

Two printed statements are counted as corrected.
[errata.tex](errata.tex) gives the error and the fix for each entry:

- §11.1, Wilansky-072, endpoint of a deleted segment:
  `example_11_1_3_expansion`.
- §11.2, Wilansky-073, a power with a negative base:
  `problem_11_2_10_hint`.

No records remain open.

## Chapter 12

The 41 rendered pages cover group topologies, uniform structures and
completions, quotient homomorphisms and real topological vector spaces.
The chapter has 49 modules. Locators use the numbered text layer, following the
mathematical body when the problem numbers are detached.

All 177 numbered problems are inventoried: 59 ordinary, 90 in the 100
series and 28 in the 200 series. The 256 problem records include subparts
(247 implemented, 2 referenced, 7 corrected). Independent notes, corrections
and counterexamples have separate records.

| Section | Ordinary | Supplementary |
|---|---|---|
| 12.1 | 1–23 | 101–124, 201–208 |
| 12.2 | 1–7 | 101–131, 201–210 |
| 12.3 | 1–13 | 101–109, 201–205 |
| 12.4 | 1–16 | 101–126, 201–205 |

Eight printed statements are counted as corrected.
[errata.tex](errata.tex) gives the error and the fix for each entry:

- §12.1, Wilansky-074, absolute value of a left-invariant semimetric:
  `p264_l16`.
- §12.3, Wilansky-075, logarithm as an absolute value: `problem_12_3_8`.
- §12.3, Wilansky-076, topological groups that are not Hausdorff:
  `problem_12_3_108`.
- §12.3, Wilansky-077, meet of two group topologies:
  `problem_12_3_201_general`, `problem_12_3_202_general`.
- §12.4, Wilansky-078, maximal subspaces:
  `problem_12_4_111_every_unrestricted`,
  `problem_12_4_111_kernel_unrestricted`.
- §12.4, Wilansky-079, limit of a matrix transform: `problem_12_4_120`.

No records remain open.

## Chapter 13

Inspected the 21 rendered pages on function spaces. The chapter has
21 modules. Locators use the numbered text
layer, following the mathematical body when the number column is detached.
The inventory includes all 71 numbered problems: 21 ordinary, 44 in the
100 series and 6 in the 200 series. The 84 records of kind `problem`
include subparts (74 implemented, 4 referenced, 5 corrected, 1 open). Definitions,
supporting claims, counterexamples and repairs are counted separately.

| Section | Ordinary | Supplementary |
|---|---|---|
| 13.1 | 1–6 | 101–112 |
| 13.2 | 1–7 | 101–113, 201–202 |
| 13.3 | 1–5 | 101–103, 201–202 |
| 13.4 | 1–3 | 101–116, 201–202 |

Seven printed statements are counted as corrected.
[errata.tex](errata.tex) gives the error and the fix for each entry:

- §13.1, Wilansky-080, an open set in the proof of joint continuity:
  `p300_l15`.
- §13.1, Wilansky-081, compact neighborhoods that are not small:
  `problem_13_1_2`.
- §13.1, Wilansky-082, dense set of constant functions:
  `problem_13_1_102`.
- §13.1, Wilansky-083, joint continuity for discontinuous functions:
  `problem_13_1_110`, `problem_13_1_111`.
- §13.2, Wilansky-084, hemicompact spaces without separation:
  `lemma_13_2_1`.
- §13.3, Wilansky-086, compact sets and equicontinuity:
  `problem_13_3_5`.

One record remains open:

- §13.2 `problem_13_2_2_a` (printed p. 286): with the whole ray as the
  only test, the zero function is in every window about the inclusion
  (Wilansky-085). There is no sensible corrected version yet.

See [the inventory](coverage/manifest.json) and [issues and exclusions](coverage/issues.json).

## Chapter 14

The chapter has 32 modules. All seven
sections are inventoried. The last mathematical note is on PDF 345;
346–348 are blank. Locators use the numbered text layer and follow
problem bodies rather than detached number columns. The 112 numbered
problems comprise 39 ordinary, 59 in the 100 series and 14 in the 200
series. With subparts there are 161 records of kind `problem` (149
implemented, 3 referenced, 6 corrected, 3 open). Definitions, hints, repairs and
counterexamples have their own records.

| Section | Ordinary | Supplementary |
|---|---|---|
| 14.1 | 1–4 | 101–115, 201–204 |
| 14.2 | 1–4 | 101–106, 201–202 |
| 14.3 | 1–12 | 101–121, 201–204 |
| 14.4 | 1–3 | 101–108, 201 |
| 14.5 | 1–11 | 101–107, 201–202 |
| 14.6 | 1–5 | 101–102, 201 |
| 14.7 | None | None |

The [group uniformity argument](Chapter14/GroupTests.lean)
for 14.4.105 (`p339_l14`) uses bounded peaks on a discrete family of
open sets. Outside the pseudocompact case, a single translation bound
controls a countable intersection of neighborhoods. Applying this to
truncations removes the boundedness restriction.

The [weak Banach example](Chapter14/WeakPowers.lean) in
§14.7 (`p343_l42`, printed p. 323) separates unit masses from two-point
averages by closed sets, but not by disjoint open neighborhoods. This
also supplies the indexed Table 38 example.

Seven printed statements are counted as corrected.
[errata.tex](errata.tex) gives the error and the fix for each entry:

- §14.1, Wilansky-087, finite products of discrete spaces:
  `problem_14_1_105`.
- §14.1, Wilansky-059, regular spaces in which points need not be
  closed: `problem_14_1_108_regular`.
- §14.3, Wilansky-088, the empty set in the category of sets:
  `problem_14_3_1_c`, `problem_14_3_1_e`.
- §14.3, Wilansky-089, a category with two objects: `problem_14_3_4`.
- §14.5, Wilansky-092, isolated points of an ordinal space:
  `problem_14_5_103`.
- §14.7, Wilansky-043, normal spaces in which points need not be closed:
  `example_14_7_3_normal`.

Six records remain open:

- §14.3 `p332_l11` (printed p. 312): Kelley's representation of Banach
  spaces with the isometric extension property is not formalized.
- §14.3 `problem_14_3_102` (printed p. 314): continuous permutations
  test only maps that are onto (Wilansky-090).
- §14.3 `problem_14_3_201_c` (printed p. 315): an injective operator
  need not have an adjoint with dense range (Wilansky-091).
- §14.3 `problem_14_3_202` (printed p. 315): halving the reals is monic
  and epic but has no inverse of norm at most one (Wilansky-091).
- §14.4 `p338_l29` (printed p. 318): Corson's example needs a complete
  diagonal uniformity without paracompactness.
- §14.7 `p345_l10` (printed p. 325): the consistency note about products
  with an interval needs a witness or a relative-consistency argument.

See the [inventory](coverage/manifest.json) and
[issues and exclusions](coverage/issues.json).

## Appendix

Four proofs concern Tables 1, 2 and 4.
The [Baire product argument](Appendix/BaireSections.lean) (`p353_l42`)
uses a countable family of section tests, then reduces arbitrary products
to countably many coordinates. The [barrelled normed example](Appendix/BarrelledRows.lean)
(`p354_l29`) is covered by countably many nowhere dense coordinate
hyperplanes. Restricting a seminorm to a well-chosen complete subspace
controls all its coordinate values.

For Table 4 and Note 3 (`p356_l52`, `p356_l62`), the [weak-star example](Appendix/WeakStarCompletion.lean)
identifies the dual of the null sequences with ℓ¹. Closed bounded sets
are compact, but interpolating an algebraic form on finite spans gives
a Cauchy net without a limit in the continuous dual.

The [product refinements](Appendix/ProductRefinements.lean)
for Tables 23 and 38 (`p371_l39`, `p383_l22`) use finite covers of
compact patches. Closed layers give a locally finite refinement in
Table 23. In Table 38 the layers need not be closed: a metric basis
gives countable separating covers instead. The [convex closure argument](Appendix/CompactFactors.lean)
for Tables 3 and 39 (`p354_l63`, `p384_l08`) uses completeness only
on closed bounded sets. For Table 30 (`p378_l82`), the [cofinite example](Appendix/NormalityTests.lean)
has only constant real functions, even though its topology is not
pseudometrizable.

Table 22 (printed p. 350): the new cofinite counterexample to `p370_l89`
uses the whole space as a compact test. The printed implication is
counted as corrected (Wilansky-103): it holds for Hausdorff spaces. The [proof](Appendix/NormalityTests.lean) of `p370_l29`
applies Theorem 5.3.5 to the function space itself. Both the weak and
norm topologies give regular spaces, so each is normal if Lindelöf.
The proof of `p370_l74` in the same module uses real characters
of the free topological group to keep the ambient closures of disjoint
closed sets of generators apart. It needs no closed-point assumption.

The Table 23 [closed-image proof](Appendix/ClosedImages.lean)
(`p371_l10`, printed p. 351) uses the closed-subunion argument, not
compactness of the fibers. A least-index argument supplies the open
layers, and two successive shrinkings give local finiteness.

Three further proofs concern Tables 18, 21 and 25. In Table 18 (`p366_l44`, p. 346),
[weak paracompactness implies Lindelöfness](Appendix/WeakCovers.lean)
via the countable chain condition and separability of metric images.
Table 21 (`p369_l14`, p. 349) uses a [countable strong bidual
base](Appendix/BidualBase.lean). In Table 25 (`p373_l36`, p. 353),
[Weston maximality and absence of isolated points](Appendix/WestonCompact.lean)
rule out infinite compact subsets by Problem 2.5.202.

The Appendix has 104 modules. The introduction, rotated
abbreviation key, 42 tables and 43 notes have been inventoried. There is
no new numbered exercise or supplementary problem list. The numbers
beside many entries point back to earlier problems, not new exercises.

Of 1,361 table assertions, 720 are index entries linked to earlier or
parallel results in [the exclusions](coverage/issues.json). These do
not add to the totals. Three of those links point to claims that remain
open and seven to corrected claims. Distinct consequences that still
require a missing construction have their own open entries.
The remaining 641 table assertions and 53 independent note items,
plus 30 separate counterexamples and 28 corrections, give 752 records.
Introductory illustrations reuse the corresponding entries.

[Separability](Appendix/Separability.lean) supplies two qualifications.
Table 22 (`p370_l82`, printed p. 350) follows from the
power-set gap at ℵ₀ and ℵ₁. For Table 32 (`p380_l21`, printed p. 360),
Problem 8.3.3 rules out ordinary separability as sufficient, whereas
countably many continuous real functions separating points suffice.
The first is counted as corrected (Wilansky-024). The second stays open:
two searches did not find what "weak" means there (Wilansky-109).

For Table 4 (`p356_l64`), the [normed-space example](Appendix/WeakEvaluations.lean)
uses Problem 12.4.203 to find a nonmeagre hyperplane of the bounded
real sequences. A complete hyperplane would be closed and nowhere dense.

The [ordinal extension](Appendix/SeparableOrdinalExtension.lean)
is a separable normal Hausdorff space that is neither Lindelöf nor
paracompact (Tables 18 and 23, `p366_l89`, `p371_l74`). Its countable
dense subspace also settles the closure question (`p366_l24`). In
[Note 16](Appendix/MetricCovers.lean), a continuous separator on the
product gives a locally finite refinement on the dense factor
(`p371_l18`), in particular for its Stone–Čech compactification.

The two Table 38 arguments use different separation tests.
A [closed projection](Appendix/CompactFactors.lean) makes fibre
separations persist over a neighborhood (`p383_l24`). In a
[subspace of βℕ](Appendix/Separability.lean), a closed discrete set
of continuum size prevents normality even though every subspace is
extremally disconnected (`p383_l64`).

The [Table 24 product examples](Appendix/ProductFailures.lean)
use the §7.4 construction at thresholds two, three and ℵ₀ (`p372_l73`,
`p372_l88`, `p372_l93`). All factors can be equal. The smaller powers
are countably compact, while each failing product has a continuous
real function unbounded above.

The [metric convexity argument](Appendix/ConvexMetrics.lean)
for Table 3 (`p355_l83`) constructs intermediate distances before
extending the radii of compact balls. In Table 19, [clipped distance
profiles](Appendix/LocalMetrics.lean) put a countable family of escaping
sequences in one compact slice (`p367_l33`). In Table 24 the
[small-remainder test](Appendix/BetaCompactness.lean) uses interpolation
on a closed sequence in the range of an unbounded function (`p373_l09`).

In Table 16, [Baire space times a fan](Appendix/FanProduct.lean)
fails the compact test (`p365_l44`). For [Note 41](Appendix/HereditaryK.lean),
disjoint open traces give a convergent sequence from a compact witness
(`p388_l05_a`). In Table 42, [localization at a minimal prime](Appendix/MinimalPrimes.lean)
gives a clopen basis (`p385_l63`).

Three Table 31 examples separate separability from that of
the [Stone–Čech compactification of a group](Appendix/SparseGroups.lean)
(`p379_l08`), from σ-compactness in the [weak topology of a reflexive
space](Appendix/WeakSeparability.lean) (`p379_l73`, Note 22), and from
separability of the weak-star dual (`p379_l90`).

Six proofs address Tables 18, 19 and 24.
The [cylinder subbase](Appendix/CompactFactors.lean) gives countable
reduction without Lindelöfness (`p366_l99`). [Collapsing the naturals](Appendix/Images.lean)
gives a closed image of the line with no compact neighborhood at the
collapsed point (`p367_l52`). [Compactification comparisons](Appendix/BetaCompactness.lean)
transfer a finite remainder to a coarser topology (`p367_l50`) and
use interpolation on an open set to test its closure (`p372_l55`).
The dense remainder augmentation holds for locally compact spaces
(`p372_l58`) but fails for the rationals (`p372_l85`).

Six Stone–Čech arguments are implemented.
[Table 20](Appendix/BetaConnectedness.lean) supplies proofs by finite
component covers (`p368_l07`), connected open traces (`p368_l24`) and
reciprocal sine oscillation (`p368_l38`, `p368_l43`). The dense-subspace
claim in Note 13 (`p386_l37`) uses a quotient map. The pointwise claim
(`p386_l36`) remains open in the direction from β to the source.
[Note 32](Appendix/MapSubspaces.lean) follows the book's extension
argument for the punctured remainder (`p387_l55`), not the further
compactness inference under CH (`p387_l54`).

Five covering arguments are implemented.
[Compact-open tests](Appendix/CompactFactors.lean) give Lindelöfness
and paracompactness in Tables 18 and 23 (`p366_l64`, `p371_l55`).
[Metric quotients](Appendix/MetricCovers.lean) reduce a single cover
to a metrizable image (`p366_l46`) and give locally finite open covers
with compact closures (`p371_l49`). The [connected-chart argument](Appendix/ConnectedCharts.lean)
from `p379_l41` then gives σ-compactness in Table 28 (`p376_l58`).
The even-cover test (`p371_l62`) is counted as corrected. The
excluded-point pair refutes it; the compatible-uniformity correction
combines two Chapter 14 results (Wilansky-105).

Eight further counterexamples are implemented.
The [branch topology](Appendix/BranchSpaces.lean) gives two distinct
[almost-disjoint examples](Appendix/AlmostDisjoint.lean). The maximal
family is first countable and pseudocompact but not countably compact
(Table 7, `p359_l81`). Its tips form a nonpseudocompact zero set
(Table 24, `p372_l97`), and the tips and nodes are discrete realcompact
pieces with nonrealcompact union (Table 26, `p374_l80`). Before maximal
extension, the binary tree gives a nonnormal hereditarily realcompact
space with a countable closed paracompact cover and all closed sets Gδ
(Table 38, `p383_l53`, `p383_l57`, `p383_l79`).

For Table 7, `p359_l96` [pairs the two existing plank results](Appendix/OrdinalExamples.lean)
on uniqueness of the compatible uniformity and failure of countable
compactness. The [modified plank](Appendix/CountabilityTransfers.lean)
in Table 24 (`p372_l70`) instead has a closed C*-embedded copy of the
naturals in a pseudocompact space.

Table 26 (printed p. 354, PDF 374) also has twelve proofs.
[Realcompact subspaces](Appendix/RealcompactSets.lean) treats Baire
and cozero sets (`p374_l11`, `p374_l61`), inverse images (`p374_l66`),
countable closed covers in normal spaces (`p374_l64`), adjoining a
compact part (`p374_l42`) and refining a hereditarily realcompact
topology (`p374_l49`). [Cover labels](Appendix/RealcompactCovers.lean)
give the nonmeasurable-cardinality tests for paracompact, discrete,
metrizable and complete Hausdorff uniform spaces (`p374_l39`, `p374_l21`,
`p374_l35`, `p374_l52`). [Ordinal witnesses](Appendix/RealcompactOrdinals.lean)
give a normal quotient (`p374_l78`) and a strict simple extension
(`p374_l89`) that lose realcompactness.

Four further proofs concern Tables 16, 19 and 26. For Table 16
(`p365_l55`), [compact traces](Appendix/RealcompactTraces.lean)
detect a failure of the k-space test for the realcompactification of a
discrete space of measurable size. A different [deleted grid](Appendix/DeletedGrid.lean)
works in nonmeasurable size with a locally compact domain (`p365_l48`).
For Table 19 (`p367_l71`), [sequences attached to the plank](Appendix/PlankSequences.lean)
prevent its pseudocompact base from having a pseudobounded neighborhood.
The Table 26 [countable-exception grid](Appendix/CountableGrid.lean)
is NS but not realcompact (`p374_l76`). The union of two **closed**
realcompact subspaces remains open.

The two [compact-open proofs](Appendix/BornologicalTests.lean)
for Table 26 (`p374_l15`) and Note 4 (`p386_l15`) use evaluations
at finite points to test necessity; the compact support of a bounded
seminorm gives sufficiency. A further argument for Note 4
(printed p. 366, `p386_l15_a_counterexample`) shows that every lower
semicontinuous seminorm is continuous. This contradicts the printed
negative clause, so `p386_l15_a` is counted as corrected
(Wilansky-112).
It does not contradict the separate incompleteness example.

Four further proofs concern Tables 21, 31, 40 and 42. In Table 21 (printed p. 349),
[lifted covers](Appendix/LiftedCovers.lean) give a development for the
open image of a complete metric space (`p369_l49`). In Table 31
(p. 359), [finite supports](Appendix/BoundedSupports.lean) separate
separability of all bounded sets from that of the space (`p379_l87`)
without using CH. The [summable lattice](Appendix/SummableLattice.lean)
has no clopen basis despite total disconnectedness (Table 42, p. 365,
`p385_l78`). Its Stone–Čech compactification therefore fails to be
totally disconnected (Table 40, p. 364, `p384_l62`). The stronger
zero-dimensional source in `p384_l64` is still missing.

Three further proofs concern Tables 3 and 21. For Table 3 (printed p. 334),
[closed chains](Appendix/ClosedChains.lean) prove Stone's compactness
criterion (`p354_l61`) without assuming regularity. For Table 21
(printed p. 349), [Moore layers](Appendix/MooreLayers.lean) use
point-finite refinements and separable neighborhoods (`p369_l58`).
The [quotient argument](Appendix/UniformQuotients.lean) instead uses
compactness of the nonisolated part of the metric domain (`p369_l69`).

[Metric covers](Appendix/MetricCovers.lean) supplies the Table 21
proofs for perfect images and continuous closed open images (`p369_l22`,
`p369_l18`). The [closed-cover argument](Chapter10/ClosedUnions.lean)
of Problem 10.3.202 now works for locally finite covers (`p369_l37`).
This gives the local metrization test (`p369_l42`) and its open-image
application (`p369_l47`). Refining a development instead gives the Moore
space result (`p369_l45`). For Table 23, the same module proves the
Fσ and locally finite closed-cover results (`p371_l20`, `p371_l53`).
[Compact factors](Appendix/CompactFactors.lean) splits the product in
`p371_l32` into its metrizable and compact parts. The perfect-preimage
claim `p371_l58` is counted as corrected (Wilansky-104): the excluded-point
pair refutes the unrestricted statement, and the corrected version assumes
a regular domain.

[Separation tests](Appendix/SeparationTests.lean) extracts the normality
argument from Problem 10.3.202 for Table 22 (`p370_l85`) and applies
the same simultaneous separation to a point and a closed set for
Table 27 (`p375_l43`). Neither proof needs disjoint pieces or closed
points. The discontinuous real automorphism in Problem 12.2.126 gives
the examples in Tables 27 and 35 (`p375_l53`, `p381_l53`).
The same closed-graph argument with the Banach
inverse mapping theorem gives `p381_l94`. A grid with two ends
gives the strictly decreasing Hausdorff sequence (`p381_l78`). The
Table 36 proofs shrink a neighborhood using a locally finite refinement
(`p382_l34`) or a compact frontier (`p382_l38`). The doubled limit from
Note 28 refutes the unrestricted compact-frontier reading of Table 42
(`p385_l49`). It holds when any two points can be separated by a clopen
set, as in the cited theorem, and is counted as corrected
(Wilansky-110).

[Compact tests](Appendix/CompactTests.lean) supplies two Table 16 proofs.
For Čech completeness (`p365_l08`), shrinking the Gδ presentation
traps the cluster points of a sequence in a compact subset of the
original space. For the product with a locally compact Hausdorff factor
(`p365_l35`), projection along a compact neighborhood gives the open
rectangle. [Real tests](Appendix/RealTests.lean) shows that ℝ^ℝ passes the
real-valued test of Note 11 but is not a k-space (`p365_l17`, Wilansky-098). Note 14's restriction argument (`p386_l40`) works for any
given locally compact Hausdorff presentation. The disjoint union of
compact subspaces gives one for Hausdorff k-spaces, but the
[excluded-point extension](Appendix/SimpleExtensions.lean) of the
cocountable line refutes the unrestricted `p386_l38` (Wilansky-113).

[Clopen extensions](Appendix/ClopenExtensions.lean) supplies the Table 40
proofs for strong zero-dimensionality (`p384_l41`) and for separable
metrizable spaces with a clopen base (`p384_l44`). The latter uses
the general retraction construction from Problem 4.2.207. The one-point
test in Table 42 (`p385_l59`) extends each chosen clopen neighborhood
separately, completing Note 27's argument. The finite-valued approximation
proof and the interval counterexample correct the FD assertion
(`p385_l61`, Wilansky-111).

[Countable bases](Appendix/CountableBases.lean) supplies the Table 21
proofs for a countable cover by second countable subspaces (`p369_l35`)
and by separable metrizable subspaces in the compact case (`p369_l33`).
It uses the diagonal of the square rather than treating relatively open
sets as ambient opens. Two metrizable pieces without separability
(`p369_l28`) and compact metrizable pieces without Hausdorff separation
(`p369_l54`) have [counterexamples](Appendix/CountableExamples.lean).
The latter has a separate Hausdorff repair. The [Table 29 counterexample](Appendix/TwoLimits.lean)
to `p377_l21` explains why Problem 6.7.209 requires Hausdorff separation
(Wilansky-107).

The [Table 24 witness](Appendix/OrdinalExamples.lean) for
`p372_l76` pairs the countable ordinals with the real line. In
[Table 28](Appendix/Products.lean), `p376_l62` rules out a countable
compact cover by avoiding a different projection for each member.

[Note 33](Appendix/MapSubspaces.lean) has a proof for sequences
that may contain other remainder points (`p387_l59`). The existing
puncture criterion then gives both Table 7 entries (`p359_l63`,
`p359_l116`). In Table 3 a [simple extension](Appendix/SimpleExtensions.lean)
of the square of βℕ is absolutely closed and countably compact but
not compact (`p354_l92`).

[Doubling a remainder point](Appendix/DoubledLimit.lean) supplies the
unique-limit counterexamples in Tables 3, 17 and 35 (`p354_l106`,
`p365_l74`, `p381_l67`). In the positive direction, the
[separation argument](Appendix/Separation.lean) closes convergent tails
with their limits and proves both local compactness variants of Table 35
(`p381_l76`, `p381_l76_a`). For Table 38 the [ordinal product](Appendix/OrdinalExamples.lean)
already proved nonnormal is countably compact (`p383_l62`). Compactness
of its countable closed sets gives the separation and extension examples
(`p383_l74`, `p383_l76`).

[Simple extensions](Appendix/SimpleExtensions.lean) supplies counterexamples
for Tables 7 and 18 by opening the excluded point (`p359_l73`, `p359_l88`,
`p366_l28`, `p366_l91`). Opening the rationals gives the joins in Tables
19 and 22 (`p367_l61`, `p370_l19`). Opening a closed singleton in a
coarser cofinite topology exposes two inseparable closed points (`p370_l27`).

[Images](Appendix/Images.lean) uses the neighborhood codes of Problem
10.1.201 for the rational extension. The open metric image and
quotient proofs cover Tables 22, 30, 36 and 37 (`p370_l23`, `p378_l54`,
`p378_l71`, `p382_l17`, `p382_l81`). Ordinary closed neighborhoods still
separate distinct points (`p382_l53`). Collapsing a closed set instead
gives a closed image failing Hausdorff separation in Table 35 (`p381_l47`).

[Open closure tests](Appendix/OpenClosureTests.lean) supplies proofs of the local
argument and the two bounded extension tests in Table 10 (`p361_l27`,
`p361_l38`, `p361_l42`). In Tables 9 and 11 an infinite compact Hausdorff
space with open closures contains a copy of βℕ. Its remainder rules out
heredity, giving finiteness and then discreteness (`p361_l52`, `p360_l62`).

[P-points](Appendix/PPoints.lean) supplies the neighborhood intersection
arguments for finiteness in Table 11 (`p361_l56`) and subsequence extraction
in Table 32 (`p380_l17`). [Weak evaluations](Appendix/WeakEvaluations.lean)
supplies completeness by the bidual isometry in Table 4 (`p356_l39`) and
the two function-space finiteness tests in Table 11: independent bumps
(`p361_l61`) and finite interpolation on βX (`p361_l62`).
The Table 9 proof (`p360_l78`) uses the same interpolation
argument with restriction to bounded functions. Compact-open reflexivity
forces discreteness of X, not finiteness.

[First countability](Appendix/FirstCountability.lean) supplies the
countably compact neighborhood argument in Table 12 (`p362_l14`, `p362_l20`).
Identifying the limits of the rows in Problem 8.1.208 gives a closed
quotient onto the fan of Chapter 3 (`p362_l56`, `p362_l67`). The join of
coordinate topologies on the real power fails first countability
(`p362_l73`); so does a countable dense integer span, giving the group
examples in Tables 12 and 30 (`p362_l46`, `p378_l49`).

[Separability](Appendix/Separability.lean) supplies the almost-disjoint
branch proof for the natural remainder (`p379_l115`), hence the closed
and hereditary counterexamples (`p379_l64`, `p364_l24`). It opens the
cube's spikes (`p379_l77`) and uses the countable-support subspace for
the barrelled example and the join of two locally convex topologies
(`p379_l83`, `p379_l96`). Finite prescriptions give the positive product
bound (`p379_l43`). The negative entry `p379_l102` is counted as
corrected (Wilansky-108); the corrected version requires disjoint open pairs.

[Countable deletions](Appendix/CountableDeletions.lean) generalizes the
cover argument in Problem 6.2.205(c) to every subset of the refined line.
This supplies the hereditarily Lindelöf Hausdorff and countable chain
counterexamples to separability in Table 31 (`p379_l67`, `p379_l11`).

[Baire products](Appendix/BaireProducts.lean) uses complete neighborhoods
(`p353_l38`) and specializes Problem 9.3.206 to metric factors (`p353_l40`).
The pseudocompactness argument rules out a locally finite nested
sequence, then applies the pseudocomplete product theorem (`p353_l44`,
`p353_l55`). Real extension detects zeros inside nonempty G-deltas on the
realcompactification (`p353_l50`); dense traces give the converse
(`p353_l52`). Countable and uncountable real powers give the group and
vector examples in Tables 19 and 30 (`p367_l67`, `p378_l66`).

The [non-Baire square](Appendix/BaireSquare.lean) (`p353_l58`,
Table 1) uses an uncountable discrete alphabet. Translating finite
coordinate restrictions makes each range color nonmeagre in every open
cylinder. A pair with equal ranges cannot have opposite color signals.

[Category tests](Appendix/CategoryTests.lean) uses the rational tail
outside the unit interval (`p353_l60`). Local bounds on a countable
neighborhood base give meagre compact-open spaces over the rationals
and irrationals (`p354_l37_a`, `p353_l91`, `p354_l14`). This also refutes
the closed-compact reading of `p353_l18` on a first-countable product.
The separate repair uses a countable cobase among all compact sets.

[Inversions](Appendix/Inversions.lean) supplies proofs of the 21 Ryeburn
entries from Table 3 (`p355_l19`, `p355_l25`) through Table 38 (`p383_l10`).
The open set and its inverse image cover the space. For separation,
one chart contains both closed sets unless they already partition the
space. Metrizability uses Chapter 10's finite closed union theorem;
paracompactness uses refinements on the closures of the two charts.

[Decompositions](Appendix/Decompositions.lean) proves closedness of the
quotient projection from upper semicontinuity, then transfers local
compactness, regularity, second countability and Hausdorffness
(`p367_l40`, `p375_l29`, `p377_l28`, `p381_l60`).
[Vector category](Appendix/VectorCategory.lean) supplies the countable
Hamel basis argument (`p354_l48`), the hemicompactness obstruction
(`p363_l55`) and the real sequence product examples (`p376_l41`,
`p376_l65`). Note 8 and its unrestricted Table 2 consequence
(`p386_l22`, `p354_l46`) are counted as corrected (Wilansky-093): the
indiscrete vector topology refutes both, and the Hausdorff versions are
proved.

[Pseudocompactness](Appendix/Pseudocompactness.lean) supplies nine
proofs. In Table 24, compact slices give uniform bounds (`p372_l34`,
`p372_l36`, `p372_l37`, `p372_l40`), finite changes reduce an arbitrary
product to countable subproducts (`p373_l24`, `p372_l30`), and alternating
values separate two zero sets (`p373_l14`). In Table 7 a locally finite
refinement gives a finite subcover (`p359_l36`). For normal products
of sequentially compact spaces (`p359_l66`), coordinate specializations
replace the closed-point assumption unavailable in general normal spaces.

[Compact covers](Appendix/CompactCovers.lean) supplies three Table 3
proofs. Shifting one half of a compact space leaves an infinite discrete
inverse limit (`p354_l112`). Separating consecutive naturals forces every
finite initial segment to stay open (`p354_l117`). In a point-finite
refinement, a sequence visiting each member at most once has no cluster
point (`p355_l35`).

[Complete sums](Appendix/CompleteSums.lean) links the bounded function
criterion to Problem 9.1.114 (`p356_l07`) and reuses the nonclosed real
sum of Problem 12.1.22 (`p356_l77`). For the positive sum result
(`p356_l12`), the proof works in the separated completion of
the additive group. Pulling back the usual real uniformity by a swap
gives a second complete uniformity whose join with the first is incomplete:
the graph misses a limit on the diagonal (`p356_l79`, `p356_l80`).

[Real function tests](Appendix/RealFunctionTests.lean) supplies the
Table 5 separation proof using an open-set indicator (`p357_l47`) and
the Table 6 interval argument for derivatives (`p358_l49`), using
Darboux's intermediate-value property rather than continuity.

In Tables 2 and 3, [filter limits](Appendix/MinimalFilters.lean)
give proofs of second category for countably infinite minimal
Hausdorff and minimal T3 spaces (`p354_l09`, `p354_l19`) and of compactness
under minimal Hausdorffness and T2½ (`p355_l31`).
[Identifying a remainder point](Appendix/MinimalCompactness.lean) gives
compactness for minimal Tychonoff, T4 and locally compact Hausdorff spaces
(`p355_l29_a`, `p355_l29_b`, `p355_l29_c`). The completely regular minimal
T3 case (`p355_l33`) follows from the Tychonoff case.

In [Table 4](Appendix/CompleteSums.lean), the incomplete sequentially
complete uniformity of Problem 11.4.2 retains the real line's countable
base (`p356_l74`). The proof for Note 4 (`p356_l75`) uses finite
interpolation on the naturals with one remainder point. It does not
settle the separate bornological or barrel claims. [Table 5](Appendix/RealFunctionTests.lean)
reuses the Chapter 4 tower (`p357_l50`). A new point receiving a sequence
without a cluster point proves the [Table 7](Appendix/CountableTests.lean)
absolute sequential closedness test (`p359_l07`). The [Table 14](Appendix/CountableWitnesses.lean)
proof samples order intervals and cut endpoints (`p364_l15`).
[Table 18](Appendix/SimpleExtensions.lean) reuses the countably compact
noncompact simple extension to rule out Lindelöfness (`p366_l09`).

The [long line](Appendix/LongLine.lean) in Tables 3, 7, 21, 28 and 31 has
no last point, but every sequence lies in a compact interval (`p355_l121`,
`p359_l105`). This rules out metrizability and σ-compactness (`p369_l84`,
`p376_l22`). Coding cuts in countable bands bounds the cardinality by
the continuum without giving a countable dense set (`p379_l66`).

The [binary groups](Appendix/SparseGroups.lean) in Tables 3 and 22
share a finite-coordinate test for uniform continuity (`p355_l109`,
`p370_l35`). Table 7 uses a [chain of filters](Appendix/Products.lean)
for products of at most ℵ₁ sequentially compact spaces (`p359_l44`).
Table 22 [extends the marked coloring argument](Appendix/SeparationTests.lean)
to all uncountable products of non-countably-compact T1 spaces (`p370_l70`).
Table 15 uses the [punctured product argument](Chapter06/Powers.lean)
to distinguish two points of a [countable connected space](Appendix/CountableExamples.lean)
(`p364_l47_a`). The separate homogeneous example (`p364_l47`) is the
[space of lines](Appendix/RationalProjectiveSpace.lean) through zero in
the finitely supported rational sequences. The remainder of the naturals
is [not homogeneous](Appendix/RemainderOrbits.lean) (`p364_l37`):
otherwise one point would describe every ultrafilter through a map of ℕ,
and there are more ultrafilters than maps. The general claim for
nonpseudocompact spaces (`p364_l32`) stays open.
Table 23 separates realcompact normal spaces from paracompact ones by a
[finite-support form](Appendix/FiniteSupportExample.lean) of Bing's
Example G (`p371_l72`). In Table 24, products of any number of
[pseudocompact groups](Appendix/PseudocompactGroups.lean) are
pseudocompact (`p372_l27`).
Table 36 uses [tails of half-lines](Appendix/NeighborhoodCriteria.lean)
to separate semiregularity from regularity (`p382_l46`). In Table 40,
[extreme functions](Appendix/ClopenExtensions.lean) take only the values
±1, so even their closed convex hull cannot distinguish two points of
a connected subset (`p384_l61`).

[Finite sequences](Appendix/FiniteSequences.lean) give a strict
LF space which is neither Baire nor metrizable (`p353_l92`, `p369_l92`).
Every strict LF space is [complete](Appendix/LimitCompleteness.lean)
(`p356_l26`). The finite sequences also show that neither
bornologicity nor countably infinite dimension with local convexity
implies pseudometrizability (`p378_l51`, `p378_l63`).
[Ordered bases](Appendix/OrderedBases.lean) give different answers for
vector spaces and groups (`p378_l34`, `p378_l77`). The group also has
uniformly continuous but unbounded real tests (`p372_l81`).
The [Bohr real line](Appendix/BohrLine.lean) is totally bounded but
neither pseudocompact nor countably compact (`p372_l79`, `p359_l94`).
[Compatible metrics](Appendix/CompatibleMetrics.lean) adds a real
coordinate to an incomplete metric to make it unbounded without
restoring completeness (`p355_l27`). The Table 4 correction
`p356_l09_compatible` concerns a choice of distance. The fixed-distance
claim is refuted by Problem 9.1.208 (Wilansky-054).

The [step-function compactum](Appendix/StepFunctions.lean) supplies three
proofs in Tables 29 and 30 (`p377_l46`, `p377_l57`, `p378_l56`).
Its countable dense set meets every nonempty open
set, but every real cut requires a different basic neighborhood.
[Table 3](Appendix/TableConsequences.lean) has a separate refutation and
repair for `p355_l66`: the zero subgroup leaves the line noncompact,
while any positive period gives a compact interval of representatives.
Table 24 (`p373_l20`) reuses the [singleton-factor counterexample](Chapter08/RealComparisons.lean)
from Chapter 8 and remains open (Wilansky-044). Neither false original
is counted as proved.

A [chain of Tychonoff planks](Appendix/PlankChain.lean) with an endpoint
at each end is [minimal T3](Appendix/PlankChainMinimal.lean) but neither
compact nor Tychonoff (`p354_l118`, `p382_l71`). Joining every pair of
points by copies of it gives a noncompact T3 space with only
[constant real functions](Appendix/ConstantFunctions.lean) (`p387_l66`).
The [finest locally convex topology](Appendix/FinestConvexTopology.lean)
of an infinite-dimensional Banach space is meagre (`p354_l35_a`).

In Table 12, a [compact subgroup](Appendix/LocalGroups.lean)
of countable character lets one lift a local base from that subgroup
to the group (`p362_l27`). In Table 24, the [ideal of functions vanishing
on a tail](Appendix/RealFunctionTests.lean) of an unbounded function lies
in a maximal ideal that cannot be real (`p373_l16`). The group tests
in Tables 3, 7 and 9 (`p355_l07`, `p359_l55`, `p360_l50`) have separate
refutations without separation and proofs under Hausdorff hypotheses.
All three are counted as corrected (Wilansky-076).

Twenty-six printed statements are counted as corrected. [errata.tex](errata.tex)
gives the error and the fix for each entry:

- Wilansky-084, hemicompact spaces without separation: `p353_l18`,
  `p366_l29`, `p376_l26`.
- Wilansky-093, vector spaces that are not Hausdorff: `p354_l46`,
  `p386_l22`.
- Wilansky-076, topological groups that are not Hausdorff: `p355_l07`,
  `p359_l55`, `p360_l50`.
- Wilansky-094, quotients of the real line: `p355_l66`.
- Wilansky-054, complete and Čech-complete metric spaces: `p356_l09`.
- Wilansky-095, one-point compactification of a connected space:
  `p358_l23`.
- Wilansky-043, normal spaces in which points need not be closed:
  `p359_l09`.
- Wilansky-096, tests for countable compactness: `p359_l40`, `p359_l59`.
- Wilansky-099, nondiscrete pseudofinite spaces: `p365_l57`.
- Wilansky-100, missing letter in Table 20: `p368_l23`.
- Wilansky-101, union of two metrizable subspaces: `p369_l28`.
- Wilansky-102, countable union of compact metrizable sets: `p369_l54`.
- Wilansky-024, cardinal arithmetic in the separability test:
  `p370_l82`.
- Wilansky-103, topology associated with a hemicompact space:
  `p370_l89`.
- Wilansky-104, preimage of a paracompact space: `p371_l58`.
- Wilansky-105, neighborhoods of the diagonal: `p371_l62`.
- Wilansky-106, simple extension by a dense set: `p375_l67`.
- Wilansky-107, compact spaces with a G_delta diagonal: `p377_l21`.
- Wilansky-108, products with many factors: `p379_l102`.
- Wilansky-098, real-valued functions in the test of Note 11: `p365_l17`.
- Wilansky-110, separation for compact frontiers: `p385_l49`.
- Wilansky-111, finite range: `p385_l61`.
- Wilansky-112, barreled function spaces: `p386_l15_a`.
- Wilansky-113, presentation of k spaces: `p386_l38`.

Twenty-three records remain open; the [issues ledger](coverage/issues.json) gives
the reason for each. One depends on a term the book does not define, and its
meaning could not be found: `p380_l21` (Wilansky-109). One is refuted but has no proved
corrected version: `p373_l20` (Wilansky-044).
The other 21 are `p354_l25`, `p355_l92`, `p355_l93`, `p356_l70`,
`p357_l59`, `p359_l38`, `p364_l32`, `p366_l60`, `p366_l62`, `p369_l52`,
`p369_l67`, `p371_l41`, `p372_l11`, `p374_l83`, `p383_l40`, `p383_l42`,
`p384_l64`, `p385_l69`, `p386_l36`, `p386_l52` and `p387_l54`.

Many of them need a construction or a theorem that is not formalized:
category in products and function spaces, completeness for groups and
vector topologies, examples distinguishing cover and separation
properties, and Stone–Čech remainders.

## Book reconciliation

Chapters 1–14 and the Appendix cover PDF 21–388, printed 1–368.
There is no next mathematical unit. The preliminary and reference
pages are outside the scope defined in [SOURCE.md](SOURCE.md).
The [inventory](coverage/manifest.json) contains 5,529 distinct records,
including 2,320 problem and subpart records (2,178 implemented, 66
referenced, 69 corrected, 7 open). The [issues
ledger](coverage/issues.json) mirrors all 37 open records, 14 from the
chapters and 23 from the Appendix, and all 124 corrected records, 94
from the chapters and 30 from the Appendix. Its 924 exclusions are not
part of the inventory total. The [default build](../../BUILD.md) checks
Lean separately from these counts.
