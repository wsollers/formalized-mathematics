# Formalization progress

E. T. Copson, *Metric Spaces* (1968). The source pass was written without
running Lean. `Copson` is now part of the [default build](../../BUILD.md), and
CI compiles every module. Implemented means a declaration with a definition or
a complete proof; referenced means a reused notion. `corrected` counts printed
statements that are wrong, have an entry in [errata.tex](errata.tex) and have a
proved corrected version. They are neither implemented nor open. A question
still being researched is marked `waiting` in [OBJECTION.md](OBJECTION.md), and
its record stays open. Totals include separately identified refutations and
repairs, not their aliases or helpers.

| Source items by starting PDF page | Implemented | Referenced | Corrected | Open | Total |
|---|---:|---:|---:|---:|---:|
| 5–7 | 33 | 5 | 0 | 0 | 38 |
| 8–14 | 57 | 4 | 4 | 0 | 65 |
| 15–16 | 18 | 4 | 1 | 0 | 23 |
| 17–19 | 25 | 1 | 1 | 0 | 27 |
| 20–21 | 17 | 0 | 1 | 0 | 18 |
| 22–24 | 16 | 0 | 0 | 0 | 16 |
| Chapter01, PDF 5–24 (printed 1–20) | 166 | 14 | 7 | 0 | 187 |
| 25–27 | 34 | 2 | 3 | 0 | 39 |
| 28–29 | 27 | 4 | 0 | 0 | 31 |
| 30–32 | 32 | 1 | 2 | 0 | 35 |
| 33 | 13 | 1 | 0 | 0 | 14 |
| 34 (exercises) | 12 | 0 | 0 | 0 | 12 |
| Chapter02, PDF 25–34 (printed 21–30) | 118 | 8 | 5 | 0 | 131 |
| 35–37 | 25 | 4 | 0 | 0 | 29 |
| 38–39 (40–41 repeated) | 20 | 1 | 1 | 0 | 22 |
| 42–43 | 27 | 1 | 0 | 0 | 28 |
| 44–47 | 39 | 1 | 0 | 0 | 40 |
| 48 | 5 | 0 | 0 | 0 | 5 |
| 49 | 25 | 0 | 1 | 0 | 26 |
| 50–51 | 28 | 0 | 1 | 0 | 29 |
| Chapter03, PDF 35–51 (printed 31–45) | 169 | 7 | 3 | 0 | 179 |
| 52–54 | 26 | 2 | 2 | 0 | 30 |
| 55–57 | 21 | 1 | 3 | 0 | 25 |
| 58–60 | 26 | 1 | 0 | 0 | 27 |
| 61–62 | 18 | 1 | 2 | 0 | 21 |
| 63–65 (through section 37) | 20 | 2 | 0 | 0 | 22 |
| 65–67 (exercises) | 38 | 0 | 2 | 0 | 40 |
| Chapter04, PDF 52–67 (printed 46–61) | 149 | 7 | 9 | 0 | 165 |
| 68–69 plus printed 63 | 27 | 0 | 1 | 0 | 28 |
| 70–72 | 32 | 1 | 1 | 0 | 34 |
| 73–74 | 40 | 5 | 1 | 0 | 46 |
| 75 | 23 | 0 | 1 | 0 | 24 |
| 76 (including exercises) | 12 | 0 | 0 | 0 | 12 |
| Chapter05, PDF 68–76 plus supplement (printed 62–71) | 134 | 6 | 4 | 0 | 144 |
| 77–78 | 21 | 2 | 0 | 0 | 23 |
| 79–80 | 22 | 3 | 0 | 0 | 25 |
| 81–82 | 19 | 0 | 1 | 0 | 20 |
| 83–85 | 21 | 0 | 0 | 0 | 21 |
| 86–88 | 38 | 2 | 1 | 0 | 41 |
| 89 (exercises) | 16 | 1 | 1 | 0 | 18 |
| Chapter06, PDF 77–89 (printed 72–84) | 137 | 8 | 3 | 0 | 148 |
| 90–92 | 34 | 9 | 0 | 0 | 43 |
| 93–94 | 31 | 3 | 3 | 0 | 37 |
| 95–98 | 42 | 3 | 2 | 0 | 47 |
| 99–101 | 24 | 0 | 0 | 0 | 24 |
| 102–106 | 39 | 0 | 4 | 0 | 43 |
| 107–110 | 34 | 2 | 2 | 0 | 38 |
| 111–112 (through section 69) | 18 | 0 | 1 | 0 | 19 |
| 112–115 (exercises) | 53 | 1 | 3 | 0 | 57 |
| Chapter07, PDF 90–115 (printed 85–110) | 275 | 18 | 15 | 0 | 308 |
| 116–120 | 53 | 1 | 5 | 0 | 59 |
| 121–123 | 36 | 1 | 1 | 0 | 38 |
| 124–126 | 33 | 3 | 0 | 0 | 36 |
| 127–129 | 35 | 2 | 3 | 0 | 40 |
| 130–132 | 37 | 1 | 2 | 0 | 40 |
| 133–135 | 29 | 2 | 3 | 0 | 34 |
| 136–138 | 27 | 1 | 3 | 0 | 31 |
| 139–141 | 44 | 0 | 3 | 0 | 47 |
| Chapter08, PDF 116–141 (printed 111–136) | 294 | 11 | 20 | 0 | 325 |
| 142–144 (section 83) | 31 | 10 | 1 | 0 | 42 |
| 144–146 (section 84) | 49 | 5 | 4 | 0 | 58 |
| 147 (section 85) | 10 | 3 | 0 | 0 | 13 |
| Chapter09, PDF 142–147 (printed 137–142) | 90 | 18 | 5 | 0 | 113 |
| **Book, Chapters 1–9** | **1532** | **97** | **71** | **0** | **1700** |

Chapter 1, sections 1–12: the scan has no exercises, problems, hints or
solutions in this unit. The lettered set identities and numbered field
laws are assertions, not exercise lists.

No record is open. The end of printed page 3, missing from our scan, was
read in the publisher's excerpt (Copson-001): convergence in mean of order 2,
its comparison with uniform convergence and the example that separates them are
in [MeanConvergence](Chapter01/MeanConvergence.lean). Seven statements are
corrected, in
Copson-002 to Copson-008. They concern the repeated inclusion, complement
reversal, the mixed associative law and the intermediate complemented display
on PDF 10–14; relations on an empty set; least strict upper bounds; and a
diagonal decimal that can be zero.

Chapter 2, sections 13–21: all eight exercises are proved. The twelve records split the two questions each in 4 and 5
and the three parts of 6. No additional hints or solutions occur in the
unit. PDF 24 ends Chapter 1; PDF 25 starts section 13. Folios 21–30
are continuous. Exercise 8 ends on PDF 34 and PDF 35 begins section 22.

Five statements are corrected (Copson-009 to Copson-011): the reciprocal rewrite
at zero, two extrema over empty sets and two equality criteria with a vanishing
second vector. These do not affect the metric construction, the inequalities
themselves or the exercise count.

Chapter 3, sections 22–29: visually compared PDF 38 with 40 and 39
with 41. The copies differ in placement but repeat printed 34–35;
only the first copies are counted. The proof from printed 35 continues
on PDF 42. All 21 exercises on PDF 48–51 are inventoried. The 57
exercise-related records include 49 questions or subparts (47 proved,
two corrected), four definitions, two counterexamples and two corrections.
There is no separate hint or solution section in this unit.

Three statements are corrected (Copson-010 and Copson-013): the unrestricted
zero-distance criterion, Exercise 10's containments with an empty competitor,
and Exercise 21's necessity direction for empty rectangles. The bar missing from
the last inclusion on PDF 42 was lost in the scan, and the statement with the
bar is proved (Copson-012).

Chapter 4, sections 30–37: all twelve exercises are inventoried.
Of 24 questions or subparts, 23 are proved as printed. Exercise 12(iii) is
corrected, because it fails for an empty factor (Copson-013). Exercise 10 is
proved. Its suggested construction is corrected separately: the raw intersection
can be empty, so the proof takes closures first (Copson-019). There is no separate
solution section in this unit.

The other seven corrected statements are in Copson-014 to Copson-018. They
concern the unrestricted starting point in the accumulation construction, the
first reciprocal in the open unit interval, two uses of strict nests, the empty
space in Baire's theorem and two inferences from fixed-error approximations.

Chapter 5: the private supplement supplies printed page 63 between
PDF 68 and 69. The proof follows the ball argument for `p068_l31`,
proves openness and closedness of separated parts, and groups three
separated parts into two. Section 40 confirms that connectedness means
`IsPreconnected`, including the empty set. The clopen criterion at the
foot of the page was already covered by `p069_l07` on printed 64.
All eight exercises on PDF 76 are proved:
ten questions or subparts, plus the metric in Exercise 7. No separate
solutions or hints occur in this unit.

Four statements are corrected (Copson-020 to Copson-022 and Copson-024): the
criterion with disjoint closed sets, the one-component claim for an empty set,
unrestricted half-open intervals, and the list of intervals that omits the whole
line. The two statements about increasing and decreasing bisection endpoints are
true in the weak sense that the book uses, and are proved (Copson-023).

Chapter 6, sections 47–55: all thirteen pages and all twelve exercises
were inspected. Exercises 4 and 8 each have two parts. Thirteen of the
fourteen questions or subparts are proved as printed. Exercise 8(ii) with
strict inclusion fails even for infinite compact sets (Copson-003). A counterexample,
ordinary separation and the exact criterion for strict separation are
separate records. The metric in Exercise 3 reuses Chapter 2. There is no
separate hint or solution section.

Two proof steps are also corrected: refining an arbitrary selected ball by a
smaller contained ball (Copson-025), and inferring a Cauchy sequence from a
selection at a single mesh (Copson-026). The compactness criteria and Arzelà's
theorem have independent proofs.

Chapter 7, sections 56–69: all 26 pages, the twelve mapping properties
and all eighteen exercises are inventoried. The exercises have 44
questions or subparts, 41 proved as printed. Three are
corrected: the ambient sign criterion in 15, nonemptiness in 16, and the
fixed-base return inference in 18 (Copson-034 to Copson-036). The remaining exercise records are five definitions and two
supporting claims. Exercise 18 continues onto PDF 115; the predecessor
and surjectivity arguments use convergent returns. No separate hint or
solution section occurs here.

The other twelve corrected statements are in Copson-003 and Copson-027 to
Copson-033. They concern the printed Fourier normalization, reconstruction and
distance identity; completeness under a homeomorphism; linear bounds for
compression; three uses of limits that leave out the point itself; strict
inclusion of a half-ball closure; strictly positive errors; extrema on an empty
compact set; and a strict correction bound at zero.

Chapter 8, sections 70–82: the 26 scanned pages contain **no exercises,
problems, hints or solutions**. The last page finishes the implicit
function argument. The 19 modules cover fixed points, iteration and
Newton's method, finite and countable linear systems, initial and
boundary data, integral equations and local parameter dependence.

Twenty statements are corrected (Copson-037 to Copson-042, Copson-044 and
Copson-046 to Copson-055). Six concern distinct fixed points, iteration and
Newton hypotheses, signs and strictness. Five concern strict differential
estimates, the boundary displacement test and the distinction between initial
and endpoint data. Four concern Volterra smallness, limits of integration,
factorial indexing and a zero ratio. Five concern exterior continuity, equal
secant bounds, equal or unrestricted states and the continuity of arbitrary
intermediate-point selections. Two further readings were ours, not the book's:
the matrix size test has an equals sign damaged in the scan (Copson-043), and
the derivative metric is the one that the book gives on p. 57 (Copson-045).

Chapter 9, sections 83–85: all six pages were inspected. The real
triple example continues from PDF 142 to 143. The sequence examples
continue onto PDF 144, which also starts section 84. The chapter ends
on PDF 147 with nonmetrizability. There are **no exercises, problems,
hints or solutions** in this unit. The numbered lists specify laws.

Five statements are corrected (Copson-056 to Copson-058):

- `p144_l03`: the visible sequence norm omits the power inside the sum.
  One example obstructs convergence and another obstructs homogeneity.
- `p145_l12`, `p145_l13`, `p145_l30`: for complex-valued pairings on
  **real** vector spaces, the modulus bound, the equality criterion
  and the intermediate modulus estimate need not hold. The real-part
  proofs recover the norm and triangle inequality. The full modulus
  arguments work for complex scalars.
- `p145_l21`: on a singleton interval the integral cannot distinguish
  continuous traces. Positive length suffices; the later L² quotient
  needs no such restriction.

## Final reconciliation

| Chapter | Exercise labels | Questions or subparts | Proved as printed | Corrected |
|---|---|---:|---:|---|
| 1 | none | 0 | 0 | — |
| 2 | 1–8 | 12 | 12 | — |
| 3 | 1–21 | 49 | 47 | 10(ii), 21(v) |
| 4 | 1–12 | 24 | 23 | 12(iii) |
| 5 | 1–8 | 10 | 10 | — |
| 6 | 1–12 | 14 | 13 | 8(ii) |
| 7 | 1–18 | 44 | 41 | 15(ii), 16(ii), 18(v) |
| 8–9 | none | 0 | 0 | — |
| **Total** | **79** | **153** | **146** | **7** |

The visible labels are consecutive within each exercise list. The count
uses `kind: exercise`, not every record with an `exercise_` ID. The 42
additional records comprise 17 definitions, seven supporting claims,
two constructions, eight counterexamples and eight corrections. The
separate record `exercise_4_10_hint` concerns a construction, not the result
of Exercise 4.10. Thus the 195 exercise-related records comprise 185
implemented, two referenced and eight corrected: the seven questions
listed and the hint.

The 1,700 records have unique IDs. Of these, 71 are corrected and none is
open. Each corrected entry in `coverage/issues.json` names its
errata entry, counterexample and proved correction. The
32 exclusions are not counted as items. The book imports all 110
chapter modules directly.

PDF 5–147 has 143 page images and 141 distinct printed folios. PDF
40–41 repeat printed 34–35 and were counted only at PDF 38–39. With
the separate printed page 63, coverage spans 142 distinct folios.
The lines missing from the scan after PDF 7 come from the publisher's
excerpt. PDF 1–4 and 148–149 are navigation,
not additional units. There is no next chapter in this source.
