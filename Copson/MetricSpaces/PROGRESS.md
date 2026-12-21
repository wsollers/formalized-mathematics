# Formalization progress

E. T. Copson, *Metric Spaces* (1968). **Lean was not run and the proofs
remain unverified.** `Copson` is an opt-in draft library. Implemented
means a declaration with a definition or complete draft proof script;
referenced means a reused notion. Totals include separately identified
refutations and repairs, not their aliases or helpers.

| Source items by starting PDF page | Implemented | Referenced | Open | Total |
|---|---:|---:|---:|---:|
| 5–7 | 29 | 5 | 1 | 35 |
| 8–14 | 57 | 4 | 4 | 65 |
| 15–16 | 18 | 4 | 1 | 23 |
| 17–19 | 25 | 1 | 1 | 27 |
| 20–21 | 17 | 0 | 1 | 18 |
| 22–24 | 16 | 0 | 0 | 16 |
| Chapter01, PDF 5–24 (printed 1–20) | 162 | 14 | 8 | 184 |
| 25–27 | 34 | 2 | 3 | 39 |
| 28–29 | 27 | 4 | 0 | 31 |
| 30–32 | 32 | 1 | 2 | 35 |
| 33 | 13 | 1 | 0 | 14 |
| 34 (exercises) | 12 | 0 | 0 | 12 |
| Chapter02, PDF 25–34 (printed 21–30) | 118 | 8 | 5 | 131 |
| 35–37 | 25 | 4 | 0 | 29 |
| 38–39 (40–41 repeated) | 20 | 1 | 1 | 22 |
| 42–43 | 27 | 1 | 1 | 29 |
| 44–47 | 39 | 1 | 0 | 40 |
| 48 | 5 | 0 | 0 | 5 |
| 49 | 25 | 0 | 1 | 26 |
| 50–51 | 28 | 0 | 1 | 29 |
| Chapter03, PDF 35–51 (printed 31–45) | 169 | 7 | 4 | 180 |
| 52–54 | 26 | 2 | 2 | 30 |
| 55–57 | 21 | 1 | 3 | 25 |
| 58–60 | 26 | 1 | 0 | 27 |
| 61–62 | 18 | 1 | 2 | 21 |
| 63–65 (through section 37) | 20 | 2 | 0 | 22 |
| 65–67 (exercises) | 38 | 0 | 2 | 40 |
| Chapter04, PDF 52–67 (printed 46–61) | 149 | 7 | 9 | 165 |
| 68–69 (printed 62 and 64) | 21 | 0 | 2 | 23 |
| 70–72 | 32 | 1 | 1 | 34 |
| 73–74 | 40 | 5 | 3 | 48 |
| 75 | 23 | 0 | 1 | 24 |
| 76 (including exercises) | 12 | 0 | 0 | 12 |
| Chapter05, PDF 68–76 (printed 62, 64–71) | 128 | 6 | 7 | 141 |
| 77–78 | 21 | 2 | 0 | 23 |
| 79–80 | 22 | 3 | 0 | 25 |
| 81–82 | 19 | 0 | 1 | 20 |
| 83–85 | 21 | 0 | 0 | 21 |
| 86–88 | 38 | 2 | 1 | 41 |
| 89 (exercises) | 16 | 1 | 1 | 18 |
| Chapter06, PDF 77–89 (printed 72–84) | 137 | 8 | 3 | 148 |
| 90–92 | 34 | 9 | 0 | 43 |
| 93–94 | 31 | 3 | 3 | 37 |
| 95–98 | 42 | 3 | 2 | 47 |
| 99–101 | 24 | 0 | 0 | 24 |
| 102–106 | 39 | 0 | 4 | 43 |
| 107–110 | 34 | 2 | 2 | 38 |
| 111–112 (through section 69) | 18 | 0 | 1 | 19 |
| 112–115 (exercises) | 53 | 1 | 3 | 57 |
| Chapter07, PDF 90–115 (printed 85–110) | 275 | 18 | 15 | 308 |
| 116–120 | 53 | 1 | 5 | 59 |
| 121–123 | 36 | 1 | 2 | 39 |
| 124–126 | 33 | 3 | 0 | 36 |
| 127–129 | 35 | 2 | 3 | 40 |
| 130–132 | 36 | 1 | 3 | 40 |
| 133–135 | 29 | 2 | 3 | 34 |
| 136–138 | 27 | 1 | 3 | 31 |
| 139–141 | 44 | 0 | 3 | 47 |
| Chapter08, PDF 116–141 (printed 111–136) | 293 | 11 | 22 | 326 |
| 142–144 (section 83) | 31 | 10 | 1 | 42 |
| 144–146 (section 84) | 49 | 5 | 4 | 58 |
| 147 (section 85) | 10 | 3 | 0 | 13 |
| Chapter09, PDF 142–147 (printed 137–142) | 90 | 18 | 5 | 113 |
| **Book, Chapters 1–9** | **1521** | **97** | **78** | **1696** |

Chapter 1, sections 1–12: the scan has no exercises, problems, hints or
solutions in this unit. The lettered set identities and numbered field
laws are assertions, not exercise lists.

The eight open records concern the interrupted transition at PDF 7–8;
the repeated inclusion, complement reversal, mixed associativity and
intermediate complemented display on PDF 10–14; empty-carrier totality;
least strict upper bounds; and a decimal diagonal that can reach zero.
See `coverage/issues.json` for witnesses, repairs and exclusions. No
missing text was supplied by inference.

Chapter 2, sections 13–21: all eight exercises have complete unverified
scripts. The twelve records split the two questions each in 4 and 5
and the three parts of 6. No additional hints or solutions occur in the
unit. PDF 24 ends Chapter 1; PDF 25 starts section 13. Folios 21–30
are continuous. Exercise 8 ends on PDF 34 and PDF 35 begins section 22.
The earlier break on PDF 7–8 is visible in the scan and remains separate.

Five originals remain open, each paired with a refutation and repair:
the reciprocal rewrite at zero, two empty-set extrema and two equality
criteria with a vanishing second vector. These do not affect the metric
construction, the inequalities themselves or the exercise count.

Chapter 3, sections 22–29: visually compared PDF 38 with 40 and 39
with 41. The copies differ in placement but repeat printed 34–35;
only the first copies are counted. The proof from printed 35 continues
on PDF 42. All 21 exercises on PDF 48–51 are inventoried. The 57
exercise-related records include 49 questions or subparts (47 drafted,
two open), four definitions, two counterexamples and two corrections.
There is no separate hint or solution section in this unit.

Four originals remain open, with separate counterexamples and repairs:
the unrestricted zero-distance criterion, the missing second closure in
the final inclusion on PDF 42, Exercise 10's containments with an empty
competitor, and Exercise 21's necessity direction for empty rectangles.
The union theorem on PDF 39 and the other parts of both exercises have
draft proofs.

Chapter 4, sections 30–37: all twelve exercises are inventoried.
Of 24 questions or subparts, 23 have draft proofs. Exercise 12(iii)
is false for arbitrary carriers; a counterexample and an exact criterion
are separate. Exercise 10 has a draft completeness proof. Its suggested
tail construction is separately open: the raw intersection can be empty;
the proof takes closure before intersection. There is no separate
solution section in this unit.

The other seven open records concern the unrestricted starting point
in the accumulation construction, the first reciprocal in the open
unit interval, two uses of strict nests, the empty space in Baire's
theorem and two inferences from fixed-error approximations. Each has
a counterexample and a repair in `coverage/issues.json`. The corrected
approximation argument addresses both fixed-error inferences.

Chapter 5: all nine available pages were inspected. **Printed p. 63
is missing between PDF 68 and 69.** The open-set separation proof is
cut off on printed 62; its statement is visible and has an independent
draft proof. The argument on printed 64 is recorded only as visible.
The missing context remains open (`p068_l31`); nothing on printed 63
was inferred. All eight exercises on PDF 76 have complete draft proofs:
ten questions or subparts, plus the metric in Exercise 7. No separate
solutions or hints occur in this unit.

Six further records remain open: the ambient disjoint closed cover
criterion, the one-component claim for an empty set, unrestricted
half-open intervals, two strict bisection monotonicity claims, and
the interval list omitting the whole line. The ledgers distinguish
counterexamples and corrected statements from their originals.

Chapter 6, sections 47–55: all thirteen pages and all twelve exercises
were inspected. Exercises 4 and 8 each have two parts. Thirteen of the
fourteen questions or subparts have draft proofs. Exercise 8(ii) with
strict inclusion fails even for infinite compact sets. A counterexample,
ordinary separation and the exact criterion for strict separation are
separate records. The metric in Exercise 3 reuses Chapter 2. There is no
separate hint or solution section.

Two proof steps also remain open as stated: refining an arbitrary selected
ball by a smaller contained ball, and inferring a Cauchy sequence from a
selection at a single mesh. Both have counterexamples and repairs. The
compactness criteria and Arzelà theorem have independent draft proofs.

Chapter 7, sections 56–69: all 26 pages, the twelve mapping properties
and all eighteen exercises are inventoried. The exercises have 44
questions or subparts, 41 with draft proofs. Three originals remain
open: the ambient sign criterion in 15, nonemptiness in 16, and the
fixed-base return inference in 18. Each has a separate refutation and
repair. The remaining exercise records are five definitions and two
supporting claims. Exercise 18 continues onto PDF 115; the predecessor
and surjectivity arguments use convergent returns. No separate hint or
solution section occurs here.

The other twelve open records concern the printed Fourier normalization,
reconstruction and distance identity; completeness under a homeomorphism;
linear bounds for compression; three uses of punctured limits in extension;
strict inclusion of a half-ball closure; strictly positive errors; extrema
on an empty compact set; and a strict correction bound at zero. The
ledger links each to its counterexample and corrected statement. Neither
the drafts nor the earlier chapters have been compiled in this pass.

Chapter 8, sections 70–82: the 26 scanned pages contain **no exercises,
problems, hints or solutions**. The last page finishes the implicit
function argument. The 19 modules cover fixed points, iteration and
Newton's method, finite and countable linear systems, initial and
boundary data, integral equations and local parameter dependence.

All 22 open source readings have separate counterexamples and links to
repairs. Seven concern distinct fixed points, iteration and Newton
hypotheses, signs, strictness and the ambiguous matrix size test. Six
concern strict differential estimates, the derivative metric, the
boundary displacement test and the distinction between initial and
endpoint data. Four concern Volterra smallness, limits of integration,
factorial indexing and a zero ratio. Five concern exterior continuity,
equal secant bounds, equal or unrestricted states and the continuity of
arbitrary intermediate-point selections. They remain open **as stated**;
the corrections do not replace them in the inventory.

Chapter 9, sections 83–85: all six pages were inspected. The real
triple example continues from PDF 142 to 143. The sequence examples
continue onto PDF 144, which also starts section 84. The chapter ends
on PDF 147 with nonmetrizability. There are **no exercises, problems,
hints or solutions** in this unit. The numbered lists specify laws.

Five original readings remain open with counterexamples and corrections:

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

| Chapter | Exercise labels | Questions or subparts | Drafted | Open as stated |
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
separate gap `exercise_4_10_hint` concerns a construction, not the result
of Exercise 4.10. Thus the 195 exercise-related records comprise 185
implemented, two referenced and eight open. All seven open questions
and the hint have counterexamples and linked repairs.

The 1,696 records have unique IDs. The 78 open entries match
`coverage/issues.json`: 76 have counterexample and correction links,
including the eight exercise-related gaps; two are source gaps. The
32 exclusions are not counted as items. The book imports all 109
chapter modules directly.

This is coverage of the **available scan**, not a claim about unseen
material. PDF 5–147 has 143 page images and 141 distinct printed
folios. PDF 40–41 repeat printed 34–35 and were counted only at PDF
38–39. The break between PDF 7 and 8 (`p007_l25`) and **missing printed
63** between PDF 68 and 69 (`p068_l31`) remain unresolved. No missing
claims were inferred. PDF 1–4 and 148–149 are navigation, not additional
units. There is no next chapter in this source.

**Copson remains opt-in. Lean was not run and all drafts remain unverified.**
