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
| Book to date | 280 | 22 | 13 | 315 |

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

Next: Chapter03, PDF 35–51 (printed 31–45). Reconcile the repeated
folios 34–35 and record the missing printed page 63 in Chapter05 as
specified in `SOURCE.md`. **Lean was not run; all drafts are unverified.**
