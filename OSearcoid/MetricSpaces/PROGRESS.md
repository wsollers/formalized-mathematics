# Formalization progress

Mícheál Ó Searcóid, *Metric Spaces* (2007). **Lean was not run and the
proofs remain unverified.** `OSearcoid` is an opt-in draft library.
Counts refer to source items, not successful checks.

| Scope | Implemented | Referenced | Open | Total |
|---|---:|---:|---:|---:|
| 1.1 and introduction | 34 | 0 | 2 | 36 |
| 1.2–1.6 | 29 | 1 | 0 | 30 |
| 1.7 | 16 | 0 | 2 | 18 |
| Exercises and associated definitions/claims | 34 | 0 | 0 | 34 |
| Independent selected-solution claims | 5 | 0 | 0 | 5 |
| Chapter01, PDF 20–39 (printed 1–20), 295–296 (279–280) | 118 | 1 | 4 | 123 |
| 2.1–2.8 and related claims | 71 | 2 | 1 | 74 |
| Chapter 2 exercises | 18 | 0 | 0 | 18 |
| Chapter 2 independent selected-solution claims | 9 | 0 | 1 | 10 |
| Chapter02, PDF 40–53 (printed 21–34), 296–297 (280–281) | 98 | 2 | 2 | 102 |
| Book to date | 216 | 3 | 6 | 225 |

## Chapter 1

Both in-text questions (1.3.3 and 1.7.10) and Q 1.1–1.24 have drafts.
The 32 exercise records distinguish the two metrics in Q 1.5 and 1.24,
both tasks in Q 1.6, 1.10, 1.13 and 1.18, and all three parts of Q 1.23.

Selected solutions use the same exercise IDs. PDF 295: Q 1.4 (lines
7–57), 1.7 (58–65), 1.12 (66–70). PDF 296: Q 1.14 (3–7), 1.15 (8–9),
1.16 (10–17), 1.17 (18–19), 1.19 (20–26), 1.20 (27), 1.22 (28–30),
1.24 (31–38). The next chapter starts at line 39 on that solutions page.

Open: graph data `p026_l14`, incomplete pedigree `p027_l17`, ordinary
versus prime-adic scalars `p036_l46`, and the empty-basis maximum
`p037_l29`. The last two have separate refutations and qualified results.
See `coverage/issues.json` for scope and exclusions.

## Chapter 2

All Q 2.1–2.12 have unverified drafts. The 18 records separate the two
parts of Q 2.7, both inclusions and both strict examples in Q 2.8, and
the two directions of each of Q 2.9 and 2.10. Q 2.11 supplies the
tolerance-independent supremum used in 2.8.4. The alternative via
Bolzano–Weierstrass is `p050_l41`. The question on PDF 42 lines 36–40
is covered by 2.2.5(iii).

Selected solutions: Q 2.3 (PDF 296 lines 40–41), 2.5 (42), 2.8
(43–55), 2.9 (56–68), and 2.10 (296 lines 69–71 through 297 line 13).
The two references are `Metric.infEDist` and `Metric.hausdorffEDist`.

Open: `p049_l15` needs a nontrivial ambient space for both failures of
the set-distance metric laws. The witness `p297_l06_witness` omits the
point required to belong to the set in Q 2.10. Separate counterexamples
and corrections are indexed in `coverage/issues.json`.

Next: Chapter03, PDF 54–70 (printed 35–51); its selected solutions begin
at PDF 297 line 14. Chapters 3–13 and Appendices A–B are not yet inventoried.
