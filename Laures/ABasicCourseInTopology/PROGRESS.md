# Formalization progress

Gerd Laures and Markus Szymik, *A Basic Course in Topology* (2025).
Lean was not run and the proofs remain unverified. Counts are source-item
records, not proof checks. Separate counterexamples and corrections do not
close a false original statement.

| Scope | Implemented | Referenced | Open | Total |
|---|---:|---:|---:|---:|
| 1.1 | 58 | 3 | 1 | 62 |
| 1.2 | 34 | 4 | 1 | 39 |
| 1.3 | 32 | 3 | 0 | 35 |
| 1.4 | 26 | 14 | 0 | 40 |
| Chapter01, PDF 12–28, printed 1–17 | 150 | 24 | 2 | 176 |
| 2.1 | 23 | 2 | 3 | 28 |
| 2.2 | 28 | 0 | 0 | 28 |
| 2.3 | 14 | 0 | 0 | 14 |
| 2.4 | 59 | 5 | 6 | 70 |
| Chapter02, PDF 29–49, printed 19–39 | 124 | 7 | 9 | 140 |
| 3.1 | 44 | 2 | 5 | 51 |
| 3.2 | 75 | 3 | 7 | 85 |
| Chapter03, PDF 50–62, printed 41–53 | 119 | 5 | 12 | 136 |
| Book to date | 393 | 36 | 23 | 452 |

Chapter01 includes the four sections, supplements, figure claims and Exercises
1–23, including all lettered and primed parts. Of 54 records classified as
exercises, 52 have draft solutions and two retain the original statements as
open. The following are recorded with refutations and repairs:

- Exercise 4: the circle restriction is twice the unit discrete distance.
  It induces the discrete topology. Both requested local bases are included.
- Exercise 12: the proposed unions miss the full singleton space. The
  corrected construction uses the usual ray subbasis.

Chapter02 covers the universal properties of induced and coinduced
topologies, products, pullbacks, sums, identifications and pushouts, with
the cell and surgery supplements. Exercises 24–48 have 37 exercise records:
36 drafts and one open (29, the planar alphabet classification). The eight
other gaps concern the two individual knot diagrams, surgery dimension,
the sphere-to-torus construction, bounding manifolds, three- and
four-dimensional presentations, and the smooth exotic-sphere claim.
Exercise 45's topological result is separate from that smooth claim.

Chapter03 covers connectedness, components, local connectedness, separation
and extension, including the dyadic and series constructions, complements
and the regularity supplement. Exercises 49–63 have 23 exercise records:
21 drafts and two open originals (52 and 53), both with counterexamples
and repaired equivalences. The twelve open records consist of:

- Five empty cases in 3.1: the connectedness tests, intervals, unions,
  and Exercises 52 and 53.
- Three qualifications for decompositions and metric separators: continuity
  of the summand source, availability of separators for a finite cover,
  and nonempty sets for the real distance quotient.
- Two assertions about knot complements. The general failure of complement
  invariance is addressed independently by a planar example.
- Two claims made with the unrestricted complete regularity definition.
  The nonnormal example and cube criterion use the corrected convention.

The detailed inventory and exclusions are in `coverage/manifest.json` and
`coverage/issues.json`. Across three chapters 109 of 114 exercise records
have unverified drafts. Next: Chapter04, PDF 63–92. Chapters 04–11,
including the outlook, are not yet included in the totals.
