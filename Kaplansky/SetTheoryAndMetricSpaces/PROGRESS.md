# Kaplansky formalization progress

The owner-directed purge was committed on 2026-12-10 as `3d69862`.
It removed 29 old Lean files and all supporting declarations, retaining all
669 source records, completed audits and the two diagrams under figures/.
`d60d50b` pins Mathlib v4.32.1 at
`520045ab14e26149ee970e2e617ca04b09bde5d6`. Lean remains v4.32.1.

Section 1.1 has been restarted and completed using Mathlib definitions:
11 definition aliases, five general claims, three examples and eight exercises.
The mixed-depth enumeration uses Mathlib's existing ZFSet, not a new set theory.
The inclusion tables state every inclusion, and both small powerset exercises
list all subsets as well as their counts. No section was re-audited.

Section 1.2 was committed as `4a0a22b` and is complete: all 57 source entries,
including all ten exercises
and their separately tracked parts, use Mathlib set operations. The indexed
complement identities explicitly handle empty families inside U. Exercise 9
uses Mathlib's Boolean-algebra-to-Boolean-ring construction on `Set A`, the
sets of elements of A; its unit is the full subtype A. No new foundations
or implementation helpers were introduced.

Section 1.3 is complete: all 70 audited entries, including all 16 exercises,
use Mathlib definitions. The finite and general Boolean representation results
and the infinite counterexample were committed in `b380f40`. The remaining
results include finite and infinite chain partitions via Hall and Rado, the
finite-height antichain partition via Mathlib height, and both finite
classifications. Kernel-checked tables establish sixteen four-point posets
(two lattices) and five five-point lattices (two nondistributive). The existing
generators now emit Mathlib structures. One supporting theorem proves finite
chain coloring; there is no custom order or chain-cover structure.

“Cited from Mathlib” counts direct definition aliases and direct theorem
citations. “Proved here” counts local arguments composed with Mathlib lemmas
or tactics, including the concrete examples. Every cited name is recorded in
`mathlib_reference`; all recorded names were checked by Lean.

| Section | Items | Verified | Cited from Mathlib | Proved here | Open |
|---|---:|---:|---:|---:|---:|
| 1.1 | 27 | 27 | 18 | 9 | 0 |
| 1.2 | 57 | 57 | 36 | 21 | 0 |
| 1.3 | 70 | 70 | 41 | 29 | 0 |
| 1.4 | 45 | 45 | 19 | 26 | 0 |
| 1.5 | 18 | 18 | 12 | 6 | 0 |
| 2.1 | 34 | 34 | 21 | 13 | 0 |
| 2.2 | 27 | 27 | 9 | 18 | 0 |
| 2.3 | 34 | 34 | 14 | 20 | 0 |
| 2.4 | 9 | 9 | 4 | 5 | 0 |
| 2.5 | 9 | 9 | 5 | 4 | 0 |
| 2.6 | 30 | 30 | 15 | 15 | 0 |
| 3.1 | 27 | 27 | 10 | 17 | 0 |
| 3.2 | 32 | 32 | 18 | 14 | 0 |
| 3.3 | 27 | 27 | 9 | 18 | 0 |
| 3.4 | 12 | 12 | 4 | 8 | 0 |
| 4.1 | 41 | 40 | 12 | 28 | 1 |
| 4.2 | 31 | 31 | 17 | 14 | 0 |
| 4.3 | 47 | 47 | 21 | 26 | 0 |
| 4.4 | 24 | 24 | 14 | 10 | 0 |
| 5.1 | 58 | 57 | 31 | 26 | 1 |
| 5.2 | 30 | 30 | 9 | 21 | 0 |
| 5.3 | 39 | 39 | 16 | 23 | 0 |
| 6.1 | 17 | 17 | 6 | 11 | 0 |
| 6.2 | 16 | 16 | 4 | 12 | 0 |
| 6.3 | 25 | 25 | 6 | 19 | 0 |
| A1 | 27 | 27 | 6 | 21 | 0 |
| A2 | 29 | 27 | 16 | 11 | 2 |
| A3 | 51 | 47 | 37 | 10 | 4 |

Numbered theorems verified: **79/79**.

Validation: `lake build Kaplansky` and the Kaplansky checker pass. All 885 source
declarations, one supporting theorem, and their 886 direct aliases pass the
transitive axiom audit (1772 constants total). The
11 Kaplansky checker tests pass, including the new import/search-tactic
restrictions and dependency-cycle check. No forbidden proof construct or
Landau import occurs in Kaplansky; Landau has no Mathlib imports.

Section 1.4 is fully audited and verified: 45 entries including all 19 exercises.
The proofs cover inverses, the six power/domain cases, positive periods,
image/preimage laws (including empty index sets), fixed points, invariant
subsets and infinite chains. All three domain corrections are explicit.

Section 1.5 has 18 verified entries, including all five exercise declarations.
The audit records the undefined informal relationship labels in Exercise 1;
its mathematical inclusion/integer-order parts are proved. The remaining
exercises include the preorder quotient and integer divisibility, and the
unique partition into nonempty indecomposable invariant sets. This completes
Chapter 1's mathematical inventory, with the recorded interpretation limit.

Section 2.1 is fully verified (34 entries), including Theorems 1–5 and all
14 exercises. The four dense-order types are pairwise nonisomorphic. The
conditional-completeness result only assumes suprema for nonempty bounded
countable subsets. Almost-disjoint infinite subsets are indexed injectively
by all real numbers via increasing rational approximations. No starred
exercise was deferred.

Section 2.2 is fully verified: 27 entries, including Cantor’s Theorem 6,
the diagonal examples, the Russell and semantic paradox arguments, and all
five interval/irrational/transcendental cardinality exercises.

Section 2.3 is complete: all 34 entries, Theorems 7–11 and all six exercises.
The injective-map partition has finite, bilateral and unilateral cycles.
Exercise 1 gives explicit conjugating bijections for translations and doubling;
the fixed-point proof includes the piecewise bijection. Chain completeness is
proved from chain bounds over an ordinary lattice, including empty chains.
No starred exercise was deferred.

Section 2.4 is complete: nine verified entries, Theorems 12–14, and both
exercises recovered by the image audit. The countably infinite partition,
equinumerous two-part split, subtraction cases and independent real-half-line
proof of continuum absorption are included.

Section 2.5 has nine verified entries, including Theorems 15–16, the
partial-square-bijection extension obstruction and both exercises. Division
includes zero and finite cases. The explicitly external continuity/Peano
aside is documented as historical context in its source audit.

Section 2.6 is complete: all 30 entries and eleven exercises, including all
nine table entries and all starred parts. Function graphs prove the counts
of subsets of fixed and bounded size, including cardinal zero. Positive
finite exponents and the Exercise 11 label correction are explicit.

Chapter 2’s audited inventory is complete: 143 verified entries and
Theorems 1–16. No starred exercise was deferred.
Section 3.1 is complete: all 27 entries, including all eleven exercises and
all four starred exercises. Permutations supply the lower bound for the
number of orders; relations supply the upper bound. Exercise 11 separates
the accessible initial part from the reverse-well-founded final part.
No starred exercise has been deferred. Section 3.2 is complete: all 32 entries and all four exercises, including
three starred exercises. The ordinal examples include the limit enumerations,
countability of epsilon-zero, the first uncountable ordinal, and transfinite
recursion. The aleph-two exponent calculation uses regularity to bound each
countable map inside a smaller initial segment. No exercise is deferred.
Next: Section 3.3, whose page images have been reviewed.
The rest of the book remains open; a successful build is not full coverage.

Section 3.3 is complete: both numbered lemmas, all choice formulations and supporting claims, and all six exercises are verified. The Bourbaki–Witt arguments preserve the existential chain-LUB hypotheses. The converse inner-inverse exercise explicitly recovers a selector from tagged points. No exercises are deferred. Both numbered lemmas are now verified (2/2); numbered theorems remain 25/79. The build and checker verified 446 source items plus one supporting theorem (894 declarations and aliases).

Section 3.3 was committed as `cf59977`. Section 3.4 completes Chapter 3: twelve items, including all five starred exercises, are verified. CH and GCH are propositions with an explicit type argument fixing their universe. The GCH exercises use explicit hypotheses; the historical consistency and independence survey is recorded as external context in the page audit. No exercises are deferred. The build and checker verified 458 source items and one supporting theorem (918 declarations and aliases).

Chapter 3 was completed in `0252b8f`. Section 4.1 is fully audited (39 items); its definitions, Theorem 26, remaining claims, all introductory examples, and Exercises 1–8 are verified. The concave-transform argument derives subadditivity and constructs an ordinary Mathlib metric. Exercises 9–20 remain in progress. The build and checker verified 485 source items and one supporting theorem (972 declarations and aliases).

Section 4.1’s first increment was committed as `a944442`. Exercises 9–12 are now verified: three metric transforms; the squared-distance counterexample; metric sums and maxima with a three-point minimum counterexample; and the exact two real-line isometries fixing a point. The build and checker verified 489 source items and one supporting theorem (980 declarations and aliases).

Section 4.1 Exercises 9–12 were committed as `a1f7ed5`. The remaining increment verifies Exercise 13’s real-line direction and four-point counterexample, and Exercises 14–20, including prescribed distances, extension of subset isometries, the pseudometric quotient and all finite-union diameter claims. The starred Exercise 13(b) five-point converse remains inventoried with a detailed deferral in coverage/issues.json; no placeholder theorem is present. Section 4.1 therefore has 40/41 verified items, one documented deferral. The build and checker verified 498 source items and one supporting theorem (998 declarations and aliases).

Section 4.1’s final increment was committed as `f9db73b`. Section 4.2 is complete: all 31 items, including Theorems 27–31 and all twelve exercises, are verified. Both starred exercises are proved: an infinite open set with infinite complement, and the decomposition of any bounded open real set into countably many disjoint open intervals. No new deferrals. The build and checker verified 529 source items and one supporting theorem (1060 declarations and aliases).

Section 4.2 was committed as `d7d83c0`. Section 4.3 is fully audited: 47 items. Its seven definition aliases, Theorems 32–37 and fourteen claims/examples are verified. The closedness, limit-point and convergence bridges use Mathlib topology; the book connectedness convention uses PreconnectedSpace and permits the empty space. Exercises 1–20 remain in progress. The build and checker verified 556 source items and one supporting theorem (1114 declarations and aliases).

Section 4.3’s core was committed as `6660dc7`. All 47 items are now verified, including all twenty exercises and every starred exercise. The proofs include strictly decreasing distances to a limit point, the hyperbola/axis zero-distance example, the continuum bound for countable closures, and both discreteness characterizations. Exercise 13 separates the even and odd subsequences and uses the open-closure hypothesis to contradict their common limit. No new deferrals. The build and checker verified 576 source items and one supporting theorem (1154 declarations and aliases).

Section 4.3 was completed in `a1b18f4`. Section 4.4 is fully audited and verified: 24 items, including Theorems 38–42 and all ten exercises. The proofs include preservation of unspecified sequential convergence, pasting and its infinite-cover counterexample, both continuum counts, a bounded homeomorphic metric, and all open/closed-map distinctions. Exercise 3 records the nonempty-set requirement for a real-valued infimum. Chapter 4 now has 142/143 verified items; only the previously documented Section 4.1 Exercise 13(b) deferral remains. The build and checker verified 600 source items and one supporting theorem (1202 declarations and aliases).

Section 4.4 was committed as `1e03bb6`. Section 5.1 is audited (58 items). Its nine definitions, Theorems 43–57 and five bridge/diameter claims are verified. The extension theorem retains uniqueness, uniform continuity and isometry; the bounded-function embedding has the stated distance-difference formula. Empty spaces remain allowed. The remaining examples and eighteen exercises are in progress; the forward-referenced Appendix 1 completion claims remain explicitly inventoried. The build and checker verified 629 source items and one supporting theorem (1260 declarations and aliases).

Section 5.1 core was committed as `6c3fd3e`. Ten further claims/examples are verified: both interleaved subsequences, the rational Cauchy counterexample, monotone convergence and subsequences with repetitions, uniform continuity implying continuity, both bounded-function metric bridges, and the discrete reciprocal-space alternating counterexample. The build and checker verified 639 source items and one supporting theorem (1280 declarations and aliases). Eighteen exercises and the tracked Appendix 1 completion discussion remain open in this section.

Section 5.1 examples were committed as `aa75f15`. Seventeen exercises are now verified, including the complete metric on any open subspace, the real uniform-continuity examples, and completeness tests via countable closed subsets and closed balls. Starred Exercise 17 is deferred with the missing nested-segment chain-bound lemma documented in coverage/issues.json. The Appendix 1 completion discussion also remains inventoried for its later source audit. Section 5.1 has 56/58 verified items; numbered theorems remain 57/79. The build and checker verified 656 source items and one supporting theorem (1314 declarations and aliases). Next: Section 5.2, whose PDF images 108–111 have been reviewed.

Section 5.1 exercises were committed as `9c68077`. Section 5.2 is fully audited (30 items), with twenty definitions, bridges, examples and Theorems 58–62 verified. Rational coordinates are explicitly dense in Euclidean space. The audit corrects Exercise 5 by requiring a nonempty family and records the failure-of-CH discrete counterexample to Exercise 8. All ten exercises remain in progress. The build and checker verified 676 source items and one supporting theorem (1354 declarations and aliases).

Section 5.2 core was committed as `dabc618`. All thirty items are now verified, including all ten exercises and both starred arguments: minimal closed families and the cardinal density/base/subcover equivalence. Exercise 8 includes the explicit CH-conditioned result and failure-of-CH complete discrete counterexample. The build and checker verified 686 source items and one supporting theorem (1374 declarations and aliases). No new deferrals. Section 5.3 PDF images 112–119 have now been reviewed.

Section 5.2 was completed in `b3d79f8`. Section 5.3 is fully audited (39 items); all thirteen numbered theorems, four definitions and five bridges/claims are verified. Theorem 74 retains all five equivalent conditions, including the infinite-subset condition. Theorem 75 explicitly requires a nonempty cover to handle empty spaces correctly. The exercise audit records the reversed direction in Exercise 4(b) and the empty-family correction in Exercise 10. Seventeen exercises remain. The build and checker verified 708 source items plus one supporting theorem (1418 declarations and aliases); all recorded Mathlib references in this increment were checked by Lean.

Section 5.3 core was committed as `c609154`. All 39 items are now verified, including all seventeen exercises and all five starred exercises. The proofs include the corrected diagonal-convergence counterexample, positive closed/compact set distance, Dini convergence, the countable dense nonclosed sum of two closed real sets, both compact isometry results, and the irredundant infinite-cover characterization. No new deferrals. Chapter 5 has 125/127 verified items; the Section 5.1 midpoint deferral and Appendix 1 completion discussion remain recorded. The build and checker verified 725 source items plus one supporting theorem (1452 declarations and aliases). Section 6.1 PDF images 120–122 have been reviewed.

Section 5.3 was completed in `af1e88a`. Section 6.1 is fully audited (17 items); its definition, Theorem 76 and all eleven remaining claims/examples are verified. The product and finite-product equivalences retain their nonempty-factor hypotheses. Explicit examples separate the maximum and Euclidean metrics, show boundedness is not a uniform invariant, and disprove the converse from separate to joint continuity. Four exercises remain in progress. The build and checker verified 738 source items plus one supporting theorem (1478 declarations and aliases).

Section 6.1 core was committed as `405c4bb`. All 17 items are now verified, including the four exercises. Compactness is characterized by closedness of every second projection, with the stronger real-line test proved explicitly. The closed-graph converse retains compactness of the codomain and includes the discontinuous reciprocal counterexample. No new deferrals. The build and checker verified 742 source items plus one supporting theorem (1486 declarations and aliases). Section 6.2 PDF images 122–125 have been reviewed.

Section 6.1 was completed in `e37a3a9`. Section 6.2 is fully audited (16 items); its four definitions, Theorem 77 and seven ODE claims are verified. The contraction theorem retains real k<1, including negative constants. The full Picard argument includes completeness, self-mapping, the differential/integral equivalence, the corrected AL estimate, and existence and uniqueness in the rectangle, with endpoint derivatives taken within the interval. Four exercises remain in progress. The build and checker verified 754 source items plus one supporting theorem (1510 declarations and aliases).

Section 6.2 core was committed as `5227d61`. All 16 items are now verified, including all four exercises and both starred exercises. Edelstein's theorem follows from minimizing displacement; uniform convergence of the maps gives convergence of their fixed points using only the limiting map's contraction constant. No new deferrals. The build and checker verified 758 source items plus one supporting theorem (1518 declarations and aliases). Section 6.3 PDF images 125–128 have been reviewed, including the blank final page.

Section 6.2 was completed in `a2c1cd5`. Section 6.3 is fully audited (25 items), including the recovered Mazur game claim and informal exercise. Its four definitions, three category bridges and Theorems 78–79 are verified. All 79 numbered theorems and both numbered lemmas are now verified; this is not full-book completion, because Section 6.3 examples/exercises and the appendixes remain. The build and checker verified 767 source items plus one supporting theorem (1536 declarations and aliases).

Section 6.3 core was committed as `92bf3d0`. Seven further items are verified: the singleton and finite-set criteria, rational and convergent-sequence examples, all Cantor-set properties, the unique nested-interval outcome, and the corrected Mazur response strategy. The strategy handles either turn parity and keeps every response nondegenerate while avoiding successive nowhere dense pieces. The build and checker verified 774 source items plus one supporting theorem (1550 declarations and aliases). Nine numbered exercises remain in this section.

Section 6.3 examples were committed as `07c3e6f`. All 25 items are now verified, including all nine numbered exercises and starred Exercise 9. The infinite isolated-point result uses Baire density of singleton interiors, and the irrational-set argument retains the real closed-set convention. Chapter 6 is complete, with no new deferrals. The build and checker verified 783 source items plus one supporting theorem (1568 declarations and aliases). Appendix 1 PDF images 131–135 have been reviewed.

Chapter 6 was completed in `765011a`. Appendix 1 is fully audited (27 items); 21 normed-group, finite-dimensional, sequence-space and bounded-function items are verified. The sequence Hilbert space is proved complete, separable and infinite-dimensional, and the infinite inner product includes absolute summability. The audit preserves the base-2 prime-adic normalization and the shortest-arc circle metric. Six Appendix 1 examples and the earlier completion discussion remain in progress. The build and checker verified 804 source items plus one supporting theorem (1610 declarations and aliases).

Appendix 1 normed-group and sequence-space results were committed as `b3f7e28`. Three further examples are verified: the integral absolute-value and square-integral norms on continuous functions, preserving pointwise addition, and the exact shortest-arc distance formula. Positivity of Lebesgue measure on nonempty relatively open subsets of the unit interval establishes injectivity into Lp. The build and checker verified 807 source items plus one supporting theorem (1616 declarations and aliases). The prime-adic examples, antipodal quotient, and completion discussion remain in progress.

Appendix 1 integral norms and arc distance were committed as `e4b566b`. All 27 Appendix 1 items are now verified. The integer prime-adic norm retains base 2, its metric is ultrametric, and unequal valuations give the smaller valuation after addition. The antipodal projection is surjective, identifies exactly equal or antipodal points, and its distance is the minimum of the two representative distances. The earlier Section 5.1 completion discussion is still being formalized. The build and checker verified 810 source items plus one supporting theorem (1622 declarations and aliases).

Appendix 1 examples were completed in `ce317c7`. The carried-forward Section 5.1 completion discussion is now verified in full: the normalized p-adic integers, the incomplete integral-norm spaces and their Lp completions, and the real L2-to-l2 isometry. The proof uses a step function to witness incompleteness and a countable Hilbert basis for the sequence-space identification. Chapter 5 now has 126/127 verified items; only starred Exercise 17 remains deferred there. The build and checker verified 811 source items plus one supporting theorem (1624 declarations and aliases). Appendix 2 PDF images 136–140 have been reviewed.

The Section 5.1 completion discussion was verified in `1a457bd`. Appendix 2 is fully audited (29 items); its fourteen definitions and six basis, ideal, cyclicity and primary-group results are verified. The transfinite Ulm filtration uses Mathlib transfiniteIterate on the dual subgroup lattice, and its invariant is the dimension of the indicated quotient over ZMod p. The audit corrects the nonunital ideal definition and retains reducedness for Ulm classification. Nine claims/examples remain in progress. The build and checker verified 831 source items plus one supporting theorem (1664 declarations and aliases).

Appendix 2 definitions and initial algebra results were committed as `40a3c25`. Four further claims are verified: maximal extension of proper subgroups in finitely generated groups, descending finite p-power subgroups, stabilization of the transfinite Ulm filtration, and the quotient ZMod p module. Stabilization uses noninjectivity of an ordinal-indexed map into a small subgroup lattice. The build and checker verified 835 source items plus one supporting theorem (1672 declarations and aliases). Five Appendix 2 claims/examples remain.

Appendix 2 subgroup and filtration results were committed as `5cec898`. Both nonexistence examples are now verified: the additive rationals have no maximal proper subgroup, and their zero-multiplication nonunital ring has no maximal proper two-sided ideal. The proof transports the subgroup result through an order isomorphism of ideal and subgroup lattices. The build and checker verified 837 source items plus one supporting theorem (1676 declarations and aliases). Three Appendix 2 results remain.

Appendix 2 counterexamples were committed as `f41e21a`. The arbitrary-rank free-subgroup theorem is now verified: a well-order on an ambient basis supplies leading-coefficient ideals, chosen generators give an independent family, and well-founded descent proves spanning. No finite-rank hypothesis is added. The build and checker verified 838 source items plus one supporting theorem (1678 declarations and aliases). The two external Ulm classification claims remain unproved with explicit reasons in issues.json. Appendix 3 is fully image-audited, recovering 51 items and recording the empty-space, isometry-surjectivity and T1 conventions.

The free-subgroup theorem and Appendix 3 audit were committed as `78d2352`. Appendix 3 now has 47 verified items: all 23 definition aliases, the basic topology and connectedness results, Tietze extension and its metric specialization, Tychonoff, and six counterexample/comparison claims. The real-line/open-interval homeomorphism explicitly separates completeness and properness from topological invariance. The build and checker verified 885 source items plus one supporting theorem (1772 declarations and aliases). Four Appendix 3 results remain.
