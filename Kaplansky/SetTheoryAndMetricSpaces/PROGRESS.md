# Kaplansky formalization progress

The chapter-by-chapter pass has reached the end of the book.
Every section through 6.3 and Appendixes 1–3 is audited; all 154 PDF pages
are accounted for. **891 of 893 source items have the book's separate
verification audit.** One more is implemented and one remains open.
The table counts the new implementation under “Proved here” only. Full proof coverage is
not claimed, and the checker's strict full-book-completion flag remains false.

Numbered theorems verified: **79/79**.

Numbered lemmas verified: **2/2**.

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
| 4.1 | 41 | 41 | 12 | 29 | 0 |
| 4.2 | 31 | 31 | 17 | 14 | 0 |
| 4.3 | 47 | 47 | 21 | 26 | 0 |
| 4.4 | 24 | 24 | 14 | 10 | 0 |
| 5.1 | 58 | 58 | 31 | 27 | 0 |
| 5.2 | 30 | 30 | 9 | 21 | 0 |
| 5.3 | 39 | 39 | 16 | 23 | 0 |
| 6.1 | 17 | 17 | 6 | 11 | 0 |
| 6.2 | 16 | 16 | 4 | 12 | 0 |
| 6.3 | 25 | 25 | 6 | 19 | 0 |
| A1 | 27 | 27 | 6 | 21 | 0 |
| A2 | 29 | 27 | 16 | 12 | 1 |
| A3 | 51 | 51 | 37 | 14 | 0 |

Prior validation (before the new example): `lake build Kaplansky` and the Kaplansky coverage checker passed.
All 891 source declarations, three supporting theorems, and their 894 direct
aliases pass the transitive axiom audit (1788 constants). Dependencies are
acyclic. No forbidden proof construct or Landau import occurs in Kaplansky;
Landau has no Mathlib imports. All 11 checker tests pass. The stale
missing-review test now explicitly removes the review from its fixture.

Appendix 2 (printed p. 126, PDF 140:14–16):

- **Ulm classification (`A2.theorem.P140L014O01`, open):** countable reduced primary groups are
  classified by their Ulm invariants. The filtration, stabilization and
  invariant quotient modules and isomorphism invariance are proved; the height-preserving extension
  and back-and-forth arguments remain.
- **Failure without countability (`A2.example.P140L016O01`, implemented):**
  the supplied proof compares the uncountable primary product with its
  countable finite-support subgroup. Truncation identifies their invariant
  quotients at every ordinal, but the groups have different cardinalities.
  Both filtrations vanish at omega. In the [Lean proof](Appendix2/UlmCounterexample.lean),
  `UlmExample.sameHeight` shows that inclusion reflects filtration membership.
  `UlmExample.finiteRepresentative` supplies the finite representatives.
  `UlmExample.equalInvariants` uses these two facts to prove injectivity and
  surjectivity on the quotients. See [the scope audit](DOMAIN_AUDIT.md).

Details and searches attempted are in `coverage/issues.json`. The example
does not establish the converse of the countable classification theorem.

The final Appendix 3 increment proves product metrizability with nontrivial
factors, a sequentially closed nonclosed subset, the distinctions among
separability/Lindelofness/second countability, and the distinctions among
compactness/sequential compactness/countable compactness. The latter uses
a two-point product and the order topology on small ordinals. Appendix 3
has all 51 items verified; Appendix 1 has all 27 verified.

The owner-directed purge was committed as `3d69862` on 2026-12-10; the
withdrawn foundations remain only in history. `d60d50b` pins Mathlib
v4.32.1 at `520045ab14e26149ee970e2e617ca04b09bde5d6`, with Lean v4.32.1.
Recent verified increments are `f41e21a` (maximal-subobject counterexamples),
`78d2352` (arbitrary-rank free subgroups and the Appendix 3 audit), and
`1b46f60` (the first 47 Appendix 3 items). Earlier section reports and
commit details remain in Git history.

Exercise 4.1.13(b) is now verified: signed distances from two anchors
give an isometric embedding into the real line. A fifth point rules out
the exceptional four-point configuration by finite linear arithmetic.

Exercise 5.1.17 is now verified: completeness bounds chains of nested
metric brackets, and metric convexity forces a maximal bracket to be a
midpoint. All 58 Section 5.1 items are verified.

The latest verified increments are `eb2530d` (Exercise 4.1.13(b)) and
`b6b1f9c` (Exercise 5.1.17). All source items in Chapters 1–6 are now
verified. Appendix 2 additionally has two verified supporting theorems:
`ulmInvariant_iso` and `uncountableReducedPrimaryProduct`. These supporting
results are not counted as separate source items.
