# Progress - 2026-12-10

**The whole-book formalization is incomplete.** All numbered results in
Chapters I-II, through Theorem 115 and Definition 27, are verified. Chapter III now has
Theorems 116-162 and Definitions 28-42 verified. Chapter IV has Theorems
163-205 and Definitions 43-56 verified. Chapter V has Theorems 206-301
and Definitions 57-73 verified. The
unnumbered and notation-convention audits for Chapters III–V remain open.
Chapters I–II have completed page audits; the whole book remains incomplete.

| Accounting category | Current result |
|---|---:|
| Librarian pages retrieved | 150 / 150 |
| Numbered theorem headings located | 301 / 301 |
| Numbered definition headings located | 73 / 73 |
| Axiom headings located | 5 / 5 |
| Unnumbered candidates recorded | 144; exhaustive total still unknown |
| Numbered theorems verified | 301 / 301 |
| Numbered definitions verified | 73 / 73 |
| Peano axioms represented and checked | 5 / 5 |
| Unnumbered mathematical definitions/results verified | 129 |
| Notation/terminology items documented separately | 15 |
| Implementation helpers and instances checked separately | 284 |
| Exhaustive main-text page audits recorded | 53 / 134 |

Latest increment: printed pages 43–53 (PDF 57–67), Chapter III sections 1–3,
audited against page images and Librarian text. Added eleven mathematical
records: separation versus downward closure, the progression and least-crossing
construction for Theorem 132, its endpoint verification, and proof-local objects
in subtraction. Added the Greek-letter domain convention and explicit component
links for cut equality, addition, and subtraction. The numbered theorem's earlier
induction proof is retained; Landau's specific least-index construction is now
also formally verified.
`lake build Landau` passed (56 jobs); the coverage build checked 792 declarations
and their aliases. The unchanged checker suite last passed all 24 tests. There
are 81 main-text pages still awaiting exhaustive audit, starting with Chapter III
section 4. Chapter III and whole-book completion are not claimed.

Verified numbered scope: Chapter I, Theorems 1-36, Definitions 1-6, Axioms 1-5;
Chapter II sections 1-5, Theorems 37-115 and Definitions 7-27; and
Chapter III sections 1-5, Theorems 116-162 and Definitions 28-42; and Chapter IV
sections 1-5, Theorems 163-205 and Definitions 43-56; and Chapter V
sections 1-10, Theorems 206-301 and Definitions 57-73.
There are 455 verified source records, 284 checked implementation helpers, and
10 separately documented notation/terminology records. Every currently recorded
in-scope candidate has a disposition, but the exhaustive page audit remains open
and may add further items.

Validation:

- `lake build`: passed on Lean 4.32.1 with the mathematical modules imported.
- `python scripts/test_coverage.py`: all 19 regression tests passed.
- `python scripts/check_coverage.py --build`: checked 739 declarations plus their
  source aliases, with no proof placeholders or custom axioms.
- The compiler axiom report and Lean-source hashes are in
  `coverage/verification.json`; see `REPRESENTATION.md` for their interpretation.
- Full-book acceptance remains intentionally failing.

## Remaining work

1. Continue gathering and reviewing the remaining source statements, including
   unnumbered content, before formalizing each affected dependency group.
2. Audit every page for unnumbered definitions, supporting assertions, and
   notation conventions. All numbered results are verified; that is not
   exhaustive chapter or whole-book coverage.
3. Complete the notation-convention audit without assigning vacuous propositions
   to typographic rules. Continue filling unresolved aliases and dependencies.
4. Compile and commit coherent verified increments; run strict full-book
   acceptance only when every source item is accounted for.

No external blocker is established. The REST service was unreachable, but
Librarian's read-only local operations and the authoritative PDF are accessible.
Remaining review and proof work is unfinished work, not a source-access blocker.

Commits: `a7ef1da` contains the first verified Chapter I increment; the next
increment `0487a0c` contains fraction equivalence and ordering through Theorem 55.
Commit `838942e` adds addition and subtraction through Theorem 67,
Definitions 13-14, and three unnumbered results. This is incremental coverage,
not a completed full-book inventory or formalization.

The multiplication increment verifies Theorems 68-77, Definition 15, and
the unnumbered product-class remark. No complete-chapter claim is made.

Commit `52c255b` contains fraction multiplication. The rational-class increment
verifies Theorems 78-110, Definitions 16-24 and the no-subtraction-solution
remark. Commit `1c84b44` contains this rational construction. The next increment
verifies the positive-integer identification through Theorem 115, Definitions
25-27, and six accompanying unnumbered results.

Commit `9217d59` verifies the first cut definitions and ordering. The next
increment constructs cut addition and proves its laws through Theorem 139,
including the exact rational gap of Theorem 132. Theorem 140 and Definition 35 are now verified using the explicit
difference cut; later constructions remain unimplemented.

Commit `31e6591` verifies cut subtraction. The multiplication increment
verifies Theorems 141-149 and Definition 36, including both parts of the
product construction and distributivity. The rational-cut and reciprocal construction through Theorem 153 and
Definitions 37-38 is now verified. The rational and integral identifications through Theorem 156 and
Definition 41 are now verified. Theorems 157-162 are now verified; Theorem 257 onward remains unimplemented.

Commit `6410774` contains rational cuts, reciprocal cuts and unique division.
The identification increment proves all four arithmetic correspondences in
Theorem 155 and all five Peano properties for integral cuts in Theorem 156.

The membership increment verifies Theorems 157-160, including both directions
of the lower/upper membership characterization, rational-cut density, and
the rational factorization above a cut product. It also records the
reciprocal identity following Definition 41.

The square-root increment proves Theorems 161-162 and Definition 42, together
with the unnumbered square-root lower-class construction (printed p. 65, PDF 79).
Theorem 162 uses parity descent on positive natural denominators to show that
the constructed square root of two is irrational. Eight implementation helpers
are tracked separately. The remaining unnumbered audit is still open.

The signed-real increment constructs Definition 43 as a disjoint union of
positive cuts, zero, and negative copies. Theorems 163-174 and Definitions 44-51
are verified, together with three unnumbered assertions: equality dichotomy,
compatibility of positive order, and positive/negative irrational rational
translates. Full-book coverage and the exhaustive unnumbered audit remain open.

The signed-addition increment verifies Theorems 175-191 and Definitions 52-54.
It includes all sign cases, comparison by difference, positive-difference
representations, associativity, unique subtraction, and additive order laws.
Three compatibility assertions are tracked separately. Sixteen implementation
helpers include a proved positive-cut balance characterization; no new number
system or arithmetic axioms are assumed. The following increment adds multiplication and division.

The multiplication increment verifies Theorems 192-204 and Definitions 55-56,
including all sign laws, distributivity, order behavior, and unique division by
a nonzero real. Both positive-operation compatibility assertions are checked.
Eight implementation helpers are tracked separately. Complex numbers and the exhaustive unnumbered audit remain unfinished.

The Dedekind increment verifies Theorem 205 using the actual constructed cuts
and signed reals. Three accompanying source assertions are checked: equivalence
with class bounds, the exact two-division classification, and the positive-rational
cut excluding a greatest member. Twenty-four implementation helpers account for
the construction, density, reflection, and uniqueness arguments. All numbered
results in Chapters I-IV are now verified; the open unnumbered audit still
prevents a claim of complete chapter coverage.

The first complex-number increment verifies Theorems 206-219 and Definitions
57-62 on ordered pairs of the constructed reals. Complex addition, unique
subtraction, and negation are proved coordinatewise. The equality dichotomy is
tracked as an unnumbered source assertion; the next increment adds multiplication.

The complex multiplication increment verifies Theorems 220-229 and Definitions
63-64, including the zero-product theorem, associativity, distributivity, and
unique division. The inverse is built from coordinate quotients by the proved
nonzero sum of squares. Two temporary source abbreviations and their association
identities are separately tracked. Ten implementation helpers are audited.

The subtraction and quotient-law increment verifies Theorems 230-256. All
source nonzero conditions are retained, including those needed for nested
quotients and products of denominators. Five supporting cancellation and
nonvanishing lemmas are separately audited.

The conjugation and absolute-value increment verifies Theorems 257–273 and
Definitions 65–68. The modulus uses the positive square-root cut from Theorem
161, extended to zero only; its domain is explicitly nonnegative. The triangle
and reverse triangle inequalities are proved for the constructed complex pairs.
Two unnumbered supporting order assertions from printed pp. 108 and 111 are
separately identified and checked. `lake build Landau` and the declaration,
alias, placeholder, and axiom audit pass for this increment.

The finite-correspondence and fold increment verifies Theorems 274–278 and
Definition 69, together with four unnumbered terminology/operation records.
The correspondence proof uses explicit inverse conversions between positive
initial segments and `Fin`; the fold construction supplies existence and
uniqueness for each of addition and multiplication. Source review covers
printed pp. 112–115 (PDF 126–129). Theorem 279 is the next numbered proof.

The finite-fold identities increment verifies Theorems 279–282 and the
unnumbered four-term interchange identity used in the proof of Theorem 282.
Natural scalar multiplication uses the explicit fraction-to-cut-to-real-to-pair
embedding, with addition and successor compatibility proved. Splitting and
termwise combination are proved for each of sums and products. Source pages
115–117 (PDF 129–131) were visually reviewed; Theorem 283 remains unimplemented.

The reindexing increment verifies Theorem 283 and its explicit reindexed-function
abbreviation. A proved bridge identifies Definition 69 with a list fold on the
same nonempty finite domain; a bijective index map yields a list permutation,
which preserves both arithmetic folds. The authoritative proof was reviewed
on printed pp. 117–120 (PDF 131–134). Definition 70 and Theorems 284–286
next require arbitrary signed integer endpoints. They remain unimplemented.

The signed-interval increment verifies Definition 70 and Theorems 284–286,
including negative and zero endpoints. The coordinate embedding is injective,
has exactly Definition 51 as its range, and preserves order, negation, and
addition. Three unnumbered source records are now checked: the signed endpoint
convention, shifted-index bounds, and agreement with Definition 69. The build
and 660-declaration audit pass; full-book acceptance remains incomplete.

The remaining numbered increment verifies Theorems 287–301 and Definitions
71–73. This includes finite absolute-value laws, integer powers with the exact
source domain restrictions, real-number incorporation, and the unique Cartesian
representation. The concluding unnumbered addition, subtraction, multiplication,
and division formulas are also proved. All 301 numbered theorems, all 73
numbered definitions, and all five realized Peano axioms now pass the declaration
and alias audit. Thirteen already recorded unnumbered candidates and the
exhaustive page review remain open. This is not whole-book completion.

The user clarified that required coverage starts at printed page 1. Preface
candidates have therefore been removed from the required inventory and their
exclusion is recorded in `coverage/scope.json`. Ten main-text syntax/terminology
conventions are documented with source references in `NOTATION.md`; they are
not represented by vacuous propositions. The checker permits documentation-only
status for those two kinds alone, checks the document hash and section, and
rejects this status for mathematical statements. All 19 regression tests pass.
Full-book acceptance still fails because the exhaustive in-scope page audit
has not been completed; there is no remaining preface-scope blocker.
