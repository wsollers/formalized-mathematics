# Walter Rudin: Principles of Mathematical Analysis

Updated 2026-12-11. Source-ordered work reaches the end of **Theorem 1.35**,
with **165 verified source declarations**, **12 verified supporting lemmas**,
and their **177 verified direct aliases**. Two disputed source passages remain
inventoried and unverified. No full-book inventory or proof-completion claim
is made.

The supplied PDF is the third edition, SRC-000281, with 351 pages. Identity
matches the actual PDF hash, source manifest and read-only Librarian catalog.
Librarian has no extracted pages for this copy. Existing legacy OCR is cached
outside Git and used only for locators; mathematical statements were checked
against PDF images. See `SOURCE.md` for exact provenance and limitations.

## Coverage at this checkpoint

| Measure | Count/status |
|---|---:|
| PDF pages registered | 351 |
| Fully image-audited pages | 24 (PDF 1–24) |
| Partially audited page | PDF 25 |
| Verified source declarations | 165 |
| Inventoried disputed source statements | 2 |
| Direct aliases checked | 177 |
| Verified supporting declarations counted separately | 12 |
| Remaining unreviewed OCR paragraph candidates | 5,398 |
| Reviewed candidate dispositions | 254 |
| Full source inventory complete | No |
| Full book formalization complete | No |

The candidate counts are **not mathematical statement totals**. The original
5,652 OCR paragraphs can split, merge, or contain no mathematical item. The
165 verified entries include definitions, examples, identities, claims,
theorem parts, field laws, notation, proposition parts, a corollary, and
arithmetic conventions. Supporting lemmas and disputed statements are excluded
from this source-verification count.

Completed mathematics, in book order:

- Example 1.1 and Remark 1.2: no rational square equals two; Rudin's explicit
  rational transformation, its identities, absence of extrema on either side,
  and strict rational midpoint inequalities.
- Definitions 1.3–1.8: sets and inclusion, rational notation, orders, upper and
  lower bounds, supremum/infimum characterizations and supremum uniqueness.
- Examples 1.9, Definition 1.10 and Theorem 1.11: rational sets without
  suprema/infima, attained and unattained bounds, positive integer reciprocals,
  failure of rational order completeness, and greatest lower bounds derived
  from the least-upper-bound property in an arbitrary linear order.
- Definition 1.12 through Proposition 1.18: field structure and laws, arithmetic
  notation, rational field examples, additive/multiplicative cancellation and
  uniqueness, sign identities, ordered-field laws and inequalities.
- Theorems 1.19–1.21: an explicit complete ordered-field witness containing
  the rationals, the archimedean property, rational density, unique positive
  nth roots, the source's power sublevel sets and supremum characterization,
  the difference-of-powers identity, and the multiplicative root corollary.
- Section 1.22: greedy decimal construction, maximality of integer part and
  successive digits, finite digit sums, and the real number as their supremum.
  Arbitrary decimal partial sums are bounded; supporting lemmas prove their
  supremum exists and expose the repeating-nine/canonical-digit distinction.
- Definition 1.23: extended-real order and completeness, suprema/infima of
  unbounded real subsets, failure of field cancellation for the specified
  addition, finite-real arithmetic with infinities, and finite terminology.

- Definitions 1.24–1.27 and Theorems 1.25–1.29: ordered complex pairs,
  coordinate operations, field structure, explicit inverses and positivity of
  their denominators, the real-field embedding, and the imaginary unit.
- Definitions 1.30–1.32 and Theorems 1.31–1.33: conjugation and its identities,
  real and imaginary parts, absolute value as a unique nonnegative square
  root, real absolute-value cases, multiplicativity, real-part bound, and
  triangle inequality. A separate helper identifies this absolute value with
  Mathlib's complex norm.

- Notation 1.34 and Theorem 1.35: finite complex sums and Schwarz's
  inequality. The proof follows the source's zero-sum case and residual-sum
  expansion. The zero-case claim, residual identity, and nonnegativity claim
  have separate reviewed source entries; the pointwise expansion is counted
  separately as a supporting lemma.

## Disputed source statements

- **Power estimate in 1.21**, PDF 19 / printed page 10, OCR lines 30–33:
  the printed strict bound fails at exponent one. The original remains
  `inventoried`. Supporting lemmas prove the valid non-strict estimate,
  the strict estimate for exponents above one, and a concrete counterexample.
  The existence-and-uniqueness theorem itself is verified in its full scope.
- **Decimal converse in 1.22**, PDF 20 / printed page 11, OCR lines 39–40:
  arbitrary digit representations need not match the preceding greedy rule.
  Repeating nines have value one but do not recover its greedy integer part.
  Boundedness is verified; the convention-dependent converse remains
  `inventoried`. No extra digit restriction was silently added.

See `coverage/issues.json` and `REPRESENTATION.md` for exact scope and the
separation between original statements, corrected helpers, and counterexamples.
The checker now rejects promotion of these disputed entries to verified status.

## Validation

PowerShell and Git Bash chapter/book/author cascades passed. The Rudin coverage
checker passed with external-cache regeneration comparison and compiler audit:
177 declarations, 354 constants including aliases. All 17 acceptance regression
tests passed. Strict `--require-complete` returned exit code 1, correctly
rejecting unfinished page review, inventory and proofs.

Compiler dependencies are confined to `propext`, `Classical.choice`, and
`Quot.sound`; per-constant results and Lean source hashes are in
`.lake/rudin-coverage/verification.json`. No placeholders, custom axioms,
`native_decide`, or unsafe proof shortcuts were introduced. Verification
statuses were promoted only after this report matched the current Lean files.

## Next source position and remaining work

Continue at **Definition 1.36**, printed page 16 / PDF 25, OCR line 9:
Euclidean spaces, coordinate operations, inner products, and norms. Theorem
1.37 follows. Keep the separate Dedekind-cut construction in the Chapter 1
appendix in the inventory; the Mathlib witness used for 1.19 does not stand
in for that construction.
Exercise subparts and substantive unnumbered claims throughout the remainder
of all eleven chapters still need image review and formalization.

There is no source-access blocker for Rudin. The two disputed statements,
OCR provenance/quality issue, and full-book audit remain open in
`coverage/issues.json`. Other authors' content and checks, the pinned
dependencies, and the empty root README are preserved.

Keep source books and extracted text outside Git.
