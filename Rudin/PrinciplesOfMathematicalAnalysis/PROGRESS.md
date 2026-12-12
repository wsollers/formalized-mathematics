# Walter Rudin: Principles of Mathematical Analysis

Updated 2026-12-11. Source-ordered work reaches the end of **Chapter 1 appendix, Step 6**,
with **243 verified source declarations**, **28 verified supporting lemmas**,
and their **271 verified direct aliases**. Two disputed source passages remain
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
| Fully image-audited pages | 28 (PDF 1–28) |
| Partially audited page | PDF 29 |
| Verified source declarations | 243 |
| Inventoried disputed source statements | 2 |
| Direct aliases checked | 271 |
| Verified supporting declarations counted separately | 28 |
| Remaining unreviewed OCR paragraph candidates | 5,329 |
| Reviewed candidate dispositions | 323 |
| Full source inventory complete | No |
| Full book formalization complete | No |

The candidate counts are **not mathematical statement totals**. The original
5,652 OCR paragraphs can split, merge, or contain no mathematical item. The
243 verified entries include definitions, examples, identities, claims,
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

- Definition 1.36, Theorem 1.37, and Remarks 1.38: real Euclidean tuples,
  coordinate operations, vector-space structure and laws, the origin, scalar
  product, and square-root norm. All six norm inequalities/properties are
  verified, with Schwarz reduced to 1.35 and the triangle proof following
  the source's squared-norm expansion. The metric uses norm distance; explicit
  equivalences identify the line with the reals and the plane with the complex
  numbers, preserving their norms. Two helpers connect the source formulas to
  Mathlib's inner product and Euclidean norm.

- Chapter 1 appendix, Steps 1–3: actual rational-subset cuts satisfying
  nonemptiness, properness, lower closure, and no greatest member; membership
  consequences; strict inclusion and its total-order properties; and the
  least-upper-bound property, proved by constructing the union cut. These
  proofs do not use completeness of Mathlib's real numbers. Rational lower
  rays and agreement with subtype order are separately counted helpers.
  The full cut-field structure remains unimplemented.

- Chapter 1 appendix, Step 4: addition as rational sums, the zero cut,
  commutativity, associativity, and the zero identity. The negative-cut
  construction satisfies all three cut conditions. Both inverse inclusions
  are proved, including the source's Archimedean assertion about consecutive
  integer multiples straddling a cut. Thus all five additive axioms hold for
  the explicitly defined operations; no real-completeness shortcut is used.

- Chapter 1 appendix, Step 5: all four consequences of Proposition 1.14
  for cuts (cancellation, uniqueness of zero and inverse, double negation),
  inclusion preservation, strict-order compatibility, and the equivalence
  between positivity of a cut and negativity of its opposite. Two helpers
  derive the left-zero and left-inverse identities from the established laws.

- Chapter 1 appendix, Step 6: positive-cut carrier, product with the printed
  non-strict bound p≤rs, unit cut, product positivity, and every multiplicative
  axiom M1–M5 and distributivity. Complete proofs fill in the source's omitted
  arguments. The explicit inverse construction and restricted positive addition
  are counted as supporting infrastructure. No multiplication on zero or
  negative cuts or full cut-field structure is claimed yet.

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
271 declarations, 542 constants including aliases. All 17 acceptance regression
tests passed. Strict `--require-complete` returned exit code 1, correctly
rejecting unfinished page review, inventory and proofs.

Compiler dependencies are confined to `propext`, `Classical.choice`, and
`Quot.sound`; per-constant results and Lean source hashes are in
`.lake/rudin-coverage/verification.json`. No placeholders, custom axioms,
`native_decide`, or unsafe proof shortcuts were introduced. Verification
statuses were promoted only after this report matched the current Lean files.

## Next source position and remaining work

Continue at the **Chapter 1 appendix, Step 7**, printed page 20 / PDF 29,
OCR line 13: extend multiplication to zero and negative cuts, prove the
multiplicative axioms and distributivity in all sign cases, and establish the
ordered field. The existing real-field witness for 1.19 does not replace this
unfinished construction. Step 8 then identifies the embedded rationals.
Exercise subparts and substantive unnumbered claims throughout the remainder
of all eleven chapters still need image review and formalization.

There is no source-access blocker for Rudin. The two disputed statements,
OCR provenance/quality issue, and full-book audit remain open in
`coverage/issues.json`. Other authors' content and checks, the pinned
dependencies, and the empty root README are preserved.

Keep source books and extracted text outside Git.
