# Walter Rudin: Principles of Mathematical Analysis

Updated 2026-12-11. The first source-ordered increment reaches **Proposition
1.18**, with **86 verified source declarations and 86 verified direct aliases**.
No full-book inventory or proof-completion claim is made.

The supplied PDF is the third edition, SRC-000281, with 351 pages. Identity
matches the actual PDF hash, source manifest and read-only Librarian catalog.
Librarian has no extracted pages for this copy. Existing legacy OCR is cached
outside Git and used only for locators; mathematical statements were checked
against PDF images. See `SOURCE.md` for exact provenance and limitations.

## Coverage at this checkpoint

| Measure | Count/status |
|---|---:|
| PDF pages registered | 351 |
| Fully image-audited pages | 16 (PDF 1–16) |
| Partially audited page | PDF 17 |
| Verified source declarations | 86 |
| Direct aliases checked | 86 |
| Supporting declarations counted separately | 0 |
| Remaining unreviewed OCR paragraph candidates | 5,523 |
| Reviewed candidate dispositions | 129 |
| Full source inventory complete | No |
| Full book formalization complete | No |

The candidate counts are **not mathematical statement totals**. The original
5,652 OCR paragraphs can split, merge, or contain no mathematical item. The
86 verified entries comprise 29 definitions, 15 examples, 2 identities,
10 claims, 1 theorem, 11 field laws, 1 notation entry and 17 proposition parts.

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

## Validation

PowerShell and Git Bash chapter/book/author cascades passed. The Rudin coverage
checker passed with external-cache regeneration comparison and compiler audit:
86 declarations, 172 constants including aliases. All 15 acceptance regression
tests passed. Strict `--require-complete` returned exit code 1, correctly
rejecting unfinished page review, inventory and proofs.

Compiler dependencies are confined to `propext`, `Classical.choice`, and
`Quot.sound`; per-constant results and Lean source hashes are in
`.lake/rudin-coverage/verification.json`. No placeholders, custom axioms,
`native_decide`, or unsafe proof shortcuts were introduced. Verification
statuses were promoted only after this report matched the current Lean files.

## Next source position and remaining work

Continue at **Theorem 1.19**, printed page 8 / PDF 17, OCR line 38. Inspect the
real-field existence statement, rational embedding, and subsequent theorems.
Keep the separate Dedekind-cut construction in the Chapter 1 appendix in the
inventory; a Mathlib real-field witness must not stand in for that construction.
Exercise subparts and substantive unnumbered claims throughout the remainder
of all eleven chapters still need image review and formalization.

There is no source-access blocker for Rudin. The OCR provenance/quality issue
and full-book audit remain open, and are explicitly recorded in
`coverage/issues.json`. Other authors' content and checks, the pinned
dependencies, and the empty root README are preserved.

Keep source books and extracted text outside Git.
