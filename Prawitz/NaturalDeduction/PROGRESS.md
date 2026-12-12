# Dag Prawitz: Natural Deduction

Updated 2026-12-11. Status: **blocked on source access**. No mathematical items
have been inventoried or formalized, and no completeness claim is made.

Read-only Librarian searches, a full catalog-table lookup, source-manifest
search and local filename searches found no matching source. See `SOURCE.md`
for exact locations and limits of the search. Needed: a readable complete
source PDF or Librarian source ID, including the edition pages. Edition,
chapter count, page count and total mathematical item count are **unknown**.

Recorded source items: **0**. Reviewed pages: **0**. Verified mathematical
declarations and aliases: **0**. These are work-to-date counts, not book totals.

Completed setup:

- Inspected the existing source-review, inventory, alias, axiom-audit and
  cascading build workflows without changing other authors' checkers.
- Added source-access evidence, a resume procedure and explicit blocker.
- Inspected pinned Mathlib first-order syntax; documented the representation
  questions in `REPRESENTATION.md`. No speculative calculus was implemented.
- Added a Prawitz-only bootstrap checker and acceptance regression tests.
  Strict completion intentionally fails; a source-specific inventory checker
  must replace the bootstrap gate once an actual source has been inspected.

Validation at this checkpoint: the PowerShell cascade built
`Prawitz.NaturalDeduction` and `Prawitz`; the coverage command with `--build`
passed and generated `.lake/prawitz-coverage/verification.json` with zero
audited constants. All five Prawitz regression tests passed. Strict completion
returned exit code 1 as required. No chapter build exists because no chapters
have been identified. The Git Bash cascade also passed for book and author;
it required execution outside the sandbox for MSYS named-object initialization.

Keep source books and extracted text outside Git. Preserve the pinned
toolchain/dependencies and empty root README. Continue with the full-book
source audit before formalizing in source order when the source is available.
