# Kaplansky formalization progress

Status on 2026-12-10: **source inventory in progress; no book proofs implemented**.

- Retrieved 154/154 pages from authoritative source SRC-000402.
- Located every numbered heading in the sequence Theorems 1-79 and Lemmas 1-2.
- Located the unnumbered appendix theorem separately.
- Current manifest: 613 entries, consisting of 85 theorem entries (79 numbered,
  six unnumbered), two lemmas, 44 definitions, eight equations, two principles,
  246 exercise labels, and 226 unclassified prose candidates.
- Reviewed 20 opening mathematical items against PDF images, with names and
  dependencies; 593 entries remain merely located.
- Implemented/verified book declarations: **0**. Numbered theorem coverage: **0/79**.
- Exhaustive page audit: **0/154** complete. Six pages have partial reviews.

The candidate count is not a count of distinct mathematical obligations and is
not evidence of exhaustive source coverage. No full-book or chapter completion
is claimed. The root README remains empty and book material remains outside Git.

## Remaining work

1. Audit every page, including exercises and all three appendices. Split
   multi-concept definitions and exercise subparts, remove duplicate or irrelevant
   prose candidates, and locate implicit statements and defining axioms.
2. Complete statement summaries, aliases, dependencies, and domain review.
   Resolve the recorded empty-space issues without silently weakening statements.
3. After the complete source inventory, select and justify representations;
   pin compatible mathlib if needed, then implement proofs in dependency order.
4. Compile coherent increments, audit aliases and axioms, and promote coverage
   only with evidence. Commit verified increments and rerun full acceptance.

The source is available; there is no external access blocker. The unresolved
metric-domain issue prevents literal formalization of affected statements,
but independent source review remains possible.

## Validation of this checkpoint

- Default Lake build and Kaplansky declaration audit passed (zero declarations).
- All eight Kaplansky coverage regression tests passed.
- All 13 existing Landau checker tests passed; Landau's build, alias checks,
  and axiom audit passed for 329 source and supporting declarations.
- Full Kaplansky acceptance failed as expected on unfinished inventory,
  page reviews, unverified items, prose classification, and source issues.
- `git diff --check` passed.
