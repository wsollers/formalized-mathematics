# Halmos: Naive Set Theory

Sections 1-18 source-audit checkpoint, 2026-12-10. **The book is not formalized.**

| Measure | Count |
|---|---:|
| Librarian pages retrieved and fingerprinted | 112 / 112 |
| Section starts located | 25 / 25 |
| Named source axioms located | 8 |
| Additional temporary set-existence assumption | 1 |
| Named results located | 7 |
| Active inventory entries, including remaining candidates | 766 |
| Reviewed mathematical items | 595 |
| Remaining entries with located status | 171 |
| Unclassified prose candidates | 157 |
| Excluded duplicate/explanatory candidates, with reasons | 300 |
| Completed source page audits | 73 / 112 |
| Implemented book declarations | 0 |
| Verified book declarations | 0 |

Sections 1-18 (printed 1-73, PDF 9-81) now have a page-by-page inventory of
statements, definitions, axioms, notation and exercises. PDF 9 and 15 were
text-reviewed; the other completed pages were checked against their images.

This increment adds 68 reviewed items in sections 17-18: well orders and
examples, transfinite induction, continuation chains, the well-ordering theorem,
transfinite recursion, order similarity, and comparison of well orders. All
exercise assertions, including the partial-order counterexample question and
the append-a-top construction, are registered.

Continuation is strict; its reflexive closure orders partial well orders for
Zorn. The continuation-union theorem retains agreement with every member order,
including a member whose carrier is the entire union. Its proof's minimum
belongs to the subset being tested, not necessarily to the union's least point.

The transfinite recursion proof now has an explicit exactly-one-value induction
obligation, supplying both totality and single-valuedness without Choice.
Similarity preserves and reflects order; a monotone bijection alone is not
enough for arbitrary posets. The comparison proof records segment matching and
final surjectivity as separate obligations. See DOMAIN_AUDIT.md.

Finite-cardinality forward dependencies and order-prefix scope remain resolved.
The unenumerated power-law exercise and the final-section CH/GCH classification
remain open. No source-audit completion is claimed beyond section 18.

Page audits retain extraction fingerprints, item lists, candidate exclusions,
and narrative scope. The 300 exclusions retain provenance and links to curated
items; they do not count as verified mathematics. Completed page audits certify
source accounting, not proof completion or complete dependency analysis.

The chosen representation is explicit first-order syntax and derivations from
the registered source axioms. It preserves untyped membership and sentence
schemes without adding Foundation or unrestricted comprehension. The calculus,
substitution lemmas, conservative definition extensions, and soundness proof
remain unimplemented. See REPRESENTATION.md for the proof obligations.

## Validation

- Lean 4.32.1 repository build and Halmos import audit passed.
- All 21 Halmos checker regression tests passed.
- Dependency references were checked for cycles; none were found.
- Full-book acceptance correctly fails for unfinished source review,
  classifications, source issues, and implementations.
- Root README remains empty; source text and PDF images remain outside Git.
- This increment changes only Halmos files.

The compiler audit verifies zero book declarations. Its success demonstrates
only the entry point and checking infrastructure. The verification checkpoint
also records the current manifest hash. See BUILD.md for reproduction commands.

## Next work

1. Continue the page-by-page audit at section 19, ordinal numbers (printed 74,
   PDF 82), including the substitution axiom and its sentence-scheme scope.
2. Finish the inventory through section 25, audit front matter and index, and
   resolve open source issues before implementing book proofs.
3. Implement and verify the selected first-order calculus and soundness theorem,
   then formalize the source in dependency order, including definitions and
   conservative encoding bridges. Maintain both Lean and source-axiom audits.
4. Run full-book acceptance only after all source and proof work is complete.

There is no established external blocker. Substantial source audit and proof
work remains; this checkpoint does not claim complete coverage of the book.
