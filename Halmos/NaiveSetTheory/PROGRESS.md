# Halmos: Naive Set Theory

Sections 1-8 source-audit checkpoint, 2026-12-10. **The book is not formalized.**

| Measure | Count |
|---|---:|
| Librarian pages retrieved and fingerprinted | 112 / 112 |
| Section starts located | 25 / 25 |
| Named source axioms located | 8 |
| Additional temporary set-existence assumption | 1 |
| Named results located | 7 |
| Active inventory entries, including remaining candidates | 696 |
| Reviewed mathematical items | 231 |
| Remaining entries with located status | 465 |
| Unclassified prose candidates | 431 |
| Excluded duplicate/explanatory candidates, with reasons | 115 |
| Completed source page audits | 33 / 112 |
| Implemented book declarations | 0 |
| Verified book declarations | 0 |

Sections 1-8 (printed 1-33, PDF 9-41) now have a page-by-page inventory of
statements, definitions, axioms, notation and exercises. This adds the logical
syntax discussion, set-builder conventions, all displayed union/intersection
laws, complements, symmetric difference, powers and their exercises to the
opening reviews. The three-element cardinality assertion has an explicit
distinctness qualification; empty-family domains are preserved. A displayed
power-set intersection identity absent from the text extraction was recovered
from the page image.

The latest increment adds 99 reviewed items in sections 6-8: ordered pairs,
products and projection sets, relations, equivalence relations and partitions,
function graphs, quotient maps and fibers, finite ordinals 0/1/2, and
characteristic functions. Original exercise subpart labels are retained.
Empty-factor domain/range and onto claims and the empty-carrier full-relation
quotient are corrected explicitly with source-linked counterexamples in
DOMAIN_AUDIT.md. The order-prefix exercise retains an open forward-scope issue.

Page audits retain extraction fingerprints, item lists, candidate exclusions,
and narrative scope. The 115 exclusions retain their provenance and links to
curated items; they do not count as verified mathematics. Forward dependencies
for finite cardinality and exponentiation remain open until their later source
definitions are audited. Completed page audits certify source accounting, not
proof completion or complete dependency analysis.

The chosen representation is explicit first-order syntax and derivations from
the registered source axioms. It preserves untyped membership and sentence
schemes without adding Foundation or unrestricted comprehension. The calculus,
substitution lemmas, conservative definition extensions, and soundness proof
remain unimplemented. See REPRESENTATION.md for the concrete proof obligations.

## Validation

- Lean 4.32.1 repository build and Halmos import audit passed.
- All 21 Halmos checker regression tests passed, including new tests for missing
  page evidence, stale fingerprints, dropped audited items/exclusions, invalid
  exclusion targets, source-line bounds, and excluded named source axioms.
- Full-book acceptance correctly fails for the unfinished source audit,
  classifications, source issues, and implementations.
- Root README remains empty; source text and PDF images remain outside Git.
- No Landau or Kaplansky files were changed by this increment.

The compiler audit verifies zero book declarations. Its success demonstrates
only the entry point and checking infrastructure. The verification checkpoint
also records the current manifest hash. See BUILD.md for reproduction commands.

## Next work

1. Continue the page-by-page audit at section 9, families (printed 34,
   PDF 42), then inverses and composites. Preserve source names and distinguish
   source numbering from synthetic IDs.
2. Resolve order-prefix scope, later finite-cardinality dependencies, and CH/GCH
   classification. The full inventory remains a prerequisite to book proofs.
3. Implement and verify the selected first-order calculus and soundness theorem,
   then formalize the source in dependency order, including definitions and
   conservative encoding bridges. Maintain both Lean and source-axiom audits.
4. Run full-book acceptance only after all source and proof work is complete.

There is no established external blocker. Substantial source audit and proof
work remains; this checkpoint does not claim complete coverage of the book.
