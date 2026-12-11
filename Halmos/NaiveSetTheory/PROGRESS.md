# Halmos: Naive Set Theory

Sections 1-23 source-audit checkpoint, 2026-12-10. **The book is not formalized.**

| Measure | Count |
|---|---:|
| Librarian pages retrieved and fingerprinted | 112 / 112 |
| Section starts located | 25 / 25 |
| Named source axioms located | 8 |
| Additional temporary set-existence assumption | 1 |
| Named results located | 7 |
| Active inventory entries, including remaining candidates | 838 |
| Reviewed mathematical items | 773 |
| Remaining entries with located status | 65 |
| Unclassified prose candidates | 57 |
| Excluded duplicate/explanatory candidates, with reasons | 361 |
| Completed source page audits | 93 / 112 |
| Implemented book declarations | 0 |
| Verified book declarations | 0 |

Sections 1-23 (printed 1-93, PDF 9-101) now have a page-by-page inventory of
statements, definitions, axioms, notation and exercises. PDF 9 and 15 were
text-reviewed; the other completed pages were checked against their images.

This increment adds 68 reviewed items in sections 22-23: size comparison,
domination, the Schroder-Bernstein ancestry proof and alternative exercise,
countability, countable constructions, and Cantor diagonalization. All eight
named source axioms and all seven named results now have reviewed statements.

The ancestry proof retains cycles and permits empty origin classes. Domination
is a preorder on sets, with antisymmetry only up to equinumerosity. The
alternative two-map exercise keeps its stronger arbitrary-map hypotheses,
using injectivity only for the subsequent bijection construction.

Countable includes finite and empty sets in this source. The enumeration
proofs of union closure now handle empty summands explicitly. Least-preimage
selection proves countability of an Omega-image without Choice; the general
countable-union theorem retains Choice for selecting a family of enumerations.
The diagonal array was checked against its page image. See DOMAIN_AUDIT.md.

The new introductory comparison of self-injections and finite subsets retains
forward dependencies on cardinal arithmetic. Earlier open issues are the
unenumerated natural power-law exercise, substitution-necessity metatheory,
and final-section CH/GCH classification. No source-audit completion is claimed
beyond section 23.

Page audits retain extraction fingerprints, item lists, candidate exclusions,
and narrative scope. The 361 exclusions retain provenance and links to curated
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

1. Continue the page-by-page audit at section 24, cardinal arithmetic
   (printed 94, PDF 102), followed by cardinal numbers. Bind the earlier
   self-injections comparison and classify the final CH/GCH discussion.
2. Finish the inventory through section 25, audit front matter and index, and
   resolve open source issues before implementing book proofs.
3. Implement and verify the selected first-order calculus and soundness theorem,
   then formalize the source in dependency order, including definitions and
   conservative encoding bridges. Maintain both Lean and source-axiom audits.
4. Run full-book acceptance only after all source and proof work is complete.

There is no established external blocker. Substantial source audit and proof
work remains; this checkpoint does not claim complete coverage of the book.
