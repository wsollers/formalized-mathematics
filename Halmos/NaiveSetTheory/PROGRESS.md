# Halmos: Naive Set Theory

Sections 1-16 source-audit checkpoint, 2026-12-10. **The book is not formalized.**

| Measure | Count |
|---|---:|
| Librarian pages retrieved and fingerprinted | 112 / 112 |
| Section starts located | 25 / 25 |
| Named source axioms located | 8 |
| Additional temporary set-existence assumption | 1 |
| Named results located | 7 |
| Active inventory entries, including remaining candidates | 758 |
| Reviewed mathematical items | 527 |
| Remaining entries with located status | 231 |
| Unclassified prose candidates | 211 |
| Excluded duplicate/explanatory candidates, with reasons | 263 |
| Completed source page audits | 65 / 112 |
| Implemented book declarations | 0 |
| Verified book declarations | 0 |

Sections 1-16 (printed 1-65, PDF 9-73) now have a page-by-page inventory of
statements, definitions, axioms, notation and exercises. PDF 9 and 15 were
text-reviewed; the other completed pages were checked against their images.

This increment adds 130 reviewed items in sections 14-16: partial and total
orders, principal segments, bounds and extrema, order examples, choice and its
equivalent formulations, infinite subsets, Zorn's lemma and its tower proof.
Original exercise labels and tower-condition labels are retained.

The earlier order-prefix exercise now has an explicit total-order scope and
an intrinsic criterion: an inclusion chain covering A, with a least containing
member P(a) for each a, and a bijection a -> P(a) onto the family. This excludes
arbitrary chains that are not families of principal weak initial segments.

The Zorn inventory includes the empty chain, the choice-free base for converse
equivalence arguments, and explicit maximal-chain-to-maximal-element reasoning.
Two source abbreviations are qualified with counterexamples: maximal chains
need not be principal segments, and the extension map preserves comparable
tower members without necessarily mapping onto them. See DOMAIN_AUDIT.md.

Finite-cardinality forward dependencies and order-prefix scope are resolved.
The unenumerated power-law exercise and the final-section CH/GCH classification
remain open. No source-audit completion is claimed beyond section 16.

Page audits retain extraction fingerprints, item lists, candidate exclusions,
and narrative scope. The 263 exclusions retain provenance and links to curated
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

1. Continue the page-by-page audit at section 17, well ordering (printed 66,
   PDF 74), followed by transfinite recursion.
2. Finish the inventory through section 25, audit front matter and index, and
   resolve open source issues before implementing book proofs.
3. Implement and verify the selected first-order calculus and soundness theorem,
   then formalize the source in dependency order, including definitions and
   conservative encoding bridges. Maintain both Lean and source-axiom audits.
4. Run full-book acceptance only after all source and proof work is complete.

There is no established external blocker. Substantial source audit and proof
work remains; this checkpoint does not claim complete coverage of the book.
