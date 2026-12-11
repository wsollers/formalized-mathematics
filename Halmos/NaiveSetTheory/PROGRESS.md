# Halmos: Naive Set Theory

Sections 1-13 source-audit checkpoint, 2026-12-10. **The book is not formalized.**

| Measure | Count |
|---|---:|
| Librarian pages retrieved and fingerprinted | 112 / 112 |
| Section starts located | 25 / 25 |
| Named source axioms located | 8 |
| Additional temporary set-existence assumption | 1 |
| Named results located | 7 |
| Active inventory entries, including remaining candidates | 708 |
| Reviewed mathematical items | 397 |
| Remaining entries with located status | 311 |
| Unclassified prose candidates | 287 |
| Excluded duplicate/explanatory candidates, with reasons | 221 |
| Completed source page audits | 53 / 112 |
| Implemented book declarations | 0 |
| Verified book declarations | 0 |

Sections 1-13 (printed 1-53, PDF 9-61) now have a page-by-page inventory of
statements, definitions, axioms, notation and exercises. PDF 9 and 15 were
text-reviewed; the other completed pages were checked against their images.

This increment adds 166 reviewed items in sections 9-13: indexed families,
products, inverse images, composition, successor sets, natural numbers,
induction, recursion, arithmetic, order, equinumerosity and finite cardinality.
Original exercise and Peano labels are retained. Formula omissions and
extraction-order problems have explicit source notes and dispositions.

The partial-product projection claim now includes its exact surjectivity
condition, with an empty-factor counterexample. Intersection identities retain
nonempty index conditions. The five Peano properties are derived statements,
not additional source axioms; recursion records both totality and uniqueness
obligations. Finite function-set cardinality preserves the domain/exponent
orientation and the empty cases. See DOMAIN_AUDIT.md.

The opening power-set cardinality exercises now reference the reviewed
finite-set, cardinality and natural-power definitions. The source's request
to discover properties of powers is not enumerated; its exercise scope remains
explicitly open. The order-prefix exercise and CH/GCH classification also
remain open.

Page audits retain extraction fingerprints, item lists, candidate exclusions,
and narrative scope. The 221 exclusions retain provenance and links to curated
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

1. Continue the page-by-page audit at section 14, order (printed 54, PDF 62).
   Resolve the earlier order-prefix exercise using its source definitions.
2. Finish the inventory through section 25, audit front matter and index, and
   resolve open source issues before implementing book proofs.
3. Implement and verify the selected first-order calculus and soundness theorem,
   then formalize the source in dependency order, including definitions and
   conservative encoding bridges. Maintain both Lean and source-axiom audits.
4. Run full-book acceptance only after all source and proof work is complete.

There is no established external blocker. Substantial source audit and proof
work remains; this checkpoint does not claim complete coverage of the book.
