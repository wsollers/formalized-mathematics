# Halmos: Naive Set Theory

Sections 1-21 source-audit checkpoint, 2026-12-10. **The book is not formalized.**

| Measure | Count |
|---|---:|
| Librarian pages retrieved and fingerprinted | 112 / 112 |
| Section starts located | 25 / 25 |
| Named source axioms located | 8 |
| Additional temporary set-existence assumption | 1 |
| Named results located | 7 |
| Active inventory entries, including remaining candidates | 806 |
| Reviewed mathematical items | 705 |
| Remaining entries with located status | 101 |
| Unclassified prose candidates | 89 |
| Excluded duplicate/explanatory candidates, with reasons | 341 |
| Completed source page audits | 85 / 112 |
| Implemented book declarations | 0 |
| Verified book declarations | 0 |

Sections 1-21 (printed 1-85, PDF 9-93) now have a page-by-page inventory of
statements, definitions, axioms, notation and exercises. PDF 9 and 15 were
text-reviewed; the other completed pages were checked against their images.

This increment adds 53 reviewed items in section 21: tagged disjoint copies,
well-order sums and products, ordinal addition and multiplication, power
recursion, all displayed arithmetic laws, and explicit counterexamples to
commutativity, right distributivity, and the power-of-product law.

The ordinal-arithmetic preview now names the exact reviewed operations.
Epsilon_0 is specified as the supremum of the finite tower sequence beginning
at 1 and repeatedly applying omega exponentiation. These bindings resolve the
source-scope issue; the constructions and arithmetic identifications are not
proved in Lean yet.

The power sketch requires a zero-base qualification: its literal limit formula
would include 0^0=1, contradicting the stated positive-exponent zero law.
The registered definition treats zero separately and uses the supremum formula
for nonzero bases. Power-history existence also remains an explicit proof
obligation; no set of all ordinals is used as a recursion codomain. Ordinal
powers and function sets have separate definitions. See DOMAIN_AUDIT.md.

All eight named source axioms have reviewed statements. Open scope issues are
the earlier unenumerated natural power-law exercise, substitution-necessity
metatheory, and final-section CH/GCH classification. No source-audit completion
is claimed beyond section 21.

Page audits retain extraction fingerprints, item lists, candidate exclusions,
and narrative scope. The 341 exclusions retain provenance and links to curated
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

1. Continue the page-by-page audit at section 22, the Schroder-Bernstein
   theorem (printed 86, PDF 94), followed by countable sets.
2. Finish the inventory through section 25, audit front matter and index, and
   resolve open source issues before implementing book proofs.
3. Implement and verify the selected first-order calculus and soundness theorem,
   then formalize the source in dependency order, including definitions and
   conservative encoding bridges. Maintain both Lean and source-axiom audits.
4. Run full-book acceptance only after all source and proof work is complete.

There is no established external blocker. Substantial source audit and proof
work remains; this checkpoint does not claim complete coverage of the book.
