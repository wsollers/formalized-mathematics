# Halmos: Naive Set Theory

Sections 1-20 source-audit checkpoint, 2026-12-10. **The book is not formalized.**

| Measure | Count |
|---|---:|
| Librarian pages retrieved and fingerprinted | 112 / 112 |
| Section starts located | 25 / 25 |
| Named source axioms located | 8 |
| Additional temporary set-existence assumption | 1 |
| Named results located | 7 |
| Active inventory entries, including remaining candidates | 778 |
| Reviewed mathematical items | 652 |
| Remaining entries with located status | 126 |
| Unclassified prose candidates | 114 |
| Excluded duplicate/explanatory candidates, with reasons | 327 |
| Completed source page audits | 80 / 112 |
| Implemented book declarations | 0 |
| Verified book declarations | 0 |

Sections 1-20 (printed 1-80, PDF 9-88) now have a page-by-page inventory of
statements, definitions, axioms, notation and exercises. PDF 9 and 15 were
text-reviewed; the other completed pages were checked against their images.

This increment adds 57 reviewed items in sections 19-20: finite iterations
beyond Omega, the substitution scheme, ordinal definitions and successors,
ordinal comparison, sets of ordinals, the Burali-Forti argument, and the counting
theorem. All eight named source axioms now have reviewed statements.

The substitution axiom remains a scheme over encoded sentences with parameters.
The motivating fiber-membership relation, the function collecting fibers, and
the later successor sequence are distinct objects. Counting records the union
of singleton fibers and the construction of an ordinal from predecessor
representatives, making the source's abbreviated induction step explicit.

Ordinal order is intrinsic membership after a representation bridge. Every
set of ordinals has a supremum, but no universal ordinal carrier is introduced.
The source's limit numbers are transfinite ordinals without an immediate
predecessor; zero is excluded. See DOMAIN_AUDIT.md.

The ordinal-arithmetic preview, including epsilon_0, awaits exact dependencies
from section 21. The assertion that earlier axioms are insufficient is retained
as an open metatheoretic obligation, not adopted as an assumption. The earlier
power-law exercise scope and final-section CH/GCH classification also remain
open. No source-audit completion is claimed beyond section 20.

Page audits retain extraction fingerprints, item lists, candidate exclusions,
and narrative scope. The 327 exclusions retain provenance and links to curated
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

1. Continue the page-by-page audit at section 21, ordinal arithmetic (printed
   81, PDF 89), and bind the earlier arithmetic preview to exact definitions.
2. Finish the inventory through section 25, audit front matter and index, and
   resolve open source issues before implementing book proofs.
3. Implement and verify the selected first-order calculus and soundness theorem,
   then formalize the source in dependency order, including definitions and
   conservative encoding bridges. Maintain both Lean and source-axiom audits.
4. Run full-book acceptance only after all source and proof work is complete.

There is no established external blocker. Substantial source audit and proof
work remains; this checkpoint does not claim complete coverage of the book.
