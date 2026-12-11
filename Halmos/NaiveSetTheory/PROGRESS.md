# Halmos: Naive Set Theory

Mutual inclusion and empty-set proofs checkpoint, 2026-12-10. **The book is not formalized.**

| Measure | Count |
|---|---:|
| Librarian pages retrieved and fingerprinted | 112 / 112 |
| Section starts located | 25 / 25 |
| Named source axioms reviewed | 8 |
| Additional temporary set-existence assumption | 1 |
| Named results reviewed | 7 |
| Reviewed mathematical items | 858 |
| Remaining entries with located status | 0 |
| Unclassified prose candidates | 0 |
| Excluded duplicate/explanatory candidates, with reasons | 400 |
| Completed source page audits | 112 / 112 |
| Open source metatheory issues | 2 |
| Implemented source entries (including verified) | 22 |
| Verified source entries | 22 |
| Of these: book theorem derivations | 9 |
| Of these: axioms, definitions and primitive/notation entries | 13 |
| Verified supporting declarations | 134 |

The preceding source increment added 85 reviewed items in sections 24-25
and audited the front matter and index. All 25 sections now have page-level accounting. PDF 9 and
15 were text-reviewed; all other pages were checked against their images.

The final arithmetic exercises preserve explicit nonzero corrections. Cardinal
construction dependencies precede arithmetic without circularity. Indexed
operations retain Choice and empty-index cases; cardinal and ordinal powers
remain separate. The permutation and countably infinite subset exercises have
finite/infinite classifications, and the earlier self-injection comparison
now has concrete cardinal dependencies. See DOMAIN_AUDIT.md.

The open-ended natural power exercise now has a finite project-selected scope.
CH and GCH are conjecture propositions, not additional axioms or proved results.
Two metatheoretic claims still require precise formal scope: insufficiency of
earlier axioms for Substitution's motivating construction, and relative
consistency of CH. The full-source-inventory acceptance flag remains false
until these issues are settled, even though every page has been accounted for.

Page audits retain fingerprints, item lists, exclusions, and narrative scope.
The 400 exclusions do not count as verified mathematics. Completed page audits
certify source accounting, not proof completion or complete dependency analysis.

The chosen representation is explicit first-order syntax and derivations from
registered source axioms, preserving untyped membership and sentence schemes
without adding Foundation or unrestricted comprehension. The first logic module now implements syntax, interpretation,
capture-safe variable substitution, classical deduction and soundness, with
134 verified helpers. All eight named source axioms and the temporary existence
statement now have source-specific declarations and direct aliases. These are
encoded formula data, not global Lean axioms. Membership, equality, inclusion,
and proper inclusion also have source declarations with semantic bridges.

Nine book theorems now have independently stated formulas and explicit checked
derivations: the three equality laws; reflexivity, transitivity and antisymmetry
of inclusion; equality iff mutual inclusion; and existence and uniqueness of
the empty set. The first five use no source axioms. Antisymmetry, the mutual-
inclusion equivalence, and empty-set uniqueness each use exactly Extension.
Empty-set existence uses exactly one Specification instance with condition
`x != x`; its arbitrary ambient set comes from nonempty-domain logic.

The current increment adds context weakening and derived existential
introduction/elimination. All four proof transformations have checked source-
occurrence preservation laws. Existential elimination shifts both context and
conclusion under the witness, preventing it from escaping its scope. No new
inference constructor or global Lean axiom was introduced.

The 22 verified source entries comprise nine theorem derivations and 13
axiom/definition/primitive/notation entries. This count does not mean that the
nine recorded axioms were proved from set theory: eight are registered source
principles, and the temporary existence item is additionally derived in logic.
The empty-set constant and later conservative definitions remain outstanding;
existence and uniqueness have been proved before introducing that constant.

## Validation

- Lean 4.32.1 repository build and Halmos import audit passed.
- All 23 Halmos checker regression tests passed, including rejection of
  verified theorems lacking independent statements or source-use audit helpers.
- All 858 dependency entries were checked for cycles; none were found.
- Full-book acceptance correctly fails for unfinished source scope and proofs.
- Root README remains empty; source text and PDF images remain outside Git.
- Changes are confined to Halmos files and its dedicated coverage checker/tests.
- All 156 source/supporting declarations pass the compiler axiom audit.

The compiler audit verifies 134 supporting declarations and 22 source entries,
plus all 22 direct source aliases. The soundness proof covers every inference constructor; concrete
models additionally refute empty-theory contradiction and capture-unsafe
generalization. These checks do not prove source-theory consistency. The verification checkpoint
records the current manifest hash. See BUILD.md for reproduction commands.

## Next work

1. Specify the two remaining metatheoretic claims with explicit theories and
   hypotheses; settle the final source-inventory acceptance scope.
2. Introduce the empty set through a checked conservative definition, then
   continue exact-pair and related set constructions. Finish the remaining
   earlier source entries and add substitution/closedness machinery as needed.
   Then formalize source statements and conservative definitions in dependency
   order. Maintain both Lean and source-axiom audits.
3. Run full-book acceptance only after all source and proof work is complete.

There is no established external blocker. Substantial proof work remains.
