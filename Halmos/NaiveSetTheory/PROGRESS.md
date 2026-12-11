# Halmos: Naive Set Theory

Source audit and early-axiom encoding checkpoint, 2026-12-10. **The book is not formalized.**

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
| Implemented book declarations | 0 |
| Verified book declarations | 0 |
| Verified supporting logic declarations | 47 |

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
47 verified helpers. The first five named source axioms now have encoded formulas and
proved semantic bridges. Source-instance tracing and pruning are checked.
Infinity, Choice, Substitution, and conservative definition extensions remain
unimplemented. See REPRESENTATION.md for the proof obligations.

The current increment adds 24 verified helpers: exact source-occurrence lists,
proof-preserving theory pruning, soundness using only those occurrences,
semantic encodings of Extension, Specification, Pairing, Unions and Powers,
and a restricted source-instance register. The source's weaker containing-set
forms and specification free-variable convention are preserved. Source entries
link their encoding bridges but remain inventoried, not claimed proved.

## Validation

- Lean 4.32.1 repository build and Halmos import audit passed.
- All 21 Halmos checker regression tests passed after removing a test fixture's
  assumption that a located item always remains in the live inventory.
- All 858 dependency entries were checked for cycles; none were found.
- Full-book acceptance correctly fails for unfinished source scope and proofs.
- Root README remains empty; source text and PDF images remain outside Git.
- Changes are confined to Halmos files and its dedicated regression test.
- All 47 logic helper declarations pass the compiler axiom audit.

The compiler audit verifies 47 supporting logic declarations and zero book
declarations. The soundness proof covers every inference constructor; concrete
models additionally refute empty-theory contradiction and capture-unsafe
generalization. These checks do not prove source-theory consistency. The verification checkpoint
records the current manifest hash. See BUILD.md for reproduction commands.

## Next work

1. Specify the two remaining metatheoretic claims with explicit theories and
   hypotheses; settle the final source-inventory acceptance scope.
2. Encode Infinity, Choice and Substitution, integrate source declarations
   with the checked register, and add syntactic substitution/closedness machinery.
   Then formalize source statements and conservative definitions in dependency
   order. Maintain both Lean and source-axiom audits.
3. Run full-book acceptance only after all source and proof work is complete.

There is no established external blocker. Substantial proof work remains.
