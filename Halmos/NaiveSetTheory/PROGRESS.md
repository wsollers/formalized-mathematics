# Halmos: Naive Set Theory

Source-inventory checkpoint, 2026-12-10. **The book is not formalized.**

| Measure | Count |
|---|---:|
| Librarian pages retrieved and fingerprinted | 112 / 112 |
| Section starts located | 25 / 25 |
| Named source axioms located | 8 |
| Additional temporary set-existence assumption | 1 |
| Named results located | 7 |
| Total inventory entries, including heuristic candidates | 656 |
| Reviewed items | 31 |
| Remaining entries with located status | 625 |
| Unclassified prose candidates | 584 |
| Exhaustively audited pages | 0 / 112 |
| Implemented book declarations | 0 |
| Verified book declarations | 0 |

The 31 opening reviews cover primitive membership, equality, extension,
inclusion and its properties, specification, the Russell subset argument,
the temporary existence assumption, the empty set, pairing, and singletons.
They have source locations, proposed declaration/alias names, and dependency
IDs. Six source pages have an in-progress audit. This is neither a complete
audit of sections 1-3 nor an exhaustive count of all mathematical statements.

The 656 entries include broad keyword matches, duplicates, and passages needing
splitting; the number must not be interpreted as 656 distinct theorems.
Many displayed formulas are still absent. No globally numbered theorem series
has been invented. The source text and PDF stay outside Git.

## Validation

- Lean 4.32.1 repository build and Halmos import audit passed.
- All 13 Halmos checker regression tests passed.
- All 13 shared checker tests and 8 Kaplansky checker tests passed.
- Full-book acceptance correctly fails: the inventory, page audit, source
  issues, classification, and implementations are incomplete.
- Root README remains empty.

The compiler audit verifies zero book declarations at this checkpoint. Its
successful build demonstrates only the entry point and checking infrastructure.
See BUILD.md for exact reproduction commands.

## Remaining work

1. Audit every page, splitting definitions, claims, exercises, and subparts;
   reconcile candidates and add displayed/implicit statements. Preserve
   original names, section numbers, and printed/PDF/line references.
2. Complete the representation and sentence-scheme decisions recorded in
   REPRESENTATION.md and coverage/issues.json. Review CH/GCH and the historical
   consistency discussion without inventing a theorem or assuming a conjecture.
3. Implement in dependency order after the complete source inventory. Prove
   representation bridges, compile each increment, check aliases and axiom
   dependencies, and update honest coverage counts.
4. Run full-book acceptance only after all source and implementation work.

There is no established external blocker. Substantial source audit and proof
work remains. Concurrent Landau and Kaplansky edits belong to their own chats.
