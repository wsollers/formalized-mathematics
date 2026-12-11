# Kaplansky formalization progress

Status on 2026-12-10: **opening source audit complete; formalization begun**.
The user authorized section-by-section proofs while the remaining book audit
continues, replacing the earlier whole-book inventory prerequisite.

## Verified work

- Sections 1.1 and 1.2 have complete source inventories, including definitions,
  displayed equations, mathematical example claims, exercises and their subparts.
  See `coverage/opening_audit.json` for paragraph accounting.
- Eight pages (PDF 15-22) are fully audited. PDF 23 is audited through line 18;
  seven pages total have partial audits. The other pages remain pending.
- **59 source entries and two implementation helpers are verified**. The audit
  checks 120 constants including aliases.
- Implemented: membership, empty and singleton sets, inclusion and powersets;
  extensionality and inclusion laws; binary and indexed set operations;
  relative complementation; all displayed Section 1.2 equations; Exercises
  1.1.1-2 and 1.2.1-2, 4-5, 7-8, and 9(a).
- Numbered book theorem coverage is still **0/79**: the book's first numbered
  theorem is in Chapter 2. Section 1.2 equation labels are not theorem numbers.
- No proof placeholders or custom axioms. The compiler reports only standard
  `propext`, `Quot.sound`, and `Classical.choice`, explained in REPRESENTATION.md.

## Source and domain audit

All 154 pages were retrieved from authoritative source SRC-000402. The manifest
has 635 entries: 59 verified, 25 inventoried, and 551 merely located. Candidate
counts are not counts of distinct mathematical obligations or proof completion.
Sixteen repeated or nonmathematical candidate passages were explicitly excluded
with reasons rather than silently dropped.

The recorded metric nonemptiness issue is **resolved at the statement level**.
DOMAIN_AUDIT.md retains empty metric spaces and gives explicit corrections for
Theorems 68, 69, 76, 77 and 79, with counterexamples to the unrestricted claims.
Theorem 77 retains its printed real k < 1 condition via max(k,0). The affected
metric proofs remain unimplemented. No claim is made that all domain issues
in the unaudited remainder of the book have been discovered.

## Remaining work

1. Finish opening numerical and cardinality exercises and examples, including
   mixed-depth finite sets and the Boolean-ring construction in Exercise 1.2.9(b).
2. Audit Section 1.3 next, then the remaining chapters and appendices; continue
   splitting prose definitions, claims, and exercise subparts. Complete statements,
   aliases, dependency lists and domain review before implementing each section.
3. Formalize in dependency order, retaining explicit source corrections. Pin
   compatible mathlib if introduced; the current proofs use Lean core only.
4. Keep compiling and auditing coherent increments. Full-book acceptance must
   continue to fail until all source and proof obligations are complete.

## Validation

- Kaplansky target build and declaration/alias/transitive-axiom audit passed:
  61 declarations, 120 constants including aliases.
- Nine Kaplansky checker tests and 13 shared/Landau checker tests passed.
  The new compiler regression checks that an unrelated broken book cannot
  contaminate this book's build or source fingerprints.
- A separate live Landau coverage check encountered concurrent, unregistered
  Chapter IV multiplication/division declarations. Those files were not changed
  for this task; no current whole-repository verification is claimed.
- Full-book acceptance failed as expected: unfinished inventory, page audit,
  576 unverified source entries, and unclassified prose remain.
- Root README remains empty; PDFs, extracts, and renders remain outside Git.
