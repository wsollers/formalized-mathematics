# Source and inventory policy

The authoritative local source is **SRC-000402**, Irving Kaplansky,
*Set Theory and Metric Spaces*, Allyn and Bacon, 1972. Title and copyright
information occur on PDF pages 3 and 4. This is a standalone formalization
project; using Librarian does not import LRA governance.

- PDF: `D:\Readings\Sources\Analysis\Metric Spaces\Set Theory and Metric Spaces - Kaplansky.pdf`
- SHA-256: `ed6b85f0e33430dd1d68644a4020fff532a00290f6efd4f7d033499851155bd1`
- 154 PDF pages. Main text: printed 1-114, PDF 15-128; appendices: printed
  117-132, PDF 131-146; bibliography and index follow.

The PDF hash matches the source catalog. All 154 pages were retrieved through
Librarian's local `list_books`, `contents`, and `read_page` operations with a
read-only SQLite connection. No library ingestion or reindexing was performed.

The external cache used on 2026-12-10 is
`C:\Users\wsoll\.codex\visualizations\2026\12\10\01a26260-375c-7c71-b135-00269021a5f5\source-cache\SRC-000402.json`.
PDFs, page renders, and extracted book text stay outside Git.

## Reproduction

```powershell
& F:\repos\librarian\.venv\Scripts\python.exe scripts/read_kaplansky.py `
  --librarian F:\repos\librarian --output C:\external-cache\SRC-000402.json
& F:\repos\librarian\.venv\Scripts\python.exe scripts/inventory_kaplansky.py `
  C:\external-cache\SRC-000402.json
```

Retrieval does not constitute review. The manifest retains each page's extraction
fingerprint and audit status. Source locations are one-based PDF pages and
Librarian line numbers. Main-text printed page numbers are PDF page minus 14.
Librarian's original page labels are retained separately: PDF 7-12 are printed
vii-xii, despite being returned as 1-6. Its section-offset table also places 1.1
and 1.2 on contents pages and several other headings on the following page.
The inventory uses actual body headings, with line precision where a section
begins below exercises from the preceding section.

## Numbering and status

The numbered-heading pass locates Theorems 1-79 and Lemmas 1-2. The appendix
theorem at PDF 132 is unnumbered; it is **not** Theorem 80. Definitions headed
DEFINITION are unnumbered. Local equation and exercise labels are retained
with their section context and must never be promoted into global theorem
numbers. Proposed Lean namespaces include `Section2_1.theorem_1`; every
numbered result must have a direct PascalCase `abbrev` alias.

Synthetic identifiers use section, kind, PDF page, and line; manually split
items also have an order suffix. These are project identifiers, not Kaplansky's
numbering. A candidate's identifier remains stable after classification.

`reviews.json` holds curated overlays, `additions.json` holds manually located
items, `page_reviews.json` holds page audit states, and `supporting.json` will
register implementation helpers. Regeneration preserves these files. Prose
keyword matches are candidates only: false positives, duplicates, omitted
definitions, and multiple notions in one paragraph still require review.
The exercise pass locates top-level labels; subparts and definitions embedded
in exercises must also be audited before completion.

Statuses:

- `located`: passage found; not a reviewed mathematical inventory entry.
- `inventoried`: statement, source location, names, and dependencies reviewed.
- `implemented`: declaration and alias written, awaiting current verification.
- `verified`: compiler and axiom audit succeeded for the implementation.

All 154 PDF pages have been audited against page images as of 2026-12-11.
The section audits cover every section through 6.3 and Appendixes 1–3;
`coverage/book_audit.json` accounts for the front matter, blank pages,
bibliography and index. All candidates are classified or excluded with reasons.
Inventory completion is distinct from proof completion: 891 of 893 source
items have the separate book audit. The counterexample on printed p. 126
(PDF 140:16) has a supplied proof; the classification theorem at line 14
remains open in `coverage/issues.json`.
`exclusions.json` records reviewed duplicate candidates and nonmathematical
prose, with reasons; excluded items cannot also have review overlays.

On 2026-12-10 the user explicitly authorized formalizing audited sections while
continuing the rest of the source audit. This replaces the earlier whole-book
inventory prerequisite. The remaining book inventory is still open.

## Domain issues

The recorded metric and order nonemptiness issues are resolved at the statement level in
`DOMAIN_AUDIT.md`, after checking the relevant page images and surrounding
definitions. Empty metric spaces remain allowed. Attainment, product converses,
fixed points, and second-category conclusions have explicit corrections attached
to their source entries. Conditional completeness uses nonempty bounded subsets;
complete lattices include bounds of the empty subset. Those metric theorems
are not yet implemented. A resolved
issue is not proof verification, nor a claim that the rest of the book has no
undiscovered domain issues.

## Mathlib restart

The owner-directed purge and pinned dependency are recorded in PROGRESS.md.
The reviewed Section 1.1 items now use Mathlib notions and proofs, with
`mathlib_reference` recording the relevant existing declaration when used.
`proof_origin` distinguishes direct citations/aliases from local arguments.
Source identifiers, summaries, dependencies and completed audit decisions
remain unchanged. The mixed-depth empty-set example uses Mathlib ZFSet.

Section 1.2 now has 57 verified entries using the existing audited summaries.
The arithmetic exercise and all separately inventoried subparts are included.
Mathlib references were checked in Lean. Powersets in the ring exercise are
`Set A`, where A is the subtype of elements of the ambient set; the ring unit
is `Set.univ` of that subtype, namely A itself. The relative complement and
empty-index corrections from the audit are retained.

The initial 46 Section 1.3 entries are verified with Mathlib. Historical
planned names such as `PartialOrderData` are transparent aliases to existing
Mathlib classes, not custom replacements. The powerset results state the
actual inclusion-order properties; reals use Mathlib `Real` and extended
reals use `EReal`. The finite-lattice bound theorem assumes only a lattice
and a nonempty finite subset, not a complete-lattice instance. No additional
page audit was needed for this already-reviewed section.

Section 1.3 is now fully verified (70 entries, including 16 exercises), with
one supporting finite chain-coloring theorem. The finite enumerations use
ordinary Mathlib PartialOrder/Lattice structures and OrderIso; their generated
certificates use kernel decide. Hall matching and Rado selection prove the
finite and infinite width results, while Mathlib height proves the height
partition. Existing Section 1.3 source decisions were preserved.

Section 1.4 was audited against PDF images 28–32 and is fully verified
(45 entries, including every part of all 19 exercises). Duplicate prose
candidates are tied to their parent exercises. Positive periods, nonempty
constant-map domains, and empty indexed intersections are recorded in the
domain audit. All Mathlib references were checked by Lean.

Section 1.5 was audited against PDF images 33–34: 18 reviewed entries.
The generated-equivalence-relation proof of Exercise 5 uses Mathlib setoids
and partitions. Partition blocks are nonempty; the ambient type may be empty.
Exercise 1's informal kinship/friendship prompts are recorded with their
interpretation limit; no unstated social predicates are introduced.

Section 2.1 was audited against PDF images 35–41 (34 entries). Theorems 1–5
and the first six exercises are verified. Its algebraic examples include the
three displayed polynomial identities, and the coefficient-bound result
proves finiteness under degree and individual coefficient bounds. Historical
transcendence discussion and proof-only enumeration notation are accounted
for in section2_1_audit.json. Page 41 remains in progress because Section 2.2
starts there. Degenerate dense-order counterexamples are in DOMAIN_AUDIT.md.

All 34 Section 2.1 entries are now verified, including every starred exercise.
The remaining proofs use Mathlib order isomorphisms, rational intervals,
cardinal complement lemmas and convergent rational sequences. There are no
new supporting declarations in this section.

Section 2.2 was audited against PDF images 41–45: 27 entries are verified.
The semantic paradoxes are stated as contradictions between explicit
propositions or relations; Russell’s argument also uses Mathlib ZFSet.
All five exercises use Mathlib cardinality and real interval definitions.
Page 45 remains in progress because Section 2.3 begins there.

Section 2.3 was audited against PDF images 45–54: 34 reviewed entries.
The first 27 entries are verified, including Theorems 7–11 and Zorn’s lemma.
Cycle decomposition statements are retained as independent source claims;
local partial-bijection notation within Theorem 10 is recorded as proof prose.
Page 54 remains in progress for Section 2.4.

All 34 Section 2.3 entries are verified. The general cycle decomposition
uses the generated equivalence relation and Mathlib partitions. Exercise 1
combines the positive translation cases in one theorem quantified over every
positive step, treats signed integer steps including zero, and gives the
odd-part conjugacy for doubling. All starred exercises are proved.

Section 2.4 is audited against images 54–55 and fully verified (nine entries).
The audit recovered both exercises missing from the initial inventory.
Theorem 12 partitions by fibers of a product equivalence; Exercise 2 uses
real half-lines independently of Theorems 13 and 14.

Section 2.5 is audited against images 55–58 and fully verified (nine entries).
The extension obstruction is proved for any nonempty smaller complement,
covering both warnings in the source. Division includes all zero/finite cases.
The explicitly out-of-scope continuity and Peano-curve aside is documented
as external historical context rather than a developed result of this book.

Section 2.6 is audited against images 58–62 and fully verified (30 entries).
All eleven exercises and all table entries are included. DOMAIN_AUDIT records
the positive-exponent restriction and the transposed labels in Exercise 11.
The fixed-size-subset proof uses function graphs and includes cardinal zero.
This completes the audited Chapter 2 inventory with no deferred exercises.

Section 3.1 audit covers PDF 63–69 (printed 49–55) through Exercise 11.
All 27 retained entries have reviewed statements. Seven prose candidates
are transitions, duplicate definitions, or proof-local constructions. Five
missed claims/definitions are restored, including the rational two-block
example and finite factorial count. Theorems 17–23 and four definition
aliases pass the build and axiom audit; remaining claims and exercises are open.

Section 3.1 now has all five prose claims/examples and Exercises 1–9
verified. The finite-union exercise includes an explicit infinite-union
counterexample. The two remaining starred exercises are still in progress.

Section 3.1 is complete: all 27 items, Theorems 17–23 and all eleven
exercises are verified. All four starred exercises have proofs.

Section 3.2 is image-audited through PDF 72 line 27. Its 32 retained items
include the ordinal examples, aleph and limit-cardinal observations, induction,
recursion, and all four exercises. The first sixteen entries, including
Theorems 24–25, are verified. The universe lift and source notation
conventions are explicit in DOMAIN_AUDIT.

Section 3.2 is complete: all 32 items and all four exercises are verified.
The epsilon-zero tower limit and countability, positive limit ordinals and
cardinals, first uncountable ordinal, transfinite recursion, and all three
starred exercises are included without deferral.
