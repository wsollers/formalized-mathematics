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

Sections 1.1-1.3 have been reviewed against PDF images 15-28. The thirteen
pages PDF 15-27 are fully audited; PDF 28 is audited through line 36.
`opening_audit.json` and `section1_3_audit.json` record paragraph accounting and
scope decisions. Definitions, defining properties, laws, examples, exercises
and representation claims have source records. Inventory completion is distinct
from proof completion: Section 1.3 has 68 verified entries among 70 inventoried.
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

## Real-number background provenance

The three real-order examples on PDF 24-25 use the repository's constructed
Landau Chapter IV real numbers through `ChapterIV.Dedekind`, including the
order definitions, trichotomy, transitivity and existence of a larger real.
The bridge is in `Section1_3/RealOrder.lean`; REPRESENTATION.md records the
precise carrier and relation. Imported proofs are included in the transitive
axiom check, while source coverage remains specific to Kaplansky.

The extended-real definition and completeness claim on PDF 25 are implemented
in `Section1_3/ExtendedReals.lean`. The real supremum bridge uses Landau
Chapter IV theorem 205 (Dedekind partition boundary) and `real_order_dense`;
all empty-set and unbounded-set cases are handled in the extended carrier.

The rational-interval example was rechecked against PDF 25-26: the interval
is inclusive, 0 <= x <= 2, and the subset is exactly x squared < 2.
`Section1_3/RationalInterval.lean` implements it using the constructed
Landau Chapter II rational classes and Chapter III square-root cut. The
specific cut's irrationality is derived using `squareRootCut_square` and
`nat_square_ne_twice_square`, rather than an existential irrational witness.

The general Boolean representation passage on PDF 27 was visually rechecked.
It requires identification with a subcollection of a powerset, not necessarily
a full powerset; only finite unions and intersections are claimed here.
`Section1_3/BooleanFilters.lean` supplies operation-preserving filter tools
but does not yet prove identification, so the source review retains its
unproved status.
