# Source and inventory policy

Authoritative source: **SRC-000486**, Paul R. Halmos, *Naive Set Theory*,
Springer reprint, copyright 1974 (PDF pages 4-5). The local source catalog
and the actual PDF agree on SHA-256:
`2104a182955cd30a1662346eb9d7e86c45199995d75fdd67a06242b8f37a7bbe`.

PDF: `D:\Readings\Sources\Foundations\Set Theory\Naive Set Theory - Halmos.pdf`.
All 112 pages were retrieved with Librarian's `list_books`, `contents`, and
`read_page` operations over a read-only SQLite connection. No library mutation
or ingestion was performed. This project is independent of LRA governance.

External cache:
`C:\Users\wsoll\.codex\visualizations\2026\12\11\01a26283-98a2-78c0-a976-9727ef4c8a7c\source-cache\SRC-000486.json`.
PDFs, page renders, and extracted text remain outside Git.

The body is printed pages 1-102, PDF pages 9-110. PDF page minus eight gives
the printed page. The index begins at Librarian line 31 on PDF 110, not PDF
111 as the contents range suggests. Front matter page labels are left unknown
except the preface (v-vi) and contents (vii). Locations use one-based PDF pages
and Librarian line numbers; the manifest retains original Librarian labels and
SHA-256 fingerprints of every retrieved page.

## Identifiers and review

Halmos's 25 section numbers are original. The statement IDs are synthetic:
`S01.axiom.P010L035`, for example, means section 1, axiom, PDF 10, line 35.
An `O02` suffix distinguishes another statement beginning on the same line.
Named axioms and results retain their original titles. They must not be
assigned invented theorem numbers. Local equation labels and exercise
subparts are not global statement numbering.

The generator locates eight named axioms and seven named results, exercises,
and heuristic prose candidates. This is not an exhaustive theorem inventory.
It misses displayed formulas, implicit definitions, and some inline results;
one candidate may contain several items or duplicate another passage.
The temporary set-existence assumption is tracked separately as an additional
axiom item, not promoted to one of the eight named axioms.

Curated overlays live in `coverage/reviews.json`; additions, page audit states,
implementation helpers, and source issues each have separate JSON registers.
Overlays preserve source identity. Synthetic candidate IDs remain stable when
their mathematical kind is refined. Every reviewed source item receives a
descriptive PascalCase alias name and explicit dependency IDs.

Statuses distinguish `located`, `inventoried`, `implemented`, and `verified`.
Retrieval does not constitute review, and an inventory entry is not a proof.
The page-by-page audit now covers all 112 PDF pages, including all 25 body
sections, front matter and index. PDF 9 and 15 were text-reviewed; all other
pages were checked against images. `coverage/page_audits.json` records scope,
fingerprints, item IDs, and excluded candidate IDs for each completed page.
There are 858 reviewed items (836 inventoried and 22 verified), with no remaining
located/prose candidates. Verified source entries include nine theorem
derivations; axioms and definitions are counted separately in PROGRESS.md.

The natural power-law exercise now has an explicit project-selected finite
scope; the self-injections comparison has finite and infinite cases and bound
cardinal dependencies. CH/GCH are proposition definitions, not source axioms
or asserted theorems. Two source metatheory issues remain: the necessity of
Substitution and relative consistency of CH. Until their formal scope is
settled, the full-source-inventory acceptance flag remains false despite
completed page accounting. The first source declarations and theorem derivations are now implemented;
full-book proof completion is not claimed.

`coverage/exclusions.json` retains 400 duplicate or explanatory candidate
dispositions with reasons and links to the curated items. Exclusions are not
verified statements. The generator rejects exclusions of named axioms/results
and reviewed statements; the checker rejects completed pages lacking matching
audit evidence or still containing candidates.

The formula asserting that the intersection of the power set is empty on
printed page 21 is absent from the text layer. Its image-reviewed entry uses
the preceding line as its source anchor and explains the omission.

The full source audit precedes book formalization, following the earlier
Landau and Kaplansky workflow. See REPRESENTATION.md for domain constraints.

The sections 6-8 audit preserves original exercise subparts (i)-(iii) as
`original_subpart`, not global statement numbers. DOMAIN_AUDIT.md records
empty-set corrections and the scope of graph functions and projection maps.
