# Source access and inventory policy

Source access is blocked as of 2026-12-11. No edition, source identifier,
PDF hash, page count, chapter structure, or statement count has been established.
Dag Prawitz, *Natural Deduction* identifies the requested work, not a reviewed copy.

Read-only searches performed:

- Librarian at `F:\repos\librarian`, using `config/local.toml` and its
  `list_books` operation: filters `Prawitz` and `Natural Deduction` each
  returned zero books.
- `F:\Readings\librarian\librarian.sqlite`, opened with SQLite `mode=ro`:
  the full `books` table (including books absent from `index_state`) returned
  zero matches for Prawitz in title, author, or path, or natural followed by
  deduction in title or path.
- `F:\repos\lra-source-profiles\data\source-manifest.yaml`: no case-insensitive
  match for Prawitz or natural deduction.
- Filename searches under `D:\Readings` and
  `F:\Readings\librarian\originals`: no matching filename. A separate search
  of `D:\Readings\Sources`, `D:\Readings\Hold`, `D:\Readings\intake`, and
  the originals directory also checked space, underscore and hyphen separators.
- Librarian's local pagemaps, config, and documentation: no matching reference.

These searches do not prove the book is absent under an unrelated filename.
What is missing is an identifiable, readable source copy, including title and
edition pages and the complete mathematical body. A local PDF path or an
existing Librarian source ID would resolve the location problem. No corpus,
source PDF, or index was changed. No source text was retrieved.

## Resume procedure

1. Read title/copyright pages and contents; establish edition, source ID,
   actual PDF SHA-256, total pages, and printed/PDF page mapping.
2. Retrieve pages through Librarian read-only operations when indexed. Keep
   PDFs, text, and rendered pages outside Git. The external cache for this chat is
   `C:\Users\wsoll\.codex\visualizations\2026\12\12\01a267c9-00b1-7b62-beb0-af18699ff611\source-cache`.
3. Account for every page in book order, including front matter and index.
   Review proof trees and displayed formulas against page images. Record page
   fingerprints and audit evidence; retrieval alone is not review.
4. Inventory definitions, named results, exercises and substantive unnumbered
   claims. Preserve original labels separately. Assign stable synthetic IDs
   from actual source locations, for example `P012L007.definition` with an
   occurrence suffix when needed; this example is a format, not a source item.
   Record source spans, reviewed statements, dependencies, PascalCase aliases,
   logical systems, and explicit statuses. Record exclusions with reasons and
   links, rather than silently omitting prose.
5. Complete the whole-book inventory and representation review before proofs.
   Extend the bootstrap checker with source-specific identity and page bounds,
   page-audit accounting, dependency validation and completion criteria.
6. Formalize in source order. Use `located`, `inventoried`, `implemented`, and
   `verified` distinctly. Register helpers separately; never count helpers as
   source results. Compiler and alias/axiom audits must precede verification.

`coverage/manifest.json` deliberately has null source identity and page count,
and empty page/item arrays. Zero recorded items is not a book inventory count.
The bootstrap checker cannot accept a completed book or source-backed claims.

## User-supplied supplementary reference

The user subsequently supplied
[Lecture Notes on Natural Deduction](https://www.cs.cmu.edu/~fp/courses/15317-s23/lectures/02-natded.pdf).
Its first page identifies **Frank Pfenning**, CMU **15-317: Constructive Logic**,
**Lecture 2, January 19, 2023**. The PDF has 16 pages. Its introduction cites
Prawitz (1965), but this document is Pfenning's lecture, not the requested
Prawitz book. It introduces intuitionistic propositional natural deduction.

The link is recorded as a supplementary reference only. It does not establish
Prawitz's source identity, book inventory, or coverage, and does not resolve
the source-access blocker. No lecture content has been counted as Prawitz
mathematics or added to its Lean library.
