# Authoritative source and inventory policy

This is a standalone project in `wsollers/formalized-mathematics`. It does not
inherit LRA governance. Librarian is used only as a reader of the local library.

The authoritative source is **SRC-000372**, Edmund Landau, *Foundations of
Analysis: The Arithmetic of Whole, Rational, Irrational and Complex Numbers*,
translated by F. Steinhardt, Chelsea Publishing Company. The title leaf is PDF
page 3, printed iii, lines 1–20. The edition leaf lists the third edition, 1966
(PDF 4, printed iv, lines 7–15).

- PDF: `D:\Readings\Sources\Foundations\Number Systems\Foundations of Analysis - Landau.pdf`
- SHA-256: `9db28954e1138bdacd6b6c05d73abcd0abe5eaeff34b9897f5bdf9fee5bfb738`
- PDF length: 150 pages; main text occupies printed pages 1–134, PDF 15–148.
- Index: printed pages 135–136, PDF 149–150.

The actual PDF hash was checked against the catalog. Librarian's `list_books`,
`contents`, and `read_page` operations were called locally through its Python
implementation, with a read-only SQLite connection. The REST endpoint at
`127.0.0.1:8765` was unreachable; that did not prevent local reading. All 150
`read_page` responses were retrieved. Retrieval is not the same as source review.

No PDF, rendered book page, or extracted book text is stored in this repository.
The external working cache for this session is:

`C:\Users\wsoll\.codex\visualizations\2026\12\10\01a261d5-bcda-7132-9681-c33489cbfbc7\source-cache`

To retrieve the same pages again, use Librarian's installed Python environment:

```powershell
& F:\repos\librarian\.venv\Scripts\python.exe scripts/read_landau.py `
  --librarian F:\repos\librarian --output C:\path\outside-repository\SRC-000372.json
& F:\repos\librarian\.venv\Scripts\python.exe scripts/inventory_landau.py `
  C:\path\outside-repository\SRC-000372.json
```

The first command uses Librarian's existing artifacts. It does not ingest,
re-OCR, repair, re-index, or mutate the source library. The reader adapter relies
on Librarian's local Python operation registry, which may need updating if that
interface changes. Coverage and Lean checks use only Python's standard library
and the pinned Lean toolchain; they do not require the private book cache.

## Numbering and source review

`coverage/manifest.json` accounts for headings of Theorems 1–301, Definitions
1–73, and Axioms 1–5. A joint theorem/definition heading yields two entries with
the same location. Every location contains the original printed page, one-based
PDF page, and line number returned by Librarian. Printed pages are retained as
strings, including Roman numerals.

Numbered declaration names preserve the original number, for example
`Landau.FoundationsOfAnalysis.ChapterI.theorem_6`. Readable names are separate
PascalCase aliases. They must be implemented as direct `abbrev` references to
the numbered declaration. The proposed name for Theorem 6 is
`Landau.FoundationsOfAnalysis.ChapterI.AdditionIsCommutative`.

Unnumbered items have explicitly synthetic identifiers such as
`III.S1.definition.P057L025O02`. These encode chapter, section, PDF/line order,
and order within that line. They remain stable when an earlier omitted item is
discovered. They are not Landau numbering. Local list labels such as `1)` on
printed page 1 are retained separately and are not promoted to numbered theorems.

`coverage/unnumbered.json` is an **open candidate inventory**, including
definitions embedded in prose, notation conventions, terminology, and supporting
claims. Its current entries do not establish exhaustive unnumbered coverage.
Definitions embedded inside a numbered definition may require subentries where
they introduce separately used concepts. The user explicitly set the required
scope to begin at printed page 1 on 2026-12-10. The prefaces are excluded, as
recorded in `coverage/scope.json`; the index is reference material. No preface
exercise, metatheoretic remark, or external calculus reference is counted as a
required theorem. The teacher-preface scope issues are resolved by that decision.

The curated overlay `coverage/reviews.json` is separate from generated metadata.
For mathematical items, null aliases or dependencies mean **not reviewed**,
not that an alias or dependency is unnecessary. Purely linguistic conventions
may instead use the explicitly distinct `documented` status: they have no Lean
declaration, and cite a hash-checked section of `NOTATION.md`. This exception
is forbidden for numbered items, definitions, and supporting assertions. Dependencies here are mathematical source dependencies;
compiler axiom checks are separate. A reviewed dependency list is a sufficient
source dependency set, not a claim that every implicit logical rule is listed.

Status meanings:

| Status | Meaning |
|---|---|
| located | Heading or candidate passage located; mathematical inventory incomplete |
| inventoried | Statement reviewed, summary and names assigned, dependencies audited |
| implemented | Declaration and alias written; current build verification still required |
| verified | Implementation passed a recorded Lean check; rerun before relying on it |
| documented | Unnumbered syntax/terminology explained in a hash-checked documentation section; not a proof |

The full-source completion flag stays false until every in-scope page has been audited
for unnumbered material and all statement ambiguities are resolved. The current
numbered-heading completion flag does not assert this stronger property.

### Page audit evidence

`coverage/page_reviews.json` records completed image-and-text audits. Each entry
binds the PDF identity and Librarian page-text hash to the inventory IDs reviewed
on that page, including statements or proofs continued from earlier pages.
The generator rejects stale hashes and omitted local items. The completion flag
is derived from all 134 main-text page reviews and resolution of source issues.
These integrity checks do not replace mathematical judgment.

Explicit proof-local definitions, including Landau's induction sets and functions
constructed in existence arguments, receive synthetic source identifiers too.
Fixed parameters become Lean arguments; sets are predicates. A bound witness or
an arbitrary candidate function introduced under hypotheses is a quantified
variable, not a separate defined object. Individual algebraic proof steps are
accounted for by the proved statement and page notes, rather than being given
invented theorem numbers. Separately stated supporting assertions are recorded
as supporting results. Naming a predicate does not assert universal membership.

## Confirmed extraction problems

The PDF images remain authoritative. Librarian's text layer frequently loses
primes, inequality signs, fractions, and formula lines, even on pages with high
reported extraction quality. Do not translate these formulas from OCR alone.

| Location | Extraction issue | Resolution |
|---|---|---|
| PDF 13–14, printed xiii–xiv | Some section 3 headings become 8; section 7 becomes 87 | Use the actual contents/body headings; do not reuse parsed numbering blindly |
| PDF 17, printed 3, lines 43–47 | Theorem 3's non-equality hypothesis is corrupted | Image confirms the hypothesis is that x is different from one |
| PDF 18, printed 4, lines 17–23 | Addition recursion loses successor marks | Image checked; Theorem 4 asserts existence and uniqueness of the whole operation |
| PDF 35, printed 21, line 57 | Theorem 43 reads `Theorenr 43` | Heading confirmed on PDF image |
| PDF 37, printed 23, lines 12–13 and 33–34 | Definitions 11 and 12 split across lines | Both numbered headings confirmed on PDF image |
| PDF 113, printed 99, lines 5 and 18 | Theorems 227 and 228 merge into preceding formulas | Both headings confirmed on PDF image |
| PDF 147, printed 133 | Last theorem and definition | Image confirms Definition 73 and Theorems 300–301 |

Pending: review the remaining statement formulas, domain restrictions, cases,
existence/uniqueness clauses, proof dependencies, and unnumbered content against
the source. This is remaining work, not an unavailable-source blocker.
