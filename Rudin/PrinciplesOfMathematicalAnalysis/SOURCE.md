# Source

Authoritative work: Walter Rudin, *Principles of Mathematical Analysis*,
**third edition**, McGraw-Hill. Title and edition are image-reviewed on PDF 2;
PDF 3 gives copyright 1964 and 1976, with the earlier copyright 1953 separately
acknowledged. ISBN: 0-07-054235-X.

User-supplied PDF (existence verified):
`D:\Readings\Sources\Analysis\Real Analysis\Principles of Mathematical Analysis - Indexed SRC-000281 - Rudin.pdf`.

File SHA-256:
`bbb03fa01ba626ffffbebcfc00d94c4f1eac3ad13cda3e8c145c50bac2c201f5`.

The actual PDF, Librarian's read-only `books` table, and the source manifest
agree on this hash and **351 PDF pages**, with source ID **SRC-000281**.
Other catalog entries for the same title have different hashes and were not
substituted. The supplied copy is image-only.

Librarian `contents` reports no parsed contents and `read_page` reports no
extracted text for the requested pages. An existing legacy OCR cache is at
`D:\Readings\indexes\lra\objects\pdf\bbb03fa01ba626ffffbebcfc00d94c4f1eac3ad13cda3e8c145c50bac2c201f5\extraction\ocr`.
All 351 `page-NNNNN.txt` files were read, without changing any library artifact.
The cache metadata incorrectly uses `sha256: ocr`; the folder name alone is
not accepted as proof of OCR fidelity. The PDF images are authoritative.

`scripts/read_rudin.py` checks the actual PDF hash and catalog record, then
copies the existing page text into an external JSON cache, recording per-page
byte/text hashes. `source_text_sha256` fingerprints this legacy OCR, **not**
Librarian `read_page` output. OCR lines are one-based physical lines, including
blank lines, in each cached page. Formula recognition and reading order are
frequently wrong; every reviewed mathematical item requires image review.

External cache for this chat:
`C:\Users\wsoll\.codex\visualizations\2026\12\12\01a267c9-00b1-7b62-beb0-af18699ff611\source-cache\SRC-000281.json`.
Page renders live in the adjacent `source-cache\rudin` directory.

## Page accounting and inventory

The contents on PDF 4–7 give eleven chapters. The mathematical body occupies
printed pages 1–334 / PDF 10–343; bibliography, symbols and index follow.
For PDF pages 10 onward the printed page is PDF page minus nine. The visible
front-matter labels on PDF 4–9 are v–x; earlier unprinted labels remain null.
Chapter starts are recorded from the contents and must be checked during
the subsequent page-by-page audit.

The first pass registers every nonblank OCR paragraph in the body, with stable
IDs such as `P011L006`. These **5,652 paragraph candidates are not a count of
mathematical statements**. OCR may omit or reorder content, and a paragraph
may contain multiple definitions, subparts, or no mathematical claim.

Curated source items use an anchor plus a descriptive suffix. Original labels
such as 1.9(a), 1.12 (A2), and 1.18(e) are separate metadata, never invented
global theorem numbers. Source spans can cross PDF pages. The registers store
reviewed paraphrases, kinds, dependencies, direct PascalCase aliases and
explicit statuses. Proof steps belonging to an already registered result,
headings and repetitions receive exclusion reasons and coverage links.

`additions.json` holds the reviewed split items, `reviews.json` holds optional
overlays, `exclusions.json` records candidate dispositions, `page_audits.json`
records image evidence and item accounting, `supporting.json` holds helpers,
and `issues.json` records unfinished review. The generator preserves these
registers and never converts retrieval into review or compilation into source
coverage. No extracted source paragraphs are stored in Git.

All 351 PDF pages have image reviews, including the bibliography (344–345),
symbols (346–347) and index (348–351). All 5,652 OCR candidates have
dispositions. The numbered-heading check accounts for 414 numbered headings
and 287 exercise numbers across eleven chapters. Subparts and unnumbered
claims are tracked separately from this count. The full-source inventory now includes the [review decisions](RESOLUTIONS.md) for all 24 original flags and the later [regularity refutation](RegularityArgument.md). Each decision links to verified evidence in `coverage/issues.json`. A checked correction does not verify the disputed original.

## Reviewed source issues

PDF 19 / printed page 10, OCR lines 30–33, prints a strict power-difference
bound in the proof of 1.21. The strict sign is confirmed in the image and the
exponent is only assumed positive. At exponent one equality holds, so the
original universal assertion remains unverified. Corrected bounds and a
counterexample are supporting declarations, not replacements for that item.

PDF 20 / printed page 11, OCR lines 39–40, states the converse for arbitrary
infinite decimals after giving a greedy digit construction. General decimal
representations and greedy expansions differ for repeating nines. The
boundedness assertion is verified; the interpretation-dependent converse
remains inventoried with an explicit issue and a checked counterexample to
the greedy interpretation. Source-image review can be complete on a page
whose claims are not all verified; the statuses record that distinction.

The PDF remains at its external source location. Do not commit source PDFs,
extracted text, or page renders to this repository.

The separate register `coverage/corrections.json` links each of the 24 disputed source IDs to a reviewed formulation and the IDs of the theorems proving it. It inherits the original PDF and line span by reference. The stable correction ID appends `.corrected` to the source ID. The generator includes this register in the manifest without changing any original status. See [the correction index](CORRECTIONS.md).
