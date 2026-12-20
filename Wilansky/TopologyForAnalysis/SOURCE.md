# Source and locators

Albert Wilansky, *Topology for Analysis*, Xerox College Publishing,
1970 edition. Private scan: 408 PDF pages, SHA-256 from `identity.json`:
`7e249652b4415fc575e45cf49bdf6eb85cc9d6f3983a470c0641c9aee8619283`.
The scan, renders, OCR and working files stay outside the repository.

| Unit | PDF (inclusive) | Printed |
|---|---:|---:|
| Chapter01 | 21–28 | 1–8 |
| Chapter02 | 29–45 | 9–25 |
| Chapter03 | 46–65 | 26–45 |
| Chapter04 | 66–84 | 46–64 |
| Chapter05 | 85–108 | 65–88 |
| Chapter06 | 109–140 | 89–120 |
| Chapter07 | 141–156 | 121–136 |
| Chapter08 | 157–186 | 137–166 |
| Chapter09 | 187–204 | 167–184 |
| Chapter10 | 205–219 | 185–199 |
| Chapter11 | 220–256 | 200–236 |
| Chapter12 | 257–297 | 237–277 |
| Chapter13 | 298–318 | 278–298 |
| Chapter14 | 319–348 | 299–328 |
| Appendix (tables and notes) | 349–388 | 329–368 |

Use one-based PDF positions; printed = PDF − 20 throughout the table.
PDF 1–20 and 389–408 are preliminary and reference matter for navigation.
Check the rendered page, including rotated tables, rather than relying on
the OCR for notation or numbering.

`lines` is the inclusive first and last one-based line number on the
respective pages, using PyMuPDF `get_text("text").splitlines()` in extraction
order. In split columns this generally locates the defining formula or its
explanation, not the symbol in the other column. If there is no text layer,
count nonempty visual text rows from the top, including headings, folios
and displays but not drawing interiors; identify such pages in progress.
Unnumbered items use `pNNN_lNN` with suffixes for shared locations.
Numbered problems use `problem_chapter_section_number` and part suffixes;
retain the 100 and 200 series.
