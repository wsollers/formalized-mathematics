"""Read the supplied Rudin PDF identity and existing legacy OCR without mutating the library.

The selected catalog entry has no Librarian page text. OCR is untrusted until
reviewed against PDF images. All extracted text is written outside Git.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sqlite3

SOURCE_ID = "SRC-000281"
SOURCE_SHA = "bbb03fa01ba626ffffbebcfc00d94c4f1eac3ad13cda3e8c145c50bac2c201f5"
PDF = Path(r"D:\Readings\Sources\Analysis\Real Analysis\Principles of Mathematical Analysis - Indexed SRC-000281 - Rudin.pdf")
OCR = Path(r"D:\Readings\indexes\lra\objects\pdf") / SOURCE_SHA / "extraction/ocr"
DB = Path(r"F:\Readings\librarian\librarian.sqlite")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    target = args.output.resolve()
    if target.is_relative_to(root):
        parser.error("Extracted source text must remain outside the repository")
    if hashlib.sha256(PDF.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError("Source PDF hash mismatch")
    with sqlite3.connect(DB.as_uri() + "?mode=ro", uri=True) as con:
        row = con.execute("SELECT title,author,pdf_pages FROM books WHERE sha256=?", (SOURCE_SHA,)).fetchone()
    if row is None or row[2] != 351:
        raise ValueError("Source catalog identity/page count mismatch")
    pages = []
    for n in range(1, 352):
        path = OCR / f"page-{n:05}.txt"
        raw = path.read_bytes()
        text = raw.decode("utf-8")
        pages.append({"pdf_page": n, "text": text,
                      "ocr_file_sha256": hashlib.sha256(raw).hexdigest(),
                      "source_text_sha256": hashlib.sha256(text.encode()).hexdigest()})
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(json.dumps({"source_id": SOURCE_ID,
        "book": {"title": row[0], "author": row[1], "pdf_pages": row[2], "sha256": SOURCE_SHA},
        "provenance": {"pdf": str(PDF), "ocr_directory": str(OCR),
            "reader": "legacy OCR page files; no Librarian page text available",
            "warning": "Legacy OCR metadata has sha256: ocr, not a source hash. Page images are authoritative; OCR is only a locator aid."},
        "pages": pages}, ensure_ascii=False, indent=2), encoding="utf-8")
    print(f"Cached {len(pages)} existing OCR pages outside Git: {target}")


if __name__ == "__main__":
    main()
