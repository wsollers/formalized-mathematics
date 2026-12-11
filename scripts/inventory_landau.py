"""Locate source headings, without treating OCR candidates as reviewed statements.

Input is the external JSON produced by read_landau.py. No book text is copied
into the repository. The curated review overlay is preserved separately.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "Landau/FoundationsOfAnalysis/coverage"
# Section starts transcribed from the contents and body headings. PDF pages are
# one-based. These do not reuse Librarian's OCR-corrupted section numbering.
SECTIONS = [
    (15, "I", 1), (17, "I", 2), (23, "I", 3), (28, "I", 4),
    (33, "II", 1), (35, "II", 2), (40, "II", 3), (45, "II", 4), (49, "II", 5),
    (57, "III", 1), (59, "III", 2), (62, "III", 3), (68, "III", 4), (75, "III", 5),
    (83, "IV", 1), (84, "IV", 2), (89, "IV", 3), (98, "IV", 4), (103, "IV", 5),
    (106, "V", 1), (107, "V", 2), (110, "V", 3), (115, "V", 4), (116, "V", 5),
    (120, "V", 6), (122, "V", 7), (126, "V", 8), (140, "V", 9), (145, "V", 10),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    args = parser.parse_args()
    source = json.loads(args.source.read_text(encoding="utf-8"))
    assert source["source_id"] == "SRC-000372"
    pages = source["pages"]
    assert [p["pdf_page"] for p in pages] == list(range(1, 151))
    rows = []
    for page in pages[14:148]:
        pdf = page["pdf_page"]
        chapter, section = [(c, s) for start, c, s in SECTIONS if start <= pdf][-1]
        for raw in page["text"].splitlines():
            line, text = raw.split("|", 1)
            line = int(line)
            text = text.strip()
            # Theorem 43 is printed normally but OCR reads "Theorenr".
            if pdf == 35 and line == 57:
                text = text.replace("Theorenr", "Theorem")
            matches = []
            m = re.match(r'[“"]?(Theorem|Definition|Axiom) (\d+)(?=\s*[:;(]|,? and at the same time)', text)
            if m:
                matches.append((m[1], int(m[2])))
            # Two headings merge into the preceding formula in the OCR.
            if pdf == 113 and line in (5, 18):
                m = re.search(r'Theorem (\d+)', text)
                matches.append(("Theorem", int(m[1])))
            if "at the same time Definition" in text:
                matches.append(("Definition", int(re.search(r'Definition (\d+)', text)[1])))
            # Definitions 11 and 12 have their numbers on separate OCR lines.
            if pdf == 37 and line in (12, 33):
                matches.append(("Definition", 11 if line == 12 else 12))
            for kind, number in matches:
                # Exclude prose references beginning a wrapped line.
                if (pdf, line) in ((28, 18), (44, 28), (56, 52), (104, 15)):
                    continue
                rows.append({
                    "id": f"{kind.lower()}-{number}", "kind": kind.lower(),
                    "original_identifier": f"{kind} {number}", "original_number": number,
                    "chapter": chapter, "section": section,
                    "source": {"source_id": "SRC-000372", "pdf_page": pdf,
                               "printed_page": page["printed_page"], "line_start": line},
                    "lean_declaration": f"Landau.FoundationsOfAnalysis.Chapter{chapter}.{kind.lower()}_{number}",
                    "readable_alias": None, "dependencies": None,
                    "status": "located", "source_review": "pending",
                    "lean_file": None,
                })
    counts = Counter(r["id"] for r in rows)
    duplicates = {k: v for k, v in counts.items() if v != 1}
    expected = {f"{kind}-{n}" for kind, count in
                [("theorem", 301), ("definition", 73), ("axiom", 5)]
                for n in range(1, count + 1)}
    if duplicates or set(counts) != expected:
        raise ValueError({"duplicates": duplicates, "missing": sorted(expected-set(counts)),
                          "extra": sorted(set(counts)-expected)})
    review_path = DEST / "reviews.json"
    reviews = json.loads(review_path.read_text(encoding="utf-8")) if review_path.exists() else {}
    for row in rows:
        row.update(reviews.get(row["id"], {}))
    unnumbered_path = DEST / "unnumbered.json"
    if unnumbered_path.exists():
        rows.extend(json.loads(unnumbered_path.read_text(encoding="utf-8")))
    supporting_path = DEST / "supporting.json"
    supporting = json.loads(supporting_path.read_text(encoding="utf-8")) if supporting_path.exists() else []
    scope_path = DEST / "scope.json"
    scope = json.loads(scope_path.read_text(encoding="utf-8")) if scope_path.exists() else {}
    issues_path = DEST / "source_issues.json"
    issues = json.loads(issues_path.read_text(encoding="utf-8")) if issues_path.exists() else []
    page_reviews_path = DEST / "page_reviews.json"
    page_reviews = json.loads(page_reviews_path.read_text(encoding="utf-8")) if page_reviews_path.exists() else []
    by_page = {r["pdf_page"]: r for r in page_reviews}
    if len(by_page) != len(page_reviews):
        raise ValueError("Duplicate page reviews")
    page_records = []
    for p in pages:
        pdf = p["pdf_page"]
        record = {"pdf_page": pdf, "printed_page": p["printed_page"],
                  "librarian_text_sha256": hashlib.sha256(p["text"].encode()).hexdigest(),
                  "unnumbered_review": "out-of-scope" if pdf in scope.get("excluded_pdf_pages", [])
                      else "pending"}
        if pdf in by_page:
            record["audit"] = by_page[pdf]
            record["unnumbered_review"] = "complete"
        page_records.append(record)
    manifest = {
        "schema_version": 1, "source_id": "SRC-000372",
        "source_sha256": source["book"]["sha256"], "pdf_pages": 150,
        "numbered_heading_inventory_complete": True,
        "full_source_inventory_complete": all(p["unnumbered_review"] != "pending" for p in page_records)
            and all(i.get("status") == "resolved" for i in issues),
        "note": "Heading locations are not mathematical review or proof verification. Page audits record explicit review of unnumbered material, including proof-local definitions.",
        "items": rows,
        "supporting_declarations": supporting,
        "scope": scope,
        "source_issues": issues,
        "pages": page_records,
    }
    from check_coverage import page_review_errors
    errors = page_review_errors(manifest)
    if errors:
        raise ValueError(errors)
    DEST.mkdir(parents=True, exist_ok=True)
    (DEST / "manifest.json").write_text(json.dumps(manifest, indent=2)+"\n", encoding="utf-8")
    reviewed = sum(p["unnumbered_review"] == "complete" for p in page_records)
    print(f"Located {len(counts)} numbered headings; {reviewed} main-text pages audited.")


if __name__ == "__main__":
    main()
