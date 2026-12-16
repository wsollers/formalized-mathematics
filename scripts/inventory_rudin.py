"""Register every OCR paragraph for review, retaining reviewed overlays separately.

Paragraph candidates are not statements, and neither their number nor retrieval
establishes exhaustive mathematical coverage. Image review may split or merge
them. The external source cache never becomes repository content.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "Rudin/PrinciplesOfMathematicalAnalysis/coverage"
SOURCE_ID = "SRC-000281"
SOURCE_SHA = "bbb03fa01ba626ffffbebcfc00d94c4f1eac3ad13cda3e8c145c50bac2c201f5"
PREFIX = "Rudin.PrinciplesOfMathematicalAnalysis"
# Last numbered heading and last exercise on the reviewed pages of each chapter.
# Subparts share the same heading. Unnumbered claims have separate page audits.
HEADING_ENDS = [(38, 20), (47, 30), (55, 25), (34, 26), (19, 29), (27, 19),
                (33, 26), (22, 31), (43, 31), (51, 32), (45, 18)]


def numbered_headings_reviewed(items):
    seen = set()
    for row in items:
        if row.get("source_review") != "image-reviewed":
            continue
        name = (row.get("lean_declaration") or "").split(".")[-1]
        match = re.match(r"([a-z]+)_(\d+)_(\d+)[a-z]?(?:_|$)", name)
        if match and int(match[2]) == row.get("chapter"):
            seen.add((int(match[2]), match[1] == "exercise", int(match[3])))
    return all((chapter, exercise, n) in seen
               for chapter, ends in enumerate(HEADING_ENDS, 1)
               for exercise, end in zip((False, True), ends)
               for n in range(1, end + 1))


# Chapter starts and exercise starts, as printed in contents PDF 4-7.
CHAPTERS = [
    (1, 1, 21, "The Real and Complex Number Systems"),
    (2, 24, 43, "Basic Topology"),
    (3, 47, 78, "Numerical Sequences and Series"),
    (4, 83, 98, "Continuity"),
    (5, 103, 114, "Differentiation"),
    (6, 120, 138, "The Riemann-Stieltjes Integral"),
    (7, 143, 165, "Sequences and Series of Functions"),
    (8, 172, 196, "Some Special Functions"),
    (9, 204, 239, "Functions of Several Variables"),
    (10, 245, 288, "Integration of Differential Forms"),
    (11, 300, 332, "The Lebesgue Theory"),
]


def printed_page(pdf):
    if pdf >= 10:
        return str(pdf - 9)
    return {4: "v", 5: "vi", 6: "vii", 7: "viii", 8: "ix", 9: "x"}.get(pdf)


def chapter_at(pdf):
    return next(n for n, start, _, _ in reversed(CHAPTERS) if start + 9 <= pdf)


def read(name, default):
    path = DEST / name
    return json.loads(path.read_text(encoding="utf-8")) if path.exists() else default


def generate(source):
    if source["source_id"] != SOURCE_ID or source["book"]["sha256"] != SOURCE_SHA:
        raise ValueError("Wrong source identity")
    if [p["pdf_page"] for p in source["pages"]] != list(range(1, 352)):
        raise ValueError("All 351 pages are required")
    candidates, pages = [], []
    for page in source["pages"]:
        pdf, lines = page["pdf_page"], page["text"].splitlines()
        fingerprint = hashlib.sha256(page["text"].encode()).hexdigest()
        if fingerprint != page["source_text_sha256"]:
            raise ValueError(f"Changed OCR cache page {pdf}")
        pages.append({"pdf_page": pdf, "printed_page": printed_page(pdf),
                      "source_text_sha256": fingerprint, "line_count": len(lines)})
        if not 10 <= pdf <= 343:
            continue
        start = None
        for line, text in enumerate(lines + [""], 1):
            if text.strip() and start is None:
                start = line
            elif not text.strip() and start is not None:
                candidates.append({"id": f"P{pdf:03}L{start:03}",
                    "kind": "source-candidate", "chapter": chapter_at(pdf),
                    "source": {"source_id": SOURCE_ID, "pdf_page": pdf,
                        "printed_page": printed_page(pdf), "line_start": start,
                        "line_end": line - 1},
                    "status": "located", "source_review": "pending",
                    "original_identifier": None, "lean_declaration": None,
                    "readable_alias": None, "dependencies": None, "lean_file": None})
                start = None
    reviews = read("reviews.json", {})
    exclusions = read("exclusions.json", {})
    additions = read("additions.json", [])
    candidate_ids = {r["id"] for r in candidates}
    all_ids = candidate_ids | {r["id"] for r in additions}
    if reviews.keys() - all_ids or exclusions.keys() - candidate_ids:
        raise ValueError("Orphaned review/exclusion")
    if reviews.keys() & exclusions.keys():
        raise ValueError("Reviewed item also excluded")
    items = []
    for row in candidates + additions:
        if row["id"] in exclusions:
            continue
        row = dict(row)
        review = reviews.get(row["id"], {})
        if "id" in review or "source" in review:
            raise ValueError("Reviews must preserve source identity")
        row.update(review)
        items.append(row)
    items.sort(key=lambda r: (r["source"]["pdf_page"], r["source"]["line_start"], r["id"]))
    audits = read("page_audits.json", {})
    for page in pages:
        page["unnumbered_review"] = audits.get(str(page["pdf_page"]), {}).get("status", "pending")
    issues = read("issues.json", [])
    headings = numbered_headings_reviewed(items)
    # Inventory records what is printed, including refuted statements.
    # Proof completion remains a separate gate in check_rudin_coverage.
    reviewed = (headings and len(pages) == 351 and bool(issues)
                and all(p["unnumbered_review"] == "complete" for p in pages)
                and all(r.get("source_review") == "image-reviewed"
                        and r["kind"] != "source-candidate" and r["status"] != "located"
                        for r in items)
                and all(i["status"] == "resolved" for i in issues))
    return {"schema_version": 1, "source_id": SOURCE_ID, "source_sha256": SOURCE_SHA,
        "edition": "Third edition, McGraw-Hill; copyright 1976", "pdf_pages": 351,
        "source_reader": "legacy-ocr-with-image-review", "full_source_inventory_complete": reviewed,
        "numbered_heading_inventory_complete": headings,
        "chapters": [{"number": n, "title": t, "printed_page": s, "pdf_page": s + 9,
                      "exercises_printed_page": e} for n, s, e, t in CHAPTERS],
        "pages": pages, "candidate_register": candidates,
        "items": items, "excluded_candidates": exclusions, "page_audits": audits,
        "supporting_declarations": read("supporting.json", []),
        "source_issues": issues, "corrections": read("corrections.json", [])}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    args = parser.parse_args()
    manifest = generate(json.loads(args.source.read_text(encoding="utf-8")))
    DEST.mkdir(parents=True, exist_ok=True)
    (DEST / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print("Recorded statuses:", dict(Counter(r["status"] for r in manifest["items"])))
    print("OCR paragraph candidates are not mathematical item counts.")


if __name__ == "__main__":
    main()
