"""Register every Text-block for review, retaining reviewed overlays separately.

Paragraph candidates are not statements, and neither their number nor retrieval
establishes exhaustive mathematical coverage. Image review may split or merge
them. The external source cache never becomes repository content.
"""
import argparse
from collections import Counter
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "Abbott/UnderstandingAnalysis/coverage"
SOURCE_ID = "SRC-000367"
SOURCE_SHA = "ec20efdbd674604d64e3b0e9671ea6086108c2fb0f0699afe8daab2751ecb45d"
PREFIX = "Abbott.UnderstandingAnalysis"
# Chapter starts: number, printed page, PDF page, title (source contents).
CHAPTERS = [
    (1, 1, 14, "The Real Numbers"),
    (2, 39, 51, "Sequences and Series"),
    (3, 85, 97, "Basic Topology of R"),
    (4, 111, 122, "Functional Limits and Continuity"),
    (5, 145, 156, "The Derivative"),
    (6, 169, 179, "Sequences and Series of Functions"),
    (7, 215, 224, "The Riemann Integral"),
    (8, 249, 258, "Additional Topics"),
]


def printed_page(pdf):
    # Blank printed pages 38, 110, 168, 214 and 304 are absent from this PDF.
    for start, offset in [(313, 8), (224, 9), (179, 10), (122, 11), (51, 12), (14, 13)]:
        if pdf >= start:
            return str(pdf - offset)
    return dict(zip(range(6, 14), ["v", "vi", "vii", "viii", "ix", "x", "xi", "xii"])).get(pdf)


def chapter_at(pdf):
    return next(n for n, _, start, _ in reversed(CHAPTERS) if start <= pdf)


def read(name, default):
    path = DEST / name
    return json.loads(path.read_text(encoding="utf-8")) if path.exists() else default


def generate(source):
    if source["source_id"] != SOURCE_ID or source["book"]["sha256"] != SOURCE_SHA:
        raise ValueError("Wrong source identity")
    if [p["pdf_page"] for p in source["pages"]] != list(range(1, 321)):
        raise ValueError("All 320 pages are required")
    candidates, pages = [], []
    for page in source["pages"]:
        pdf = page["pdf_page"]
        lines = [re.sub(r"^\s*\d+\| ?", "", line) for line in page["text"].splitlines()]
        fingerprint = hashlib.sha256(page["text"].encode()).hexdigest()
        if page.get("sha256") != SOURCE_SHA or page.get("text_source") != "textlayer":
            raise ValueError(f"Wrong page identity or unexpected extraction source at PDF {pdf}")
        pages.append({"pdf_page": pdf, "printed_page": printed_page(pdf),
                      "source_text_sha256": fingerprint, "line_count": len(lines)})
        if not 14 <= pdf <= 312:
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
    return {"schema_version": 1, "source_id": SOURCE_ID, "source_sha256": SOURCE_SHA,
        "edition": "Second edition, Springer 2015; corrected second printing 2016", "pdf_pages": 320,
        "source_reader": "librarian-textlayer-with-image-review", "full_source_inventory_complete": False,
        "numbered_heading_inventory_complete": False,
        "chapters": [{"number": n, "title": t, "printed_page": s, "pdf_page": e} for n, s, e, t in CHAPTERS],
        "pages": pages, "candidate_register": candidates,
        "items": items, "excluded_candidates": exclusions, "page_audits": audits,
        "supporting_declarations": read("supporting.json", []),
        "source_issues": read("issues.json", [])}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    args = parser.parse_args()
    manifest = generate(json.loads(args.source.read_text(encoding="utf-8")))
    DEST.mkdir(parents=True, exist_ok=True)
    (DEST / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print("Recorded statuses:", dict(Counter(r["status"] for r in manifest["items"])))
    print("Text-block candidates are not mathematical item counts.")


if __name__ == "__main__":
    main()
