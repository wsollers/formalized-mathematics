"""Locate Halmos candidates without mistaking keyword retrieval for source review.

Extracted text remains outside Git. Curated overlays and additions survive runs.
Identifiers are synthetic: Halmos does not globally number these statements.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "Halmos/NaiveSetTheory/coverage"
SOURCE_ID = "SRC-000486"
SOURCE_SHA = "2104a182955cd30a1662346eb9d7e86c45199995d75fdd67a06242b8f37a7bbe"
PREFIX = "Halmos.NaiveSetTheory"
SECTION_STARTS = [9, 12, 16, 20, 25, 30, 34, 38, 42, 46, 50, 54, 58,
                  62, 67, 70, 74, 78, 82, 86, 89, 94, 98, 102, 107]
# Body locations read from Librarian, including damaged text-layer headings.
NAMED = {
    (10, 35): ("axiom", "Axiom of extension", "Extension"),
    (14, 13): ("axiom", "Axiom of specification", "Specification"),
    (17, 13): ("axiom", "Axiom of pairing", "Pairing"),
    (20, 8): ("axiom", "Axiom of unions", "Unions"),
    (27, 30): ("axiom", "Axiom of powers", "Powers"),
    (52, 26): ("axiom", "Axiom of infinity", "Infinity"),
    (67, 20): ("axiom", "Axiom of choice", "Choice"),
    (83, 14): ("axiom", "Axiom of substitution", "Substitution"),
    (56, 24): ("theorem", "Recursion theorem", "Recursion"),
    (70, 9): ("theorem", "Zorn's lemma", "ZornsLemma"),
    (76, 41): ("theorem", "Well ordering theorem", "WellOrdering"),
    (78, 23): ("theorem", "Transfinite recursion theorem", "TransfiniteRecursion"),
    (88, 24): ("theorem", "Counting theorem", "Counting"),
    (96, 14): ("theorem", "Schroder-Bernstein theorem", "SchroderBernstein"),
    (101, 7): ("theorem", "Cantor's theorem", "CantorsTheorem"),
}


def section_at(pdf):
    return max(n for n, start in enumerate(SECTION_STARTS, 1) if start <= pdf)


def identifier(pdf, line, kind):
    return f"S{section_at(pdf):02}.{kind}.P{pdf:03}L{line:03}"


def printed_page(pdf):
    return str(pdf - 8) if pdf >= 9 else {6: "v", 7: "vi", 8: "vii"}.get(pdf)


def generate(source, reviews=None, additions=None, page_reviews=None, exclusions=None, page_audits=None):
    if source["source_id"] != SOURCE_ID or source["book"]["sha256"] != SOURCE_SHA:
        raise ValueError("Wrong source identity")
    if [p["pdf_page"] for p in source["pages"]] != list(range(1, 113)):
        raise ValueError("Expected all 112 pages in order")
    reviews, additions, page_reviews = reviews or {}, additions or [], page_reviews or {}
    exclusions, page_audits = exclusions or {}, page_audits or {}
    rows = []
    found_named = set()
    for page in source["pages"][8:110]:
        pdf = page["pdf_page"]
        for raw in page["text"].splitlines():
            number, body = raw.split("|", 1)
            line, body = int(number), body.strip()
            if pdf == 110 and line >= 31:
                break  # The index begins on the final page of the body.
            original, alias = None, None
            if (pdf, line) in NAMED:
                kind, original, alias = NAMED[pdf, line]
                found_named.add((pdf, line))
            elif re.match(r"EXERCISE\.", body, re.I):
                kind = "exercise"
            elif re.search(r"\b(?:define|definition|defined|called|denote|means|we say|we write|if and only if|prove|implies|follows|there exists)\b", body, re.I):
                kind = "prose-candidate"
            else:
                continue
            namespace = f"{PREFIX}.Section{section_at(pdf):02}"
            rows.append({
                "id": identifier(pdf, line, kind), "kind": kind,
                "original_identifier": original, "original_number": None,
                "synthetic_identifier": True, "section": section_at(pdf),
                "source": {"source_id": SOURCE_ID, "pdf_page": pdf,
                           "printed_page": printed_page(pdf), "line_start": line},
                "lean_declaration": f"{namespace}.{kind.replace('-', '_')}_P{pdf:03}L{line:03}",
                "readable_alias": f"{namespace}.{alias}" if alias else None,
                "dependencies": None, "status": "located", "source_review": "pending",
                "lean_file": None,
            })
    if found_named != NAMED.keys():
        raise ValueError("A known heading location is absent from source")
    rows.extend(additions)
    ids = [r["id"] for r in rows]
    if len(ids) != len(set(ids)):
        raise ValueError("Duplicate IDs")
    if reviews.keys() - set(ids):
        raise ValueError("Orphaned reviews")
    if exclusions.keys() - set(ids):
        raise ValueError("Orphaned exclusions")
    if exclusions.keys() & reviews.keys():
        raise ValueError("A candidate cannot be both reviewed and excluded")
    excluded = []
    for row in rows:
        if row["id"] not in exclusions:
            continue
        decision = exclusions[row["id"]]
        if set(decision) - {"reason", "covered_by", "source_review"}:
            raise ValueError("Exclusion cannot overwrite candidate identity")
        if row["kind"] != "prose-candidate" or row["status"] != "located":
            raise ValueError("Only unreviewed prose candidates can be excluded")
        if not decision.get("reason", "").strip():
            raise ValueError("Exclusion requires a reason")
        excluded.append({"id": row["id"], "source": row["source"], **decision})
    rows = [r for r in rows if r["id"] not in exclusions]
    for row in rows:
        overlay = reviews.get(row["id"], {})
        if set(overlay) & {"id", "source", "original_identifier", "original_number", "section", "synthetic_identifier"}:
            raise ValueError("Review cannot overwrite source identity")
        row.update(overlay)
    return {
        "schema_version": 2, "source_id": SOURCE_ID, "source_sha256": SOURCE_SHA,
        "pdf_pages": 112,
        "full_source_inventory_complete": (
            all(page_reviews.get(str(p)) == "complete" for p in range(1, 113))
            and all(r["kind"] != "prose-candidate" and r["status"] != "located" for r in rows)),
        "note": "Reviewed source inventory retained under Halmos/PROMPT.md; implementation status is separate.",
        "sections": [{"number": n, "pdf_page": p, "printed_page": printed_page(p)}
                     for n, p in enumerate(SECTION_STARTS, 1)],
        "items": rows, "supporting_declarations": [], "excluded_candidates": excluded,
        "page_audits": page_audits,
        "pages": [{"pdf_page": p["pdf_page"], "printed_page": printed_page(p["pdf_page"]),
                   "librarian_printed_page": p["printed_page"],
                   "librarian_text_sha256": hashlib.sha256(p["text"].encode()).hexdigest(),
                   "line_count": max(int(line.split("|", 1)[0]) for line in p["text"].splitlines()),
                   "unnumbered_review": page_reviews.get(str(p["pdf_page"]), "pending")}
                  for p in source["pages"]],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    args = parser.parse_args()
    def read(name, default):
        path = DEST / name
        return json.loads(path.read_text(encoding="utf-8")) if path.exists() else default
    manifest = generate(json.loads(args.source.read_text(encoding="utf-8")),
                        read("reviews.json", {}), read("additions.json", []), read("page_reviews.json", {}),
                        read("exclusions.json", {}), read("page_audits.json", {}))
    manifest["supporting_declarations"] = read("supporting.json", [])
    DEST.mkdir(parents=True, exist_ok=True)
    (DEST / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(dict(Counter(i["kind"] for i in manifest["items"])))


if __name__ == "__main__":
    main()
