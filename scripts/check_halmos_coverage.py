"""Audit Halmos coverage separately from the Landau source manifest."""
import argparse
from collections import Counter
import json
import re
import sys

import check_coverage as shared
from inventory_halmos import DEST, SOURCE_ID, SOURCE_SHA, NAMED, identifier, SECTION_STARTS, section_at, printed_page

MANIFEST = DEST / "manifest.json"


def validate_manifest(manifest):
    errors = []
    if manifest.get("source_id") != SOURCE_ID or manifest.get("source_sha256") != SOURCE_SHA:
        errors.append("Wrong Halmos source identity")
    items = manifest["items"]
    helpers = manifest.get("supporting_declarations", [])
    ids = [i["id"] for i in items + helpers]
    if len(ids) != len(set(ids)):
        errors.append("Duplicate item identifiers")
    expected = {identifier(p, l, kind): original for (p, l), (kind, original, alias) in NAMED.items()}
    found = {i["id"]: i.get("original_identifier") for i in items if i["id"] in expected}
    if found != expected:
        errors.append("Known named heading mismatch")
    if manifest.get("sections") != [{"number": n, "pdf_page": p, "printed_page": printed_page(p)}
                                    for n, p in enumerate(SECTION_STARTS, 1)]:
        errors.append("Section accounting mismatch")
    pages = manifest["pages"]
    if [p["pdf_page"] for p in pages] != list(range(1, 113)):
        errors.append("Page accounting is incomplete")
    names = []
    page_map = {p["pdf_page"]: p["printed_page"] for p in pages}
    page_details = {p["pdf_page"]: p for p in pages}
    for row in items + helpers:
        label = row["id"]
        if row.get("status") not in shared.STATES:
            errors.append(f"{label}: invalid status")
        for key in ("lean_declaration", "readable_alias"):
            name = row.get(key)
            if name:
                names.append(name)
                if not name.startswith("Halmos.NaiveSetTheory."):
                    errors.append(f"{label}: wrong namespace")
        alias = row.get("readable_alias")
        if alias and not re.fullmatch(r"[A-Z][A-Za-z0-9]*", alias.rsplit(".", 1)[-1]):
            errors.append(f"{label}: alias is not PascalCase")
        for dep in row.get("dependencies") or []:
            if dep not in ids:
                errors.append(f"{label}: unknown dependency {dep}")
        if row in helpers:
            if not row.get("purpose") or not row.get("lean_file") or row["status"] not in ("implemented", "verified"):
                errors.append(f"{label}: invalid supporting declaration")
            continue
        if row.get("status") == "documented":
            if row.get("kind") != "metatheorem" or not row.get("documented_reason"):
                errors.append(f"{label}: documented item requires a metatheorem and reason")
        if row.get("original_number") is not None or row.get("synthetic_identifier") is not True:
            errors.append(f"{label}: invented source numbering")
        src = row["source"]
        pdf, line = src.get("pdf_page", 0), src.get("line_start", 0)
        if line > page_details.get(pdf, {}).get("line_count", 0):
            errors.append(f"{label}: source line exceeds page")
        if not 9 <= pdf <= 110 or (pdf == 110 and line >= 31):
            errors.append(f"{label}: source is outside book body")
        elif row.get("section") != section_at(pdf):
            errors.append(f"{label}: wrong section")
        if src.get("source_id") != SOURCE_ID or src.get("pdf_page") not in page_map:
            errors.append(f"{label}: invalid source location")
        elif src.get("printed_page") != page_map[src["pdf_page"]] or src.get("line_start", 0) < 1:
            errors.append(f"{label}: invalid printed page or line")
        if row["status"] != "located":
            if row.get("source_review") not in ("text-reviewed", "image-reviewed"):
                errors.append(f"{label}: missing source review")
            if not row.get("summary") or row.get("dependencies") is None:
                errors.append(f"{label}: missing summary or dependency audit")
            if not row.get("lean_declaration") or not alias:
                errors.append(f"{label}: missing declaration or alias")
    if len(names) != len(set(names)):
        errors.append("Duplicate declaration names")
    graph = {row["id"]: row.get("dependencies") or [] for row in items + helpers}
    active, done = set(), set()
    def visit(key):
        if key in active:
            errors.append(f"Dependency cycle at {key}")
            return
        if key in done or key not in graph:
            return
        active.add(key)
        for dep in graph[key]:
            visit(dep)
        active.remove(key)
        done.add(key)
    for key in graph:
        visit(key)
    for page in pages:
        if page.get("printed_page") != printed_page(page["pdf_page"]):
            errors.append("Incorrect page mapping")
        if not re.fullmatch(r"[0-9a-f]{64}", page.get("librarian_text_sha256", "")):
            errors.append(f"Page {page['pdf_page']}: missing source fingerprint")
        if page.get("unnumbered_review") not in ("pending", "in-progress", "complete"):
            errors.append(f"Page {page['pdf_page']}: invalid review status")
        if page.get("unnumbered_review") == "complete":
            audit = manifest.get("page_audits", {}).get(str(page["pdf_page"]), {})
            if (audit.get("method") not in ("image-reviewed", "text-reviewed")
                    or not audit.get("scope_note")
                    or audit.get("librarian_text_sha256") != page["librarian_text_sha256"]):
                errors.append(f"Page {page['pdf_page']}: missing matching audit evidence")
            actual = {i["id"] for i in items if i["source"]["pdf_page"] == page["pdf_page"]}
            if set(audit.get("item_ids", [])) != actual:
                errors.append(f"Page {page['pdf_page']}: audit item accounting mismatch")
            if any(i["status"] == "located" or i["kind"] == "prose-candidate"
                   for i in items if i["id"] in actual):
                errors.append(f"Page {page['pdf_page']}: incomplete items on completed page")
    excluded_ids = set()
    for excluded in manifest.get("excluded_candidates", []):
        key = excluded["id"]
        if key in ids or key in excluded_ids:
            errors.append(f"{key}: overlapping exclusion")
        excluded_ids.add(key)
        src = excluded.get("source", {})
        if src.get("source_id") != SOURCE_ID or src.get("pdf_page") not in page_map:
            errors.append(f"{key}: invalid exclusion source")
        if not excluded.get("reason") or excluded.get("source_review") not in ("image-reviewed", "text-reviewed"):
            errors.append(f"{key}: exclusion lacks reviewed rationale")
        for target in excluded.get("covered_by", []):
            if target not in ids:
                errors.append(f"{key}: exclusion references missing item {target}")
    for page in pages:
        if page.get("unnumbered_review") == "complete":
            audit = manifest.get("page_audits", {}).get(str(page["pdf_page"]), {})
            actual = {e["id"] for e in manifest.get("excluded_candidates", [])
                      if e["source"]["pdf_page"] == page["pdf_page"]}
            if set(audit.get("excluded_ids", [])) != actual:
                errors.append(f"Page {page['pdf_page']}: audit exclusion accounting mismatch")
    return errors


def policy_errors(root):
    errors = []
    for path in (root / "Halmos").rglob("*.lean"):
        code = shared.lean_code(path.read_text(encoding="utf-8"))
        if re.search(r"\bnative_decide\b|\b(?:exact|apply|simp|aesop)\?", code):
            errors.append(f"{path}: forbidden tactic")
    for path in (root / "Landau").rglob("*.lean"):
        if re.search(r"^\s*import\s+Mathlib(?:\.|\s|$)", path.read_text(encoding="utf-8"), re.M):
            errors.append(f"{path}: Landau must not import Mathlib")
    return errors


def completion_errors(manifest):
    errors = []
    if not manifest["full_source_inventory_complete"]:
        errors.append("Full source inventory is incomplete")
    if any(p["unnumbered_review"] != "complete" for p in manifest["pages"]):
        errors.append("Page-by-page source audit is incomplete")
    remaining = sum(i["status"] not in ("verified", "documented")
                    for i in manifest["items"] + manifest.get("supporting_declarations", []))
    if remaining:
        errors.append(f"{remaining} source items are not verified or documented")
    if any(i["kind"] == "prose-candidate" for i in manifest["items"]):
        errors.append("Unclassified prose candidates remain")
    issues_path = DEST / "issues.json"
    if not issues_path.exists():
        errors.append("Missing source issues register")
    elif any(i["status"] != "resolved" for i in json.loads(issues_path.read_text())):
        errors.append("Unresolved source issues remain")
    return errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true")
    parser.add_argument("--require-complete", action="store_true")
    args = parser.parse_args()
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    items = manifest["items"] + manifest.get("supporting_declarations", [])
    errors = (validate_manifest(manifest)
              + shared.check_sources(shared.ROOT, items, {"Halmos", "Halmos.lean"})
              + policy_errors(shared.ROOT))
    if (shared.ROOT / "README.md").read_bytes():
        errors.append("Root README.md must remain empty")
    if (shared.ROOT / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.32.1":
        errors.append("Unexpected Lean toolchain")
    if args.require_complete:
        errors.extend(completion_errors(manifest))
        if not args.build:
            errors.append("Complete acceptance requires --build")
    print("Recorded status:", dict(Counter(i["status"] for i in manifest["items"])))
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    checked = shared.verify(items, module="Halmos", directory="halmos-coverage") if args.build else None
    print(f"Declarations verified in this invocation: {checked if checked is not None else 'not checked'}")
    print("Full book complete: NO" if completion_errors(manifest) else
          "Full book complete: YES" if args.build else "Full book complete: not checked")
    return 0


if __name__ == "__main__":
    sys.exit(main())
