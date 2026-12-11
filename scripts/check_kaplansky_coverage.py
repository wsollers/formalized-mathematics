"""Audit Kaplansky coverage separately from the Landau source manifest."""
import argparse
from collections import Counter
import json
import re
import sys

import check_coverage as shared
from inventory_kaplansky import DEST, SOURCE_ID, SOURCE_SHA

MANIFEST = DEST / "manifest.json"


def validate_manifest(manifest):
    errors = []
    if manifest.get("source_id") != SOURCE_ID or manifest.get("source_sha256") != SOURCE_SHA:
        errors.append("Wrong Kaplansky source identity")
    items = manifest["items"]
    helpers = manifest.get("supporting_declarations", [])
    ids = [i["id"] for i in items + helpers]
    if len(ids) != len(set(ids)):
        errors.append("Duplicate item identifiers")
    expected = {f"theorem-{n}" for n in range(1, 80)} | {"lemma-1", "lemma-2"}
    numbered = {i["id"] for i in items if i["kind"] in ("theorem", "lemma") and i["original_number"] is not None}
    if numbered != expected:
        errors.append(f"Numbered heading mismatch: missing {sorted(expected-numbered)}, extra {sorted(numbered-expected)}")
    pages = manifest["pages"]
    if [p["pdf_page"] for p in pages] != list(range(1, 155)):
        errors.append("Page accounting is incomplete")
    names = []
    page_map = {p["pdf_page"]: p["printed_page"] for p in pages}
    for row in items + helpers:
        label = row["id"]
        if row.get("status") not in shared.STATES:
            errors.append(f"{label}: invalid status")
        for key in ("lean_declaration", "readable_alias"):
            name = row.get(key)
            if name:
                names.append(name)
                if not name.startswith("Kaplansky.SetTheoryAndMetricSpaces."):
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
        src = row["source"]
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
    graph = {row["id"]: row.get("dependencies") or [] for row in items + helpers}
    active, visited = set(), set()

    def visit(identifier):
        if identifier in active:
            errors.append(f"Dependency cycle at {identifier}")
            return
        if identifier in visited or identifier not in graph:
            return
        active.add(identifier)
        for dependency in graph[identifier]:
            visit(dependency)
        active.remove(identifier)
        visited.add(identifier)

    for identifier in graph:
        visit(identifier)
    if len(names) != len(set(names)):
        errors.append("Duplicate declaration names")
    for page in pages:
        if not re.fullmatch(r"[0-9a-f]{64}", page.get("librarian_text_sha256", "")):
            errors.append(f"Page {page['pdf_page']}: missing source fingerprint")
        if page.get("unnumbered_review") not in ("pending", "in-progress", "complete"):
            errors.append(f"Page {page['pdf_page']}: invalid review status")
    return errors


def check_mathlib_policy(root):
    """Enforce the owner's Mathlib restart restrictions without changing shared tooling."""
    errors = []
    paths = list((root / "Kaplansky").rglob("*.lean")) + [root / "Kaplansky.lean"]
    banned = re.compile(r"\bnative_decide\b|\b(?:exact|apply|simp|aesop)\?")
    for path in paths:
        if not path.exists():
            continue
        code = shared.lean_code(path.read_text(encoding="utf-8"))
        for match in banned.finditer(code):
            errors.append(f"{path}: forbidden token {match[0]}")
        for line in code.splitlines():
            if re.match(r"\s*(?:public\s+)?import\s+", line):
                imports = line.split()[1:]
                if any(n == "Landau" or n.startswith("Landau.") for n in imports):
                    errors.append(f"{path}: forbidden Landau import")
                if "Mathlib" in imports:
                    errors.append(f"{path}: import specific Mathlib modules")
    for path in list((root / "Landau").rglob("*.lean")) + [root / "Landau.lean"]:
        if not path.exists():
            continue
        code = shared.lean_code(path.read_text(encoding="utf-8"))
        if re.search(r"^\s*(?:public\s+)?import\s+Mathlib(?:\.|\s|$)", code, re.M):
            errors.append(f"{path}: Landau must remain free of Mathlib imports")
    return errors


def completion_errors(manifest):
    errors = []
    if not manifest["full_source_inventory_complete"]:
        errors.append("Full source inventory is incomplete")
    if any(p["unnumbered_review"] != "complete" for p in manifest["pages"]):
        errors.append("Page-by-page source audit is incomplete")
    remaining = sum(i["status"] != "verified" for i in manifest["items"] + manifest.get("supporting_declarations", []))
    if remaining:
        errors.append(f"{remaining} source items are not verified")
    if any(i["kind"] == "prose-candidate" for i in manifest["items"]):
        errors.append("Unclassified prose candidates remain")
    issues_path = DEST / "issues.json"
    if issues_path.exists() and any(i["status"] != "resolved" for i in json.loads(issues_path.read_text())):
        errors.append("Unresolved source issues remain")
    return errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true")
    parser.add_argument("--require-complete", action="store_true")
    args = parser.parse_args()
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    items = manifest["items"] + manifest.get("supporting_declarations", [])
    errors = validate_manifest(manifest) + shared.check_sources(shared.ROOT, items, {"Kaplansky", "Kaplansky.lean"})
    errors.extend(check_mathlib_policy(shared.ROOT))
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
    checked = shared.verify(items, module="Kaplansky", directory="kaplansky-coverage") if args.build else None
    print(f"Declarations verified in this invocation: {checked if checked is not None else 'not checked'}")
    print("Full book complete: NO" if completion_errors(manifest) else
          "Full book complete: YES" if args.build else "Full book complete: not checked")
    return 0


if __name__ == "__main__":
    sys.exit(main())
