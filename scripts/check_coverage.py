"""Validate source accounting; optionally compile every claimed implementation.

A passing incremental check is NOT evidence of complete book coverage.
Use --require-complete for the final acceptance gate.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "Landau/FoundationsOfAnalysis/coverage/manifest.json"
EXPECTED_SHA = "9db28954e1138bdacd6b6c05d73abcd0abe5eaeff34b9897f5bdf9fee5bfb738"
STATES = {"located", "inventoried", "implemented", "verified", "documented"}


def lean_code(text):
    """Mask nested Lean comments and ordinary strings, retaining line positions.

    Raw strings are deliberately unsupported: reject them instead of potentially
    overlooking a proof token. Character literals do not hide banned keywords.
    """
    if re.search(r'\br#+"', text):
        raise ValueError("Raw strings require a scanner extension before use")
    output = []
    pos, depth = 0, 0
    while pos < len(text):
        if text.startswith("/-", pos):
            depth += 1
            output.extend("  ")
            pos += 2
        elif depth and text.startswith("-/", pos):
            depth -= 1
            output.extend("  ")
            pos += 2
        elif depth:
            output.append("\n" if text[pos] == "\n" else " ")
            pos += 1
        elif text.startswith("--", pos):
            end = text.find("\n", pos)
            end = len(text) if end < 0 else end
            output.extend(" " * (end - pos))
            pos = end
        elif text[pos] == '"':
            output.append(" ")
            pos += 1
            while pos < len(text):
                char = text[pos]
                output.append("\n" if char == "\n" else " ")
                pos += 1
                if char == "\\" and pos < len(text):
                    output.append(" ")
                    pos += 1
                elif char == '"':
                    break
            else:
                raise ValueError("Unterminated Lean string")
        else:
            output.append(text[pos])
            pos += 1
    if depth:
        raise ValueError("Unterminated Lean comment")
    return "".join(output)


def page_review_errors(manifest):
    """Require hash-bound review evidence, not just a manually flipped status.

    This checks the integrity of a human/source audit; it cannot mechanically
    establish that a reviewer has understood every mathematical sentence.
    """
    errors = []
    pages = manifest.get("pages", [])
    if [p.get("pdf_page") for p in pages] != list(range(1, 151)):
        errors.append("Page inventory must contain PDF pages 1 through 150 exactly once")
    known = {i["id"] for i in manifest["items"]}
    excluded = manifest.get("scope", {}).get("excluded_pdf_pages", [])
    for page in pages:
        pdf, status = page["pdf_page"], page.get("unnumbered_review")
        if status not in {"pending", "complete", "out-of-scope"}:
            errors.append(f"PDF {pdf}: invalid page review status")
        if status == "out-of-scope" and pdf not in excluded:
            errors.append(f"PDF {pdf}: exclusion lacks scope authority")
        audit = page.get("audit")
        if status != "complete":
            if audit is not None:
                errors.append(f"PDF {pdf}: audit attached to an unreviewed page")
            continue
        if pdf in excluded:
            errors.append(f"PDF {pdf}: excluded page cannot count as main-text review")
        if not isinstance(audit, dict):
            errors.append(f"PDF {pdf}: complete page lacks audit evidence")
            continue
        if audit.get("pdf_page") != pdf or audit.get("source_sha256") != manifest["source_sha256"]:
            errors.append(f"PDF {pdf}: page audit source mismatch")
        if audit.get("librarian_text_sha256") != page.get("librarian_text_sha256"):
            errors.append(f"PDF {pdf}: page audit text hash mismatch")
        if audit.get("review_method") != "image-and-text" or not audit.get("coverage_notes"):
            errors.append(f"PDF {pdf}: page audit lacks review method or coverage notes")
        refs = audit.get("source_item_ids", [])
        if not refs or len(refs) != len(set(refs)) or set(refs) - known:
            errors.append(f"PDF {pdf}: page audit has missing, duplicate, or unknown item references")
        local = {i["id"] for i in manifest["items"] if i["source"]["pdf_page"] == pdf}
        if local - set(refs):
            errors.append(f"PDF {pdf}: page audit omits source items {sorted(local-set(refs))}")
    if manifest.get("full_source_inventory_complete") and any(
            p.get("unnumbered_review") != "complete" and
            not (p.get("unnumbered_review") == "out-of-scope" and p["pdf_page"] in excluded)
            for p in pages):
        errors.append("Full inventory claim conflicts with pending page audits")
    return errors


def validate_manifest(manifest):
    errors = page_review_errors(manifest)
    if manifest.get("source_id") != "SRC-000372" or manifest.get("source_sha256") != EXPECTED_SHA:
        errors.append("Source identity does not match SRC-000372")
    items = manifest["items"]
    helpers = manifest.get("supporting_declarations", [])
    ids = [item["id"] for item in items + helpers]
    if len(ids) != len(set(ids)):
        errors.append("Duplicate item identifiers")
    expected = {f"{kind}-{n}" for kind, count in
                [("theorem", 301), ("definition", 73), ("axiom", 5)]
                for n in range(1, count + 1)}
    numbered = {item["id"] for item in items if item.get("original_number") is not None}
    if numbered != expected:
        errors.append(f"Numbered heading mismatch: missing {sorted(expected-numbered)}, extra {sorted(numbered-expected)}")
    names = []
    for item in items:
        label = item["id"]
        if item["status"] not in STATES:
            errors.append(f"{label}: invalid status")
        src = item["source"]
        if src.get("source_id") != "SRC-000372" or not 1 <= src.get("pdf_page", 0) <= 150:
            errors.append(f"{label}: missing source identity or PDF page")
        if not src.get("printed_page") or src.get("line_start", 0) < 1:
            errors.append(f"{label}: missing printed page or line")
        for key in ("lean_declaration", "readable_alias"):
            if item.get(key):
                names.append(item[key])
        if item["status"] != "located":
            if item.get("source_review") not in ("image-reviewed", "text-reviewed"):
                errors.append(f"{label}: inventoried item lacks source review")
            if not item.get("summary") or item.get("dependencies") is None:
                errors.append(f"{label}: inventoried item lacks summary or dependency audit")
            if item["status"] != "documented" and (not item.get("lean_declaration") or not item.get("readable_alias")):
                errors.append(f"{label}: inventoried item lacks names")
        if item["status"] == "documented":
            # Syntax and terminology have no proposition to prove. This route
            # must never excuse a theorem, definition, or supporting result.
            if item.get("original_number") is not None or item.get("kind") not in {"convention", "terminology"}:
                errors.append(f"{label}: mathematical statements cannot be documentation-only")
            if any(item.get(key) for key in ("lean_declaration", "readable_alias", "lean_file")):
                errors.append(f"{label}: documentation-only item claims a Lean declaration")
            doc = item.get("documentation", {})
            relative = Path(doc.get("path", ""))
            path = (ROOT / relative).resolve()
            if relative.is_absolute() or not path.is_relative_to(ROOT.resolve()) or not path.is_file():
                errors.append(f"{label}: documentation file is missing or outside repository")
            else:
                data = path.read_bytes()
                if hashlib.sha256(data).hexdigest() != doc.get("sha256"):
                    errors.append(f"{label}: documentation hash mismatch")
                if f"## {label}" not in data.decode("utf-8"):
                    errors.append(f"{label}: documentation section missing")
            if not doc.get("representation"):
                errors.append(f"{label}: missing syntax or terminology explanation")
        for dep in item.get("dependencies") or []:
            if dep not in ids:
                errors.append(f"{label}: unknown dependency {dep}")
        alias = item.get("readable_alias")
        if alias and not re.fullmatch(r"[A-Z][A-Za-z0-9]*", alias.rsplit(".", 1)[-1]):
            errors.append(f"{label}: alias is not PascalCase")
    if len(names) != len(set(names)):
        errors.append("Duplicate Lean declaration or alias names")
    for helper in helpers:
        name = helper.get("lean_declaration")
        if not name or name in names:
            errors.append(f"Duplicate or absent supporting declaration: {name}")
        names.append(name)
        if not helper.get("purpose") or not helper.get("lean_file"):
            errors.append(f"Supporting declaration lacks purpose or file: {name}")
        if helper.get("status") not in ("implemented", "verified"):
            errors.append(f"Invalid supporting declaration status: {name}")
        for dep in helper.get("dependencies") or []:
            if dep not in ids:
                errors.append(f"{helper['id']}: unknown dependency {dep}")
    checked_names = {i["lean_declaration"] for i in items + helpers
                     if i.get("status") in {"implemented", "verified"}}
    for item in items:
        for component in item.get("component_declarations", []):
            if component not in checked_names:
                errors.append(f"{item['id']}: component declaration is not registered for verification: {component}")
    if [p["pdf_page"] for p in manifest["pages"]] != list(range(1, 151)):
        errors.append("Page accounting is incomplete")
    return errors


def check_sources(root, items, include=None):
    errors = []
    source_code = {}
    registered = {item[key] for item in items if item["status"] in ("implemented", "verified")
                  for key in ("lean_declaration", "readable_alias") if item.get(key)}
    banned = re.compile(r"\b(sorry|admit|sorryAx|axiom|unsafe|implemented_by)\b")
    for path in root.rglob("*.lean"):
        if ".lake" in path.relative_to(root).parts:
            continue
        if include is not None and path.relative_to(root).parts[0] not in include:
            continue
        try:
            code = lean_code(path.read_text(encoding="utf-8"))
        except ValueError as exc:
            errors.append(f"{path}: {exc}")
            continue
        source_code[path.relative_to(root).as_posix()] = code
        # This repository uses explicit namespace/section blocks and named
        # declarations. Require helpers as well as source declarations to be
        # registered, so an unused proof cannot silently escape the axiom audit.
        frames = []
        for line in code.splitlines():
            block = re.match(r"\s*(namespace|section)\b(?:\s+([\w.]+))?", line)
            if block:
                frames.append(block[2] if block[1] == "namespace" else None)
            if re.match(r"\s*end\b", line) and frames:
                frames.pop()
            declaration = re.search(
                r"\b(?:theorem|lemma|def|abbrev|inductive|structure|class|instance|opaque)\s+([\w.']+)", line)
            if declaration:
                name = ".".join([f for f in frames if f] + [declaration[1]])
                if name not in registered:
                    errors.append(f"{path}: declaration is not registered for verification: {name}")
        for match in banned.finditer(code):
            line = code[:match.start()].count("\n") + 1
            errors.append(f"{path}:{line}: forbidden token {match[0]}")
    for item in items:
        if item["status"] not in ("implemented", "verified"):
            continue
        code = source_code.get(item.get("lean_file"))
        if code is None:
            errors.append(f"{item['id']}: implementation file missing")
            continue
        declaration = item["lean_declaration"].rsplit(".", 1)[-1]
        if not re.search(r"\b(?:theorem|def|abbrev|inductive|structure|instance)\s+" + re.escape(declaration) + r"\b", code):
            errors.append(f"{item['id']}: declaration missing from implementation file")
        if item.get("readable_alias") is None:
            continue
        alias = item["readable_alias"].rsplit(".", 1)[-1]
        # Prescribed transparent alias form: abbrev Alias := @numbered_decl.
        target = "(?:" + re.escape(item["lean_declaration"]) + "|" + re.escape(declaration) + ")"
        if not re.search(r"\babbrev\s+" + re.escape(alias) + r"\s*:=\s*@?" + target + r"\b", code):
            errors.append(f"{item['id']}: direct abbrev alias missing")
    return errors


def run(command):
    result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True,
                            encoding="utf-8", errors="replace")
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    return result.stdout + result.stderr


def verify(items, module="Landau", directory="coverage"):
    output = run(["lake", "build", module])
    claimed = [item for item in items if item["status"] in ("implemented", "verified")]
    lines = [f"import {module}", "set_option autoImplicit false"]
    audit_count = 0
    for item in claimed:
        declaration, alias = item["lean_declaration"], item["readable_alias"]
        lines.extend([f"#check {declaration}", f"#print axioms {declaration}"])
        audit_count += 1
        if alias is not None:
            lines.extend([f"#check {alias}", f"example : @{alias} = @{declaration} := rfl",
                          f"#print axioms {alias}"])
            audit_count += 1
    path = ROOT / ".lake" / directory / "Check.lean"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    output += run(["lake", "env", "lean", str(path)])
    if re.search(r"\bsorry\b|\bsorryAx\b", output):
        raise RuntimeError("Compiler reported a proof placeholder:\n" + output)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    audits = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
    no_axioms = re.findall(r"does not depend on any axioms", output)
    if len(audits) + len(no_axioms) != audit_count:
        raise RuntimeError("Missing compiler axiom audit output")
    for audit in audits:
        axioms = {s.strip() for s in audit.split(",") if s.strip()}
        if axioms - allowed:
            raise RuntimeError(f"Unapproved axioms: {sorted(axioms-allowed)}")
    (path.parent / "build.log").write_text(output, encoding="utf-8")
    axiom_dependencies = {}
    for name, dependencies in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output):
        axiom_dependencies[name] = [s.strip() for s in dependencies.split(",") if s.strip()]
    for name in re.findall(r"'([^']+)' does not depend on any axioms", output):
        axiom_dependencies[name] = []
    report = {"toolchain": (ROOT / "lean-toolchain").read_text().strip(),
              "compiler": run(["lean", "--version"]).strip(),
              "checked_declarations": len(claimed), "checked_constants_including_aliases": audit_count,
              "axiom_dependencies": axiom_dependencies,
              "lean_source_sha256": {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
                                     for p in sorted(ROOT.rglob("*.lean"))
                                     if ".lake" not in p.relative_to(ROOT).parts
                                     and p.relative_to(ROOT).parts[0] in {module, module + ".lean"}}}
    (path.parent / "verification.json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8")
    return len(claimed)


def completion_errors(manifest, build):
    """Fail closed on incomplete source review, even if every declaration compiles."""
    errors = page_review_errors(manifest)
    if not manifest["full_source_inventory_complete"]:
        errors.append("Full source inventory is incomplete")
    excluded = manifest.get("scope", {}).get("excluded_pdf_pages", [])
    for page in manifest["pages"]:
        status = page["unnumbered_review"]
        if status == "out-of-scope" and page["pdf_page"] in excluded:
            continue
        if status != "complete":
            errors.append("Unnumbered page audit is incomplete")
            break
    if any(issue.get("status") != "resolved" for issue in manifest.get("source_issues", [])):
        errors.append("Unresolved source-scope or interpretation issues")
    declarations = manifest["items"] + manifest.get("supporting_declarations", [])
    remaining = sum(i["status"] not in {"verified", "documented"} for i in declarations)
    if remaining:
        errors.append(f"{remaining} source items are not verified or documented conventions")
    if not build:
        errors.append("Complete acceptance requires --build")
    return errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true")
    parser.add_argument("--require-complete", action="store_true")
    args = parser.parse_args()
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    all_declarations = manifest["items"] + manifest.get("supporting_declarations", [])
    errors = validate_manifest(manifest) + check_sources(ROOT, all_declarations, {"Landau", "Landau.lean"})
    if (ROOT / "README.md").read_bytes():
        errors.append("Root README.md must remain empty")
    if (ROOT / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.32.1":
        errors.append("Toolchain no longer matches the inspected AIM pin")
    if args.require_complete:
        errors.extend(completion_errors(manifest, args.build))
    counts = Counter(i["status"] for i in manifest["items"])
    print("Recorded status:", json.dumps(dict(counts), sort_keys=True))
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    checked = verify(all_declarations) if args.build else None
    print(f"Declarations verified in this invocation: {checked if checked is not None else 'not checked'}")
    print("Full book complete: NO" if completion_errors(manifest, True)
          else "Full book complete: YES" if args.build else "Full book complete: not checked")
    return 0


if __name__ == "__main__":
    sys.exit(main())
