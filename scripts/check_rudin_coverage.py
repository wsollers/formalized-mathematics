"""Check Rudin's incremental coverage; strict acceptance rejects pending review."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys

import check_coverage as shared
from inventory_rudin import numbered_headings_reviewed
from inventory_rudin import DEST, SOURCE_ID, SOURCE_SHA, PREFIX, CHAPTERS, printed_page, chapter_at, generate

MANIFEST = DEST / "manifest.json"
STATES = {"located", "inventoried", "implemented", "verified"}
# Tracked project navigation in 514ac64, normalized for Windows checkouts.
README_SHA256 = "32ccc32e50148a1c6641e4d16e3b4dbb3592246b3d1b985aa1f11535aefc35a1"


def resolution_errors(m):
    """Require item-specific proof evidence, even for a shared source issue."""
    errors = []
    issues = {i["id"]: i for i in m["source_issues"]}
    if len(issues) != len(m["source_issues"]):
        errors.append("Duplicate source issue")
    rows = {r["id"]: r for r in m["items"] + m["supporting_declarations"]}
    expected = {}
    for row in m["items"]:
        if row.get("issue_id"):
            expected.setdefault(row["issue_id"], set()).add(row["id"])
    for key, issue in issues.items():
        if issue["status"] != "resolved":
            continue
        if key in {"OCR-PROVENANCE", "FULL-BOOK-INVENTORY"}:
            if not issue.get("reviewed_scope") or key in expected:
                errors.append(f"{key}: invalid review scope")
            continue
        decisions = issue.get("resolutions", {})
        if not decisions or set(decisions) != expected.get(key, set()):
            errors.append(f"{key}: incomplete resolution coverage")
            continue
        for item, decision in decisions.items():
            row = rows[item]
            outcome = {"false-as-stated": "refuted", "ambiguous": "convention"}.get(
                row.get("statement_validity"), "transcription")
            if outcome != decision.get("outcome") or not decision.get("rationale", "").strip():
                errors.append(f"{item}: invalid resolution outcome")
            evidence = decision.get("evidence", [])
            if (len(set(evidence)) < 2 or len(set(evidence)) != len(evidence)
                    or any(rows.get(e, {}).get("status") != "verified" for e in evidence)
                    or (item in evidence) != (outcome == "transcription")):
                errors.append(f"{item}: invalid resolution evidence")
    return errors


def correction_errors(m):
    """Check separate, source-linked corrections. Never promote their originals."""
    errors = []
    originals = {r["id"]: r for r in m["items"]
                 if r.get("statement_validity") in {"false-as-stated", "ambiguous"}}
    rows = {r["id"]: r for r in m["items"] + m["supporting_declarations"]}
    entries = m.get("corrections", [])
    if Counter(c.get("original_id") for c in entries) != Counter(originals.keys()):
        errors.append("Expected one correction per disputed original")
    for entry in entries:
        key = entry.get("original_id")
        if key not in originals:
            continue
        if entry.get("id") != key + ".corrected" or entry["id"] in rows:
            errors.append(f"{key}: invalid correction ID")
        if entry.get("status") != "verified" or not entry.get("formulation", "").strip():
            errors.append(f"{key}: missing verified corrected formulation")
        proofs = entry.get("proof_ids", [])
        if not proofs or len(set(proofs)) != len(proofs):
            errors.append(f"{key}: missing or repeated correction proof")
        for proof in proofs:
            row = rows.get(proof, {})
            if (row.get("status") != "verified" or row.get("kind") == "definition"
                    or not row.get("readable_alias") or not row.get("lean_declaration")
                    or not row.get("lean_file", "")
                    or f"/Chapter{originals[key]['chapter']:02}/" not in row["lean_file"]):
                errors.append(f"{key}: invalid correction proof {proof}")
    # Detect a swapped theorem, an omitted subpart or a changed formulation,
    # including replacements by valid but unrelated theorems in the same chapter.
    if entries != json.loads((DEST / "corrections.json").read_text(encoding="utf-8")):
        errors.append("Corrections differ from reviewed formulations and proof IDs")
    return errors


def corrected_audit_errors(m, dependencies):
    """Check the particular proof constants and aliases in the current compiler report."""
    rows = {r["id"]: r for r in m["items"] + m["supporting_declarations"]}
    errors = []
    for entry in m["corrections"]:
        for proof in entry["proof_ids"]:
            row = rows[proof]
            name = row["lean_declaration"]
            if name not in dependencies or row["readable_alias"] not in dependencies:
                errors.append(f"{proof}: correction theorem or alias absent from compiler audit")
            code = shared.lean_code((shared.ROOT / row["lean_file"]).read_text(encoding="utf-8"))
            short = re.escape(name.rsplit(".", 1)[-1])
            if not re.search(rf"^\s*(?:theorem|lemma)\s+{short}\b", code, re.M):
                errors.append(f"{proof}: expected a theorem proving the correction")
    return errors


def validate_manifest(m):
    errors = resolution_errors(m) + correction_errors(m)
    if m.get("source_id") != SOURCE_ID or m.get("source_sha256") != SOURCE_SHA:
        errors.append("Wrong Rudin source identity")
    pages = m["pages"]
    if m.get("pdf_pages") != 351 or [p["pdf_page"] for p in pages] != list(range(1, 352)):
        errors.append("Incomplete PDF page accounting")
    expected_chapters = [{"number": n, "title": t, "printed_page": s, "pdf_page": s + 9,
                          "exercises_printed_page": e} for n, s, e, t in CHAPTERS]
    if m.get("chapters") != expected_chapters:
        errors.append("Chapter contents mismatch")
    page_map = {p["pdf_page"]: p for p in pages}
    items, helpers = m["items"], m.get("supporting_declarations", [])
    if m.get("numbered_heading_inventory_complete") and not numbered_headings_reviewed(items):
        errors.append("Numbered heading missing image-reviewed item")
    issue_ids = {issue["id"] for issue in m.get("source_issues", [])}
    ids = [r["id"] for r in items + helpers]
    if len(ids) != len(set(ids)):
        errors.append("Duplicate item/helper IDs")
    candidates = m["candidate_register"]
    candidate_ids = {c["id"] for c in candidates}
    if len(candidate_ids) != len(candidates):
        errors.append("Duplicate candidate IDs")
    excluded = m["excluded_candidates"]
    if set(excluded) & set(ids) or set(excluded) - candidate_ids:
        errors.append("Overlapping or orphaned exclusions")
    if candidate_ids - set(ids) - set(excluded):
        errors.append("Source candidate silently dropped")

    def location_errors(r):
        src = r.get("source", {})
        pdf = src.get("pdf_page", 0)
        end_pdf = src.get("pdf_page_end", pdf)
        start, end = src.get("line_start", 0), src.get("line_end", 0)
        if (src.get("source_id") != SOURCE_ID or not 10 <= pdf <= end_pdf <= 343
                or pdf not in page_map or end_pdf not in page_map
                or not 1 <= start <= page_map.get(pdf, {}).get("line_count", 0)
                or not 1 <= end <= page_map.get(end_pdf, {}).get("line_count", 0)
                or (pdf == end_pdf and end < start)
                or src.get("printed_page") != printed_page(pdf)):
            errors.append(f"{r['id']}: invalid source span")
        elif r.get("chapter") != chapter_at(pdf):
            errors.append(f"{r['id']}: wrong chapter")

    names = []
    for row in candidates:
        location_errors(row)
        if row["id"] != f"P{row['source']['pdf_page']:03}L{row['source']['line_start']:03}":
            errors.append(f"{row['id']}: unstable candidate ID")
    for row in items + helpers:
        key = row["id"]
        if row.get("issue_id") and row["issue_id"] not in issue_ids:
            errors.append(f"{key}: unknown source issue")
        if row.get("statement_validity") in {"false-as-stated", "ambiguous"}:
            if row.get("status") != "inventoried" or not row.get("issue_id"):
                errors.append(f"{key}: disputed source statement cannot be promoted to verified mathematics")
        if row.get("status") not in STATES:
            errors.append(f"{key}: invalid status")
        for field in ("lean_declaration", "readable_alias"):
            name = row.get(field)
            if name:
                names.append(name)
                if not name.startswith(PREFIX + "."):
                    errors.append(f"{key}: wrong declaration namespace")
        if row.get("readable_alias") and not re.fullmatch(r"[A-Z][A-Za-z0-9]*", row["readable_alias"].rsplit(".", 1)[-1]):
            errors.append(f"{key}: alias must be PascalCase")
        if row in helpers:
            if not row.get("purpose") or row.get("status") not in {"implemented", "verified"}:
                errors.append(f"{key}: invalid helper")
        else:
            location_errors(row)
            if row.get("status") != "located":
                if row.get("source_review") != "image-reviewed":
                    errors.append(f"{key}: image review required for this OCR source")
                if not row.get("summary") or row.get("dependencies") is None:
                    errors.append(f"{key}: missing statement/dependency review")
                if row.get("kind") == "source-candidate":
                    errors.append(f"{key}: unclassified candidate promoted")
                if not row.get("lean_declaration") or not row.get("readable_alias"):
                    errors.append(f"{key}: missing planned declaration/alias")
        if row.get("status") in {"implemented", "verified"}:
            path = row.get("lean_file")
            if not isinstance(path, str) or not path.startswith("Rudin/") or ".." in path.split("/"):
                errors.append(f"{key}: invalid Lean file")
        for dep in row.get("dependencies") or []:
            if dep not in ids:
                errors.append(f"{key}: unknown dependency {dep}")
    if len(names) != len(set(names)):
        errors.append("Duplicate declarations or aliases")
    graph = {r["id"]: r.get("dependencies") or [] for r in items + helpers}
    active, done = set(), set()
    def visit(key):
        if key in active:
            errors.append(f"Dependency cycle: {key}")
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
    for key, ex in excluded.items():
        if not ex.get("reason") or ex.get("source_review") != "image-reviewed":
            errors.append(f"{key}: exclusion lacks reviewed rationale")
        for target in ex.get("covered_by", []):
            if target not in ids:
                errors.append(f"{key}: exclusion references unknown item")
    candidate_map = {c["id"]: c for c in candidates}
    for page in pages:
        pdf = page["pdf_page"]
        if page.get("printed_page") != printed_page(pdf):
            errors.append(f"PDF {pdf}: printed-page mismatch")
        if not re.fullmatch(r"[0-9a-f]{64}", page.get("source_text_sha256", "")):
            errors.append(f"PDF {pdf}: missing OCR fingerprint")
        state = page.get("unnumbered_review")
        if state not in {"pending", "in-progress", "complete"}:
            errors.append(f"PDF {pdf}: invalid review status")
        if state != "complete":
            continue
        audit = m["page_audits"].get(str(pdf), {})
        if (audit.get("status") != "complete" or audit.get("method") != "image-reviewed"
                or not audit.get("scope_note")
                or audit.get("source_text_sha256") != page["source_text_sha256"]):
            errors.append(f"PDF {pdf}: missing matching image-audit evidence")
        actual = {r["id"] for r in items if r["source"]["pdf_page"] <= pdf <= r["source"].get("pdf_page_end", r["source"]["pdf_page"])}
        if set(audit.get("item_ids", [])) != actual:
            errors.append(f"PDF {pdf}: audited item spans mismatch")
        if any(r["status"] == "located" or r["kind"] == "source-candidate" for r in items if r["id"] in actual):
            errors.append(f"PDF {pdf}: unresolved candidate on completed page")
        actual_ex = {key for key in excluded if key in candidate_map and candidate_map[key]["source"]["pdf_page"] == pdf}
        if set(audit.get("excluded_ids", [])) != actual_ex:
            errors.append(f"PDF {pdf}: excluded candidate accounting mismatch")
    if m.get("full_source_inventory_complete"):
        if inventory_errors(m):
            errors.append("Unsupported full inventory claim")
    return errors


def inventory_errors(m):
    errors = resolution_errors(m)
    if not m.get("numbered_heading_inventory_complete"):
        errors.append("Numbered headings and exercise subparts are not fully audited")
    if any(p["unnumbered_review"] != "complete" for p in m["pages"]):
        errors.append("Page-by-page source audit is incomplete")
    if any(i["status"] == "located" or i["kind"] == "source-candidate" for i in m["items"]):
        errors.append("Unreviewed source candidates remain")
    if any(i["status"] != "resolved" for i in m.get("source_issues", [])):
        errors.append("Unresolved source-review issues remain")
    return errors


def completion_errors(m):
    errors = inventory_errors(m)
    if not m.get("full_source_inventory_complete"):
        errors.append("Full source inventory is incomplete")
    if any(i["status"] != "verified" for i in m["items"] + m.get("supporting_declarations", [])):
        errors.append("Unverified source items or helpers remain")
    return errors


def resolved_errors(m):
    """Require evidence for each exception without asserting literal proof."""
    errors = inventory_errors(m)
    if not m.get("full_source_inventory_complete"):
        errors.append("Full source inventory is incomplete")
    issues = {i["id"]: i for i in m["source_issues"]}
    for row in m["items"]:
        if row["status"] == "verified":
            continue
        issue = issues.get(row.get("issue_id"), {})
        if (row["status"] != "inventoried"
                or row.get("statement_validity") not in {"false-as-stated", "ambiguous"}
                or issue.get("status") != "resolved"
                or row["id"] not in issue.get("resolutions", {})):
            errors.append(f"{row['id']}: unresolved source item")
    if any(row["status"] != "verified" for row in m["supporting_declarations"]):
        errors.append("Unverified helpers remain")
    return errors


def policy_errors(root):
    errors = []
    for path in [root / "Rudin.lean", *sorted((root / "Rudin").rglob("*.lean"))]:
        code = shared.lean_code(path.read_text(encoding="utf-8"))
        if re.search(r"\bnative_decide\b|\b(?:exact|apply|simp|aesop)\?", code):
            errors.append(f"{path}: forbidden tactic")
        if re.search(r"^\s*(?:public\s+)?import\s+Mathlib\s*$", code, re.M):
            errors.append(f"{path}: use specific Mathlib imports")
    readme = (root / "README.md").read_bytes().replace(b"\r\n", b"\n")
    if hashlib.sha256(readme).hexdigest() != README_SHA256:
        errors.append("Root README differs from the reviewed project README")
    if (root / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.32.1":
        errors.append("Unexpected toolchain")
    manifest = json.loads((root / "lake-manifest.json").read_text())
    if not any(p["name"] == "mathlib" and p["rev"] == "520045ab14e26149ee970e2e617ca04b09bde5d6" for p in manifest["packages"]):
        errors.append("Unexpected Mathlib pin")
    return errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true")
    parser.add_argument("--require-complete", action="store_true")
    parser.add_argument("--require-resolved", action="store_true",
                        help="require reviewed evidence for every dispute and proofs for all other items")
    parser.add_argument("--require-corrected", action="store_true",
                        help="audit reviewed corrections as well as resolutions and ordinary proofs")
    parser.add_argument("--source", type=Path)
    args = parser.parse_args()
    m = json.loads(MANIFEST.read_text(encoding="utf-8"))
    rows = m["items"] + m.get("supporting_declarations", [])
    errors = validate_manifest(m) + shared.check_sources(shared.ROOT, rows, {"Rudin", "Rudin.lean"}) + policy_errors(shared.ROOT)
    if args.source and generate(json.loads(args.source.read_text(encoding="utf-8"))) != m:
        errors.append("Manifest does not match source cache and curated registers")
    if args.require_complete:
        errors += completion_errors(m)
        if not args.build or not args.source:
            errors.append("Complete acceptance requires --build and --source")
    if args.require_resolved or args.require_corrected:
        errors += resolved_errors(m)
        if not args.build or not args.source:
            errors.append("Resolution audit requires --build and --source")
    print("Recorded statuses:", dict(Counter(i["status"] for i in m["items"])))
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    checked = shared.verify(rows, module="Rudin", directory="rudin-coverage") if args.build else None
    print("Declarations verified in this invocation:", checked if checked is not None else "not checked")
    if args.require_resolved:
        print("Resolution audit passed. Disputed originals are excluded from verified counts.")
    if args.require_corrected:
        report = shared.ROOT / ".lake" / "rudin-coverage" / "verification.json"
        audit = json.loads(report.read_text(encoding="utf-8"))
        errors = corrected_audit_errors(m, audit["axiom_dependencies"])
        if errors:
            print("\n".join(errors), file=sys.stderr)
            return 1
        print("Verified corrected formulations:", len(m["corrections"]))
        print("Original disputes retained. Literal completion is checked separately.")
    print("Full book complete: NO" if completion_errors(m) else "Full book complete: YES" if args.build else "Full book complete: not checked")
    return 0


if __name__ == "__main__":
    sys.exit(main())
