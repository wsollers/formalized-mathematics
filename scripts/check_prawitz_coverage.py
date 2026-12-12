"""Fail-closed Prawitz bootstrap check; not yet a source inventory validator."""
import argparse
import json
import re
import sys

import check_coverage as shared

MANIFEST = shared.ROOT / "Prawitz/NaturalDeduction/coverage/manifest.json"


def validate_manifest(manifest):
    """Do not permit invented source claims while source access is unresolved."""
    errors = []
    expected = {
        "schema_version": 1, "phase": "source-blocked",
        "requested_author": "Dag Prawitz", "requested_title": "Natural Deduction",
        "source_id": None, "source_sha256": None, "edition": None,
        "pdf_page_count": None, "full_source_inventory_complete": False,
        "pages": [], "items": [], "supporting_declarations": [],
        "page_audits": {}, "excluded_candidates": [],
    }
    for key, value in expected.items():
        if key not in manifest or type(manifest[key]) is not type(value) or manifest[key] != value:
            errors.append(f"{key}: incompatible with source-blocked bootstrap; establish source-specific validation first")
    issues = manifest.get("source_issues", [])
    if (not isinstance(issues, list) or len(issues) != 1
            or not isinstance(issues[0], dict)
            or issues[0].get("id") != "SOURCE-ACCESS"
            or issues[0].get("status") != "blocked"
            or not issues[0].get("reason")
            or not issues[0].get("resolution_required")
            or issues[0].get("evidence") != "Prawitz/NaturalDeduction/SOURCE.md"):
        errors.append("Missing explicit source-access blocker")
    return errors


def completion_errors(_manifest):
    # Unconditional until an inspected source establishes the validator.
    # Empty arrays must never imply full coverage.
    return ["Source identity and edition are unknown",
            "Full source inventory and page review have not begun",
            "Source-specific acceptance validation is not established"]


def policy_errors(root):
    errors = shared.check_sources(root, [], {"Prawitz", "Prawitz.lean"})
    for path in [root / "Prawitz.lean", *sorted((root / "Prawitz").rglob("*.lean"))]:
        code = shared.lean_code(path.read_text(encoding="utf-8"))
        if re.search(r"\bnative_decide\b|\b(?:exact|apply|simp|aesop)\?", code):
            errors.append(f"{path}: forbidden tactic")
        for line in code.splitlines():
            if re.match(r"\s*(?:public\s+)?import\b", line):
                if line.strip() != "import Prawitz.NaturalDeduction":
                    errors.append(f"{path}: unexpected bootstrap import")
    if (root / "README.md").read_bytes():
        errors.append("Root README.md must remain empty")
    if (root / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.32.1":
        errors.append("Unexpected Lean toolchain")
    return errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true")
    parser.add_argument("--require-complete", action="store_true")
    args = parser.parse_args()
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    errors = validate_manifest(manifest) + policy_errors(shared.ROOT)
    if args.require_complete:
        errors += completion_errors(manifest)
        if not args.build:
            errors.append("Complete acceptance requires --build")
    print("Source: BLOCKED; recorded items: 0; book item count: UNKNOWN")
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    checked = shared.verify([], module="Prawitz", directory="prawitz-coverage") if args.build else None
    print(f"Declarations verified in this invocation: {checked if checked is not None else 'not checked'}")
    print("Full book complete: NO (source access blocked)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
