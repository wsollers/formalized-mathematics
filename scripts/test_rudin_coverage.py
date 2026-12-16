"""Acceptance regressions: source review and proof checks must fail closed."""
import copy
import json
from pathlib import Path
import tempfile
import unittest

import check_rudin_coverage as checker


class RudinCoverageTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = json.loads(checker.MANIFEST.read_text(encoding="utf-8"))

    def setUp(self):
        self.m = copy.deepcopy(self.original)

    def reviewed(self):
        return next(i for i in self.m["items"] if i["status"] != "located")

    def reject(self, pattern):
        self.assertTrue(any(pattern in e for e in checker.validate_manifest(self.m)))

    def test_valid_increment(self):
        self.assertEqual(checker.validate_manifest(self.m), [])

    def test_corrections_preserve_originals(self):
        originals = {i["id"]: i for i in self.m["items"] if i.get("statement_validity")}
        self.assertEqual(len(originals), 24)
        self.assertEqual(sum(i["statement_validity"] == "ambiguous" for i in originals.values()), 5)
        self.assertEqual(checker.correction_errors(self.m), [])
        for entry in self.m["corrections"]:
            self.assertEqual(originals[entry["original_id"]]["status"], "inventoried")
        self.assertTrue(checker.completion_errors(self.m))

    def test_missing_correction(self):
        self.m["corrections"].pop()
        self.reject("one correction per disputed original")

    def test_duplicate_correction(self):
        self.m["corrections"].append(self.m["corrections"][0])
        self.reject("one correction per disputed original")

    def test_counterexample_cannot_replace_correction(self):
        correction = next(c for c in self.m["corrections"] if "exercise_9_31" in c["id"])
        correction["proof_ids"] = [next(i["id"] for i in self.m["items"]
                                        if i["readable_alias"].endswith(".QuadraticClassification"))]
        self.reject("differ from reviewed formulations")

    def test_correction_requires_verified_helper(self):
        proof = self.m["corrections"][0]["proof_ids"][0]
        next(i for i in self.m["supporting_declarations"] if i["id"] == proof)["status"] = "implemented"
        self.reject("invalid correction proof")

    def test_incomplete_multipart_correction(self):
        next(c for c in self.m["corrections"] if "exercise_5_13" in c["id"])["proof_ids"].pop()
        self.reject("differ from reviewed formulations")

    def test_correction_alias_must_be_in_compiler_report(self):
        dependencies = {r["lean_declaration"]: [] for r in
                        self.m["items"] + self.m["supporting_declarations"]}
        errors = checker.corrected_audit_errors(self.m, dependencies)
        self.assertTrue(any("alias absent" in e for e in errors))

    def test_wrong_pdf_identity(self):
        self.m["source_sha256"] = "0" * 64
        self.reject("source identity")

    def test_missing_page(self):
        self.m["pages"].pop()
        self.reject("page accounting")

    def test_impossible_locator(self):
        self.reviewed()["source"]["line_end"] = 100000
        self.reject("source span")

    def test_missing_image_review(self):
        self.reviewed()["source_review"] = "text-reviewed"
        self.reject("image review required")

    def test_missing_alias(self):
        self.reviewed()["readable_alias"] = None
        self.reject("missing planned declaration/alias")

    def test_unknown_dependency(self):
        self.reviewed()["dependencies"] = ["missing"]
        self.reject("unknown dependency")

    def test_cycle(self):
        row = self.reviewed()
        row["dependencies"] = [row["id"]]
        self.reject("Dependency cycle")

    def test_dropped_candidate(self):
        key = self.m["candidate_register"][0]["id"]
        self.m["excluded_candidates"].pop(key, None)
        self.m["items"] = [r for r in self.m["items"] if r["id"] != key]
        self.reject("silently dropped")

    def test_missing_numbered_exercise(self):
        self.m["numbered_heading_inventory_complete"] = True
        self.m["items"] = [r for r in self.m["items"]
                           if ".exercise_11_18" not in (r.get("lean_declaration") or "")]
        self.reject("Numbered heading missing")

    def test_unsupported_inventory_completion(self):
        self.m["source_issues"][0]["status"] = "open"
        self.m["full_source_inventory_complete"] = True
        self.reject("Unsupported full inventory")
        self.assertTrue(checker.completion_errors(self.m))

    def test_inventory_is_distinct_from_literal_proofs(self):
        self.assertTrue(self.m["full_source_inventory_complete"])
        self.assertEqual(checker.inventory_errors(self.m), [])
        self.assertEqual(checker.resolved_errors(self.m), [])
        self.assertIn("Unverified source items or helpers remain", checker.completion_errors(self.m))

    def test_resolution_audit_rejects_ordinary_proof_gap(self):
        next(i for i in self.m["items"] if not i.get("issue_id"))["status"] = "inventoried"
        self.assertTrue(any("unresolved source item" in e for e in checker.resolved_errors(self.m)))

    def test_resolution_audit_rejects_missing_counterexample_proof(self):
        proof = next(i for i in self.m["supporting_declarations"]
                     if i["id"] == "support.ch10.helper_refute_10_43_b_converse")
        proof["status"] = "implemented"
        self.reject("invalid resolution evidence")
        self.assertIn("Unverified helpers remain", checker.resolved_errors(self.m))

    def test_readme_matches_tracked_navigation_with_either_line_ending(self):
        root = checker.shared.ROOT
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            for name in ("lean-toolchain", "lake-manifest.json"):
                (path / name).write_bytes((root / name).read_bytes())
            (path / "Rudin.lean").write_bytes(b"")
            data = (root / "README.md").read_bytes().replace(b"\r\n", b"\n")
            for sep in (b"\n", b"\r\n"):
                (path / "README.md").write_bytes(data.replace(b"\n", sep))
                self.assertEqual(checker.policy_errors(path), [])
            (path / "README.md").write_bytes(data + b"extra")
            self.assertTrue(any("README" in e for e in checker.policy_errors(path)))

    def test_shared_issue_requires_both_decisions(self):
        issue = next(i for i in self.m["source_issues"] if len(i.get("resolutions", {})) == 2)
        issue["resolutions"].popitem()
        self.reject("incomplete resolution coverage")

    def decision(self, outcome):
        return next(d for i in self.m["source_issues"] for d in i.get("resolutions", {}).values()
                    if d["outcome"] == outcome)

    def test_unverified_resolution_evidence(self):
        self.decision("refuted")["evidence"][0] = next(
            i["id"] for i in self.m["items"] if i["status"] == "inventoried")
        self.reject("invalid resolution evidence")

    def test_transcription_must_verify_original(self):
        self.decision("transcription")["evidence"] = self.decision("refuted")["evidence"]
        self.reject("invalid resolution evidence")

    def test_ambiguous_is_not_refuted(self):
        self.decision("convention")["outcome"] = "refuted"
        self.reject("invalid resolution outcome")

    def test_forged_completed_page(self):
        page = self.m["pages"][-1]
        page["unnumbered_review"] = "complete"
        self.m["page_audits"].pop(str(page["pdf_page"]), None)
        self.reject("missing matching image-audit")

    def test_audit_drops_item(self):
        self.m["page_audits"]["11"]["item_ids"] = []
        self.reject("audited item spans mismatch")

    def test_exclusion_requires_reason(self):
        next(iter(self.m["excluded_candidates"].values()))["reason"] = ""
        self.reject("exclusion lacks reviewed rationale")

    def test_disputed_source_statement_cannot_be_verified(self):
        row = next(i for i in self.m["items"] if i.get("statement_validity") == "false-as-stated")
        row["status"] = "verified"
        self.reject("disputed source statement")

    def test_ambiguity_requires_issue_record(self):
        row = next(i for i in self.m["items"] if i.get("statement_validity") == "ambiguous")
        row["issue_id"] = "missing"
        self.reject("unknown source issue")

    def test_unregistered_helper_and_placeholder(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "Rudin").mkdir()
            (root / "Rudin/Bad.lean").write_text(
                "namespace Rudin\ntheorem hidden : True := by sorry\nend Rudin\n",
                encoding="utf-8")
            errors = checker.shared.check_sources(root, [], {"Rudin"})
            self.assertTrue(any("not registered" in e for e in errors))
            self.assertTrue(any("forbidden token sorry" in e for e in errors))

    def test_direct_alias_required(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "Rudin").mkdir()
            (root / "Rudin/Test.lean").write_text(
                "namespace Rudin\ntheorem result : True := True.intro\n"
                "abbrev Alias := True\nend Rudin\n", encoding="utf-8")
            item = {"id": "test", "status": "implemented", "lean_declaration": "Rudin.result",
                    "readable_alias": "Rudin.Alias", "lean_file": "Rudin/Test.lean"}
            errors = checker.shared.check_sources(root, [item], {"Rudin"})
            self.assertTrue(any("direct abbrev alias missing" in e for e in errors))


if __name__ == "__main__":
    unittest.main()
