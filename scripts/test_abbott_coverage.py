"""Acceptance regressions: source review and proof checks must fail closed."""
import copy
import json
from pathlib import Path
import tempfile
import unittest

import check_abbott_coverage as checker


class AbbottCoverageTests(unittest.TestCase):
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

    def test_printed_page_offsets_at_omitted_blanks(self):
        for pdf, printed in [(50, "37"), (51, "39"), (121, "109"), (122, "111"),
                             (178, "167"), (179, "169"), (223, "213"), (224, "215"),
                             (312, "303"), (313, "305"), (320, "312")]:
            self.assertEqual(checker.printed_page(pdf), printed)

    def test_wrong_printed_page_is_rejected(self):
        self.reviewed()["source"]["printed_page"] = "999"
        self.reject("source span")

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
        row = next(i for i in self.m["items"] if i["status"] == "located")
        self.m["items"].remove(row)
        self.reject("silently dropped")

    def test_unsupported_inventory_completion(self):
        self.m["full_source_inventory_complete"] = True
        self.reject("Unsupported full inventory")
        self.assertTrue(checker.completion_errors(self.m))

    def test_forged_completed_page(self):
        next(p for p in self.m["pages"] if p["unnumbered_review"] == "pending")["unnumbered_review"] = "complete"
        self.reject("missing matching image-audit")

    def test_audit_drops_item(self):
        self.m["page_audits"]["14"]["item_ids"] = []
        self.reject("audited item spans mismatch")

    def test_exclusion_requires_reason(self):
        next(iter(self.m["excluded_candidates"].values()))["reason"] = ""
        self.reject("exclusion lacks reviewed rationale")

    def test_disputed_source_statement_cannot_be_verified(self):
        row = self.reviewed()
        row["statement_validity"] = "false-as-stated"
        row["status"] = "verified"
        self.reject("disputed source statement")

    def test_ambiguity_requires_issue_record(self):
        row = self.reviewed()
        row["statement_validity"] = "ambiguous"
        row["issue_id"] = "missing"
        self.reject("unknown source issue")

    def test_unregistered_helper_and_placeholder(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "Abbott").mkdir()
            (root / "Abbott/Bad.lean").write_text(
                "namespace Abbott\ntheorem hidden : True := by sorry\nend Abbott\n",
                encoding="utf-8")
            errors = checker.shared.check_sources(root, [], {"Abbott"})
            self.assertTrue(any("not registered" in e for e in errors))
            self.assertTrue(any("forbidden token sorry" in e for e in errors))

    def test_direct_alias_required(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "Abbott").mkdir()
            (root / "Abbott/Test.lean").write_text(
                "namespace Abbott\ntheorem result : True := True.intro\n"
                "abbrev Alias := True\nend Abbott\n", encoding="utf-8")
            item = {"id": "test", "status": "implemented", "lean_declaration": "Abbott.result",
                    "readable_alias": "Abbott.Alias", "lean_file": "Abbott/Test.lean"}
            errors = checker.shared.check_sources(root, [item], {"Abbott"})
            self.assertTrue(any("direct abbrev alias missing" in e for e in errors))


if __name__ == "__main__":
    unittest.main()
