"""Regression checks for false coverage claims and Halmos source boundaries."""
import copy
import json
from pathlib import Path
import tempfile
import unittest

import check_coverage as shared
import check_halmos_coverage as coverage
from inventory_halmos import section_at, generate, SOURCE_ID, SOURCE_SHA, NAMED


class HalmosCoverageTests(unittest.TestCase):
    def setUp(self):
        self.manifest = json.loads(coverage.MANIFEST.read_text(encoding="utf-8"))

    def test_current_manifest(self):
        self.assertEqual(coverage.validate_manifest(self.manifest), [])

    def test_dependency_cycle_is_rejected(self):
        row = self.manifest["items"][0]
        row["dependencies"] = [row["id"]]
        self.assertTrue(any("Dependency cycle" in e for e in coverage.validate_manifest(self.manifest)))

    def test_extra_forbidden_tactics(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "Halmos").mkdir()
            for tactic in ("native_decide", "exact?", "apply?", "simp?", "aesop?"):
                (root / "Halmos/Bad.lean").write_text(f"theorem bad : True := by {tactic}\n")
                self.assertTrue(coverage.policy_errors(root), tactic)

    def test_missing_named_result(self):
        self.manifest["items"] = [i for i in self.manifest["items"]
                                  if i.get("original_identifier") != "Cantor's theorem"]
        self.assertIn("Known named heading mismatch", coverage.validate_manifest(self.manifest))

    def test_missing_page(self):
        self.manifest["pages"].pop()
        self.assertIn("Page accounting is incomplete", coverage.validate_manifest(self.manifest))

    def test_missing_section(self):
        self.manifest["sections"].pop()
        self.assertIn("Section accounting mismatch", coverage.validate_manifest(self.manifest))

    def test_invented_numbering(self):
        self.manifest["items"][0]["original_number"] = 1
        self.assertTrue(any("invented source numbering" in e for e in coverage.validate_manifest(self.manifest)))

    def test_unreviewed_promotion(self):
        row = self.manifest["items"][0]
        row["source_review"] = "pending"
        row["status"] = "verified"
        self.assertTrue(any("missing source review" in e for e in coverage.validate_manifest(self.manifest)))

    def test_false_completion_flag(self):
        self.manifest["full_source_inventory_complete"] = True
        self.manifest["items"][0]["status"] = "inventoried"
        self.assertTrue(coverage.completion_errors(self.manifest))

    def test_index_is_not_body(self):
        row = self.manifest["items"][0]
        row["source"].update(pdf_page=110, printed_page="102", line_start=31)
        row["section"] = 25
        self.assertTrue(any("outside book body" in e for e in coverage.validate_manifest(self.manifest)))

    def test_wrong_book(self):
        self.manifest["items"][0]["readable_alias"] = "Landau.WrongBook"
        self.assertTrue(any("wrong namespace" in e for e in coverage.validate_manifest(self.manifest)))

    def test_consistently_wrong_page_labels(self):
        for p in self.manifest["pages"]:
            if p["pdf_page"] == 11:
                p["printed_page"] = "4"
        for i in self.manifest["items"]:
            if i["source"]["pdf_page"] == 11:
                i["source"]["printed_page"] = "4"
        self.assertIn("Incorrect page mapping", coverage.validate_manifest(self.manifest))

    def test_section_boundaries(self):
        self.assertEqual(section_at(11), 1)
        self.assertEqual(section_at(12), 2)
        self.assertEqual(section_at(110), 25)

    def test_placeholders_are_detected_in_scope(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "Landau.lean").write_text("theorem foreign : True := True.intro\n")
            (root / "Halmos.lean").write_text("theorem bad : True := by sorry\n")
            errors = shared.check_sources(root, [], {"Halmos", "Halmos.lean"})
            self.assertTrue(any("forbidden token sorry" in e for e in errors))
            self.assertFalse(any("foreign" in e for e in errors))

    def test_nonexistent_implementation(self):
        row = copy.deepcopy(next(i for i in self.manifest["items"] if i["status"] != "documented"))
        row.update(status="verified", lean_file="Halmos/Absent.lean")
        with tempfile.TemporaryDirectory() as directory:
            self.assertTrue(any("implementation file missing" in e
                                for e in shared.check_sources(Path(directory), [row], {"Halmos"})))

    def test_completed_page_requires_evidence(self):
        self.manifest["page_audits"].pop("21")
        self.assertTrue(any("missing matching audit evidence" in e
                            for e in coverage.validate_manifest(self.manifest)))

    def test_completed_page_fingerprint_must_match(self):
        self.manifest["page_audits"]["21"]["librarian_text_sha256"] = "0" * 64
        self.assertTrue(any("missing matching audit evidence" in e
                            for e in coverage.validate_manifest(self.manifest)))

    def test_deleting_audited_item_is_detected(self):
        removed = self.manifest["page_audits"]["21"]["item_ids"][0]
        self.manifest["items"] = [r for r in self.manifest["items"] if r["id"] != removed]
        self.assertTrue(any("audit item accounting mismatch" in e
                            for e in coverage.validate_manifest(self.manifest)))

    def test_completed_page_cannot_have_pending_candidate(self):
        row = next(r for r in self.manifest["items"] if r["source"]["pdf_page"] == 21)
        row.update(status="located", kind="prose-candidate")
        self.assertTrue(any("incomplete items on completed page" in e
                            for e in coverage.validate_manifest(self.manifest)))

    def test_exclusion_must_reference_existing_item(self):
        self.manifest["excluded_candidates"][0]["covered_by"] = ["absent-item"]
        self.assertTrue(any("exclusion references missing item" in e
                            for e in coverage.validate_manifest(self.manifest)))

    def test_deleting_audited_exclusion_is_detected(self):
        self.manifest["excluded_candidates"].pop(0)
        self.assertTrue(any("audit exclusion accounting mismatch" in e
                            for e in coverage.validate_manifest(self.manifest)))

    def test_source_lines_are_bounded(self):
        self.manifest["items"][0]["source"]["line_start"] = 10000
        self.assertTrue(any("source line exceeds page" in e
                            for e in coverage.validate_manifest(self.manifest)))

    def test_documented_metatheorem_requires_reason(self):
        row = next(r for r in self.manifest["items"] if r["kind"] == "metatheorem")
        row["status"] = "documented"
        row.pop("documented_reason", None)
        self.assertTrue(any("documented item requires" in e
                            for e in coverage.validate_manifest(self.manifest)))
        row["documented_reason"] = "Owner excludes source-axiom metatheory."
        self.assertFalse(any("documented item requires" in e
                             for e in coverage.validate_manifest(self.manifest)))

    def test_ordinary_theorem_cannot_be_documented(self):
        row = next(r for r in self.manifest["items"] if r["kind"] == "theorem")
        row.update(status="documented", documented_reason="Not a proof")
        self.assertTrue(any("documented item requires" in e
                            for e in coverage.validate_manifest(self.manifest)))

    def test_generator_rejects_named_heading_exclusion(self):
        # Synthetic source fixture: no book cache is needed to run these tests.
        pages = []
        for pdf in range(1, 113):
            last = max([line for p, line in NAMED if p == pdf] + [1])
            lines = [f"{line}| fixture" for line in range(1, last + 1)]
            pages.append(dict(pdf_page=pdf, printed_page=None, text="\n".join(lines)))
        source = dict(source_id=SOURCE_ID, book=dict(sha256=SOURCE_SHA), pages=pages)
        key = generate(source)["items"][0]["id"]
        with self.assertRaisesRegex(ValueError, "Only unreviewed prose"):
            generate(source, exclusions={key: dict(reason="Not allowed")})


if __name__ == "__main__":
    unittest.main()
