"""Regression checks for false coverage claims and Halmos source boundaries."""
import copy
import json
from pathlib import Path
import tempfile
import unittest

import check_coverage as shared
import check_halmos_coverage as coverage
from inventory_halmos import section_at


class HalmosCoverageTests(unittest.TestCase):
    def setUp(self):
        self.manifest = json.loads(coverage.MANIFEST.read_text(encoding="utf-8"))

    def test_current_manifest(self):
        self.assertEqual(coverage.validate_manifest(self.manifest), [])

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
        row = next(i for i in self.manifest["items"] if i["status"] == "located")
        row["status"] = "verified"
        self.assertTrue(any("missing source review" in e for e in coverage.validate_manifest(self.manifest)))

    def test_false_completion_flag(self):
        self.manifest["full_source_inventory_complete"] = True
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
        row = copy.deepcopy(next(i for i in self.manifest["items"] if i["status"] == "inventoried"))
        row.update(status="verified", lean_file="Halmos/Absent.lean")
        with tempfile.TemporaryDirectory() as directory:
            self.assertTrue(any("implementation file missing" in e
                                for e in shared.check_sources(Path(directory), [row], {"Halmos"})))


if __name__ == "__main__":
    unittest.main()
