"""Ensure incomplete or cross-book coverage cannot pass as verified Kaplansky."""
import json
from pathlib import Path
import tempfile
import unittest

import check_coverage as shared
import check_kaplansky_coverage as coverage
from inventory_kaplansky import section_at


class KaplanskyCoverageTests(unittest.TestCase):
    def setUp(self):
        self.manifest = json.loads(coverage.MANIFEST.read_text(encoding="utf-8"))

    def test_current_manifest(self):
        self.assertEqual(coverage.validate_manifest(self.manifest), [])

    def test_missing_final_theorem(self):
        self.manifest["items"] = [i for i in self.manifest["items"] if i["id"] != "theorem-79"]
        self.assertTrue(any("theorem-79" in e for e in coverage.validate_manifest(self.manifest)))

    def test_build_scaffold_is_not_complete_coverage(self):
        self.assertTrue(coverage.completion_errors(self.manifest))
        self.manifest["full_source_inventory_complete"] = True
        self.assertTrue(coverage.completion_errors(self.manifest))

    def test_missing_review_cannot_be_promoted(self):
        row = next(i for i in self.manifest["items"] if i["id"] == "theorem-79")
        row["status"] = "verified"
        self.assertTrue(any("missing source review" in e for e in coverage.validate_manifest(self.manifest)))

    def test_contents_page_cannot_replace_body_page(self):
        row = next(i for i in self.manifest["items"] if i["source"]["pdf_page"] == 16)
        row["source"]["printed_page"] = "viii"
        self.assertTrue(any("invalid printed page" in e for e in coverage.validate_manifest(self.manifest)))

    def test_section_changes_within_page(self):
        self.assertEqual(section_at(23, 17), "1.2")
        self.assertEqual(section_at(23, 20), "1.3")
        self.assertEqual(section_at(28, 37), "1.3")
        self.assertEqual(section_at(28, 38), "1.4")

    def test_book_scope_preserves_placeholder_detection(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "Landau.lean").write_text("theorem foreign : True := True.intro\n")
            (root / "Kaplansky.lean").write_text("theorem bad : True := by sorry\n")
            errors = shared.check_sources(root, [], {"Kaplansky", "Kaplansky.lean"})
            self.assertTrue(any("forbidden token sorry" in e for e in errors))
            self.assertFalse(any("foreign" in e for e in errors))

    def test_alias_cannot_use_other_books_namespace(self):
        self.manifest["items"][0]["readable_alias"] = "Landau.WrongBook"
        self.assertTrue(any("wrong namespace" in e for e in coverage.validate_manifest(self.manifest)))


if __name__ == "__main__":
    unittest.main()
