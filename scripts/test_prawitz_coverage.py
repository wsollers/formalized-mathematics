"""Acceptance regressions: an empty library is not a completed book."""
import copy
import json
import unittest

import check_prawitz_coverage as checker


class BootstrapAcceptanceTests(unittest.TestCase):
    def setUp(self):
        self.manifest = json.loads(checker.MANIFEST.read_text(encoding="utf-8"))

    def test_honest_blocked_manifest(self):
        self.assertEqual(checker.validate_manifest(self.manifest), [])

    def test_empty_inventory_cannot_complete(self):
        self.assertTrue(checker.completion_errors(self.manifest))
        self.manifest["full_source_inventory_complete"] = True
        self.assertTrue(checker.validate_manifest(self.manifest))
        self.assertTrue(checker.completion_errors(self.manifest))

    def test_source_claims_require_new_validator(self):
        for key, value in [("source_id", "invented"), ("pdf_page_count", 100),
                           ("items", [{"status": "verified"}]),
                           ("supporting_declarations", [{"status": "verified"}]),
                           ("pages", [{"pdf_page": 1}])]:
            with self.subTest(key=key):
                manifest = copy.deepcopy(self.manifest)
                manifest[key] = value
                self.assertTrue(checker.validate_manifest(manifest))

    def test_blocker_cannot_disappear(self):
        self.manifest["source_issues"] = []
        self.assertTrue(checker.validate_manifest(self.manifest))

    def test_missing_identity_is_not_explicit_unknown(self):
        del self.manifest["source_sha256"]
        self.assertTrue(checker.validate_manifest(self.manifest))


if __name__ == "__main__":
    unittest.main()
