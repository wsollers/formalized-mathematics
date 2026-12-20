"""Regression tests for the pre-build checks."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from check_build import build_groups, check_build


class BuildTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.book = self.root / "Hunter/Book"
        self.coverage = self.book / "coverage"
        self.coverage.mkdir(parents=True)
        self.write("lakefile.toml", 'defaultTargets = ["Hunter"]\n[[lean_lib]]\nname = "Hunter"')
        self.write("Hunter.lean", "import Hunter.Book")
        self.write("Hunter/Book.lean", "import Hunter.Book.Results")
        self.write("Hunter/Book/Results.lean",
                   "-- sorry\ntheorem result : True := trivial\nabbrev Alias := result")
        self.write("Hunter/Book/coverage/manifest.json", json.dumps([
            dict(id="one", file="Results.lean", dependencies=[], status="implemented",
                 declaration="result", alias="Alias"),
            dict(id="two", file="Results.lean", dependencies=["one"], status="open"),
        ]))
        self.write("Hunter/Book/coverage/issues.json", '{"open": [{"id": "two"}]}')

    def write(self, path, text):
        (self.root / path).write_text(text, encoding="utf-8")

    def test_connected_tree_with_documented_open_item(self):
        self.assertEqual(list(check_build(self.root)), [])

    def test_draft_is_opt_in_and_cannot_be_imported_by_default_targets(self):
        (self.root / "scripts").mkdir()
        self.write("scripts/draft-authors.txt", "Draft\n")
        config = self.root / "lakefile.toml"
        registered = config.read_text() + '\n[[lean_lib]]\nname = "Draft"'
        config.write_text(registered)
        self.write("Draft.lean", "import Draft.Unfinished")
        counts = {}
        self.assertEqual(list(check_build(self.root, counts)), [])
        self.assertEqual(build_groups(counts), ["Hunter"])
        self.write("Hunter.lean", "import Hunter.Book\nimport Draft.Unfinished")
        config.write_text(registered.replace('["Hunter"]', '["Hunter", "Draft"]'))
        errors = list(check_build(self.root))
        self.assertTrue(any("draft author in default targets" in error for error in errors))
        self.assertTrue(any("imports draft module" in error for error in errors))

    def test_ci_builds_each_author_once(self):
        counts = {"Large": 10, "Middle": 6, "Small": 4}
        self.assertEqual(build_groups(counts, limit=2), ["Large", "Middle Small"])

    def test_issue_must_link_to_a_non_open_record(self):
        self.write("Hunter/Book/coverage/issues.json",
                   '{"open": [{"id": "two", "correction": "two", "counterexample": "missing"}]}')
        errors = list(check_build(self.root))
        self.assertTrue(any("unresolved correction" in error for error in errors))
        self.assertTrue(any("unresolved counterexample" in error for error in errors))

    def test_missing_coverage_file(self):
        (self.coverage / "manifest.json").unlink()
        self.assertTrue(any("missing coverage/manifest.json" in error
                            for error in check_build(self.root)))

    def test_omitted_target_and_commented_import(self):
        self.write("lakefile.toml", 'defaultTargets = []\n[[lean_lib]]\nname = "Hunter"')
        self.write("Hunter/Book.lean", "/-\nimport Hunter.Book.Results\n-/")
        errors = list(check_build(self.root))
        self.assertTrue(any("default target" in error for error in errors))
        self.assertTrue(any("Hunter.Book.Results: unreachable" in error for error in errors))

    def test_proof_gap_missing_alias_and_stale_issue(self):
        self.write("Hunter/Book/Results.lean",
                   "theorem result : True := by sorry\n-- abbrev Alias := result")
        self.write("Hunter/Book/coverage/issues.json", '{"open": []}')
        errors = list(check_build(self.root))
        for message in ("unexpected sorry", "missing alias Alias", "issue IDs disagree"):
            self.assertTrue(any(message in error for error in errors))


if __name__ == "__main__":
    unittest.main()
