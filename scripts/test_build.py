"""Regression tests for the pre-build checks."""
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest

from check_build import ROOT, build_groups, check_build
from lean_cache import REPO, select


class ArtifactSelectionTests(unittest.TestCase):
    def test_newest_matching_main_push_output_for_every_author(self):
        runs = [dict(id=i, head_sha=str(i), event=event, head_branch=branch,
                     head_repository={"full_name": REPO}) for i, event, branch in (
                         (1, "push", "main"), (2, "push", "main"),
                         (3, "pull_request", "main"), (4, "push", "draft"))]

        def artifact(i, name, **changes):
            return dict({"id": i, "name": name, "expired": False,
                         "workflow_run": {"id": i, "head_sha": str(i)}}, **changes)

        latest = artifact(2, "key-A B")
        artifacts = [artifact(1, "key-A C"), latest, artifact(3, "key-A B C"),
                     artifact(4, "key-C"), artifact(2, "key-C", expired=True),
                     artifact(2, "other-C"), artifact(2, "key-C", workflow_run={"id": 2, "head_sha": "x"})]
        for ci in (False, True):
            self.assertEqual(list(select(artifacts, runs, {"A", "B", "C"}, "key-", ci)),
                             [latest, artifacts[0]])

    def test_only_ci_may_start_without_an_artifact(self):
        self.assertEqual(list(select([], [], {"A"}, "key-", True)), [])
        with self.assertRaisesRegex(SystemExit, "No compatible main artifact for: A"):
            list(select([], [], {"A"}, "key-", False))


class BuildTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.book = self.root / "Hunter/Book"
        self.coverage = self.book / "coverage"
        self.coverage.mkdir(parents=True)
        self.write("lakefile.lean", "import Lake")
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

    def test_new_author_is_automatically_included(self):
        (self.root / "NewAuthor").mkdir()
        self.write("NewAuthor.lean", "import NewAuthor.Book")
        self.write("NewAuthor/Book.lean", "theorem result : True := trivial")
        (self.root / ".lake").mkdir()
        self.write(".lake/Dependency.lean", "")
        counts = {}
        self.assertEqual(list(check_build(self.root, counts)), [])
        self.assertEqual(counts, {"Hunter": 3, "NewAuthor": 2})
        self.assertEqual(build_groups(counts), ["Hunter", "NewAuthor"])

    def test_missing_author_module(self):
        (self.root / "Hunter.lean").unlink()
        self.assertIn("Hunter: missing author module Hunter.lean", list(check_build(self.root)))

    def test_invalid_ci_target(self):
        self.write("Two Words.lean", "")
        self.assertTrue(any("single author identifier" in e for e in check_build(self.root)))

    def test_ci_builds_each_author_once(self):
        counts = {"Large": 10, "Middle": 6, "Small": 4}
        self.assertEqual(build_groups(counts, limit=2), ["Large", "Middle Small"])

    def test_issue_must_link_to_a_non_open_record(self):
        self.write("Hunter/Book/coverage/issues.json",
                   '{"open": [{"id": "two", "correction": "two", "counterexample": "missing"}]}')
        errors = list(check_build(self.root))
        self.assertTrue(any("unresolved correction" in error for error in errors))
        self.assertTrue(any("unresolved counterexample" in error for error in errors))

    def write_corrected(self, verdict="error. Misprint.", **issue):
        self.write("Hunter/Book/coverage/manifest.json", json.dumps([
            dict(id="one", file="Results.lean", dependencies=[], status="implemented",
                 declaration="result", alias="Alias"),
            dict(id="two", file="Results.lean", dependencies=[], status="corrected",
                 errata="Hunter-001"),
        ]))
        row = dict(id="two", errata="Hunter-001", correction="one") | issue
        self.write("Hunter/Book/coverage/issues.json",
                   json.dumps({"open": [], "corrected": [row]}))
        self.write("Hunter/Book/errata.tex", "\\erratum{Hunter-001}{p. 1}\n")
        self.write("Hunter/Book/OBJECTION.md",
                   f"## Hunter-001: Title\n- Status: closed\n- Verdict: {verdict}\n")

    def test_corrected_record_with_confirmed_errata(self):
        self.write_corrected()
        self.assertEqual(list(check_build(self.root)), [])

    def test_corrected_record_needs_confirmation_and_a_proof(self):
        self.write_corrected(verdict="our misreading. See p. 2.")
        self.assertTrue(any("unconfirmed errata" in e for e in check_build(self.root)))
        self.write_corrected(errata="Hunter-002")
        errors = list(check_build(self.root))
        self.assertTrue(any("unconfirmed errata Hunter-002" in e for e in errors))
        self.assertTrue(any("errata disagree" in e for e in errors))
        self.write_corrected(correction="two")
        self.assertTrue(any("unresolved correction" in e for e in check_build(self.root)))
        self.write_corrected()
        (self.book / "errata.tex").write_text("% \\erratum{Hunter-001}{p. 1}\n")
        self.assertTrue(any("unconfirmed errata" in e for e in check_build(self.root)))

    def test_added_condition_needs_confirmed_errata(self):
        manifest = self.book / "coverage/manifest.json"
        self.write_corrected()
        records = json.loads(manifest.read_text())
        for name, expected in (("Hunter-001", []),
                               ("Hunter-002", ["Book/one: unconfirmed errata Hunter-002"])):
            records[0]["errata"] = name
            manifest.write_text(json.dumps(records))
            self.assertEqual(list(check_build(self.root)), expected)

    def test_open_record_without_module_and_open_repair(self):
        records = json.loads((self.coverage / "manifest.json").read_text())
        records[1]["file"] = None
        self.write("Hunter/Book/coverage/manifest.json", json.dumps(records))
        self.assertEqual(list(check_build(self.root)), [])
        self.write("Hunter/Book/coverage/issues.json",
                   '{"open": [{"id": "two", "proposed": "one"}]}')
        self.assertTrue(any("proposed one is not open" in e for e in check_build(self.root)))

    def test_declaration_forms_used_in_ledgers(self):
        self.write("Hunter/Book/Results.lean",
                   "namespace N\n@[simp] theorem result : True := trivial\n"
                   "instance order : Inhabited Nat := ⟨0⟩\nabbrev Alias.{u} := @id.{u}\nend N")
        for declaration, missing in (("N.result", False), ("order", False), ("N.other", True)):
            self.write("Hunter/Book/coverage/manifest.json", json.dumps([
                dict(id="one", file="Results.lean", dependencies=[], status="implemented",
                     declaration=declaration, alias="Alias"),
                dict(id="two", file="Results.lean", dependencies=[], status="open"),
            ]))
            self.assertEqual(any("missing" in e for e in check_build(self.root)), missing)

    def test_missing_coverage_file(self):
        (self.coverage / "manifest.json").unlink()
        self.assertTrue(any("missing coverage/manifest.json" in error
                            for error in check_build(self.root)))

    def test_commented_import(self):
        self.write("Hunter/Book.lean", "/-\nimport Hunter.Book.Results\n-/")
        errors = list(check_build(self.root))
        self.assertTrue(any("Hunter.Book.Results: unreachable" in error for error in errors))

    def test_books_do_not_import_each_other(self):
        for path in ("Lebl/BasicAnalysis1", "Lebl/BasicAnalysis2", "scripts"):
            (self.root / path).mkdir(parents=True)
        self.write("Lebl.lean", "import Lebl.BasicAnalysis1\nimport Lebl.BasicAnalysis2")
        first = "import Mathlib.Order.Basic import Init"
        second = "-- import Hunter\nmodule\npublic import Lebl.BasicAnalysis1"
        self.write("Lebl/BasicAnalysis1.lean", first)
        self.write("Lebl/BasicAnalysis2.lean", second)
        for volume in (1, 2):
            (self.root / f"Lebl/BasicAnalysis{volume}/coverage").mkdir()
            self.write(f"Lebl/BasicAnalysis{volume}/coverage/manifest.json", "[]")
            self.write(f"Lebl/BasicAnalysis{volume}/coverage/issues.json", '{"open": []}')
        self.assertEqual(list(check_build(self.root)), [])
        for path, text, importer, imported in (
                ("Lebl/BasicAnalysis1.lean", first, "Lebl.BasicAnalysis1", "Lebl.BasicAnalysis2"),
                ("Lebl/BasicAnalysis2.lean", second, "Lebl.BasicAnalysis2", "Hunter.Book.Results"),
                ("Lebl/BasicAnalysis2.lean", second, "Lebl.BasicAnalysis2", "all Hunter"),
                ("Lebl/BasicAnalysis2.lean", second, "Lebl.BasicAnalysis2", "Lebl"),
                ("Hunter.lean", "import Hunter.Book", "Hunter", "Lebl.BasicAnalysis1")):
            self.write(path, f"{text} import {imported}")
            self.assertEqual(
                list(check_build(self.root)),
                [f"{importer}: imports {imported.removeprefix('all ')} from another book"])
            self.write(path, text)

    def test_pending_cross_book_imports_can_only_shrink(self):
        (self.root / "scripts").mkdir()
        (self.root / "Other").mkdir()
        self.write("Other.lean", "import Other.Book")
        self.write("Other/Book.lean", "import Hunter.Book")
        self.write("scripts/cross_book_imports.txt", "Other.Book Hunter.Book\n")
        self.assertEqual(list(check_build(self.root)), [])
        self.write("Other/Book.lean", "")
        self.assertEqual(list(check_build(self.root)), [
            "scripts/cross_book_imports.txt: remove the line Other.Book Hunter.Book"])

    def test_proof_gap_missing_alias_and_stale_issue(self):
        self.write("Hunter/Book/Results.lean",
                   "theorem result : True := by sorry\n-- abbrev Alias := result")
        self.write("Hunter/Book/coverage/issues.json", '{"open": []}')
        errors = list(check_build(self.root))
        for message in ("unexpected sorry", "missing alias Alias", "issue IDs disagree"):
            self.assertTrue(any(message in error for error in errors))


class LakeDiscoveryTests(unittest.TestCase):
    def test_cached_build_discovers_new_author(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            shutil.copyfile(ROOT / "lean-toolchain", root / "lean-toolchain")
            # Exercise the real library configuration without fetching Mathlib.
            config = (ROOT / "lakefile.lean").read_text(encoding="utf-8")
            (root / "lakefile.lean").write_text(
                "\n".join(line for line in config.splitlines() if not line.startswith("require ")),
                encoding="utf-8")
            for author in ("FirstAuthor", "NextAuthor"):
                (root / author).mkdir()
                (root / f"{author}.lean").write_text(f"import {author}.Book\n")
                (root / author / "Book.lean").write_text("example : True := trivial\n")
                subprocess.run(["lake", "build"], cwd=root, check=True)
                self.assertTrue((root / f".lake/build/lib/lean/{author}.olean").is_file())
            subprocess.run(["lake", "build", "NextAuthor", "FirstAuthor.Book"], cwd=root, check=True)


if __name__ == "__main__":
    unittest.main()
