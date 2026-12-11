"""Regression tests for false-positive coverage and proof verification."""
import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import check_coverage as coverage


class InventoryTests(unittest.TestCase):
    def setUp(self):
        self.manifest = json.loads(coverage.MANIFEST.read_text(encoding="utf-8"))

    def test_current_inventory_is_consistent(self):
        self.assertEqual(coverage.validate_manifest(self.manifest), [])

    def test_deleted_numbered_item_is_detected(self):
        self.manifest["items"] = [i for i in self.manifest["items"] if i["id"] != "theorem-301"]
        self.assertTrue(any("theorem-301" in e for e in coverage.validate_manifest(self.manifest)))

    def test_supporting_dependency_is_checked(self):
        helper = self.manifest["supporting_declarations"][0]
        self.manifest["items"][0]["dependencies"] = [helper["id"]]
        self.assertEqual(coverage.validate_manifest(self.manifest), [])
        helper["dependencies"] = ["support:Missing"]
        self.assertTrue(any("unknown dependency support:Missing" in e
                            for e in coverage.validate_manifest(self.manifest)))

    def test_duplicate_supporting_identifier_is_detected(self):
        self.manifest["supporting_declarations"][0]["id"] = self.manifest["items"][0]["id"]
        self.assertIn("Duplicate item identifiers", coverage.validate_manifest(self.manifest))

    def test_numbered_theorem_cannot_be_documentation_only(self):
        row = next(i for i in self.manifest["items"] if i["id"] == "theorem-1")
        row["status"] = "documented"
        self.assertTrue(any("mathematical statements cannot" in e for e in coverage.validate_manifest(self.manifest)))

    def test_supporting_assertion_cannot_be_documentation_only(self):
        row = next(i for i in self.manifest["items"] if i["kind"] == "supporting-result")
        row["status"] = "documented"
        self.assertTrue(any("mathematical statements cannot" in e for e in coverage.validate_manifest(self.manifest)))

    def test_documented_notation_requires_matching_document(self):
        row = next(i for i in self.manifest["items"] if i["status"] == "documented")
        row["documentation"]["sha256"] = "0" * 64
        self.assertTrue(any("documentation hash mismatch" in e for e in coverage.validate_manifest(self.manifest)))

    def test_documented_notation_requires_its_section(self):
        row = next(i for i in self.manifest["items"] if i["status"] == "documented")
        row["id"] = "MissingNotationSection"
        self.assertTrue(any("documentation section missing" in e for e in coverage.validate_manifest(self.manifest)))

    def test_unresolved_source_issue_blocks_complete_acceptance(self):
        self.manifest["source_issues"] = [{"status": "unresolved"}]
        self.assertIn("Unresolved source-scope or interpretation issues",
                      coverage.completion_errors(self.manifest, True))

    def test_page_cannot_exclude_itself_without_scope_authority(self):
        self.manifest["pages"][14]["unnumbered_review"] = "out-of-scope"
        self.assertIn("Unnumbered page audit is incomplete",
                      coverage.completion_errors(self.manifest, True))

    def test_missing_implementation_is_detected(self):
        row = copy.deepcopy(next(i for i in self.manifest["items"] if i["id"] == "theorem-1"))
        row["status"] = "verified"
        row["lean_file"] = "MissingImplementation.lean"
        self.assertTrue(any("file missing" in e for e in coverage.check_sources(coverage.ROOT, [row])))

    def test_complete_page_requires_evidence(self):
        page = self.manifest["pages"][14]
        page["unnumbered_review"] = "complete"
        page.pop("audit", None)
        self.assertTrue(any("lacks audit evidence" in e for e in coverage.completion_errors(self.manifest, True)))

    def test_stale_page_text_invalidates_review(self):
        self.manifest["pages"][14]["librarian_text_sha256"] = "0" * 64
        self.assertTrue(any("text hash mismatch" in e for e in coverage.validate_manifest(self.manifest)))

    def test_new_source_item_invalidates_old_page_review(self):
        row = copy.deepcopy(self.manifest["items"][0])
        row["id"] = "NewUnreviewedItem"
        row["source"]["pdf_page"] = 15
        self.manifest["items"].append(row)
        self.assertTrue(any("page audit omits source items" in e for e in coverage.validate_manifest(self.manifest)))

    def test_deleted_page_cannot_pass_completion(self):
        del self.manifest["pages"][14]
        self.assertTrue(any("PDF pages 1 through 150" in e for e in coverage.completion_errors(self.manifest, True)))

    def test_unregistered_definition_component_is_detected(self):
        self.manifest["items"][0]["component_declarations"] = ["MissingComponent"]
        self.assertTrue(any("component declaration is not registered" in e
                            for e in coverage.validate_manifest(self.manifest)))

    def test_nested_comments_do_not_hide_following_placeholder(self):
        code = coverage.lean_code('/- sorry /- admit -/ -/ theorem x : True := by sorry')
        self.assertEqual(code.count("sorry"), 1)

    def test_comment_and_string_examples_are_not_proof_tokens(self):
        code = coverage.lean_code('-- sorry\ndef exampleText := "admit"\n/- axiom -/')
        self.assertNotIn("sorry", code)
        self.assertNotIn("admit", code)
        self.assertNotIn("axiom", code)


class CompilerTests(unittest.TestCase):
    """Actual Lean runs: missing names and imported axioms must fail closed."""
    def setUp(self):
        base = coverage.ROOT / ".lake/coverage-tests"
        base.mkdir(parents=True, exist_ok=True)
        self.temporary = tempfile.TemporaryDirectory(dir=base)
        self.root = Path(self.temporary.name)
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v4.32.1\n")
        (self.root / "lakefile.toml").write_text(
            'name = "coverage-test"\ndefaultTargets = ["Landau"]\n[[lean_lib]]\nname = "Landau"\n')
        self.row = {"id": "test", "status": "implemented", "lean_declaration": "testTheorem",
                    "readable_alias": "TestTheorem", "lean_file": "Landau.lean"}

    def tearDown(self):
        self.temporary.cleanup()

    def verify_source(self, source):
        (self.root / "Landau.lean").write_text(source, encoding="utf-8")
        with patch.object(coverage, "ROOT", self.root):
            return coverage.verify([self.row])

    def test_proved_declaration_and_alias_pass(self):
        self.assertEqual(self.verify_source(
            'theorem testTheorem : True := True.intro\nabbrev TestTheorem := testTheorem\n'), 1)

    def test_missing_declaration_fails(self):
        with self.assertRaises(RuntimeError):
            self.verify_source('-- No declarations\n')

    def test_placeholder_fails(self):
        with self.assertRaises(RuntimeError):
            self.verify_source('theorem testTheorem : True := by sorry\nabbrev TestTheorem := testTheorem\n')

    def test_invented_axiom_fails(self):
        with self.assertRaises(RuntimeError):
            self.verify_source('axiom invented : False\ntheorem testTheorem : False := invented\n'
                               'abbrev TestTheorem := testTheorem\n')

    def test_alias_to_other_declaration_fails_static_check(self):
        (self.root / "Landau.lean").write_text(
            'theorem testTheorem : True := True.intro\n'
            'theorem other : True := True.intro\nabbrev TestTheorem := other\n')
        self.assertTrue(any("alias missing" in e for e in coverage.check_sources(self.root, [self.row])))

    def test_unregistered_helper_cannot_escape_audit(self):
        (self.root / "Landau.lean").write_text(
            'theorem testTheorem : True := True.intro\nabbrev TestTheorem := testTheorem\n'
            'theorem unregisteredHelper : True := True.intro\n')
        self.assertTrue(any("not registered" in e and "unregisteredHelper" in e
                            for e in coverage.check_sources(self.root, [self.row])))


if __name__ == "__main__":
    unittest.main()
