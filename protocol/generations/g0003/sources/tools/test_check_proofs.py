# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Run with: python3 -m unittest discover -s sources/tools
from pathlib import Path
import subprocess
import tempfile
import unittest

from check_proofs import FORBIDDEN, check_dependency, check_inventory, check_reports, code_of, theorem_names

SOURCE = """namespace A.B
structure S where
  x : Nat
theorem S.first (s : S) : s.x = s.x := rfl
theorem S.second{n : Nat} : n = n := rfl
private theorem plain : True := trivial
end A.B
"""
NAMES = ["A.B.S.first", "A.B.S.second", "A.B.plain"]
GOOD = """'A.B.S.first' does not depend on any axioms
'A.B.S.second' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'A.B.plain' depends on axioms: [propext]
"""


class CheckProofs(unittest.TestCase):
    def test_names_keep_their_periods(self):
        self.assertEqual(theorem_names(SOURCE), NAMES)

    def test_a_name_that_occurs_twice_fails(self):
        with self.assertRaisesRegex(ValueError, "A.B.plain"):
            theorem_names(SOURCE.replace("end A.B", "theorem plain : True := trivial\nend A.B"))

    def test_a_second_namespace_fails(self):
        with self.assertRaisesRegex(ValueError, "one namespace"):
            theorem_names(SOURCE + "namespace C\nend C\n")

    def test_reports_over_several_lines_pass(self):
        check_reports(NAMES, GOOD)

    def test_a_wrong_name_fails(self):
        with self.assertRaisesRegex(ValueError, "missing \\['A.B.S.first'\\], not asked for \\['A.B.S'\\]"):
            check_reports(NAMES, GOOD.replace("A.B.S.first", "A.B.S"))

    def test_a_missing_or_repeated_report_fails(self):
        for output in (GOOD.split("\n", 1)[1], GOOD + "'A.B.plain' depends on axioms: [propext]\n", ""):
            with self.assertRaisesRegex(ValueError, "reports differ"):
                check_reports(NAMES, output)

    def test_another_axiom_on_a_later_line_fails(self):
        with self.assertRaisesRegex(ValueError, "A.B.S.second rests on sorryAx"):
            check_reports(NAMES, GOOD.replace(" Quot.sound]", " sorryAx]"))

    def test_forbidden_constructs(self):
        for text in ("  native_decide", "private axiom x : False", "axiom x : False", "by sorry"):
            self.assertTrue(FORBIDDEN.search(text), text)
        self.assertFalse(FORBIDDEN.search("-- the axioms of a partially funded curve"))

    def test_comments_and_strings_are_not_code(self):
        source = SOURCE.replace("end A.B", """/- theorem a /- nested -/ theorem b -/
-- theorem c /- not a block
def d := "theorem e -- /-"
def quote : Char := '"'
/-- theorem f -/
def g := 1
end A.B""")
        self.assertEqual(theorem_names(source), NAMES)
        self.assertEqual(code_of('a "x /- y" b -- c\nd'), "a          b     \nd")

    def test_a_declaration_the_tool_does_not_read_fails(self):
        for text in ("  theorem hidden : True := trivial", "@[simp] theorem hidden : True := trivial",
                     "nonrec theorem hidden : True := trivial", "open Nat in theorem hidden : True := trivial",
                     "set_option autoImplicit false in theorem hidden : True := trivial",
                     "private noncomputable theorem hidden : True := trivial", "/- c -/ theorem hidden : True := trivial"):
            with self.subTest(text=text), self.assertRaisesRegex(ValueError, "does not read, line 7"):
                theorem_names(SOURCE.replace("end A.B", text + "\nend A.B"))

    def test_an_escaped_name_that_hides_a_declaration_fails(self):
        hidden = "def «/-» := 0\n/- test -/ axiom extra : False\ntheorem skipped : False := extra\ndef «-/» := 0\n"
        with self.assertRaisesRegex(ValueError, "unsupported construct"):
            theorem_names(SOURCE.replace("end A.B", hidden + "end A.B"))

    def test_an_indented_namespace_fails(self):
        with self.assertRaisesRegex(ValueError, "one namespace"):
            theorem_names(SOURCE + "  namespace C\n  end C\n")

    def test_constructs_that_hide_declarations_or_skip_checks_fail(self):
        for text in ("set_option debug.skipKernelTC true", "@[instance] axiom x : False", 'macro "m" : command => `(def a := 1)',
                     "macro_rules | `(x) => `(y)", 'syntax "z" : command', "run_cmd pure ()", 'elab "z" : command => pure ()',
                     "#exit", "def a : True := by decide +native", "def a := Lean.ofReduceBool"):
            with self.subTest(text=text), self.assertRaisesRegex(ValueError, "unsupported construct"):
                theorem_names(SOURCE.replace("end A.B", text + "\nend A.B"))
        allowed = SOURCE.replace("end A.B", """set_option hygiene false in
macro "m" h:ident : tactic =>
  `(tactic| exact $h)
set_option maxRecDepth 8000 in
def a := 1
end A.B""")
        self.assertEqual(theorem_names(allowed), NAMES)

    def test_a_file_that_was_not_checked_fails_the_inventory(self):
        with tempfile.TemporaryDirectory() as temporary:
            folder = Path(temporary).resolve()
            for name in ("A.lean", "B.lean", "more/C.lean", "other/D.lean", "other/check.sh"):
                (folder / name).parent.mkdir(exist_ok=True)
                (folder / name).write_text("lean D.lean\n" if name.endswith("check.sh") else "")
            checked = [str(folder / "A.lean")]
            with self.assertRaisesRegex(ValueError, "not checked: B.lean, more/C.lean$"):
                check_inventory(folder, checked)
            checked.append(str(folder / "more/C.lean"))
            script = folder / "check-b.sh"
            for text in ("# B.lean is checked here\n", 'true # check_proofs.py "$here/B.lean"\n', '  # python3 "$here/../../tools/check_proofs.py" "$here/B.lean"\n'):
                script.write_text(text)
                with self.subTest(text=text), self.assertRaisesRegex(ValueError, "does not check B.lean"):
                    check_inventory(folder, checked, [(script, "B.lean")])
            script.write_text('python3 "$here/../../tools/check_proofs.py" "$here/B.lean"\n')
            check_inventory(folder, checked, [(script, "B.lean")])
            (folder / "other/check.sh").write_text("# lean D.lean\n")
            with self.assertRaisesRegex(ValueError, "not checked: other/D.lean"):
                check_inventory(folder, checked, [(script, "B.lean")])

    def test_another_or_a_modified_dependency_fails(self):
        with tempfile.TemporaryDirectory() as folder:
            def git(*args):
                return subprocess.run(["git", "-C", folder, "-c", "user.name=t", "-c", "user.email=t",
                                       "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null", *args],
                                      capture_output=True, text=True, check=True).stdout.strip()

            git("init", "-q")
            (Path(folder) / "a").write_text("a")
            git("add", "a")
            git("commit", "-qm", "a")
            head = git("rev-parse", "HEAD")
            check_dependency(folder, head)
            with self.assertRaisesRegex(ValueError, "not at the pin"):
                check_dependency(folder)
            (Path(folder) / "a").write_text("b")
            with self.assertRaisesRegex(ValueError, "modified"):
                check_dependency(folder, head)


if __name__ == "__main__":
    unittest.main()
