# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Run with: python3 -m unittest discover -s sources/tools
import unittest

from check_proofs import FORBIDDEN, check_reports, theorem_names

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


if __name__ == "__main__":
    unittest.main()
