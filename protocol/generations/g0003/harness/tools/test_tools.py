# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
"""Run with: python3 -m unittest discover -s tools -p 'test_*.py'"""
import copy
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock

import check_inventory
import run

HERE = Path(__file__).resolve().parents[1]
REJECTION = {
    "id": "AAA-001", "group": "g", "case": "refused", "kind": "natural", "proves": "it is refused",
    "expected": {"outcome": "rejected", "program": "Curve", "instruction": {"index": 1, "name": "Curve.Open"}, "code": 1132, "condition": "price"},
}
RESULT = {
    "group": "g", "case": "refused", "pass": True, "constructed": [], "expected": "x", "outcome": "rejected", "error": "InstructionError(1, Custom(1132))",
    "program": "Curve", "instructionIndex": 1, "instructions": ["ComputeBudget.SetComputeUnitLimit", "Curve.Open"], "rentAccount": None, "checks": [],
}


def compare(entries, results):
    return check_inventory.compare({"version": 1, "cases": entries}, {"version": 1, "results": results})


def changed(source, **fields):
    return copy.deepcopy(source) | fields


class Compare(unittest.TestCase):
    def assert_finding(self, text, entries, results):
        findings = compare(entries, results)
        self.assertEqual(len(findings), 1, findings)
        self.assertIn(text, findings[0])

    def test_match(self):
        self.assertEqual(compare([REJECTION], [RESULT]), [])

    def test_result_without_entry(self):
        self.assert_finding("without an inventory entry", [], [RESULT])

    def test_entry_without_result(self):
        self.assert_finding("without a result", [REJECTION], [])

    def test_repeated_result(self):
        self.assert_finding("two results", [REJECTION], [RESULT, RESULT])

    def test_a_fault_on_constructed_state_carries_the_mark(self):
        state = ["program X replaced after its deployment"]
        fault = changed(REJECTION, kind="fault")
        self.assertEqual(compare([fault], [RESULT]), [])
        self.assertEqual(compare([changed(fault, constructed=True)], [changed(RESULT, constructed=state)]), [])
        self.assert_finding("constructed state is not marked", [fault], [changed(RESULT, constructed=state)])

    def test_unmarked_constructed_state(self):
        self.assert_finding("constructed state is not marked", [REJECTION], [changed(RESULT, constructed=["account X written directly"])])

    def test_marked_but_reachable(self):
        self.assert_finding("transactions reach this state", [changed(REJECTION, kind="constructed")], [RESULT])

    def test_other_code_program_and_instruction(self):
        for fields in ({"error": "InstructionError(1, Custom(914))"}, {"program": "WrapperB"}, {"instructionIndex": 0}, {"instructions": ["a", "Curve.BuyV1"]}):
            with self.subTest(fields):
                self.assert_finding("expected {", [REJECTION], [changed(RESULT, **fields)])

    def test_harness_failure(self):
        self.assert_finding("reports a failure", [REJECTION], [changed(RESULT, **{"pass": False})])

    def test_rent_rejection_names_the_account(self):
        entry = changed(REJECTION, expected={"outcome": "rejected", "program": None, "instruction": None, "rentAccount": "mint slot", "condition": "rent"})
        result = changed(RESULT, program="", instructionIndex=-1, error="InsufficientFundsForRent { account_index: 3 }", rentAccount="mint slot")
        self.assertEqual(compare([entry], [result]), [])
        self.assert_finding("expected {", [entry], [changed(result, rentAccount="market")])


class Inventory(unittest.TestCase):
    def load(self, *entries):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "inventory.json"
            path.write_text(json.dumps({"version": 1, "cases": entries}))
            return check_inventory.load_inventory(path)

    def test_the_committed_inventory_is_valid(self):
        self.assertTrue(check_inventory.load_inventory(HERE / "inventory-lp.json")["cases"])

    def test_invalid_entries(self):
        without_condition = {k: v for k, v in REJECTION["expected"].items() if k != "condition"}
        for entry in (changed(REJECTION, id="1"), changed(REJECTION, kind="ok"), changed(REJECTION, proves=" "), changed(REJECTION, kind="unresolved"),
                      changed(REJECTION, kind="skipped"), changed(REJECTION, constructed=True), changed(REJECTION, expected=without_condition),
                      changed(REJECTION, extra=1), changed(REJECTION, kind="helper")):
            with self.subTest(entry), self.assertRaises(ValueError):
                self.load(entry)

    def test_helper_runs_and_planned_cases_are_reported_apart(self):
        helper = changed(REJECTION, id="AAA-002", case="helper", kind="helper", expected={"outcome": "executed", "instruction": None})
        lines = check_inventory.report("baseline", self.load(REJECTION, helper), [], planned=3).splitlines()
        self.assertIn("transactions of the programs: 1 natural, 0 constructed", lines[1])
        self.assertTrue(lines[2].endswith("functions: 1 helper"))
        self.assertTrue(lines[3].endswith("3 planned and not built"))

    def test_repeated_id(self):
        with self.assertRaisesRegex(ValueError, "id used 2 times"):
            self.load(REJECTION, changed(REJECTION, case="other"))


class Hashes(unittest.TestCase):
    def test_changed_missing_and_unknown_binaries(self):
        actual = {"version": 1, "sha256": {"curve": "a", "feed": "b"}}
        run.check_hashes(actual, actual)
        for recorded, message in (
            ({"curve": "x", "feed": "b"}, "curve: expected x, got a"),
            ({"curve": "a"}, "feed: expected missing, got b"),
            ({"curve": "a", "feed": "b", "core": "c"}, "core: expected c, got missing"),
        ):
            with self.subTest(recorded), self.assertRaisesRegex(ValueError, message):
                run.check_hashes(actual, {"version": 1, "sha256": recorded})


class Configuration(unittest.TestCase):
    def load(self, **config):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "candidate.json"
            path.write_text(json.dumps(config))
            return run.load_config(path)

    def test_the_configuration_names_the_suite(self):
        for suite, named in (("register", {"suite": "register"}), ("curve", {"suite": "curve"}), ("graduation", {"suite": "graduation"}), ("lp", {"suite": "lp"})):
            got, programs, _ = self.load(fixtures="f", programs={role: f"{role}.so" for role in run.SUITES[suite]}, **named)
            self.assertEqual((got, tuple(programs)), (suite, run.SUITES[suite]))

    def test_unknown_suite_role_or_key(self):
        roles = {role: "x" for role in run.SUITES["register"]}
        for config in ({"suite": "other", "fixtures": "f", "programs": roles}, {"suite": "register", "fixtures": "f", "programs": roles | {"curve": "x"}},
                       {"fixtures": "f", "programs": roles}, {"suite": "register", "programs": roles},
                       {"suite": "register", "fixtures": "f", "programs": roles, "extra": 1}):
            with self.subTest(config), self.assertRaises(ValueError):
                self.load(**config)

    def test_a_trial_run_writes_elsewhere(self):
        with tempfile.TemporaryDirectory() as folder, mock.patch.dict(os.environ, {"HARNESS_OUTPUT": folder}):
            self.assertEqual(run.output_dir("lp", "baseline"), Path(folder).resolve() / "lp-baseline")
        with mock.patch.dict(os.environ, {"HARNESS_OUTPUT": ""}):
            self.assertEqual(run.output_dir("lp", "baseline"), run.HERE / "output" / "lp-baseline")

    def test_suites_do_not_share_output(self):
        self.assertEqual(len({run.output_dir(s, p) for s in run.SUITES for p in run.PROFILES}), len(run.SUITES) * len(run.PROFILES))


class Repository(unittest.TestCase):
    def git(self, *arguments, **options):
        return subprocess.run(["git", *arguments], cwd=HERE, capture_output=True, text=True, **options)

    def test_build_output_is_ignored_everywhere(self):
        paths = [f"{d}{p}" for d in ("", "tools/", "tests/suite/") for p in ("target/release/x", "output/baseline/results.json", "curve.so", "__pycache__/x.pyc")]
        ignored = self.git("check-ignore", *paths).stdout.split()
        self.assertEqual(sorted(ignored), sorted(paths))

    def test_no_build_output_is_tracked_or_would_be_added(self):
        files = self.git("ls-files", "--cached", "--others", "--exclude-standard", check=True).stdout.splitlines()
        self.assertIn("Cargo.lock", files)
        bad = [f for f in files if {"target", "output", "__pycache__"} & set(Path(f).parts) or f.endswith((".so", ".o"))]
        self.assertEqual(bad, [])
        self.assertLess(max((HERE / f).stat().st_size for f in files if (HERE / f).is_file()), 1_000_000)


if __name__ == "__main__":
    unittest.main()
