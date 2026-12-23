# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
"""Compares the results of one run with the versioned case inventory."""
from collections import Counter
import json
import re

KINDS = ("natural", "constructed", "fault", "helper", "measurement", "skipped", "unresolved")
OUTCOMES = ("executed", "rejected", "compared", "measured", "not executed")
REQUIRED = {"id", "group", "case", "kind", "proves", "expected"}
OPTIONAL = {"constructed", "openItem", "reason"}
REJECTED = {"outcome", "program", "instruction", "condition"}


def _entry_errors(entry):
    if set(entry) - REQUIRED - OPTIONAL or REQUIRED - set(entry):
        return [f"fields {sorted(set(entry) ^ REQUIRED)} are missing or unknown"]
    errors, kind, expected = [], entry["kind"], entry["expected"]
    if not re.fullmatch(r"[A-Z]{3}-\d{3}", entry["id"]):
        errors.append("id is not of the form ABC-123")
    if kind not in KINDS:
        errors.append(f"unknown kind {kind}")
    if not entry["proves"].strip():
        errors.append("says nothing about what it proves")
    if expected.get("outcome") not in OUTCOMES:
        errors.append(f"unknown outcome {expected.get('outcome')}")
    if entry.get("constructed", False) and kind not in ("fault", "measurement", "unresolved"):
        errors.append("`constructed` belongs on fault, measurement and unresolved entries only; use the kind")
    if kind == "helper" and expected.get("instruction"):
        errors.append("a helper run executes no instruction of a program under test")
    if (kind == "skipped") != (expected.get("outcome") == "not executed"):
        errors.append("skipped and `not executed` belong together")
    if kind == "skipped" and not entry.get("reason"):
        errors.append("a skipped case needs a reason")
    if kind == "unresolved" and not entry.get("openItem"):
        errors.append("an unresolved case needs an openItem")
    if expected.get("outcome") == "rejected":
        details = {k for k in ("code", "error", "rentAccount") if k in expected}
        if REJECTED - set(expected) or len(details) != 1 or set(expected) - REJECTED - details:
            errors.append("a rejection needs program, instruction, condition and exactly one of code, error or rentAccount")
        elif ("rentAccount" in expected) != (expected["program"] is None):
            errors.append("only a rent rejection has no failing program")
    elif expected.get("outcome") == "executed" and "instruction" not in expected:
        errors.append("an executed case names its instruction, or null when it is a sequence")
    return errors


def load_inventory(path):
    inventory = json.loads(path.read_text())
    if inventory.get("version") != 1:
        raise ValueError("inventory has an unknown version")
    errors = [f"{e.get('id')}: {m}" for e in inventory["cases"] for m in _entry_errors(e)]
    for field in ("id", "case"):
        errors += [f"{field} used {n} times: {v}" for v, n in Counter(e.get(field) for e in inventory["cases"]).items() if n > 1]
    if errors:
        raise ValueError("invalid inventory\n  " + "\n  ".join(errors))
    return inventory


def is_marked(entry):
    return entry["kind"] == "constructed" or entry.get("constructed", False)


def observed(result):
    """The result in the vocabulary of an inventory expectation."""
    out = {"outcome": result["outcome"]}
    names = result["instructions"]
    if result["outcome"] == "executed":
        out["instruction"] = {"index": len(names) - 1, "name": names[-1]} if names else None
    if result["outcome"] == "rejected":
        index = result["instructionIndex"]
        out["program"] = result["program"] or None
        out["instruction"] = {"index": index, "name": names[index]} if index >= 0 else None
        custom = re.search(r"Custom\((\d+)\)", result["error"])
        if result["rentAccount"]:
            out["rentAccount"] = result["rentAccount"]
        elif custom:
            out["code"] = int(custom[1])
        else:
            out["error"] = result["error"]
    return out


def compare(inventory, run):
    if run.get("version") != 1:
        raise ValueError("results have an unknown version")
    errors = []
    results = {}
    for result in run["results"]:
        if result["case"] in results:
            errors.append(f"two results for: {result['case']}")
        results[result["case"]] = result
    entries = {e["case"]: e for e in inventory["cases"]}
    errors += [f"result without an inventory entry: {case}" for case in results if case not in entries]
    for case, entry in entries.items():
        label = f"{entry['id']} {case}"
        result = results.get(case)
        if result is None:
            errors.append(f"inventory entry without a result: {label}")
            continue
        if result["group"] != entry["group"]:
            errors.append(f"{label}: ran in group {result['group']}, inventory says {entry['group']}")
        why = result["constructed"]
        if why and not is_marked(entry):
            errors.append(f"{label}: constructed state is not marked, kind is {entry['kind']} ({'; '.join(why)})")
        if is_marked(entry) and not why:
            errors.append(f"{label}: marked as constructed, but transactions reach this state")
        want = {k: v for k, v in entry["expected"].items() if k != "condition"}
        got = observed(result)
        if want != got:
            errors.append(f"{label}: expected {json.dumps(want)}, got {json.dumps(got)}")
        if not result["pass"]:
            failed = [c for c in result["checks"] if c.startswith("FAILED")]
            errors.append(f"{label}: the harness reports a failure, it expected {result['expected']} {failed or ''}".rstrip())
    return errors


def report(profile, inventory, errors, planned=0):
    """Helper runs and open cases stand apart from the transactions of the programs under test."""
    counts = Counter(e["kind"] for e in inventory["cases"])
    lines = [f"{profile}: FAILED, {len(errors)} finding(s)", *(f"  {e}" for e in errors)] if errors else [f"{profile}: every result matches its inventory entry"]
    listed = lambda *kinds: ", ".join(f"{counts[k]} {k}" for k in kinds)
    lines.append(f"  transactions of the programs: {listed('natural', 'constructed', 'fault', 'measurement')}")
    lines.append(f"  runs of test programs around their functions: {listed('helper')}")
    lines.append(f"  open: {listed('skipped', 'unresolved')}, {planned} planned and not built")
    return "\n".join(lines)
