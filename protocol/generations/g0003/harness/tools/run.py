#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
"""Verify the configured program binaries, run every case and compare with the inventory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

import check_inventory

HERE = Path(__file__).resolve().parents[1]
SUITES = {
    "register": ("register", "proxy", "verifier", "wrapper"),
    "feed": ("feed", "local_feed", "successor_feed", "threshold_feed"),
    "curve": ("curve", "register", "verifier", "wrapper", "feed", "token"),
    "graduation": ("register", "curve", "wrapper", "verifier", "verifier_no_freeze", "feed", "core", "adapter", "matcher", "idle", "fault_price", "fault_ceiling", "fault_inventory",
                   "fault_reward", "fault_margin", "fault_unbound", "fault_noticed", "fault_receiver", "fault_record", "fault_empty", "fault_lastsale"),
    "lp": ("lp_arithmetic", "register", "curve", "wrapper", "verifier", "feed", "core", "adapter", "matcher", "fault_reservation", "fault_reference"),
    "exits": ("register", "curve", "wrapper", "verifier", "feed", "core", "adapter", "matcher", "fault_split"),
    "x1": ("register", "curve", "feed", "wrapper", "verifier", "core", "adapter", "matcher", "other_wrapper", "other_verifier", "other_core", "other_adapter", "other_matcher"),
}
PROFILES = ("baseline", "direct-mapping")


def load_config(path):
    """Suite, program paths by role and the fixture directory; paths are relative to the file.
    The key `suite` names the test target in tests/."""
    config = json.loads(path.read_text())
    suite = config.pop("suite", None)
    if suite not in SUITES:
        raise ValueError(f"{path.name}: unknown suite {suite}")
    if set(config) != {"fixtures", "programs"}:
        raise ValueError(f"{path.name} needs the keys fixtures and programs and may name a suite")
    roles = SUITES[suite]
    if set(config["programs"]) != set(roles):
        raise ValueError(f"{path.name}: program roles differ: {sorted(set(config['programs']) ^ set(roles))}")
    resolve = lambda value: (path.parent / value).resolve()
    return suite, {role: resolve(config["programs"][role]) for role in roles}, resolve(config["fixtures"])


def output_dir(suite, profile):
    """HARNESS_OUTPUT moves the results of a trial run away from those of the candidate."""
    root = Path(os.environ.get("HARNESS_OUTPUT") or HERE / "output").resolve()
    return root / f"{suite}-{profile}"


def digests(programs):
    return {"version": 1, "sha256": {role: hashlib.sha256(path.read_bytes()).hexdigest() for role, path in sorted(programs.items())}}


def check_hashes(actual, recorded):
    if recorded.get("version") != 1:
        raise ValueError("hash record has an unknown version")
    expected = recorded.get("sha256", {})
    observed = actual["sha256"]
    wrong = [f"{role}: expected {expected.get(role, 'missing')}, got {observed.get(role, 'missing')}"
             for role in sorted(set(observed) | set(expected)) if observed.get(role) != expected.get(role)]
    if wrong:
        raise ValueError("binaries differ from the recorded hashes:\n" + "\n".join(wrong))


def run_cases(suite, profile, programs, fixtures, jobs):
    """Runs the suite once. Returns the result file (None when it wrote none) and the exit code."""
    output = output_dir(suite, profile)
    output.mkdir(parents=True, exist_ok=True)
    results = output / "results.json"
    results.unlink(missing_ok=True)
    env = os.environ | {f"HARNESS_{role.upper()}_ELF": str(path) for role, path in programs.items()}
    env |= {"HARNESS_PROFILE": profile, "HARNESS_RESULTS": str(results), "HARNESS_FIXTURES": str(fixtures), "CARGO_TARGET_DIR": str(HERE / "target")}
    command = ["cargo", "test", "--locked", "--offline", "--release", "--jobs", str(jobs), "--test", suite, "--", "--nocapture", "--test-threads=1"]
    with (output / "cargo.log").open("w") as log:
        code = subprocess.run(command, cwd=HERE, env=env, stdout=log, stderr=subprocess.STDOUT).returncode
    return (results if results.is_file() else None), code


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", type=Path, required=True)
    parser.add_argument("--hashes", type=Path, help="default: <config>.sha256.json next to the configuration")
    parser.add_argument("--inventory", type=Path, help="default: inventory-<suite>.json")
    parser.add_argument("--profile", choices=(*PROFILES, "both"), default="both")
    parser.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2), help="parallel compiler jobs, default half the cores")
    parser.add_argument("--record-hashes", action="store_true", help="write the hash record of the configured binaries and exit")
    args = parser.parse_args()
    config = args.config.resolve()
    record = args.hashes or config.with_suffix(".sha256.json")
    suite, programs, fixtures = load_config(config)
    inventory_path = args.inventory or HERE / f"inventory-{suite}.json"
    actual = digests(programs)
    if args.record_hashes:
        record.write_text(json.dumps(actual, indent=2) + "\n")
        print(f"recorded {len(programs)} hashes in {record.name}")
        return 0
    check_hashes(actual, json.loads(record.read_text()))
    inventory = check_inventory.load_inventory(inventory_path)
    plan = HERE / f"plan-{suite}.json"
    planned = len(json.loads(plan.read_text())["cases"]) if plan.is_file() else 0

    status = 0
    for profile in PROFILES if args.profile == "both" else (args.profile,):
        results, code = run_cases(suite, profile, programs, fixtures, args.jobs)
        if code:
            print(f"{profile}: the suite exited with {code}, see {output_dir(suite, profile)}/cargo.log")
            status = 1
        if results is None:
            print(f"{profile}: no result file (build failure or panic)")
            return 1
        errors = check_inventory.compare(inventory, json.loads(results.read_text()))
        print(check_inventory.report(profile, inventory, errors, planned), flush=True)
        status |= bool(errors)
    return status


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError) as error:
        sys.exit(f"error: {error}")
