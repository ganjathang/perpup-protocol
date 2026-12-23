#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
"""Check a file of theorems with the pinned Lean toolchain on PATH (core Lean, no packages).

Fails on a Lean error or warning, a forbidden construct, a theorem name that occurs twice, a theorem without its own
axiom report, and any axiom other than propext, Classical.choice and Quot.sound.
Usage: check_proofs.py <file.lean>"""
import collections
from pathlib import Path
import re
import subprocess
import sys
import tempfile

LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|implemented_by|extern|unsafe|partial)\b|maxHeartbeats|^\s*(private\s+)?axiom\s", re.M)
THEOREM = re.compile(r"^(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([^\s:({\[⦃]+)", re.M)
REPORT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])")


def theorem_names(source):
    """Full names of all theorems. The file has one namespace and may not nest another."""
    spaces = re.findall(r"^namespace\s+(\S+)", source, re.M)
    if len(spaces) != 1:
        raise ValueError(f"expected one namespace, found {len(spaces)}")
    names = [f"{spaces[0]}.{name}" for name in THEOREM.findall(source)]
    twice = sorted(name for name, count in collections.Counter(names).items() if count > 1)
    if twice:
        raise ValueError(f"theorem names occur twice: {', '.join(twice)}")
    if not names:
        raise ValueError("no theorem found")
    return names


def check_reports(names, output):
    """`output` holds exactly one axiom report per name, in this order, with allowed axioms only."""
    reports = REPORT.findall(output)
    reported = [name for name, _ in reports]
    if reported != names:
        missing, foreign = sorted(set(names) - set(reported)), sorted(set(reported) - set(names))
        raise ValueError(f"axiom reports differ from the theorems: missing {missing}, not asked for {foreign}, {len(reported)} of {len(names)}")
    for name, axioms in reports:
        other = {a.strip() for a in axioms.split(",") if a.strip()} - ALLOWED
        if other:
            raise ValueError(f"{name} rests on {', '.join(sorted(other))}")


def main():
    if len(sys.argv) != 2:
        raise ValueError("usage: check_proofs.py <file.lean>")
    source = Path(sys.argv[1]).read_text()
    if f"commit {LEAN_COMMIT}," not in subprocess.run(["lean", "--version"], capture_output=True, text=True, check=True).stdout:
        raise ValueError("wrong Lean toolchain")
    if found := FORBIDDEN.search(source):
        raise ValueError(f"forbidden construct: {found.group(0).strip()}")
    names = theorem_names(source)
    with tempfile.TemporaryDirectory() as folder:
        check = Path(folder) / "Check.lean"
        check.write_text(source + "".join(f"\n#print axioms {name}" for name in names) + "\n")
        run = subprocess.run(["lean", str(check)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if run.returncode or re.search(r"\b(warning|error)\b", run.stdout):
        raise ValueError(f"Lean reports a problem:\n{run.stdout}")
    check_reports(names, run.stdout)
    print(f"{len(names)} theorems checked; axioms: propext, Classical.choice, Quot.sound at most")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"error: {error}")
