#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
"""Check a file of theorems with the pinned Lean toolchain on PATH (core Lean, no packages).

Fails on a Lean error or warning, a forbidden construct, a declaration form this tool does not read, a theorem name that
occurs twice, a theorem without its own axiom report, and any axiom other than propext, Classical.choice and Quot.sound.

Usage: check_proofs.py <file.lean>
       check_proofs.py --dependency <lean-svm checkout>   the checkout is at the pin and unmodified
       check_proofs.py --inventory <folder> [--elsewhere <script> <file.lean>]...
                                                          every .lean file of the folder was checked
A file that passes is noted in the file named by PROOF_LEDGER, if set; --inventory reads it. A subfolder is its
own folder if a line of its check.sh that is not a comment names the file; proofs/check-all.sh runs that script. This and `--elsewhere` read the script's text;
they do not show that it ran. `--elsewhere` names a file that another script of the folder checks."""
import collections
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
LEAN_SVM_PIN = "82b05a6123e7655fecdeae77a544747364f3cfad"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|implemented_by|extern|unsafe|partial)\b|maxHeartbeats|^\s*(private\s+)?axiom\s", re.M)
THEOREM = re.compile(r"^(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([^\s:({\[⦃]+)", re.M)
# The next four are matched against the code without comments and strings.
KEYWORD = re.compile(r"(?<![\w.'])(theorem|lemma)(?![\w'])")
UNREAD = re.compile(r"(?<![\w'])(axiom|macro_rules|syntax|declare_syntax_cat|elab|elab_rules|run_cmd|run_elab|run_meta|initialize|"
                    r"builtin_initialize|ofReduceBool|ofReduceNat|trustCompiler)(?![\w'])|\+native\b|#exit\b")
MACRO = re.compile(r"(?<![\w.'])macro(?![\w'])(?![^=]*:\s*tactic\s*=>)")
OPTION = re.compile(r"(?<![\w.'])set_option\s+(?!(?:autoImplicit|hygiene|maxRecDepth)(?![\w.]))([\w.]+)")
REPORT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])")


def code_of(source):
    """`source` with comments, strings and character literals blanked; line breaks stay."""
    out = list(source)
    token = re.compile(r"""/-|--|"(?:\\.|[^"\\])*"|(?<![\w'])'(?:\\[^']+|[^'\\\n])'""", re.S)
    position = 0
    while found := token.search(source, position):
        start, position = found.start(), found.end()
        if found.group(0) == "--":
            position = source.find("\n", start) % (len(source) + 1)
        elif found.group(0) == "/-":
            depth = 1
            while depth and (inner := re.compile(r"/-|-/").search(source, position)):
                depth += 1 if inner.group(0) == "/-" else -1
                position = inner.end()
            if depth:
                position = len(source)
        out[start:position] = [c if c == "\n" else " " for c in source[start:position]]
    return "".join(out)


def theorem_names(source):
    """Full names of all theorems. The file has one namespace and may not nest another, and every theorem starts its
    line, after `private` or `protected` at most."""
    if found := re.search("[«»]", source):
        raise ValueError("unsupported construct: a name in « », which can hide a comment mark")
    code = code_of(source)
    if found := UNREAD.search(code) or MACRO.search(code) or OPTION.search(code):
        raise ValueError(f"unsupported construct: {found.group(0).strip()}")
    spaces = re.findall(r"(?<![\w.'])namespace\s+(\S+)", code)
    if len(spaces) != 1:
        raise ValueError(f"expected one namespace, found {len(spaces)}")
    read = list(THEOREM.finditer(code))
    starts = {match.start() + match.group(0).rindex("theorem" if "theorem" in match.group(0).split() else "lemma") for match in read}
    unread = sorted({code.count("\n", 0, match.start()) + 1 for match in KEYWORD.finditer(code) if match.start() not in starts})
    if unread:
        raise ValueError(f"theorem declared in a form this check does not read, line {', '.join(map(str, unread))}")
    names = [f"{spaces[0]}.{match.group(1)}" for match in read]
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


def check_dependency(checkout, pin=LEAN_SVM_PIN):
    def git(*args):
        return subprocess.run(["git", "-C", str(checkout), *args], capture_output=True, text=True, check=True).stdout.strip()

    if git("rev-parse", "HEAD") != pin:
        raise ValueError("lean-svm is not at the pin")
    if git("status", "--porcelain"):
        raise ValueError("lean-svm checkout is modified")


def commands(script):
    return [re.sub(r"(^|\s)#.*", "", line) for line in Path(script).read_text().splitlines()]


def check_inventory(folder, checked, elsewhere=()):
    """Every .lean file of `folder` is in `checked`, or in `elsewhere`, pairs of a script and the name of a file that the
    script runs this check on."""
    folder = Path(folder).resolve()
    listed = {Path(line).resolve() for line in checked}
    for script, name in elsewhere:
        if not any("check_proofs.py" in line and f'/{name}"' in line for line in commands(script)):
            raise ValueError(f"{Path(script).name} does not check {name}")
        listed.add(folder / name)

    def own(path):
        scripts = [above / "check.sh" for above in path.parents if folder in above.parents and (above / "check.sh").exists()]
        return not any(path.name in line for script in scripts for line in commands(script))

    missed = sorted(str(path.relative_to(folder)) for path in folder.rglob("*.lean") if own(path) and path not in listed)
    if missed:
        raise ValueError(f"not checked: {', '.join(missed)}")


def main():
    args = sys.argv[1:]
    if len(args) == 2 and args[0] == "--dependency":
        return check_dependency(args[1])
    if len(args) >= 2 and args[0] == "--inventory" and len(args[2:]) % 3 == 0 and set(args[2::3]) <= {"--elsewhere"}:
        if not (ledger := os.environ.get("PROOF_LEDGER")):
            raise ValueError("--inventory needs PROOF_LEDGER")
        return check_inventory(args[1], Path(ledger).read_text().splitlines(), list(zip(args[3::3], args[4::3])))
    if len(args) != 1 or args[0].startswith("-"):
        raise ValueError("usage: see the head of check_proofs.py")
    source = Path(args[0]).read_text()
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
    if ledger := os.environ.get("PROOF_LEDGER"):
        with open(ledger, "a") as notes:
            notes.write(f"{Path(args[0]).resolve()}\n")
    print(f"{len(names)} theorems checked; axioms: propext, Classical.choice, Quot.sound at most")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"error: {error}")
