#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
"""The main theorems of this line, for replay.sh: every name in the first column of the tables of theorems in the READMEs.

A table counts if its first heading is "Theorem" or "Statement". A name in it that no proof file declares is an error, so
what the READMEs say is proved and what is replayed cannot drift apart. Prints one line for each export: the program, its
modules and its names, separated by tabs, the lists by spaces.

Usage: replay_names.py <folder of the line>"""
import collections
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "g0003/sources/tools"))
from check_proofs import code_of  # noqa: E402

PROGRAMS = ["matcher", "price", "register", "curve", "wrapper", "verifier"]
WORD = re.compile(r"^(?:namespace\s+(?P<open>\S+)|section\b\s*(?P<section>\S*)|end\b|"
                  r"(?P<private>private\s+)?(?:protected\s+|noncomputable\s+)*(?:theorem|lemma|def|abbrev|structure|inductive)\s+(?P<name>[^\s:({\[⦃]+))", re.M)


def declared(source):
    """The full names that a file declares, without the private ones, which an export cannot name."""
    scopes, names = [], []
    for match in WORD.finditer(code_of(source)):
        if match["open"]:
            scopes.append(match["open"])
        elif match["section"] is not None:
            scopes.append("")
        elif match["name"]:
            if not match["private"]:
                names.append(".".join([scope for scope in scopes if scope] + [match["name"]]))
        elif scopes:
            scopes.pop()
    return names


def listed(readme):
    """The names in the first column of the tables of theorems, with their lines."""
    names, inside = [], False
    for number, line in enumerate(readme.split("\n"), 1):
        if not line.startswith("|"):
            inside = False
            continue
        first = line.strip().strip("|").split("|")[0].strip()
        if first in ("Theorem", "Statement"):
            inside = True
        elif inside:
            names += [(number, name) for name in re.findall(r"`([^`]+)`", first)]
    return names


def fits(full, path, name):
    """A name as the READMEs write it, without its namespace, or a proof file, which stands for all it declares."""
    if name.endswith(".lean"):
        return path.as_posix().endswith("/" + name)
    return full == name or full.endswith("." + name)


def program_of(path):
    """The program that a proof file is about, by the first word of its name. The accounting of the pool, the graduation
    and the reservation belong to the Wrapper."""
    word = re.match(r"(?:Loader)?([A-Z][a-z]*)", path.stem)
    program = word[1].lower() if word else ""
    other = {"handover": "curve", "finalize": "curve", "finalized": "curve", "resolved": "verifier", "starts": "verifier"}
    return other.get(program, program if program in PROGRAMS else "wrapper")


def order(export):
    program, _, apart = export.partition("-")
    return PROGRAMS.index(program), apart


def export_of(path):
    """The export of a proof file: its program, or one of its own for a file that rests on this line's own `Steps`. The
    other files rest on the released line's module of the same declarations, and no export can import both."""
    apart = re.search(r"^import PerpUpG0004\.Steps$", path.read_text(), re.M)
    return program_of(path) + ("-steps" if apart else "")


def collect(line):
    sources = line / "sources"
    files = {folder: sorted((sources / folder).glob("proofs/*.lean")) for folder in ("matcher", "price", "register", "curve", ".")}
    own = [(line / "README.md", files["register"] + files["curve"] + files["."]),
           (sources / "price/README.md", files["price"]), (sources / "matcher/README.md", files["matcher"])]
    found, missing = collections.defaultdict(lambda: (set(), set())), []
    for readme, proofs in own:
        where = [(name, path) for path in proofs for name in declared(path.read_text())]
        names = listed(readme.read_text())
        if not names:
            missing.append(f"{readme}: no table of theorems")
        for number, name in names:
            hits = [(full, path) for full, path in where if fits(full, path, name)]
            if not hits and "." in name:  # a field: its structure is the declaration
                hits = [(full, path) for full, path in where if fits(full, path, name.rpartition(".")[0])]
            if not hits:
                missing.append(f"{readme}:{number}: no proof file declares {name}")
            for full, path in hits:
                modules, theorems = found[export_of(path)]
                modules.add(path.stem if path.parent.parent.name == "matcher" else f"PerpUpG0004.{path.stem}")
                theorems.add(full)
    missing += [f"no theorem of the {program}" for program in PROGRAMS if program not in found]
    if missing:
        raise SystemExit("\n".join(missing))
    return [(program, sorted(found[program][0]), sorted(found[program][1])) for program in sorted(found, key=order)]


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    for program, modules, theorems in collect(Path(sys.argv[1]).resolve()):
        print(program, " ".join(modules), " ".join(theorems), sep="\t")
