#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
"""The main theorems of this line, for replay.sh: every name in the first column of the tables of theorems in the READMEs.

A table counts if its first heading is "Theorem" or "Statement". A name in it that no proof file declares is an error, so
what the READMEs say is proved and what is replayed cannot drift apart. Prints one line for each export: the program, its
modules and its names, separated by tabs, the lists by spaces. A program that replay_parts.tsv names is exported in parts, so
that a browser has the memory to check each of them. The parts hold the claimed names, each once and none left out.

The two files of statements write main theorems out in full. Each of these closes with a theorem that a table lists, and goes to
the export of that theorem.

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


def parts_of(text):
    """The parts of replay_parts.tsv: the program, the part, and the proof files or single names that belong to it."""
    rows = [row.split("\t") for row in text.split("\n") if row.strip() and not row.startswith("#")]
    wrong = [row for row in rows if len(row) != 3 or not all(row) or row[0] not in PROGRAMS]
    if wrong:
        raise SystemExit(f"replay_parts.tsv: not a program, a part and its members: {wrong[0]}")
    return [(program, part, members.split()) for program, part, members in rows]


def divided(found, parts):
    """The exports with every program that has parts divided into them. `found` holds pairs of a module and a name. A single
    name goes before the file that declares it."""
    done, wrong = dict(found), []
    for program in dict.fromkeys(program for program, _, _ in parts):
        claimed, own = done.pop(program, set()), [(part, members) for name, part, members in parts if name == program]
        if len({part for part, _ in own}) != len(own):
            wrong.append(f"{program}: two parts have the same name")
        places, used = collections.defaultdict(list), set()
        for part, members in own:
            for member in members:
                places[member].append(part)
        wrong += [f"{program}: {member} is in {len(where)} parts" for member, where in places.items() if len(where) > 1]
        for module, name in sorted(claimed):
            single = [member for member in places if "." in member and (name == member or name.endswith("." + member))]
            member = single[0] if single else module.rpartition(".")[2]
            if len(single) > 1 or member not in places:
                wrong.append(f"{program}: {name} of {module} is in {'two parts' if single else 'no part'}")
                continue
            used.add(member)
            done.setdefault(f"{program}-{places[member][0]}", set()).add((module, name))
        wrong += [f"{program}: {member} has no claimed name" for member in places if member not in used]
        pieces = [name for part, _ in own for _, name in done.get(f"{program}-{part}", ())]
        if not wrong and sorted(pieces) != sorted({name for _, name in claimed}):
            wrong.append(f"{program}: the parts do not hold the claimed names, each once")
    if wrong:
        raise SystemExit("replay_parts.tsv: " + "\n".join(wrong))
    return done


RESTATED = re.compile(r"^theorem (\S+)(?:(?!^(?:theorem|end)\b).)*?:=\n  (PerpUpG0004\.\S+)", re.M | re.S)
STATEMENTS = {"PerpUpG0004.Statements": "proofs/Statements.lean", "MatcherStatements": "matcher/proofs/MatcherStatements.lean"}


def restated(sources):
    """The theorems of the files of statements: the module, the full name and the theorem that each closes with."""
    found = []
    for module, name in STATEMENTS.items():
        code = code_of((sources / name).read_text())
        space, pairs = re.search(r"^namespace (\S+)", code, re.M)[1], RESTATED.findall(code)
        if len(pairs) != len(re.findall(r"^theorem ", code, re.M)):
            raise SystemExit(f"{name}: a theorem does not close with a named one of this line")
        found += [(module, f"{space}.{own}", closed) for own, closed in pairs]
    return found


def joined(found, answers):
    """The exports with every restated theorem beside the one that it closes with."""
    wrong = []
    for module, name, theorem in answers:
        homes = [export for export, claims in found.items() if any(theorem == claim for _, claim in claims)]
        if not homes:
            wrong.append(f"{name}: no README table lists {theorem}")
        for export in homes[:1]:
            found[export].add((module, name))
    if wrong:
        raise SystemExit("\n".join(wrong))
    return found


def collect(line):
    sources = line / "sources"
    files = {folder: sorted((sources / folder).glob("proofs/*.lean")) for folder in ("matcher", "price", "register", "curve", ".")}
    own = [(line / "README.md", files["register"] + files["curve"] + files["."]),
           (sources / "price/README.md", files["price"]), (sources / "matcher/README.md", files["matcher"])]
    found, missing = collections.defaultdict(set), []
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
                found[export_of(path)].add((path.stem if path.parent.parent.name == "matcher" else f"PerpUpG0004.{path.stem}", full))
    missing += [f"no theorem of the {program}" for program in PROGRAMS if program not in found]
    if missing:
        raise SystemExit("\n".join(missing))
    found = joined(divided(found, parts_of((line / "replay_parts.tsv").read_text())), restated(sources))
    return [(export, *(sorted(set(column)) for column in zip(*found[export]))) for export in sorted(found, key=order)]


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    for program, modules, theorems in collect(Path(sys.argv[1]).resolve()):
        print(program, " ".join(modules), " ".join(theorems), sep="\t")
