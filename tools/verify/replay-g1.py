# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
"""Offline replay of the four G1 Lean proof files at the release candidate."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
MANIFEST = "571d303a76a162ed32c0df418eda93e931b523a2f59c565cc1c96657525bef5a"
LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def verify_images(directory):
    data = (directory / "build.json").read_bytes()
    require(sha256(data).hexdigest() == MANIFEST, "wrong release manifest")
    require(data == (ROOT / "protocol/devnet/releases/2026-12-19-g0001-devnet.json").read_bytes(),
            "release input drift")
    build = json.loads(data)
    for role, expected in build["sha256"].items():
        name = "perpup_feed.so" if role == "feed" else role + ".so"
        image = (directory / name).read_bytes()
        require(sha256(image).hexdigest() == expected, f"wrong image: {name}")
        print(name, len(image), expected, flush=True)
    return build["upstream"]


def replay(upstream, images, work, with_upstream):
    pins = verify_images(images)
    svm = upstream / ".lake/packages/lean-svm"
    for repo, pin in [(upstream, pins["percolatorLean"]), (svm, pins["leanSvm"])]:
        git = ["git", "-C", repo]
        require(subprocess.check_output(git + ["rev-parse", "HEAD"], text=True).strip() == pin,
                f"wrong checkout: {repo}")
        subprocess.run(git + ["diff", "--quiet", "HEAD"], check=True)
        require(not subprocess.check_output(git + ["ls-files", "--others", "--exclude-standard",
                                                    "--", "*.lean"]), "extra upstream Lean source")
    version = subprocess.check_output(["lean", "--version"], text=True)
    require(LEAN in version and "4.36.0" in version, "wrong Lean compiler")
    prefix = "protocol/generations/g0001"
    source = ROOT / prefix
    subprocess.run(["node", source / "sources/feed/feed-constants.mjs", "release", work,
                    images / "build.json"], cwd=work, check=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [
        work, upstream / ".lake/build/lib/lean", svm / ".lake/build/lib/lean"])))

    def check(file, *args):
        result = subprocess.run(["lean", "-j1", "--root=.", *args, file],
                                env=env, cwd=work, stdout=subprocess.PIPE, text=True)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        require("sorry" not in result.stdout, "unfinished proof")
        return result.stdout

    for name, original in [("PerpUpG0001/FeedConfig", None),
                           ("PerpUpG0001/Feed", "feed/Feed.lean"),
                           ("PerpUpGen1/Launch/PoolMath", "launch/PoolMath.lean")]:
        file = work / (name + ".lean")
        if original:
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes((source / "sources" / original).read_bytes())
        check(file.relative_to(work), "-o", name + ".olean")

    def prove(path, count):
        body = path.read_text()
        namespace = re.search(r"^namespace (\S+)", body, re.M)[1]
        names = re.findall(r"^(?:theorem|  cursor_replay) (\w+)", body, re.M)
        require(len(names) == count, f"unexpected inventory: {path}")
        reports = [f"#print axioms {namespace}.{name}" for name in names]
        (work / "Replay.lean").write_text(body + "\n" + "\n".join(reports) + "\n")
        output = check("Replay.lean", "-DwarningAsError=true")
        for name in names:
            target = re.escape(namespace + "." + name)
            allowed = r"(?:propext|Classical\.choice|Quot\.sound)"
            pattern = rf"^'{target}' (?:does not depend on any axioms|depends on axioms: \[{allowed}(?:,\s+{allowed})*\])$"
            require(re.search(pattern, output, re.M), f"missing or unexpected axiom report: {name}")
        print(path.name, count, "checked")


    for path, count in [("proofs/FeeCarry.lean", 3), ("proofs/Settlement.lean", 9),
                        ("sources/launch/PoolMathProofs.lean", 2),
                        ("sources/feed/FeedProofs.lean", 12)]:
        prove(source / path, count)

    if with_upstream:
        for arguments in (["scripts/check_orphans.py"],
                          ["scripts/check_certified_artifacts.py", "--check-build-dir", "build"]):
            subprocess.run([sys.executable, "-B", *arguments], cwd=upstream, check=True)
        for role, name, module, count in [
            ("core", "percolator", "Core", 9),
            ("matcher", "oracle_amm_matcher", "OracleAmmMatcher", 5),
            ("adapter", "oracle_adapter", "OracleAdapter", 5),
        ]:
            target = images / (role + ".so")
            cached = upstream / "build" / (name + ".so")
            require(target.read_bytes() == cached.read_bytes(), f"upstream mismatch: {role}")
            prove(upstream / "Percolator/Verify" / f"TypedCertified{module}.lean", count)


if __name__ == "__main__":
    require(sys.argv[3:] in ([], ["--upstream"]) and len(sys.argv) >= 3, "usage: python3 replay-g1.py PERCOLATOR_LEAN IMAGE_DIR [--upstream]")
    with tempfile.TemporaryDirectory() as scratch:
        replay(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), Path(scratch).resolve(), len(sys.argv) == 4)
