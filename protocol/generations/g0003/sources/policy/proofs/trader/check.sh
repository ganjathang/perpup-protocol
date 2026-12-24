#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Usage: check.sh <built percolator-lean checkout> <built lean-svm checkout>
# Checks TraderFacts.lean against the upstream theorems at the pin and prints the axioms of its own theorems
# and of every upstream theorem it uses or that README.md names. Needs the pinned Lean toolchain on PATH.
# Build the upstream modules first: lake build of the modules imported below, in the percolator-lean checkout.
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
pl="$(cd -- "${1:?built percolator-lean checkout required}" && pwd)"
svm="$(cd -- "${2:?built lean-svm checkout required}" && pwd)"
[[ "$(git -C "$pl" rev-parse HEAD)" == 6655750bab025f10365ccdbc0953364709e09d12 ]] || { echo "percolator-lean is not at the pin" >&2; exit 1; }
[[ "$(git -C "$svm" rev-parse HEAD)" == 82b05a6123e7655fecdeae77a544747364f3cfad ]] || { echo "lean-svm is not at the pin" >&2; exit 1; }
python3 "$here/../../../tools/check_proofs.py" --dependency "$svm"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work/PerpUpG0003"
export LEAN_PATH="$pl/.lake/build/lib/lean:$svm/.lake/build/lib/lean:$work"
cp "$here/../../PerpUpG0003/Policy.lean" "$work/PerpUpG0003/"
cp "$here/TraderFacts.lean" "$work/PerpUpG0003/"
cd "$work"
lean --root=. -o PerpUpG0003/Policy.olean PerpUpG0003/Policy.lean
lean --root=. -o PerpUpG0003/TraderFacts.olean PerpUpG0003/TraderFacts.lean
python3 -B - "$here/../../../tools" <<'PY'
import re, subprocess, sys
from pathlib import Path
sys.path.insert(0, sys.argv[1])
from check_proofs import FORBIDDEN, REPORT, check_inventory, check_reports, theorem_names

here = Path(sys.argv[1]).parent / "policy/proofs/trader"
try:
    check_inventory(here, [here / "TraderFacts.lean"])
except ValueError as error:
    sys.exit(f"error: {error}")
source = Path("PerpUpG0003/TraderFacts.lean").read_text()
if found := FORBIDDEN.search(source):
    sys.exit(f"error: forbidden construct: {found.group(0).strip()}")
own = theorem_names(source)
proofs, verify = "Percolator.Core.Proofs.", "Percolator.Verify."
# (module to import, full theorem name)
upstream = [
    ("Percolator.Core.Proofs.LiquidateDslModes", proofs + "liquidateMode0BankruptcySafety_proved"),
    ("Percolator.Core.Proofs.LiquidateDslMode1", proofs + "liquidateMode1TakeoverAndPartial_proved"),
    ("Percolator.Core.Proofs.LiquidateDslHealthyReject", proofs + "liquidateRejectsHealthyOrStale_proved"),
    ("Percolator.Core.Proofs.LiquidateDslNV", proofs + "liquidateKeepsOtherLegs_proved"),
    ("Percolator.Core.Proofs.LiquidateDslNVFixRej", proofs + "liqHlth_setup"),
    ("Percolator.Core.Proofs.LiquidateDslNV", proofs + "liquidateMode0BankruptcySafetyNV_proved"),
    ("Percolator.Core.Proofs.LiquidateDslNV", proofs + "liquidateMode1TakeoverAndPartialNV_proved"),
    ("Percolator.Core.Proofs.LiquidateDslNV", proofs + "liquidateRejectsHealthyOrStaleNV_proved"),
    ("Percolator.Core.Proofs.RiskInstances", proofs + "op12_rejects_healthy_perLeg_or_stale"),
    ("Percolator.Core.Proofs.WindDown", proofs + "resolveMarketTransitions_proved"),
    ("Percolator.Core.Proofs.WindDown", proofs + "resolveMarketTransitionsNV_proved"),
    ("Percolator.Core.Proofs.WindDown", proofs + "claimResolvedPayoutAndSolvency_proved"),
    ("Percolator.Core.Proofs.WindDown", proofs + "claimResolvedPayoutAndSolvencyNV_proved"),
    ("Percolator.Core.Proofs.WindDown", proofs + "clearDeadLegSettlesAndClears_proved"),
    ("Percolator.Core.Proofs.TradeOps", proofs + "tradeAuthSolvencyAndFrame_proved"),
    ("Percolator.Core.Proofs.Withdraw", proofs + "withdrawCollateralBooksAndOwner_proved"),
    ("Percolator.Verify.AbstractKernelSpecs", "Percolator.Core.Kernels.Specs.settleFirewallLoss_spec"),
    ("Percolator.Verify.PromiseCoreCranksFwd", verify + "PromiseCoreCranksFwd.op17_claimResolved_constructive"),
    ("Percolator.Verify.PromiseCoreFlatWithdrawFwd", verify + "PromiseCoreFlatWithdrawFwd.op7_flat_withdraw_exists"),
]
failed = False
# One file per upstream module: some audit modules cannot be imported together.
groups = {"PerpUpG0003.TraderFacts": own}
for module, name in upstream:
    groups.setdefault(module, []).append(name)
for module, names in groups.items():
    Path("Check.lean").write_text(f"import {module}\n" + "".join(f"#print axioms {name}\n" for name in names))
    run = subprocess.run(["lean", "Check.lean"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(run.stdout, end="")
    try:
        if run.returncode:
            raise ValueError("Lean reports a problem")
        check_reports(names, run.stdout)
    except ValueError as error:
        failed = True
        print(f"error: {module}: {error}")
if failed:
    sys.exit(1)
print(f"{len(own)} own and {len(upstream)} upstream theorems; axioms: propext, Classical.choice, Quot.sound at most")
PY
