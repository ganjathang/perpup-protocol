#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Usage: check.sh <built lean-svm checkout>
# Checks CurveModel.lean, Steps.lean, Payment.lean, Orders.lean, CurveHandlers.lean, CurveChecks.lean and the axioms of
# every theorem; see ../../tools/check_proofs.py. CurveChecks.lean also runs the instructions on a concrete state.
# CurveHandlers.lean imports the program's own modules, with the test identities; they are
# compiled first into a temporary directory. Needs Node 20 or later.
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
library="$(cd -- "${1:?built lean-svm checkout required}" && pwd)/.lake/build/lib/lean"
python3 "$here/../../tools/check_proofs.py" --dependency "$1"
modules=(Layout Ids Support Token Open Trade Reset Sweep Handover)
work="$(mktemp -d)"
trap 'rm -f "$work"/checked "$work"/PerpUpG0003/{,Curve/}*.{lean,olean}; rmdir "$work/PerpUpG0003/Curve" "$work/PerpUpG0003" "$work"' EXIT
mkdir -p "$work/PerpUpG0003/Curve"
export LEAN_PATH="$library:$work" PROOF_LEDGER="$work/checked"
cp "$here"/../PerpUpG0003/Curve/*.lean "$work/PerpUpG0003/Curve/"
node "$here/../generate.mjs" draft "$work/PerpUpG0003/Curve"
python3 "$here/../../tools/check_proofs.py" "$here/CurveModel.lean"
cd "$work"
for module in "${modules[@]}"; do lean --root=. -o "PerpUpG0003/Curve/$module.olean" "PerpUpG0003/Curve/$module.lean"; done
for file in Steps Payment Orders; do
  python3 "$here/../../tools/check_proofs.py" "$here/../../tools/proofs/$file.lean"
  cp "$here/../../tools/proofs/$file.lean" PerpUpG0003/
  lean --root=. -o "PerpUpG0003/$file.olean" "PerpUpG0003/$file.lean"
done
python3 "$here/../../tools/check_proofs.py" "$here/CurveHandlers.lean"
cp "$here/CurveHandlers.lean" PerpUpG0003/
lean --root=. -o PerpUpG0003/CurveHandlers.olean PerpUpG0003/CurveHandlers.lean
python3 "$here/../../tools/check_proofs.py" "$here/CurveChecks.lean"
python3 "$here/../../tools/check_proofs.py" --inventory "$here"
