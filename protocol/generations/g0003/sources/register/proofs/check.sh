#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Usage: check.sh <built lean-svm checkout>
# Checks RegisterModel.lean, Steps.lean, Payment.lean, RegisterSteps.lean, RegisterHandlers.lean, RegisterCommit.lean,
# RegisterRefines.lean, RegisterChecks.lean and the axioms of every theorem; see ../../tools/check_proofs.py.
# RegisterSteps.lean and the files after it import the program's own modules, with the test identities; they are
# compiled first into a temporary directory. Needs Node 20 or later.
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
library="$(cd -- "${1:?built lean-svm checkout required}" && pwd)/.lake/build/lib/lean"
python3 "$here/../../tools/check_proofs.py" --dependency "$1"
modules=(Layout Ids Support Governance Release Market)
work="$(mktemp -d)"
trap 'rm -f "$work"/checked "$work"/PerpUpG0003/{,Register/}*.{lean,olean}; rmdir "$work/PerpUpG0003/Register" "$work/PerpUpG0003" "$work"' EXIT
mkdir -p "$work/PerpUpG0003/Register"
export LEAN_PATH="$library:$work" PROOF_LEDGER="$work/checked"
cp "$here"/../PerpUpG0003/Register/*.lean "$work/PerpUpG0003/Register/"
node "$here/../generate.mjs" draft "$work/PerpUpG0003/Register"
cd "$work"
for module in "${modules[@]}"; do lean --root=. -o "PerpUpG0003/Register/$module.olean" "PerpUpG0003/Register/$module.lean"; done

# check <source file>: the proof check, then the module for the files that import it.
check() {
  local name="$(basename "$1" .lean)"
  python3 "$here/../../tools/check_proofs.py" "$1"
  cp "$1" "PerpUpG0003/$name.lean"
  lean --root=. -o "PerpUpG0003/$name.olean" "PerpUpG0003/$name.lean"
}
for name in Steps Payment; do check "$here/../../tools/proofs/$name.lean"; done
for name in Model Steps Handlers Commit Refines Checks; do check "$here/Register$name.lean"; done
python3 "$here/../../tools/check_proofs.py" --inventory "$here"
