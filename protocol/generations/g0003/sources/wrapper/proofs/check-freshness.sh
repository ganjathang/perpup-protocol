#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Usage: check-freshness.sh <built lean-svm checkout>
# Checks LpFreshness.lean (the price an LP execution uses is current) and the axioms of every theorem; see
# ../../tools/check_proofs.py. It imports the program's own modules, compiled first into a temporary
# directory with the test identities, together with the Wrapper proofs it builds on. Needs Node 20 or later.
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
library="$(cd -- "${1:?built lean-svm checkout required}" && pwd)/.lake/build/lib/lean"
python3 "$here/../../tools/check_proofs.py" --dependency "$1"
modules=(Policy Feed/Math Wrapper/{Layout,Ids,Support,Create,Calls,LpLayout,LpMath,LpRules,LpSupport,LpRecords,LpCalls,LpMarket,LpFees,LpCollect,LpExecute,LpSettle,LpRequest,LpTable})
proofs=(Steps Payment Orders Timeless LpModel LpHandlers LpLots LpReturn LpPool LpFees LpExits LpRunning)
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work"/PerpUpG0003/{Feed,Wrapper}
export LEAN_PATH="$library:$work"
cp "$here/../../feed/PerpUpG0003/Feed/Math.lean" "$work/PerpUpG0003/Feed/"
cp "$here"/../PerpUpG0003/Wrapper/*.lean "$work/PerpUpG0003/Wrapper/"
node "$here/../generate.mjs" draft "$work/PerpUpG0003/Wrapper"
cp "$here/../../tools/proofs"/{Steps,Payment,Orders,Timeless}.lean "$work/PerpUpG0003/"
cp "$here"/{LpModel,LpHandlers,LpLots,LpReturn,LpPool,LpFees,LpExits,LpRunning}.lean "$work/PerpUpG0003/"
cd "$work"
node "$here/table.mjs" > PerpUpG0003/Wrapper/LpTable.lean
for module in "${modules[@]}" "${proofs[@]}"; do lean --root=. -o "PerpUpG0003/$module.olean" "PerpUpG0003/$module.lean"; done
python3 "$here/../../tools/check_proofs.py" "$here/LpFreshness.lean"
