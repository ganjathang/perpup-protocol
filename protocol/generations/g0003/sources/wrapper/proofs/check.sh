#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Usage: check.sh <built lean-svm checkout>
# Checks Steps.lean, Payment.lean, Orders.lean, Timeless.lean, LpModel.lean, LpDecision.lean, LpHandlers.lean, LpLots.lean, LpReturn.lean, LpPool.lean, LpFees.lean, LpExits.lean, LpDistinct.lean, LpGraduate.lean, LpRunning.lean, LpOwner.lean, LpDeposit.lean, LpCreate.lean, LpRequests.lean, LpRedeemRequest.lean, LpRedeemLot.lean, LpSettleLocked.lean, LpDrawn.lean, LpCancel.lean, the files of the second loop below, and the axioms of every theorem; see
# ../../tools/check_proofs.py. The files import the program's own modules, with the test identities, and the
# decision table of section 11.3, generated from decisions.json. They are compiled first into a temporary directory. Needs Node 20 or later.
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
library="$(cd -- "${1:?built lean-svm checkout required}" && pwd)/.lake/build/lib/lean"
python3 "$here/../../tools/check_proofs.py" --dependency "$1"
modules=(Policy Feed/Math Wrapper/{Layout,Ids,Support,Create,Calls,LpLayout,LpMath,LpRules,LpSupport,LpRecords,LpCalls,LpMarket,LpFees,LpCollect,LpExecute,LpSettle,LpRequest,LpTable,Graduate})
work="$(mktemp -d)"
trap 'rm -f "$work"/checked "$work"/PerpUpG0003/{,Feed/,Verifier/,Wrapper/}*.{lean,olean}; rmdir "$work"/PerpUpG0003/{Feed,Verifier,Wrapper} "$work/PerpUpG0003" "$work"' EXIT
mkdir -p "$work"/PerpUpG0003/{Feed,Verifier,Wrapper}
export LEAN_PATH="$library:$work" PROOF_LEDGER="$work/checked"
cp "$here/../../feed/PerpUpG0003/Feed/Math.lean" "$work/PerpUpG0003/Feed/"
cp "$here"/../PerpUpG0003/Wrapper/*.lean "$work/PerpUpG0003/Wrapper/"
cp "$here"/../../verifier/PerpUpG0003/Verifier/{Layout,Support,Pool}.lean "$work/PerpUpG0003/Verifier/"
node "$here/../../verifier/generate.mjs" draft "$work/PerpUpG0003/Verifier"
node "$here/../generate.mjs" draft "$work/PerpUpG0003/Wrapper"
cd "$work"
node "$here/table.mjs" > PerpUpG0003/Wrapper/LpTable.lean
modules+=(Verifier/{Layout,Ids,Support,Pool}) # the verifier's check of a new pool record, for LpStart
for module in "${modules[@]}"; do lean --root=. -o "PerpUpG0003/$module.olean" "PerpUpG0003/$module.lean"; done
for file in Steps Payment Orders Timeless; do
  python3 "$here/../../tools/check_proofs.py" "$here/../../tools/proofs/$file.lean"
  cp "$here/../../tools/proofs/$file.lean" PerpUpG0003/
  lean --root=. -o "PerpUpG0003/$file.olean" "PerpUpG0003/$file.lean"
done
for file in LpModel LpDecision; do python3 "$here/../../tools/check_proofs.py" "$here/$file.lean"; done
cp "$here/LpModel.lean" PerpUpG0003/
lean --root=. -o PerpUpG0003/LpModel.olean PerpUpG0003/LpModel.lean
for file in LpHandlers LpLots LpReturn LpPool LpFees LpExits LpDistinct LpGraduate LpRunning LpOwner LpDeposit LpCreate LpRequests LpRedeemRequest LpRedeemLot LpSettleLocked LpDrawn LpCancel; do
  python3 "$here/../../tools/check_proofs.py" "$here/$file.lean"
  cp "$here/$file.lean" PerpUpG0003/
  lean --root=. -o "PerpUpG0003/$file.olean" "PerpUpG0003/$file.lean"
done
# recreation of closed records, the settlement record, the sum of a cohort, closing a market, one pool over a history
for file in LpRecreate LpProvenance LpCohort LpClosure LpStart LpReach; do
  python3 "$here/../../tools/check_proofs.py" "$here/$file.lean"
  cp "$here/$file.lean" PerpUpG0003/
  lean --root=. -o "PerpUpG0003/$file.olean" "PerpUpG0003/$file.lean"
done
python3 "$here/../../tools/check_proofs.py" --inventory "$here" --elsewhere "$here/check-freshness.sh" LpFreshness.lean
python3 "$here/../../tools/check_proofs.py" --inventory "$here/../../tools/proofs"
