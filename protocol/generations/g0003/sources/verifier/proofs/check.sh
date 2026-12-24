#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Usage: check.sh <built lean-svm checkout>
# Checks VerifierFreshness.lean (a graduation judges a current price) and the axioms of every theorem; see
# ../../tools/check_proofs.py. It imports the program's own modules, compiled first into a temporary
# directory with the test identities. Needs Node 20 or later.
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
library="$(cd -- "${1:?built lean-svm checkout required}" && pwd)/.lake/build/lib/lean"
python3 "$here/../../tools/check_proofs.py" --dependency "$1"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work/PerpUpG0003/Verifier"
export LEAN_PATH="$library:$work" PROOF_LEDGER="$work/checked"
cp "$here"/../PerpUpG0003/Verifier/*.lean "$work/PerpUpG0003/Verifier/"
node "$here/../generate.mjs" draft "$work/PerpUpG0003/Verifier"
cp "$here/../../tools/proofs"/{Steps,Payment,Timeless}.lean "$work/PerpUpG0003/"
cd "$work"
for module in Policy Verifier/{Layout,Ids,Support,Release,Evidence,Market,Components,Pool,Graduation} Steps Payment Timeless; do
  lean --root=. -o "PerpUpG0003/$module.olean" "PerpUpG0003/$module.lean"
done
python3 "$here/../../tools/check_proofs.py" "$here/../../tools/proofs/Timeless.lean"
python3 "$here/../../tools/check_proofs.py" "$here/VerifierFreshness.lean"
python3 "$here/../../tools/check_proofs.py" --inventory "$here"
