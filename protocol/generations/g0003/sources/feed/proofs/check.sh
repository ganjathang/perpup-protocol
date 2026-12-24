#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Usage: check.sh <built lean-svm checkout>
# Checks FeedModel.lean, FeedRound.lean, FeedHandlers.lean, FeedObserve.lean and the axioms of every theorem; see
# ../../tools/check_proofs.py. The files import the program's own modules. They are compiled first into a
# temporary directory, once for each of the two test builds: a threshold of one (draft) and of two
# (draft-threshold, the Mainnet setting). Needs Node 20 or later.
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
library="$(cd -- "${1:?built lean-svm checkout required}" && pwd)/.lake/build/lib/lean"
python3 "$here/../../tools/check_proofs.py" --dependency "$1"
modules=(Layout Ids Math Support Observe Round Transition Publish Program)
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
export PROOF_LEDGER="$work/checked"

for profile in draft draft-threshold; do
  dir="$work/$profile"
  mkdir -p "$dir/PerpUpG0003/Feed"
  cp "$here"/../PerpUpG0003/Feed/*.lean "$dir/PerpUpG0003/Feed/"
  node "$here/../generate.mjs" "$profile" "$dir/PerpUpG0003/Feed"
  export LEAN_PATH="$library:$dir"
  cd "$dir"
  for module in "${modules[@]}"; do lean --root=. -o "PerpUpG0003/Feed/$module.olean" "PerpUpG0003/Feed/$module.lean"; done
  cp "$here/../../tools/proofs/Steps.lean" PerpUpG0003/
  lean --root=. -o PerpUpG0003/Steps.olean PerpUpG0003/Steps.lean
  echo "== $profile"
  python3 "$here/../../tools/check_proofs.py" "$here/FeedModel.lean"
  python3 "$here/../../tools/check_proofs.py" "$here/FeedRound.lean"
  cp "$here/FeedRound.lean" .
  lean --root=. -o FeedRound.olean FeedRound.lean
  python3 "$here/../../tools/check_proofs.py" "$here/FeedHandlers.lean"
  python3 "$here/../../tools/check_proofs.py" "$here/FeedObserve.lean"
done
python3 "$here/../../tools/check_proofs.py" --inventory "$here"
