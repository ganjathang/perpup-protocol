#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Usage: build.sh <built lean-svm checkout> <output dir> draft|release [identities.json]
# A draft build makes four programs with test identities: the FEED, the FEED for a local source
# cluster, a successor of the first and one that demands two of three publishers. Needs the pinned Lean toolchain on PATH. The output directory
# must be outside the repository.
set -euo pipefail

LEAN_SVM_PIN=82b05a6123e7655fecdeae77a544747364f3cfad
LEAN_COMMIT=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
lean_svm="$(cd -- "${1:?built lean-svm checkout required}" && pwd)"
mkdir -p "${2:?output directory required}"
out="$(cd -- "$2" && pwd)"
profile="${3:?draft or release required}"
repo="$(git -C "$here" rev-parse --show-toplevel)"
[[ "$profile" == draft || "$profile" == release ]] || { echo "profile must be draft or release" >&2; exit 1; }
[[ "$out/" != "$repo/"* ]] || { echo "output directory is inside the repository" >&2; exit 1; }
[[ "$(git -C "$lean_svm" rev-parse HEAD)" == "$LEAN_SVM_PIN" ]] || { echo "lean-svm is not at the pin" >&2; exit 1; }
[[ -z "$(git -C "$lean_svm" status --porcelain)" ]] || { echo "lean-svm checkout is modified" >&2; exit 1; }
lean --version | grep -q "commit $LEAN_COMMIT," || { echo "wrong Lean toolchain" >&2; exit 1; }
# Section 0: the runtime decides about rent, no program reads the sysvar.
if grep -rnE 'sysGetRent|rentExempt|SysvarRent' "$here/PerpUpG0003"; then echo "the FEED must not compute rent" >&2; exit 1; fi

work="$out/stage" # written anew by every build; nothing is deleted
compile() { # <identity profile> <file> [identities.json]
  local stage="$work/$2"
  mkdir -p "$stage/PerpUpG0003/Feed"
  cp "$here"/PerpUpG0003/Feed/*.lean "$stage/PerpUpG0003/Feed/"
  node "$here/generate.mjs" "$1" "$stage/PerpUpG0003/Feed" "${@:3}"
  (
    export LEAN_PATH="$lean_svm/.lake/build/lib/lean:$stage"
    cd "$stage"
    for module in Layout Ids Math Support Observe Round Transition Publish Program; do
      lean --root=. -o "PerpUpG0003/Feed/$module.olean" "PerpUpG0003/Feed/$module.lean"
    done
    "$lean_svm/.lake/build/bin/lean-svm" build PerpUpG0003.Feed.Program PerpUpG0003.Feed.entrypoint -o "$2.so" --certify 2>&1 | tee "$2.log"
    grep -q 'refinement   : CERTIFIED' "$2.log"
    cp "$2.so" "$2.log" "$out/"
  )
}
compile "$profile" perpup_feed "${@:4}"
if [[ "$profile" == draft ]]; then
  compile draft-local perpup_feed_local
  compile draft-successor perpup_feed_successor
  compile draft-threshold perpup_feed_threshold
  cp "$work/perpup_feed/PerpUpG0003/Feed/feed_ids.rs" "$out/"
fi
printf '%s\n' "$profile" > "$out/profile"
(cd "$out" && shasum -a 256 -- *.so | tee programs.sha256)
