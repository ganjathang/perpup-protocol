#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Usage: build.sh <built lean-svm checkout> <output dir> draft|release [inputs.json] [Curve build dir]
# A draft also builds test_verifier_no_freeze.so, for a DEX over a mint without a freeze authority.
# Needs the pinned Lean toolchain on PATH. The output directory must be outside the repository.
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
if grep -rnE 'sysGetRent|rentExempt|SysvarRent' "$here/PerpUpG0003"; then echo "the Verifier must not compute rent" >&2; exit 1; fi

# build <name> <stage directory> [inputs.json]
build() {
  local name="$1" stage="$out/$2" # written anew by every build; nothing is deleted
  mkdir -p "$stage/PerpUpG0003/Verifier"
  cp "$here"/PerpUpG0003/Verifier/*.lean "$stage/PerpUpG0003/Verifier/"
  node "$here/generate.mjs" "$profile" "$stage/PerpUpG0003/Verifier" "${@:3}"
  export LEAN_PATH="$lean_svm/.lake/build/lib/lean:$stage"
  cd "$stage"
  lean --root=. -o PerpUpG0003/Policy.olean PerpUpG0003/Policy.lean
  for module in Layout Ids Support Release Evidence Market Components Pool Graduation Operating Program; do
    lean --root=. -o "PerpUpG0003/Verifier/$module.olean" "PerpUpG0003/Verifier/$module.lean"
  done
  "$lean_svm/.lake/build/bin/lean-svm" build PerpUpG0003.Verifier.Program PerpUpG0003.Verifier.entrypoint -o "$name.so" --certify 2>&1 | tee "$name.log"
  grep -q 'refinement   : CERTIFIED' "$name.log"
  cp "$name.so" "$name.log" "$out/"
}

inputs=("${@:4}")
for i in ${inputs[@]+"${!inputs[@]}"}; do inputs[i]="$(cd -- "$(dirname -- "${inputs[i]}")" && pwd)/$(basename -- "${inputs[i]}")"; done
build perpup_verifier stage ${inputs[@]+"${inputs[@]}"}
if [[ "$profile" == draft ]]; then
  printf '{ "allowFreeze": 0 }\n' > "$out/no-freeze.json"
  build test_verifier_no_freeze stage-no-freeze "$out/no-freeze.json"
fi
printf '%s\n' "$profile" > "$out/profile"
(cd "$out" && shasum -a 256 -- *.so | tee programs.sha256)
