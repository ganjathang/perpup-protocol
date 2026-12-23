#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Usage: build.sh <built lean-svm checkout> <output dir> draft|release [identities.json]
# A draft build also writes the test programs of testing/ and the test identities of the harness.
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
if grep -rnE 'sysGetRent|rentExempt|SysvarRent' "$here/PerpUpG0003"; then echo "the Curve must not compute rent" >&2; exit 1; fi

stage="$out/stage" # written anew by every build; nothing is deleted
mkdir -p "$stage/PerpUpG0003/Curve"
cp "$here"/PerpUpG0003/Curve/*.lean "$stage/PerpUpG0003/Curve/"
node "$here/generate.mjs" "$profile" "$stage/PerpUpG0003/Curve" "${@:4}"
export LEAN_PATH="$lean_svm/.lake/build/lib/lean:$stage"
cd "$stage"
for module in Layout Ids Support Token Open Trade Reset Sweep Handover Finalize Program; do
  lean --root=. -o "PerpUpG0003/Curve/$module.olean" "PerpUpG0003/Curve/$module.lean"
done
compile() { # <module> <entrypoint> <file>
  "$lean_svm/.lake/build/bin/lean-svm" build "$1" "$2" -o "$3.so" --certify 2>&1 | tee "$3.log"
  grep -q 'refinement   : CERTIFIED' "$3.log"
  cp "$3.so" "$3.log" "$out/"
}
compile PerpUpG0003.Curve.Program PerpUpG0003.Curve.entrypoint perpup_curve
if [[ "$profile" == draft ]]; then
  mkdir -p PerpUpG0003/CurveTest
  cp "$here"/testing/PerpUpG0003/CurveTest/*.lean PerpUpG0003/CurveTest/
  for module in Shared Feed Verifier Wrapper Token; do
    lean --root=. -o "PerpUpG0003/CurveTest/$module.olean" "PerpUpG0003/CurveTest/$module.lean"
  done
  for module in Feed Verifier Wrapper Token; do
    compile "PerpUpG0003.CurveTest.$module" "PerpUpG0003.CurveTest.$module.entrypoint" "test_$(tr '[:upper:]' '[:lower:]' <<< "$module")"
  done
  node "$here/testing/generate.mjs" "$out/curve_ids.rs"
  # A faulty Curve for the harness, in a stage of its own.
  fault="$out/stage-fault"
  mkdir -p "$fault/PerpUpG0003"
  cp -R "$stage/PerpUpG0003/Curve" "$fault/PerpUpG0003/"
  node "$here/testing/faults.mjs" lastsale "$fault/PerpUpG0003/Curve"
  export LEAN_PATH="$lean_svm/.lake/build/lib/lean:$fault"
  cd "$fault"
  for module in Trade Reset Sweep Handover Finalize Program; do
    lean --root=. -o "PerpUpG0003/Curve/$module.olean" "PerpUpG0003/Curve/$module.lean"
  done
  compile PerpUpG0003.Curve.Program PerpUpG0003.Curve.entrypoint fault_lastsale
fi
printf '%s\n' "$profile" > "$out/profile"
(cd "$out" && shasum -a 256 -- *.so | tee programs.sha256)
