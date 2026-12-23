#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Usage: build.sh <built lean-svm checkout> <output dir> draft|release [identities.json] [Curve build dir]
# A draft build also writes the test identities of the harness, a program that does nothing, a program
# around the LP arithmetic, and the faulty Wrappers of testing/faults.mjs. The faulty ones are not certified.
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
if grep -rnE 'sysGetRent|rentExempt|SysvarRent' "$here/PerpUpG0003"; then echo "the Wrapper must not compute rent" >&2; exit 1; fi

stage="$out/stage" # written anew by every build; nothing is deleted
mkdir -p "$stage/PerpUpG0003/Wrapper"
cp "$here"/PerpUpG0003/Wrapper/*.lean "$stage/PerpUpG0003/Wrapper/"
node "$here/generate.mjs" "$profile" "$stage/PerpUpG0003/Wrapper" "${@:4}"
export LEAN_PATH="$lean_svm/.lake/build/lib/lean:$stage"
cd "$stage"
modules=(Layout Ids Support Create Calls Graduate LpLayout LpMath LpRules LpSupport LpRecords LpRequest LpCollect LpCalls LpMarket LpFees LpExecute LpSettle LpCapacity LpAssert Program)
lean --root=. -o PerpUpG0003/Policy.olean PerpUpG0003/Policy.lean
for module in "${modules[@]}"; do
  lean --root=. -o "PerpUpG0003/Wrapper/$module.olean" "PerpUpG0003/Wrapper/$module.lean"
done
compile() { # <module> <entrypoint> <file>
  "$lean_svm/.lake/build/bin/lean-svm" build "$1" "$2" -o "$3.so" --certify 2>&1 | tee "$3.log"
  grep -q 'refinement   : CERTIFIED' "$3.log"
  cp "$3.so" "$3.log" "$out/"
}
compile PerpUpG0003.Wrapper.Program PerpUpG0003.Wrapper.entrypoint perpup_wrapper
if [[ "$profile" == draft ]]; then
  mkdir -p PerpUpG0003/WrapperTest
  cp "$here"/testing/PerpUpG0003/WrapperTest/Idle.lean PerpUpG0003/WrapperTest/
  lean --root=. -o PerpUpG0003/WrapperTest/Idle.olean PerpUpG0003/WrapperTest/Idle.lean
  compile PerpUpG0003.WrapperTest.Idle PerpUpG0003.WrapperTest.Idle.entrypoint test_idle
  cp "$here"/testing/PerpUpG0003/WrapperTest/LpArithmetic.lean PerpUpG0003/WrapperTest/
  lean --root=. -o PerpUpG0003/WrapperTest/LpArithmetic.olean PerpUpG0003/WrapperTest/LpArithmetic.lean
  compile PerpUpG0003.WrapperTest.LpArithmetic PerpUpG0003.WrapperTest.LpArithmetic.entrypoint test_lp_arithmetic
  node "$here/testing/generate.mjs" "$out/graduation_ids.rs"
  for fault in $(node "$here/testing/faults.mjs"); do
    folder="$out/fault-$fault"
    mkdir -p "$folder/PerpUpG0003/Wrapper"
    cp PerpUpG0003/Policy.{lean,olean} "$folder/PerpUpG0003/"
    cp PerpUpG0003/Wrapper/*.lean "$folder/PerpUpG0003/Wrapper/"
    node "$here/testing/faults.mjs" "$fault" "$folder/PerpUpG0003/Wrapper"
    (
      cd "$folder"
      export LEAN_PATH="$lean_svm/.lake/build/lib/lean:$folder"
      for module in "${modules[@]}"; do
        lean --root=. -o "PerpUpG0003/Wrapper/$module.olean" "PerpUpG0003/Wrapper/$module.lean"
      done
      "$lean_svm/.lake/build/bin/lean-svm" build PerpUpG0003.Wrapper.Program PerpUpG0003.Wrapper.entrypoint -o "$out/fault_$fault.so" > build.log 2>&1
    )
  done
fi
printf '%s\n' "$profile" > "$out/profile"
(cd "$out" && shasum -a 256 -- *.so | tee programs.sha256)
