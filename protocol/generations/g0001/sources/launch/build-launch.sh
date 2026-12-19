#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
node "$here/../../../../../tools/spec/g1-pins.mjs"
input="${1:?Usage: build-launch.sh BUILD_INPUT.json OUTPUT.so}"
output="${2:?Usage: build-launch.sh BUILD_INPUT.json OUTPUT.so}"
svm="${LEAN_SVM_DIR:?Set LEAN_SVM_DIR to the built lean-svm source checkout}"
expected="$(node -p 'require(process.argv[1]).upstream.leanSvm' "$here/../../spec/terms.json")"
[[ "$(git -C "$svm" rev-parse HEAD)" == "$expected" ]] || {
  echo "lean-svm checkout does not match $expected" >&2
  exit 1
}
git -C "$svm" diff --quiet HEAD || { echo 'lean-svm checkout has modified tracked files' >&2; exit 1; }
lean --version | grep -q 'version 4.36.0,' || { echo 'Lean 4.36.0 required' >&2; exit 1; }
svm="$(cd -- "$svm" && pwd)"
mkdir -p "$(dirname -- "$output")"
output="$(cd -- "$(dirname -- "$output")" && pwd)/$(basename -- "$output")"
stage="$(mktemp -d)"
trap 'rm -rf -- "$stage"' EXIT
modules=PerpUpGen1/Launch
mkdir -p "$stage/$modules"
node "$here/generate.mjs" "$stage/$modules" "$input"
cp "$here/"{PoolMath,PoolMathProofs,PoolMathTest,RewardAuthorityTest,AssertPosition,Pre,Graduate,GraduateTest,Launch}.lean "$stage/$modules/"
cd "$stage"
export LEAN_PATH="$svm/.lake/build/lib/lean:$stage"
for module in Terms Accounts PoolMath AssertPosition Pre Graduate Launch; do
  lean --root=. -o "$modules/$module.olean" "$modules/$module.lean"
done
lean "$modules/PoolMathProofs.lean"
lean --run "$modules/PoolMathTest.lean"
lean --run "$modules/RewardAuthorityTest.lean"
lean --run "$modules/GraduateTest.lean"
"$svm/.lake/build/bin/lean-svm" build PerpUpGen1.Launch.Launch PerpUpGen1.Launch.entrypoint \
  -o launch.so --certify | tee launch-build.log
grep -q 'refinement   : CERTIFIED' launch-build.log
mv -- launch.so "$output"
