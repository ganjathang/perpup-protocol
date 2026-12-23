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
[[ "$out/" != "$repo/"* ]] || { echo "output directory is inside the repository" >&2; exit 1; }
[[ "$(git -C "$lean_svm" rev-parse HEAD)" == "$LEAN_SVM_PIN" ]] || { echo "lean-svm is not at the pin" >&2; exit 1; }
[[ -z "$(git -C "$lean_svm" status --porcelain)" ]] || { echo "lean-svm checkout is modified" >&2; exit 1; }
lean --version | grep -q "commit $LEAN_COMMIT," || { echo "wrong Lean toolchain" >&2; exit 1; }

stage="$(mktemp -d)"
trap 'rm -rf "$stage"' EXIT
mkdir -p "$stage/PerpUpG0003/Register"
cp "$here"/PerpUpG0003/Register/*.lean "$stage/PerpUpG0003/Register/"
node "$here/generate.mjs" "$profile" "$stage/PerpUpG0003/Register" "${@:4}"
export LEAN_PATH="$lean_svm/.lake/build/lib/lean:$stage"
cd "$stage"
for module in Layout Ids Support Governance Release Market Program; do
  lean --root=. -o "PerpUpG0003/Register/$module.olean" "PerpUpG0003/Register/$module.lean"
done
compile() { # <module> <entrypoint> <file>
  "$lean_svm/.lake/build/bin/lean-svm" build "$1" "$2" -o "$3.so" --certify 2>&1 | tee "$3.log"
  grep -q 'refinement   : CERTIFIED' "$3.log"
  cp "$3.so" "$3.log" "$out/"
}
compile PerpUpG0003.Register.Program PerpUpG0003.Register.entrypoint perpup_register
if [[ "$profile" == draft ]]; then
  tests="$stage/PerpUpG0003/RegisterTest"
  mkdir -p "$tests"
  cp "$here"/testing/PerpUpG0003/RegisterTest/*.lean "$tests/"
  node "$here/testing/generate.mjs" "$tests" "$out/register_ids.rs"
  for module in Commitments Proxy Verifier Wrapper; do
    lean --root=. -o "PerpUpG0003/RegisterTest/$module.olean" "PerpUpG0003/RegisterTest/$module.lean"
  done
  for module in Proxy Verifier Wrapper; do
    compile "PerpUpG0003.RegisterTest.$module" "PerpUpG0003.RegisterTest.$module.entrypoint" "test_$(tr '[:upper:]' '[:lower:]' <<< "$module")"
  done
fi
printf '%s\n' "$profile" > "$out/profile"
(cd "$out" && shasum -a 256 -- *.so | tee programs.sha256)
