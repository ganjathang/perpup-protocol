#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Compiles the curve-first Launch with the pinned lean-svm compiler that ../../build.sh resolved, with lean-svm's
# strict lowering certification (`--certify`, as upstream builds its programs).
# Usage: build-launch.sh <profile: draft|release> <output.so> [--set terms.path=value ...]   (lean 4.36.0 on PATH)
# The constants (rule values and identities) are generated into the stage directory by gen-terms.mjs; the
# draft profile binds labelled fixture addresses and must never be deployed. --set builds a draft variant
# with one term overridden (gen-terms.mjs refuses it for the release profile).
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
protocol="$(cd -- "$here/../../../.." && pwd)"
work="$protocol/.build/generations/curve-first-1"
lean_svm="$work/percolator-lean/.lake/packages/lean-svm"
compiler="$lean_svm/.lake/build/bin/lean-svm"
compiler_lib="$lean_svm/.lake/build/lib/lean"
profile="${1:?usage: build-launch.sh <draft|release> <output.so> [--set terms.path=value ...]}"
output="${2:?usage: build-launch.sh <draft|release> <output.so> [--set terms.path=value ...]}"
shift 2
mkdir -p "$(dirname -- "$output")"
output="$(cd -- "$(dirname -- "$output")" && pwd)/$(basename -- "$output")"
[[ -x "$compiler" ]] || { printf 'Run protocol/generations/curve-first-1/build.sh first (no compiler at %s)\n' "$compiler" >&2; exit 1; }

variant=""
[[ $# -gt 0 ]] && variant="-variant"
stage="$work/launch-$profile$variant"
rm -rf "$stage"
mkdir -p "$stage/PerpUpCurveFirst"
node "$here/gen-terms.mjs" --profile "$profile" "$@" "$stage"
cp "$here/Launch.lean" "$stage/PerpUpCurveFirst/Launch.lean"
for module in LaunchTerms Launch; do
  (cd "$stage" && LEAN_PATH="$compiler_lib:$stage" lean --root=. -o "PerpUpCurveFirst/$module.olean" \
    "PerpUpCurveFirst/$module.lean") > "$stage/$module.lean.log" 2>&1 || {
    printf 'Lean elaboration failed for %s:\n' "$module" >&2
    head -60 "$stage/$module.lean.log" >&2
    exit 1
  }
done
(cd "$stage" && LEAN_PATH="$compiler_lib:$stage" "$compiler" build PerpUpCurveFirst.Launch \
  PerpUpCurveFirst.Launch.entrypoint -o "$output" --certify) > "$stage/build.log" 2>&1 || {
  printf 'Launch compile or certification failed:\n' >&2
  head -40 "$stage/build.log" >&2
  exit 1
}
grep -q 'refinement   : CERTIFIED' "$stage/build.log" || { printf 'Launch certification not reported\n' >&2; exit 1; }
printf 'launch (%s profile%s, certified)\n' "$profile" "${*:+, $*}"
