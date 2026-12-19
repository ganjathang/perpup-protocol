#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Compiles MigrationStandIn.lean with the pinned lean-svm compiler that ../../build.sh resolved.
# Usage: build-standin.sh <output.so>   (lean 4.36.0 on PATH)
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
protocol="$(cd -- "$here/../../../.." && pwd)"
work="$protocol/.build/generations/curve-first-1"
lean_svm="$work/percolator-lean/.lake/packages/lean-svm"
compiler="$lean_svm/.lake/build/bin/lean-svm"
compiler_lib="$lean_svm/.lake/build/lib/lean"
output="${1:?usage: build-standin.sh <output.so>}"
[[ -x "$compiler" ]] || { printf 'Run protocol/generations/curve-first-1/build.sh first (no compiler at %s)\n' "$compiler" >&2; exit 1; }

stage="$work/standin"
rm -rf "$stage"
mkdir -p "$stage/PerpUpScaffold"
cp "$here/MigrationStandIn.lean" "$stage/PerpUpScaffold/MigrationStandIn.lean"
(cd "$stage" && LEAN_PATH="$compiler_lib:$stage" lean --root=. -o PerpUpScaffold/MigrationStandIn.olean PerpUpScaffold/MigrationStandIn.lean)
(cd "$stage" && LEAN_PATH="$compiler_lib:$stage" "$compiler" build PerpUpScaffold.MigrationStandIn \
  PerpUpScaffold.MigrationStandIn.entrypoint -o "$output") > "$stage/build.log" 2>&1 || {
  printf 'Stand-in compile failed:\n' >&2
  head -20 "$stage/build.log" >&2
  exit 1
}
