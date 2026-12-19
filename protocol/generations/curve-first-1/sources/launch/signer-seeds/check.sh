#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Compiles SignerSeeds.lean with the pinned lean-svm compiler and checks that the frame-safety check
# rejects the released helper shape and accepts the upstream shape.
# Needs: a completed ../../build.sh run (it provides the pinned compiler) and lean 4.36.0 on PATH.
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
protocol="$(cd -- "$here/../../../../.." && pwd)"
work="$protocol/.build/generations/curve-first-1"
lean_svm="$work/percolator-lean/.lake/packages/lean-svm"
compiler="$lean_svm/.lake/build/bin/lean-svm"
compiler_lib="$lean_svm/.lake/build/lib/lean"
[[ -x "$compiler" ]] || { printf 'Run protocol/generations/curve-first-1/build.sh first (no compiler at %s)\n' "$compiler" >&2; exit 1; }

stage="$work/signer-seeds"
rm -rf "$stage"
mkdir -p "$stage/PerpUpScaffold"
cp "$here/SignerSeeds.lean" "$stage/PerpUpScaffold/SignerSeeds.lean"
(cd "$stage" && LEAN_PATH="$compiler_lib:$stage" lean --root=. -o PerpUpScaffold/SignerSeeds.olean PerpUpScaffold/SignerSeeds.lean)

build() {
  (cd "$stage" && LEAN_PATH="$compiler_lib:$stage" "$compiler" build PerpUpScaffold.SignerSeeds "PerpUpScaffold.SignerSeeds.$1" -o "$stage/$1.so")
}

if build rejectedEntrypoint > "$stage/rejected.log" 2>&1; then
  printf 'FAIL: the released helper shape compiled; the frame-safety check did not reject it\n' >&2
  exit 1
fi
grep -q 'signer seeds at an offset the compiler cannot pin down' "$stage/rejected.log" || {
  printf 'FAIL: rejected for another reason:\n' >&2
  head -20 "$stage/rejected.log" >&2
  exit 1
}
printf 'released shape rejected: %s\n' "$(grep -o 'signer seeds at an offset the compiler cannot pin down' "$stage/rejected.log" | head -1)"

build acceptedEntrypoint > "$stage/accepted.log" 2>&1 || { printf 'FAIL: upstream shape did not compile:\n' >&2; head -20 "$stage/accepted.log" >&2; exit 1; }
printf 'upstream shape compiled: %s bytes, sha256 %s\n' "$(wc -c < "$stage/acceptedEntrypoint.so" | tr -d ' ')" "$(shasum -a 256 "$stage/acceptedEntrypoint.so" | cut -d' ' -f1)"
