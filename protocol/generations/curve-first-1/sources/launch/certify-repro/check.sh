#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Certifies both entrypoints of RentSysvar.lean with the pinned lean-svm and checks that the sysGetRent one is
# refused and the sysGetClock one is accepted. Needs a completed ../../../build.sh run and lean 4.36.0 on PATH.
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
protocol="$(cd -- "$here/../../../../.." && pwd)"
work="$protocol/.build/generations/curve-first-1"
build="$work/percolator-lean/.lake/packages/lean-svm/.lake/build"
[[ -x "$build/bin/lean-svm" ]] || { printf 'Run protocol/generations/curve-first-1/build.sh first\n' >&2; exit 1; }
stage="$work/certify-repro"
rm -rf "$stage"
mkdir -p "$stage/PerpUpScaffold"
cp "$here/RentSysvar.lean" "$stage/PerpUpScaffold/RentSysvar.lean"
(cd "$stage" && LEAN_PATH="$build/lib/lean:$stage" lean --root=. -o PerpUpScaffold/RentSysvar.olean PerpUpScaffold/RentSysvar.lean)
certify() {
  (cd "$stage" && LEAN_PATH="$build/lib/lean:$stage" "$build/bin/lean-svm" build PerpUpScaffold.RentSysvar \
    "PerpUpScaffold.RentSysvar.$1" -o "$stage/$1.so" --certify) > "$stage/$1.log" 2>&1
}
if certify rentEntrypoint; then printf 'UNEXPECTED: sysGetRent certified\n'; exit 1; fi
grep -q 'replayed lowering certificate rejected' "$stage/rentEntrypoint.log" || { head -5 "$stage/rentEntrypoint.log" >&2; exit 1; }
printf 'sysGetRent refused: replayed lowering certificate rejected\n'
certify clockEntrypoint || { head -5 "$stage/clockEntrypoint.log" >&2; exit 1; }
printf 'sysGetClock certified\n'
