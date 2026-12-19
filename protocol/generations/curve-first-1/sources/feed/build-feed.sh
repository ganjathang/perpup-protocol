#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Compiles FEED with the pinned lean-svm compiler that ../../build.sh resolved, with strict lowering
# certification (`--certify`); there is no uncertified path.
# Usage: build-feed.sh <profile: draft|release> <output.so>   (lean 4.36.0 on PATH)
# The constants come from the one identity source, ../launch/gen-terms.mjs, in the same profile as the Launch and
# the fee splitter: draft binds the labelled fixture publisher (public secret, never deployable); release binds
# generation.json terms.feed.publishers and is refused for a placeholder or the fixture key.
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
protocol="$(cd -- "$here/../../../.." && pwd)"
work="$protocol/.build/generations/curve-first-1"
checkout="$work/percolator-lean"
lean_svm="$checkout/.lake/packages/lean-svm"
compiler="$lean_svm/.lake/build/bin/lean-svm"
compiler_lib="$lean_svm/.lake/build/lib/lean"
profile="${1:?usage: build-feed.sh <draft|release> <output.so>}"
output="${2:?usage: build-feed.sh <draft|release> <output.so>}"
mkdir -p "$(dirname -- "$output")"
output="$(cd -- "$(dirname -- "$output")" && pwd)/$(basename -- "$output")"
[[ -x "$compiler" ]] || { printf 'Run protocol/generations/curve-first-1/build.sh first (no compiler at %s)\n' "$compiler" >&2; exit 1; }

stage="$work/feed-$profile"
rm -rf "$stage"
mkdir -p "$stage/PerpUpCurveFirst"
node "$here/../launch/gen-terms.mjs" --profile "$profile" "$stage"
cp "$here/Feed.lean" "$stage/PerpUpCurveFirst/Feed.lean"
lean_path="$checkout/.lake/build/lib/lean:$compiler_lib:$stage"
for module in FeedConfig Feed; do
  (cd "$stage" && LEAN_PATH="$lean_path" lean --root=. -o "PerpUpCurveFirst/$module.olean" \
    "PerpUpCurveFirst/$module.lean") > "$stage/$module.lean.log" 2>&1 || {
    printf 'Lean elaboration failed for %s:\n' "$module" >&2
    head -60 "$stage/$module.lean.log" >&2
    exit 1
  }
done
# Proofs about the source definitions (FeedProofs.lean); only Lean's three standard axioms are accepted.
cp "$here/FeedProofs.lean" "$stage/PerpUpCurveFirst/FeedProofs.lean"
(cd "$stage" && LEAN_PATH="$lean_path" lean --root=. PerpUpCurveFirst/FeedProofs.lean) > "$stage/FeedProofs.log" 2>&1 || {
  printf 'FEED proofs failed:\n' >&2; head -40 "$stage/FeedProofs.log" >&2; exit 1
}
bad_axioms="$(grep -o 'depends on axioms: \[[^]]*\]' "$stage/FeedProofs.log" | sed 's/.*\[//; s/\]//' | tr ',' '\n' \
  | tr -d ' ' | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)"
if [[ -n "$bad_axioms" ]] || grep -q "declaration uses 'sorry'" "$stage/FeedProofs.log"; then
  printf 'FEED proofs failed the axiom audit; log: %s\n' "$stage/FeedProofs.log" >&2; exit 1
fi
proofs="$(grep -c '^#print axioms' "$here/FeedProofs.lean")"
[[ "$(grep -c 'axioms' "$stage/FeedProofs.log")" == "$proofs" ]] || {
  printf 'FEED proofs: not every theorem reported its axioms; log: %s\n' "$stage/FeedProofs.log" >&2; exit 1
}
(cd "$stage" && LEAN_PATH="$lean_path" "$compiler" build PerpUpCurveFirst.Feed PerpUpCurveFirst.Feed.entrypoint \
  -o "$output" --certify) > "$stage/build.log" 2>&1 || {
  printf 'FEED compile or certification failed:\n' >&2
  head -40 "$stage/build.log" >&2
  exit 1
}
grep -q 'refinement   : CERTIFIED' "$stage/build.log" || { printf 'FEED certification not reported\n' >&2; exit 1; }
printf 'feed (%s profile, certified; %s proofs checked)\n' "$profile" "$proofs"
