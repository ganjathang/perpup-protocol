#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Usage: build-feed.sh <pinned percolator-lean checkout> <output dir> draft|release [release-input.json]
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
node "$here/../../../../../tools/spec/g1-pins.mjs"
checkout="$(cd -- "${1:?pinned percolator-lean checkout required}" && pwd)"
out="${2:?output directory required}"
profile="${3:?draft or release profile required}"
lean_svm="$checkout/.lake/packages/lean-svm"
compiler="$lean_svm/.lake/build/bin/lean-svm"
terms="$here/../../spec/terms.json"
pin() { node -p 'require(process.argv[1]).upstream[process.argv[2]]' "$terms" "$1"; }
[[ "$(git -C "$checkout" rev-parse HEAD)" == "$(pin percolatorLean)" ]]
[[ "$(git -C "$lean_svm" rev-parse HEAD)" == "$(pin leanSvm)" ]]
git -C "$checkout" diff --quiet HEAD
git -C "$lean_svm" diff --quiet HEAD
for repo in "$checkout" "$lean_svm"; do
  extra="$(git -C "$repo" ls-files --others --exclude-standard -- '*.lean')"
  [[ -z "$extra" ]] || { echo "Untracked upstream Lean source" >&2; exit 1; }
done
[[ -x "$compiler" ]] || { printf 'Build the pinned upstream and lean-svm first\n' >&2; exit 1; }
lean --version | grep -q 'commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9,'
stage="$(mktemp -d)"
trap 'rm -rf "$stage"' EXIT
node "$here/feed-constants.mjs" "$profile" "$stage" "${@:4}"
cp "$here/Feed.lean" "$here/FeedProofs.lean" "$stage/PerpUpG0001/"
export LEAN_PATH="$checkout/.lake/build/lib/lean:$lean_svm/.lake/build/lib/lean:$stage"
(
  cd "$stage"
  for module in FeedConfig Feed; do
    lean --root=. -o "PerpUpG0001/$module.olean" "PerpUpG0001/$module.lean"
  done
  if ! lean --root=. PerpUpG0001/FeedProofs.lean > FeedProofs.log 2>&1; then
    cat FeedProofs.log >&2
    exit 1
  fi
  proofs="$(grep -c '^#print axioms' PerpUpG0001/FeedProofs.lean)"
  # Fail on wrapped, malformed or unrecognised axiom reports.
  allowed='(propext|Classical[.]choice|Quot[.]sound)'
  report="^'[^']+' (does not depend on any axioms|depends on axioms: \[$allowed(, $allowed)*\])$"
  if [[ "$(grep -Ec "$report" FeedProofs.log)" != "$proofs" ]] ||
      grep -Eq "declaration uses 'sorry'|sorryAx" FeedProofs.log; then
    cat FeedProofs.log >&2
    exit 1
  fi
  "$compiler" build PerpUpG0001.Feed PerpUpG0001.Feed.entrypoint -o perpup_feed.so --certify 2>&1 | tee build.log
  grep -q 'refinement   : CERTIFIED' build.log
)
mkdir -p "$out"
cp "$stage/perpup_feed.so" "$stage/perpup_feed_terms.rs" "$stage/build.log" "$stage/FeedProofs.log" "$out/"
printf '%s\n' "$profile" > "$out/profile"
(cd "$out" && shasum -a 256 perpup_feed.so > perpup_feed.sha256)
