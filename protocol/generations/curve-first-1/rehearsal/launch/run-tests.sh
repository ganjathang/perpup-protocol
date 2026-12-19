#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Runs the Launch LiteSVM tests (launch_tests.rs) against exactly the ELFs that ../../build.sh recorded in
# build-receipt.json: the four upstream programs, the Launch, the fee splitter and FEED, all built from the draft
# identity set. Nothing is rebuilt; every ELF's SHA-256 is checked against the receipt (by
# ../../sources/feed/test.sh) and again inside the tests. The Launch's price evidence is written through FEED,
# whose observations the Ed25519 precompile authenticates; upstream's svm-runner does not load precompiles, so
# the tests run in the precompile-enabled copy of svm-runner that ../../sources/feed/test.sh prepares. Upstream's
# checkout is not modified.
# Usage: run-tests.sh [cargo test filter, default launch_]   (after build.sh --profile draft; lean 4.36.0 on PATH)
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
generation="$(cd -- "$here/../.." && pwd)"
protocol="$(cd -- "$generation/../.." && pwd)"
work="$protocol/.build/generations/curve-first-1"
filter="${1:-launch_}"
[[ -f "$work/build-receipt.json" ]] || { printf 'Run protocol/generations/curve-first-1/build.sh first\n' >&2; exit 1; }

# A release build must stop before it fetches or builds anything when an identity is a placeholder. The check uses
# an explicit invalid fixture (this manifest with programs.core.id set to a placeholder) rather than the current
# manifest, so it keeps working once a legitimate release configuration exists, and it asserts that reason.
# It runs in a scratch work directory so the draft candidate stays intact.
release_scratch="$(mktemp -d "$work/release-check.XXXXXX")"
node -e '
  const fs = require("fs");
  const m = JSON.parse(fs.readFileSync(process.argv[1], "utf8"));
  m.programs.core.id = "PLACEHOLDER: explicit invalid release fixture (run-tests.sh)";
  fs.writeFileSync(process.argv[2], JSON.stringify(m, null, 2));' "$generation/generation.json" "$release_scratch/generation.json"
if CURVE_FIRST_WORK_DIR="$release_scratch" CURVE_FIRST_GENERATION_JSON="$release_scratch/generation.json" \
    "$generation/build.sh" --profile release > "$release_scratch/log" 2>&1; then
  printf 'FAIL: a release build succeeded with a placeholder program ID\n' >&2; exit 1
fi
grep -q 'programs.core.id: is a placeholder\|programs.core.id is a placeholder' "$release_scratch/log" || {
  printf 'FAIL: release build failed for another reason:\n' >&2; head -5 "$release_scratch/log" >&2; exit 1; }
[[ ! -d "$release_scratch/percolator-lean" ]] || { printf 'FAIL: the refused release build fetched upstream\n' >&2; exit 1; }
rm -rf "$release_scratch"
printf 'release build refused (explicit fixture: placeholder programs.core.id)\n'

exec "$generation/sources/feed/test.sh" "$filter"
