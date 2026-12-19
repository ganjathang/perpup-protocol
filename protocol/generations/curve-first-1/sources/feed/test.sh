#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Runs the FEED LiteSVM tests (feed_tests.rs) and the Launch LiteSVM tests (../../rehearsal/launch/launch_tests.rs
# and its child module audit_repro_tests.rs, which write their price evidence through FEED) against exactly the ELFs that ../../build.sh recorded in
# build-receipt.json (draft identity profile). Nothing is rebuilt: every ELF's SHA-256 is checked against the
# receipt here, and again inside the tests.
#
# FEED is authenticated by the Ed25519 precompile, which upstream's svm-runner does not load (litesvm without its
# `precompiles` feature). The tests therefore run in a COPY of upstream's svm-runner, protocol/.build/generations/
# curve-first-1/feed-runner/, whose Cargo.toml differs from upstream only by `features = ["precompiles"]` on
# litesvm 0.18.2 and whose lock file is runner/Cargo.lock (upstream's lock plus agave-precompiles 4.3.2 and its
# dependencies). Upstream's checkout is not touched. The runner's repo_root() is the work directory, so the ELFs
# are copied to protocol/.build/generations/curve-first-1/build/.
# Needs: a completed ../../build.sh --profile draft, rustup with the pinned toolchain, node; network access the
# first time cargo fetches the added crates.
# Usage: test.sh [cargo test filter, default perpup_]
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
generation="$(cd -- "$here/../.." && pwd)"
protocol="$(cd -- "$generation/../.." && pwd)"
work="$protocol/.build/generations/curve-first-1"
checkout="$work/percolator-lean"
receipt="$work/build-receipt.json"
filter="${1:-perpup_}"
rust_toolchain="$(sed -n 's/^channel = "\(.*\)"$/\1/p' "$protocol/generations/rust-toolchain.toml")"
export RUSTUP_TOOLCHAIN="$rust_toolchain"
[[ -f "$receipt" ]] || { printf 'Run protocol/generations/curve-first-1/build.sh first\n' >&2; exit 1; }
receipt_field() { node -e '
  const r = JSON.parse(require("fs").readFileSync(process.argv[1], "utf8"));
  const v = process.argv[2].split(".").reduce((o, k) => o?.[k], r);
  if (v === undefined) process.exit(1);
  process.stdout.write(String(v));' "$receipt" "$1"; }
[[ "$(receipt_field identityProfile)" == draft ]] || { printf 'The receipt is not a draft build\n' >&2; exit 1; }

# A release FEED is refused for the placeholder publisher and for the draft fixture publisher, each for its own
# stated reason (explicit fixtures, not "any failure").
node --test "$here/feed-constants.test.mjs" > "$work/feed-constants-test.log" 2>&1 || { cat "$work/feed-constants-test.log" >&2; exit 1; }
release_fixture="$(mktemp -d "$work/feed-release-fixture.XXXXXX")"
for case in placeholder:DevnetFeedPub1isherP1aceho1der11111111111111 fixture:"$(node "$here/feed-constants.mjs" --fixture-publisher)"; do
  reason="${case%%:*}"; key="${case#*:}"
  node -e '
    const fs = require("fs");
    const m = JSON.parse(fs.readFileSync(process.argv[1], "utf8"));
    m.terms.feed.publishers = [process.argv[2]];
    delete m.terms.feed.publishersStatus;
    fs.writeFileSync(process.argv[3], JSON.stringify(m));' "$generation/generation.json" "$key" "$release_fixture/$reason.json"
  if CURVE_FIRST_GENERATION_JSON="$release_fixture/$reason.json" node "$here/feed-constants.mjs" --profile release \
      "$release_fixture/out" > "$release_fixture/$reason.log" 2>&1; then
    printf 'FAIL: a release FEED accepted the %s publisher\n' "$reason" >&2; exit 1
  fi
  expected='is a placeholder'
  [[ "$reason" == fixture ]] && expected='is the draft fixture publisher'
  grep -q "$expected" "$release_fixture/$reason.log" || {
      printf 'FAIL: release FEED with the %s publisher refused for another reason:\n' "$reason" >&2
      cat "$release_fixture/$reason.log" >&2; exit 1; }
  printf 'release FEED refused: %s publisher\n' "$reason"
done
rm -rf "$release_fixture"

build="$work/build"
mkdir -p "$build"
hashes="$work/launch-elf-hashes.rs"
: > "$hashes"
for entry in core:percolator.so oracleAdapter:oracle_adapter.so vault:percolator_vault.so matcher:oracle_amm_matcher.so \
    launch:perpup_launch.so feeSplitter:perpup_fee_splitter.so feed:perpup_feed.so; do
  role="${entry%%:*}"; file="${entry#*:}"
  expected="$(receipt_field "programs.$role.sha256")"
  actual="$(shasum -a 256 "$work/elf/$file" | cut -d' ' -f1)"
  [[ "$actual" == "$expected" ]] || { printf '%s differs from the receipt (%s, recorded %s)\n' "$file" "$actual" "$expected" >&2; exit 1; }
  cp "$work/elf/$file" "$build/$file"
  printf '#[allow(dead_code)] const RECEIPT_SHA256_%s: &str = "%s";\n' "$(printf '%s' "$role" | tr '[:lower:]' '[:upper:]')" "$expected" >> "$hashes"
done
printf 'ELFs match the receipt (launch %s, feeSplitter %s, feed %s)\n' "$(receipt_field programs.launch.sha256)" \
  "$(receipt_field programs.feeSplitter.sha256)" "$(receipt_field programs.feed.sha256)"
printf 'sizes: feed %s, launch %s bytes\n' "$(wc -c < "$build/perpup_feed.so" | tr -d ' ')" "$(wc -c < "$build/perpup_launch.so" | tr -d ' ')"

runner="$work/feed-runner"
mkdir -p "$runner"
rm -rf "$runner/src"
cp -R "$checkout/svm-runner/src" "$runner/src"
sed 's/^litesvm = "0.18.2"$/litesvm = { version = "0.18.2", features = ["precompiles"] }/' "$checkout/svm-runner/Cargo.toml" > "$runner/Cargo.toml"
grep -q 'features = \["precompiles"\]' "$runner/Cargo.toml" || { printf 'upstream svm-runner Cargo.toml changed: litesvm line not found\n' >&2; exit 1; }
cp "$here/runner/Cargo.lock" "$runner/Cargo.lock"
cp "$work/candidate/perpup_feed_terms.rs" "$work/candidate/perpup_launch_terms.rs" "$runner/src/"
cp "$hashes" "$runner/src/perpup_launch_elf_hashes.rs"
cp "$here/feed_tests.rs" "$runner/src/perpup_feed_tests.rs"
cp "$generation/rehearsal/launch/launch_tests.rs" "$runner/src/perpup_launch_tests.rs"
cp "$generation/rehearsal/launch/audit_repro_tests.rs" "$runner/src/perpup_audit_repro_tests.rs"
printf '\n#[cfg(test)]\n#[path = "perpup_feed_tests.rs"]\nmod perpup_feed_tests;\n#[cfg(test)]\n#[path = "perpup_launch_tests.rs"]\nmod perpup_launch_tests;\n' >> "$runner/src/boring_tests.rs"
rustc --version
set +e
cargo test --manifest-path "$runner/Cargo.toml" --release --locked "$filter" -- --nocapture --test-threads=1 2>&1 | tee "$work/feed-tests.log"
status="${PIPESTATUS[0]}"
set -e
grep -E '^PERPUP_(FEED|LAUNCH) ' "$work/feed-tests.log" > "$work/feed-measurements.jsonl" || true
printf 'Measurements: %s\n' "$work/feed-measurements.jsonl"
exit "$status"
