#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Records the executable-recorded fixtures of the curve-first-1 suite from the existing LiteSVM tests (Launch, FEED,
# fee splitter), or lists every transaction of a test (--index) so that scenarios.json can name transactions.
#
# It prepares the same precompile-enabled copy of upstream's svm-runner that sources/feed/test.sh prepares, patches
# the copy so that every transaction goes through the recorder of conformance/runner and keypairs are deterministic
# (patch-harness.mjs), builds it, and runs `conformance-runner record` with driver.sh. Nothing in the generation
# directory or in the upstream checkout is modified.
#
# Needs: a completed build.sh --profile draft (build-receipt.json, elf/, candidate/, percolator-lean/svm-runner),
# percolator-lean/build/noop.so, rustup with the pinned nightly, node.
# Usage: record.sh [--work-dir DIR] [--out DIR] [--index]
#   --work-dir  build directory of the draft build (default protocol/.build/generations/curve-first-1)
#   --out       fixture directory (default conformance/fixtures/curve-first-1); with --index, the index directory
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
repo="$(cd -- "$here/../../.." && pwd)"
protocol="$repo/protocol"
generation="$protocol/generations/curve-first-1"
work="${CURVE_FIRST_WORK_DIR:-$protocol/.build/generations/curve-first-1}"
out="$repo/conformance/fixtures/curve-first-1"
index=0
while [[ $# -gt 0 ]]; do
  case "$1" in
    --work-dir) work="$(cd -- "$2" && pwd)"; shift 2 ;;
    --out) out="$2"; shift 2 ;;
    --index) index=1; shift ;;
    *) printf 'unknown argument %s\n' "$1" >&2; exit 2 ;;
  esac
done
receipt="$work/build-receipt.json"
checkout="$work/percolator-lean"
[[ -f "$receipt" && -d "$checkout/svm-runner/src" && -f "$checkout/build/noop.so" && -d "$work/candidate" ]] || {
  printf 'Run protocol/generations/curve-first-1/build.sh --profile draft first (missing receipt, checkout, noop.so or candidate)\n' >&2; exit 1; }
export RUSTUP_TOOLCHAIN
RUSTUP_TOOLCHAIN="$(sed -n 's/^channel = "\(.*\)"$/\1/p' "$protocol/generations/rust-toolchain.toml")"
receipt_field() { node -e '
  const r = JSON.parse(require("fs").readFileSync(process.argv[1], "utf8"));
  const v = process.argv[2].split(".").reduce((o, k) => o?.[k], r);
  if (v === undefined || v === null || v === "") process.exit(1);
  process.stdout.write(String(v));' "$receipt" "$1"; }
[[ "$(receipt_field identityProfile)" == draft ]] || { printf 'The receipt is not a draft build\n' >&2; exit 1; }

rec="$work/conformance-record"
rm -rf "$rec/runner"
mkdir -p "$rec/build" "$rec/runner" "$rec/out"
hashes="$rec/launch-elf-hashes.rs"
: > "$hashes"
for entry in core:percolator.so oracleAdapter:oracle_adapter.so vault:percolator_vault.so matcher:oracle_amm_matcher.so \
    launch:perpup_launch.so feeSplitter:perpup_fee_splitter.so feed:perpup_feed.so; do
  role="${entry%%:*}"; file="${entry#*:}"
  expected="$(receipt_field "programs.$role.sha256")"
  actual="$(shasum -a 256 "$work/elf/$file" | cut -d' ' -f1)"
  [[ "$actual" == "$expected" ]] || { printf '%s differs from the receipt (%s, recorded %s)\n' "$file" "$actual" "$expected" >&2; exit 1; }
  cp "$work/elf/$file" "$rec/build/$file"
  printf '#[allow(dead_code)] const RECEIPT_SHA256_%s: &str = "%s";\n' "$(printf '%s' "$role" | tr '[:lower:]' '[:upper:]')" "$expected" >> "$hashes"
done
cp "$checkout/build/noop.so" "$rec/build/noop.so"

src="$rec/runner/src"
cp -R "$checkout/svm-runner/src" "$src"
sed 's/^litesvm = "0.18.2"$/litesvm = { version = "0.18.2", features = ["precompiles"] }/' "$checkout/svm-runner/Cargo.toml" > "$rec/runner/Cargo.toml"
grep -q 'features = \["precompiles"\]' "$rec/runner/Cargo.toml" || { printf 'upstream svm-runner Cargo.toml changed: litesvm line not found\n' >&2; exit 1; }
cp "$generation/sources/feed/runner/Cargo.lock" "$rec/runner/Cargo.lock"
cp "$work/candidate/perpup_feed_terms.rs" "$work/candidate/perpup_launch_terms.rs" "$src/"
cp "$hashes" "$src/perpup_launch_elf_hashes.rs"
cp "$generation/sources/feed/feed_tests.rs" "$src/perpup_feed_tests.rs"
cp "$generation/rehearsal/launch/launch_tests.rs" "$src/perpup_launch_tests.rs"
cp "$generation/rehearsal/launch/audit_repro_tests.rs" "$src/perpup_audit_repro_tests.rs"
cp "$generation/sources/fee-splitter/fee_splitter_tests.rs" "$src/perpup_fee_splitter_tests.rs"
cp "$here/conformance_hook.rs" "$src/conformance_hook.rs"
for m in perpup_feed_tests perpup_launch_tests perpup_fee_splitter_tests; do
  printf '\n#[cfg(test)]\n#[path = "%s.rs"]\nmod %s;\n' "$m" "$m" >> "$src/boring_tests.rs"
done
node "$here/patch-harness.mjs" "$src" "$rec/runner/Cargo.toml" "$repo/conformance/runner"

PERPUP_FEE_SPLITTER_TREASURY_OWNER="$(receipt_field programs.feeSplitter.treasuryOwner)"
PERPUP_FEE_SPLITTER_VAULT_PROGRAM="$(receipt_field programs.feeSplitter.vaultProgram)"
export PERPUP_FEE_SPLITTER_TREASURY_OWNER PERPUP_FEE_SPLITTER_VAULT_PROGRAM

cargo build --release --locked --manifest-path "$repo/conformance/runner/Cargo.toml" --bin conformance-runner
runner_bin="$repo/conformance/runner/target/release/conformance-runner"
[[ -n "${CARGO_TARGET_DIR:-}" ]] && runner_bin="$CARGO_TARGET_DIR/release/conformance-runner"
test_bin="$(cargo test --release --no-run --message-format=json --manifest-path "$rec/runner/Cargo.toml" 2> "$rec/cargo.log" \
  | node -e '
    let out = "";
    process.stdin.on("data", d => out += d).on("end", () => {
      const exes = out.split("\n").filter(Boolean).map(l => { try { return JSON.parse(l); } catch { return null; } })
        .filter(m => m && m.executable && m.profile && m.profile.test).map(m => m.executable);
      if (exes.length !== 1) { console.error("expected one test binary, found " + exes.length); process.exit(1); }
      process.stdout.write(exes[0]);
    });')"
printf 'instrumented test binary: %s\n' "$test_bin"

suite="$repo/conformance/fixtures/curve-first-1/suite.json"
if [[ "$index" == 1 ]]; then
  "$test_bin" --list 2>/dev/null | sed -n 's/: test$//p' | grep -E 'perpup_(feed|launch|fee_splitter|audit_repro)_tests::' | sed 's/.*:://' | sort > "$rec/scenarios.txt"
  "$runner_bin" record --index --selection "$here/scenarios.json" --scenarios "$rec/scenarios.txt" --out "$out" \
    --elf-dir "$work/elf" --roles "$suite" -- "$here/driver.sh" "$test_bin" '{scenario}'
else
  "$runner_bin" record --selection "$here/scenarios.json" --out "$out" --elf-dir "$work/elf" --roles "$suite" \
    -- "$here/driver.sh" "$test_bin" '{scenario}'
fi
