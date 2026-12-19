#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Runs only the fee-splitter LiteSVM tests (fee_splitter_tests.rs) in upstream's harness, after ../../build.sh.
# build.sh --test runs the same tests together with upstream's suite; this is the short path.
# The ELFs and the splitter's compiled treasury owner and Vault program come from build-receipt.json: every ELF's
# SHA-256 is checked against the receipt before it is loaded, so the tests run against exactly what build.sh built.
# Needs: a completed ../../build.sh run, lean 4.36.0 on PATH (for noop.so), rustup with the pinned toolchain.
# boring_tests.rs is copied before the test module is appended and restored from that copy on exit, so any
# earlier state of the harness file (edited or not) is preserved byte for byte.
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
generation="$(cd -- "$here/../.." && pwd)"
protocol="$(cd -- "$generation/../.." && pwd)"
work="$protocol/.build/generations/curve-first-1"
checkout="$work/percolator-lean"
compiler="$checkout/.lake/packages/lean-svm/.lake/build/bin/lean-svm"
compiler_lib="$checkout/.lake/packages/lean-svm/.lake/build/lib/lean"
receipt="$work/build-receipt.json"
[[ -f "$receipt" && -f "$work/elf/perpup_fee_splitter.so" && -x "$compiler" ]] || {
  printf 'Run protocol/generations/curve-first-1/build.sh first\n' >&2
  exit 1
}
rust_toolchain="$(sed -n 's/^channel = "\(.*\)"$/\1/p' "$protocol/generations/rust-toolchain.toml")"
export RUSTUP_TOOLCHAIN="$rust_toolchain"
receipt_field() { node -e '
  const r = JSON.parse(require("fs").readFileSync(process.argv[1], "utf8"));
  const v = process.argv[2].split(".").reduce((o, k) => o?.[k], r);
  if (v === undefined || v === null || v === "") process.exit(1);
  process.stdout.write(String(v));' "$receipt" "$1"; }
PERPUP_FEE_SPLITTER_TREASURY_OWNER="$(receipt_field programs.feeSplitter.treasuryOwner)"
PERPUP_FEE_SPLITTER_VAULT_PROGRAM="$(receipt_field programs.feeSplitter.vaultProgram)"
export PERPUP_FEE_SPLITTER_TREASURY_OWNER PERPUP_FEE_SPLITTER_VAULT_PROGRAM

mkdir -p "$checkout/build"
for entry in core:percolator.so oracleAdapter:oracle_adapter.so vault:percolator_vault.so matcher:oracle_amm_matcher.so \
    feeSplitter:perpup_fee_splitter.so; do
  role="${entry%%:*}"; file="${entry#*:}"
  expected="$(receipt_field "programs.$role.sha256")"
  actual="$(shasum -a 256 "$work/elf/$file" | cut -d' ' -f1)"
  [[ "$actual" == "$expected" ]] || { printf '%s differs from the receipt (%s, recorded %s)\n' "$file" "$actual" "$expected" >&2; exit 1; }
  cp "$work/elf/$file" "$checkout/build/$file"
done
printf 'ELFs match the receipt (feeSplitter %s, treasuryOwner %s, vaultProgram %s)\n' \
  "$(receipt_field programs.feeSplitter.sha256)" "$PERPUP_FEE_SPLITTER_TREASURY_OWNER" "$PERPUP_FEE_SPLITTER_VAULT_PROGRAM"
if [[ ! -f "$checkout/build/noop.so" ]]; then
  (cd "$checkout" && lake build Examples.Noop)
  LEAN_PATH="$checkout/.lake/build/lib/lean:$compiler_lib" \
    "$compiler" build Examples.Noop Examples.Noop.entrypoint -o "$checkout/build/noop.so" --certify > "$checkout/build/noop.certify.log" 2>&1
fi

harness="$checkout/svm-runner/src/boring_tests.rs"
backup="$(mktemp "$work/boring_tests.rs.XXXXXX")"
cp "$harness" "$backup"
restore_harness() {
  rm -f "$checkout/svm-runner/src/perpup_fee_splitter_tests.rs"
  cp "$backup" "$harness" && rm -f "$backup"
}
trap restore_harness EXIT
cp "$here/fee_splitter_tests.rs" "$checkout/svm-runner/src/perpup_fee_splitter_tests.rs"
printf '\n#[cfg(test)]\n#[path = "perpup_fee_splitter_tests.rs"]\nmod perpup_fee_splitter_tests;\n' >> "$harness"
cargo test --manifest-path "$checkout/svm-runner/Cargo.toml" --release --locked perpup_fee_splitter -- --nocapture --test-threads 1 \
  | tee "$work/fee-splitter-test.log"
node "$here/observations.mjs" < "$work/fee-splitter-test.log" > "$work/fee-splitter-crank.jsonl"
printf 'Fee splitter observations: %s\n' "$work/fee-splitter-crank.jsonl"
