#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Runs a frozen conformance suite against program executables in LiteSVM: builds the runner with the pinned
# toolchain, then replays every fixture twice and requires the executables to be the ones the fixtures were recorded
# with. Exit status is non-zero if any fixture fails or the suite is empty.
# Usage: conformance/run.sh [--suite NAME] [--elf-dir DIR] [--report FILE] [runner arguments...]
#   --suite    suite below conformance/fixtures (default curve-first-1)
#   --elf-dir  directory with the executables (default protocol/.build/generations/curve-first-1/elf, the output of
#              build.sh --profile draft; the curve-first-1 suite is bound to the draft identity set)
# A candidate implementation is checked by pointing --elf-dir at its executables and, because their hashes differ by
# design, without --require-reference-hashes: use the runner directly (conformance/README.md, "Qualify another
# implementation").
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
repo="$(cd -- "$here/.." && pwd)"
suite=curve-first-1
elf_dir="$repo/protocol/.build/generations/curve-first-1/elf"
report="$repo/protocol/.build/conformance-report.json"
while [[ $# -gt 0 ]]; do
  case "$1" in
    --suite)
      [[ $# -ge 2 ]] || { printf '%s\n' '--suite needs a suite name' >&2; exit 2; }
      suite="$2"
      shift 2 ;;
    --suite=*) suite="${1#--suite=}"; shift ;;
    --elf-dir) elf_dir="$2"; shift 2 ;;
    --report) report="$2"; shift 2 ;;
    *) break ;;
  esac
done
if [[ ! "$suite" =~ ^[a-zA-Z0-9][a-zA-Z0-9_-]*$ ]]; then
  printf '%s\n' '--suite expects a name under conformance/fixtures, without a path' >&2
  exit 2
fi
if [[ "$suite" == upstream-core ]]; then
  printf '%s\n' 'upstream-core has no reference executable hashes. This wrapper forces --require-reference-hashes. Use the direct runner command in conformance/README.md.' >&2
  exit 2
fi
[[ -d "$elf_dir" ]] || { printf 'No executables in %s; run protocol/generations/curve-first-1/build.sh --profile draft first\n' "$elf_dir" >&2; exit 1; }
export RUSTUP_TOOLCHAIN
RUSTUP_TOOLCHAIN="$(sed -n 's/^channel = "\(.*\)"$/\1/p' "$here/runner/rust-toolchain.toml")"
cargo build --release --locked --manifest-path "$here/runner/Cargo.toml"
runner="$here/runner/target/release/conformance-runner"
[[ -n "${CARGO_TARGET_DIR:-}" ]] && runner="$CARGO_TARGET_DIR/release/conformance-runner"
mkdir -p "$(dirname "$report")"
exec "$runner" run "$here/fixtures/$suite" --elf-dir "$elf_dir" --repeat 2 --require-reference-hashes --report "$report" "$@"
