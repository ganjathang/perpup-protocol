#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Usage: LEAN_PATH=<compiled proofs and pinned libraries> replay.sh <nanoda_lib checkout> <output folder> <name> <modules> <theorems>
# Exports the theorems with everything they rest on and checks the export with two kernels: Lean's own and nanoda.
# Modules and theorems are lists separated by spaces. The export stays in <output folder>/<name>.ndjson.
set -euo pipefail

if (( $# != 5 )) || [[ -z "$3" || -z "$4" || -z "$5" ]]; then
  sed -n '4,6s/^# //p' "${BASH_SOURCE[0]}" >&2
  exit 2
fi
: "${LEAN_PATH:?the compiled proofs and the pinned libraries}"
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
# shellcheck source=verify-checkout.sh
source "$here/verify-checkout.sh"
nanoda="$1" out="$2" name="$3"
read -ra modules <<<"$4"
read -ra theorems <<<"$5"

# The nanoda that comes with Lean 4.36.0 runs out of stack on some of our proofs; upstream fixed that in 9f2b66c.
nanoda_commit=7aa17cf6d5aca6a298db935f5a317076db2d1e25
nanoda_sha256=721efe379752d8e90583e0a32a150c421306932b1b7d211d81d4193b19ec577c # of `git archive --format=tar`
verify_checkout "$nanoda" "$nanoda_commit" nanoda_lib
if [[ "$(git -C "$nanoda" archive --format=tar "$nanoda_commit" | shasum -a 256 | cut -d' ' -f1)" != "$nanoda_sha256" ]]; then
  echo 'nanoda_lib: the source differs from its pinned SHA-256' >&2
  exit 1
fi
cargo build --quiet --release --locked --offline -j 2 --manifest-path "$nanoda/Cargo.toml" --target-dir "$nanoda/target"

mkdir -p "$out"
base="$out/$name"
rm -f -- "$base".{ndjson,export.log,nanoda.json,nanoda.log}
leanexport "${modules[@]}" -- "${theorems[@]}" >"$base.ndjson" 2>"$base.export.log" || { cat "$base.export.log" >&2; exit 1; }
# A name that does not exist is only a message there.
if [[ -s "$base.export.log" ]]; then
  echo "$name: the export is incomplete" >&2
  cat "$base.export.log" >&2
  exit 1
fi

leanchecker --from-export "$base.ndjson"
node -e 'console.log(JSON.stringify({
  export_file_path: process.argv[1], permitted_axioms: ["propext", "Classical.choice", "Quot.sound"],
  unpermitted_axiom_hard_error: true, nat_extension: true, string_extension: true, num_threads: 1, pp_declars: [],
  print_success_message: true,
}))' "$base.ndjson" >"$base.nanoda.json"
"$nanoda/target/release/nanoda_bin" "$base.nanoda.json" >"$base.nanoda.log" 2>&1 || { cat "$base.nanoda.log" >&2; exit 1; }
# Without this line nanoda has checked nothing.
checked="$(grep -oE '^Checked [1-9][0-9]* declarations with no typechecker errors' "$base.nanoda.log")" ||
  { echo "$name: nanoda does not report a check" >&2; cat "$base.nanoda.log" >&2; exit 1; }
echo "$name: ${#theorems[@]} names accepted by both kernels. nanoda: $checked. Export: $(wc -c <"$base.ndjson" | tr -d ' ') bytes"
