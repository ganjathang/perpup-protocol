#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Usage: test.sh PINNED_PERCOLATOR_CHECKOUT LAUNCH.so LAUNCH_SHA256
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
checkout="$(cd -- "${1:?pinned percolator-lean checkout required}" && pwd)"
launch="${2:?full Launch ELF required}"
expected="${3:?Launch ELF SHA-256 required}"
protocol="$(cd -- "$here/../../../../.." && pwd)"
terms="$here/../../../spec/terms.json"
pin="$(node -p 'require(process.argv[1]).upstream.percolatorLean' "$terms")"
[[ "$(git -C "$checkout" rev-parse HEAD)" == "$pin" ]]
[[ -z "$(git -C "$checkout" status --porcelain --untracked-files=all -- svm-runner)" ]]
[[ "$(shasum -a 256 "$launch" | cut -d' ' -f1)" == "$expected" ]] || {
  printf 'Launch ELF does not match the supplied digest\n' >&2
  exit 1
}
runner="$(mktemp -d)"
trap 'rm -rf "$runner"' EXIT
git -C "$checkout" archive "$pin:svm-runner" src | tar -xf - -C "$runner"
cp "$checkout/svm-runner/"{Cargo.toml,Cargo.lock} "$runner/"
cp "$here/../GraduateTest.rs" "$runner/src/graduate_test.rs"
cp "$here/PoolRuntime.rs" "$runner/src/pool_runtime.rs"
cp "$here/PoolLifecycle.rs" "$runner/src/pool_lifecycle.rs"
printf '\ninclude!("pool_runtime.rs");\ninclude!("pool_lifecycle.rs");\n' >> "$runner/src/graduate_test.rs"
printf '\n#[cfg(test)]\nmod graduate_test;\n' >> "$runner/src/main.rs"

export PERPUP_GRADUATE_LAUNCH_ELF="$launch"
export PERPUP_GRADUATE_CORE_ELF="$checkout/build/percolator.so"
export PERPUP_GRADUATE_ADAPTER_ELF="$checkout/build/oracle_adapter.so"
export PERPUP_GRADUATE_MATCHER_ELF="$checkout/build/oracle_amm_matcher.so"
export RUSTUP_TOOLCHAIN="$(sed -n 's/^channel = "\(.*\)"$/\1/p' "$protocol/generations/rust-toolchain.toml")"
for kind in CORE ADAPTER MATCHER; do
  file="PERPUP_GRADUATE_${kind}_ELF"
  digest="${kind}_SHA256"
  qualified="$(node "$protocol/../tools/spec/g1-pins.mjs" "$kind")"
  [[ "${!digest:-$qualified}" == "$qualified" ]] || { echo "$kind conflicts with G1 qualification" >&2; exit 1; }
  [[ "$(shasum -a 256 "${!file}" | cut -d' ' -f1)" == "$qualified" ]] || {
    echo "$kind digest mismatch" >&2
    exit 1
  }
done
shasum -a 256 "$PERPUP_GRADUATE_LAUNCH_ELF" "$PERPUP_GRADUATE_CORE_ELF" \
  "$PERPUP_GRADUATE_ADAPTER_ELF" "$PERPUP_GRADUATE_MATCHER_ELF"
cargo test --manifest-path "$runner/Cargo.toml" --locked --offline --release g0001_pool_runtime_ -- --nocapture
