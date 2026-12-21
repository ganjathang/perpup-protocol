#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
#
# Perp roll experiment: runs the Generation 2 LiteSVM runner with already built Generation 2 ELFs
# and the roll module in harness/. Local simulation only: nothing is built here, no RPC is used.
#
# Required:  PERPUP_PROTOCOL   root of the perpup-protocol repository checkout
# Optional (defaults below PERPUP_PROTOCOL/.build/perp-roll/):
#   PERCOLATOR_LEAN    percolator-lean checkout at the Generation 2 pin (spec/terms.json)
#   G2_LAUNCH_DRAFT    output of build-launch.sh ... draft  (perpup_launch.so, .sha256, _terms.rs, profile)
#   G2_FEED_DRAFT      output of build-feed.sh ... draft    (perpup_feed.so, .sha256, _terms.rs, profile)
#   G2_UPSTREAM_ELF    percolator.so, oracle_adapter.so, oracle_amm_matcher.so
#   WEB3JS_DIR         directory with node_modules/@solana/web3.js; enables the optional cross-check
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
repo="$(cd -- "${PERPUP_PROTOCOL:?set PERPUP_PROTOCOL to the perpup-protocol checkout}" && pwd)"
build="$repo/.build/perp-roll"
checkout="${PERCOLATOR_LEAN:-$build/percolator-lean}"
launch_dir="${G2_LAUNCH_DRAFT:-$build/launch-draft}"
feed_dir="${G2_FEED_DRAFT:-$build/feed-draft}"
elf_dir="${G2_UPSTREAM_ELF:-$build/upstream-elf}"
g2="$repo/protocol/generations/g0002"

expected_pin="$(node -p 'require(process.argv[1]).upstream.percolatorLean' "$g2/spec/terms.json")"
[[ "$(git -C "$checkout" rev-parse HEAD)" == "$expected_pin" ]] || {
  echo "percolator-lean checkout is not at the Generation 2 pin $expected_pin" >&2; exit 1; }
[[ "$(cat "$launch_dir/profile")" == draft && "$(cat "$feed_dir/profile")" == draft ]] || {
  echo "Launch and FEED must be draft-profile builds" >&2; exit 1; }
(cd "$launch_dir" && shasum -a 256 -c perpup_launch.sha256)
(cd "$feed_dir" && shasum -a 256 -c perpup_feed.sha256)
# Upstream Core, OracleAdapter and OracleAmmMatcher as built at the Generation 2 pin.
(cd "$elf_dir" && shasum -a 256 -c <<'EOF'
1b99d31301c271454a60f0da5349f8bd7eb402424d2311d9a653433ec76169c7  percolator.so
63d0b133bfbc4d688cad680e520b0a2bdc82116b404998290cb38c8d2390faa4  oracle_adapter.so
2a227b137fe15f0bbadd12fe8c1175fd8eca1bf997227d48914905dc0479286c  oracle_amm_matcher.so
EOF
)

work="$here/.work"
runner="$work/runner"
rm -rf "$runner"
mkdir -p "$runner" "$here/results"
cp -R "$checkout/svm-runner/src" "$runner/src"
sed 's/^litesvm = "0.18.2"$/litesvm = { version = "0.18.2", features = ["precompiles"] }/' \
  "$checkout/svm-runner/Cargo.toml" > "$runner/Cargo.toml"
grep -q 'features = \["precompiles"\]' "$runner/Cargo.toml"
cp "$g2/sources/feed/runner/Cargo.lock" "$runner/Cargo.lock"
cp "$launch_dir/perpup_launch_terms.rs" "$feed_dir/perpup_feed_terms.rs" "$here/harness/roll_tests.rs" "$runner/src/"
printf '\n#[cfg(test)]\nmod roll_tests;\n' >> "$runner/src/main.rs"

export PERPUP_G2_LAUNCH_ELF="$launch_dir/perpup_launch.so"
export PERPUP_G2_FEED_ELF="$feed_dir/perpup_feed.so"
export PERPUP_G2_CORE_ELF="$elf_dir/percolator.so"
export PERPUP_G2_ADAPTER_ELF="$elf_dir/oracle_adapter.so"
export PERPUP_G2_MATCHER_ELF="$elf_dir/oracle_amm_matcher.so"
export PERP_ROLL_RESULTS="$here/results/results.json"
export CARGO_TARGET_DIR="$work/target"
export RUSTUP_TOOLCHAIN="$(sed -n 's/^channel = "\(.*\)"$/\1/p' "$repo/protocol/generations/rust-toolchain.toml")"

status=0
cargo test --manifest-path "$runner/Cargo.toml" --locked --offline --release perp_roll -- --nocapture --test-threads=1 \
  > "$work/cargo.log" 2>&1 || status=$?
# Keep only the harness lines (no local paths) as the run log.
{
  echo "# SPDX-License-Identifier: Apache-2.0"
  echo "# SPDX-FileCopyrightText: 2026 The PerpUp Authors"
  grep -E '\[perp-roll\]|^test result' "$work/cargo.log" | sed 's/^test roll_tests::perp_roll_all_cases \.\.\. //'
} > "$here/results/run.log"
grep '^test result' "$work/cargo.log" || true
[[ "$status" == 0 ]] || { echo "harness failed; see $work/cargo.log" >&2; exit "$status"; }

if [[ -n "${WEB3JS_DIR:-}" ]]; then
  node "$here/harness/crosscheck.cjs" "$WEB3JS_DIR" "$here/results/roll-long-fresh-two-alt.hex" > "$here/results/crosscheck.json"
  cat "$here/results/crosscheck.json"
else
  echo "Cross-check skipped (set WEB3JS_DIR to enable it)."
fi
