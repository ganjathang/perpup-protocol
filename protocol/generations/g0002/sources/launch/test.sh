#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Usage: test.sh <pinned percolator-lean checkout> <launch draft dir> <feed draft dir> <upstream elf dir>
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
checkout="$(cd -- "${1:?pinned percolator-lean checkout required}" && pwd)"
launch_out="$(cd -- "${2:?launch draft output directory required}" && pwd)"
feed_out="$(cd -- "${3:?feed draft output directory required}" && pwd)"
upstream_dir="$(cd -- "${4:?upstream elf directory required}" && pwd)"
protocol="$(cd -- "$here/../../../.." && pwd)"
terms="$here/../../spec/terms.json"
expected="$(node -p 'require(process.argv[1]).upstream.percolatorLean' "$terms")"
[[ "$(git -C "$checkout" rev-parse HEAD)" == "$expected" ]]
git -C "$checkout" diff --quiet HEAD -- svm-runner
[[ "$(cat "$launch_out/profile")" == draft ]]
[[ "$(cat "$feed_out/profile")" == draft ]]
(cd "$launch_out" && shasum -c perpup_launch.sha256)
(cd "$feed_out" && shasum -c perpup_feed.sha256)
node --test "$here/generate.test.mjs"

runner="$(mktemp -d)"
trap 'rm -rf "$runner"' EXIT
cp -R "$checkout/svm-runner/src" "$runner/src"
sed 's/^litesvm = "0.18.2"$/litesvm = { version = "0.18.2", features = ["precompiles"] }/' \
  "$checkout/svm-runner/Cargo.toml" > "$runner/Cargo.toml"
grep -q 'features = \["precompiles"\]' "$runner/Cargo.toml"
cp "$here/../feed/runner/Cargo.lock" "$runner/Cargo.lock"
cp "$here/launch_tests.rs" "$launch_out/perpup_launch_terms.rs" "$feed_out/perpup_feed_terms.rs" "$runner/src/"
printf '\n#[cfg(test)]\nmod launch_tests;\n' >> "$runner/src/main.rs"
export PERPUP_G2_LAUNCH_ELF="$launch_out/perpup_launch.so"
export PERPUP_G2_FEED_ELF="$feed_out/perpup_feed.so"
export PERPUP_G2_CORE_ELF="$upstream_dir/percolator.so"
export PERPUP_G2_ADAPTER_ELF="$upstream_dir/oracle_adapter.so"
export PERPUP_G2_MATCHER_ELF="$upstream_dir/oracle_amm_matcher.so"
export RUSTUP_TOOLCHAIN="$(sed -n 's/^channel = "\(.*\)"$/\1/p' "$protocol/generations/rust-toolchain.toml")"
cargo test --manifest-path "$runner/Cargo.toml" --locked --offline --release g0002_launch_ -- --nocapture
