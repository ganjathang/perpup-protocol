#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Usage: test.sh <pinned percolator-lean checkout> <draft output dir>
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
checkout="$(cd -- "${1:?pinned percolator-lean checkout required}" && pwd)"
out="$(cd -- "${2:?draft output directory required}" && pwd)"
protocol="$(cd -- "$here/../../../.." && pwd)"
terms="$here/../../spec/terms.json"
expected="$(node -p 'require(process.argv[1]).upstream.percolatorLean' "$terms")"
[[ "$(git -C "$checkout" rev-parse HEAD)" == "$expected" ]]
git -C "$checkout" diff --quiet HEAD -- svm-runner
[[ "$(cat "$out/profile")" == draft ]]
(cd "$out" && shasum -c perpup_feed.sha256)
node --test "$here/feed-constants.test.mjs"
runner="$(mktemp -d)"
trap 'rm -rf "$runner"' EXIT
cp -R "$checkout/svm-runner/src" "$runner/src"
sed 's/^litesvm = "0.18.2"$/litesvm = { version = "0.18.2", features = ["precompiles"] }/' \
  "$checkout/svm-runner/Cargo.toml" > "$runner/Cargo.toml"
grep -q 'features = \["precompiles"\]' "$runner/Cargo.toml"
# This upstream pin uses the same LiteSVM and precompile dependency graph as curve-first-1.
cp "$here/../../../curve-first-1/sources/feed/runner/Cargo.lock" "$runner/Cargo.lock"
cp "$here/feed_tests.rs" "$out/perpup_feed_terms.rs" "$runner/src/"
printf '\n#[cfg(test)]\nmod feed_tests;\n' >> "$runner/src/main.rs"
printf 'const FEED_ELF_SHA256: &str = "%s";\n' "$(cut -d' ' -f1 "$out/perpup_feed.sha256")" \
  > "$runner/src/perpup_feed_elf_hash.rs"
export PERPUP_G1_FEED_ELF="$out/perpup_feed.so"
export RUSTUP_TOOLCHAIN="$(sed -n 's/^channel = "\(.*\)"$/\1/p' "$protocol/generations/rust-toolchain.toml")"
cargo test --manifest-path "$runner/Cargo.toml" --locked --offline --release g0001_feed_ -- --nocapture
