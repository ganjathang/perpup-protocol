#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Usage: pre-test.sh <pinned percolator-lean checkout> [artifact directory]
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
checkout="$(cd -- "${1:?pinned percolator-lean checkout required}" && pwd)"
protocol="$(cd -- "$here/../../../.." && pwd)"
repository="$(cd -- "$protocol/.." && pwd)"
terms="$here/../../spec/terms.json"
svm="$checkout/.lake/packages/lean-svm"
generator="${GEN1_LAUNCH_GENERATOR:-$here/generate.mjs}"
pin() { node -p 'require(process.argv[1]).upstream[process.argv[2]]' "$terms" "$1"; }
[[ "$(git -C "$checkout" rev-parse HEAD)" == "$(pin percolatorLean)" ]]
[[ "$(git -C "$svm" rev-parse HEAD)" == "$(pin leanSvm)" ]]
git -C "$checkout" diff --quiet HEAD
git -C "$svm" diff --quiet HEAD
lean --version | grep -q 'commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9,'
stage="$(mktemp -d)"
trap 'rm -rf "$stage"' EXIT
modules=PerpUpGen1/Launch
mkdir -p "$stage/$modules" "$stage/runner"
export LEAN_PATH="$svm/.lake/build/lib/lean:$stage"
(
  cd "$repository"
  node --input-type=module - "$stage/input.json" <<'JS'
import fs from 'node:fs';
import {encodeBase58} from './client/lib/solana.mjs';

let n = 0x40;
const key = () => encodeBase58(Buffer.alloc(32, n++));
const input = {
  cluster: 'devnet',
  genesisHash: 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG',
  quoteMint: key(),
  identities: {},
};
for (const name of ['FEED_PROGRAM', 'CORE_PROGRAM', 'MATCHER_PROGRAM', 'ADAPTER_PROGRAM', 'DEX', 'TREASURY_OWNER']) {
  input.identities[name] = key();
}
fs.writeFileSync(process.argv[2], JSON.stringify(input));
JS
)
node "$generator" "$stage/$modules" "$stage/input.json"
cp "$here/"{Pre,PreHarness}.lean "$stage/$modules/"
(
  cd "$stage"
  for module in Terms Accounts Pre PreHarness; do
    lean --root=. -o "$modules/$module.olean" "$modules/$module.lean"
  done
  "$svm/.lake/build/bin/lean-svm" build PerpUpGen1.Launch.PreHarness PerpUpGen1.Launch.PreHarness.entrypoint \
    -o pre.so --certify | tee pre-build.log
  grep -q 'refinement   : CERTIFIED' pre-build.log
)

runner="$stage/runner"
cp -R "$checkout/svm-runner/src" "$runner/src"
cp "$checkout/svm-runner/"{Cargo.toml,Cargo.lock} "$runner/"
cp "$here/pre_tests.rs" "$runner/src/"
printf '\n#[cfg(test)]\nmod pre_tests;\n' >> "$runner/src/main.rs"
export PERPUP_G1_PRE_ELF="$stage/pre.so"
export RUSTUP_TOOLCHAIN="$(sed -n 's/^channel = "\(.*\)"$/\1/p' "$protocol/generations/rust-toolchain.toml")"
cargo test --manifest-path "$runner/Cargo.toml" --locked --offline --release g0001_pre_ -- --nocapture
if [[ -n "${2:-}" ]]; then
  mkdir -p "$2"
  cp "$stage/pre.so" "$stage/pre-build.log" "$2/"
fi
