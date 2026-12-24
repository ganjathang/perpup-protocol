<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Verification toolchains

## Replay Generation 3

Use Bash, Node.js 20 or later, Python 3, Git and about 11 GB of free memory. From the repository root, build the pinned upstream dependencies and replay all the proof checks.

```sh
protocol/generations/g0003/build.sh proofs ../perpup-g0003-work
```

The script uses Lean 4.36.0 at the pinned commit or downloads the SHA-256-checked archive. The selected work directory must be outside the repository. Add `--dry-run` before `proofs` to print the build plan. If [Percolator Lean](https://github.com/aeyakovenko/percolator-lean/tree/6655750bab025f10365ccdbc0953364709e09d12) and [lean-svm](https://github.com/aeyakovenko/lean-svm/tree/82b05a6123e7655fecdeae77a544747364f3cfad) are already built at the pins and Lean is on `PATH`, run the proof checks directly.

```sh
bash protocol/generations/g0003/proofs/check-all.sh "$PERCOLATOR_LEAN" "$LEAN_SVM"
```

It runs the checks of all programs, stops at none and prints the number of theorems. A missing proof or another axiom makes it fail. The build of each program is described in its README under [`sources/`](../protocol/generations/g0003/sources/).

## Generation 2

Generation 2 uses [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0) to check the [FEED and Launch theorems](PROOFS.md#generation-2). [lean-svm](https://github.com/aeyakovenko/lean-svm/tree/be6aa017592af6034a825c413d400ad4cb792c9a) compiles the programs to Solana sBPF. The compiler's `--certify` check covers lowering. It does not extend the Lean theorems to the executable bytes.

## Replay Generation 2

Use Bash, Node.js 24, Git, `shasum` and Lean 4.36.0. Set `UPSTREAM` to a clean, built [Percolator Lean checkout](https://github.com/aeyakovenko/percolator-lean/tree/32532530dbee5b96c6a50c11729ad4c57f9c7412) with the pinned lean-svm compiler built under `.lake/packages/lean-svm`. Both build scripts check the [revisions](DEPLOYMENTS.md#build-inputs-and-compiled-identities).

From the repository root, copy the public addresses from the [release manifest](../protocol/devnet/releases/2026-12-20-g0002-devnet.json) into the fields the build scripts expect.

```sh
set -eu
out=$(mktemp -d)
manifest=protocol/devnet/releases/2026-12-20-g0002-devnet.json
node - "$manifest" > "$out/input.json" <<'NODE'
const m = require('./' + process.argv[2])
const programs = Object.entries(m.programs).map(([role, id]) => [role.toUpperCase() + '_PROGRAM', id])
const identities = {
  ...Object.fromEntries(programs),
  DEX: m.dex, TREASURY_OWNER: m.treasuryOwner, PUBLISHER_0: m.feedPublisher
}
console.log(JSON.stringify({ ...m, publisher: m.feedPublisher, identities }))
NODE
```

In the same shell, run the [FEED](../protocol/generations/g0002/sources/feed/build-feed.sh) and [Launch](../protocol/generations/g0002/sources/launch/build-launch.sh) checks in separate output directories.

```sh
src=protocol/generations/g0002/sources
bash "$src/feed/build-feed.sh" "$UPSTREAM" "$out/feed" release "$out/input.json"
bash "$src/launch/build-launch.sh" "$UPSTREAM" "$out/launch" release "$out/input.json"
cat "$out/feed/FeedProofs.log" "$out/launch/LaunchProofs.log"
shasum -a 256 "$out/feed/perpup_feed.so" "$out/launch/perpup_launch.so"
```

Compare the two digests with `sha256.feed` and `sha256.launch` in the manifest. A match identifies the build. The proof logs show which axioms the statements use.

## Earlier deployments

[Generation 1](PROOFS.md#generation-1) has its own replay script and upstream revisions. The [seven-program build](VERIFY.md#earlier-release-curve-first-1) belongs to `curve-first-1`. The current programs are [rebuilt and compared](VERIFY.md#rebuild-and-compare) with one command.
