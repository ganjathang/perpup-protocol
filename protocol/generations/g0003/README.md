<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Generation 3

A community fills a curve, the curve becomes a pool, and the pool's perp market opens. These are the programs behind that, their Lean proofs and the tests that run the compiled programs in a local simulator.

| Path | Content |
| --- | --- |
| [`proofs/`](proofs/README.md) | Ten questions a trader or liquidity provider asks, each with its answer, its limits and its theorems |
| [`sources/`](sources) | The programs, one directory each, with a README, a build script and proofs |
| [`harness/`](harness/README.md) | Simulator suites with a recorded result for every case |
| [`client/`](client/README.md) | Addresses, account decoders and instruction builders in JavaScript, no dependencies |
| [`spec/`](spec/README.md) | What the section numbers in code comments refer to |

## The programs

| Program | What it does |
| --- | --- |
| [Register](sources/register/README.md) | Keeps releases, settings for new curves and one record per market |
| [Curve](sources/curve/README.md) | Sells and buys back shares until a coin's target is reached |
| [FEED](sources/feed/README.md) | Checks signed price reports and publishes the price |
| [Wrapper](sources/wrapper/README.md) | Opens the market and runs the pool: deposits, withdrawals, fees, closing |
| [Verifier](sources/verifier/README.md) | Checks every account of a new market before it opens |

Core, Matcher and the Oracle Adapter come unmodified from [Percolator Lean](https://github.com/aeyakovenko/percolator-lean/tree/6655750bab025f10365ccdbc0953364709e09d12), compiled with [lean-svm](https://github.com/aeyakovenko/lean-svm/tree/82b05a6123e7655fecdeae77a544747364f3cfad). [Policy](sources/policy/README.md) holds the limits that Wrapper and Verifier share.

## Check it yourself

The Node tests need nothing but Node.js 20 or later. From the repository root:

```sh
node tools/run-tests.mjs
```

The [proof replay](../../../docs/TOOLCHAINS.md#replay-generation-3) needs about 11 GB of memory. To build the draft binaries and run a simulator suite, use the following commands from the repository root.

```sh
protocol/generations/g0003/build.sh draft ../perpup-g0003-work
harness=protocol/generations/g0003/harness
(cd "$harness" && cargo fetch --locked)
"$harness/run.sh" --config "$harness/candidates/lp.json" --profile both --jobs 2
```

The build requires `shasum`. If the pinned Lean toolchain is missing, it also needs `curl` and `tar` with `zstd`. Add `--dry-run` before `draft` to print the steps. The build writes the binaries, including test programs, under `protocol/.build/generations/g0003/`. Cargo uses the Rust nightly pinned in `protocol/generations/rust-toolchain.toml`. Each suite checks the recorded binary hashes before running its cases.

## What the proofs cover

The theorems are about Lean functions and models. We compare the compiled programs with the deployed bytes. See the [deployment record](../../../docs/DEPLOYMENTS.md#generation-3). The [known limits](../../../docs/TRUST.md#generation-3) are listed in one place.
