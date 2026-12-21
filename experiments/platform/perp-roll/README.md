<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: 2026 The PerpUp Authors
-->

# Perp roll: one-transaction move of a perp position between markets

**Experimental · Devnet only · Unreleased.** Part of the platform experiments, tracked in issue #2.

This experiment checks whether moving a perp position from one market to another fits in a single Solana transaction: at most 1,232 serialized bytes, one wallet signature, v0 with address lookup tables. The transaction closes on market A, withdraws USDC, creates the destination portfolio with `createAccountWithSeed` (no second signer), deposits, reopens on market B, and asserts the exact positions. It runs locally in LiteSVM with the unchanged Generation 2 programs.

Results and the verdict are in [RESULT.md](RESULT.md). Short version: it fits, at 843 bytes with two lookup tables or 809 with one.

## Rerun

```bash
PERPUP_PROTOCOL=<path to the perpup-protocol checkout> ./run.sh
```

Run it from this directory. The run executes 50 roll cases and 6 planner unit tests and exits non-zero if any case misses its declared expectation.

## What you need

From this repository (under `PERPUP_PROTOCOL`):
- `protocol/generations/g0002/spec/terms.json` (upstream pin)
- `protocol/generations/g0002/sources/feed/runner/Cargo.lock` (used unchanged, `--locked`)
- `protocol/generations/rust-toolchain.toml` (toolchain `nightly-2026-11-19`)
- `protocol/generations/g0002/sources/launch/build-launch.sh` and `sources/feed/build-feed.sh`, to build the draft Launch and FEED programs

You must also have built or downloaded the following. Default locations are under `PERPUP_PROTOCOL/.build/perp-roll/`; each can be overridden by the variable in brackets.

| Item | Default location | How to get it |
| --- | --- | --- |
| percolator-lean checkout at the commit in `terms.json` (`upstream.percolatorLean`), with its `svm-runner` | `percolator-lean/` (`PERCOLATOR_LEAN`) | clone the upstream repository and check out the pin; building Launch and FEED also needs its Lean and lean-svm build |
| Draft Launch v2: `perpup_launch.so`, `perpup_launch.sha256`, `perpup_launch_terms.rs`, `profile` | `launch-draft/` (`G2_LAUNCH_DRAFT`) | `protocol/generations/g0002/sources/launch/build-launch.sh <percolator-lean> <out> draft` |
| Draft FEED v2: `perpup_feed.so`, `perpup_feed.sha256`, `perpup_feed_terms.rs`, `profile` | `feed-draft/` (`G2_FEED_DRAFT`) | `protocol/generations/g0002/sources/feed/build-feed.sh <percolator-lean> <out> draft` |
| Upstream `percolator.so`, `oracle_adapter.so`, `oracle_amm_matcher.so` | `upstream-elf/` (`G2_UPSTREAM_ELF`) | built from percolator-lean at the pin (the same ELFs `sources/launch/test.sh` takes as its fourth argument), or dumped from the Generation 2 Devnet deployment; `run.sh` checks their SHA-256 |

Also needed: Rust (`rustup`) with the crates already in the local Cargo cache (the run is offline), Node.js, `git` and `shasum`.

**Optional cross-check:** set `WEB3JS_DIR` to a directory whose `node_modules` contains `@solana/web3.js` (for example after `npm install @solana/web3.js@1.99.0` there). The run then decodes the signed roll with web3.js and compares the bytes. This optional cross-check requires an additional JavaScript dependency; the main run does not need it.

## What is measured

- **Transaction shape:** serialized bytes, instructions, accounts (static and from lookup tables), lookup tables, signatures and compute units, for one-table and two-table layouts.
- **Cases:** long and short; fresh and existing destination; split fills; partial fills on either side; unsettled (pending) profit with its recovery; stale price; changed matcher context; price beyond the limit; crank collision; duplicate delivery; expired blockhash; withdrawal cushion; two-step fallback.
- **Failure checks:** every expected rejection must carry its exact error code and leave every account the transaction references unchanged, apart from the fee.
- **Success checks:** every executed transaction is reconciled from account deltas:
  - lamports, rent and fee;
  - gross token transfers against the signed amounts;
  - DEX buckets against the vault;
  - capital and locked margin;
  - pending PnL;
  - a decomposition of the trader's value change into settlement, spreads and fees.
- **Cost:** the true cost of a roll, i.e. the side-adjusted difference between reopen and close prices on the executed quantities plus fees, with the cross-market mark difference shown separately.

## What is not verified

- No real wallet.
- The web app's transport and journal recovery are not run.
- No Devnet run (lookup tables are injected as frozen accounts).
- A roll into a release with its own Core program is a size estimate only.
- No nonzero funding.
- Fills exactly at the limit are not tested. Four-fill shapes remain unmeasured.

See RESULT.md for the complete list.

## Test keys and injected state

- **Keys:** all keys are synthetic local test keys, generated for local simulation, with no live signing credentials required.
  - The publisher, keeper and trader keys are deterministic (SHA-256 of fixed labels).
  - Curve buyers and additional LPs use random keys.
- **Injected state:** The harness directly seeds the quote mint, selected token accounts, DEX allocation and lookup tables, controls the clock and funds test wallets locally. Program instructions create the vault and market state.

## Layout

| Path | Content |
| --- | --- |
| `run.sh` | Checks inputs and hashes, assembles the runner in `.work/` (ignored), runs the cases, optional cross-check |
| `harness/roll_tests.rs` | Two markets, fill planner with unit tests, roll planner and builder, cases, rollback and reconciliation checks |
| `harness/crosscheck.cjs` | Optional web3.js byte check |
| `results/results.json` | One record per case |
| `results/run.log` | Harness output of the last run; written locally by `run.sh`, not committed |
| `results/roll-long-fresh-two-alt.hex` | Signed wire bytes of the main roll |
| `results/crosscheck.json` | Cross-check output |

| Variable | Effect |
| --- | --- |
| `PERP_ROLL_FEED_CONF_DIVISOR` | FEED confidence = price / divisor. Default 2000 (5 bps). |
| `PERP_ROLL_LOGS` | Prints program logs and portfolio state around executed transactions |
