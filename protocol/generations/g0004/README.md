<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Generation 4

**In development. Nothing of it is deployed.** This tree holds the base on a newer upstream, every account layout,
constant and instruction of the new Core and OracleAdapter that this project reads or sends, checked against the programs
built from that pin, and the first program of its own, the [pool's matcher](sources/matcher/README.md).

The pin is the `next` line of [`upstream-pins.json`](../../upstream-pins.json): Percolator Lean `457977bf` with lean-svm `1285f53c`.
Generation 3 keeps its own tree and pin and does not change.

| Path | Content |
| --- | --- |
| `sources/interface/` | Lean: one file per upstream program (`Core`, `OracleAdapter`, `Token`), proofs that upstream's decoders read our instruction data, and `Emit.lean` |
| `sources/matcher/` | Lean: the pool's matcher, its rule and its proofs |
| `client/` | Account decoders, instruction builders and the matcher's quote; `fixtures/lean.json` is written by Lean, `fixtures/accounts.json` by the harness |
| `harness/` | Runs the built programs in a local simulator (LiteSVM) |

## Build and test

Needs git, Node 20 or later, the Rust toolchain named in `../rust-toolchain.toml`, and network access for the first fetch.

```bash
protocol/generations/g0004/build.sh ../g0004-build      # from the repository root; a directory outside the repository
protocol/generations/g0004/harness/run.sh
node --test protocol/generations/g0004/client/*.test.mjs
```

`build.sh` fetches upstream at the pin, compiles Core, OracleAdapter and the matcher with certification, checks the Lean files with their proofs and
fails when `client/fixtures/lean.json` is not what Lean writes now. The programs go to `protocol/.build/generations/g0004/components/`.

## How agreement is checked

- Lean takes every offset, size, constant and operation number from upstream's declarations. A field that upstream removes or renames
  stops the build. Where upstream has only a decoder or an accessor, a theorem connects our definition to it.
- The harness runs one life of two markets from creation to close. It sends the instruction data that Lean encoded, so every instruction
  is accepted by a real program, and reads every field of the DEX, the market before and after its first price, a portfolio with an open
  position, the adapter, the vault and the mint at the places Lean names.
- The client must have the same tables, decode the recorded accounts to the values that were sent, and build the same bytes and account
  lists. Changing one offset in Lean or in the client turns a check red.

Op 0, 1 and 2 of the OracleAdapter are literals in upstream's dispatch, so only the harness checks them. So is the offset of a mint's
decimals.

`PERPUP_RECORD=1 harness/run.sh` rewrites `client/fixtures/accounts.json` after a deliberate change. `client/fixtures/keys.json` holds
the public keys of the harness's fixed test seeds, which Lean writes into instruction data.

## Not here yet

- ReserveMarket, the first step of the two-step graduation.
- Graduate, the second step.
- Share accounting of the pool.
- Binding the matcher to the pool at graduation.
- Changes to the Register.
- The Curve, Verifier, Wrapper and price programs of this generation.
- The keeper and the other off-chain tools of the client.
- A CI workflow for this generation.
