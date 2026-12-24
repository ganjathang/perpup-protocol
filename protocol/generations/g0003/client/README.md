<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Generation 3 client

Addresses, account decoders, instruction builders and the error table of the Generation 3 programs. The library is offline. The keeper command uses RPC and can sign when asked.

| File | Holds |
| --- | --- |
| `manifest.mjs` | The release manifest: strict parser that returns an unchangeable copy, digest of section 5.1, comparison with a release record, the thirteen shared accounts of 10.3 |
| `addresses.mjs` | The derived addresses of section 4 |
| `accounts.mjs` | Layouts of section 5; a decoder refuses another length, magic or a set reserved byte |
| `instructions/` | Register, Curve, FEED (with the signed observation), the two graduation instructions, the thirteen LP instructions, the Core and Adapter instructions a trade needs, and the start of a wind-down and the closing of a resolved market, which anyone may send |
| `instructions/trading-account.mjs` | Seeded account creation, with the seed of a market's curve or one the caller gives, Core initialization, and collateral deposits and withdrawals at Core pin `6655750b` |
| `trade-values.mjs`, `mark.mjs` | Core's notional rounding, the trader's own fee, a free balance at the price limit, and the Adapter's slot-paced mark updates |
| `lots.mjs` | The number for a new lot. A lot's address has no epoch, so a number stays taken until that lot is closed. `freeLot` takes the holder's lots as the chain lists them and starts its search anywhere, so two tabs that read the same state choose different numbers; `LOT_TAKEN` (1436) means read again and ask again |
| `core-accounts.mjs` | Market and portfolio of the pinned Core; the one rule for the state of a market (section 11.10) |
| `pool-context.mjs`, `pool-values.mjs` | The accounts of a pool from its own release record; its values, fee settlement and the payment of the locked shares (section 11) |
| `compute.mjs` | Compute budget instructions and the limits of 10.5 and 14.2 |
| `errors.mjs` | One table of codes by program, and `explainFailure` for a simulation or status |
| `solana-errors.mjs` | The errors of a transaction the pinned Solana version knows |

`ReserveCurve`, `CommitGraduation` and `HandoverV1` have no builder: they are signed by a program address and sent by a program.

`RecoveryResetV1` is the only reset, and the reset nonce is always 0. The codes 1183 to 1188, 1195 and 1196 are reserved and not in the table.

## Manifest file

`version` (1), `clusterGenesisHash`, `platform` (`register`, `curve`, `quoteMint`, `sourceQuoteMint`, `tokenProgram`), `release` (the fields of the release record; 64-bit numbers as decimal text, hashes as hex; exactly the three components Core, Adapter and Matcher), `executables` (SHA-256 of each program's executable range, for the bundle and for `register` and `curve`), `collateral` (`dexAllowFreeze`: 0 or 1, the freeze setting the Verifier is built for, fixed at the qualification, section 2.4), `feed` (`predecessorFeed`: the FEED compiled into `feedProgram` as `PREDECESSOR_FEED`, or null for one that follows no other, section 8.3), `digest` (follows from the rest) and `lookupTable` (null before the table exists, then its `address` and its whole content `addresses` in stored order: exactly the thirteen shared accounts). Unknown fields are refused. The digest is the one the Register stores and covers the bundle only: cluster, platform executables, source quote mint, freeze setting, predecessor and lookup table are outside it, so the manifest file itself has to be pinned as well.

**Gotcha: `feed.predecessorFeed` is a claim, and the digest does not cover it.** The release build writes it from the `identities.json` that `sources/feed/generate.mjs` compiled.

## Bankruptcy keeper

The keeper reads Core's stored mark and portfolios for one isolated pool. It plans one transaction at a time. It can take over the pool position if a funded receiver is ready, or close an insolvent position against the buffer without refreshing it first. It clears eligible positions, resolves a wind-down after the last open position is cleared, and claims available resolved proceeds into the traders' Core accounts.

The command runs once per invocation. Run it again to read the next state. It uses the existing mark and supports an empty takeover receiver owned by the signer. It does not publish prices, open or fund accounts, start a wind-down for staleness, or withdraw traders' collateral. It skips a pool with legs in other markets and a clearing that would first require settling losses across markets.

When a takeover has no usable receiver, the keeper checks for other ready work before reporting that it must wait. Both modes simulate each candidate, skip and report any clear or claim the program refuses with its portfolio address and error code, and stop on RPC failure so only a transaction that passed simulation can be signed.

Create a JSON file with public addresses for `core`, `dex`, `market`, `quoteMint`, `vault`, `tokenProgram`, `poolPortfolio` and `feeAccount`. Use the market's own release and the pool's Core portfolio. Supply an optional `receiver` address to enable takeover. The fee account is a token account for the quote mint.

From the repository root, an unsigned simulation is the default.

```sh
node protocol/generations/g0003/client/keeper-cli.mjs --rpc "$RPC_URL" --config pool.json --keypair "$KEEPER_KEY"
```

Append `--send --journal /path/to/keeper-journal` to sign and submit. The RPC must report the Devnet genesis hash and allow filtered `getProgramAccounts` calls. Use one journal directory per keeper and pool, on a local filesystem. Each signed packet is saved before submission. After an unclear reply, rerun with the same journal. The keeper checks the recorded signature and may resend the same bytes while they are valid. A finalized result or an expired packet clears the pending entry for the next run. If a crash leaves a `lock` directory, remove only that empty directory after verifying the process has stopped. Keep the pending packet.

`explainKeeperClose(107)` in `keeper.mjs` gives trader-facing steps for a close refusal attributed to Core.

## Fixtures

The byte vectors were not made with this client. The builders of the Rust harness make the instructions and the real program binaries execute them. A refused attempt is stored as its difference to the vector named in `basedOn`. Each file names the harness commit and the SHA-256 of the programs. `solana-errors.json` holds the error enums of the Solana crates the harness pins, with their versions and source hashes. `error-codes.json` is read from the program sources of the same commit, `policy.json` is the `Policy.lean` of that commit, `feed-executables.json` holds the first FEED and its successor themselves, and `manifest-vector.json` is the harness's fixture `fixtures/register/manifest_vector.json`.

All suites were recorded at one commit, against one build of the programs.

Tests: `node tools/run-tests.mjs` from the repository root.
