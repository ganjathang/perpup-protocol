<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Generation 3 client

Addresses, account decoders, instruction builders and the error table of the Generation 3 programs. Nothing here uses the network and nothing here signs.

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

## Fixtures

The byte vectors were not made with this client. The builders of the Rust harness make the instructions and the real program binaries execute them. A refused attempt is stored as its difference to the vector named in `basedOn`. Each file names the harness commit and the SHA-256 of the programs. `solana-errors.json` holds the error enums of the Solana crates the harness pins, with their versions and source hashes. `error-codes.json` is read from the program sources of the same commit, `policy.json` is the `Policy.lean` of that commit, `feed-executables.json` holds the first FEED and its successor themselves, and `manifest-vector.json` is the harness's fixture `fixtures/register/manifest_vector.json`.

All suites were recorded at one commit, against one build of the programs.

Tests: `node tools/run-tests.mjs` from the repository root.
