<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Deployments

| Generation | Release | Cluster | Deployed | Status |
| --- | --- | --- | --- | --- |
| [Generation 1](#generation-1) | v0.2.0-alpha | Solana Devnet | 19 December 2026 | Immutable |
| [`curve-first-1`](#curve-first-1) | v0.2-alpha | Solana Devnet | 17 December 2026 | Live, immutable |

## Generation 1

The [Devnet release input](../protocol/devnet/releases/2026-12-19-g0001-devnet.json) records the genesis hash, identities, upstream revisions and SHA-256 digests for all five executables. Slots below refer to finalized Devnet operations. See [build and replay](PROOFS.md#generation-1).

| Program | Devnet address | Deployed slot | Authority removed |
| --- | --- | ---: | ---: |
| Core | [Hrw6sDYcvDthirkZ35TAQtZcSx8nsLwNE5FgT6o1grY5](https://explorer.solana.com/address/Hrw6sDYcvDthirkZ35TAQtZcSx8nsLwNE5FgT6o1grY5?cluster=devnet) | 534820675 | 534820797 |
| Adapter | [C3TcSMTQE3jexbb4XMN8fzvxGHFDgvACnqZbbtr7rSeC](https://explorer.solana.com/address/C3TcSMTQE3jexbb4XMN8fzvxGHFDgvACnqZbbtr7rSeC?cluster=devnet) | 534821105 | 534821200 |
| Matcher | [CCn2RaUX75GMpT19y42jKPVxntFCmdz2oN74oCG7aHRz](https://explorer.solana.com/address/CCn2RaUX75GMpT19y42jKPVxntFCmdz2oN74oCG7aHRz?cluster=devnet) | 534821456 | 534821535 |
| FEED | [SoQcJwFnFSPoLpJ6LYqQRSK5tc1nxCYqmwGfTXxMnux](https://explorer.solana.com/address/SoQcJwFnFSPoLpJ6LYqQRSK5tc1nxCYqmwGfTXxMnux?cluster=devnet) | 534821891 | 534821974 |
| Launch | [HaajrpGpYrQ6h73exH3d5acXVMf6VVLmLRtQ4aS5juHS](https://explorer.solana.com/address/HaajrpGpYrQ6h73exH3d5acXVMf6VVLmLRtQ4aS5juHS?cluster=devnet) | 534822320 | 534823925 |

## curve-first-1

Release manifest: [`2026-12-17-curve-first-1-devnet.json`](../protocol/devnet/releases/2026-12-17-curve-first-1-devnet.json). Cluster genesis hash `EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG`. All programs are owned by `BPFLoaderUpgradeab1e11111111111111111111111` and have no upgrade authority. Check with `node tools/verify/verify-devnet.mjs` ([VERIFY.md](VERIFY.md)).

### Programs

| Program | Program id | Program data | SHA-256 | Deployed slot | Authority removed slot |
| --- | --- | --- | --- | --- | --- |
| Core | `GsVEwoG25Fo1p2JfDGVBNMtqgE6QfKAfGbjhv3xhU1p5` | `EGjvwvLp1FRL3GtJmq8boiy5Hmq3ywqPCT9cE8UDwYcf` | `a79323f1…947e26` | 534,232,516 | 534,232,535 |
| Oracle Adapter | `7VoivZfCRrpxme5eTexLGp7pZpmqhkpTQP2R3N5Wzyq9` | `C9d7mDRzp8fs4HghPxKhnCnN2Gq22z4PbnydW1vJX9Sw` | `2b4c1e5a…4182` | 534,232,583 | 534,232,599 |
| Matcher | `98US5haoezTb33Z8gVMGtzZ1gzaNp2m8bhGxuUZ4R8nj` | `9kN4YY823Yj2gwGHRXsE4xbZtfiEKhkfDwGnRXaAfuGL` | `763e3465…90bc` | 534,232,651 | 534,232,667 |
| Vault | `8ZFJLsg3EWmcgsPvfNiz9iDochN49pLmTL9648Pu6tL1` | `8hsEmNJBbaZXRV4txZZPwSZrW8JsZddNsVaSZ3aXZUfy` | `abffc019…ec4e2` | 534,232,719 | 534,232,734 |
| Fee splitter | `4Ax46hZd5giezYv76v1cEP1wVWNZpiewi2wyvyNzeMtS` | `6jQYK6XYqCmu3NAc4Zf6uZUPdCr8T2yjZWfazjfG9kaX` | `d004c6c8…6bee` | 534,232,782 | 534,232,802 |
| FEED | `JA24MriUTRK3EuQS6ecAETwZv5dDg5PkiNTB8fuAbrDr` | `2huvAYjhFgVYeq3Pcx4aT8635UbK59dVfiaE9a3HTcoS` | `af94dae3…b7d1` | 534,232,850 | 534,232,869 |
| Launch | `6CT9jddYSUeKZd3Zf14girMe3Mh93qmwsdvkJTCMpwZb` | `7AnmZg1XKjVZ2NdwTDxw3LWcUpmgkjHVQPWUg2hvKsrs` | `0507efff…6e9a` | 534,232,913 | 534,232,928 |

Full hashes are in [VERIFY.md](VERIFY.md). Deployment and authority-removal signatures are in the manifest under `signatures`.

### Build inputs

| Input | Version |
| --- | --- |
| [Percolator Lean](https://github.com/aeyakovenko/percolator-lean) | `f8be70ef709181b0b70277810abb4c8492057e35` |
| [lean-svm](https://github.com/aeyakovenko/lean-svm) | `3a065765105f62de10a5e573ae94706f78873771` |
| Lean | 4.36.0 |
| Build configuration digest | `fa226fb6ecccad1137524c7403f073347878840b44ce644a106ec03bd85b6907` |

### Compiled identities

These addresses are compiled into the programs and cannot change.

| Item | Address | Note |
| --- | --- | --- |
| Quote mint | `4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU` | Circle's Devnet USDC, 6 decimals, has a freeze authority |
| DEX | `9sZFUM4fqGScFC25cFjSz7n6crQt3C8j2ogiAVUoGZKs` | Core DEX account, `allowFreeze` 1 |
| Treasury owner | `2512yELjMQ8DkbbZvBoVN9P2wbBWxj1TVfSVYs1Gyqd1` | Receives curve fees and 20 % of trading fees |
| FEED publisher | `EzmWYnb5S2WXM1m8LrSBTG6ByVm6zJd3tLUxYwDedcmA` | Signs price observations |
| Signed cluster | `EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG` | Devnet genesis, bound into every observation |
| Observation quote | `EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v` | Mainnet USDC |
| Venue 1 | `whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc` | Orca Whirlpools |
| Venue 2 | `CAMMCzo5YL8w4VFF8KVHrK22GGUsp5VTaW7grrKgrWqK` | Raydium CLMM |
| Venue 3 | `LBUZKhRxPF3XUpBCjp4YzTKgLccjZhTSDM9YuVaPwxo` | Meteora DLMM |

### Accounts created after deployment

Recorded in the [bring-up record](../protocol/devnet/releases/2026-12-18-curve-first-1-bringup.json) with their setup signatures.

| Item | Address | Note |
| --- | --- | --- |
| DEX vault | `7GntPPsGmk8hp8XvWbsy9YVCCC7g9TsboVqBocHUiFmF` | Core PDA `["dvlt", dex]`, holds all market collateral |
| Treasury token account | `DyTYKRu1b8CBhLYHXMaRg6kxbotfhaMhLrnY4AnPjdyn` | Associated token account of the treasury owner; any plain token account of the owner is accepted |
| Address lookup table | `cJC7b49E6Y8vUAWH6z4HM25q2r23shybu7sGY9KBqbP` | Frozen. Holds 11 keys shared by Graduate and Claim: System, Token, Rent sysvar, Core, Oracle Adapter, Vault, Matcher, fee splitter, quote mint, DEX, DEX vault. No transaction loads all of them (table below) |

Transactions the client builds with this table, as serialized with one signature (asserted by the client tests):

| Transaction | Bytes of 1,232 | Keys loaded from the table |
| --- | --- | --- |
| Aggregate + Graduate | 837 | 10 (all but the fee splitter, which is no account of Graduate) |
| Claim, 20 accounts | 717 | 8 |
| Claim, 22 accounts (`--with-legs`, without the preparation instructions) | 783 | 8 |

The sizes of the Launch LiteSVM tests (299 and 341 bytes for Graduate) come from a test table that holds every eligible address and do not apply to this table.

The executables embed no `security.txt`; the contact is in [SECURITY.md](../SECURITY.md). How each published file relates to the commit the release was built from is recorded in [PROVENANCE.md](PROVENANCE.md).
