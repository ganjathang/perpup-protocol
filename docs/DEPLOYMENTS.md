<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Deployments

PerpUp runs on Solana Devnet with test USDC. Use Generation 3 for new markets. For an existing position, match its program IDs to the original generation.

| Generation | Release | Cluster | Deployed | Status |
| --- | --- | --- | --- | --- |
| [Generation 3](#generation-3) | v0.3.0-alpha | Solana Devnet | 24 December 2026 | Current · Live, immutable |
| [Generation 2](#generation-2) | v0.2.1-alpha | Solana Devnet | 20 December 2026 | Earlier · Live, immutable |
| [Generation 1](#generation-1) | v0.2.0-alpha | Solana Devnet | 19 December 2026 | Earlier · Live, immutable |
| [`curve-first-1`](#curve-first-1) | v0.2-alpha | Solana Devnet | 17 December 2026 | Historical · Immutable |

## Generation 3

The [Devnet release manifest](../protocol/devnet/releases/2026-12-24-g0003-devnet.json) records the genesis hash (`EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG`), identities, upstream revisions and SHA-256 digests for all eight immutable Generation 3 executables. All programs are owned by `BPFLoaderUpgradeab1e11111111111111111111111` and have no upgrade authority. A second endpoint confirmed all eight executables at finalized slot `536418413`.

To check a binary, compare the SHA-256 of the program dump with its row below, or let [ProofTab](https://github.com/ganjathang/perpup-labs/blob/main/prooftab/README.md) compare them in your browser. To check the source properties, see the [Generation 3 Lean proofs](PROOFS.md#generation-3).

| Program | Devnet address | SHA-256 | Bytes | Deployed slot | Authority removed |
| --- | --- | --- | ---: | ---: | ---: |
| Curve | [3vr7e4dosDtbgv5cVcjXxpRahiVz9NCeqmnYNZaJJuP5](https://explorer.solana.com/address/3vr7e4dosDtbgv5cVcjXxpRahiVz9NCeqmnYNZaJJuP5?cluster=devnet) | `373a5a638e8d47af57eabfec2cf241fb5893fe373b10d8f43713505b6b70b7d3` | 119,472 | 536416847 | 536416861 |
| Wrapper | [24uNuMySbzzCcGYgvggMA9GB7MUnYKVdVF6CH4yJbhhb](https://explorer.solana.com/address/24uNuMySbzzCcGYgvggMA9GB7MUnYKVdVF6CH4yJbhhb?cluster=devnet) | `a3c0607a914297a0a70c11791b7ff287829818603908d4416e0ec320359f954a` | 131,144 | 536417050 | 536417069 |
| Verifier | [AS2rB8yYwqCRJRHFxgFCwuqSxneQ5zcytFN7PjVmyzmJ](https://explorer.solana.com/address/AS2rB8yYwqCRJRHFxgFCwuqSxneQ5zcytFN7PjVmyzmJ?cluster=devnet) | `60591de229e86d4d646fe289db0b7d467520a0599a28adcbb02fa4db9ffab073` | 39,864 | 536416979 | 536416995 |
| FEED | [DcY23VYvDFq5QXZBjJmZZSLZGs91H5MvFGvVxQa7QmmQ](https://explorer.solana.com/address/DcY23VYvDFq5QXZBjJmZZSLZGs91H5MvFGvVxQa7QmmQ?cluster=devnet) | `59d99f1c5f2c4bd31d4fe5a05275956db7940fb5d9bbb354be68c66d8847c8d9` | 34,608 | 536416908 | 536416926 |
| Register | [9PQ11TUAEJoPyfbqzMWq4PCWcRHncaQm3BQGLMy8SsC9](https://explorer.solana.com/address/9PQ11TUAEJoPyfbqzMWq4PCWcRHncaQm3BQGLMy8SsC9?cluster=devnet) | `25d3608c48c580f44418df526f4aace73f599799a8310ae16a64c54f0a72bbb2` | 47,176 | 536416779 | 536416794 |
| Core | [5K8nJxdXfWCfa7rz5QnwkaZKJv6qzLfDgGp9127M5W18](https://explorer.solana.com/address/5K8nJxdXfWCfa7rz5QnwkaZKJv6qzLfDgGp9127M5W18?cluster=devnet) | `c44e5ed24ab302b1e97f4c4afcffcf7ba5ecc5442bed11ed55ecaf4ec8c69038` | 133,512 | 536417120 | 536417138 |
| Matcher | [BF8KE3S1ZgnLy6L2XuQPZR2WKiYb8KFoXeCNREAfChFs](https://explorer.solana.com/address/BF8KE3S1ZgnLy6L2XuQPZR2WKiYb8KFoXeCNREAfChFs?cluster=devnet) | `0778a6a7720023d9ee0dafdce98eb563f93c1e87178a86da812c8b22f79a7628` | 35,688 | 536417287 | 536417304 |
| Oracle Adapter | [3cu8J1AfYqSwYuLhtZtZaQjZtDVSGhzmKBdWGBAjvbnb](https://explorer.solana.com/address/3cu8J1AfYqSwYuLhtZtZaQjZtDVSGhzmKBdWGBAjvbnb?cluster=devnet) | `de4f3ee09a929fd57ae4181b1d57826694dd56b7b185d367f42ca1164956970d` | 25,032 | 536417190 | 536417208 |

### Build inputs and compiled identities

| Item | Value |
| --- | --- |
| [Percolator Lean](https://github.com/aeyakovenko/percolator-lean) | `6655750bab025f10365ccdbc0953364709e09d12` |
| [lean-svm](https://github.com/aeyakovenko/lean-svm) | `82b05a6123e7655fecdeae77a544747364f3cfad` |
| Lean | `4.36.0` |
| Source commit | `39b7c3de5049875e42bb155da5bb22c7060711b0` |
| Quote mint | `4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU` |
| Treasury owner | `DYHDNYHRgpo27i1wBwKNnesxXhb1z6augqeaZ8oMehtv` |
| FEED publisher | `GSB5J8McL2s73NN3zo1QxBUSY4HM1uur7TxFkvZsNdcZ` |
| Lookup table | `5osUtFDorNPZcxwFGQfrp8QB1xCFdBhBDjDAPkkZ2qQ4` (frozen, 13 keys) |

The [bring-up record](../protocol/devnet/releases/2026-12-24-g0003-bringup.json) has the setup signatures.

To build all eight programs from source and compare them with the chain, follow [VERIFY.md](VERIFY.md#rebuild-and-compare).

## Generation 2

The [Devnet release manifest](../protocol/devnet/releases/2026-12-20-g0002-devnet.json) records the genesis hash (`EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG`), identities, upstream revisions and SHA-256 digests for all five immutable Generation 2 executables. All programs are owned by `BPFLoaderUpgradeab1e11111111111111111111111` and have no upgrade authority. A second endpoint confirmed all five executables at finalized slot `535048373`.

From the repository root with Node.js 24, run

```sh
node client/perpup-g2.mjs info --deployment protocol/devnet/releases/2026-12-20-g0002-devnet.json
```

The client checks the Devnet endpoint's genesis hash and prints the addresses from the manifest. No wallet is needed. Open an Explorer link below to compare the program data address and upgrade authority with the manifest.

To check a binary, compare the SHA-256 of the program dump with its row below. To check the source properties, see the [Generation 2 Lean proofs](PROOFS.md#generation-2).

| Program | Devnet address | SHA-256 | Bytes | Deployed slot | Authority removed |
| --- | --- | --- | ---: | ---: | ---: |
| Core | [HckNq8nFADzLS5t5yY69MM4pvkLR7TTtSfWZ7TVHigTt](https://explorer.solana.com/address/HckNq8nFADzLS5t5yY69MM4pvkLR7TTtSfWZ7TVHigTt?cluster=devnet) | `1b99d31301c271454a60f0da5349f8bd7eb402424d2311d9a653433ec76169c7` | 113,992 | 535039606 | 535039620 |
| Adapter | [9yCcG6uB13RG5LhJhnJaEf3VURhZwbUg64ewFRHhYjFK](https://explorer.solana.com/address/9yCcG6uB13RG5LhJhnJaEf3VURhZwbUg64ewFRHhYjFK?cluster=devnet) | `63d0b133bfbc4d688cad680e520b0a2bdc82116b404998290cb38c8d2390faa4` | 25,072 | 535039668 | 535039686 |
| Matcher | [3PDDstG97PoCNY3xrfRfuo5GSLiKb87ionPK989W6FBM](https://explorer.solana.com/address/3PDDstG97PoCNY3xrfRfuo5GSLiKb87ionPK989W6FBM?cluster=devnet) | `2a227b137fe15f0bbadd12fe8c1175fd8eca1bf997227d48914905dc0479286c` | 35,392 | 535039740 | 535039756 |
| FEED v2 | [J1bFNZb6rSKv885tyF63SjZUqAnNHe5yF2bpguSU1doy](https://explorer.solana.com/address/J1bFNZb6rSKv885tyF63SjZUqAnNHe5yF2bpguSU1doy?cluster=devnet) | `5c7a3952aa4dde5b3a71f7acb79444cecd6a673473d1191c6b017319d75ee808` | 27,648 | 535048284 | 535048301 |
| Launch v2 | [2bg2RCeWSURhjnr74g7Vp9stUSnTmA1UifCNtnq9emie](https://explorer.solana.com/address/2bg2RCeWSURhjnr74g7Vp9stUSnTmA1UifCNtnq9emie?cluster=devnet) | `0e56ca2bc8bdba097560ef316c8438e0dc91d2b5da2ce8c935303281ca977ea9` | 134,360 | 535048349 | 535048365 |

### Build inputs and compiled identities

| Item | Value |
| --- | --- |
| [Percolator Lean](https://github.com/aeyakovenko/percolator-lean) | `32532530dbee5b96c6a50c11729ad4c57f9c7412` |
| [lean-svm](https://github.com/aeyakovenko/lean-svm) | `be6aa017592af6034a825c413d400ad4cb792c9a` |
| Lean | `4.36.0` |
| Source commit | `d1dc697cf17180292c413369ab7943010e684aef` |
| Quote mint | `4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU` (Circle Devnet USDC, 6 decimals, has freeze authority) |
| DEX | `9jM8jmo3MMynhTn7wyAJydQPfq7bYx9YkWdDkpDJJsWn` |
| DEX vault PDA | `7whUnr322eTh4pdKYTLvve5oSoD3YmF2Ub3QpTN2rC3T` |
| Treasury owner | `DYHDNYHRgpo27i1wBwKNnesxXhb1z6augqeaZ8oMehtv` |
| FEED publisher | `8nHu8hQCTzQqiT5Yx42K5kPAS5FK7eGdwXamtSHpZZm` |

## Generation 1

The [Devnet release input](../protocol/devnet/releases/2026-12-19-g0001-devnet.json) records the genesis hash (`EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG`), identities, upstream revisions and SHA-256 digests for all five executables. All programs are owned by `BPFLoaderUpgradeab1e11111111111111111111111` and have no upgrade authority. Check live on Devnet with `node tools/verify/verify-g1-devnet.mjs` (pass `--elf-dir DIR` to compare local build files). See [build and replay](PROOFS.md#generation-1).

| Program | Devnet address | SHA-256 | Bytes | Deployed slot | Authority removed |
| --- | --- | --- | ---: | ---: | ---: |
| Core | [Hrw6sDYcvDthirkZ35TAQtZcSx8nsLwNE5FgT6o1grY5](https://explorer.solana.com/address/Hrw6sDYcvDthirkZ35TAQtZcSx8nsLwNE5FgT6o1grY5?cluster=devnet) | `29e0447831e17df0678305b6eb41f262b9768aeead363989d574a16d30d6d25f` | 113,584 | 534820675 | 534820797 |
| Adapter | [C3TcSMTQE3jexbb4XMN8fzvxGHFDgvACnqZbbtr7rSeC](https://explorer.solana.com/address/C3TcSMTQE3jexbb4XMN8fzvxGHFDgvACnqZbbtr7rSeC?cluster=devnet) | `63d0b133bfbc4d688cad680e520b0a2bdc82116b404998290cb38c8d2390faa4` | 25,072 | 534821105 | 534821200 |
| Matcher | [CCn2RaUX75GMpT19y42jKPVxntFCmdz2oN74oCG7aHRz](https://explorer.solana.com/address/CCn2RaUX75GMpT19y42jKPVxntFCmdz2oN74oCG7aHRz?cluster=devnet) | `2a227b137fe15f0bbadd12fe8c1175fd8eca1bf997227d48914905dc0479286c` | 35,392 | 534821456 | 534821535 |
| FEED | [SoQcJwFnFSPoLpJ6LYqQRSK5tc1nxCYqmwGfTXxMnux](https://explorer.solana.com/address/SoQcJwFnFSPoLpJ6LYqQRSK5tc1nxCYqmwGfTXxMnux?cluster=devnet) | `db41df1bd7666b4b2636c3f53d27ea7c5fa619f85c0be62f7c6febad6987abb4` | 17,848 | 534821891 | 534821974 |
| Launch | [HaajrpGpYrQ6h73exH3d5acXVMf6VVLmLRtQ4aS5juHS](https://explorer.solana.com/address/HaajrpGpYrQ6h73exH3d5acXVMf6VVLmLRtQ4aS5juHS?cluster=devnet) | `1c08c86708b606daab854537a110fb8d89b8f3d0bfdd943844dfa858c46c152d` | 109,752 | 534822320 | 534823925 |

### Build inputs and compiled identities

| Item | Value |
| --- | --- |
| [Percolator Lean](https://github.com/aeyakovenko/percolator-lean) | `7bc56732ce90baa74456ec210df8f95dc397211b` |
| [lean-svm](https://github.com/aeyakovenko/lean-svm) | `82342d340737e13de9ced95acc818248f1bba08d` |
| Lean | `4.36.0` |
| Quote mint | `4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU` (Circle Devnet USDC, 6 decimals, has freeze authority) |
| DEX | `aniXDYsDUsexrEEQZaSJYBQxn2c4PfLtHPBAZwrDRJ1` |
| DEX vault PDA | `AXKoayRLfFp5yaEPZ44N3nnHsCgYRE7RC7pLpXCnh9m9` |
| Treasury owner | `E4KqGiLm4d2KUa7ixFbdeqoQM49rrx9CZojeuqa7K2vU` |
| FEED publisher | `7RARRfrbfmDCqaFm6rAqQUABm1tUPL6KGYJY9SQMfaZA` |

### Reproduce the Generation 1 local draft

<details>
<summary>Show local build commands</summary>

Set `UPSTREAM` to a clean, built checkout of Percolator Lean (`7bc56732ce90baa74456ec210df8f95dc397211b`). See the [Launch build](../protocol/generations/g0001/sources/launch/README.md) and [FEED build](../protocol/generations/g0001/sources/feed/README.md). The following example uses public synthetic identities for local replay. Never fund or deploy these addresses.

```sh
export LEAN_SVM_DIR="$UPSTREAM/.lake/packages/lean-svm"
src=protocol/generations/g0001/sources
OUT="$(mktemp -d)"
export CORE_ID=11111111111111111111111111111112
export FEED_ID=11111111111111111111111111111113
export LAUNCH_ID=5jKh25biPsnrmLWXXuqKNH2Q67j69T4Q7Zew5c8wJKaV
export QUOTE_MINT=4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU
export FEED_ELF="$OUT/perpup_feed.so" LAUNCH_ELF="$OUT/launch.so"
cat > "$OUT/draft.json" <<EOF
{
  "cluster": "devnet",
  "genesisHash": "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG",
  "quoteMint": "$QUOTE_MINT",
  "identities": {
    "CORE_PROGRAM": "$CORE_ID",
    "FEED_PROGRAM": "$FEED_ID",
    "MATCHER_PROGRAM": "11111111111111111111111111111114",
    "ADAPTER_PROGRAM": "11111111111111111111111111111115",
    "DEX": "11111111111111111111111111111116",
    "TREASURY_OWNER": "11111111111111111111111111111117"
  }
}
EOF
bash "$src/feed/build-feed.sh" "$UPSTREAM" "$OUT" draft
bash "$src/launch/build-launch.sh" "$OUT/draft.json" "$LAUNCH_ELF"
```

Continue in the same shell with the [draft replay commands](../conformance/README.md#generation-1-draft-cases).

</details>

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
