<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# FEED

The price-evidence program. It stores Ed25519-signed observations of Mainnet pools, one record per (mint, venue), and derives from two fresh records of different venues the market feed in the Pyth `PriceUpdateV2` layout that the unmodified Oracle Adapter and Matcher read. Source: [`Feed.lean`](Feed.lean). Program id on Devnet: `JA24MriUTRK3EuQS6ecAETwZv5dDg5PkiNTB8fuAbrDr`. No administrator and no runtime configuration: the publisher key, quote mint and decimals, cluster genesis hash, venue registry and freshness, agreement and confidence bounds are compiled in by [`feed-constants.mjs`](feed-constants.mjs).

## Trust

FEED trusts one publisher key, `EzmWYnb5S2WXM1m8LrSBTG6ByVm6zJd3tLUxYwDedcmA`, operated by PerpUp. FEED enforces that a record holds exactly what that key signed for this cluster, this program, this mint, the compiled quote token and a registered venue, that it is fresh and newer than what the record held, and that the market feed comes from two such records in one instruction. It cannot check that the publisher read the pool honestly. See [docs/TRUST.md](../../../../../docs/TRUST.md).

## Instructions

| Op | Name | Accounts | Data | Effect |
| --- | --- | --- | --- | --- |
| 0 | Observe | payer (W,S), record (W), Instructions sysvar, System, Rent | `[0]` | The previous instruction must be a one-signature Ed25519 check of the 256-byte observation by the publisher. Creates `["ev" + venue u16, mint]` on first use, then accepts only a strictly newer observation of the same pool |
| 1 | Aggregate | payer (W,S), market feed (W), record A, record B, System, Rent | `[1]` | Two fresh records of one mint, different venues and pools, agreeing within 1 %: writes `["mfed", mint]` with the mean price, widened confidence and the older observation time; the same aggregate again is a no-op |

Anyone may relay a signed observation or call Aggregate. Message and account layouts: [docs/ACCOUNTS.md](../../../../../docs/ACCOUNTS.md). Errors 1000 to 1015: [docs/ERRORS.md](../../../../../docs/ERRORS.md).

## Invariants the code enforces

- Only the compiled publisher's signature over the exact message, for this cluster's genesis and this program id, can write a record.
- Records only move forward in Mainnet observation time; a market feed's publish time only advances.
- Prices are positive and at most upstream's maximum; confidence is within 5 % of price for observations and the aggregate.
- Signed Devnet slots and Mainnet observation times must be fresh (bounds in [docs/SPECIFICATION.md](../../../../../docs/SPECIFICATION.md) §3).

## Known limits

- The 10 proofs in [`FeedProofs.lean`](FeedProofs.lean) are about source definitions (aggregation arithmetic, seed tags, layouts); signer binding and monotonicity of the handlers are tested in [`feed_tests.rs`](feed_tests.rs), not proved.
- Rotating the publisher means a new FEED build under a new program id, that is a new generation.

## Build and test

Built by `../../build.sh` in the same identity profile as the Launch and the splitter. [`test.sh`](test.sh) runs the FEED and Launch LiteSVM tests on the draft build's executables in a copy of upstream's `svm-runner` with LiteSVM's `precompiles` feature ([`runner/Cargo.lock`](runner/Cargo.lock)).
