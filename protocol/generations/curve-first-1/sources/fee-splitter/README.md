<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Fee splitter

Settles the trading fees of a market. Each market's immutable `rewardRecipient` is a PDA of this program; anyone cranks it; it claims the market's accrued Core trading fees and pays `floor(fee × 2,000 / 10,000)` to a token account of the compiled treasury owner and the rest into the capital of the curve's vault portfolio, raising the value of each LP share without minting any. Source: [`FeeSplitter.lean`](FeeSplitter.lean). Program id on Devnet: `4Ax46hZd5giezYv76v1cEP1wVWNZpiewi2wyvyNzeMtS`. No state account, no administrator, no key, no configuration: the treasury owner and the Vault program id are compiled in from `generation.json` by [`splitter-constants.mjs`](splitter-constants.mjs).

## Instruction

`Crank` (op 0), data `[0, bump]` (the bump of the recipient PDA, stored in the curve at offset 11), 11 accounts, all distinct: market (W), vault, recipient PDA `["fees", market, vault]`, escrow token account (W) (`["sesc", curve]` of the Launch), treasury token account (W), DEX (W), vault portfolio (W), quote mint, DEX vault (W), SPL Token, Core. With nothing accrued it succeeds and moves nothing. Errors 800 to 809: [docs/ERRORS.md](../../../../../docs/ERRORS.md).

## Invariants the code enforces

- The two parts add up to the claimed fee; the treasury part is exactly the floor of 20 % (proved at source-definition level).
- Funds go only to a plain quote token account of the compiled treasury owner and to the vault portfolio of a vault owned by the compiled Vault program and bound to the market.
- After a successful crank the market's accrued reward is zero (proved at source-semantics level, `crank_clears_reward`).
- A failure after either claim rolls back the whole crank (tested).

## Known limits

- The kernel run witnesses of the two source-semantics theorems are not machine-checked (`FeeSplitterRunWitness.lean`, optional); non-vacuity rests on the LiteSVM tests and the rehearsal ([docs/PROOFS.md](../../../../../docs/PROOFS.md)).
- A queued vault withdrawal is capped at its request-time snapshot, integer payouts can stay equal through rounding, and with only dead shares the credit belongs to no LP.
- Fees accrued before a crank can be partly captured by a deposit made just before it ([docs/SPECIFICATION.md](../../../../../docs/SPECIFICATION.md) §8).

## Proof and test files

`FeeSplitterProofs.lean` (definition and model), `FeeSplitterSource.lean` (source semantics), `FeeSplitterSanity.lean` (witnesses and negative controls), `FeeSplitterAudit.lean` (statement audit), `FeeSplitterRunWitness.lean` (optional). LiteSVM tests: [`fee_splitter_tests.rs`](fee_splitter_tests.rs), run by [`test.sh`](test.sh) or `../../build.sh --test`; [`observations.mjs`](observations.mjs) turns their log lines into JSON.
