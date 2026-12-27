<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Trust model

What the programs guarantee on their own, what they depend on, and what happens when a dependency fails. Addresses are in [DEPLOYMENTS.md](DEPLOYMENTS.md).

## Next version, not deployed

[Its source](../protocol/generations/g0004/README.md) is in this repository. Limits of it:

**Locked shares have no date.** In the client a redemption is all or nothing by default. If the pool cannot pay all of it, nothing is locked. Whoever allows shares to be locked has no date for those shares. A settlement can take only free capital and must leave five times the initial margin in the pool. While the pool holds a position, this can keep the locked shares waiting.

The theorem `locked_shares_wait` ([The pool's shares](../protocol/generations/g0004/README.md#the-pools-shares)) shows how long the wait can last. It starts from a state satisfying `Waiting`. Core's books are in order, the vault covers what they owe and holds fewer than 2^64 − 1 atoms, the market is active with a nonzero price and no funding, and the pool holds one position with locked margin. A refresh would change nothing. For every positive interval between price updates and every number of slots, provided the present slot, that number and one interval add up to less than 2^64, there is a run lasting at least that many slots. Only Core's price updates run, each repeating the same price. The trader keeps the position, nobody deposits and nobody takes over the pool's side. At the end a refresh succeeds and changes nothing. Every settlement satisfying the entry conditions of `Asked`, including that no ordinary share is left, is refused if the Wrapper reads the locked margin that Core's refresh leaves (`Reads`). That it reads this margin is a premise. The theorem gives such a run. It does not say that locked shares always wait.

Four things end the wait in the harness suite [`lp/wait.rs`](../protocol/generations/g0004/harness/tests/lp/wait.rs), which tests them and does not prove them:

- the trader closes the position;
- another trader takes the pool's side, while the first keeps the position;
- a deposit that is large enough;
- nobody updates the price until the market can be wound down and is resolved.

**Runtime assumptions and other limits.** The proofs are about the Lean source of the programs and a model of the Solana runtime. They rely on these points or do not cover them:

- **Addresses do not collide.** Where a theorem needs it, it assumes that different seed bytes under the same program never give the same address, across the bump values considered. The theorems name those bytes.
- **The validator keeps its rules.** Only the program that currently owns an account can change its data directly. Only the program that an address is derived for can first sign for it, and a program it calls can pass that signature on. A failed transaction changes nothing in the protocol's accounts. Its fee is still paid, and a durable nonce can still advance.
- **An unused reservation can lose its rent.** Until its market is resolved, anybody can pay into the market's buffer or insurance. One atom there is enough: Core then refuses to close the market under the conditions of `closes_iff_empty`. That the rent and what was paid in stay there for good is read from the programs, not proved. No money of a curve or a pool is in it, and the pool can start with another number.
- **The freeze authority of the quote token can freeze accounts.** A frozen account can neither send nor receive. Some instructions then fail. Others go through and the payment stays owed. Where the destination can be chosen, another usable account can receive it. A frozen vault stops a full curve from starting its market and every payment through that vault.

## Generation 3

What the Generation 3 programs do not cover, and whom you rely on. Devnet with test USDC. No program has an upgrade authority.

| Limit | What it means |
| --- | --- |
| Trading limit and short-term deposits | Short-term deposits can raise trading limits and leave remaining LPs carrying more price risk. |
| Locked shares | Part of a withdrawal can stay locked until the pool can settle it. There is no deadline. |
| Burning shares | If all shares of a filling curve are burned outside the Curve program, anyone can move the remaining reserve into the curve’s fee account. |
| Empty pools | Once a pool has no shares left, including locked shares, it cannot accept new deposits in this version. |
| Cancelling a request | Cancellation depends on price availability and market status. Owners can cancel any pending request after 411,429 slots. See “When can you not cancel?” in the [Wrapper README](../protocol/generations/g0003/sources/wrapper/README.md). |
| Price publisher | One key signs both price reports on Devnet. FEED checks signature, age and agreement. It cannot know whether the publisher read the market correctly. |
| Trades and the age of a price | Priced requests and market openings accept timestamps from 60 seconds behind to 30 seconds ahead. Trades can use older prices. |
| Trading costs | The trading charge and the price spread are set in the programs. No theorem bounds them. |
| Register operator | The operator sets new curve terms, proposes, cancels and activates releases after the stored notice, which is zero seconds on Devnet, recommends markets and nominates a successor. |
| Quote token | Circle can freeze accounts of Devnet USDC. A transfer from or to a frozen account fails. |
| Proofs | They cover Lean functions and models. The compiler, the Solana runtime and the Token program are assumed to work as specified. |
| Review | AI-assisted review, no external audit. |

## Generation 1

Use only test funds. The five program upgrades are disabled. The single publisher still selects and signs both observations. A faulty or compromised publisher can misprice a market. The keeper must maintain each market inside its 2,667-slot window. A lapse can lead to permanent wind-down.

Depositing or redeeming just before a price update can shift gains or losses between LPs. A tiny open position can delay locked payouts. Even a small balance can keep a curve in its tier. Rent calculations assume a threshold of 1.0 or 2.0. Review the [G1 specification](../protocol/generations/g0001/SPEC.md) before relying on any particular exit.

The following sections describe the earlier experimental generation.

## Summary

| Component | Trusted for | If it fails |
| --- | --- | --- |
| PerpUp programs (Launch, FEED, fee splitter) | Correct custody and accounting | No upgrade path. A fix is a new generation; exits of the old one stay callable |
| Percolator Lean programs | Margin, liquidation, vault accounting, wind-down | Same: immutable, upstream's behaviour including any defect |
| Price publisher (one key) | Honest, live prices | False prices can migrate a curve or move a mark; a stopped publisher halts migration and marks, and markets can then be wound down |
| Quote token issuer | Not freezing protocol accounts | Transfers involving a frozen account fail; no program-level remedy |
| lean-svm compiler | Translating source to bytecode faithfully | Proved source properties may not hold for the executable |
| Solana runtime and cluster | Execution, Ed25519 precompile, sysvars, liveness | Out of scope of any program |

## What needs no trust

- **Immutability.** None of the programs has an upgrade authority. The three PerpUp programs have no administrator, pause or parameter instruction; Launch configures each market's Percolator accounts once, at graduation, as the curve's PDA. [VERIFY.md](VERIFY.md) shows how to check the deployed bytes and the missing authority.
- **Permissionless operation.** Open, Buy, Sell, Reopen, the fee splitter Crank, StartWindDown, ClearDeadLeg, ResolveMarket, ClaimResolved and Claim need no PerpUp key. The [client](../client/README.md) sends each of them from any wallet through any RPC endpoint.
- **Fixed destinations.** Every transfer in the three PerpUp programs goes to an account the code checks: curve fees and the treasury share to a token account of the compiled treasury owner, LP capital into the vault portfolio of the curve's own vault. Sell and Claim require the signer's authority to burn the shares; the quote destination is chosen by the caller, and the client uses the signer's associated token account. This is established by review and by tests that substitute accounts and observe the refusal. It is not proved: Graduate's CPI chain and the account bindings are outside the proofs ([PROOFS.md](PROOFS.md)).
- **The treasury cannot block exits.** The programs accept any plain quote token account owned by the treasury owner, and anyone can create one. Closing a treasury account does not stop buys, sales, cranks or claims.

## Price publisher

A Devnet program cannot read Mainnet accounts. Prices are Mainnet pool observations signed by one key, compiled into FEED and operated by PerpUp.

FEED enforces:

- a record holds exactly what that key signed for this cluster, this program, this mint, Mainnet USDC as quote and a registered venue;
- the observation is fresh and newer than the stored one, with confidence within 5 % of price;
- a market feed is built from two such records of different venues and pools that agree within 1 %.

FEED cannot enforce that the publisher read the pool honestly, that the pool is the one named, that the price is not inverted, or that the two pools are economically independent. "Two venues" means two pools on two DEX programs, observed and signed by one party.

| Failure | Effect | Recovery |
| --- | --- | --- |
| Key signs false prices | A curve can migrate at a false price. A market's mark can move by at most 0.75 % per update, which can trigger liquidations | None in the affected generation |
| Publisher stops | No curve migrates. Markets receive no marks | Frozen curves reopen after 600 s and holders sell ([EXITS.md](EXITS.md) A). After 2,667 slots anyone winds a market down and LPs claim (EXITS.md B) |

The publisher's selection, validation, aggregation and signing policy is in [`publisher/`](../protocol/generations/curve-first-1/publisher/README.md). Publishing the code does not prove that the operator runs it. The admission rule (two venues, 15,000 USD of depth) is publisher policy, not a program rule.

## Quote token

The quote token is Circle's Devnet USDC, which has a freeze authority. The DEX is initialised with `allowFreeze = 1`. The SPL Token program refuses every transfer from or to a frozen account:

| Frozen account | Blocked |
| --- | --- |
| DEX vault | Deposits, withdrawals, claims and wind-down payouts of every market |
| Curve escrow | Buy, Sell and Graduate of that curve |
| Treasury token account | Buy, Sell, Crank and Claim using it; another account of the treasury owner works unless frozen too |
| Holder account | That holder's claim into it |

This table is derived from the source and has not been exercised.

## Proofs and compiler

Each Lean proof states a property of a model, of a source definition or of the program source under lean-svm's semantics ([PROOFS.md](PROOFS.md) names the level). Nothing is proved about the executables. The lean-svm compiler is not verified; `--certify` is upstream's lowering certification, not a proof about a given executable. What can be checked independently is that the source builds to the deployed bytes ([VERIFY.md](VERIFY.md)). Scope and exclusions: [PROOFS.md](PROOFS.md).

## Upstream programs

Core, Vault, Matcher and Oracle Adapter are Percolator Lean at the pinned commit, unmodified. Their executables equal upstream's certified digests and the release build replays upstream's proofs. Margin, liquidation, wind-down, resolution and vault accounting are upstream's behaviour.

## Known limits

- **Claims are limited by open positions.** While the vault portfolio holds a position, five times its initial margin stays in the vault, in an active market a claim needs a market feed at most 60 s old, and the client does not build that claim ([SPECIFICATION.md](SPECIFICATION.md) §8, [EXITS.md](EXITS.md) C).
- **Fee capture before a crank.** A vault deposit placed just before a crank receives part of the fees accrued earlier (§8).
- **Slot-based staleness.** 2,667 slots are about ten minutes at 225 ms per slot and longer at slower slots.
- **Liquidation on an old mark.** Until wind-down starts, Core may liquidate on a mark up to 2,667 slots old.
- **No external audit.** They have had an AI-assisted security review only. The programs are deployed on Devnet only; a Devnet reset removes them.
