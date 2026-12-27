<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Trust model

What the programs guarantee on their own, what they depend on, and what happens when a dependency fails. Addresses are in [DEPLOYMENTS.md](DEPLOYMENTS.md).

## Next version, not deployed

[Its source](../protocol/generations/g0004/README.md) is in this repository. It is in development and under review. It must not be released yet: there is no release build and no keeper ([Not here yet](../protocol/generations/g0004/README.md#not-here-yet)).

### What the next version relies on

| On | For |
| --- | --- |
| Its Register, Curve, Wrapper, Verifier and matcher | Custody and accounting ([sources](../protocol/generations/g0004/README.md)) |
| Upstream Core and OracleAdapter at the pinned commit | Margin, liquidation, wind-down, resolution and the market's mark ([build](../protocol/generations/g0004/README.md#build-and-test)) |
| The released FEED, unchanged | Prices ([FEED](../protocol/generations/g0003/sources/feed/README.md#can-an-old-price-be-used-against-me); [the publisher's key](#generation-3)) |
| The quote token and its issuer | Token balances; the issuer can freeze accounts ([frozen accounts](../protocol/generations/g0004/README.md#suites-for-the-wait-the-freeze-and-the-deposit)) |
| A Solana node, your own or public | Leaving without a PerpUp service ([exits](../protocol/generations/g0004/README.md#getting-out-with-a-key-and-a-public-node)) |

### What is proved for it

The theorems are about Lean source and models, under a model of the Solana runtime. None is about the compiled programs. Each holds under the premises stated with it.

About the programs (accepted runs, or what a run may order):

- A market start takes the recorded reserve out of the curve's escrow into the pool's capital and the buffer into the market's buffer, if the Curve's handover runs as called: `graduate_joined` ([Proved](../protocol/generations/g0004/README.md#proved)).
- In a history of accepted Curve instructions, a curve hands its reserve over at most once: `hands_over_once` ([Proved](../protocol/generations/g0004/README.md#proved)).
- A reserved market serves only its own coin and curve: `serves_own_curve` ([Proved](../protocol/generations/g0004/README.md#proved)).
- An unused reservation can be closed after the market's staleness bound if buffer and insurance are empty: `closes_iff_empty`, `reserved_closes` ([Proved](../protocol/generations/g0004/README.md#proved)).
- Shares minted for a deposit are worth at most their cost, and a redemption does not lower what each remaining share had: `deposited_fair`, `no_dilution` ([The pool's shares](../protocol/generations/g0004/README.md#the-pools-shares)).
- A request orders exactly the amount it names: `deposit_takes`, `redeem_takes` ([The pool's shares](../protocol/generations/g0004/README.md#the-pools-shares)).
- A payout to a holder or user is ordered only to an account of the person entitled to it, under the premises per instruction: `paid_or_owed` ([The pool's shares](../protocol/generations/g0004/README.md#the-pools-shares)).
- After a history of the listed pool instructions, the release escrow covers what settled lots are due: `history_covered` ([The pool's shares](../protocol/generations/g0004/README.md#the-pools-shares)).
- An accepted portfolio assertion means that the selected conditions hold: `accepted_holds` ([A trade bound to a portfolio](../protocol/generations/g0004/README.md#a-trade-bound-to-a-portfolio)).
- The Verifier calls a pool empty only with no share in circulation, locked, waiting or owed: `emptied_on_chain` ([A new curve](../protocol/generations/g0004/README.md#a-new-curve-after-an-emptied-pool)).
- For every instruction of Wrapper, Verifier, Register and Curve, the accepted run is that of its function, from the state the model's loader makes ([From the loader](../protocol/generations/g0004/README.md#from-the-loader-to-a-function)).

About models and rules:

- Register: a release waits its notice, and a market record's bindings never change: `th10_notice`, `th6_bindings_never_change` ([model](../protocol/generations/g0004/sources/register/proofs/RegisterModel.lean)).
- Matcher: a fill that reduces the pool is always quoted, and no quote is better for the taker than the mark: `reduce_always_quoted`, `mark_or_better`. These are about the quoting rule ([matcher proofs](../protocol/generations/g0004/sources/matcher/README.md#proofs-proofs)).

### What is assumed for it

- A called program runs as its Lean source says, on the accounts it was given ([What is assumed](../protocol/generations/g0004/README.md#what-is-assumed)).
- Core's calls in the fee settlement, a deposit of a cost and a payment leave the pool's margin, position and unpaid gain as they were ([What is assumed](../protocol/generations/g0004/README.md#what-is-assumed)).
- The validator's loader makes the state of the model, and the input is within its size limit ([What is assumed](../protocol/generations/g0004/README.md#what-is-assumed)).
- The Token program keeps account lengths and moves and mints the ordered amounts (`Exact`); the System program creates a new lot as `Zeroes` states ([premises](../protocol/generations/g0004/README.md#the-pools-shares)).
- Different seed bytes under one program do not give the same address, across the bumps considered ([Conditions](../protocol/generations/g0004/README.md#proved)).
- The validator keeps its rules: only the owning program changes an account's data directly; only the program an address is derived for can first sign for it, and a program it calls can pass that signature on; a failed transaction changes nothing in the protocol's accounts, though its fee is paid and a durable nonce can advance.
- The lean-svm compiler translates the source faithfully. `--certify` is not a proof about a given binary ([Proofs and compiler](#proofs-and-compiler)).

### What is only tested

Harness runs with the built programs; they show the run states and nothing else ([What is checked](../protocol/generations/g0004/README.md#what-is-checked-and-how)).

- What ends the wait of locked shares: the trader closes, another trader takes the pool's side, a large enough deposit, or nobody updates the price until the market is resolved ([`lp/wait.rs`](../protocol/generations/g0004/harness/tests/lp/wait.rs)).
- What a frozen account blocks ([`frozen.rs`](../protocol/generations/g0004/harness/tests/frozen.rs)).
- Leaving one market in different orders ([`orders.rs`](../protocol/generations/g0004/harness/tests/orders.rs)).
- Exits with a key and a node ([`exits`](../protocol/generations/g0004/harness/tests/exits.rs)); part of them against the public Devnet node ([run](../protocol/generations/g0004/README.md#run-against-the-public-devnet-node)).
- That a failed graduation leaves nothing behind, and that strangers cannot block one ([Not proved](../protocol/generations/g0004/README.md#proved), [`graduation`](../protocol/generations/g0004/harness/tests/graduation.rs)).

**Not run:** an adapter without a quote feed; the custom, Chainlink and Switchboard formats; against a real node, the command line of the exits with `--send`, and its commands for the holdings that no listing showed ([run](../protocol/generations/g0004/README.md#run-against-the-public-devnet-node)).

### Its limits

**Pool shares**

- A deposit is at risk as a whole. The pool is the other side of its traders, and nothing limits what many price moves add up to short of the pool's money. The money held back against margin protects the order of withdrawals, not their amount ([reserve](../protocol/generations/g0004/sources/wrapper/PerpUpG0004/Wrapper/LpMath.lean)).
- The buffer is not a promised amount. Before the resolution Core takes from it what a losing trader cannot pay ([pool values](../protocol/generations/g0004/README.md#the-pools-shares)).
- Locked shares have no date. In the client a redemption is all or nothing by default. If you allow locking, settlement can take only free capital and must leave five times the initial margin in the pool. A trader who keeps a position, with no deposit and nobody taking over the pool's side, can hold them for any number of slots while prices arrive: `locked_shares_wait`, under its premises and within the 64-bit clock. It does not say that locked shares always wait ([theorem](../protocol/generations/g0004/README.md#the-pools-shares)).
  The theorem starts from `Waiting`: Core's books are in order, the vault covers what they owe and holds fewer than 2^64 − 1 atoms, the market is active with a nonzero price and no funding, the pool holds one position with locked margin, and a refresh would change nothing. That the Wrapper reads the locked margin which Core's refresh leaves is a premise (`Reads`).
- A position of the pool can grow in value until it ties up all free money. Redemptions then lock, and their settlement waits until the position is smaller, a large enough deposit brings free money or the market ends ([matcher limits](../protocol/generations/g0004/sources/matcher/README.md#limits), [pool shares](../protocol/generations/g0004/README.md#the-pools-shares)).
- While the mark is still moving to a new price, a pool with a position values nothing. The client says roughly how many price steps that takes. A recommendation does not require the mark to equal the price ([Verifier](../protocol/generations/g0004/sources/verifier/PerpUpG0004/Verifier/Operating.lean)).
- A redemption in a running market gives up the leaver's part of the pool's unpaid gain, which the holder can bound, and of the market's buffer, which the pool gets only at the resolution. The client shows the two apart ([pool values](../protocol/generations/g0004/client/pool-values.mjs)).
- Whoever redeems every share of a running market, or settles the last locked shares, gives up the whole buffer. After the resolution it goes to the treasury. A small rest of shares avoids that; `lastShares` suggests one and blocks nothing ([pool values](../protocol/generations/g0004/client/pool-values.mjs)). While the rest exists the pool takes joiners, at a price that includes the buffer.
- `RecoverOrphan`, sent by anyone once the market is resolved or gone and no share or request exists, books all free money of the pool for the treasury, to be paid by `ClaimFees`, including unpaid gain that leavers gave up and the pool's four fifths of unsettled fees ([source](../protocol/generations/g0004/sources/wrapper/PerpUpG0004/Wrapper/LpSettle.lean)).
- A share that nobody redeems, also one sent to the share escrow as a gift, keeps the pool from being empty, so the coin gets no new curve until the market is resolved or a later release supersedes it ([A new curve](../protocol/generations/g0004/README.md#a-new-curve-after-an-emptied-pool)).
- If the share supply of an open curve is zero, for example after holders burned their shares, anyone can move the recorded reserve into the curve's fee escrow: `reset_pays` ([Proved](../protocol/generations/g0004/README.md#proved), [no signature](../protocol/generations/g0004/sources/curve/PerpUpG0004/Curve/Reset.lean)). A sweep pays it to the treasury ([source](../protocol/generations/g0004/sources/curve/PerpUpG0004/Curve/Sweep.lean)).

**Trading**

- The last mark stays in use until it is older than 9,000 slots. After a pause of price updates a trader can open on it, while no redemption can be priced ([matcher limits](../protocol/generations/g0004/sources/matcher/README.md#limits)).
- A price known before the mark reaches it can be traded on against the pool ([matcher limits](../protocol/generations/g0004/sources/matcher/README.md#limits)).
- A close that would add to the pool goes up to twice the pool's capacity, and can be refused, above all after a strong price rise ([matcher limits](../protocol/generations/g0004/sources/matcher/README.md#limits)).
- The matcher's other limits: its bounds hold per quote and not for the position over time; the "only reduce" exemption can be used to get in; its working values are not calibrated ([matcher](../protocol/generations/g0004/sources/matcher/README.md#limits)).
- Two accounts that trade against each other can fill Core's market ceiling and, with no funding, hold it for the price of their margin and one fee each. Every fill that would add contracts to the market is then refused. No principal moves, but the pool earns nothing from it ([graduation](../protocol/generations/g0004/README.md#graduation-in-two-steps)).
- One portfolio assertion does not bind the filled quantity; two around a trade bind it except where Core's rounding hides a difference on a cut side. They do not state the fill price or that Core changes nothing else ([assertions](../protocol/generations/g0004/README.md#a-trade-bound-to-a-portfolio)).

**Market start**

- A stranger's payment into a market's insurance pot, which has no key, keeps the market from being closed, and with it the rent of its reservation ([`closes_iff_empty`](../protocol/generations/g0004/README.md#proved)).
- An unused reservation can lose its rent. Until its market is resolved, anybody can pay into its buffer or insurance, and one atom is enough for Core to refuse the close. That the rent, the market's number and the money then stay for good is read from the sources, not proved. No money of a curve or a pool is in it, and the pool can start with another number ([Still open](../protocol/generations/g0004/README.md#proved), `closes_iff_empty`).

**Frozen accounts**

- A frozen account can neither send nor receive. A frozen vault stops the graduation, every payment into or out of Core and every instruction that has to settle fees or take the buffer. A frozen treasury account blocks claims and sweeps into that account only. Where you can name the destination, another usable account serves; a delivery that cannot reach its account stays owed ([what `frozen.rs` finds](../protocol/generations/g0004/README.md#suites-for-the-wait-the-freeze-and-the-deposit)).

**Client**

- A node can restrict listing accounts, or leave accounts out without saying so ([exits](../protocol/generations/g0004/README.md#getting-out-with-a-key-and-a-public-node)).
- For a pool that cannot pay its loss, the client reads the pool's portfolio only and does not see whether a trader's portfolio needs liquidation ([pool shares](../protocol/generations/g0004/README.md#the-pools-shares)).

### Who keeps which rights

No program of this version is deployed, so no program or upgrade authority exists to check.

| Who | Right |
| --- | --- |
| Register operator | Sets the target and fee of curves opened later, proposes, cancels and activates releases after the stored notice, recommends markets and names a successor ([governance](../protocol/generations/g0004/sources/register/PerpUpG0004/Register/Governance.lean), [releases](../protocol/generations/g0004/sources/register/PerpUpG0004/Register/Release.lean), [markets](../protocol/generations/g0004/sources/register/PerpUpG0004/Register/Market.lean)). A curve keeps the terms it was opened with ([`Open`](../protocol/generations/g0004/sources/curve/PerpUpG0004/Curve/Open.lean)) |
| Bootstrap key | Initializes the Register once and names the first operator ([source](../protocol/generations/g0004/sources/register/PerpUpG0004/Register/Governance.lean)) |
| Price publisher | Signs the prices the FEED accepts ([FEED](../protocol/generations/g0003/sources/feed/README.md)) |
| Quote token issuer | Freezes accounts, if the token has a freeze authority ([`frozen.rs`](../protocol/generations/g0004/harness/tests/frozen.rs)) |
| Treasury owner, compiled in | Receives a fifth of the reward pot, what a sweep or `RecoverOrphan` moves, and the buffer that no holder is left to receive. The Wrapper asks no signature of it ([fees](../protocol/generations/g0004/sources/wrapper/PerpUpG0004/Wrapper/LpFees.lean), [sweep](../protocol/generations/g0004/sources/curve/PerpUpG0004/Curve/Sweep.lean)) |
| Nobody | The matcher has no owner, update or pause ([matcher](../protocol/generations/g0004/sources/matcher/README.md#instructions)); the pool has no pause ([pool shares](../protocol/generations/g0004/README.md#the-pools-shares)) |

The Register accepts a release only if its Wrapper, Verifier, FEED and listed components have no upgrade authority. This check does not cover the Register and the Curve themselves ([source](../protocol/generations/g0004/sources/register/PerpUpG0004/Register/Release.lean)).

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
