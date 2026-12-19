<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Protocol specification

| | |
| --- | --- |
| Generation | `curve-first-1` |
| Cluster | Solana Devnet |
| Addresses | [DEPLOYMENTS.md](DEPLOYMENTS.md) |
| Reference | [ACCOUNTS.md](ACCOUNTS.md), [ERRORS.md](ERRORS.md), generated from the source |

Every number in this document is compiled into the programs from the build input [`generation.json`](../protocol/generations/curve-first-1/generation.json) unless stated otherwise.

Amounts are in atoms. The quote token (Devnet USDC) and the LP share token both have 6 decimals: 1 USDC = 1,000,000 atoms, 1 share = 1,000,000 atoms. Division rounds down unless the text says "rounded up".

## 1. Programs

| Program | Origin | Role |
| --- | --- | --- |
| Launch | PerpUp, Lean | Bonding curve per Mainnet token mint; single-transaction migration into a market; LP claims after migration |
| FEED | PerpUp, Lean | Stores price observations signed by the compiled publisher key; aggregates two venues into a market price feed |
| Fee splitter | PerpUp, Lean | Settles each market's trading fees: 20 % to the treasury, 80 % into LP capital |
| Core | Percolator Lean, unmodified | Perpetual-futures engine: DEX, markets, portfolios, margin, liquidation, wind-down, resolution |
| Vault | Percolator Lean, unmodified | LP vault: shares against a Core portfolio that takes the other side of trades |
| Matcher | Percolator Lean, unmodified | Oracle-based AMM matcher quoting against the vault |
| Oracle Adapter | Percolator Lean, unmodified | Moves a Pyth-layout price feed into a Core market's mark |

None of the seven programs has an administrator, an upgrade authority, a pause switch or a configuration instruction. The addresses each program trusts (the other programs, the DEX, the quote mint, the treasury owner, the FEED publisher) are compiled in.

Outside the programs: token listing in any front end, venue and depth qualification (§5), and the operation of the price publisher.

## 2. Curve lifecycle

A curve is identified by the Mainnet token mint it is about. Its address is the Launch PDA `["curv", mint]`, so there is **at most one curve per mint** in this generation.

```
          Open ──buy reaching the target──▶ Frozen ──Graduate──▶ Graduated
           ▲  │                              │
           │  └─────────Graduate (at target)─┼──────────────────▶
           └──────Reopen (600 s after freeze)┘
```

| Phase (byte 8) | Buy | Sell | Reopen | Graduate | Claim |
| --- | --- | --- | --- | --- | --- |
| 0 Open | yes, until the reserve reaches the target | yes | no | only at the target (after a reopen) | no |
| 1 Frozen | no | no | after 600 s | yes | no |
| 2 Graduated | no | no | no | no | yes |

### 2.1 Open (op 0)

Anyone opens the curve of any mint; the payer signs and pays the rent of three accounts: the curve (288 bytes), its share mint `["shar", curve]` (an SPL mint whose mint authority is the curve, no freeze authority, 6 decimals) and its escrow `["escr", curve]` (a quote token account owned by the curve). The opener gains no rights. The virtual reserves start at 9,500 USDC (`virtualQuote` 9,500,000,000) and 2,000,000 shares (`virtualShares` 2,000,000,000,000). Opening fails if the curve address is already in use.

### 2.2 Buy (op 1)

Data `[1, amount u64, minimumShares u64]`. The buyer sends at most `amount` quote atoms:

- `budget = amount × 10,000 / 10,095`; `spend = min(budget, target − reserve)`, so the purchase that reaches the target is capped at the remaining amount;
- `fee = ceil(spend × 95 / 10,000)` (the 0.95 % curve fee), paid to the treasury token account;
- `shares = spend × vShares / (vQuote + spend)`, minted to the buyer; refused below `minimumShares` (903);
- `vQuote += spend`, `vShares −= shares`, `reserve += spend`; `spend` goes to the escrow.

The **target** is 500 USDC net of the curve fee (`500,000,000` atoms). The purchase that makes `reserve = target` freezes the curve (phase 1, `frozenAt` = cluster unix time), except after a reopen (§2.5).

A 12-account form of op 1 carries three FEED accounts; after a reopen it is the only purchase that freezes the curve again, and only with valid price evidence (§3).

### 2.3 Sell (op 3)

Data `[3, shares u64, minimumQuote u64, flags u8]`, allowed while the curve is Open. `output = shares × vQuote / (vShares + shares)`; the sale of the **last outstanding share takes the whole reserve**, so no reserve is stranded. `fee = min(ceil(output × 95 / 10,000), output − 1)` when `output > 0` and `fee = 0` when `output = 0`, paid to the treasury; `net = output − fee` to the seller; refused below `minimumQuote`. A sale whose net is zero is refused (911) unless flag bit 0 is set, in which case the shares are burned for nothing on purpose.

### 2.4 Freeze

A frozen curve refuses Buy and Sell until Graduate or Reopen. The freeze is meant to be short: Graduate is callable by anyone as soon as fresh price evidence exists.

### 2.5 Reopen (op 5)

One account, the curve. Permissionless, moves no funds. Allowed once `Clock.unix_timestamp ≥ frozenAt + 600`; before that it fails with 909. It sets the phase to Open and the `reopened` flag. After a reopen, a buy that reaches the target without evidence does not freeze the curve; the curve then stays Open at the target (buys are refused because the reserve is full, sales work) until someone graduates it or buys the last amount with valid evidence (12-account Buy), which freezes it again. The 600 seconds are measured in cluster time, not slots.

## 3. Graduation (op 6)

Graduate is one instruction with 27 accounts, sent by anyone together with FEED's Aggregate in one version-0 transaction (an address lookup table holds 11 keys shared by Graduate and Claim, of which this transaction loads 10: the fee splitter program is no account of Graduate; see [DEPLOYMENTS.md](DEPLOYMENTS.md)). It requires the curve to be Open or Frozen with `reserve = target` and **price evidence**:

- two FEED evidence records of this mint from **different venues**, each written by FEED (so signed by the compiled publisher key), with a positive price at most 10^12, a signed Devnet slot at most 150 slots old, and a Mainnet observation at most 60 s old and at most 30 s ahead of the cluster clock;
- the two prices agree within 1 % (100 bps) of the lower one;
- the FEED market feed `["mfed", mint]` is the aggregate of exactly these two records as they stand, published at most 60 s ago, with confidence within 5 % of price, and its price agrees with the mean of the two within 1 %.

Graduate then, in the same transaction and against the unmodified upstream programs: creates the market, adapter state, vault, vault portfolio, matcher context, vault receipt and vault fee account at Launch PDAs of the curve; creates the Core market at the evidence mean, with the market's `rewardRecipient` set to the fee splitter PDA `["fees", market, vault]`; creates the splitter's escrow `["sesc", curve]`; initialises the adapter, the vault and the matcher; deposits the whole escrow (the target) into the vault for the curve's receipt; and sets the phase to Graduated. The Vault keeps 1,000 shares of the first deposit as dead shares (upstream rule), so the curve's receipt holds `target − 1,000` shares.

Market parameters compiled into Graduate: initial margin 3,334 bps, maintenance margin 1,667 bps, liquidation fee 50 bps, **trading fee 30 bps**, maximum mark move 75 bps per price update, `exitWindow` 10 slots (stored in the market account; Core at the pin does not read it), **staleness limit 2,667 slots**, funding off (`fundingCfg` 0, adapter funding 0), open-interest and matcher caps derived from notional caps (44,444,444; 33,333,333 inventory; 5,555,555 per fill, quote atoms) at the migration price. Matcher: base spread 15 bps, reduce-only spread 3 bps, maximum skew 18 bps, impact 10 bps. Vault: no lockup, no withdrawal delay, no deposit cap, minimum deposit 1 USDC.

Graduate has no deadline and no fee. If price evidence never arrives, the curve stays frozen and can be reopened (§2.5).

## 4. Fees

| Fee | Rate | Charged on | Goes to |
| --- | --- | --- | --- |
| Curve fee | 0.95 % (95 bps) | every Buy (on top of the spend, rounded up) and every Sell (out of the output, rounded up, never the whole output) | the treasury token account |
| Trading fee | 30 bps | the opening side of each trade, by unmodified Core; for a trade against the vault both opening sides pay, closing is free | the market's accrued reward, then the fee splitter |
| Splitter share | 2,000 / 8,000 bps | each Crank of the accrued reward | `floor(fee × 2,000 / 10,000)` to the treasury token account; the rest deposited into the vault portfolio's capital (LP capital) |

There is no migration fee and no fee on claims. The treasury is any classic SPL token account of the quote mint whose owner is the compiled treasury owner `2512yELjMQ8DkbbZvBoVN9P2wbBWxj1TVfSVYs1Gyqd1`, initialised, not frozen, without delegate or close authority. Because anyone can create such an account, the treasury owner cannot block buys, sales, cranks or claims by closing its account.

**Fee splitter Crank** (op 0, 11 accounts, data `[0, bump]`): anyone may call it; it claims the market's whole accrued reward from Core and pays it out as above in the same instruction; with nothing accrued it succeeds and moves nothing. The deposit raises the vault's capital without minting shares, so it raises the value of each LP share, except as noted under §8. Every Claim cranks first.

## 5. Admission

Admission is **not enforced by any program**. Anyone can open a curve for any mint. What the programs enforce is the price evidence at migration (§3). The publisher signs observations only for mints that pass its admission rule (at least two registered venues and 15,000 USD of pool depth across them, recorded in `generation.json` `terms.admission`); PerpUp's app lists only such curves. A curve for a mint the publisher does not observe can be opened, bought, sold, frozen and reopened, but cannot graduate.

FEED's venue registry (compiled): 1 Orca Whirlpools, 2 Raydium CLMM, 3 Meteora DLMM. Each signed observation names the Mainnet DEX program that owns the pool, which must be the venue's.

## 6. FEED

**Observe** (op 0, 5 accounts): the instruction immediately before it must be an Ed25519 signature check of the 256-byte observation message by the compiled publisher `EzmWYnb5S2WXM1m8LrSBTG6ByVm6zJd3tLUxYwDedcmA`. The message binds the Devnet genesis hash, the FEED program id, the base mint, the quote mint (Mainnet USDC) and decimals, the venue id and its DEX program, the pool, the price (quote per whole base token, E6), the confidence, the Mainnet slot and unix time of the observation, and the Devnet slot read when signing. Anyone may relay a signed observation. FEED writes the record `["ev" + venue, mint]` only with a strictly newer Mainnet time for the same pool, a confidence within 5 % of price, and fresh times.

**Aggregate** (op 1, 6 accounts): two fresh records of one mint from different venues and pools, agreeing within 1 %, are written into the market feed `["mfed", mint]` in the Pyth `PriceUpdateV2` layout that the upstream Oracle Adapter and Matcher read: price is the mean (rounded down), confidence the larger confidence plus half the spread, publish time the older observation time. Repeating the same aggregate is a no-op; otherwise the publish time must advance.

## 7. Staleness and wind-down

The market's mark is updated only through the Oracle Adapter from FEED's market feed, which only the publisher's signed observations move. If no new mark arrives, the market's `lastOracleSlot` ages. Once the current slot exceeds `lastOracleSlot + 2,667`, **anyone** may start the wind-down (Core op 14 StartWindDown); before that it fails with Core 105. Wind-down is irreversible. Then, with every step permissionless:

1. ClearDeadLeg (Core op 13) for every portfolio with an open leg in the market (a side and a raw basis above zero), including the vault portfolio; it settles each such leg at the frozen mark without a fresh price. Core refuses it on a flat leg (Core 121).
2. ResolveMarket (Core op 16) once open interest, basis and active legs are zero. Core enforces no waiting time between the steps: the market's `exitWindow` field is reserved and unused at the pinned commit.
3. ClaimResolved (Core op 17) for each portfolio with residual PnL (Core 125 means it was already settled; both are final).
4. Fee splitter Crank, then each LP's Claim (§8). A drained resolved market may be closed by anyone (Core op 19) once its accrued reward is zero; claims continue to work after that.

2,667 slots are about ten minutes at 225 ms per slot; at slower slots it takes longer, and no slot count can bound the wall-clock time. The derivation is in `generation.json` `terms.slotBasis`.

## 8. Claims (op 7)

After graduation a holder redeems LP shares: data `[7, shares u64, minimumQuote u64, flags u8]`, 20 accounts, or 22 when the vault holds a position (the matcher context and market feed added). With a position the upstream Vault also requires that the vault's leg was refreshed in the slot of the claim (Core RefreshLeg) and, while the market is Active, that the mark equals the feed price, so the reliable construction puts the leg refresh, and in an Active market an Oracle Adapter crank before it, into the same transaction ahead of the claim (the Adapter refuses a market in wind-down, where the Vault asks for no feed). By default the [client](../client/README.md) builds the 20-account form only and refuses while the vault holds a position; its `--with-legs` option builds the 22-account Claim alone, without the preparation ([EXITS.md](EXITS.md) C). The Launch first settles the market's accrued trading fees through the fee splitter (unless the market is closed), then burns `shares` and withdraws `burned × receiptShares / supply` vault shares (the last holder withdraws the whole receipt) through the Vault's instant WithdrawVault, paid to the holder at `floor(vaultShares × capital / totalShares)`. A claim that would redeem or pay nothing is refused (911) unless flag bit 0 is set. There is no claim deadline.

**Claims are limited by open positions.** While the vault portfolio holds a position, a paying withdrawal must leave its initial margin at or below one fifth of its remaining equity (free capital plus locked maintenance margin): the Vault refuses it otherwise (Vault 510 `imCapExceeded`). Before that check Core refuses a payout above the free capital (Core 108 `insufficientFunds`) and one that leaves the equity below the initial margin (Core 107 `insufficientMargin`). In an Active market the withdrawal also needs the mark to equal a feed at most 60 s old (Vault 509 `spotDiverged`, Adapter 300 `feedStale`), so it depends on a recent publisher observation. Earlier holders can claim while five times the initial margin stays behind. A smaller or closed net position of the vault, more capital in the vault, or wind-down and resolution (§7) may allow later claims, each still subject to the remaining equity and the free capital; none of them guarantees a payout. Positive PnL of the vault that is not yet capital is not part of a claim's payout. The conditions and codes are listed in [EXITS.md](EXITS.md) C. This is the behaviour of the unmodified Vault and Core.

**Fees accrued before a crank.** Trading fees sit outside the vault's share value until the splitter is cranked. A deposit into the vault placed just before a crank therefore receives part of the fees accrued earlier (in a measurement, a deposit as large as the pool received half of the LP part). Anyone can crank at any time, and every claim cranks first; the remaining effect is a known limit of this generation.

## 9. Non-goals

- No deadlines, expiry or refunds. Selling back to the curve is the exit before migration.
- No lock periods or bonuses, and no cap on the number of curves.
- No administrator and no upgrade.
- No program-enforced admission.
- No migration between generations. A position exits through the programs of its own generation.

## 10. Versioning

A generation is a set of immutable programs with its own name, program ids and release manifest. Protocol changes ship as a new generation and are recorded in [CHANGELOG.md](../CHANGELOG.md). Releases of this repository that change only documentation, tooling or tests never change the programs of a released generation.
