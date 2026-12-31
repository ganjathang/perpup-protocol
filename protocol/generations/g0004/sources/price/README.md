<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# The pool price program (draft)

A program with no authority that anybody may call. It keeps one price account per market source, in the record
layout that the Wrapper, the Adapter and the Verifier read in a price account of the FEED. Three sources:

| Source | Price | `Init` | `Refresh` |
| --- | --- | --- | --- |
| One pool, quote USDC | the ratio of the reserves net of what the pool holds for others, the square of a stored root, or the stored price of the active bin | 0 | 2 |
| Two pools: coin / wSOL and wSOL / USDC | the product of the two | 1 | 3 |
| The Pyth push account of SOL or of JUP, full verification | the published price, its publish time carried over | 4 | 5 |

A pool is a Raydium AMM v4 pool, a Raydium CPMM pool, an Orca Whirlpool, a PumpSwap pool, a Meteora DLMM pool, a
Raydium CLMM pool or a Meteora DAMM v2 pool, its **venue**: 0, 1, 2, 3, 4, 5 or 6, one byte per pool in the price account (233 and 234). `Init` takes it from the data (bytes 2 and 3; 4 to 7 are 0, the first
two of them the [least depths](#the-least-depth)), `Refresh` from the account. The two pools of one source may differ in
it. A venue only decides how a pool is read; everything after it is the same.

**The second pool of two is one of the cluster's listed pools, by address** (error 1017 otherwise). On Mainnet they are
Raydium AMM v4
`58oQChx4yWmvKdwLLZzBi4ChoCc2fqCUWBkwMihLYQo2`, Orca Whirlpool `Czfq3xZZDmsdGdUyrNLtRhGc47cXcZtLG4crryfu44zE` and
Raydium CLMM `3ucNos4NbumPLZNWztqGHNFFgkHeRMBQAVemeeomsUxv`. The first pool is still anybody's choice, within the rules below.

**One build is for one cluster.** [`../clusters.json`](../clusters.json) names, for Mainnet and for Devnet, every
venue's program, the quote mint, the listed pools and the Pyth accounts; the build generates `Ids.lean` and the client's
`price-cluster.mjs` from it (`PERPUP_CLUSTER`, `mainnet` if unset) and refuses a cluster with a missing or an unknown
entry. Only the listed pools may be empty: Devnet has none, so there a source is one pool against USDC, or Pyth. The
components carry the cluster's name in `cluster.log`, and the release checks take Mainnet's only.

**Accounts.** A pool takes four places, whatever its venue: the pool, two vaults and the LP mint. Behind them stands
one shared place for an account that both pools of a source may need: PumpSwap's configuration, named once however many
of the pools are its. A Whirlpool has no LP
mint: its fourth place holds its `Oracle` at `Init`, if it has adaptive fees, and is not read otherwise. A place that
is not used is not read (a DLMM pool has the bin array of its active bin in the fourth place, and its two vaults are
not read), and the venues in the price account, not the caller, decide which those are. Its account
may be any that the instruction does not name elsewhere; the client takes programs that the packet names anyway: the
price program, then Compute Budget, then the Token program.

The price is in USDC millionths per `10^unit` whole tokens (`unit` from -9 to 18). The feed id is the base mint.
For Pyth the base mint names the source: mint, feed id and push account (shard 0) are compiled in,
and no other combination is served.
`PerpUpG0004/Price/Program.lean` lists accounts and data, `Layout.lean` the 304 bytes of the price account.

**State.** Draft: compiled with certification, tested in the simulator, statements proved in Lean ([Proved](#proved)),
no identity frozen, nothing deployed. The FEED is unchanged.

## The sampling rule of a pool source

`M` is a follower of the pool's price. A look (`Refresh`) keeps a pending value, slot and time.

1. More than `gapSlots` since the pending look: the look becomes pending, the run starts again, nothing is published.
2. The pending look has not rested for `restSlots` slots and `restSeconds` seconds: a look closer to `M`, or as close
   and lower, replaces its value. Its slot and time stay.
3. Otherwise a sample: the closer of the pending value and the look, `M` if they lie on opposite sides of `M`. `M`
   moves there by at most `capBps`. The look becomes pending with its own slot and time. `M` is never set to the spot.
4. A sample publishes `M` from the `nMin`-th of a run. A new account first needs `nInit` samples in a row that the
   cap did not cut.

The confidence is the gap between the look and `M`, at least `confFloorBps` and at most `confCapBps` of `M`.

The sampling parameters are in the price account and fixed at `Init`. The tests use `restSlots` 16, `restSeconds` 4,
`gapSlots` 150, `capBps` 50, `nMin` 4, `nInit` 90, floor 5, cap 500. These are proposals.

**Calls of one slot.** Within an interval the result does not depend on their order. The call that completes a sample
does: `M` then differs by at most the smaller of |pending - `M`| and `capBps` of `M`, and lies between `M` and the
pending value either way.

## Settled

A flag at 296 for a consumer that lets positions grow. **Nothing here depends on it:** publication, price and
confidence are the same with and without it, and reducing, closing and exits must not read it.

- The gap (240) is the distance of the last sample's **value** from `M`, not capped. After a restart it is the look's own.
  The value is the nearer of the pending value and the look, or `M` if they lie on opposite sides. So the gap is 0 after
  a sample that the cap did not cut, even if the pool stood far from `M` at that very look.
- Not settled: a new account; a restart; more than 150 slots without a sample; a gap above 1 % of `M`.
- Settled again: with the 8th sample in a row (280) after that, of a seeded account.
- It is as of the last look. A consumer checks the age of the publication as well.
- A Pyth record is settled once refreshed.

**What a consumer may conclude:** `M` has caught up with the samples taken. By the rule above the last 8 or more had
values within 1 % of `M`, without a long silence between them. **What it may not conclude:** that the pool's present
price is near `M`, or that it was at the last look. A pool that is far away at every second look stays settled (see the
replays). A consumer that lets positions grow and needs the present price near `M` has to compare the two itself. The
published confidence is the distance of the publishing look from `M`, but only up to `confCapBps`.

| Constant (`Constants.lean`) | Proposed | Reason |
| --- | --- | --- |
| `SETTLE_GAP_BPS` | 100 | two full steps of the cap; far above one quiet interval (the recorded hour stays within 28 basis points) |
| `SETTLE_SAMPLES` | 8 | twice `nMin`, about half a minute at a look every 4 s |
| `SETTLE_SILENCE_SLOTS` | 150 | about half a minute at 0.216 s a slot, below the 286 slots after which consumers refuse a price |

Final values follow the measuring week.

## A limit: who looked

The program sees only the looks it is sent. It cannot tell whether anybody else looked, or what the pool did between
two looks: if every look comes from one caller, price and flag say what that caller's looks showed. `run` (12) counts
the spaced samples and 248 the slots that they cover, so that a page or a consumer can judge.

## The least depth

A look can ask a least depth of the pool and of the hop pool: an exponent `k` below 64, `2^k` raw units of that
pool's quote (USDC; wSOL for the first pool of a hop), 0 for none. The two are kept at 235 and 236 for the life of the
account, and **`Init` takes 0 only** (bytes 4 and 5 of its data, error 1001 otherwise): no price account of this program
asks a least depth, and no look is refused for how little quote a pool holds beyond what the venue's own reading
requires. The comparison stays in the program (error 1016), and the harness holds it on records into which an exponent
is written.

**The figure is the quote found at the pool's price at that moment, on every exchange.** It is not the cost of moving the
price, and it is no promise that the money stays: providers can withdraw it.

| Venue | Measured as |
| --- | --- |
| Raydium AMM v4, CPMM, PumpSwap | the quote that the pool holds for itself: the vault less what is owed out of it. A virtual quote amount does not count |
| Meteora DAMM v2, one range (fee modes 0 and 1) | what can be sold out of the range from the present root: `liquidity x (root - lowest) / 2^128` of the second token, `liquidity x (highest - root) / (root x highest)` of the first, from the leading 64 bits of each number, rounded so that the figure is never above it. The amounts that the pool keeps can be more, and are no depth |
| Meteora DAMM v2, compounding (fee mode 2) | the amount of the quote that the pool keeps for swaps (680 or 688), fees apart: with the other amount it is what the price is made of |
| Meteora DLMM | what the active bin and its neighbour on the quote's side hold of the quote for a swap, limit orders included: the bin above for the first token, below for the second. Further bins are not counted, so it is small beside the reserves of other venues |
| Orca Whirlpool, Raydium CLMM | what the active liquidity gives at the current price, `liquidity x root` or `liquidity / root` (the virtual quote), compared with the minimum exactly, neither rounded mantissas nor a division. Never the vaults, which hold positions that are not active and uncollected fees. A position one tick spacing wide holds a small part of it |

The program compares a figure: the amount itself where the depth is an amount that it reads, a power of two never above
it for the first token of a Whirlpool or a CLMM pool (exactly the amount's own power of two) and for the one range of a
DAMM v2 pool (at times one power lower). `quoteDepth` and the `depth` of `poolPrice` are that figure, so a minimum is met
exactly where they reach it; what stands there is `quoteAmount`.

`poolPrice` and `quoteDepth` give each pool's depth now, which a page or a reader can show and judge. It says nothing
about who owns the liquidity, how long it stays or what it was between two looks.

## What a consumer gets

| Offset | Field |
| --- | --- |
| 73, 81, 93, 125, 208 | price, confidence, publish time, posted slot, signed slot: where the FEED has them |
| 12, 248 | spaced samples of the run, slots they cover |
| 240, 280, 296 | gap, samples since the flag was lost, settled |
| 216 | the price of the last look as the pools gave it, not capped, in the unit of the published price; for two pools the product. Written at every look, with 224; `Init` writes its first look's. 0 for Pyth |
| 224 | the last look: `slot << 16` (the whole slot below 2^48), and its distance from `M` in basis points, rounded up, at most 65,535. Written at every look, unlike the gap (240), which is that of the last sample; the matcher's `CheckMark` asks for a look of its own slot. 0 for Pyth |
| 256, 264 | what the vaults of the first pool and of the hop pool hold of the quote side, net of what is owed out of them, in USDC millionths (0 with one pool) |
| 272, 274 | burned share of each pool's LP count in basis points: `(LP count - LP mint supply) / LP count` |

Reserves and shares are written at every look. **They are spot values: a change of the pool inside one transaction
shows in them.** A consumer that sizes a market from them needs its own smoothing. 216 holds the price of the last look,
not capped by the sampling rule, in the unit of the published price; its slot is in the upper bits of 224. It is not the
published price, and it moves with any change of a pool inside one transaction. `Init` writes the price of its first
look. A Pyth source has 0 in gap, look, look price, reserves and shares.

No size rule and no loss limit is in this program.

## Reading a price without the program

`client/instructions/pool-price.mjs` gives from the accounts of one read what a look would store (`poolPrice`), with each
pool's depth or the reason why there is no price, and says which pools make a source (`routeAllowed`). It asks for exactly the two vaults where the program reads them. The harness holds
it to the stored prices of the recorded pools, to the unit, and to the program's yes or no for each thing that the
harness finds or makes wrong with a pool, a base mint or a route (`harness/tests/price/client.rs`). The read holds both
vaults of every pool but a DLMM pool, and the LP mint of an AMM v4, CPMM or PumpSwap pool.

The quote is the cluster's (`sources/clusters.json`). `poolPrice` and `initPrice` take `collateral`, Core's stored
collateral mint, and refuse a mint other than that quote: give it wherever a site is at hand.

## Raydium AMM v4, as read here

From the public source (`raydium-io/raydium-amm`) and Mainnet accounts (`harness/fixtures/price_accounts.json`):

- `AmmInfo` is 752 bytes. Its status (offset 0) allows swaps in 1, 6 and 7 (from the open time), and an order book in
  1 and 5. **Only 6, and 7 once open, are served:** there the pool keeps no orders, so no part of its funds is in an
  open orders account.
- The source has no instruction left that places, settles or cancels orders, and its swap computes the reserves as
  the two vault balances minus `need_take_pnl`. A pool made now has no open orders account; older pools name one, and
  those of the fixture pools hold nothing. That the deployed program is this source was not checked.
- Trade fee 25 of 10,000, of which the protocol keeps 12 percent. The program does not use the fee.
- The LP count of the pool minus the LP mint's supply is what was burned: Fartcoin / SOL 99.8 %, RAY / SOL 0.1 %,
  SOL / USDC 0.01 %.
- Which side is the coin differs from pool to pool (Fartcoin / SOL has wSOL as the coin), so both sides are accepted.

## Raydium CPMM, as read here

From the public source (`raydium-io/raydium-cp-swap`) and Mainnet accounts (`harness/fixtures/price_accounts.json`):

- `PoolState` is 637 bytes and begins with `account:PoolState`. Status bit 2 (value 4) of byte 329 stops swaps; a swap
  is refused before the open time (373). Such a pool is not read.
- Each side is the vault's amount less the protocol's (341, 349), the fund's (357, 365) and the creator's fees (397,
  405). A side with nothing left, or with more fees than there are, is not read.
- A vault is a token account of the program that the pool names for that side, SPL Token or Token-2022. The base mint
  may be one of Token-2022; with AMM v4 it is a mint of SPL Token only.
- The LP count (333) includes 100 units that were never minted, so they count as burned. **An emptied pool shows 100 %
  burned:** never show the share without the reserve.

**Refused at `Init`:** a base mint of Token-2022 with a `PermanentDelegate`, because whoever it names could take base
tokens out of the vault and so set the price at other people's expense. No other extension is looked at, but the program
reads at most 8 of them: a mint with more is refused, since nobody can say that the delegate is not behind them. A longer
account or mint of Token-2022 must name its type at byte 165, a vault of SPL Token has exactly 165 bytes, and the base
mint is of the token program that the pool names for its side. An upgrade of the venue's program can change or end
the price.

## Orca Whirlpool, as read here

From the public source (`orca-so/whirlpools`, `programs/whirlpool/src/state/whirlpool.rs` and `oracle.rs`) and Mainnet
accounts (`harness/fixtures/price_accounts.json`, `whirl.*`):

- `Whirlpool` is 653 bytes and begins with `account:Whirlpool`. It stores the square root of the price of the second
  token (B) in the first (A), 64 binary places, at 65 (`sqrt_price`); its liquidity at 49; mints at 101 and 181, vaults
  at 133 and 213, the protocol's fees owed at 85 and 93.
- **Refused:** no active liquidity (49 is 0): a swap of nothing would move the root for nothing.
- The reserve figures are the vaults less the protocol's fees. They say what stands in the pool, not what trades at this
  price, and they hold liquidity providers' uncollected fees. The [least depth](#the-least-depth) is measured
  differently, from the active liquidity. The burned share is 0: positions are not LP tokens.
- A pool whose fee tier (43) is not its tick spacing (41) has adaptive fees and an `Oracle`, which names the time from
  which swaps are open. `Init` asks for it and refuses before that time; the time is written when the pool is made.
- A vault is a token account of SPL Token or Token-2022. A base mint of Token-2022 is taken whatever its extensions:
  the price is stored, not read from a vault.
- An upgrade of Orca's program can change or end the price.

## PumpSwap, as read here

From the public IDL (`pump-fun/pump-public-docs`, `idl/pump_amm.json`) and Mainnet accounts
(`harness/fixtures/price_accounts.json`, `pump.*`):

- A `Pool` begins with `account:Pool`. Its fields reach to 287; pools are 300 or 301 bytes, and anybody can extend one,
  so every length from 287 is read. Base and quote mint at 43 and 75, LP mint 107, vaults 139 and 171, LP count 203,
  `virtual_quote_reserves` (`i128`) 245, protocol fees 271, creator fees 279. The vaults are SPL Token or Token-2022,
  the LP mint Token-2022.
- The price is (quote vault + virtual amount) / base vault. The quote vault also holds the protocol's and the creator's
  fees, so the reserve figure is the quote vault less both, and the program writes the price side as that figure plus
  the **boost** `virtual + fees`, which is refused below 0 or above a word. On the recorded pools without a boost the
  virtual amount is exactly the fees' negative, so price and reserve are of the same amounts.
- **A boosted pool's price partly rests on an amount that nobody can take out, so its depth counts only the real
  money:** the boost enters the price, as people trade at it, and never a depth, at `Init` as at every later look. The
  reserve figure of a first pool is what that pool really holds, valued at the second pool's price: where the second pool
  is a boosted PumpSwap pool, its boost is in that price and so raises the figure.
- `GlobalConfig` `ADyA8hdefvWN2dbGGWFotbzWxrAvLW83WG6QCVXvJKqw`, in the shared place: a look is refused while its
  `disable_flags` (56) stop buying or selling (bit 3 or 4). Creating, depositing and withdrawing stopped do not.
- A base mint with a `PermanentDelegate` is refused, as beside CPMM: the price is read from the vaults.
- **Beside a PumpSwap pool the other pool of a hop is a Whirlpool** (error 1015 otherwise), the listed one. The listed
  CLMM pool would fit too, but by one byte of a transaction, which is no margin.
- An upgrade of PumpSwap's program can change or end the price.

## Meteora DLMM, as read here

From the public IDL (`MeteoraAg/dlmm-sdk`, `idls/dlmm.json`) and Mainnet accounts
(`harness/fixtures/price_accounts.json`, `dlmm.*`):

- `LbPair` is 904 bytes and begins with `account:LbPair`. `active_id` (`i32`) at 76, status 82 (0 is enabled), mints at
  88 (X) and 120 (Y). `BinArray` is 10,136 bytes: its index (`i64`) at 8, its pool at 24, 70 bins of 144 bytes from 56;
  a bin holds `amount_x`, `amount_y` and `price` (`u128`, 64 binary places, Y for one of X).
- The fourth place holds the array of index `floor(active_id / 70)`. The program checks the venue as its owner, its
  kind, its pool and that index; its address is not derived.
- The price is the one that the active bin stores, which on the recorded pools is `(1 + bin step / 10,000)^active_id`.
  It is not computed here.
- **Refused:** a disabled pool; an active bin that holds neither token for a swap; a stored price of 0 or 1.
- What a bin holds for a swap is counted as the SDK counts it: `amount_x` or `amount_y`, and on the side of its limit
  orders (the byte at 140, 0 for bids, which hold Y) the open amount (112) and the processed remainder (128). A pool
  takes limit orders if its `function_type` (35) is 2, or if it is 0 and neither reward names a mint (264, 408);
  otherwise the same bytes of a bin mean something else and are not counted.
- **When the price moves into another array, a look built before is refused.** It is built again from the pool as it
  stands (`binArrayAddress`).
- A pool can name a slot or a time from which swaps are open (816, the kind at 86). `Init` refuses before it; it does
  not come back, so no later look asks. A kind other than 0, a slot, and 1, a time, is refused.
- There are no reserve figures (256 and 264 are 0 for it) and no LP tokens (burned share 0).
- A base mint of Token-2022 is taken whatever its extensions: the price is stored, not read from a vault.
- An upgrade of Meteora's program can change or end the price.

## Raydium CLMM, as read here

From the public source (`raydium-io/raydium-clmm`, `programs/amm/src/states/pool.rs` and the swap instruction) and
Mainnet accounts (`harness/fixtures/price_accounts.json`, `clmm.*`):

- `PoolState` is 1,544 bytes. It begins with the same eight bytes as a CPMM pool, the two accounts having the same name:
  the owner tells them apart. Mints at 73 and 105, vaults at 137 and 169, liquidity at 237, the square root of the price
  at 253, token 1 per token 0, 64 binary places.
- **Refused:** swaps stopped (bit 4 of the byte at 389); the time at 1,080 not yet past; no active liquidity.
- The reserve figures are the vaults less the protocol's (309, 317) and the fund's fees (1,064, 1,072). They hold the
  positions' and the limit orders' tokens too, so they say what stands in the pool, not what trades at this price. The
  [least depth](#the-least-depth) is from the active liquidity, without limit orders. The burned share is 0.
- A base mint of Token-2022 is taken whatever its extensions: the price is stored, not read from a vault.
- An upgrade of Raydium's program can change or end the price.

## Meteora DAMM v2, as read here

From the public IDL and source of the official SDK (`MeteoraAg/damm-v2-sdk`, `src/idl/cp_amm.json`, program 0.2.6),
Meteora's documentation and Mainnet accounts (`harness/fixtures/price_accounts.json`, `dammv2.*`). The program's own
source was not found public, so what it does with these fields rests on these.

- `Pool` is 1,112 bytes. It begins with the same eight bytes as a PumpSwap pool, the two accounts having the same name:
  the owner tells them apart. Mints at 168 and 200, vaults at 232 and 264, liquidity at 360, the range of the square
  root of the price at 424 and 440, the root at 456, token B per token A, 64 binary places.
- The price is the square of the stored root in all three collect fee modes (byte 484): fees in both tokens, in token B
  only, and compounding, where the range is all of `u128` and the root is that of the two amounts' ratio.
- The pool keeps the two amounts that its positions and swaps have, fees apart (680, 688); they are the reserve figures.
  In a compounding pool they are the [depth](#the-least-depth) too. A pool of one range keeps at least what can be sold
  out of it, sometimes more: one recorded SOL / USDC pool stands at the lowest root of its range and keeps 0.98 USDC of
  which nothing can be taken. There the depth is calculated from `liquidity`, root and range, as the SDK does
  (`getAmountAFromLiquidityDelta`, `getAmountBFromLiquidityDelta`).
- **Refused:** a disabled pool (byte 481, which Meteora's operators set); a collect fee mode above 2; a layout (696) other
  than 1, the one that keeps the two amounts; no liquidity; a root at or beyond either end of the range, where the pool
  trades one way only; a side that keeps nothing or, in one range, has less than one raw unit to sell (error 1008).
  `Init` also before the slot or time that the pool names for its opening (472), and for any kind of opening (480) other
  than 0, a slot, and 1, a time.
- A pool can charge a fee that is high at first and falls, as pools that open after a launch do. A fee is no part of the
  stored root: the price does not show it.
- There are no LP tokens (burned share 0). A base mint of Token-2022 is taken whatever its extensions: the price is
  stored, not read from a vault.
- An upgrade of Meteora's program can change or end the price.

## Pools with concentrated liquidity: the arithmetic

`Concentrated.lean` turns the price that such a pool stores into a ratio of two words, for the places of a pool's two
reserves in `lookPool` and `lookHop`. The Whirlpool, CLMM and DAMM v2 readers use `ratioOfRoot`, the DLMM reader `ratioOfBin`.

| Function | Stored value | Served | Exchanges |
| --- | --- | --- | --- |
| `ratioOfRoot hi lo` | square root of the price, 64 binary places | `2^32` to `2^96 - 1` | Orca Whirlpool, Raydium CLMM, Meteora DAMM v2; their whole range lies inside |
| `ratioOfBin hi lo` | price of the active bin, 64 binary places | 2 and more | Meteora DLMM |

- Every other value is refused with error 1009.
- The price is `second / first`, raw units of the second token for one of the first. From 1 up it is rounded down, below
  1 its inverse is; either is less than `2^-51` (4.4e-16) of it below the exact value.
- **The two numbers are no amounts.** `reserve` and `hopReserve` of a look come from the vaults instead, and are 0 for
  a DLMM pool. The LP count is 0, so the burned share is 0.
- Both sides are below `2^54` for a price from `2^-52` to `2^52` (a bin: from 2^12 to 2^116 as stored). `lookHop`
  divides a 128-bit product and refuses a quotient that does not fit a word, so nothing wraps (`look_hop_is`).
- Compute, measured in the simulator on a certified test program with these two functions: `ratioOfRoot` at most 322 units
  from a price of 1 up and 435 below, `ratioOfBin` 282 and 381, the comparison of the result included.

**Proposed for the reserve figure of a venue with concentrated liquidity, not built** (a Whirlpool and a CLMM pool state their vaults, a
DLMM pool 0, a DAMM v2 pool the amounts that it keeps): the quote value that is at hand around the price, from the accounts that the look has anyway. `Q` is the liquidity times the root, or over the root if the quote is the first token.

| Exchange | Figure | What it says |
| --- | --- | --- |
| Orca Whirlpool, Raydium CLMM | `Q * tick spacing / 20,000` | both tokens' value within the active range of one tick spacing, to first order. Beyond that range the pool account shows nothing |
| Meteora DLMM | quote in the active bin plus its base at the bin's price | what trades at exactly this price. Other bins of the array are not counted |

The figures of different exchanges do not compare, and none shows who can withdraw or that the liquidity was there a slot
earlier.

`sources/testing/PerpUpG0004/Testing/ConcentratedCases.lean` holds the functions to exact fractions: random and extreme
values of each exchange's range, and five recorded pools (`harness/fixtures/concentrated_pools.json`) against the
prices of another market. How to run it is in its header; the build does not.

## Replays

`harness/tests/price/replay.rs`, proposed values, **synthetic reserves**, a look every 4 slots, price 1.0 before. A
sample needs 16 slots and 4 whole seconds of the cluster's clock, so the slot counts below follow the speed of the
cluster. The table is that schedule at 0.216 s a slot: with a look every 4 slots a sample comes every 16 or 20 slots.
(With a look in every slot it would come every 18 to 19.)

| Pool | Published price | Not settled |
| --- | --- | --- |
| silent for 1,000 slots, then 10 % lower | first publication after 76 slots at 0.980150 | for 500 slots |
| falls 20 % in 30 seconds | within 0.1 % after 848 slots; up to 21.29 % above the pool | from slot 32 to 940 |
| falls 20 % in 10 minutes | within 0.1 % after 2,792 slots; at most 32 basis points above | never |
| 30 % up at every second look, 2,000 slots | stays 1.0 | never |
| 30 % up at every look | reaches 1.3 | until it arrives |
| 30 % up for 2 minutes, then back | peak 1.155606 | from slot 32 to 1,200 |

`history.rs` replays one **recorded** hour of Fartcoin / SOL and SOL / USDC reserves (25 December, every 4 s) step by
step against the model. It was a quiet hour: spot moved about 2 %.

## Proved

In Lean, about `entry` in `PerpUpG0004/Price/Program.lean`, files in `proofs/`. "Accepted" is a call that the program ends
with success, with any accounts and data within Solana's limits. "Reached" is a chain that any history of instructions,
of this program and of others, leads to from one in which the program owned no account. A "look" is an accepted `Refresh`
or `RefreshHop` in a reached chain.

| Statement | Premises | What it says |
| --- | --- | --- |
| `changes_one_account` | accepted, any of the six | Only the data of account 0 changes, by the words that `Written` lists for the instruction. No lamports, no owner, no length, no other account, no call of another program |
| `init_binds`, `initHop_binds`, `initPyth_binds` | accepted | The new account signed and names the pools or the push account that were passed, the base mint, unit and parameters. A pool is one of the base mint and USDC, or base mint and wSOL with wSOL and USDC, and `initHop_binds` says that this second one is a listed pool of its venue (`HopListed`). Anybody may choose the first pool, unit and parameters within the limits: that a pool is deep or its price fair is not said |
| `fixed_stays`, `names_stay` | reached chain, any later chain | An opened account is never closed, and its kind, sides, decimals, unit, parameters, mint and sources never change |
| `refresh_from_init`, `refreshHop_from_init`, `refreshPyth_from_init` | an accepted `Init` of the source's kind in a reached chain, and later in the same history (`Later`), with any instructions in between, an accepted refresh of the same price account | The refresh was passed the very pool, both pools or push account that this `Init` was passed |
| `refresh_did`, `refreshHop_did`, `refreshPyth_did` | accepted, in any chain | The pool or push account is the one that the price account names, owned by the venue's program or the Pyth receiver. An AMM v4 pool (`PoolIs`) is in status 6, or 7 from its open time, with vaults and LP mint of the Token program; a CPMM pool (`CpmmIs`) has swaps allowed and open, vaults of the program it names, SPL Token or Token-2022, and an LP mint of the Token program; a Whirlpool (`WhirlIs`) is of its size and kind, has active liquidity, and the price is `ratioOfRoot` of its stored root; a PumpSwap pool (`PumpIs`) is of its kind, with vaults and an LP mint of its own and a boost from 0; a DLMM pool (`DlmmIs`) is enabled, and the bin array is Meteora's of this pool and of the index of its active bin, which is not empty; a CLMM pool (`ClmmIs`) has swaps allowed and open and active liquidity, and the price is `ratioOfRoot` of its stored root; a DAMM v2 pool (`DammIs`) is enabled, in a fee mode and layout that are read, with liquidity, its root inside its range two amounts above 0 and both depth figures above 0, and the price is `ratioOfRoot` of its stored root. Vaults and LP mint are those that the pool names, and the venue is the account's (`LegIs`). The keys are those of the cluster that the program was built for; that Raydium's program keeps its accounts as described [here](#raydium-amm-v4-as-read-here) is not part of it |
| `reached_sound` | reached | Every account of the program is all zero or opened, and a pool's state is `Sound`: `M` and pending value within 10,000 to 10^12, parameters within the limits, no pending slot ahead of the chain's, nothing published before the seeding |
| `mark_capped`, `mark_toward` | look | `M` moves by at most `capBps` of itself, rounded down, toward the sample's value and never past it, and only with a sample. `M` and a published price stay within 10,000 to 10^12. The cap is per sample: how far `M` goes over many samples is not limited by it |
| `look_is` | look | A look starts the run again (more than `gapSlots`), or is a sample (`restSlots` and `restSeconds` rested), or waits, and then `M`, run and the pending look's slot and time stay. `restSeconds` may be 0, `restSlots` not (`interval_is_there`). The time is the cluster's clock |
| `waiting_looks`, `waiting_order` | the function `nearest`, any list of values | Of all looks of an interval the nearest to `M` stays pending, of two as near the lower, in whatever order they came. The look that completes a sample is not one of them |
| `value_is` | the function `closer` | The sample's value is `M` if pending value and look lie on opposite sides, and never further from `M` than either |
| `publication` | look | A look publishes exactly if it is a sample, the account is seeded after it and the run has `nMin` samples: price `M`, the clock's time and slot. Every other look leaves the six published fields as they were |
| `has_past`, `past_counted` | any history `es` from a chain in which the program owned no account, a pool's price account at its end | `Past` lists the looks at the account among the instructions `es` that ran, in order, since the `Init` that opened it: every accepted refresh of it is in the list once, with its kind, and nothing else is. Such a list exists for every history, and run and seeding in the account are bounded by the counts in any such list |
| `published_means` | the same history and list | Seeded: at some time `nInit` samples came in a row without a silence and without a cut by the cap. A run of `nMin`: at least so many samples since the last silence. A seeding outlasts a silence. Who sent the looks is not said |
| `refresh_stores`, `refreshHop_stores` | accepted | 216 holds exactly the price that the look calculated from the very pools that the instruction was passed, and 224 the word of that look. Below slot 2^48 its upper bits are the slot of the call |
| `look_slot_ordered`, `look_slot_past` | reached chain, any later chain that is still below slot 2^48 | The slot of the last look, in the upper bits of 224, never goes back, whatever instructions run in between, so an account that names one never names none again. It is not after the chain's slot |
| `readInit_ok`, `readInitHop_ok`, `checkNoDelegate_ok` | an accepted `Init` or `InitHop` | Beside a CPMM pool no entry of the base mint is a `PermanentDelegate`, it has at most 8 (`NoDelegate`, over the entries as `mintEntries` reads them), and the mint is of the token program that the pool names for its side (`OfSide`). A Whirlpool with adaptive fees, as either pool, had its own `Oracle`, whose time had come (`Opened`, `readInitHop_opened`) |
| `shared_not_read`, `sharedHop_not_read` | any accounts; no pool of the source is a PumpSwap pool | What a `Refresh` reads of the price account and the pools, and whether it is refused there, is the same whatever account stands in the shared place |
| `whirlpool_fourth_not_read`, `whirlpool_fourth_not_read_hop`, `whirlpool_eighth_not_read_hop` | any accounts; the account names a Whirlpool as that pool | The same for a Whirlpool's fourth place, in a `Refresh` and for either leg of a `RefreshHop` |
| `refresh_did`, `init_deep`, `initHop_deep`, `deep_is` | an accepted call | `Init` and `InitHop` were asked for no least depth (`depth_zero`, `hopDepth_zero`). A look passed the minima at 235 and 236: the depth figure of the quote side, which the flags name, is at least `2^k` for each `k` that is not 0, and an account that `Init` opened has none. A `Refresh` or `RefreshHop` of a source with a PumpSwap pool passed the configuration check too |
| `whirl_depth` | a Whirlpool that was read, any `k` below 64 | Its figure passes `2^k` exactly if `liquidity / root >= 2^k`, or `liquidity x root >= 2^(k+64)`, the root with 64 binary places. That these are the reserves that a swap moves through is the venue's formula and not proved |
| `clmm_depth` | a CLMM pool that was read, any `k` below 64 | The same as `whirl_depth` |
| `damm_inside` | a DAMM v2 pool that was read | Its root is above the lowest and below the highest root of its range |
| `damm_depth`, `range_depths` | a DAMM v2 pool of one range that was read, any `k` below 64 | A depth figure of at least `2^k` means that at least `2^k` raw units can be sold out: `liquidity x (root - lowest) >= 2^(k+128)` for the second token, `liquidity x (highest - root) >= 2^k x root x highest` for the first. Both sides have at least one unit. The figure may be less than the amount, never more. That these formulas are what a swap moves through is the venue's and not proved |
| `readInit_started` | an accepted `Init` with a DAMM v2 pool | The slot or time that the pool names for its opening was past (`Started`) |
| `readInit_pump` | an accepted `Init` with a PumpSwap pool | The configuration was PumpSwap's and stopped neither side |
| `readInitHop_pump` | an accepted `InitHop` with a PumpSwap pool first | The second pool is a Whirlpool, and the configuration stopped neither side |
| `dlmm_price` | a DLMM pool that was read | The ratio that the look takes is that of the price stored in the active bin, `price / 2^64`, at least 2, with the rounding of `bin_is` |
| `readInit_active` | an accepted `Init` with a DLMM pool | The slot or time that the pool names for its opening was past (`Activated`). That this is when the venue opens swaps is the venue's rule |
| `venues_kept` | any unit byte, two venue bytes and two depth bytes | A refresh takes from the word at 232 the venues and minima that `Init` put there |
| `reserves_are`, `cpmm_reserves_are`, `burned_is` | accepted; the result of `burned` | Net reserves are vault less debt (AMM v4) or less the three fees (CPMM), exactly; a Whirlpool's held amounts are its vaults less the protocol's fees, 0 if those are more (`WhirlIs`). The burned share is rounded down and at most 10,000 |
| `look_pool_is`, `look_hop_is` | the result of the function; the exponent, at most 19 (`exponent_of_state`) | Price and reserve as formulas, rounded down. With two pools the price is rounded down twice and lies less than `1 + usdc / sol` millionths below the exact quotient |
| `pyth_is` | the result of `pythStep` | Price rounded down, confidence up, by the power of ten of `unit + 6 - places`. Publish time and slot are Pyth's. The publish time is not before the one stored, no older than `maxAge` and at most 30 seconds ahead of the clock. The slot is not after the chain's; it is not compared with the one stored. These are conditions of success: which updates are accepted is not said |
| `confidence_is` | look | The confidence that `publication` names: this look's distance from the new `M`, raised to `confFloorBps`, then lowered to `confCapBps`, both of the new `M` and rounded down. A gap above the cap does not show in it |
| `gap_is`, `gap_zero` | look | The gap: after a silence the look's distance from `M`; after a sample the distance of the sample's value from the new `M`, 0 unless the cap cut it; otherwise unchanged. Not capped. It says nothing about the distance of the look or of the present price |
| `settled_apart` | the function `step`, any state | Two states that differ only in "settled" and its counter give the same result in every other field, or are refused alike |
| `root_is`, `root_refused` | the stored root, any two words | Every root from `2^32` to `2^96 - 1` gives a ratio, with the rounding and the error [above](#pools-with-concentrated-liquidity-the-arithmetic) against `root^2 / 2^128`; every other is refused |
| `bin_is`, `bin_refused` | the stored price, any two words | The same against `price / 2^64`, from 2 up; 0 and 1 are refused |
| `within_of_is`, `look_pool_near`, `look_hop_near` | a ratio of these in the place of the reserves; the look's result; the exponent at most 19 | For either order of the tokens: with one pool the price is at most `1 / (2^51 - 1)` of it above the exact price, and below it by at most one millionth and `2^-51` of it. With two pools, of any kinds, the same with both errors and the rounding of `look_hop_is`. That a pool's program stores its price as described is not part of it |
| `damm_root`, `PumpIs`, `DammIs` | a DAMM v2 or PumpSwap pool that was read | The stored root of a DAMM v2 pool lies from 2^32 to below 2^96 in every fee mode. For a PumpSwap pool the reserves that count, virtual ones included, do not wrap (`PumpIs.noWrap`) |

Axioms: at most `propext`, `Classical.choice` and `Quot.sound`. `PriceChecks.lean` runs `entry` from serialized accounts:
all six instructions are accepted, from 304 zero bytes to a publication. That is evaluated by `#guard`, not proved, and
the step in which the System program creates the account is not part of it. Proved is `refresh_met`: a history with that
step, an accepted `Init` and, 6 slots and 3 seconds later, an accepted `Refresh` that is a sample. That a state can be
`Sound` is proved too (`sound_met`). The statements hold for the Lean program; the compiler's certification covers the step to the bytes.

## Open

- `CheckMark` is the [matcher's](../matcher/README.md): it reads this record beside the Adapter's state.
- The sampling parameters are proposals. Its consumers accept only the compiled ones.
- Not proved: the rule that sets "settled" (a gap within the limit and 8 samples since the last loss), because it may
  still change; the slots that `span` (248) covers; and that the Adapter's base price after `Record` is the published
  price.
