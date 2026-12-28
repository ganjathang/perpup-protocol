# The pool price program (draft)

A program with no authority that anybody may call. It keeps one price account per market source, in the record
layout that the Wrapper, the Adapter and the Verifier read in a price account of the FEED. Three sources:

| Source | Price | `Init` | `Refresh` |
| --- | --- | --- | --- |
| One Raydium AMM v4 pool, quote USDC | reserves net of what is owed to Raydium | 0 | 2 |
| Two pools: coin / wSOL and wSOL / USDC | the product of the two | 1 | 3 |
| A Pyth push account with full verification | the published price, its publish time carried over | 4 | 5 |

The price is in USDC millionths per `10^unit` whole tokens (`unit` from -9 to 18). The feed id is the base mint.
`PerpUpG0004/Price/Program.lean` lists accounts and data, `Layout.lean` the 304 bytes of the price account.

**State.** Draft: compiled with certification and tested in the simulator, not reviewed, not proved, no identity
frozen, nothing deployed. The FEED is unchanged. `Ids.lean` holds Mainnet's keys; a build for Devnet needs
other keys for Raydium and USDC.

## The sampling rule of a pool source

`M` is a follower of the pool's price. A look (`Refresh`) keeps a pending value, slot and time.

1. More than `gapSlots` since the pending look: the look becomes pending, the run starts again, nothing is published.
2. The pending look has not rested for `restSlots` slots and `restSeconds` seconds: a look closer to `M` replaces its
   value. Its slot and time stay.
3. Otherwise a sample: the closer of the pending value and the look, `M` if they lie on opposite sides of `M`. `M`
   moves there by at most `capBps`. The look becomes pending with its own slot and time.
4. A sample publishes `M` from the `nMin`-th of a run. A new account first needs `nInit` samples in a row that the
   cap did not cut.

The confidence is the gap between the look and `M`, at least `confFloorBps` and at most `confCapBps` of `M`.

Every parameter is in the price account and fixed at `Init`. The tests use `restSlots` 16, `restSeconds` 4,
`gapSlots` 150, `capBps` 50, `nMin` 4, `nInit` 90, floor 5, cap 500. These are working values, not final ones.

## What a consumer gets

- Price, confidence, publish time, posted and signed slot at the FEED's offsets; layout version 3.
- At 216 the net quote reserve in USDC millionths, of the weaker hop. At 234 the burned share of the first pool's
  LP count in basis points, at 236 that of the hop pool: `(LP count - LP mint supply) / LP count`. Both are written
  at every look, published or not. **They are spot values: a push inside one transaction raises them.** A consumer
  that sizes a market from them needs its own smoothing. A Pyth source has 0 in all three.
- 224, the FEED's second depth, is 0.

No size rule and no loss limit is in this program.

## Raydium AMM v4, as read here

From the public source (`raydium-io/raydium-amm`) and Mainnet accounts (`harness/fixtures/price_accounts.json`):

- `AmmInfo` is 752 bytes. Swaps are open in status 1 and 6, and in status 7 from the pool's open time.
- The swap's reserves are the two vault balances minus `need_take_pnl`. Open orders are not counted.
- Trade fee 25 of 10,000, of which the protocol keeps 12 percent. The program does not use the fee.
- The LP count of the pool minus the LP mint's supply is what was burned: Fartcoin / SOL 99.8 %, RAY / SOL 0.1 %,
  SOL / USDC 0.01 %.
- Which side is the coin differs from pool to pool (Fartcoin / SOL has wSOL as the coin), so both sides are accepted.

## Replays

`harness/tests/price/replay.rs`, working values, a look every 4 slots, price 1.0 before:

| Pool | Published price |
| --- | --- |
| silent for 1,000 slots, then 10 % lower | first publication 64 slots after looks return |
| falls 20 % in 30 seconds | within 0.1 % after 736 slots (about 5 minutes); up to 23 % above the pool meanwhile, confidence at its cap |
| falls 20 % in 10 minutes | follows; at most 46 basis points above the pool |
| +30 % in every second look, 2,000 slots | stays 1.0000 |
| +30 %, and only the pushed state is ever looked at | reaches 1.3 |
| +30 % for 300 slots, then back | peak 1.0885, back to 1.0 within 300 slots |

## Open

- **`CheckMark`** is not in this program. The seam: after `Record`, the market's base price is `M` of this account,
  and the confidence says how far the pool is from it.
- The Wrapper compiles in the FEED's identity, and the Wrapper's LP rules and the Verifier also check the FEED's mint
  reference, digest and address, and the Verifier a second depth that is not 0. Using this program there is a change
  of those.
- Proofs. None of the following is proved:
  1. Only the price account changes, and only in the fields listed.
  2. `Refresh` succeeds only with the pool, vaults, LP mint or Pyth account that `Init` bound.
  3. One sample moves `M` by at most `capBps` of it.
  4. Two samples are at least `restSlots` slots and `restSeconds` seconds apart.
  5. A look between two samples moves the pending value only towards `M`.
  6. A publication needs a seeded account and a run of at least `nMin`.
  7. The confidence is within its floor and cap; a published price is `M` and lies between 10,000 and 10^12.
  8. After `Record`, the Adapter's base price is the published price.
