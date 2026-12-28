# The pool price program (draft)

A program with no authority that anybody may call. It keeps one price account per market source, in the record
layout that the Wrapper, the Adapter and the Verifier read in a price account of the FEED. Three sources:

| Source | Price | `Init` | `Refresh` |
| --- | --- | --- | --- |
| One Raydium AMM v4 pool, quote USDC | reserves net of what is owed to Raydium | 0 | 2 |
| Two pools: coin / wSOL and wSOL / USDC | the product of the two | 1 | 3 |
| The Pyth push account of SOL or of JUP, full verification | the published price, its publish time carried over | 4 | 5 |

The price is in USDC millionths per `10^unit` whole tokens (`unit` from -9 to 18). The feed id is the base mint.
For Pyth the base mint names the source: mint, feed id and push account (shard 0) are compiled in (`Ids.lean`),
and no other combination is served.
`PerpUpG0004/Price/Program.lean` lists accounts and data, `Layout.lean` the 304 bytes of the price account.

**State.** Draft: compiled with certification and tested in the simulator, not reviewed, not proved, no identity
frozen, nothing deployed. The FEED is unchanged. `Ids.lean` holds Mainnet's keys; a build for Devnet needs
other keys for Raydium and USDC.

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

- The gap (240) is the distance of the last sample from `M`, not capped. After a restart it is the look's own.
- Not settled: a new account; a restart; more than 150 slots without a sample; a gap above 1 % of `M`.
- Settled again: with the 8th sample in a row (280) after that, of a seeded account.
- It is as of the last look. A consumer checks the age of the publication as well.
- A Pyth record is settled once refreshed.

| Constant (`Constants.lean`) | Proposed | Reason |
| --- | --- | --- |
| `SETTLE_GAP_BPS` | 100 | two full steps of the cap; far above one quiet interval (the recorded hour stays within 28 basis points) |
| `SETTLE_SAMPLES` | 8 | twice `nMin`, about 51 s |
| `SETTLE_SILENCE_SLOTS` | 150 | about a minute, below the 286 slots after which consumers refuse a price |

Final values follow the measuring week.

## A limit: who looked

The program sees only the looks it is sent. It cannot tell whether anybody else looked, or what the pool did between
two looks: if every look comes from one caller, price and flag say what that caller's looks showed. `run` (12) counts
the spaced samples and 248 the slots that they cover, so that a page or a consumer can judge.

## What a consumer gets

| Offset | Field |
| --- | --- |
| 73, 81, 93, 125, 208 | price, confidence, publish time, posted slot, signed slot: where the FEED has them |
| 12, 248 | spaced samples of the run, slots they cover |
| 240, 280, 296 | gap, samples since the flag was lost, settled |
| 256, 264 | net quote reserve in USDC millionths of the first pool and of the hop pool (0 with one pool) |
| 272, 274 | burned share of each pool's LP count in basis points: `(LP count - LP mint supply) / LP count` |

Reserves and shares are written at every look. **They are spot values: a change of the pool inside one transaction
shows in them.** A consumer that sizes a market from them needs its own smoothing. 216 and 224, the FEED's two depths,
are 0, so that a reader of those finds none. A Pyth source has 0 in gap, reserves and shares.

No size rule and no loss limit is in this program.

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

## Replays

`harness/tests/price/replay.rs`, proposed values, **synthetic reserves**, a look every 4 slots, price 1.0 before:

| Pool | Published price | Not settled |
| --- | --- | --- |
| silent for 1,000 slots, then 10 % lower | first publication after 64 slots at 0.980150 | for 432 slots |
| falls 20 % in 30 seconds | within 0.1 % after 736 slots; up to 23.13 % above the pool | from slot 32 to 816 |
| falls 20 % in 10 minutes | within 0.1 % after 1,520 slots; at most 46 basis points above | never |
| 30 % up at every second look, 2,000 slots | stays 1.0 | never |
| 30 % up at every look | reaches 1.3 | until it arrives |
| 30 % up for 300 slots, then back | peak 1.088478, back to 1.0 by slot 600 | from slot 32 to 656 |

`history.rs` replays one **recorded** hour of Fartcoin / SOL and SOL / USDC reserves (25 December, every 4 s) step by
step against the model. It was a quiet hour: spot moved about 2 %.

## Open

- **`CheckMark`** is not in this program. The seam: after `Record`, the market's base price is `M` of this account;
  confidence, gap and settled say how far the pool was from it.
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
  8. Settled implies a gap within the limit and 8 samples since the last loss; price and publication do not depend on
     the flag.
  9. A Pyth account serves only the compiled mint, feed and push account.
  10. After `Record`, the Adapter's base price is the published price.
