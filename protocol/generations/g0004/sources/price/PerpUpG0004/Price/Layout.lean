-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import LeanSVM

/-!
# The price account, 304 bytes

The offsets that the Adapter, the Wrapper and the Verifier read in a price account of the FEED are kept. The bytes
that none of them reads hold the state and the parameters. Fields marked (A) are read by the OracleAdapter.

| Offset | Size | Field |
| --- | --- | --- |
| 0 | 8 | Pyth V2 discriminator (A) |
| 8 | 1 | kind: 0 one pool, 1 two pools, 2 Pyth |
| 9 | 1 | flags: bit 0 the base is the pc side of the first pool, bit 1 wSOL is the pc side of the hop |
| 10 | 1 | decimals of the base mint |
| 11 | 1 | seeded: `nInit` samples in a row without a cut have passed |
| 12 | 4 | run: samples since the run began |
| 16 | 8 | `M`, the follower |
| 24 | 8 | value of the pending look |
| 32 | 8 | slot of the pending look |
| 40 | 1 | verification level, 1 (A) |
| 41 | 32 | base mint, the feed id (A) |
| 73 | 8 | published price: quote E6 per `10^unit` whole tokens (A) |
| 81 | 8 | published confidence (A) |
| 89 | 4 | exponent, -6 (A) |
| 93 | 8 | publish time (A) |
| 101 | 8 | unix time of the pending look |
| 109 | 2+2+2+2 | pool: `restSlots`, `restSeconds`, `gapSlots`, `capBps`. Pyth: age limit in seconds (8) |
| 117 | 2+2+2+2 | pool: `nMin`, `nInit`, `confFloorBps`, `confCapBps`. Pyth: confidence limit in basis points (8) |
| 125 | 8 | posted slot (A) |
| 136 | 32 | first pool, or the Pyth price account |
| 168 | 32 | hop pool, or the Pyth feed id |
| 200 | 8 | observed slot |
| 208 | 8 | signed slot |
| 216 | 8 | the price of the last look, not capped, in the unit of the published price: of the look that word 224 names. 0 for Pyth |
| 224 | 8 | the last look: its slot << 16, and in the low 16 bits its distance from `M` in basis points, rounded up, at most 65,535. 0 for Pyth |
| 232 | 1 | unit, a signed byte |
| 233 | 1+1 | venue of the first pool and of the hop pool (`Venue`): 0 Raydium AMM v4, 1 Raydium CPMM, 2 Orca Whirlpool, 3 PumpSwap, 4 Meteora DLMM, 5 Raydium CLMM, 6 Meteora DAMM v2 |
| 235 | 1+1 | least quote depth of the pool and of the hop pool (`Venue.depth`, `Venue.hopDepth`): an exponent `k` of `2^k` raw units of the quote, 0 for none |
| 240 | 8 | gap: the last sample's distance from `M`, not capped, in units of the price |
| 248 | 8 | the slots that the `run` samples cover |
| 256 | 8 | net quote reserve of the first pool in USDC millionths |
| 264 | 8 | net quote reserve of the hop pool in USDC millionths; 0 with one pool |
| 272 | 2 | burned share of the first pool's LP count in basis points |
| 274 | 2 | the same of the hop pool; 0 with one pool |
| 280 | 8 | samples in a row since the flag was lost |
| 288 | 2 | layout version, 3 |
| 296 | 8 | settled: 1 or 0 |
-/
set_option autoImplicit false

namespace PerpUpG0004.Price

def priceSize : UInt64 := 304
/-- `PriceUpdateV2`, the first eight bytes. -/
abbrev priceDiscriminator : UInt64 := 0xcdf47e9d6323f122
abbrev layoutVersion : UInt64 := 3
/-- -6 as `i32`. -/
abbrev EXPONENT_E6 : UInt64 := 0xfffffffa

abbrev kindPool : UInt8 := 0
abbrev kindHop : UInt8 := 1
abbrev kindPyth : UInt8 := 2

namespace Off
  abbrev state       : UInt64 := 8
  abbrev mark        : UInt64 := 16
  abbrev pending     : UInt64 := 24
  abbrev pendingSlot : UInt64 := 32
  abbrev level       : UInt64 := 40
  abbrev feedId      : UInt64 := 41
  abbrev price       : UInt64 := 73
  abbrev conf        : UInt64 := 81
  abbrev exponent    : UInt64 := 89
  abbrev publishTime : UInt64 := 93
  abbrev pendingTime : UInt64 := 101
  abbrev timing      : UInt64 := 109
  abbrev counts      : UInt64 := 117
  abbrev postedSlot  : UInt64 := 125
  abbrev sourceA     : UInt64 := 136
  abbrev sourceB     : UInt64 := 168
  abbrev obsSlot     : UInt64 := 200
  abbrev signedSlot  : UInt64 := 208
  abbrev lookPrice   : UInt64 := 216
  abbrev unit        : UInt64 := 232
  abbrev maxAge      : UInt64 := 109
  abbrev confLimit   : UInt64 := 117
  abbrev gap         : UInt64 := 240
  abbrev look        : UInt64 := 224
  abbrev span        : UInt64 := 248
  abbrev reserve     : UInt64 := 256
  abbrev hopReserve  : UInt64 := 264
  abbrev burned      : UInt64 := 272
  abbrev calm        : UInt64 := 280
  abbrev layout      : UInt64 := 288
  abbrev settled     : UInt64 := 296
end Off

/-! ### The venue of each leg

Where a pool's price account says of which exchange each of its pools is: two bytes in the word of the unit, 233 and
234. These four definitions and the two functions below are the only place that fixes it. -/
namespace Venue
  abbrev word : UInt64 := Off.unit
  abbrev first : UInt64 := 8
  abbrev second : UInt64 := 16
  /-- Bytes 235 and 236: the least quote depth of the pool and of the hop pool that the opener chose, each the exponent
  `k` of a minimum of `2^k` raw units of that pool's quote, 0 for none. -/
  abbrev depth : UInt64 := 24
  abbrev hopDepth : UInt64 := 32
  abbrev raydiumV4 : UInt64 := 0
  abbrev raydiumCpmm : UInt64 := 1
  abbrev whirlpool : UInt64 := 2
  abbrev pumpSwap : UInt64 := 3
  abbrev meteoraDlmm : UInt64 := 4
  abbrev raydiumClmm : UInt64 := 5
  abbrev meteoraDamm : UInt64 := 6
end Venue

/-! ### Fields of a Raydium CLMM pool (`PoolState`, 1,544 bytes, packed)

From `programs/amm/src/states/pool.rs` of `raydium-io/raydium-clmm`. Its discriminator is that of a CPMM pool, the two
accounts having the same name; the owner tells them apart. -/
namespace Clmm
  abbrev size      : UInt64 := 1544
  abbrev mint0     : UInt64 := 73
  abbrev mint1     : UInt64 := 105
  abbrev vault0    : UInt64 := 137
  abbrev vault1    : UInt64 := 169
  abbrev liquidity : UInt64 := 237
  abbrev root      : UInt64 := 253
  abbrev protocol0 : UInt64 := 309
  abbrev protocol1 : UInt64 := 317
  abbrev status    : UInt64 := 389
  /-- The bit of the status byte that stops swaps. -/
  abbrev noSwap    : UInt8 := 16
  abbrev fund0     : UInt64 := 1064
  abbrev fund1     : UInt64 := 1072
  abbrev openTime  : UInt64 := 1080
end Clmm

/-! ### Fields of a Meteora DAMM v2 `Pool` (1,112 bytes)

From the public IDL of `MeteoraAg/damm-v2-sdk` (`src/idl/cp_amm.json`, program 0.2.6). Its discriminator is that of a
PumpSwap pool, the two accounts having the same name; the owner tells them apart. -/
namespace Damm
  abbrev size           : UInt64 := 1112
  abbrev mintA          : UInt64 := 168
  abbrev mintB          : UInt64 := 200
  abbrev vaultA         : UInt64 := 232
  abbrev vaultB         : UInt64 := 264
  abbrev liquidity      : UInt64 := 360
  /-- The range of the root; 0 and the largest number of 128 bits in a compounding pool. -/
  abbrev rootMin        : UInt64 := 424
  abbrev rootMax        : UInt64 := 440
  abbrev root           : UInt64 := 456
  abbrev activation     : UInt64 := 472
  /-- 0 if `activation` is a slot, 1 if it is a time. -/
  abbrev activationType : UInt64 := 480
  /-- 0 for enabled. -/
  abbrev status         : UInt64 := 481
  /-- 0 fees in both tokens, 1 in the second only, 2 compounding: the three modes that are read. The first two keep
  their liquidity in one range, the last across all prices. -/
  abbrev collectFee     : UInt64 := 484
  abbrev compounding    : UInt8 := 2
  /-- The tokens that the pool keeps for swaps and its positions, fees apart. -/
  abbrev amountA        : UInt64 := 680
  abbrev amountB        : UInt64 := 688
  abbrev layout         : UInt64 := 696
  /-- The layout in which the pool keeps those two amounts, the only one that is read. -/
  abbrev tracked        : UInt8 := 1
end Damm

/-! ### Fields of a Meteora DLMM `LbPair` (904 bytes) and of its `BinArray` (10,136 bytes)

From the public IDL of `MeteoraAg/dlmm-sdk` (`idls/dlmm.json`). A bin array holds 70 bins of 144 bytes; bin `id` stands
in the array of index `floor(id / 70)`. -/
namespace Dlmm
  abbrev size      : UInt64 := 904
  /-- `account:LbPair`. -/
  abbrev discriminator : UInt64 := 0x0db165b562310b21
  /-- `active_id`, an `i32`. -/
  abbrev activeId  : UInt64 := 76
  /-- 0 is enabled. -/
  abbrev status    : UInt64 := 82
  /-- 0: `activation_point` is a slot, 1: a time. -/
  abbrev activationType : UInt64 := 86
  abbrev mintX     : UInt64 := 88
  abbrev mintY     : UInt64 := 120
  abbrev activationPoint : UInt64 := 816
  /-- `parameters.function_type`: 0 undetermined, 1 liquidity mining, 2 limit orders. -/
  abbrev functionType : UInt64 := 35
  abbrev limitOrders  : UInt8 := 2
  /-- The mints of the two rewards. -/
  abbrev reward0   : UInt64 := 264
  abbrev reward1   : UInt64 := 408
  abbrev arraySize : UInt64 := 10136
  /-- `account:BinArray`. -/
  abbrev arrayDiscriminator : UInt64 := 0xb5469405dc5c8e5c
  abbrev arrayIndex : UInt64 := 8
  abbrev arrayPool : UInt64 := 24
  abbrev bins      : UInt64 := 56
  abbrev binSize   : UInt64 := 144
  abbrev perArray  : UInt64 := 70
  /-- Within a bin: `amount_x` at 0, `amount_y` and `price`, a `u128`. -/
  abbrev amountY   : UInt64 := 8
  abbrev priceLow  : UInt64 := 16
  abbrev priceHigh : UInt64 := 24
  /-- The limit orders of a bin: what is open, what is filled or partly filled and still there, and their side, 0 for
  bids, which hold token Y. -/
  abbrev openOrder : UInt64 := 112
  abbrev processed : UInt64 := 128
  abbrev askSide   : UInt64 := 140
  /-- `active_id + 2^31 + shift` is `active_id` above the multiple `below` of 70: a division of it gives the floor. -/
  abbrev shift     : UInt64 := 12
  abbrev below     : UInt64 := 30678338
end Dlmm

/-! ### Fields of a PumpSwap `Pool` and of its `GlobalConfig`

From the public IDL of `pump-fun/pump-public-docs` (`idl/pump_amm.json`). A pool is 300 or 301 bytes today and anybody
can extend it, so a length from the last field on is taken. -/
namespace Pump
  abbrev minSize      : UInt64 := 287
  /-- `account:Pool`, the first eight bytes. -/
  abbrev discriminator : UInt64 := 0xbc6db111046d9af1
  abbrev baseMint     : UInt64 := 43
  abbrev quoteMint    : UInt64 := 75
  abbrev lpMint       : UInt64 := 107
  abbrev baseVault    : UInt64 := 139
  abbrev quoteVault   : UInt64 := 171
  abbrev lpCount      : UInt64 := 203
  /-- `virtual_quote_reserves`, an `i128`: the price is that of the quote vault and this amount together. -/
  abbrev virtualLow   : UInt64 := 245
  abbrev virtualHigh  : UInt64 := 253
  abbrev protocolFees : UInt64 := 271
  abbrev creatorFees  : UInt64 := 279
  /-- `GlobalConfig.disable_flags`: bit 3 stops buying, bit 4 selling. -/
  abbrev flags        : UInt64 := 56
  abbrev noSwap       : UInt8 := 0x18
end Pump

/-! ### Fields of an Orca Whirlpool (`Whirlpool`, 653 bytes, packed) and of its `Oracle`

From `programs/whirlpool/src/state/whirlpool.rs` and `oracle.rs` of `orca-so/whirlpools`. -/
namespace Whirl
  abbrev size      : UInt64 := 653
  /-- `account:Whirlpool`, the first eight bytes. -/
  abbrev discriminator : UInt64 := 0x096380e10cd1953f
  abbrev spacing   : UInt64 := 41
  /-- Equal to the tick spacing for a pool with fixed fees, which has no `Oracle`. -/
  abbrev tierSeed  : UInt64 := 43
  abbrev liquidity : UInt64 := 49
  abbrev root      : UInt64 := 65
  abbrev owedA     : UInt64 := 85
  abbrev owedB     : UInt64 := 93
  abbrev mintA     : UInt64 := 101
  abbrev vaultA    : UInt64 := 133
  abbrev mintB     : UInt64 := 181
  abbrev vaultB    : UInt64 := 213
  abbrev oracleSize : UInt64 := 254
  /-- `account:Oracle`. -/
  abbrev oracleDiscriminator : UInt64 := 0xf4e5b38cb383c28b
  abbrev oraclePool : UInt64 := 8
  abbrev oracleEnabled : UInt64 := 40
end Whirl

/-- The word of the unit with the two venues and the two least depths. With all of them 0 it is the unit's byte. -/
@[inline] def withVenues (unit first second depth hopDepth : UInt64) : UInt64 :=
  unit ||| (first <<< Venue.first) ||| (second <<< Venue.second) ||| (depth <<< Venue.depth) |||
    (hopDepth <<< Venue.hopDepth)
/-- The venue at `shift` of that word. -/
@[inline] def venueIn (word shift : UInt64) : UInt64 := (word >>> shift) &&& 0xFF

/-! ### Fields of a Raydium CPMM pool (`PoolState`, 637 bytes, packed) -/
namespace Cpmm
  abbrev size      : UInt64 := 637
  /-- `account:PoolState`, the first eight bytes. -/
  abbrev discriminator : UInt64 := 0x46dec3d7f5e3edf7
  abbrev vault0    : UInt64 := 72
  abbrev vault1    : UInt64 := 104
  abbrev lpMint    : UInt64 := 136
  abbrev mint0     : UInt64 := 168
  abbrev mint1     : UInt64 := 200
  abbrev program0  : UInt64 := 232
  abbrev program1  : UInt64 := 264
  abbrev status    : UInt64 := 329
  /-- The bit of the status byte that stops swaps. -/
  abbrev noSwap    : UInt8 := 4
  abbrev dec0      : UInt64 := 331
  abbrev dec1      : UInt64 := 332
  abbrev lpCount   : UInt64 := 333
  abbrev protocol0 : UInt64 := 341
  abbrev protocol1 : UInt64 := 349
  abbrev fund0     : UInt64 := 357
  abbrev fund1     : UInt64 := 365
  abbrev openTime  : UInt64 := 373
  abbrev creator0  : UInt64 := 397
  abbrev creator1  : UInt64 := 405
end Cpmm

/-! ### Fields of a Raydium AMM v4 pool (`AmmInfo`, 752 bytes) -/
namespace Pool
  abbrev size     : UInt64 := 752
  abbrev status   : UInt64 := 0
  abbrev coinDec  : UInt64 := 32
  abbrev pcDec    : UInt64 := 40
  abbrev owedCoin : UInt64 := 192
  abbrev owedPc   : UInt64 := 200
  abbrev openTime : UInt64 := 224
  abbrev coinVault : UInt64 := 336
  abbrev pcVault  : UInt64 := 368
  abbrev coinMint : UInt64 := 400
  abbrev pcMint   : UInt64 := 432
  abbrev lpMint   : UInt64 := 464
  abbrev lpCount  : UInt64 := 720
end Pool

/-! ### SPL Token accounts and mints -/
namespace Tok
  abbrev accountSize : UInt64 := 165
  abbrev amount      : UInt64 := 64
  abbrev state       : UInt64 := 108
  abbrev mintSize    : UInt64 := 82
  abbrev supply      : UInt64 := 36
  abbrev decimals    : UInt64 := 44
  abbrev initialized : UInt64 := 45
end Tok

/-! ### Token-2022 beyond the base length

A mint or token account with extensions is longer than 165 bytes and names its type at byte 165; the entries follow,
each a `u16` type, a `u16` length and that many bytes. Type 0 ends them. -/
namespace Ext
  abbrev typeAt    : UInt64 := 165
  abbrev entries   : UInt64 := 166
  abbrev mint      : UInt8 := 1
  abbrev account   : UInt8 := 2
  /-- The type of `PermanentDelegate`: whoever it names may move or burn the mint's tokens in any account. -/
  abbrev permanentDelegate : UInt64 := 12
end Ext

/-! ### A Pyth `PriceUpdateV2` with full verification -/
namespace Pyth
  abbrev size        : UInt64 := 133
  abbrev level       : UInt64 := 40
  abbrev feedId      : UInt64 := 41
  abbrev price       : UInt64 := 73
  abbrev conf        : UInt64 := 81
  abbrev exponent    : UInt64 := 89
  abbrev publishTime : UInt64 := 93
  abbrev postedSlot  : UInt64 := 125
  /-- A price dated further ahead of the clock is refused, as the Adapter does. -/
  abbrev maxAhead    : UInt64 := 30
end Pyth

/-! ### Errors -/
abbrev errData : UInt64 := 1000
abbrev errKind : UInt64 := 1001
abbrev errParams : UInt64 := 1002
abbrev errPool : UInt64 := 1003
abbrev errStatus : UInt64 := 1004
abbrev errVault : UInt64 := 1005
abbrev errMint : UInt64 := 1006
abbrev errPair : UInt64 := 1007
abbrev errEmpty : UInt64 := 1008
abbrev errPrice : UInt64 := 1009
abbrev errPyth : UInt64 := 1010
abbrev errStale : UInt64 := 1011
abbrev errNotNewer : UInt64 := 1012
abbrev errWide : UInt64 := 1013
abbrev errAccounts : UInt64 := 1014
abbrev errVenue : UInt64 := 1015
abbrev errDepth : UInt64 := 1016
/-- The second pool of `InitHop` is none of the listed wSOL / USDC pools. -/
abbrev errHop : UInt64 := 1017

end PerpUpG0004.Price
