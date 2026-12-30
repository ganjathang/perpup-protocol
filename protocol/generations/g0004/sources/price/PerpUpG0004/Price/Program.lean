-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DslWritesExt
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.StepHandler
import PerpUpG0004.Price.Ids
import PerpUpG0004.Price.Layout
import PerpUpG0004.Price.Math
import PerpUpG0004.Price.Concentrated

/-!
# The pool price program

No signer but the new account itself, no admin, no update of anything that `Init` binds. Anybody may call every
instruction. One price account holds one source: a pool against USDC, two pools (coin / wSOL and wSOL / USDC), or a
Pyth push account. Each pool is a Raydium AMM v4, Raydium CPMM, Raydium CLMM, Orca Whirlpool, PumpSwap, Meteora
DLMM or Meteora DAMM v2 pool (the venue, `Layout.lean`); two pools of one price account may differ in it, and a PumpSwap pool of two stands beside a Whirlpool
only. A venue only decides how a pool is read: every reader gives the same `PoolSeen`, and everything after it is one.

A pool takes four **places**, whatever its venue: the pool, two vaults and the LP mint. Behind the places of the
last pool stands one **shared** place for an account that both pools of a source may need: PumpSwap's configuration. **A place that the venue does not use is not read**: its account may be any account that is not already in the
instruction (`PriceBound.lean`, `shared_not_read`).

| Op | Accounts | Data |
| --- | --- | --- |
| 0 `Init` | price (w, s), the pool's places, shared, base mint | 24: op, unit, venue, hop venue, depth, hop depth, 2 × 0, timing, counts |
| 1 `InitHop` | price (w, s), the pool's places, the hop pool's places, shared, base mint | as 0 |
| 2 `Refresh` | price (w), the pool's places, shared | 1 |
| 3 `RefreshHop` | price (w), the pool's places, the hop pool's places, shared | 1 |

For a CPMM pool "coin" and "pc" are its tokens 0 and 1. `Init` of one pool takes 0 as the hop venue.

| Op | Accounts | Data |
| --- | --- | --- |
| 4 `InitPyth` | price (w, s), Pyth account | 56: op, unit, 6 × 0, base mint, age limit, confidence limit |
| 5 `RefreshPyth` | price (w), Pyth account | 1 |

A **look** is a `Refresh`. The rule, with `M` the follower, a pending look (value, slot, time) and `run`:

1. More than `gapSlots` since the pending look: this look becomes pending, `run = 0`, nothing is published.
2. The pending look has not rested (`restSlots` slots and `restSeconds` seconds): its **value** is replaced if this
   look is closer to `M`, or as close and lower. Its slot and time stay, so the interval ends where it would have.
3. Otherwise a sample: `v` is the closer of the two to `M`, `M` if they lie on opposite sides, and `M` moves to `v`
   by at most `capBps`. This look becomes pending with its own slot and time.
4. Published when `run >= nMin`, and before the account is seeded never: it is seeded by `nInit` samples in a row
   none of which the cap cut.
5. Every look writes the flag "settled" and what goes with it (`Constants.lean`). Publication does not depend on it.
6. Every look writes its slot and its own distance from `M` (224): the pool as this look saw it, whatever the sampling
   did with it. The matcher asks for both.
-/
set_option autoImplicit false

namespace PerpUpG0004.Price

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslWritesExt

variable {n l : Nat}

/-! ### One pool and its vaults -/

/-- What every venue gives of a pool. The price is the ratio `pc / coin`: of a pool with reserves these are the reserves
net of what the pool holds for others, of a pool with concentrated liquidity two words with that ratio and no amounts
(`Concentrated.lean`). `coinHeld` and `pcHeld` are what stands in the pool's vaults net of the same, so that a reserve
figure means the same on every exchange. `coinDepth` and `pcDepth` say what stands at the price now, in each
side's raw units: the held reserves of a pool with reserves, what the active liquidity gives at the current price of a
concentrated one, never its vaults, and what the bins at a DLMM pool's price hold. The burned share is what the LP count exceeds the LP mint's supply by. -/
structure PoolSeen where
  (coin pc lpCount supply coinHeld pcHeld coinDepth pcDepth : UInt64)

/-- The LP mint of a pool with one, at the key that the pool names at `at_`: a mint of SPL Token. Gives its supply. -/
@[inline] def readLp (pool lpMint : Fin n) (at_ : UInt64) : Query (Fin n) l UInt64 := do
  Query.check (← Query.same (.account lpMint) (.field pool at_)) errMint
  Query.check (← keyEqConst (.owner lpMint) Ids.TOKEN) errMint
  Query.check ((← Query.size lpMint) == Tok.mintSize) errMint
  Query.check ((← Query.byte lpMint Tok.initialized) == 1) errMint
  Query.word lpMint Tok.supply

/-- The accounts of a pool, checked against the pool's own words: status, owner of each account, vault keys, vault
    mints and state, LP mint. The pool's own key is checked by the caller. -/
@[inline] def readPool (pool coinVault pcVault lpMint : Fin n) (time : UInt64) : Query (Fin n) l PoolSeen := do
  Query.check (← keyEqConst (.owner pool) Ids.RAYDIUM) errPool
  Query.check ((← Query.size pool) == Pool.size) errPool
  Query.check ((← Query.size coinVault) == Tok.accountSize) errVault
  Query.check ((← Query.size pcVault) == Tok.accountSize) errVault
  -- the states of Raydium that swap and keep no orders: swap only, or waiting and open. Status 1, "initialized",
  -- also swaps but may hold part of the pool's funds in open orders, which the vaults do not show
  let status ← Query.word pool Pool.status
  let openTime ← Query.word pool Pool.openTime
  Query.check (status == 6 || (status == 7 && time >= openTime)) errStatus
  Query.check (← Query.same (.account coinVault) (.field pool Pool.coinVault)) errVault
  Query.check (← Query.same (.account pcVault) (.field pool Pool.pcVault)) errVault
  Query.check (← keyEqConst (.owner coinVault) Ids.TOKEN) errVault
  Query.check (← keyEqConst (.owner pcVault) Ids.TOKEN) errVault
  Query.check ((← Query.byte coinVault Tok.state) == 1) errVault
  Query.check ((← Query.byte pcVault Tok.state) == 1) errVault
  Query.check (← Query.same (.field coinVault 0) (.field pool Pool.coinMint)) errVault
  Query.check (← Query.same (.field pcVault 0) (.field pool Pool.pcMint)) errVault
  let supply ← readLp pool lpMint Pool.lpMint
  let coin ← Query.word coinVault Tok.amount
  let pc ← Query.word pcVault Tok.amount
  let owedCoin ← Query.word pool Pool.owedCoin
  let owedPc ← Query.word pool Pool.owedPc
  Query.check (coin > owedCoin && pc > owedPc) errEmpty
  return ⟨coin - owedCoin, pc - owedPc, ← Query.word pool Pool.lpCount, supply, coin - owedCoin, pc - owedPc,
    coin - owedCoin, pc - owedPc⟩

/-- `a = b` in one comparison. Where two owners are allowed, reading the owner once and comparing it with this keeps the
certification of the two-pool `Init` small. -/
@[inline] def isKey (a b : Pubkey) : Bool :=
  ((a.w0 ^^^ b.w0) ||| (a.w1 ^^^ b.w1) ||| (a.w2 ^^^ b.w2) ||| (a.w3 ^^^ b.w3)) == 0

/-- A token account or mint of exactly `base` bytes, or a longer one of Token-2022 whose byte 165 names it as `type_`. -/
@[inline] def checkShape (account : Fin n) (base : UInt64) (type_ : UInt8) (err : UInt64) : Query (Fin n) l Unit := do
  let size ← Query.size account
  let new := isKey (← readOwner account) Ids.TOKEN_2022
  -- byte 0 stands in where there is no byte 165
  let named ← Query.byte account (pick (size > Ext.typeAt) Ext.typeAt 0)
  Query.check (either (size == base) (both new (both (size > Ext.typeAt) (named == type_)))) err

/-- A token account of SPL Token or Token-2022: of 165 bytes, or a longer one of Token-2022 that names itself one. The
owner is read once for both, since each vault reader holds its own copy of these steps. -/
@[inline] def checkHolding (vault : Fin n) : Query (Fin n) l Unit := do
  let owner ← readOwner vault
  let new := isKey owner Ids.TOKEN_2022
  Query.check (either (isKey owner Ids.TOKEN) new) errVault
  let size ← Query.size vault
  -- byte 0 stands in where there is no byte 165
  let named ← Query.byte vault (pick (size > Ext.typeAt) Ext.typeAt 0)
  Query.check (either (size == Tok.accountSize) (both new (both (size > Ext.typeAt) (named == Ext.account)))) errVault

/-- A CPMM pool, checked like `readPool`. A vault is a token account of the program that the pool names for that side,
SPL Token or Token-2022, and may be longer than 165 bytes. Each side is the vault's amount less the protocol's, the
fund's and the creator's fees, which the pool holds for them. -/
@[inline] def readCpmm (pool coinVault pcVault lpMint : Fin n) (time : UInt64) : Query (Fin n) l PoolSeen := do
  Query.check (← keyEqConst (.owner pool) Ids.RAYDIUM_CPMM) errPool
  Query.check ((← Query.size pool) == Cpmm.size) errPool
  Query.check ((← Query.word pool 0) == Cpmm.discriminator) errPool
  let status ← Query.byte pool Cpmm.status
  let openTime ← Query.word pool Cpmm.openTime
  Query.check (status &&& Cpmm.noSwap == 0 && time >= openTime) errStatus
  Query.check (← Query.same (.account coinVault) (.field pool Cpmm.vault0)) errVault
  Query.check (← Query.same (.account pcVault) (.field pool Cpmm.vault1)) errVault
  Query.check (← Query.same (.owner coinVault) (.field pool Cpmm.program0)) errVault
  Query.check (← Query.same (.owner pcVault) (.field pool Cpmm.program1)) errVault
  checkHolding coinVault
  checkHolding pcVault
  Query.check ((← Query.byte coinVault Tok.state) == 1) errVault
  Query.check ((← Query.byte pcVault Tok.state) == 1) errVault
  Query.check (← Query.same (.field coinVault 0) (.field pool Cpmm.mint0)) errVault
  Query.check (← Query.same (.field pcVault 0) (.field pool Cpmm.mint1)) errVault
  let supply ← readLp pool lpMint Cpmm.lpMint
  let coin := netOf (← Query.word coinVault Tok.amount) (← Query.word pool Cpmm.protocol0)
    (← Query.word pool Cpmm.fund0) (← Query.word pool Cpmm.creator0)
  let pc := netOf (← Query.word pcVault Tok.amount) (← Query.word pool Cpmm.protocol1)
    (← Query.word pool Cpmm.fund1) (← Query.word pool Cpmm.creator1)
  Query.check (both (coin > 0) (pc > 0)) errEmpty
  return ⟨coin, pc, ← Query.word pool Cpmm.lpCount, supply, coin, pc, coin, pc⟩

/-- A vault of a Whirlpool: the account that the pool names, a token account of SPL Token or Token-2022, of the mint
that the pool names for that side. -/
@[inline] def checkVault (pool vault : Fin n) (key mint : UInt64) : Query (Fin n) l Unit := do
  Query.check (← Query.same (.account vault) (.field pool key)) errVault
  checkHolding vault
  Query.check ((← Query.byte vault Tok.state) == 1) errVault
  Query.check (← Query.same (.field vault 0) (.field pool mint)) errVault

/-- What is held: the amount less what is owed out of it, 0 if that is more. -/
@[inline] def heldOf (amount owed : UInt64) : UInt64 := pick (amount > owed) (amount - owed) 0

/-- An Orca Whirlpool. The price is the square of the stored root, `pc` the second token for one of the first. Without
active liquidity there is none: anybody could move the root for nothing. The vaults give the reserve figures, less the
protocol's fees; there are no LP tokens, so the burned share is 0. -/
@[inline] def readWhirl (pool vaultA vaultB : Fin n) : Query (Fin n) l PoolSeen := do
  Query.check (← keyEqConst (.owner pool) Ids.WHIRLPOOL) errPool
  Query.check ((← Query.size pool) == Whirl.size) errPool
  Query.check ((← Query.word pool 0) == Whirl.discriminator) errPool
  let low ← Query.word pool Whirl.liquidity
  let high ← Query.word pool (Whirl.liquidity + 8)
  Query.check (low ||| high != 0) errEmpty
  checkVault pool vaultA Whirl.vaultA Whirl.mintA
  checkVault pool vaultB Whirl.vaultB Whirl.mintB
  let rootLow ← Query.word pool Whirl.root
  let rootHigh ← Query.word pool (Whirl.root + 8)
  let price ← (Concentrated.ratioOfRoot rootHigh rootLow).query
  let a := heldOf (← Query.word vaultA Tok.amount) (← Query.word pool Whirl.owedA)
  let b := heldOf (← Query.word vaultB Tok.amount) (← Query.word pool Whirl.owedB)
  let depth ← (Concentrated.depthOf high low rootHigh rootLow).query
  return ⟨price.first, price.second, 0, 0, a, b, depth.first, depth.second⟩

/-- The LP mint of a PumpSwap pool: the one the pool names, a mint of Token-2022 of the base length, as PumpSwap makes
them. -/
@[inline] def readPumpLp (pool lpMint : Fin n) : Query (Fin n) l UInt64 := do
  Query.check (← Query.same (.account lpMint) (.field pool Pump.lpMint)) errMint
  Query.check (← keyEqConst (.owner lpMint) Ids.TOKEN_2022) errMint
  Query.check ((← Query.size lpMint) == Tok.mintSize) errMint
  Query.check ((← Query.byte lpMint Tok.initialized) == 1) errMint
  Query.word lpMint Tok.supply

/-- A PumpSwap pool. The first side is the base mint, the second the quote mint. The quote vault holds the protocol's
and the creator's fees, which are not the pool's, and the pool prices with its virtual quote amount in place of them:
the price side of the quote is the vault and the virtual amount, the reserve side the vault less the fees. The two
differ by what the virtual amount exceeds the fees' negative, the boost, which is not below 0. It prices the pool as
people trade at it; the depth counts only what the vault holds for the pool. -/
@[inline] def readPump (pool baseVault quoteVault lpMint : Fin n) : Query (Fin n) l PoolSeen := do
  Query.check (← keyEqConst (.owner pool) Ids.PUMPSWAP) errPool
  Query.check ((← Query.word pool 0) == Pump.discriminator) errPool
  checkVault pool baseVault Pump.baseVault Pump.baseMint
  checkVault pool quoteVault Pump.quoteVault Pump.quoteMint
  let supply ← readPumpLp pool lpMint
  let base ← Query.word baseVault Tok.amount
  let quote ← Query.word quoteVault Tok.amount
  let owed ← Query.word pool Pump.protocolFees
  let creator ← Query.word pool Pump.creatorFees
  Query.check (both (base > 0) (both (quote > owed) (quote - owed > creator))) errEmpty
  let held := quote - owed - creator
  -- virtual + fees as an i128 of two words; the fees are less than the vault, so their sum is a word
  let low ← Query.word pool Pump.virtualLow
  let high ← Query.word pool Pump.virtualHigh
  let boost := low + (owed + creator)
  Query.check (high + pick (boost < low) 1 0 == 0) errStatus
  Query.check (held + boost >= held) errPrice
  return ⟨base, held + boost, ← Query.word pool Pump.lpCount, supply, base, held, base, held⟩

/-- PumpSwap's configuration, read where a pool of the source is one of its pools: neither buying nor selling is
stopped. It stands in the place that the pools share. -/
@[inline] def checkConfig (needed : Bool) (config : Fin n) : Query (Fin n) l Unit :=
  Query.branch needed (do
    Query.check (← keyEqConst (.account config) Ids.PUMPSWAP_CONFIG) errStatus
    Query.check ((← Query.size config) > Pump.flags) errStatus
    Query.check ((← Query.byte config Pump.flags) &&& Pump.noSwap == 0) errStatus) (Query.pure ())

/-- A Whirlpool with adaptive fees opens for swaps at the time that its `Oracle` names: before it, the root is what its
creator set. `Init` asks for that account in the leg's fourth place; the time is written once, when the pool is made,
so no later look reads it. -/
@[inline] def checkOpen (whirl : Bool) (pool oracle : Fin n) (time : UInt64) : Query (Fin n) l Unit :=
  Query.branch whirl (do
    let spacing ← Query.u16 pool Whirl.spacing
    let seed ← Query.u16 pool Whirl.tierSeed
    Query.branch (seed != spacing) (do
      Query.check (← keyEqConst (.owner oracle) Ids.WHIRLPOOL) errStatus
      Query.check ((← Query.size oracle) == Whirl.oracleSize) errStatus
      Query.check ((← Query.word oracle 0) == Whirl.oracleDiscriminator) errStatus
      Query.check (← Query.same (.field oracle Whirl.oraclePool) (.account pool)) errStatus
      Query.check ((← Query.word oracle Whirl.oracleEnabled) <= time) errStatus) (Query.pure ()))
    (Query.pure ())

/-- An amount and that of the neighbour, at most a word. -/
@[inline] def addUp (a b : UInt64) : UInt64 := pick (a + b < a) 0xFFFFFFFFFFFFFFFF (a + b)

/-- Whether a DLMM pool takes limit orders, as Meteora's SDK decides it: by its function type, or, where that is
undetermined, by whether it names no reward. -/
@[inline] def takesOrders (pool : Fin n) : Query (Fin n) l Bool := do
  let kind ← Query.byte pool Dlmm.functionType
  let first ← pubkeyFieldEqConst pool Dlmm.reward0 ⟨0, 0, 0, 0⟩
  let second ← pubkeyFieldEqConst pool Dlmm.reward1 ⟨0, 0, 0, 0⟩
  return either (kind == Dlmm.limitOrders) (both (kind == 0) (both first second))

/-- What the bin at `at_` holds of each token for a swap: its liquidity and, on the side of its limit orders in a pool
that takes them, what is open and what is filled and still there. -/
@[inline] def binSides (binArray : Fin n) (at_ : UInt64) (orders : Bool) : Query (Fin n) l (UInt64 × UInt64) := do
  let x ← Query.word binArray at_
  let y ← Query.word binArray (at_ + Dlmm.amountY)
  let resting ← Query.word binArray (at_ + Dlmm.openOrder)
  let done ← Query.word binArray (at_ + Dlmm.processed)
  let side ← Query.byte binArray (at_ + Dlmm.askSide)
  let waiting := addUp resting done
  return (addUp x (pick (both orders (side > 0)) waiting 0), addUp y (pick (both orders (side == 0)) waiting 0))

/-- A Meteora DLMM pool and the bin array of its active bin, which stands in the fourth place. The price is the one that
the active bin stores; a bin that holds nothing gives none. The depth of a side is what the active bin and its neighbour
on that side hold of it, limit orders included, the neighbour only where the same array holds it: further bins are not
counted. There are no reserve figures, the bins around a price being no reserve, and no LP tokens. -/
@[inline] def readDlmm (pool binArray : Fin n) : Query (Fin n) l PoolSeen := do
  Query.check (← keyEqConst (.owner pool) Ids.METEORA_DLMM) errPool
  Query.check ((← Query.size pool) == Dlmm.size) errPool
  Query.check ((← Query.word pool 0) == Dlmm.discriminator) errPool
  Query.check ((← Query.byte pool Dlmm.status) == 0) errStatus
  Query.check (← keyEqConst (.owner binArray) Ids.METEORA_DLMM) errPool
  Query.check ((← Query.size binArray) == Dlmm.arraySize) errPool
  Query.check ((← Query.word binArray 0) == Dlmm.arrayDiscriminator) errPool
  Query.check (← Query.same (.field binArray Dlmm.arrayPool) (.account pool)) errPool
  -- `active_id` is an i32: with the sign bit turned it counts up from `-2^31`
  let shifted := (((← Query.word pool Dlmm.activeId) &&& 0xFFFFFFFF) ^^^ 0x80000000) + Dlmm.shift
  Query.check ((← Query.word binArray Dlmm.arrayIndex) == shifted / Dlmm.perArray - Dlmm.below) errPool
  let off := shifted % Dlmm.perArray
  let here := Dlmm.bins + off * Dlmm.binSize
  let orders ← takesOrders pool
  let at_ ← binSides binArray here orders
  Query.check (at_.1 ||| at_.2 != 0) errEmpty
  let low ← Query.word binArray (here + Dlmm.priceLow)
  let high ← Query.word binArray (here + Dlmm.priceHigh)
  let price ← (Concentrated.ratioOfBin high low).query
  -- at the end of the array there is no neighbour to read: the active bin is read again and counts once
  let above : Bool := off < Dlmm.perArray - 1
  let under : Bool := off > 0
  let next ← binSides binArray (pick above (here + Dlmm.binSize) here) orders
  let previous ← binSides binArray (pick under (here - Dlmm.binSize) here) orders
  return ⟨price.first, price.second, 0, 0, 0, 0, addUp at_.1 (pick above next.1 0),
    addUp at_.2 (pick under previous.2 0)⟩

/-- A DLMM and a DAMM v2 pool open for swaps at a slot or a time that it names, each at its own place, 0 for a slot.
`Init` asks that it is past; it does not come back. -/
@[inline] def checkActive (dlmm damm : Bool) (pool : Fin n) (slot time : UInt64) : Query (Fin n) l Unit :=
  Query.branch (either dlmm damm) (do
    let kind ← Query.byte pool (pick damm Damm.activationType Dlmm.activationType)
    Query.check (kind <= 1) errStatus
    Query.check ((← Query.word pool (pick damm Damm.activation Dlmm.activationPoint)) <= pick (kind == 0) slot time)
      errStatus) (Query.pure ())

/-- A Raydium CLMM pool: as a Whirlpool, the square of its stored root with the depth of its active liquidity, and no LP
tokens. Its vaults give the reserve figures less the protocol's and the fund's fees. -/
@[inline] def readClmm (pool vaultA vaultB : Fin n) (time : UInt64) : Query (Fin n) l PoolSeen := do
  Query.check (← keyEqConst (.owner pool) Ids.RAYDIUM_CLMM) errPool
  Query.check ((← Query.size pool) == Clmm.size) errPool
  Query.check ((← Query.word pool 0) == Cpmm.discriminator) errPool
  let status ← Query.byte pool Clmm.status
  let openTime ← Query.word pool Clmm.openTime
  Query.check (status &&& Clmm.noSwap == 0 && time > openTime) errStatus
  let low ← Query.word pool Clmm.liquidity
  let high ← Query.word pool (Clmm.liquidity + 8)
  Query.check (low ||| high != 0) errEmpty
  checkVault pool vaultA Clmm.vault0 Clmm.mint0
  checkVault pool vaultB Clmm.vault1 Clmm.mint1
  let rootLow ← Query.word pool Clmm.root
  let rootHigh ← Query.word pool (Clmm.root + 8)
  let price ← (Concentrated.ratioOfRoot rootHigh rootLow).query
  let a := heldOf (heldOf (← Query.word vaultA Tok.amount) (← Query.word pool Clmm.protocol0))
    (← Query.word pool Clmm.fund0)
  let b := heldOf (heldOf (← Query.word vaultB Tok.amount) (← Query.word pool Clmm.protocol1))
    (← Query.word pool Clmm.fund1)
  let depth ← (Concentrated.depthOf high low rootHigh rootLow).query
  return ⟨price.first, price.second, 0, 0, a, b, depth.first, depth.second⟩

/-- `a < b` of two numbers of 128 bits. -/
@[inline] def below (aHigh aLow bHigh bLow : UInt64) : Bool :=
  either (aHigh < bHigh) (both (aHigh == bHigh) (aLow < bLow))

/-- A Meteora DAMM v2 pool: the square of its stored root, in every collect fee mode that is known, and the two amounts
that the pool keeps as its reserve figures. The root has to stand inside the pool's own range: at an end of it the pool
trades one way only, so that its price no longer says what the token costs. A compounding pool's range is all of `u128`,
and its two amounts are its depth figures; of one range the depth figures are what can be sold out from the present root
(`Concentrated.rangeDepths`), which the amounts can exceed. Both have to be above 0. There are no LP tokens, so the
burned share is 0. -/
@[inline] def readDamm (pool vaultA vaultB : Fin n) : Query (Fin n) l PoolSeen := do
  Query.check (← keyEqConst (.owner pool) Ids.METEORA_DAMM) errPool
  Query.check ((← Query.size pool) == Damm.size) errPool
  Query.check ((← Query.word pool 0) == Pump.discriminator) errPool
  Query.check ((← Query.byte pool Damm.status) == 0) errStatus
  let mode ← Query.byte pool Damm.collectFee
  Query.check (mode <= Damm.compounding) errStatus
  Query.check ((← Query.byte pool Damm.layout) == Damm.tracked) errStatus
  let low ← Query.word pool Damm.liquidity
  let high ← Query.word pool (Damm.liquidity + 8)
  Query.check (low ||| high != 0) errEmpty
  checkVault pool vaultA Damm.vaultA Damm.mintA
  checkVault pool vaultB Damm.vaultB Damm.mintB
  let rootLow ← Query.word pool Damm.root
  let rootHigh ← Query.word pool (Damm.root + 8)
  let minLow ← Query.word pool Damm.rootMin
  let minHigh ← Query.word pool (Damm.rootMin + 8)
  let maxLow ← Query.word pool Damm.rootMax
  let maxHigh ← Query.word pool (Damm.rootMax + 8)
  Query.check (both (below minHigh minLow rootHigh rootLow) (below rootHigh rootLow maxHigh maxLow)) errEmpty
  let a ← Query.word pool Damm.amountA
  let b ← Query.word pool Damm.amountB
  Query.check (both (a > 0) (b > 0)) errEmpty
  let price ← (Concentrated.ratioOfRoot rootHigh rootLow).query
  let ranged ← (Concentrated.rangeDepths high low rootHigh rootLow minHigh minLow maxHigh maxLow).query
  let coinDepth := pick (mode == Damm.compounding) a ranged.first
  let pcDepth := pick (mode == Damm.compounding) b ranged.second
  Query.check (both (coinDepth > 0) (pcDepth > 0)) errEmpty
  return ⟨price.first, price.second, 0, 0, a, b, coinDepth, pcDepth⟩

/-- A pool by its venue. A venue that is not known is refused. A Whirlpool does not use its fourth place; a DLMM pool has
the bin array of its active bin there and does not read its vaults. -/
@[inline] def readVenue (venue : UInt64) (pool coinVault pcVault lpMint : Fin n) (time : UInt64) :
    Query (Fin n) l PoolSeen :=
  Query.branch (venue == Venue.raydiumV4) (readPool pool coinVault pcVault lpMint time) <|
    Query.branch (venue == Venue.raydiumCpmm) (readCpmm pool coinVault pcVault lpMint time) <|
    Query.branch (venue == Venue.pumpSwap) (readPump pool coinVault pcVault lpMint) <|
    Query.branch (venue == Venue.meteoraDlmm) (readDlmm pool lpMint) <|
    Query.branch (venue == Venue.raydiumClmm) (readClmm pool coinVault pcVault time) <|
    Query.branch (venue == Venue.meteoraDamm) (readDamm pool coinVault pcVault) do
      Query.check (venue == Venue.whirlpool) errVenue
      readWhirl pool coinVault pcVault

/-- The burned share of the LP count in basis points, rounded down. -/
@[inline] def burned (p : PoolSeen) : Query.Scalar UInt64 :=
  if p.lpCount == 0 then Query.Scalar.pure 0
  else Query.Scalar.mulDiv (if p.supply < p.lpCount then p.lpCount - p.supply else 0) BPS p.lpCount

/-- What one look sees: the price of the base per `10^unit` whole tokens in USDC millionths, and of each pool the net
    quote reserve in USDC millionths and the burned share (the first in the low 16 bits, the hop's in the next 16). -/
structure Looked where
  (spot reserve hopReserve burnedBps : UInt64)

/-- One pool against USDC. `exp` is the base's decimals plus the unit. -/
@[inline] def lookPool (p : PoolSeen) (flags exp : UInt64) : Query.Scalar Looked := do
  let basePc := flags &&& 1 != 0
  let base := pick basePc p.pc p.coin
  let quote := pick basePc p.coin p.pc
  let spot ← Query.Scalar.mulDiv quote (pow10 exp) base
  let burnt ← burned p
  return ⟨spot, pick basePc p.coinHeld p.pcHeld, 0, burnt⟩

/-- Base / wSOL times wSOL / USDC. The first pool's wSOL side is stated in USDC at the hop's price. -/
@[inline] def lookHop (p q : PoolSeen) (flags exp : UInt64) : Query.Scalar Looked := do
  let basePc := flags &&& 1 != 0
  let solPc := flags &&& 2 != 0
  let base := pick basePc p.pc p.coin
  let inSol := pick basePc p.coin p.pc
  let sol := pick solPc q.pc q.coin
  let usdc := pick solPc q.coin q.pc
  let perSol ← Query.Scalar.mulDiv inSol (pow10 exp) base
  let spot ← Query.Scalar.mulDiv perSol usdc sol
  let first ← Query.Scalar.mulDiv (pick basePc p.coinHeld p.pcHeld) usdc sol
  let burntFirst ← burned p
  let burntHop ← burned q
  return ⟨spot, first, pick solPc q.coinHeld q.pcHeld, burntFirst ||| (burntHop <<< 16)⟩

/-- A pool deep enough: at least `2^k` of its quote, or no minimum at `k = 0`. -/
@[inline] def deep (depth k : UInt64) : Bool := depth >= pick (k == 0) 0 (1 <<< k)

/-- The pool of a source against USDC has its least depth on the quote's side. `word` is the word at 232. -/
@[inline] def deepPool (p : PoolSeen) (flags word : UInt64) : Bool :=
  deep (pick (flags &&& 1 > 0) p.coinDepth p.pcDepth) (venueIn word Venue.depth)

/-- Both pools of a hop have theirs: the first on its wSOL side, the second on its USDC side. -/
@[inline] def deepHop (p q : PoolSeen) (flags word : UInt64) : Bool :=
  ((pick (deep (pick (flags &&& 1 > 0) p.coinDepth p.pcDepth) (venueIn word Venue.depth)) 1 0 : UInt64) &&&
    pick (deep (pick (flags &&& 2 > 0) q.coinDepth q.pcDepth) (venueIn word Venue.hopDepth)) 1 0) > 0

/-- The exponent `decimals + unit` of a price, within a power of ten that fits a word. -/
@[inline] def exponentOf (dec ub : UInt64) : UInt64 := dec + ub - 128
@[inline] def exponentFits (dec ub : UInt64) : Bool := unitFits ub && dec <= 18 && dec + ub >= 128 && dec + ub <= 128 + MAX_EXP

/-! ### `Init` and `InitHop` -/

/-- The parameters, as the two words of the instruction and of the account. -/
structure Params where
  (timing counts : UInt64)

@[inline] def low16 (w : UInt64) : UInt64 := w &&& 0xFFFF
@[inline] def second16 (w : UInt64) : UInt64 := (w >>> 16) &&& 0xFFFF
@[inline] def third16 (w : UInt64) : UInt64 := (w >>> 32) &&& 0xFFFF
@[inline] def top16 (w : UInt64) : UInt64 := w >>> 48

/-- `1 <= restSlots < gapSlots`, `1 <= capBps <= 1000`, `1 <= nMin <= nInit`, `floor <= cap <= 10,000`. -/
@[inline] def paramsFit (p : Params) : Bool :=
  1 <= low16 p.timing && low16 p.timing < third16 p.timing && 1 <= top16 p.timing && top16 p.timing <= 1000 &&
    1 <= low16 p.counts && low16 p.counts <= second16 p.counts &&
    third16 p.counts <= top16 p.counts && top16 p.counts <= BPS

structure Bound where
  (unitByte kind flags dec : UInt64)
  params : Params
  mint : Pubkey
  poolA : Pubkey
  poolB : Pubkey
  look : Looked
  (venue hopVenue depth hopDepth : UInt64)

/-- The unit byte, the two venues and the two least depths of the data of `Init` and `InitHop`. -/
structure Head where
  (unit venue hopVenue depth hopDepth : UInt64)

@[inline] def initData : Query (Fin n) 24 (Head × Params) := do
  Query.check ((← Query.ixLen) == 24) errData
  let head ← Query.arg 0
  Query.check (head >>> 48 == 0) errData
  -- no least depth is taken: bytes 4 and 5, the two exponents that the account records, are 0
  Query.check (both ((head >>> 32) &&& 0xFF == 0) ((head >>> 40) &&& 0xFF == 0)) errParams
  let params : Params := ⟨← Query.arg 8, ← Query.arg 16⟩
  Query.check (paramsFit params) errParams
  return (⟨(head >>> 8) &&& 0xFF, (head >>> 16) &&& 0xFF, (head >>> 24) &&& 0xFF, (head >>> 32) &&& 0xFF,
    (head >>> 40) &&& 0xFF⟩, params)

/-- The unit byte as `unit + 128`. -/
@[inline] def biasedWord (byte : UInt64) : UInt64 := (byte ^^^ 0x80) &&& 0xFF

/-- The decimals of the two sides of a pool: words of an AMM v4 pool, bytes of a CPMM pool. A Whirlpool and a PumpSwap
pool hold none: the base's are `base`, the quote's `quote`, and `baseSecond` says which side is which. The CPMM bytes
are asked of a CPMM pool only; a PumpSwap pool ends before them. -/
@[inline] def decimalsOf (venue : UInt64) (pool : Fin n) (baseSecond : Bool) (base quote : UInt64) :
    Query (Fin n) l (UInt64 × UInt64) := do
  let coin ← Query.word pool Pool.coinDec
  let pc ← Query.word pool Pool.pcDec
  let cpmm := venue == Venue.raydiumCpmm
  let first ← Query.byte pool (pick cpmm Cpmm.dec0 0)
  let second ← Query.byte pool (pick cpmm Cpmm.dec1 0)
  let mints := venue == Venue.whirlpool || venue == Venue.pumpSwap || venue == Venue.meteoraDlmm ||
    venue == Venue.raydiumClmm || venue == Venue.meteoraDamm
  return (pick mints (pick baseSecond quote base) (pick cpmm first.toUInt64 coin),
    pick mints (pick baseSecond base quote) (pick cpmm second.toUInt64 pc))

/-- Where a pool of a venue holds the mint of its first and of its second side. -/
@[inline] def firstMintAt (venue : UInt64) : UInt64 :=
  pick (venue == Venue.meteoraDamm) Damm.mintA (pick (venue == Venue.raydiumClmm) Clmm.mint0
    (pick (venue == Venue.meteoraDlmm) Dlmm.mintX (pick (venue == Venue.pumpSwap) Pump.baseMint
    (pick (venue == Venue.whirlpool) Whirl.mintA (pick (venue == Venue.raydiumCpmm) Cpmm.mint0 Pool.coinMint)))))
@[inline] def secondMintAt (venue : UInt64) : UInt64 :=
  pick (venue == Venue.meteoraDamm) Damm.mintB (pick (venue == Venue.raydiumClmm) Clmm.mint1
    (pick (venue == Venue.meteoraDlmm) Dlmm.mintY (pick (venue == Venue.pumpSwap) Pump.quoteMint
    (pick (venue == Venue.whirlpool) Whirl.mintB (pick (venue == Venue.raydiumCpmm) Cpmm.mint1 Pool.pcMint)))))

/-! ### The extensions of a Token-2022 mint

The data has no loop, so the entries are walked by a fixed number of steps without a branch. A step that is at the end
(fewer than 4 bytes left, or type 0) stays there. -/

/-- Where the walk stands once an entry of `PermanentDelegate` was passed: behind the end of every mint. -/
abbrev PASSED : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- One step. The walk is the position of the next entry, or `PASSED`. A step that has nothing to read stays where it
is. `size - 4` does not wrap: a mint has 82 bytes or more. -/
@[inline] def walkStep (mint : Fin n) (size pos : UInt64) : Query (Fin n) l UInt64 := do
  let inside : Bool := decide (pos <= size - (4 : UInt64))
  let head := (← Query.tag mint (pick inside pos 0)).toUInt64
  let kind : UInt64 := head &&& 0xFFFF
  let live : UInt64 := pick (inside && kind != 0) 1 0
  let next : UInt64 := pick (kind == Ext.permanentDelegate) PASSED (pos + (4 : UInt64) + (head >>> (16 : UInt64)))
  Query.pure (pick (live != 0) next pos)

/-- Four steps. Written with `do`, so that the steps nest to the right. -/
@[inline] def walk4 (mint : Fin n) (size : UInt64) (w : UInt64) : Query (Fin n) l UInt64 := do
  let a ← walkStep mint size w
  let b ← walkStep mint size a
  let c ← walkStep mint size b
  walkStep mint size c

/-- No permanent delegate: the mint has at most 8 entries and none of them is one. Each step is code, and 24 of them do
not compile, so a mint with more entries is refused. -/
@[inline] def checkNoDelegate (mint : Fin n) : Query (Fin n) l Unit := do
  let size ← Query.size mint
  let v ← walk4 mint size Ext.entries
  let w ← walk4 mint size v
  let more ← walkStep mint size w
  -- no delegate, and one more step leaves the walk where it stands
  Query.check (w != PASSED && more == w) errMint

/-- The venues whose pools store their price. -/
@[inline] def storesPrice (venue : UInt64) : Bool :=
  either (venue == Venue.whirlpool)
    (either (venue == Venue.meteoraDlmm) (either (venue == Venue.raydiumClmm) (venue == Venue.meteoraDamm)))

/-- The base mint is initialized and is a mint of SPL Token, 82 bytes; beside a CPMM or PumpSwap pool or a Whirlpool it
a DLMM, CLMM or DAMM v2 pool may be one of Token-2022. `cpmm` is set for the two venues whose price is read from vaults, `whirl` for
those whose price the pool stores. -/
@[inline] def checkBaseMint (cpmm whirl : Bool) (mint : Fin n) : Query (Fin n) l Unit := do
  let owner ← readOwner mint
  Query.check (either (isKey owner Ids.TOKEN) (both (either cpmm whirl) (isKey owner Ids.TOKEN_2022))) errMint
  checkShape mint Tok.mintSize Ext.mint errMint
  Query.check ((← Query.byte mint Tok.initialized) == 1) errMint
  -- The price of a CPMM or PumpSwap pool is a ratio of vault balances: an issuer who can take from a vault could set it. The mint
  -- beside a Raydium AMM v4 pool has the base length, and a stored price is not read from the vaults.
  Query.branch cpmm (checkNoDelegate mint) (Query.pure ())

/-- Accounts 1 to 4 are the pool's places, 6 the base mint; the other side of the pool is USDC. -/
@[inline] def readInit (slot time : UInt64) : Query (Fin 7) 24 (Bound × PoolSeen) := do
  let (head, params) ← initData
  let unitByte := head.unit
  Query.check (both (head.hopVenue == 0) (head.hopDepth == 0)) errData
  let p ← readVenue head.venue 1 2 3 4 time
  checkOpen (head.venue == Venue.whirlpool) 1 4 time
  checkActive (head.venue == Venue.meteoraDlmm) (head.venue == Venue.meteoraDamm) 1 slot time
  let pump := head.venue == Venue.pumpSwap
  checkConfig pump 5
  let cpmm := head.venue == Venue.raydiumCpmm
  let coinAt := firstMintAt head.venue
  let pcAt := secondMintAt head.venue
  let isCoin ← Query.same (.account 6) (.field 1 coinAt)
  let isPc ← Query.same (.account 6) (.field 1 pcAt)
  let coinUsdc ← pubkeyFieldEqConst 1 coinAt Ids.USDC
  let pcUsdc ← pubkeyFieldEqConst 1 pcAt Ids.USDC
  Query.check ((isCoin && pcUsdc) || (isPc && coinUsdc)) errPair
  checkBaseMint (either cpmm pump) (storesPrice head.venue) 6
  -- the offset is 0 where no CPMM pool names a program there
  Query.check (!cpmm || (← Query.same (.owner 6) (.field 1 (pick cpmm (pick isPc Cpmm.program1 Cpmm.program0) 0)))) errMint
  let baseDec := (← Query.byte 6 Tok.decimals).toUInt64
  let (coinDec, pcDec) ← decimalsOf head.venue 1 isPc baseDec 6
  let dec := pick isPc pcDec coinDec
  Query.check (pick isPc coinDec pcDec == 6) errMint
  Query.check (baseDec == dec) errMint
  Query.check (exponentFits dec (biasedWord unitByte)) errParams
  return (⟨unitByte, kindPool.toUInt64, pick isPc 1 0, dec, params, ← readKey 6, ← readKey 1, ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩, head.venue, 0, head.depth, 0⟩, p)

/-- Accounts 1 to 4 are the places of the pool against wSOL, 5 to 8 those of the wSOL / USDC pool, 10 the base mint. -/
@[inline] def readInitHop (slot time : UInt64) : Query (Fin 11) 24 (Bound × PoolSeen × PoolSeen) := do
  let (head, params) ← initData
  let unitByte := head.unit
  let p ← readVenue head.venue 1 2 3 4 time
  let q ← readVenue head.hopVenue 5 6 7 8 time
  checkOpen (head.venue == Venue.whirlpool) 1 4 time
  checkOpen (head.hopVenue == Venue.whirlpool) 5 8 time
  checkActive (head.venue == Venue.meteoraDlmm) (head.venue == Venue.meteoraDamm) 1 slot time
  checkActive (head.hopVenue == Venue.meteoraDlmm) (head.hopVenue == Venue.meteoraDamm) 5 slot time
  let pump := head.venue == Venue.pumpSwap
  let hopPump := head.hopVenue == Venue.pumpSwap
  -- beside a PumpSwap pool the other pool is a Whirlpool: one transaction has room for no other pair
  Query.check (both (implies pump (head.hopVenue == Venue.whirlpool))
    (implies hopPump (head.venue == Venue.whirlpool))) errVenue
  checkConfig (either pump hopPump) 9
  -- the second pool is one of the listed wSOL / USDC pools, each on its own exchange
  let amm ← keyEqConst (.account 5) Ids.HOP_RAYDIUM
  let whirl ← keyEqConst (.account 5) Ids.HOP_WHIRLPOOL
  let clmm ← keyEqConst (.account 5) Ids.HOP_CLMM
  Query.check (either (either (both (head.hopVenue == Venue.raydiumV4) amm) (both (head.hopVenue == Venue.whirlpool) whirl))
    (both (head.hopVenue == Venue.raydiumClmm) clmm)) errHop
  let cpmm := head.venue == Venue.raydiumCpmm
  let coinAt := firstMintAt head.venue
  let pcAt := secondMintAt head.venue
  let hopCoinAt := firstMintAt head.hopVenue
  let hopPcAt := secondMintAt head.hopVenue
  let isCoin ← Query.same (.account 10) (.field 1 coinAt)
  let isPc ← Query.same (.account 10) (.field 1 pcAt)
  let coinSol ← pubkeyFieldEqConst 1 coinAt Ids.WSOL
  let pcSol ← pubkeyFieldEqConst 1 pcAt Ids.WSOL
  Query.check ((isCoin && pcSol) || (isPc && coinSol)) errPair
  Query.check (!(← keyEqConst (.account 10) Ids.USDC) && !(← keyEqConst (.account 10) Ids.WSOL)) errPair
  -- the hop: wSOL against USDC, in either order
  let solIsCoin ← pubkeyFieldEqConst 5 hopCoinAt Ids.WSOL
  let solIsPc ← pubkeyFieldEqConst 5 hopPcAt Ids.WSOL
  let usdcIsCoin ← pubkeyFieldEqConst 5 hopCoinAt Ids.USDC
  let usdcIsPc ← pubkeyFieldEqConst 5 hopPcAt Ids.USDC
  Query.check ((solIsCoin && usdcIsPc) || (solIsPc && usdcIsCoin)) errPair
  checkBaseMint (either cpmm pump) (storesPrice head.venue) 10
  Query.check (!cpmm || (← Query.same (.owner 10) (.field 1 (pick cpmm (pick isPc Cpmm.program1 Cpmm.program0) 0)))) errMint
  let baseDec := (← Query.byte 10 Tok.decimals).toUInt64
  let (coinDec, pcDec) ← decimalsOf head.venue 1 isPc baseDec 9
  let dec := pick isPc pcDec coinDec
  Query.check (pick isPc coinDec pcDec == 9) errMint
  let (hopCoinDec, hopPcDec) ← decimalsOf head.hopVenue 5 solIsPc 9 6
  Query.check (pick solIsPc hopPcDec hopCoinDec == 9 && pick solIsPc hopCoinDec hopPcDec == 6) errMint
  Query.check (baseDec == dec) errMint
  Query.check (exponentFits dec (biasedWord unitByte)) errParams
  let flags := pick isPc 1 0 ||| pick solIsPc 2 0
  return (⟨unitByte, kindHop.toUInt64, flags, dec, params, ← readKey 10, ← readKey 1, ← readKey 5, ⟨0, 0, 0, 0⟩, head.venue, head.hopVenue, head.depth,
    head.hopDepth⟩, p, q)

/-- The words of a new account. The first look is `M` and the pending look; nothing is published. The account was
    created for this instruction, so every other byte is zero. -/
@[inline] def initWrites (slot time : UInt64) (b : Bound) : Writes :=
  Writes.put 0 priceDiscriminator <|
  Writes.put Off.state (b.kind ||| (b.flags <<< 8) ||| (b.dec <<< 16)) <|
  Writes.put Off.mark b.look.spot <|
  Writes.put Off.pending b.look.spot <|
  Writes.put Off.pendingSlot slot <|
  Writes.put Off.look (slot <<< 16) <|
  Writes.put Off.level 1 <|
  putPubkey Off.feedId b.mint <|
  Writes.put Off.exponent EXPONENT_E6 <|
  Writes.put Off.pendingTime time <|
  Writes.put Off.timing b.params.timing <|
  Writes.put Off.counts b.params.counts <|
  putPubkey Off.sourceA b.poolA <|
  putPubkey Off.sourceB b.poolB <|
  Writes.put Venue.word (withVenues b.unitByte b.venue b.hopVenue b.depth b.hopDepth) <|
  Writes.put Off.reserve b.look.reserve <|
  Writes.put Off.hopReserve b.look.hopReserve <|
  Writes.put Off.burned b.look.burnedBps <|
  Writes.put Off.layout layoutVersion <|
  Writes.put Off.lookPrice b.look.spot <|
  Writes.nil

/-- A new price account: this program's, 304 bytes, zero in its first word, signing. -/
@[inline] def freshSpec : AccountSpec (Fin n) :=
  { writable := true, signer := true, owner := .program, minSize := priceSize, exactSize := some priceSize,
    tag := some (0, 0), errTag := Err.accountAlreadyInitialized }

/-! The specs ask what the smallest of the venues needs; each reader asks for its own exact sizes. -/

@[inline] def poolSpec : AccountSpec (Fin n) := { minSize := Pump.minSize, errSize := errPool }
@[inline] def vaultSpec : AccountSpec (Fin n) := { minSize := Tok.accountSize, errSize := errVault }
@[inline] def baseMintSpec : AccountSpec (Fin n) := { minSize := Tok.mintSize, errSize := errMint }

@[inline] def initHandler (slot time : UInt64) : Handler 1 (Fin 7) 24 (Bound × PoolSeen) Bound where
  targets := fun _ => 0
  specs := [(0, freshSpec), (1, poolSpec), (2, vaultSpec), (3, vaultSpec), (6, baseMintSpec)]
  read := readInit slot time
  compute := fun (b, p) _ => do
    let look ← lookPool p b.flags (exponentOf b.dec (biasedWord b.unitByte))
    Query.Scalar.require (deepPool p b.flags (withVenues 0 0 0 b.depth b.hopDepth)) errDepth
    Query.Scalar.require (priceFits look.spot) errPrice
    return { b with look := look }
  fields := fun _ _ _ b => initWrites slot time b
  event := fun _ _ b => ⟨0, b.look.spot, b.look.reserve, b.look.hopReserve, b.look.burnedBps⟩

@[inline] def initHopHandler (slot time : UInt64) : Handler 1 (Fin 11) 24 (Bound × PoolSeen × PoolSeen) Bound where
  targets := fun _ => 0
  specs := [(0, freshSpec), (1, poolSpec), (2, vaultSpec), (3, vaultSpec),
    (5, poolSpec), (6, vaultSpec), (7, vaultSpec), (10, baseMintSpec)]
  read := readInitHop slot time
  compute := fun (b, p, q) _ => do
    let look ← lookHop p q b.flags (exponentOf b.dec (biasedWord b.unitByte))
    Query.Scalar.require (deepHop p q b.flags (withVenues 0 0 0 b.depth b.hopDepth)) errDepth
    Query.Scalar.require (priceFits look.spot) errPrice
    return { b with look := look }
  fields := fun _ _ _ b => initWrites slot time b
  event := fun _ _ b => ⟨1, b.look.spot, b.look.reserve, b.look.hopReserve, b.look.burnedBps⟩

/-! ### `Refresh` and `RefreshHop` -/

/-- The words of a pool's price account that a look reads. -/
structure State where
  (state mark pending pendingSlot pendingTime timing counts unitWord : UInt64)
  (price conf publishTime postedSlot obsSlot signedSlot gap span calm settled : UInt64)

@[inline] def readState : Query (Fin n.succ) l State := do
  return ⟨← Query.word 0 Off.state, ← Query.word 0 Off.mark, ← Query.word 0 Off.pending,
    ← Query.word 0 Off.pendingSlot, ← Query.word 0 Off.pendingTime, ← Query.word 0 Off.timing,
    ← Query.word 0 Off.counts, ← Query.word 0 Off.unit, ← Query.word 0 Off.price, ← Query.word 0 Off.conf,
    ← Query.word 0 Off.publishTime, ← Query.word 0 Off.postedSlot, ← Query.word 0 Off.obsSlot,
    ← Query.word 0 Off.signedSlot, ← Query.word 0 Off.gap, ← Query.word 0 Off.span, ← Query.word 0 Off.calm,
    ← Query.word 0 Off.settled⟩

/-- What a look writes. -/
structure Step where
  (state mark pending pendingSlot pendingTime : UInt64)
  (price conf publishTime postedSlot obsSlot signedSlot gap span calm settled : UInt64)
  (reserve hopReserve burnedBps look lookPrice : UInt64)

/-- One look `x` at `slot` and `time`: the rules above. -/
@[inline] def step (s : State) (x : Looked) (slot time : UInt64) : Query.Scalar Step := do
  let spot := x.spot
  Query.Scalar.require (priceFits spot) errPrice
  let kind := s.state &&& 0xFF
  let flags := (s.state >>> 8) &&& 0xFF
  let dec := (s.state >>> 16) &&& 0xFF
  let seeded := (s.state >>> 24) &&& 0xFF
  let run := s.state >>> 32
  let restSlots := low16 s.timing
  let restSeconds := second16 s.timing
  let gapSlots := third16 s.timing
  let capBps := top16 s.timing
  let nMin := low16 s.counts
  let nInit := second16 s.counts
  let stale := lapsed slot s.pendingSlot gapSlots
  let sample := pick (stale != 0) 0 (rested slot time s.pendingSlot s.pendingTime restSlots restSeconds)
  let most ← Query.Scalar.mulDiv s.mark capBps BPS
  let v := closer s.pending spot s.mark
  let moved := clamp v s.mark most
  let mark := pick (sample != 0) moved s.mark
  let nearer := nearest s.pending spot s.mark
  let anew := stale ||| sample
  let pending := pick (anew != 0) spot nearer
  let pendingSlot := pick (anew != 0) slot s.pendingSlot
  let pendingTime := pick (anew != 0) time s.pendingTime
  let sampled := pick (sample != 0) (nextRun run seeded moved v) run
  let run := pick (stale != 0) 0 sampled
  let seededNow := nowSeeded seeded sample run nInit
  let publish := publishes sample seededNow run nMin
  let low ← Query.Scalar.mulDiv mark (third16 s.counts) BPS
  let high ← Query.Scalar.mulDiv mark (top16 s.counts) BPS
  let conf := confidence (distance spot mark) low high
  let state := kind ||| (flags <<< 8) ||| (dec <<< 16) ||| (seededNow <<< 24) ||| (run <<< 32)
  -- the last sample's distance from `M`; after a silence the look's, the only one there is
  let gap := pick (stale != 0) (distance spot s.mark) (pick (sample != 0) (distance v mark) s.gap)
  let limit ← Query.Scalar.mulDiv mark SETTLE_GAP_BPS BPS
  let elapsed := slot - s.pendingSlot
  let span := nextSpan run s.span elapsed sample
  let unsettle := unsettles stale elapsed gap limit
  let calm := nextCalm unsettle sample s.calm
  let settled := nextSettled unsettle sample seededNow calm s.settled
  return ⟨state, mark, pending, pendingSlot, pendingTime, pick (publish != 0) mark s.price,
    pick (publish != 0) conf s.conf, pick (publish != 0) time s.publishTime, pick (publish != 0) slot s.postedSlot,
    pick (publish != 0) slot s.obsSlot, pick (publish != 0) slot s.signedSlot, gap, span, calm, settled,
    x.reserve, x.hopReserve, x.burnedBps, lookWord spot mark slot, spot⟩

@[inline] def stepWrites (r : Step) : Writes :=
  Writes.put Off.state r.state <|
  Writes.put Off.mark r.mark <|
  Writes.put Off.pending r.pending <|
  Writes.put Off.pendingSlot r.pendingSlot <|
  Writes.put Off.price r.price <|
  Writes.put Off.conf r.conf <|
  Writes.put Off.publishTime r.publishTime <|
  Writes.put Off.pendingTime r.pendingTime <|
  Writes.put Off.postedSlot r.postedSlot <|
  Writes.put Off.obsSlot r.obsSlot <|
  Writes.put Off.signedSlot r.signedSlot <|
  Writes.put Off.gap r.gap <|
  Writes.put Off.span r.span <|
  Writes.put Off.reserve r.reserve <|
  Writes.put Off.hopReserve r.hopReserve <|
  Writes.put Off.burned r.burnedBps <|
  Writes.put Off.calm r.calm <|
  Writes.put Off.settled r.settled <|
  Writes.put Off.look r.look <|
  Writes.put Off.lookPrice r.lookPrice <|
  Writes.nil

/-- A price account of this program. -/
@[inline] def priceSpec : AccountSpec (Fin n) :=
  { writable := true, owner := .program, minSize := priceSize, exactSize := some priceSize,
    magic := some (0, priceDiscriminator) }

@[inline] def kindIs (kind : UInt8) : Query (Fin n.succ) l Unit := do
  Query.check ((← Query.ixLen) == 1) errData
  Query.check ((← Query.byte 0 Off.state) == kind) errKind

@[inline] def readRefresh (time : UInt64) : Query (Fin 6) 1 (State × PoolSeen) := do
  kindIs kindPool
  Query.check (← Query.same (.account 1) (.field 0 Off.sourceA)) errPool
  let venues ← Query.word 0 Venue.word
  let p ← readVenue (venueIn venues Venue.first) 1 2 3 4 time
  checkConfig (venueIn venues Venue.first == Venue.pumpSwap) 5
  return (← readState, p)

@[inline] def readRefreshHop (time : UInt64) : Query (Fin 10) 1 (State × PoolSeen × PoolSeen) := do
  kindIs kindHop
  Query.check (← Query.same (.account 1) (.field 0 Off.sourceA)) errPool
  Query.check (← Query.same (.account 5) (.field 0 Off.sourceB)) errPool
  let venues ← Query.word 0 Venue.word
  let p ← readVenue (venueIn venues Venue.first) 1 2 3 4 time
  let q ← readVenue (venueIn venues Venue.second) 5 6 7 8 time
  checkConfig (either (venueIn venues Venue.first == Venue.pumpSwap) (venueIn venues Venue.second == Venue.pumpSwap)) 9
  return (← readState, p, q)

/-- The exponent of an account that `Init` wrote. -/
@[inline] def exponentIn (s : State) : UInt64 := exponentOf ((s.state >>> 16) &&& 0xFF) (biasedWord (s.unitWord &&& 0xFF))

@[inline] def refreshHandler (time : UInt64) : Handler 1 (Fin 6) 1 (State × PoolSeen) Step where
  targets := fun _ => 0
  specs := [(0, priceSpec), (1, poolSpec), (2, vaultSpec), (3, vaultSpec)]
  read := readRefresh time
  compute := fun (s, p) slot => do
    let x ← lookPool p ((s.state >>> 8) &&& 0xFF) (exponentIn s)
    Query.Scalar.require (deepPool p ((s.state >>> 8) &&& 0xFF) s.unitWord) errDepth
    step s x slot time
  fields := fun _ _ _ r => stepWrites r
  event := fun _ slot r => ⟨2, r.mark, r.price, r.state, slot⟩

@[inline] def refreshHopHandler (time : UInt64) : Handler 1 (Fin 10) 1 (State × PoolSeen × PoolSeen) Step where
  targets := fun _ => 0
  specs := [(0, priceSpec), (1, poolSpec), (2, vaultSpec), (3, vaultSpec), (5, poolSpec),
    (6, vaultSpec), (7, vaultSpec)]
  read := readRefreshHop time
  compute := fun (s, p, q) slot => do
    let x ← lookHop p q ((s.state >>> 8) &&& 0xFF) (exponentIn s)
    Query.Scalar.require (deepHop p q ((s.state >>> 8) &&& 0xFF) s.unitWord) errDepth
    step s x slot time
  fields := fun _ _ _ r => stepWrites r
  event := fun _ slot r => ⟨3, r.mark, r.price, r.state, slot⟩

/-! ### Pyth -/

@[inline] def pythSpec : AccountSpec (Fin 2) := { minSize := Pyth.size, errSize := errPyth }

/-- The account is the receiver's price update with full verification of the feed `fid`. -/
@[inline] def checkPyth (fid : Query.Key (Fin 2)) : Query (Fin 2) l Unit := do
  Query.check (← keyEqConst (.owner 1) Ids.PYTH_RECEIVER) errPyth
  Query.check ((← Query.word 1 0) == priceDiscriminator) errPyth
  Query.check ((← Query.byte 1 Pyth.level) == 1) errPyth
  Query.check (← Query.same (.field 1 Pyth.feedId) fid) errPyth

structure PythBound where
  (unitByte maxAge confLimit : UInt64)
  feed : Pubkey
  mint : Pubkey
  account : Pubkey

/-- The mint names the source: its feed id and its push account are compiled in. -/
@[inline] def readInitPyth : Query (Fin 2) 56 PythBound := do
  Query.check ((← Query.ixLen) == 56) errData
  let head ← Query.arg 0
  Query.check (head >>> 16 == 0) errData
  let unitByte := (head >>> 8) &&& 0xFF
  let mint ← argPubkey 8
  let maxAge ← Query.arg 40
  let confLimit ← Query.arg 48
  Query.check (unitFits (biasedWord unitByte) && 1 <= maxAge && maxAge <= 86400 && confLimit <= BPS) errParams
  let atSol ← keyEqConst (.account 1) Ids.SOL_ACCOUNT
  let atJup ← keyEqConst (.account 1) Ids.JUP_ACCOUNT
  Query.check (← keyEqConst (.owner 1) Ids.PYTH_RECEIVER) errPyth
  Query.check ((← Query.word 1 0) == priceDiscriminator) errPyth
  Query.check ((← Query.byte 1 Pyth.level) == 1) errPyth
  let feed ← readFeed
  let isSol := mint == Ids.WSOL && atSol && feed == Ids.SOL_FEED
  let isJup := mint == Ids.JUP && atJup && feed == Ids.JUP_FEED
  Query.check (isSol || isJup) errPyth
  return ⟨unitByte, maxAge, confLimit, feed, mint, ← readKey 1⟩
where
  readFeed : Query (Fin 2) 56 Pubkey := do
    return ⟨← Query.word 1 Pyth.feedId, ← Query.word 1 (Pyth.feedId + 8), ← Query.word 1 (Pyth.feedId + 16),
      ← Query.word 1 (Pyth.feedId + 24)⟩

@[inline] def initPythHandler : Handler 1 (Fin 2) 56 PythBound PythBound where
  targets := fun _ => 0
  specs := [(0, freshSpec), (1, pythSpec)]
  read := readInitPyth
  compute := fun b _ => Pure.pure b
  fields := fun _ _ _ b =>
    Writes.put 0 priceDiscriminator <|
    Writes.put Off.state kindPyth.toUInt64 <|
    Writes.put Off.level 1 <|
    putPubkey Off.feedId b.mint <|
    Writes.put Off.exponent EXPONENT_E6 <|
    putPubkey Off.sourceA b.account <|
    putPubkey Off.sourceB b.feed <|
    Writes.put Off.unit b.unitByte <|
    Writes.put Off.maxAge b.maxAge <|
    Writes.put Off.confLimit b.confLimit <|
    Writes.put Off.layout layoutVersion <|
    Writes.nil
  event := fun _ _ _ => ⟨4, 0, 0, 0, 0⟩

structure PythSeen where
  (price conf publishTime postedSlot : UInt64)
  (expo : UInt32)
  (unit maxAge confLimit storedTime : UInt64)

@[inline] def readRefreshPyth : Query (Fin 2) 1 PythSeen := do
  kindIs kindPyth
  Query.check (← Query.same (.account 1) (.field 0 Off.sourceA)) errPyth
  checkPyth (.field 0 Off.sourceB)
  return ⟨← Query.word 1 Pyth.price, ← Query.word 1 Pyth.conf, ← Query.word 1 Pyth.publishTime,
    ← Query.word 1 Pyth.postedSlot, ← Query.tag 1 Pyth.exponent, ← Query.word 0 Off.unit,
    ← Query.word 0 Off.maxAge, ← Query.word 0 Off.confLimit, ← Query.word 0 Off.publishTime⟩

structure PythStep where
  (price conf publishTime postedSlot : UInt64)

/-- The published price goes straight through, converted to `10^unit` tokens: the price rounded down, the confidence
    up. No sampling. -/
@[inline] def pythStep (s : PythSeen) (slot time : UInt64) : Query.Scalar PythStep := do
  let price := s.price
  -- a price of the i64 that is above zero
  Query.Scalar.require (price != 0 && price >>> 63 == 0) errPrice
  Query.Scalar.require (s.publishTime >>> 63 == 0 && s.postedSlot <= slot) errStale
  Query.Scalar.require (s.publishTime <= time + Pyth.maxAhead) errStale
  Query.Scalar.require (s.publishTime >= time || time - s.publishTime <= s.maxAge) errStale
  Query.Scalar.require (s.publishTime >= s.storedTime) errNotNewer
  let allowed ← Query.Scalar.mulDiv price s.confLimit BPS
  Query.Scalar.require (s.conf <= allowed) errWide
  -- the exponent is an i32 from -18 to 0
  let expo := s.expo.toUInt64
  Query.Scalar.require (expo == 0 || expo >= 0xffffffee) errPyth
  let places := pick (expo == 0) 0 (0x100000000 - expo)
  -- 10^(unit + 6 - places)
  let have_ := biasedWord (s.unit &&& 0xFF)
  let need := 122 + places
  let up := have_ >= need
  let k := pick up (have_ - need) (need - have_)
  Query.Scalar.require (k <= MAX_EXP) errPrice
  let scale := pow10 k
  let mul := pick up scale 1
  let div := pick up 1 scale
  let out ← Query.Scalar.mulDiv price mul div
  Query.Scalar.require (priceFits out) errPrice
  let down ← Query.Scalar.mulDiv s.conf mul div
  let back ← Query.Scalar.mulDiv down div mul
  return ⟨out, pick (back < s.conf) (down + 1) down, s.publishTime, s.postedSlot⟩

@[inline] def refreshPythHandler (time : UInt64) : Handler 1 (Fin 2) 1 PythSeen PythStep where
  targets := fun _ => 0
  specs := [(0, priceSpec), (1, pythSpec)]
  read := readRefreshPyth
  compute := fun s slot => pythStep s slot time
  fields := fun _ _ _ r =>
    Writes.put Off.price r.price <|
    Writes.put Off.conf r.conf <|
    Writes.put Off.publishTime r.publishTime <|
    Writes.put Off.postedSlot r.postedSlot <|
    Writes.put Off.obsSlot r.postedSlot <|
    Writes.put Off.signedSlot r.postedSlot <|
    -- the published price goes straight through: settled as soon as it is written; its age is the consumer's check
    Writes.put Off.settled 1 <|
    Writes.nil
  event := fun _ slot r => ⟨5, r.price, r.conf, r.publishTime, slot⟩

/-! ### Dispatch -/

def initEntry (input : Ptr) : SolanaM Unit := do
  unroll_entry (Handler.entryTimed (fun now => initHandler now.slot now.unixTime) Handler.getClockNow
    errAccounts input)

-- every reader is inlined here twice: the compiler's own limit is too low for seven venues
set_option maxHeartbeats 400000 in
def initHopEntry (input : Ptr) : SolanaM Unit := do
  unroll_entry (Handler.entryTimed (fun now => initHopHandler now.slot now.unixTime) Handler.getClockNow
    errAccounts input)

def refreshEntry (input : Ptr) : SolanaM Unit := do
  unroll_entry (Handler.entryTimed (fun now => refreshHandler now.unixTime) Handler.getClockNow errAccounts input)

def refreshHopEntry (input : Ptr) : SolanaM Unit := do
  unroll_entry (Handler.entryTimed (fun now => refreshHopHandler now.unixTime) Handler.getClockNow errAccounts input)

def initPythEntry (input : Ptr) : SolanaM Unit := do
  unroll_entry (Handler.entryTimed (fun _ => initPythHandler) Handler.getClockNow errAccounts input)

def refreshPythEntry (input : Ptr) : SolanaM Unit := do
  unroll_entry (Handler.entryTimed (fun now => refreshPythHandler now.unixTime) Handler.getClockNow
    errAccounts input)

/- One row an opcode, each with its number of accounts; the entry refuses an account named twice. A pool takes four
places whatever its venue, so a further venue changes neither these rows nor what is proved of them. -/
def rows : CheckedDispatch.OpcodeRows :=
  [(0, CheckedDispatch.exactly 7 initEntry), (1, CheckedDispatch.exactly 11 initHopEntry),
   (2, CheckedDispatch.exactly 6 refreshEntry), (3, CheckedDispatch.exactly 10 refreshHopEntry),
   (4, CheckedDispatch.exactly 2 initPythEntry), (5, CheckedDispatch.exactly 2 refreshPythEntry)]

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry [LeanSVM.Verify.CheckedDispatch.dispatchRows, LeanSVM.Verify.CheckedDispatch.selectOp]
    (CheckedDispatch.dispatchRows rows errData input)

end PerpUpG0004.Price
