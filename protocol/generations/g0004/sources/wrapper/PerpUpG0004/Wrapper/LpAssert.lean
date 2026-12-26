/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcode 17, AssertPortfolio: what a trader's portfolio holds in one market, stated in the transaction.
  An instruction beside a trade, which fails with it if a selected condition does not hold. It reads two
  accounts and changes nothing. The data are the released ones.
-/
import PerpUpG0004.Wrapper.LpMath
import PerpUpG0004.Wrapper.LpSupport

open LeanSVM

namespace PerpUpG0004.Wrapper

/-! [0 portfolio, 1 market]; data 51: mask @1, market number @2, side @10, raw quantity @11, unpaid gain
    @19, free capital @27, backing @35, effective quantity @43. Bit by bit, the first that fails decides:
    0 side and raw quantity; 1 nothing to close; 2 unpaid gain at most; 3 free capital at least; 4 unpaid
    gain; 5 free capital; 6 free and locked capital; 7 effective quantity. -/
namespace Said
  abbrev mask      : UInt64 := 1
  abbrev marketId  : UInt64 := 2
  abbrev side      : UInt64 := 10
  abbrev raw       : UInt64 := 11
  abbrev profit    : UInt64 := 19
  abbrev free      : UInt64 := 27
  abbrev backing   : UInt64 := 35
  abbrev effective : UInt64 := 43
end Said

/-- A portfolio of the release's DEX in Core. -/
@[noinline] def requirePortfolio (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← ownedByCore a) errPortfolio
  SolanaM.require ((← AccountView.dataLen a) == portfolioSize) errPortfolio
  let p := AccountView.dataPtr a
  SolanaM.require ((← loadU32 p 0) == portfolioMagic) errPortfolio
  SolanaM.require (← keyIs (p + Pfl.dex) DEX_0 DEX_1 DEX_2 DEX_3) errPortfolio

/-- The market of the DEX with the number `id`, in any state but closed. A market can be made again at
    the address of a closed one, with another number. -/
@[noinline] def requireMarket (a : AccountView) (id : UInt64) : SolanaM Unit := do
  SolanaM.require (← ownedByCore a) errMarketId
  SolanaM.require ((← AccountView.dataLen a) == marketSize) errMarketId
  let m := AccountView.dataPtr a
  SolanaM.require ((← loadU32 m 0) == marketMagic) errMarketId
  SolanaM.require (← keyIs (m + Mkt.dex) DEX_0 DEX_1 DEX_2 DEX_3) errMarketId
  SolanaM.require (id != 0 && (← loadU64 m Mkt.marketId) == id) errMarketId
  SolanaM.require ((← loadU8 m Mkt.status) <= 2) errMarketId

/-- `found` is the position seen so far, or 0. Key and number name one market: a position with only one
    of them is refused, and so is a second one. Positions of other markets are passed by. -/
@[noinline] def seeLeg (leg key id found : UInt64) : SolanaM UInt64 := do
  if (← loadU8 leg Leg.active) == 0 then return found
  let same ← pubkeyEq (leg + Leg.market) key
  let named := (← loadU64 leg Leg.marketId) == id
  if !same && !named then return found
  SolanaM.require (same && named && found == 0) errPortfolio
  return leg

/-- The portfolio's position in the market, or 0. -/
@[noinline] def findLeg (portfolio market : AccountView) (id : UInt64) : SolanaM UInt64 := do
  let key := AccountView.keyPtr market
  let a := AccountView.dataPtr portfolio + Pfl.legs
  let found ← seeLeg a key id 0
  let found ← seeLeg (a + legSize) key id found
  let found ← seeLeg (a + 2 * legSize) key id found
  let found ← seeLeg (a + 3 * legSize) key id found
  let found ← seeLeg (a + 4 * legSize) key id found
  let found ← seeLeg (a + 5 * legSize) key id found
  let found ← seeLeg (a + 6 * legSize) key id found
  seeLeg (a + 7 * legSize) key id found

/-- The contracts that `raw` units of a side are worth, rounded down, as Core counts them. -/
@[noinline] def worth (m side raw : UInt64) : SolanaM UInt64 := do
  let units ← if side == 1 then loadU64 m Mkt.rawLong else loadU64 m Mkt.rawShort
  let contracts ← if side == 1 then loadU64 m Mkt.oiLong else loadU64 m Mkt.oiShort
  return if units <= contracts then raw else quotient raw contracts units

/-- Bits 0 and 1. -/
@[noinline] def checkHeld (data side raw effective : UInt64) : SolanaM Unit := do
  let mask := (← loadU8 data Said.mask).toUInt64
  if mask &&& 1 != 0 then
    SolanaM.require (side == (← loadU8 data Said.side).toUInt64 && raw == (← loadU64 data Said.raw)) errSide
  if mask &&& 2 != 0 then SolanaM.require (effective == 0) errCloseable

/-- Bits 2 to 7. -/
@[noinline] def checkMoney (data p profit effective : UInt64) : SolanaM Unit := do
  let mask := (← loadU8 data Said.mask).toUInt64
  let free ← loadU64 p Pfl.capital
  if mask &&& 4 != 0 then SolanaM.require (profit <= (← loadU64 data Said.profit)) errProfitAbove
  if mask &&& 8 != 0 then SolanaM.require ((← loadU64 data Said.free) <= free) errCapitalBelow
  if mask &&& 16 != 0 then SolanaM.require (profit == (← loadU64 data Said.profit)) errProfit
  if mask &&& 32 != 0 then SolanaM.require (free == (← loadU64 data Said.free)) errCapital
  if mask &&& 64 != 0 then
    let locked ← loadU64 p Pfl.lockedMm
    SolanaM.require (locked <= 0xffffffffffffffff - free && free + locked == (← loadU64 data Said.backing)) errBacking
  if mask &&& 128 != 0 then SolanaM.require (effective == (← loadU64 data Said.effective)) errEffective

/-- A position without a side can still hold an unpaid gain. No position holds nothing. -/
@[noinline] def assertPortfolio (portfolio market : AccountView) (data : Ptr) : SolanaM Unit := do
  let id ← loadU64 data Said.marketId
  requirePortfolio portfolio
  requireMarket market id
  let p := AccountView.dataPtr portfolio
  let leg ← findLeg portfolio market id
  if leg == 0 then
    checkHeld data 0 0 0
    checkMoney data p 0 0
  else
    let side := (← loadU8 leg Leg.side).toUInt64
    let raw ← loadU64 leg Leg.raw
    let effective ← worth (AccountView.dataPtr market) side raw
    checkHeld data side raw effective
    checkMoney data p (← loadU64 leg Leg.profit) effective

end PerpUpG0004.Wrapper
