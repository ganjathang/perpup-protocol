/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcode 17, AssertPortfolio (INTERFACE.md section 11.7): read-only conditions on one leg of a portfolio.
-/
import PerpUpG0003.Wrapper.LpMarket

open LeanSVM

namespace PerpUpG0003.Wrapper

/-! [0 portfolio, 1 market]; data 51: mask @1, market id @2, side @10, quantity @11, pending profit @19,
    free capital @27, backing @35, effective @43. -/

@[inline] def isLeg (leg key : Ptr) : SolanaM Bool := do
  if (← loadU8 leg Leg.active) == 0 then return false
  pubkeyEq (leg + Leg.market) key

/-- The portfolio's leg in the market, or zero. -/
@[noinline] def findLeg (portfolio : AccountView) (key : Ptr) : SolanaM Ptr := do
  let a := AccountView.dataPtr portfolio + Pfl.legs
  if ← isLeg a key then return a
  if ← isLeg (a + legSize) key then return a + legSize
  if ← isLeg (a + 2 * legSize) key then return a + 2 * legSize
  if ← isLeg (a + 3 * legSize) key then return a + 3 * legSize
  if ← isLeg (a + 4 * legSize) key then return a + 4 * legSize
  if ← isLeg (a + 5 * legSize) key then return a + 5 * legSize
  if ← isLeg (a + 6 * legSize) key then return a + 6 * legSize
  if ← isLeg (a + 7 * legSize) key then return a + 7 * legSize
  return 0

/-- `floor(raw x oi / rawSide)`, the quantity Core lets a leg close; zero when the side has no raw
    total. Core never leaves open interest above the raw total. -/
@[noinline] def closeable (m side raw : UInt64) : SolanaM UInt64 := do
  if side == 0 then return 0
  let total ← if side == 1 then loadU64 m Mkt.rawLong else loadU64 m Mkt.rawShort
  let oi ← if side == 1 then loadU64 m Mkt.oiLong else loadU64 m Mkt.oiShort
  if total == 0 then return 0
  if oi >= total then return raw
  return quotient raw oi total

@[noinline] def checkLeg (data m side raw : UInt64) : SolanaM Unit := do
  let mask := (← loadU8 data 1).toUInt64
  if mask &&& 1 != 0 then
    SolanaM.require (side == (← loadU8 data 10).toUInt64 && raw == (← loadU64 data 11)) errSide
  if mask &&& 2 != 0 then SolanaM.require ((← closeable m side raw) == 0) errCloseable

@[noinline] def checkAmounts (data portfolio profit effective : UInt64) : SolanaM Unit := do
  let mask := (← loadU8 data 1).toUInt64
  let p := AccountView.dataPtr portfolio
  let free ← loadU64 p Pfl.capital
  if mask &&& 4 != 0 then SolanaM.require (profit <= (← loadU64 data 19)) errProfitAbove
  if mask &&& 8 != 0 then SolanaM.require (free >= (← loadU64 data 27)) errCapitalBelow
  if mask &&& 16 != 0 then SolanaM.require (profit == (← loadU64 data 19)) errProfit
  if mask &&& 32 != 0 then SolanaM.require (free == (← loadU64 data 27)) errCapital
  if mask &&& 64 != 0 then
    let locked ← loadU64 p Pfl.lockedMm
    SolanaM.require (locked <= 0xffffffffffffffff - free && free + locked == (← loadU64 data 35)) errBacking
  if mask &&& 128 != 0 then SolanaM.require (effective == (← loadU64 data 43)) errEffective

@[noinline] def assertPortfolio (portfolio market : AccountView) (data : Ptr) : SolanaM Unit := do
  SolanaM.require (← ownedByCore portfolio) errPortfolio
  SolanaM.require ((← AccountView.dataLen portfolio) == portfolioSize) errPortfolio
  SolanaM.require (← ownedByCore market) errMarketId
  SolanaM.require ((← AccountView.dataLen market) == marketSize) errMarketId
  let m := AccountView.dataPtr market
  SolanaM.require ((← loadU64 m Mkt.marketId) == (← loadU64 data 2)) errMarketId
  let leg ← findLeg portfolio (AccountView.keyPtr market)
  if leg == 0 then
    checkLeg data m 0 0
    checkAmounts data portfolio 0 0
  else
    let side := (← loadU8 leg Leg.side).toUInt64
    let raw ← loadU64 leg Leg.raw
    checkLeg data m side raw
    checkAmounts data portfolio (← loadU64 leg Leg.profit) (← closeable m side raw)

end PerpUpG0003.Wrapper
