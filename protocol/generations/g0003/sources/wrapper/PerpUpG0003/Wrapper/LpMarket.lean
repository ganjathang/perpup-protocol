/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What the LP instructions read from the pool's market, its portfolio and the price (INTERFACE.md
  section 11): the pool block, usable evidence, the valuation precondition and the pool values.
-/
import PerpUpG0003.Wrapper.LpCalls
import PerpUpG0003.Wrapper.LpRules

open LeanSVM

namespace PerpUpG0003.Wrapper

/-! ### The pool block -/

@[noinline] def blockWritable (block : Ptr) : SolanaM Unit := do
  requireWritable (← acc block Blk.pool)
  requireWritable (← acc block Blk.shareMint)
  requireWritable (← acc block Blk.market)
  requireWritable (← acc block Blk.portfolio)
  requireWritable (← acc block Blk.feeEscrow)
  requireWritable (← acc block Blk.dex)
  requireWritable (← acc block Blk.vault)

/-! The bindings are judged in the order of the positions (1405). -/

@[noinline] def marketBindings (block p : Ptr) : SolanaM Unit := do
  requireKey (← acc block Blk.market) (p + Pool.market) errPosition
  requireKey (← acc block Blk.portfolio) (p + Pool.portfolio) errPosition

/-- From the reward recipient to Core. The recipient has no field in the pool: its address follows from
    the pool and the stored bump. -/
@[noinline] def paymentBindings (block p program : Ptr) : SolanaM Unit := do
  let reward := packTag rewardTag (← loadU8 p Pool.rewardBump)
  SolanaM.require ((← addressDiff reward (← keyAt block Blk.pool) program (← keyAt block Blk.reward)) == 0) errPosition
  requireKey (← acc block Blk.feeEscrow) (p + Pool.feeEscrow) errPosition
  SolanaM.require (← keyIs (← keyAt block Blk.dex) DEX_0 DEX_1 DEX_2 DEX_3) errPosition
  SolanaM.require (← keyIs (← keyAt block Blk.vault) VAULT_0 VAULT_1 VAULT_2 VAULT_3) errPosition
  requireQuoteMint (← acc block Blk.quote)
  requireTokenProgram (← acc block Blk.token)
  requireCore (← acc block Blk.core)

@[noinline] def blockBindings (block p program : Ptr) : SolanaM Unit := do
  requireKey (← acc block Blk.shareMint) (p + Pool.shareMint) errPosition
  marketBindings block p
  requireKey (← acc block Blk.price) (p + Pool.feed) errPosition
  paymentBindings block p program
  requireKey (← acc block Blk.mintRef) (p + Pool.mintRef) errPosition

/-! ### Evidence -/

@[noinline] def limitIsArmed (f clock : Ptr) : SolanaM Bool := do
  return limitArmed (← loadU8 f Ref.armed).toUInt64 (← loadU64 f Ref.armedAt) (← loadU64 clock 32)

/-- The price account shows the current round of the mint reference, the round is recent by its time
    and by its signed slot, and the movement limit is not armed. -/
@[noinline] def evidenceUsable (price mintRef : AccountView) (clock : Ptr) : SolanaM Bool := do
  let e := AccountView.dataPtr price
  let f := AccountView.dataPtr mintRef
  if (← loadU64 e Price.digest) != (← loadU64 f Ref.digest) then return false
  if (← loadU64 (e + 8) Price.digest) != (← loadU64 (f + 8) Ref.digest) then return false
  if (← loadU64 (e + 16) Price.digest) != (← loadU64 (f + 16) Ref.digest) then return false
  let time ← loadU64 e Price.publishTime
  if time != (← loadU64 f Ref.time) then return false
  if !(timeUsable time (← loadU64 clock 32)) then return false
  if !(slotUsable (← loadU64 e Price.signedSlot) (← loadU64 clock 0)) then return false
  return !(← limitIsArmed f clock)

/-! ### Positions of the pool portfolio -/

/-- An active leg with a side, or with a quantity. The second without the first is no state of Core;
    it counts as a position here and `currentLeg` refuses it. -/
@[inline] def legOpen (leg : Ptr) : SolanaM Bool := do
  return (← loadU8 leg Leg.active) != 0 && ((← loadU8 leg Leg.side) != 0 || (← loadU64 leg Leg.raw) != 0)

@[inline] def openBit (leg : Ptr) : SolanaM UInt64 := do
  if ← legOpen leg then return 1 else return 0

@[noinline] def holdsPosition (portfolio : AccountView) : SolanaM UInt64 := do
  let a := AccountView.dataPtr portfolio + Pfl.legs
  return (← openBit a) ||| (← openBit (a + legSize)) ||| (← openBit (a + 2 * legSize)) ||| (← openBit (a + 3 * legSize))
    ||| (← openBit (a + 4 * legSize)) ||| (← openBit (a + 5 * legSize)) ||| (← openBit (a + 6 * legSize)) ||| (← openBit (a + 7 * legSize))

/-- Margin of an open quantity as Core computes it (`syncLegMargins`): the effective quantity at the
    mark, a rounding cushion on a side reduced by deleveraging, and the market's floor. -/
@[noinline] def legMargin (effective dust m bps : UInt64) : SolanaM UInt64 := do
  let least ← loadU64 m Mkt.minMm
  if effective == 0 then return least
  let notional := quotientUp effective (← loadU64 m Mkt.mark) Policy.POS_SCALE
  return max least (quotientUp notional bps Policy.BPS + dust)

@[noinline] def marginsCurrent (leg m oi raw : UInt64) : SolanaM Bool := do
  let held ← loadU64 leg Leg.raw
  if held == 0 then return (← loadU64 leg Leg.mm) == 0 && (← loadU64 leg Leg.im) == 0
  let effective := if raw == 0 then 0 else if oi >= raw then held else quotientUp held oi raw
  let dust := if raw == 0 || oi >= raw || effective == 0 then 0 else (effective - 1) / 2000000 + 1
  if (← loadU64 leg Leg.mm) != (← legMargin effective dust m (← loadU64 m Mkt.mmBps)) then return false
  return (← loadU64 leg Leg.im) == (← legMargin effective dust m (← loadU64 m Mkt.imBps))

/-- Row 1 of the valuation precondition for one leg (1417). -/
@[noinline] def currentLeg (leg : Ptr) (market : AccountView) (slot : UInt64) : SolanaM Unit := do
  if !(← legOpen leg) then return ()
  let m := AccountView.dataPtr market
  SolanaM.require (← pubkeyEq (leg + Leg.market) (AccountView.keyPtr market)) errNotCurrent
  SolanaM.require ((← loadU64 leg Leg.refreshSlot) == slot) errNotCurrent
  SolanaM.require ((← loadU64 m Mkt.lastOracleSlot) != slot || (← loadU8 leg Leg.postOracle) == 1) errNotCurrent
  SolanaM.require ((← loadU8 leg Leg.bankrupt) == 0) errNotCurrent
  let side ← loadU8 leg Leg.side
  SolanaM.require (side == 1 || side == 2) errNotCurrent
  let k ← if side == 1 then loadU64 m Mkt.kLong else loadU64 m Mkt.kShort
  SolanaM.require ((← loadU64 leg Leg.entryK) == k) errNotCurrent
  SolanaM.require ((← loadU64 leg Leg.lockedMm) >= (← loadU64 leg Leg.mm)) errNotCurrent
  let oi ← if side == 1 then loadU64 m Mkt.oiLong else loadU64 m Mkt.oiShort
  let raw ← if side == 1 then loadU64 m Mkt.rawLong else loadU64 m Mkt.rawShort
  SolanaM.require (← marginsCurrent leg m oi raw) errNotCurrent

@[noinline] def positionsCurrent (portfolio market : AccountView) (slot : UInt64) : SolanaM Unit := do
  let a := AccountView.dataPtr portfolio + Pfl.legs
  currentLeg a market slot
  currentLeg (a + legSize) market slot
  currentLeg (a + 2 * legSize) market slot
  currentLeg (a + 3 * legSize) market slot
  currentLeg (a + 4 * legSize) market slot
  currentLeg (a + 5 * legSize) market slot
  currentLeg (a + 6 * legSize) market slot
  currentLeg (a + 7 * legSize) market slot

/-- The valuation precondition of section 11 in a market that is not resolved. `priced`: evidence is
    needed for a flat pool too. In wind-down no price is read. -/
@[noinline] def checkValuation (block clock : Ptr) (status : UInt64) (priced : Bool) : SolanaM Unit := do
  let market ← acc block Blk.market
  let portfolio ← acc block Blk.portfolio
  let price ← acc block Blk.price
  let positioned ← holdsPosition portfolio
  if status == 0 && (priced || positioned != 0) then
    SolanaM.require (← evidenceUsable price (← acc block Blk.mintRef) clock) errEvidence
  if positioned != 0 then
    positionsCurrent portfolio market (← loadU64 clock 0)
    if status == 0 then
      SolanaM.require ((← loadU64 (AccountView.dataPtr market) Mkt.mark) == (← loadU64 (AccountView.dataPtr price) Price.price)) errMark

/-- Core would let anyone start the wind-down of this Active market now. -/
@[noinline] def overdue (market : AccountView) (slot : UInt64) : SolanaM Bool := do
  let m := AccountView.dataPtr market
  return windDownOpen slot (← loadU64 m Mkt.lastOracleSlot) (← loadU64 m Mkt.maxStaleness)

/-! ### Terminal markets (11.6, 13.2) -/

@[inline] def profitIn (leg key : Ptr) : SolanaM UInt64 := do
  if (← loadU8 leg Leg.active) == 0 then return 0
  if ← pubkeyEq (leg + Leg.market) key then loadU64 leg Leg.profit else return 0

/-- Whether the portfolio has open profit in this market. -/
@[noinline] def openProfit (portfolio : AccountView) (key : Ptr) : SolanaM Bool := do
  let a := AccountView.dataPtr portfolio + Pfl.legs
  let bits := (← profitIn a key) ||| (← profitIn (a + legSize) key) ||| (← profitIn (a + 2 * legSize) key) ||| (← profitIn (a + 3 * legSize) key)
    ||| (← profitIn (a + 4 * legSize) key) ||| (← profitIn (a + 5 * legSize) key) ||| (← profitIn (a + 6 * legSize) key) ||| (← profitIn (a + 7 * legSize) key)
  return bits != 0

/-- "Claim of the pool" (11.10). A market that is gone has paid every claim. -/
@[noinline] def claimPool (block : Ptr) : SolanaM Unit := do
  let market ← acc block Blk.market
  if (← marketStatus market) != 2 then return ()
  if ← openProfit (← acc block Blk.portfolio) (AccountView.keyPtr market) then claimResolved block

@[noinline] def marketSwept (market : AccountView) : SolanaM Bool := do
  let status ← marketStatus market
  if status == marketGone then return true
  let m := AccountView.dataPtr market
  return status == 2 && (← loadU64 m Mkt.totalPosPnl) == 0 && (← loadU64 m Mkt.buffer) == 0

/-! ### Pool values (11), as words -/
namespace Val
  abbrev ordinary   : UInt64 := 0  -- A
  abbrev locked     : UInt64 := 8  -- L
  abbrev total      : UInt64 := 16 -- T
  abbrev capital    : UInt64 := 24 -- F
  abbrev equity     : UInt64 := 32 -- E
  abbrev profit     : UInt64 := 40 -- R
  abbrev available  : UInt64 := 48 -- Q
  abbrev positioned : UInt64 := 56
  abbrev block      : UInt64 := 64
end Val

/-- A sum above 64 bits stays at the maximum: no execution fails for the size of a pool value. -/
@[inline] def addProfit (sum : UInt64) (leg : Ptr) : SolanaM UInt64 := do
  if (← loadU8 leg Leg.active) == 0 then return sum
  let profit ← loadU64 leg Leg.profit
  return if profit > 0xffffffffffffffff - sum then 0xffffffffffffffff else sum + profit

@[noinline] def pendingProfit (portfolio : AccountView) : SolanaM UInt64 := do
  let a := AccountView.dataPtr portfolio + Pfl.legs
  let sum ← addProfit 0 a
  let sum ← addProfit sum (a + legSize)
  let sum ← addProfit sum (a + 2 * legSize)
  let sum ← addProfit sum (a + 3 * legSize)
  let sum ← addProfit sum (a + 4 * legSize)
  let sum ← addProfit sum (a + 5 * legSize)
  let sum ← addProfit sum (a + 6 * legSize)
  addProfit sum (a + 7 * legSize)

@[inline] def supply (mint : AccountView) : SolanaM UInt64 :=
  loadU64 (AccountView.dataPtr mint) mintSupply

@[inline] def capital (portfolio : AccountView) : SolanaM UInt64 :=
  loadU64 (AccountView.dataPtr portfolio) Pfl.capital

@[noinline] def sum64 (a b : UInt64) : SolanaM UInt64 := do
  SolanaM.require (b <= 0xffffffffffffffff - a) errOverflow
  return a + b

@[noinline] def readValues (block v : Ptr) : SolanaM Unit := do
  let portfolio ← acc block Blk.portfolio
  let p := AccountView.dataPtr portfolio
  let ordinary ← supply (← acc block Blk.shareMint)
  let locked ← loadU64 (← dataAt block Blk.pool) Pool.lockedShares
  let free ← loadU64 p Pfl.capital
  let equity ← sum64 free (← loadU64 p Pfl.lockedMm)
  storeU64 v Val.ordinary ordinary
  storeU64 v Val.locked locked
  storeU64 v Val.total (← sum64 ordinary locked)
  storeU64 v Val.capital free
  storeU64 v Val.equity equity
  storeU64 v Val.profit (← pendingProfit portfolio)
  storeU64 v Val.available (availableQuote free equity (← loadU64 p Pfl.margin))
  storeU64 v Val.positioned (← holdsPosition portfolio)

/-- Withdraws `amount` of the pool's capital into `dest` and checks both sides (1447). Core refuses an
    amount of zero, so there is no call then. -/
@[noinline] def withdraw (block v : Ptr) (dest : AccountView) (amount : UInt64) : SolanaM Unit := do
  if amount == 0 then return ()
  let before ← balance dest
  let free ← loadU64 v Val.capital
  if (← loadU64 v Val.positioned) != 0 then withdrawPositioned block dest amount else moveCollateral block dest 7 amount
  SolanaM.require (amount <= free && (← capital (← acc block Blk.portfolio)) == free - amount) errAccounting
  SolanaM.require ((← balance dest) - before == amount) errAccounting

end PerpUpG0003.Wrapper
