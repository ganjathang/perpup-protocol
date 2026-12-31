/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What the LP instructions read from the pool's market, its portfolio and the price: the pool block,
  usable evidence, the pool's one position, the pool values and the claim on a resolved market.
  Core books the position itself: an instruction that values the pool calls its refresh first and then
  reads what is there.
-/
import PerpUpG0004.Wrapper.LpCalls
import PerpUpG0004.Wrapper.LpRules
import PerpUpG0004.Wrapper.LpAssert

open LeanSVM

namespace PerpUpG0004.Wrapper

/-! ### The pool block -/

@[noinline] def blockWritable (block : Ptr) : SolanaM Unit := do
  requireWritable (← acc block Blk.pool)
  requireWritable (← acc block Blk.shareMint)
  requireWritable (← acc block Blk.market)
  requireWritable (← acc block Blk.portfolio)
  requireWritable (← acc block Blk.feeEscrow)
  requireWritable (← acc block Blk.vault)

/-! The bindings are judged in the order of the positions (1405). -/

/-- While the pool's market is not gone, the pool's account is a portfolio of the release's DEX in Core, by its owner,
its length, its marker and its DEX. -/
@[noinline] def requirePoolPortfolio (block p : Ptr) : SolanaM Unit := do
  if (← marketStatus (← acc block Blk.market) p) != marketGone then requirePortfolio (← acc block Blk.portfolio)

@[noinline] def marketBindings (block p : Ptr) : SolanaM Unit := do
  requireKey (← acc block Blk.market) (p + Pool.market) errPosition
  requireKey (← acc block Blk.portfolio) (p + Pool.portfolio) errPosition
  requirePoolPortfolio block p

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

/-! ### Evidence -/

/-- The publication of the price account is recent by its time and by its signed slot. The account is the pool's,
    checked when the pool was made; redemption reads nothing else of it, neither the gap nor "settled". -/
@[noinline] def evidenceUsable (price : AccountView) (clock : Ptr) : SolanaM Bool := do
  let e := AccountView.dataPtr price
  if !(timeUsable (← loadU64 e Price.publishTime) (← loadU64 clock 32)) then return false
  return slotUsable (← loadU64 e Price.signedSlot) (← loadU64 clock 0)

/-! ### The pool's position. A pool trades in one market; a portfolio that holds a position of
    another, which nothing here creates, is refused. -/

/-- `found` is the place seen so far, or `legCount` for none. -/
@[noinline] def seePlace (leg key : Ptr) (index found : UInt64) : SolanaM UInt64 := do
  if (← loadU8 leg Leg.active) == 0 then return found
  SolanaM.require (← pubkeyEq (leg + Leg.market) key) errOtherMarket
  SolanaM.require (found == legCount) errOtherMarket
  return index

/-- The place of the pool's position in its market, or `legCount`. A position without a side still
    holds a gain that the market owes. -/
@[noinline] def poolPlace (block : Ptr) : SolanaM UInt64 := do
  let key := AccountView.keyPtr (← acc block Blk.market)
  let a := AccountView.dataPtr (← acc block Blk.portfolio) + Pfl.legs
  let found ← seePlace a key 0 legCount
  let found ← seePlace (a + legSize) key 1 found
  let found ← seePlace (a + 2 * legSize) key 2 found
  let found ← seePlace (a + 3 * legSize) key 3 found
  let found ← seePlace (a + 4 * legSize) key 4 found
  let found ← seePlace (a + 5 * legSize) key 5 found
  let found ← seePlace (a + 6 * legSize) key 6 found
  seePlace (a + 7 * legSize) key 7 found

/-- A byte or a word of the position in `place`, which exists. -/
@[inline] def legAt (block : Ptr) (place : UInt64) : SolanaM Ptr := do
  return AccountView.dataPtr (← acc block Blk.portfolio) + Pfl.legs + place * legSize

/-- 1 when the position is open, so that Core needs its market for a withdrawal and the price must be
    the mark. -/
@[noinline] def holdsPosition (block : Ptr) : SolanaM UInt64 := do
  let place ← poolPlace block
  if place >= legCount then return 0
  if (← loadU8 (← legAt block place) Leg.side) == 0 then return 0 else return 1

/-- The valuation precondition of a market that is not resolved. `priced`: evidence is needed for a
    flat pool too. In wind-down no price is read. -/
@[noinline] def checkValuation (block clock : Ptr) (status : UInt64) (priced : Bool) : SolanaM Unit := do
  let price ← acc block Blk.price
  let positioned ← holdsPosition block
  if status == 0 && (priced || positioned != 0) then
    SolanaM.require (← evidenceUsable price clock) errEvidence
    if positioned != 0 then
      let market ← acc block Blk.market
      SolanaM.require ((← loadU64 (AccountView.dataPtr market) Mkt.markPrice) == (← loadU64 (AccountView.dataPtr price) Price.price)) errMark

/-- Core books the pool's position at the market's index, pays what it can of the gain and locks the
    margin. It refuses a position that cannot pay its loss: then this instruction fails until the
    position was closed. -/
@[noinline] def refreshPool (block : Ptr) (status : UInt64) : SolanaM Unit := do
  if status >= 2 then return ()
  if (← poolPlace block) >= legCount then return ()
  callRefresh block

/-- Core would let anyone start the wind-down of this Active market now. -/
@[noinline] def overdue (market : AccountView) (slot : UInt64) : SolanaM Bool := do
  let m := AccountView.dataPtr market
  return windDownOpen slot (← loadU64 m Mkt.lastOracleSlot) (← loadU64 m Mkt.maxStaleness)

/-! ### Resolved and closed markets -/

/-- "Claim of the pool": Core pays the gain of the position at the resolution's ratio and empties its
    place. A market that is gone has paid every claim. -/
@[noinline] def claimPool (block : Ptr) : SolanaM Unit := do
  let market ← acc block Blk.market
  if (← marketStatus market (← dataAt block Blk.pool)) != 2 then return ()
  let place ← poolPlace block
  if place >= legCount then return ()
  claimResolved block place

@[noinline] def marketSwept (market : AccountView) (p : Ptr) : SolanaM Bool := do
  let status ← marketStatus market p
  if status == marketGone then return true
  let m := AccountView.dataPtr market
  return status == 2 && (← loadU64 m Mkt.totalPosPnl) == 0 && (← loadU64 m Mkt.buffer) == 0

/-! ### Pool values, as words -/
namespace PoolVal
  abbrev total      : UInt64 := 0  -- T
  abbrev capital    : UInt64 := 8  -- F
  abbrev equity     : UInt64 := 16 -- E
  abbrev profit     : UInt64 := 24 -- R
  abbrev available  : UInt64 := 32 -- Q
  abbrev positioned : UInt64 := 40
  abbrev buffer     : UInt64 := 48 -- B
  abbrev block      : UInt64 := 56
  /-! An execution at a price also needs what the pool's position does from the mark to the look. -/
  abbrev rise       : UInt64 := 56 -- its gain
  abbrev drop       : UInt64 := 64 -- its loss, as far as the pending profit does not cover it
  abbrev priced     : UInt64 := 72
end PoolVal

@[inline] def supply (mint : AccountView) : SolanaM UInt64 :=
  loadU64 (AccountView.dataPtr mint) mintSupply

@[inline] def capital (portfolio : AccountView) : SolanaM UInt64 :=
  loadU64 (AccountView.dataPtr portfolio) Pfl.capital

@[noinline] def sum64 (a b : UInt64) : SolanaM UInt64 := do
  SolanaM.require (b <= 0xffffffffffffffff - a) errOverflow
  return a + b

/-- Unpaid gain of the pool's position, a face value. A closed market owes nothing. -/
@[noinline] def pendingProfit (block : Ptr) : SolanaM UInt64 := do
  if (← marketStatus (← acc block Blk.market) (← dataAt block Blk.pool)) == marketGone then return 0
  let place ← poolPlace block
  if place >= legCount then return 0
  loadU64 (← legAt block place) Leg.profit

/-- The market's buffer, which a deposit pays for. In wind-down or later no deposit is priced. -/
@[noinline] def poolBuffer (market : AccountView) (p : Ptr) : SolanaM UInt64 := do
  if (← marketStatus market p) != 0 then return 0
  loadU64 (AccountView.dataPtr market) Mkt.buffer

/-- The contracts that the units of the position at `leg` are worth in the market at `m`, as Core counts them: rounded
    up on a side that was cut. -/
@[noinline] def heldContracts (m leg : Ptr) : SolanaM UInt64 := do
  let long := (← loadU8 leg Leg.side) == 1
  let units ← if long then loadU64 m Mkt.rawLong else loadU64 m Mkt.rawShort
  let contracts ← if long then loadU64 m Mkt.oiLong else loadU64 m Mkt.oiShort
  let raw ← loadU64 leg Leg.raw
  return if units <= contracts then raw else quotientUp raw contracts units

/-- The value of the pool's position at the mark: the contracts that its units are worth, as Core counts
    them, times the mark, each rounded up. 0 without a position. -/
@[noinline] def positionValue (block : Ptr) : SolanaM UInt64 := do
  if (← holdsPosition block) == 0 then return 0
  let market ← acc block Blk.market
  if (← marketStatus market (← dataAt block Blk.pool)) >= marketGone then return 0
  let leg ← legAt block (← poolPlace block)
  let m := AccountView.dataPtr market
  let held ← heldContracts m leg
  return quotientUp held (← loadU64 m Mkt.markPrice) Policy.POS_SCALE

/-- What stays in the pool: the multiple of its own position's value and, while anything is open in an Active market,
    `openReserve` of that market, whichever is larger. Only an Active market takes a new price, so only there does the
    pool take over a side. -/
@[noinline] def poolReserve (block : Ptr) : SolanaM UInt64 := do
  let own := reserveFor (← positionValue block)
  let market ← acc block Blk.market
  if (← marketStatus market (← dataAt block Blk.pool)) != 0 then return own
  let m := AccountView.dataPtr market
  let long ← loadU64 m Mkt.oiLong
  let short ← loadU64 m Mkt.oiShort
  let side := if long < short then short else long
  if side == 0 then return own
  let held := openReserve side (← loadU64 m Mkt.maxOi) (← loadU64 m Mkt.markPrice)
  return if held < own then own else held

/-- A redemption of an Active market with anything open is priced at the mark that the reserve counts: the one the
    evidence shows (1418), also where the pool itself holds no position. -/
@[noinline] def checkOpenMark (block : Ptr) : SolanaM Unit := do
  let m := AccountView.dataPtr (← acc block Blk.market)
  if ((← loadU64 m Mkt.oiLong) ||| (← loadU64 m Mkt.oiShort)) == 0 then return ()
  SolanaM.require ((← loadU64 m Mkt.markPrice) == (← loadU64 (AccountView.dataPtr (← acc block Blk.price)) Price.price)) errMark

@[noinline] def readValues (block v : Ptr) : SolanaM Unit := do
  let p := AccountView.dataPtr (← acc block Blk.portfolio)
  let free ← loadU64 p Pfl.capital
  let equity ← sum64 free (← loadU64 p Pfl.lockedMm)
  storeU64 v PoolVal.total (← supply (← acc block Blk.shareMint))
  storeU64 v PoolVal.capital free
  storeU64 v PoolVal.equity equity
  storeU64 v PoolVal.profit (← pendingProfit block)
  storeU64 v PoolVal.available (availableQuote free equity (← loadU64 p Pfl.im) (← poolReserve block))
  storeU64 v PoolVal.positioned (← holdsPosition block)
  storeU64 v PoolVal.buffer (← poolBuffer (← acc block Blk.market) (← dataAt block Blk.pool))

/-! ### From the mark to the look

The published price, which is the mark, moves in small steps; the look is what its source says now. While the pool of a
market that is priced from a pool holds a position, its shares are priced at the worse of the two for whoever asks. -/

/-- The pool holds a position, and the price comes from looks. The values are at `v`. -/
@[noinline] def needsLook (block v : Ptr) : SolanaM Bool := do
  if (← loadU64 v PoolVal.positioned) == 0 then return false
  return (← loadU8 (← dataAt block Blk.price) Price.kind) != 2

/-- What the position gains or loses from the mark to the look, rounded up, and at most the largest word. -/
@[noinline] def lookMove (block : Ptr) : SolanaM UInt64 := do
  let m ← dataAt block Blk.market
  let held ← heldContracts m (← legAt block (← poolPlace block))
  let mark ← loadU64 m Mkt.markPrice
  let shown ← loadU64 (← dataAt block Blk.price) Price.lookPrice
  return scaledUp held (if mark <= shown then shown - mark else mark - shown) Policy.POS_SCALE

/-- It gains: a long position and a look at or above the mark, or a short one and a look below it. -/
@[noinline] def lookGains (block : Ptr) : SolanaM Bool := do
  let side ← loadU8 (← legAt block (← poolPlace block)) Leg.side
  let mark ← loadU64 (← dataAt block Blk.market) Mkt.markPrice
  let shown ← loadU64 (← dataAt block Blk.price) Price.lookPrice
  return (side == 1) == decide (mark <= shown)

/-- Only a look of the slot of this execution counts, and only one that has a price. -/
@[noinline] def checkLook (block clock : Ptr) : SolanaM Unit := do
  let price ← dataAt block Blk.price
  SolanaM.require ((← loadU64 price Price.look) >>> 16 == (← loadU64 clock 0) && (← loadU64 price Price.lookPrice) != 0) errLook

/-- Core takes a loss from the pending profit before it takes it from capital, so only the rest of it lowers what a
    share is paid. -/
@[noinline] def readLook (block v : Ptr) : SolanaM Unit := do
  let move ← lookMove block
  if ← lookGains block then storeU64 v PoolVal.rise move
  else storeU64 v PoolVal.drop (less move (← loadU64 v PoolVal.profit))

/-- The pool values for an execution at a price, in `PoolVal.priced` bytes. -/
@[noinline] def readPriced (block v clock : Ptr) : SolanaM Unit := do
  readValues block v
  storeU64 v PoolVal.rise 0
  storeU64 v PoolVal.drop 0
  if ← needsLook block v then
    checkLook block clock
    readLook block v

/-- Withdraws `amount` of the pool's capital into `dest` and checks both sides (1447). Core refuses an
    amount of zero, so there is no call then. -/
@[noinline] def withdraw (block v : Ptr) (dest : AccountView) (amount : UInt64) : SolanaM Unit := do
  if amount == 0 then return ()
  let before ← balance dest
  let free ← loadU64 v PoolVal.capital
  if (← loadU64 v PoolVal.positioned) != 0 then withdrawPositioned block dest amount else moveCollateral block dest 7 amount
  SolanaM.require (amount <= free && (← capital (← acc block Blk.portfolio)) == free - amount) errAccounting
  SolanaM.require ((← balance dest) - before == amount) errAccounting

end PerpUpG0004.Wrapper
