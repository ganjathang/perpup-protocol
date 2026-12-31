-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.StepHandler
import Percolator.MatcherRequest
import Percolator.Records
import PerpUpG0004.Matcher.Layout
import PerpUpG0004.Matcher.Policy

/-!
# The pool's matcher

Three instructions.

`Init` (op 0), account `context` (writable, signer, fresh): writes the settings, once. No instruction changes them.

`Quote` (op 2, what Core sends a matcher), accounts `context` (writable), the maker's portfolio, and a third one that
Core passes and nothing here reads: answers one row by `Policy.quote`. Nobody signs, so anybody can call it; such a call
writes only the answer, and Core accepts an answer only under the number that it asked with.

`CheckMark` (op 3), accounts `context` (writable), the pool's portfolio, the market, its Adapter state and the price
account that the Adapter reads. Nobody signs. It records the slot and the market's mark, if the mark was taken in this
slot from the round that the Adapter holds, that round is at most `MARK_MAX_AGE_SECONDS` old, and the price source may
take additions; else it records zeros. Whether or not it accepts the mark, it records the price and the slot of the pool's
last look and the follower `M` (all 0 for a Pyth price), on which fills are quoted, keeps the highest and lowest look of
that look's bucket and the one before (`Policy.keep`), and what a Pyth price adds to the
half-spread. It never refuses for what a price is, so a transaction with a reducing fill cannot fail through it. A trade that may add to the pool is: a look of
this slot at the price, the market's refresh, `CheckMark`, the trade.
-/
set_option autoImplicit false

namespace PerpUpG0004.Matcher

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery Percolator

/-! ### Op 0 `Init`

Data: `[0, 0 × 7, portfolio : 32, market : u64, depth : u64, halfSpread : u64, skew : u64, slope : u64, maxOi : u64,
baseCapacity : u64, adapter : 32]`.
The context signs, so nobody can take it between its creation and this instruction. -/

abbrev initLen : UInt64 := 128

@[inline] def freshSpec : AccountSpec (Fin 1) :=
  { writable := true, signer := true, owner := .program, minSize := contextSize, exactSize := some contextSize,
    tag := some (0, 0), errTag := Err.accountAlreadyInitialized }

@[inline] def initHandler : Handler 1 (Fin 1) initLen Context Context where
  targets := fun _ => 0
  specs := [(0, freshSpec)]
  read := do
    Query.check ((← Query.ixLen) == initLen) Err.invalidInstructionData
    -- the seven bytes behind the op; the dispatch has matched the op itself, which is 0
    Query.check ((← Query.arg 0) == 0) Err.invalidInstructionData
    let portfolio ← argPubkey 8
    let marketId ← Query.arg 40
    let depth ← Query.arg 48
    let halfSpread ← Query.arg 56
    let skew ← Query.arg 64
    let slope ← Query.arg 72
    let maxOi ← Query.arg 80
    let baseCapacity ← Query.arg 88
    let adapter ← argPubkey 96
    Query.check (Policy.settingsFit halfSpread skew slope maxOi baseCapacity) PErr.invalidParams
    -- the answer is empty until the first quote
    return ⟨0, 0, 0, 0, 0, 0, 0, adapter, 0, 0, 0, 0, 0, 0, 0, portfolio, marketId, depth, halfSpread, skew, slope, maxOi, baseCapacity⟩
  compute := fun r _ => Pure.pure r
  fields := fun _ _ _ r => Context.init r
  event := fun _ _ _ => ⟨0, 0, 0, 0, 0⟩

def initEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry (fun _ => initHandler) getClockSlot PErr.aliasedAccounts input

/-! ### Op 2 `Quote` -/

/-- The data of a request with one row. -/
abbrev quoteLen : UInt64 := MatcherHead.size + MatcherAt.size

structure Seen where
  (number : UInt64)
  pool : Policy.Pool
  ask : Policy.Ask
  checkSlot : UInt64
  checkMark : UInt64
  lookSlot : UInt64
  window : Policy.Window

structure Quoted where
  (number price qty : UInt64)

structure Recorded where
  (slot mark gap lookPrice lookSlot follower high low priorHigh priorLow : UInt64)

@[inline] def contextSpec : AccountSpec (Fin 3) := Context.accountOf contextSize { writable := true }

@[inline] def quoteHandler : Handler 1 (Fin 3) 64 Seen Quoted where
  targets := fun _ => 0
  specs := [(0, contextSpec), (1, { minSize := Rec.Portfolio.accountSize }), (2, {})]
  read := do
    -- the head: version 2, one row, the number
    Query.check ((← Query.ixLen) == quoteLen) Err.invalidInstructionData
    Query.check ((← Query.arg 0) == MatcherRequest.headWord 1) Err.invalidInstructionData
    let number ← Query.arg MatcherHead.number
    -- the row
    let flags ← Query.arg 16
    let takerBuys := flags &&& 0xFF
    let oldPrice := (flags >>> 8) &&& 0xFF
    let makerSide := (flags >>> 16) &&& 0xFF
    Query.check (takerBuys <= 1 && oldPrice <= 1 && makerSide <= 2 && flags >>> 24 == 0) Err.invalidInstructionData
    let marketId ← Query.arg 24
    let qty ← Query.arg 32
    let mark ← Query.arg 40
    let bandBps ← Query.arg 48
    let makerContracts ← Query.arg 56
    -- this pool's portfolio and market
    Query.check (← Query.same (.account 1) (.field 0 144)) PErr.ownerMismatch
    Query.check (marketId == (← Context.q.marketId 0)) PErr.marketMismatch
    let capital ← Query.word 1 Rec.Portfolio.capitalOff
    let locked ← Query.word 1 Rec.Portfolio.totalLockedMmOff
    let money ← Query.satAdd capital locked
    let pool : Policy.Pool :=
      ⟨money, ← Context.q.depth 0, ← Context.q.halfSpread 0, ← Context.q.skew 0, ← Context.q.slope 0,
        ← Context.q.maxOi 0, ← Context.q.baseCapacity 0⟩
    return ⟨number, pool, ⟨takerBuys, oldPrice, makerSide, qty, mark, bandBps, makerContracts, 0, ← Context.q.checkGap 0,
      ← Context.q.lookPrice 0, 0, 0, ← Context.q.follower 0, 0, 0⟩, ← Context.q.checkSlot 0, ← Context.q.checkMark 0, ← Context.q.lookSlot 0,
      ⟨← Context.q.high 0, ← Context.q.low 0, ← Context.q.priorHigh 0, ← Context.q.priorLow 0⟩⟩
  compute := fun r slot => do
    let checked := Math.select64 (r.checkSlot == slot) (Math.select64 (r.checkMark == r.ask.mark) 1 0) 0
    let now := Math.select64 (r.lookSlot == slot) 1 0
    let recent := Math.select64 (r.lookSlot == 0) 0 (Math.select64 (slot - r.lookSlot <= Policy.LOOK_WAIT_SLOTS) 1 0)
    let seen := Policy.counted r.window r.lookSlot slot
    let a ← Policy.quote r.pool
      { r.ask with checked := checked, lookNow := now, lookRecent := recent, high := seen.1, low := seen.2 }
    return ⟨r.number, a.price, a.qty⟩
  fields := fun _ _ _ r => Context.set [.header 0, .seq r.number, .price r.price, .qty r.qty]
  event := fun _ now _ => ⟨2, now, 0, 0, 0⟩

def quoteEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry (fun _ => quoteHandler) getClockSlot PErr.aliasedAccounts input

/-! ### Op 3 `CheckMark`

Data: `[3]`. The offsets below are those of the Adapter's state and of the price program's record. -/

abbrev checkLen : UInt64 := 1

/-- Core's market: its size and its marker "MKTP". A closed market has another marker. -/
abbrev marketSize : UInt64 := 456
abbrev marketMarker : UInt64 := 0x50544b4d

abbrev adapterSize : UInt64 := 464
namespace Adp
  abbrev market    : UInt64 := 40
  abbrev feed      : UInt64 := 72
  abbrev feedOwner : UInt64 := 120
  abbrev basePrice : UInt64 := 336
  abbrev baseTime  : UInt64 := 352
end Adp

abbrev priceSize : UInt64 := 304
namespace Price
  abbrev kind    : UInt64 := 8   -- 2 for a Pyth source
  abbrev run     : UInt64 := 12  -- spaced samples since the last silence
  abbrev mark    : UInt64 := 16  -- the follower of the price
  abbrev spot    : UInt64 := 216 -- the price of the last look
  abbrev look    : UInt64 := 224 -- the last look: its slot << 16 and its distance from the follower
  abbrev settled : UInt64 := 296
end Price

structure Checking where
  (mark lastSlot basePrice baseTime kind run follower look settled halfSpread spot : UInt64)
  lookSlot : UInt64
  window : Policy.Window

@[inline] def checkHandler (time : UInt64) : Handler 1 (Fin 5) checkLen Checking Recorded where
  targets := fun _ => 0
  specs := [(0, Context.accountOf contextSize { writable := true }), (1, { minSize := Rec.Portfolio.accountSize }),
    (2, { minSize := marketSize, exactSize := some marketSize }),
    (3, { minSize := adapterSize, exactSize := some adapterSize }),
    (4, { minSize := priceSize, exactSize := some priceSize })]
  read := do
    Query.check ((← Query.ixLen) == checkLen) Err.invalidInstructionData
    -- the pool's portfolio, the context's market of the portfolio's Core and DEX, and the pool's Adapter and price
    Query.check (← Query.same (.account 1) (.field 0 144)) PErr.ownerMismatch
    Query.check (← Query.same (.owner 2) (.owner 1)) PErr.marketMismatch
    Query.check (((← Query.word 2 0) &&& 0xFFFFFFFF) == marketMarker) PErr.marketMismatch
    Query.check (← Query.same (.field 2 16) (.field 1 8)) PErr.marketMismatch
    Query.check ((← Query.word 2 8) == (← Context.q.marketId 0)) PErr.marketMismatch
    Query.check (← Query.same (.account 3) (.field 0 56)) PErr.ownerMismatch
    Query.check (← Query.same (.account 2) (.field 3 Adp.market)) PErr.marketMismatch
    Query.check (← Query.same (.account 4) (.field 3 Adp.feed)) PErr.ownerMismatch
    Query.check (← Query.same (.owner 4) (.field 3 Adp.feedOwner)) PErr.ownerMismatch
    return ⟨← Query.word 2 280, ← Query.word 2 288, ← Query.word 3 Adp.basePrice, ← Query.word 3 Adp.baseTime,
      (← Query.byte 4 Price.kind).toUInt64, (← Query.word 4 Price.run) &&& 0xFFFFFFFF, ← Query.word 4 Price.mark,
      ← Query.word 4 Price.look, ← Query.word 4 Price.settled, ← Context.q.halfSpread 0, ← Query.word 4 Price.spot,
      ← Context.q.lookSlot 0,
      ⟨← Context.q.high 0, ← Context.q.low 0, ← Context.q.priorHigh 0, ← Context.q.priorLow 0⟩⟩
  compute := fun c slot => do
    let pyth : Bool := c.kind == 2
    -- a Pyth record has no follower and no looks: its addition has a floor for the half-spread instead
    let floor := Math.select64 (c.halfSpread <= Policy.PYTH_ADDING_HALF_SPREAD_BPS)
      (Policy.PYTH_ADDING_HALF_SPREAD_BPS - c.halfSpread) 0
    let gap := Math.select64 pyth floor 0
    let looked := Math.select64 pyth 1 (Math.select64 ((c.look >>> 16) == slot) 1 0)
    let warm := Math.select64 (c.settled == 1) 1 (Math.select64 pyth 0 (Math.select64 (Policy.WARM_SAMPLES <= c.run) 1 0))
    -- the unix times are signed: at most 30 seconds ahead, at most `MARK_MAX_AGE_SECONDS` old (Pyth: its own limit)
    let age := time - c.baseTime
    let most := Math.select64 pyth Policy.PYTH_MARK_MAX_AGE_SECONDS Policy.MARK_MAX_AGE_SECONDS
    let fresh := Math.select64 (age <= most) 1 (Math.select64 (0 - age <= 30) 1 0)
    let ok := Math.select64 (c.lastSlot == slot && c.basePrice == c.mark && c.mark != 0) 1 0 &&& looked &&& warm &&& fresh
    -- the look is recorded whether or not the mark is accepted, under its own slot and never under the clock's
    let kept := Policy.keep c.window c.lookSlot (c.look >>> 16) c.spot
    return ⟨Math.select64 (ok != 0) slot 0, Math.select64 (ok != 0) c.mark 0, gap,
      Math.select64 pyth 0 c.spot, Math.select64 pyth 0 (c.look >>> 16), Math.select64 pyth 0 c.follower,
      Math.select64 pyth 0 kept.high, Math.select64 pyth 0 kept.low, Math.select64 pyth 0 kept.priorHigh,
      Math.select64 pyth 0 kept.priorLow⟩
  fields := fun _ _ _ r => Context.set
    [.checkSlot r.slot, .checkMark r.mark, .checkGap r.gap, .lookPrice r.lookPrice, .lookSlot r.lookSlot,
      .follower r.follower, .high r.high, .low r.low, .priorHigh r.priorHigh, .priorLow r.priorLow]
  event := fun _ slot r => ⟨3, slot, r.mark, r.gap, 0⟩

def checkEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.entryTimed (fun now => checkHandler now.unixTime) Handler.getClockNow PErr.aliasedAccounts input)

/-! ### Dispatch -/

def rows : CheckedDispatch.OpcodeRows :=
  [(0, CheckedDispatch.exactly 1 initEntry), (2, CheckedDispatch.exactly 3 quoteEntry),
    (3, CheckedDispatch.exactly 5 checkEntry)]

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry [LeanSVM.Verify.CheckedDispatch.dispatchRows, LeanSVM.Verify.CheckedDispatch.selectOp]
    (CheckedDispatch.dispatchRows rows PErr.invalidInstruction input)

end PerpUpG0004.Matcher
