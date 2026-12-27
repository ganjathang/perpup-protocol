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

Two instructions.

`Init` (op 0), account `context` (writable, signer, fresh): writes the settings, once. No instruction changes them.

`Quote` (op 2, what Core sends a matcher), accounts `context` (writable), the maker's portfolio, and a third one that
Core passes and nothing here reads: answers one row by `Policy.quote`. Nobody signs, so anybody can call it; such a call
writes only the answer, and Core accepts an answer only under the number that it asked with.
-/
set_option autoImplicit false

namespace PerpUpG0004.Matcher

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery Percolator

/-! ### Op 0 `Init`

Data: `[0, 0 × 7, portfolio : 32, market : u64, depth : u64, halfSpread : u64, skew : u64, slope : u64, maxOi : u64,
baseCapacity : u64]`.
The context signs, so nobody can take it between its creation and this instruction. -/

abbrev initLen : UInt64 := 96

@[inline] def freshSpec : AccountSpec (Fin 1) :=
  { writable := true, signer := true, owner := .program, minSize := contextSize, exactSize := some contextSize,
    tag := some (0, 0), errTag := Err.accountAlreadyInitialized }

@[inline] def initHandler : Handler 1 (Fin 1) initLen Context Context where
  targets := fun _ => 0
  specs := [(0, freshSpec)]
  read := do
    Query.check ((← Query.ixLen) == initLen) Err.invalidInstructionData
    let portfolio ← argPubkey 8
    let marketId ← Query.arg 40
    let depth ← Query.arg 48
    let halfSpread ← Query.arg 56
    let skew ← Query.arg 64
    let slope ← Query.arg 72
    let maxOi ← Query.arg 80
    let baseCapacity ← Query.arg 88
    Query.check (Policy.settingsFit halfSpread skew slope maxOi baseCapacity) PErr.invalidParams
    -- the answer is empty until the first quote
    return ⟨0, 0, 0, 0, portfolio, marketId, depth, halfSpread, skew, slope, maxOi, baseCapacity⟩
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

structure Quoted where
  (number price qty : UInt64)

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
    return ⟨number, pool, ⟨takerBuys, oldPrice, makerSide, qty, mark, bandBps, makerContracts⟩⟩
  compute := fun r _ => do
    let a ← Policy.quote r.pool r.ask
    return ⟨r.number, a.price, a.qty⟩
  fields := fun _ _ _ r => Context.set [.header 0, .seq r.number, .price r.price, .qty r.qty]
  event := fun _ now _ => ⟨2, now, 0, 0, 0⟩

def quoteEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry (fun _ => quoteHandler) getClockSlot PErr.aliasedAccounts input

/-! ### Dispatch -/

def rows : CheckedDispatch.OpcodeRows :=
  [(0, CheckedDispatch.exactly 1 initEntry), (2, CheckedDispatch.exactly 3 quoteEntry)]

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry [LeanSVM.Verify.CheckedDispatch.dispatchRows, LeanSVM.Verify.CheckedDispatch.selectOp]
    (CheckedDispatch.dispatchRows rows PErr.invalidInstruction input)

end PerpUpG0004.Matcher
