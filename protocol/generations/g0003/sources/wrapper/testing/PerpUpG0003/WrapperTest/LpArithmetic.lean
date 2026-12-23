/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Test program around the pure functions of LpMath and LpRules: [result W], data [which u8, seven
  words]. It writes up to three result words, so that a case can compare the compiled code with an
  independent reference before an instruction uses it.
-/
import LeanSVM
import PerpUpG0003.Wrapper.LpMath
import PerpUpG0003.Wrapper.LpRules

open LeanSVM PerpUpG0003.Wrapper

namespace PerpUpG0003.WrapperTest.LpArithmetic

@[inline] def word (args : Ptr) (i : UInt64) : SolanaM UInt64 := loadU64 args (8 * i)

@[inline] def answer (out : Ptr) (a b c : UInt64) : SolanaM Unit := do
  storeU64 out 0 a
  storeU64 out 8 b
  storeU64 out 16 c

/-- amount, minOut, T, E + R, R -> minted, cost -/
@[noinline] def deposit (args out : Ptr) : SolanaM Unit := do
  let total ← word args 2
  let base ← word args 3
  let minted := mintedShares (← word args 0) (← word args 1) total base (← word args 4)
  answer out minted (if minted == 0 then 0 else depositCost minted base total) 0

/-- x, A, L, F, E, I, R -> paid shares, payment, forfeited profit -/
@[noinline] def redemption (args out : Ptr) : SolanaM Unit := do
  let ordinary ← word args 1
  let total := ordinary + (← word args 2)
  let equity ← word args 4
  let paid ← payableShares (← word args 0) ordinary total equity (availableQuote (← word args 3) equity (← word args 5))
  answer out paid (shareOf paid equity total) (shareOf paid (← word args 6) total)

/-- start, lock, total, quote -> payment -/
@[noinline] def lot (args out : Ptr) : SolanaM Unit := do
  answer out (lotPayment (← word args 0) (← word args 1) (← word args 2) (← word args 3)) 0 0

/-- income, carry -> LP part, treasury part, next carry -/
@[noinline] def fees (args out : Ptr) : SolanaM Unit := do
  let income ← word args 0
  let carry ← word args 1
  answer out (lpFee income carry) (treasuryFee income carry) (nextCarry income carry)

/-- active, qualifies, interrupted, owner, armed, age -> code; whether an execution prices the request -/
@[noinline] def cancellation (args out : Ptr) : SolanaM Unit := do
  let active := (← word args 0) == 1
  let age ← word args 5
  let code := cancelCode active ((← word args 1) == 1) ((← word args 2) == 1) ((← word args 3) == 1) ((← word args 4) == 1) age
  answer out code (if executesPriced active age then 1 else 0) 0

/-- has history, slot, slot of the last round, armed, slot of the last candidate -> 1 in an outage -/
@[noinline] def interruption (args out : Ptr) : SolanaM Unit := do
  answer out (if outage (← word args 0) (← word args 1) (← word args 2) (← word args 3) (← word args 4) then 1 else 0) 0 0

/-- status, slot, last update, staleness limit -> code -/
@[noinline] def settlement (args out : Ptr) : SolanaM Unit := do
  answer out (settleCode (← word args 0) (← word args 1) (← word args 2) (← word args 3)) 0 0

/-- reference price, its unit, unit of the pool, all units plus 128 -> 1 when it can be shown -/
@[noinline] def shown (args out : Ptr) : SolanaM Unit := do
  answer out (if showable (← word args 0) (← word args 1) (← word args 2) then 1 else 0) 0 0

/-- pay, lock, forfeit, minOut, maxForfeit, flags -> 1 when the shares go back -/
@[noinline] def returned (args out : Ptr) : SolanaM Unit := do
  let back := redemptionReturns (← word args 0) (← word args 1) (← word args 2) (← word args 3) (← word args 4) (← word args 5)
  answer out (if back then 1 else 0) 0 0

/-- publishTime, now, signedSlot, slot -> 1 when usable by its time; 1 when usable by its slot -/
@[noinline] def evidence (args out : Ptr) : SolanaM Unit := do
  answer out (if timeUsable (← word args 0) (← word args 1) then 1 else 0) (if slotUsable (← word args 2) (← word args 3) then 1 else 0) 0

/-- postedSlot, publishTime, requestSlot, requestTime -> 1 when the round qualifies; the age of the request at postedSlot -/
@[noinline] def round (args out : Ptr) : SolanaM Unit := do
  let posted ← word args 0
  let asked ← word args 2
  answer out (if priceQualifies posted (← word args 1) asked (← word args 3) then 1 else 0) (ageOf posted asked) 0

/-- armed, armedAt, now -> 1 when the movement limit counts as armed -/
@[noinline] def arming (args out : Ptr) : SolanaM Unit := do
  answer out (if limitArmed (← word args 0) (← word args 1) (← word args 2) then 1 else 0) 0 0

def entrypoint (raw : Ptr) : SolanaM Unit := do
  let (n, a, ix, _) ← Input.parseIxOnly raw
  SolanaM.require (n == 1 && ix.len == 57 && (← AccountView.dataLen a) == 24) 1498
  let which ← loadU8 ix.ptr 0
  let args := ix.ptr + 1
  let out := AccountView.dataPtr a
  if which == 0 then deposit args out
  else if which == 1 then redemption args out
  else if which == 2 then lot args out
  else if which == 3 then fees args out
  else if which == 4 then cancellation args out
  else if which == 5 then settlement args out
  else if which == 6 then shown args out
  else if which == 7 then returned args out
  else if which == 8 then interruption args out
  else if which == 9 then evidence args out
  else if which == 10 then round args out
  else if which == 11 then arming args out
  else SolanaM.fail 1498

end PerpUpG0003.WrapperTest.LpArithmetic
