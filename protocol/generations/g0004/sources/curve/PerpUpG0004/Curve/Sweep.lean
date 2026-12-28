/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcode 12, SweepV1 (INTERFACE.md section 7.7).
-/
import PerpUpG0004.Curve.Reset

open LeanSVM LeanSVM.CPI

namespace PerpUpG0004.Curve

/-! [0 curve W, 1 escrow W, 2 feeEscrow W, 3 quote mint, 4 treasury token account W, 5 token
    program, 6 payer W]; data 1. Every amount is computed from the opening balances and the opening
    ledger before the first transfer. -/

/-! The plan of a sweep: what each escrow pays, and the part of the fee escrow that nobody asked for. -/
namespace Plan
  abbrev reserveOut : UInt64 := 0
  abbrev feeOut     : UInt64 := 8
  abbrev feeSurplus : UInt64 := 16
  abbrev block      : UInt64 := 24
end Plan

/-- The buffer contribution `floor(target x 80 / 10,000)`. -/
@[noinline] def bufferDue (c : Ptr) : SolanaM UInt64 := do
  return (← loadU64 c Crv.target) * BUFFER_SEED_BPS / BPS

/-- Sends `amount` from `source` to the treasury and closes an escrow that a graduated curve no
    longer needs. -/
@[noinline] def sweepEscrow (arr c : Ptr) (source : AccountView) (amount : UInt64) : SolanaM Unit := do
  let args ← stackAlloc 16
  let token ← acc arr 5
  let curve ← acc arr 0
  storeU64 args 0 (← acc arr 3)
  storeU64 args 8 amount
  moveExactly token source (← acc arr 4) curve args
  if (← loadU8 c Crv.phase) == phaseGraduated && (← balance source) == 0 then
    closeByCurve token source (← acc arr 6) curve

@[noinline] def planReserve (escrow : AccountView) (c plan : Ptr) : SolanaM Unit := do
  let held ← balance escrow
  let reserve ← loadU64 c Crv.reserve
  SolanaM.require (held >= reserve) errLedger
  storeU64 plan Plan.reserveOut (held - reserve)

/-- What stays in the fee escrow: the buffer, the pot of the holders and the part of the pool. A handover pays all three
    out, so a graduated curve keeps nothing. -/
@[noinline] def feesKept (c : Ptr) : SolanaM UInt64 := do
  add (← loadU64 c Crv.buffer) (← add (← loadU64 c Crv.pot) (← loadU64 c Crv.poolPart))

@[noinline] def planFees (escrow : AccountView) (c plan : Ptr) : SolanaM Unit := do
  let held ← balance escrow
  let kept ← feesKept c
  let owed ← add kept (← add (← loadU64 c Crv.protocol) (← loadU64 c Crv.ownerlessHeld))
  SolanaM.require (held >= owed) errLedger
  storeU64 plan Plan.feeOut (held - kept)
  storeU64 plan Plan.feeSurplus (held - owed)

/-- A closed fee escrow owes nothing, so its counters are zero. -/
@[noinline] def commitSweep (c plan : Ptr) : SolanaM Unit := do
  count (c + Crv.paidDonations) ((← loadU64 plan Plan.reserveOut) + (← loadU64 plan Plan.feeSurplus))
  count (c + Crv.paidOwnerless) (← loadU64 c Crv.ownerlessHeld)
  count (c + Crv.paidFees) (← loadU64 c Crv.protocol)
  storeU64 c Crv.ownerlessHeld 0
  storeU64 c Crv.protocol 0

/-- A closed escrow is skipped. Only a graduated curve has one. -/
@[noinline] def escrowLives (a : AccountView) (c : Ptr) : SolanaM Bool := do
  let lives ← isTokenAccount a
  SolanaM.require (lives || (← loadU8 c Crv.phase) == phaseGraduated) errCurveToken
  return lives

@[noinline] def sweep (arr program : Ptr) : SolanaM Unit := do
  sweepAccounts arr
  let c ← curveRecord (← acc arr 0) program
  SolanaM.require ((← loadU8 c Crv.phase) != phaseHandover) errSweepHandover
  treasuryAccount (← acc arr 4) (← acc arr 3)
  requireKey (← acc arr 1) (c + Crv.escrow) errCurveToken
  requireKey (← acc arr 2) (c + Crv.feeEscrow) errCurveToken
  requireKey (← acc arr 6) (c + Crv.payer) errRentPayer
  let escrow ← acc arr 1
  let feeEscrow ← acc arr 2
  let reserveLives ← escrowLives escrow c
  let feesLive ← escrowLives feeEscrow c
  let plan ← stackAlloc Plan.block
  storeU64 plan Plan.reserveOut 0
  storeU64 plan Plan.feeSurplus 0
  if reserveLives then planReserve escrow c plan
  if feesLive then planFees feeEscrow c plan
  if reserveLives then sweepEscrow arr c escrow (← loadU64 plan Plan.reserveOut)
  if feesLive then sweepEscrow arr c feeEscrow (← loadU64 plan Plan.feeOut)
  commitSweep c plan

end PerpUpG0004.Curve
