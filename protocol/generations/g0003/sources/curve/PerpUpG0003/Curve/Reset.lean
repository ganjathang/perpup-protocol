/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcode 13, the recovery reset (INTERFACE.md section 7.5), and what it shares with the sweep.
-/
import PerpUpG0003.Curve.Trade

open LeanSVM LeanSVM.Math LeanSVM.CPI

namespace PerpUpG0003.Curve

/-- Moves exactly `amount` out of an escrow of `curve` and reads both balances back. `args` holds
    the quote mint account @0 and receives the amount @8. -/
@[noinline] def moveExactly (token source dest curve : AccountView) (args : Ptr) : SolanaM Unit := do
  let amount ← loadU64 args 8
  let before ← balance source
  SolanaM.require (before >= amount) errLedger
  let after ← add (← balance dest) amount
  if amount > 0 then transferByCurve token source dest curve args
  SolanaM.require ((← balance source) == before - amount) errLedger
  SolanaM.require ((← balance dest) == after) errLedger

/-! ### 13 RecoveryResetV1: [0 curve W, 1 share mint, 2 escrow W, 3 feeEscrow W, 4 quote mint,
    5 token program]; data 1. -/

@[noinline] def recoveryReset (arr program : Ptr) : SolanaM Unit := do
  let curve ← acc arr 0
  requireWritable curve
  requireWritable (← acc arr 2)
  requireWritable (← acc arr 3)
  requireQuote (← acc arr 4)
  requireToken (← acc arr 5)
  let c ← curveRecord curve program
  SolanaM.require ((← loadU8 c Crv.phase) == phaseOpen) errResetPhase
  requireKey (← acc arr 1) (c + Crv.shareMint) errCurveToken
  requireKey (← acc arr 2) (c + Crv.escrow) errCurveToken
  requireKey (← acc arr 3) (c + Crv.feeEscrow) errCurveToken
  SolanaM.require ((← supply (← acc arr 1)) == 0) errResetSupply
  let reserve ← loadU64 c Crv.reserve
  let args ← stackAlloc 16
  storeU64 args 0 (← acc arr 4)
  storeU64 args 8 reserve
  moveExactly (← acc arr 5) (← acc arr 2) (← acc arr 3) curve args
  count (c + Crv.ownerlessAccrued) reserve
  credit (c + Crv.ownerlessHeld) reserve
  startCurve c

/-! ### Checks of the sweep -/

/-- An unfrozen quote account of the treasury. -/
@[noinline] def treasuryAccount (a quote : AccountView) : SolanaM Unit := do
  let d ← tokenAccount a (AccountView.keyPtr quote) errTreasury
  SolanaM.require (← keyIs (d + Tok.owner)
    TREASURY_OWNER_0 TREASURY_OWNER_1 TREASURY_OWNER_2 TREASURY_OWNER_3) errTreasury

/-- Privileges, quote mint and token program of the sweep. -/
@[noinline] def sweepAccounts (arr : Ptr) : SolanaM Unit := do
  requireWritable (← acc arr 0)
  requireWritable (← acc arr 1)
  requireWritable (← acc arr 2)
  requireWritable (← acc arr 4)
  requireWritable (← acc arr 6)
  requireQuote (← acc arr 3)
  requireToken (← acc arr 5)

end PerpUpG0003.Curve
