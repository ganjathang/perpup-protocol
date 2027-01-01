/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcode 30, HandoverV1 (INTERFACE.md section 7.8).
-/
import PerpUpG0004.Curve.Sweep

open LeanSVM LeanSVM.Math LeanSVM.CPI

namespace PerpUpG0004.Curve

/-! [0 curve W, 1 config, 2 release, 3 pool S, 4 escrow W, 5 feeEscrow W, 6 shareMint W,
    7 reserveReceiver W, 8 bufferReceiver W, 9 quote mint, 10 token program, 11 instructions
    sysvar, 12 vault, 13 evidence, 14 preState]; data 10: expectedHeadVersion @1, poolBump @9. -/

@[noinline] def handoverAccounts (arr : Ptr) : SolanaM Unit := do
  requireWritable (← acc arr 0)
  requireWritable (← acc arr 4)
  requireWritable (← acc arr 5)
  requireWritable (← acc arr 6)
  requireWritable (← acc arr 7)
  requireWritable (← acc arr 8)
  requireQuote (← acc arr 9)
  requireToken (← acc arr 10)

/-- The release the holders bought into, with the version the graduation was built for. The head
    of the config does not matter here. -/
@[noinline] def boundRelease (arr data c : Ptr) : SolanaM Ptr := do
  let _ ← configRecord (← acc arr 1) errConfig
  let r ← releaseRecord (← acc arr 2)
  requireKey (← acc arr 2) (c + Crv.release) errNotBound
  let version ← loadU64 c Crv.headVersion
  SolanaM.require (version == (← loadU64 data 1)) errBoundVersion
  SolanaM.require ((← loadU64 r Rel.sequence) == version) errBoundSequence
  SolanaM.require ((← loadU16 r Rel.handoverIface) == IFACE_V1) errHandoverIface
  SolanaM.require ((← loadU16 r Rel.verifierIface) == IFACE_V1) errVerifierIface
  SolanaM.require (← quoteKey (r + Rel.quoteMint)) errReleaseQuote
  return r

/-- The pool is this curve's address under the bound release's Wrapper, and it signed. -/
@[noinline] def signingPool (pool curve : AccountView) (r : Ptr) (bump : UInt8) : SolanaM Unit := do
  let diff ← indexedDiff (packTag curveTag bump) (AccountView.keyPtr curve)
    (← loadU16 (AccountView.dataPtr curve) Crv.epoch) (r + Rel.wrapper)
    (AccountView.keyPtr pool)
  SolanaM.require (diff == 0) errNotPool
  SolanaM.require (← AccountView.isSigner pool) errPoolUnsigned

@[noinline] def emptyReceiver (a quote pool : AccountView) (err : UInt64) : SolanaM Unit := do
  let d ← plainAccount a (AccountView.keyPtr quote) err
  SolanaM.require (← pubkeyEq (d + Tok.owner) (AccountView.keyPtr pool)) err
  SolanaM.require ((← loadU64 d Tok.amount) == 0) err

/-! ### Instructions sysvar -/

/-- `current index * 65536 + number of instructions`. -/
@[noinline] def instructionsHead (sysvar : AccountView) : SolanaM UInt64 := do
  SolanaM.require (← keyIs (AccountView.keyPtr sysvar)
    INSTRUCTIONS_SYSVAR_0 INSTRUCTIONS_SYSVAR_1 INSTRUCTIONS_SYSVAR_2 INSTRUCTIONS_SYSVAR_3) errInstructions
  let len ← AccountView.dataLen sysvar
  SolanaM.require (len >= 4) errInstructions
  let d := AccountView.dataPtr sysvar
  let current := (← loadU16 d (len - 2)).toUInt64
  let count := (← loadU16 d 0).toUInt64
  SolanaM.require (current < count) errInstructions
  return current * 65536 + count

/-- Finds top-level instruction `index` and writes to `out`: program id pointer @0, pointer to the
    first account's key @8 (0 without accounts), data length @16, data pointer @24. -/
@[noinline] def instructionAt (sysvar : AccountView) (index : UInt64) (out : Ptr) : SolanaM Bool := do
  let d := AccountView.dataPtr sysvar
  let len ← AccountView.dataLen sysvar
  if index >= (← loadU16 d 0).toUInt64 then return false
  if 4 + 2 * index > len then return false
  let start := (← loadU16 d (2 + 2 * index)).toUInt64
  if start + 2 > len then return false
  let accounts := (← loadU16 d start).toUInt64
  let programAt := start + 2 + 33 * accounts
  if programAt + 34 > len then return false
  let dataLen := (← loadU16 d (programAt + 32)).toUInt64
  if programAt + 34 + dataLen > len then return false
  storeU64 out 0 (d + programAt)
  storeU64 out 8 (if accounts == 0 then 0 else d + start + 3)
  storeU64 out 16 dataLen
  storeU64 out 24 (d + programAt + 34)
  return true

/-- The next top-level instruction finalises this curve, and it is the last one. -/
@[noinline] def requireFinalizeNext (sysvar : AccountView) (program curveKey : Ptr) : SolanaM Unit := do
  let out ← stackAlloc 32
  let head ← instructionsHead sysvar
  let next := head / 65536 + 1
  SolanaM.require (← instructionAt sysvar next out) errNextInstruction
  SolanaM.require (← pubkeyEq (← loadU64 out 0) program) errNextInstruction
  let first ← loadU64 out 8
  SolanaM.require (first != 0) errNextInstruction
  SolanaM.require (← pubkeyEq first curveKey) errNextInstruction
  SolanaM.require ((← loadU64 out 16) >= 1) errNextInstruction
  SolanaM.require ((← loadU8 (← loadU64 out 24) 0) == 31) errNextInstruction
  SolanaM.require (next + 1 == head % 65536) errNotLast

/-- This program runs as the last top-level instruction. -/
@[noinline] def requireTopLevelLast (sysvar : AccountView) (program : Ptr) : SolanaM Unit := do
  let out ← stackAlloc 32
  let head ← instructionsHead sysvar
  SolanaM.require (← instructionAt sysvar (head / 65536) out) errNotTopLevel
  SolanaM.require (← pubkeyEq (← loadU64 out 0) program) errNotTopLevel
  SolanaM.require (head / 65536 + 1 == head % 65536) errNotLast

/-! ### Evidence -/

/-- Owner, size and age. Two integers are read, at the offsets the release declares. -/
@[noinline] def freshEvidence (evidence : AccountView) (r : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr evidence) (r + Rel.feedProgram)) errEvidence
  let least := (← loadU32 r Rel.evidenceMinSize).toUInt64
  SolanaM.require ((← AccountView.dataLen evidence) >= least) errEvidence
  let clock ← stackAlloc 40
  readClock clock
  let d := AccountView.dataPtr evidence
  let time := (← loadU64 d (← loadU16 r Rel.timeOffset).toUInt64) ^^^ signBit
  let now := (← loadU64 clock 32) ^^^ signBit
  if time > now then
    SolanaM.require (time - now <= EVIDENCE_MAX_FUTURE_SECONDS) errEvidenceTime
  else
    SolanaM.require (now - time <= EVIDENCE_MAX_AGE_SECONDS) errEvidenceTime
  let slot ← loadU64 clock 0
  let signed ← loadU64 d (← loadU16 r Rel.slotOffset).toUInt64
  SolanaM.require (signed <= slot && slot - signed <= EVIDENCE_MAX_AGE_SLOTS) errEvidenceSlot

/-- `sha256("PUGEV002" || key || data)` of the evidence account. -/
@[noinline] def evidenceCommitment (evidence : AccountView) (out : Ptr) : SolanaM Unit := do
  let s ← stackAlloc 56
  storeU64 s 0 evidenceDomain
  part (s + 8) 0 s 8
  part (s + 8) 1 (AccountView.keyPtr evidence) 32
  part (s + 8) 2 (AccountView.dataPtr evidence) (← AccountView.dataLen evidence)
  let rc ← sysSha256 (s + 8) 3 out
  SolanaM.require (rc == 0) rc

@[noinline] def dataCommitment (a : AccountView) (out : Ptr) : SolanaM Unit := do
  let s ← stackAlloc 16
  part s 0 (AccountView.dataPtr a) (← AccountView.dataLen a)
  let rc ← sysSha256 s 1 out
  SolanaM.require (rc == 0) rc

/-! ### Handover -/

/-- The vault whose balance is read is a token account. -/
@[noinline] def requireVault (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← tokenKey (AccountView.ownerPtr a)) errVault
  SolanaM.require ((← AccountView.dataLen a) == tokenSize) errVault

/-- The mint authority of `mint` is `pool`. -/
@[noinline] def requireMintAuthority (mint pool : AccountView) (err : UInt64) : SolanaM Unit := do
  let d := AccountView.dataPtr mint
  SolanaM.require ((← loadU32 d Mint.authorityTag) == 1) err
  SolanaM.require (← pubkeyEq (d + Mint.authority) (AccountView.keyPtr pool)) err

@[noinline] def handoverChecks (arr data c program : Ptr) : SolanaM Unit := do
  let phase ← loadU8 c Crv.phase
  SolanaM.require (phase <= phaseFrozen && (← loadU64 c Crv.reserve) == (← loadU64 c Crv.target)) errNotFull
  SolanaM.require ((← supply (← acc arr 6)) >= (← loadU64 c Crv.target)) errSupplyShort
  let r ← boundRelease arr data c
  let pool ← acc arr 3
  signingPool pool (← acc arr 0) r (← loadU8 data 9)
  let quote ← acc arr 9
  emptyReceiver (← acc arr 7) quote pool errReserveReceiver
  emptyReceiver (← acc arr 8) quote pool errBufferReceiver
  requireFinalizeNext (← acc arr 11) program (← keyAt arr 0)
  requireKey (← acc arr 12) (r + Rel.vault) errVault
  requireKey (← acc arr 14) (r + Rel.preState) errPreState
  requireVault (← acc arr 12)
  requireKey (← acc arr 13) (c + Crv.priceKey) errEvidence
  freshEvidence (← acc arr 13) r
  SolanaM.require ((← balance (← acc arr 4)) >= (← loadU64 c Crv.reserve)) errReserveShort
  SolanaM.require ((← loadU64 c Crv.buffer) >= (← bufferDue c)) errFeesShort

/-- The most that the fees add to the capital: all of them behind a bonding curve, the fee rate of the target after a
    fair launch. What is above goes to the buffer receiver. -/
@[noinline] def capitalLimit (c : Ptr) (fees : UInt64) : SolanaM UInt64 := do
  if (← loadU8 c Crv.kind) == kindFair then
    mulDiv64 (← loadU64 c Crv.target) (← loadU64 c Crv.feeBps) BPS
  else return fees

/-- What the pot and the part of the pool add to the capital of the market, which never exceeds the supply. -/
@[noinline] def extraCapital (arr c : Ptr) : SolanaM UInt64 := do
  let fees ← add (← loadU64 c Crv.pot) (← loadU64 c Crv.poolPart)
  return min (min fees (← capitalLimit c fees)) ((← supply (← acc arr 6)) - (← loadU64 c Crv.target))

/-- The buffer receiver gets the buffer and what the capital has no room for. -/
@[noinline] def recordPaid (c : Ptr) (extra : UInt64) : SolanaM Unit := do
  storeU64 c Crv.bufferPaid ((← feesKept c) - extra)
  storeU64 c Crv.capitalPaid (← add (← loadU64 c Crv.reserve) extra)
  storeU64 c Crv.buffer 0
  storeU64 c Crv.pot 0
  storeU64 c Crv.poolPart 0

@[noinline] def handoverRecord (arr c : Ptr) (extra : UInt64) : SolanaM Unit := do
  pubkeyCopy (c + Crv.pool) (← keyAt arr 3)
  pubkeyCopy (c + Crv.reserveReceiver) (← keyAt arr 7)
  pubkeyCopy (c + Crv.bufferReceiver) (← keyAt arr 8)
  evidenceCommitment (← acc arr 13) (c + Crv.evidence)
  dataCommitment (← acc arr 14) (c + Crv.preState)
  storeU64 c Crv.vaultBefore (← balance (← acc arr 12))
  storeU64 c Crv.supply (← supply (← acc arr 6))
  storeU64 c Crv.escrowAfter ((← balance (← acc arr 4)) - (← loadU64 c Crv.reserve))
  recordPaid c extra
  storeU8 c Crv.phase phaseHandover

/-- Sends `args` = [quote mint account, amount] to an empty receiver and reads both sides back. -/
@[noinline] def handOut (arr args : Ptr) (source dest : AccountView) (err : UInt64) : SolanaM Unit := do
  let amount ← loadU64 args 8
  let before ← balance source
  transferByCurve (← acc arr 10) source dest (← acc arr 0) args
  SolanaM.require ((← balance dest) == amount) err
  SolanaM.require (before >= amount && (← balance source) == before - amount) err

@[noinline] def handover (arr data program : Ptr) : SolanaM Unit := do
  handoverAccounts arr
  let c ← curveRecord (← acc arr 0) program
  requireKey (← acc arr 6) (c + Crv.shareMint) errCurveToken
  requireKey (← acc arr 4) (c + Crv.escrow) errCurveToken
  requireKey (← acc arr 5) (c + Crv.feeEscrow) errCurveToken
  handoverChecks arr data c program
  let extra ← extraCapital arr c
  handoverRecord arr c extra
  let args ← stackAlloc 16
  storeU64 args 0 (← acc arr 9)
  storeU64 args 8 (← loadU64 c Crv.reserve)
  handOut arr args (← acc arr 4) (← acc arr 7) errReserveMoved
  storeU64 args 8 extra
  moveExactly (← acc arr 10) (← acc arr 5) (← acc arr 7) (← acc arr 0) args
  storeU64 args 8 (← loadU64 c Crv.bufferPaid)
  handOut arr args (← acc arr 5) (← acc arr 8) errBufferMoved
  let mint ← acc arr 6
  giveMintByCurve (← acc arr 10) mint (← acc arr 0) (← keyAt arr 3)
  requireMintAuthority mint (← acc arr 3) errHandoverAuthority
  SolanaM.require ((← supply mint) == (← loadU64 c Crv.supply)) errHandoverSupply

end PerpUpG0004.Curve
