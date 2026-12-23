/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The price account and the mint reference behind it (INTERFACE.md sections 5.3, 8.4, 9.1, 9.4).
-/
import PerpUpG0003.Policy
import PerpUpG0003.Verifier.Support

open LeanSVM

namespace PerpUpG0003.Verifier

/-- 0 iff `target` is the FEED's address `["mfed", mint, unit]` with the bump stored in `e`. -/
@[noinline] def priceDiff (e mint feed target : UInt64) : SolanaM UInt64 := do
  let v ← stackAlloc 104
  storeU32 v 96 priceTag
  part v 0 (v + 96) 4
  part v 1 mint 32
  part v 2 (e + Price.unit) 1
  seedsDiff v 3 (e + Price.bump) feed target

/-- 0 iff `target` is the FEED's address `["mfix", mint]` with the bump stored in `f`. -/
@[noinline] def referenceDiff (f mint feed target : UInt64) : SolanaM UInt64 := do
  let v ← stackAlloc 88
  storeU32 v 80 referenceTag
  part v 0 (v + 80) 4
  part v 1 mint 32
  seedsDiff v 2 (f + Ref.bump) feed target

/-- A price account of `feed` for `mint`, derived from this mint reference. -/
@[noinline] def priceRecord (evidence reference : AccountView) (feed mint : Ptr) : SolanaM Ptr := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr evidence) feed) errEvidenceOwner
  SolanaM.require ((← AccountView.dataLen evidence) == priceSize) errEvidenceLayout
  let e := AccountView.dataPtr evidence
  SolanaM.require ((← loadU64 e 0) == priceMagic) errEvidenceLayout
  SolanaM.require ((← loadU16 e Price.layout) == priceLayout) errEvidenceLayout
  SolanaM.require ((← loadU8 e Price.verification) == 1) errEvidenceLayout
  SolanaM.require ((← loadU32 e Price.exponent) == 0xfffffffa) errEvidenceLayout
  SolanaM.require ((← priceDiff e mint feed (AccountView.keyPtr evidence)) == 0) errEvidenceAddress
  requireSame (e + Price.feedId) mint errEvidenceNames
  requireSame (e + Price.mintRef) (AccountView.keyPtr reference) errEvidenceNames
  return e

@[noinline] def referenceRecord (reference : AccountView) (feed mint : Ptr) : SolanaM Ptr := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr reference) feed) errReferenceForm
  SolanaM.require ((← AccountView.dataLen reference) == referenceSize) errReferenceForm
  let f := AccountView.dataPtr reference
  SolanaM.require ((← loadU64 f 0) == referenceMagic) errReferenceForm
  SolanaM.require ((← referenceDiff f mint feed (AccountView.keyPtr reference)) == 0) errReferenceAddress
  SolanaM.require ((← loadU8 f Ref.hasHistory) == 1) errNoHistory
  return f

/-- The price account shows the round the mint reference holds now. -/
@[noinline] def requireCurrentRound (e f : Ptr) : SolanaM Unit := do
  let a ← loadU64 e Price.digest
  let b ← loadU64 (e + 8) Price.digest
  let c ← loadU64 (e + 16) Price.digest
  SolanaM.require (a == (← loadU64 f Ref.digest) && b == (← loadU64 (f + 8) Ref.digest) && c == (← loadU64 (f + 16) Ref.digest)) errRound
  SolanaM.require ((← loadU64 e Price.publishTime) == (← loadU64 f Ref.time)) errRoundTime

/-- `armed == 1` and `0 <= now - armedAt < 1,200`; the difference wraps for a later `armedAt`. -/
@[noinline] def requireNotArmed (f clock : Ptr) : SolanaM Unit := do
  let age := (← loadU64 clock 32) - (← loadU64 f Ref.armedAt)
  SolanaM.require ((← loadU8 f Ref.armed) == 0 || age >= Policy.ARMED_SECONDS) errArmed

/-- Slot and time bounds of the policy. Times are signed 64-bit values; their difference is taken
    modulo 2^64 and its upper half read as negative. -/
@[noinline] def requireFresh (e clock : Ptr) : SolanaM Unit := do
  let slot ← loadU64 clock 0
  let signed ← loadU64 e Price.signedSlot
  SolanaM.require (signed <= slot) errSignedSlotAhead
  SolanaM.require (slot - signed <= Policy.EVIDENCE_MAX_AGE_SLOTS) errSignedSlotOld
  let now ← loadU64 clock 32
  let time ← loadU64 e Price.publishTime
  if now - time < 0x8000000000000000 then
    SolanaM.require (now - time <= Policy.EVIDENCE_MAX_AGE_SECONDS) errObservedOld
  else
    SolanaM.require (time - now <= Policy.EVIDENCE_MAX_FUTURE_SECONDS) errObservedAhead

/-- Price and confidence. The second bound keeps the products below 2^64. -/
@[noinline] def requireEligible (e : Ptr) : SolanaM Unit := do
  let price ← loadU64 e Price.price
  SolanaM.require (price >= Policy.PRICE_MIN && price <= Policy.PRICE_MAX) errPrice
  let conf ← loadU64 e Price.conf
  SolanaM.require (conf <= price && conf * Policy.BPS <= price * Policy.MAX_CONF_BPS) errConfidence

/-- Evidence of a graduation in the order of section 9.1. Returns the price account's data and
    writes the total depth to `depthOut`. -/
@[noinline] def checkEvidence (arr r data clock depthOut : Ptr) : SolanaM Ptr := do
  let e ← priceRecord (← acc arr 1) (← acc arr 9) (r + Rel.feedProgram) (data + Dat.mint)
  let f ← referenceRecord (← acc arr 9) (r + Rel.feedProgram) (data + Dat.mint)
  SolanaM.require ((← loadU8 f Ref.selValid) == 1) errNoSelection
  SolanaM.require ((← byteAt f Ref.selUnit) == (← byteAt e Price.unit)) errOtherUnit
  requireCurrentRound e f
  requireEligible e
  requireNotArmed f clock
  let depthA ← loadU64 e Price.depthA
  let depthB ← loadU64 e Price.depthB
  SolanaM.require (depthA != 0 && depthB != 0) errDepth
  SolanaM.require (depthA + depthB >= depthA) errDepthOverflow
  requireFresh e clock
  SolanaM.require ((← loadU64 data Dat.unitId) == (← byteAt e Price.unit)) errUnitId
  storeU64 depthOut 0 (depthA + depthB)
  return e

end PerpUpG0003.Verifier
