/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The record of the price program that the pool is made with.
-/
import PerpUpG0004.Policy
import PerpUpG0004.Verifier.Support

open LeanSVM

namespace PerpUpG0004.Verifier

/-- A price record of `program` for `mint`, in the layout the consumers read and with the compiled sampling
    parameters. That the pool was made with this account is checked with its record. -/
@[noinline] def priceRecord (evidence : AccountView) (program mint : Ptr) : SolanaM Ptr := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr evidence) program) errEvidenceOwner
  SolanaM.require ((← AccountView.dataLen evidence) == priceSize) errEvidenceLayout
  let e := AccountView.dataPtr evidence
  SolanaM.require ((← Policy.recordDiff e) == 0) errEvidenceLayout
  requireSame (e + Price.feedId) mint errEvidenceNames
  return e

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
    writes the depth `D`, which is the size the opener chose, to `depthOut`. -/
@[noinline] def checkEvidence (arr r data clock depthOut : Ptr) : SolanaM Ptr := do
  requireSame (← keyAt arr 1) (data + Dat.priceKey) errEvidenceNames
  let e ← priceRecord (← acc arr 1) (r + Rel.feedProgram) (data + Dat.mint)
  requireEligible e
  SolanaM.require ((← loadU64 e Price.settled) == 1) errNotSettled
  requireFresh e clock
  SolanaM.require ((← loadU64 data Dat.unitId) == (← byteAt e Price.unit)) errUnitId
  storeU64 depthOut 0 (← Policy.openerDepth (← loadU64 data Dat.target))
  return e

end PerpUpG0004.Verifier
