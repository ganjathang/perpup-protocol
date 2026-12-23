/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcodes 0 to 4: initialisation, settings and operator replacement (INTERFACE.md section 6).
-/
import PerpUpG0003.Register.Support

open LeanSVM

namespace PerpUpG0003.Register

@[inline] def checkTarget (target : UInt64) : SolanaM Unit :=
  SolanaM.require (target >= TARGET_MIN && target <= TARGET_MAX) errTargetRange

@[inline] def checkFee (fee : UInt64) : SolanaM Unit :=
  SolanaM.require (fee >= CURVE_FEE_MIN_BPS && fee <= CURVE_FEE_MAX_BPS) errFeeRange

/-- The lower bound is part of the comparison so that a build with a positive minimum needs no
    code change: `notice - MIN` wraps above the span for every smaller value. -/
@[inline] def checkNotice (notice : UInt64) : SolanaM Unit :=
  SolanaM.require (notice - NOTICE_MIN_SECONDS <= NOTICE_MAX_SECONDS - NOTICE_MIN_SECONDS) errNoticeRange

/-! ### 0 Initialize: [0 bootstrap S W, 1 config W, 2 system];
    data 65: operator @1, curveTarget @33, curveFeeBps @41, noticeSeconds @49, fund @57. -/

@[noinline] def createConfig (arr program fund : UInt64) : SolanaM Ptr := do
  let s ← stackAlloc seedBlock
  let list ← stackAlloc 40
  let config ← acc arr 1
  seedTag s configTag
  findSeeds s 1 program errConfig
  SolanaM.require (← pubkeyEq (AccountView.keyPtr config) (s + 128)) errConfig
  SolanaM.require (← absent config) errConfigExists
  let bump ← loadU8 s 160
  let seeds ← signerFor s 1 bump
  storeU64 list 0 (← acc arr 0)
  storeU64 list 8 config
  storeU64 list 16 (← acc arr 2)
  storeU64 list 24 program
  storeU64 list 32 seeds
  create list fund configSize
  let d := AccountView.dataPtr config
  storeU8 d Cfg.bump bump
  return d

@[noinline] def initializeConfig (arr data program : Ptr) : SolanaM Unit := do
  let bootstrap ← acc arr 0
  requirePayer bootstrap
  requireWritable (← acc arr 1)
  requireSystem (← acc arr 2)
  SolanaM.require (← keyIs (AccountView.keyPtr bootstrap)
    BOOTSTRAP_KEY_0 BOOTSTRAP_KEY_1 BOOTSTRAP_KEY_2 BOOTSTRAP_KEY_3) errNotBootstrap
  SolanaM.require (!(← zeroKey (data + 1))) errZeroOperator
  let target ← loadU64 data 33
  let fee ← loadU64 data 41
  let notice ← loadU64 data 49
  checkTarget target
  checkFee fee
  checkNotice notice
  let d ← createConfig arr program (← loadU64 data 57)
  storeU64 d 0 configMagic
  pubkeyCopy (d + Cfg.operator) (data + 1)
  storeU64 d Cfg.nextSequence 1
  storeU64 d Cfg.paramsVersion 1
  storeU64 d Cfg.curveTarget target
  storeU64 d Cfg.curveFeeBps fee
  storeU64 d Cfg.noticeSeconds notice

/-! ### 1 SetParams: [0 operator S, 1 config W];
    data 25: expectedParamsVersion @1, curveTarget @9, curveFeeBps @17. -/
@[noinline] def setParams (arr data program : Ptr) : SolanaM Unit := do
  requireWritable (← acc arr 1)
  let d ← operatorConfig (← acc arr 0) (← acc arr 1) program
  let version ← loadU64 d Cfg.paramsVersion
  SolanaM.require ((← loadU64 data 1) == version) errStaleParams
  let target ← loadU64 data 9
  let fee ← loadU64 data 17
  checkTarget target
  checkFee fee
  SolanaM.require (version != 0xffffffffffffffff) errParamsOverflow
  storeU64 d Cfg.curveTarget target
  storeU64 d Cfg.curveFeeBps fee
  storeU64 d Cfg.paramsVersion (version + 1)

/-! ### 2 ProposeOperator: [0 operator S, 1 config W]; data 41: newOperator @1, expiry @33. -/
@[noinline] def proposeOperator (arr data program : Ptr) : SolanaM Unit := do
  requireWritable (← acc arr 1)
  let d ← operatorConfig (← acc arr 0) (← acc arr 1) program
  SolanaM.require (!(← zeroKey (data + 1))) errZeroOperator
  SolanaM.require (!(← pubkeyEq (data + 1) (d + Cfg.operator))) errSameOperator
  let expiry ← loadU64 data 33
  let ordered := expiry ^^^ signBit
  let now ← nowOrdered
  let last ← addTime now OPERATOR_PROPOSAL_MAX_SECONDS
  SolanaM.require (now < ordered && ordered <= last) errExpiryRange
  storeU8 d Cfg.proposalSet 1
  pubkeyCopy (d + Cfg.pendingOperator) (data + 1)
  storeU64 d Cfg.proposalExpiry expiry

@[noinline] def clearProposal (d : Ptr) : SolanaM Unit := do
  storeU8 d Cfg.proposalSet 0
  clearKey (d + Cfg.pendingOperator)
  storeU64 d Cfg.proposalExpiry 0

/-! ### Pending release, shared by AcceptOperator, ActivateRelease and CancelRelease -/

/-- `a` is a valid release record, then the pending one of config `d`, with status pending. A valid
    record never has the zero key, so an absent pending release fails the comparison. -/
@[noinline] def pendingRelease (a : AccountView) (d program : Ptr) : SolanaM Ptr := do
  let r ← releaseRecord a program
  SolanaM.require (← pubkeyEq (AccountView.keyPtr a) (d + Cfg.pendingRelease)) errNotPendingRelease
  requireWritable a
  SolanaM.require ((← loadU8 r Rel.status) == statusPending) errNotPendingRelease
  return r

@[noinline] def cancelPending (a : AccountView) (d program : Ptr) : SolanaM Unit := do
  let r ← pendingRelease a d program
  storeU8 r Rel.status statusCancelled
  clearKey (d + Cfg.pendingRelease)

/-! ### 3 AcceptOperator: [0 newOperator S, 1 config W, 2 pending release W or system]; data 1. -/
@[noinline] def acceptOperator (arr program : Ptr) : SolanaM Unit := do
  let candidate ← acc arr 0
  let release ← acc arr 2
  requireSignature candidate
  requireWritable (← acc arr 1)
  let d ← configRecord (← acc arr 1) program
  SolanaM.require ((← loadU8 d Cfg.proposalSet) == 1) errNoOperatorProposal
  let expiry ← loadU64 d Cfg.proposalExpiry
  SolanaM.require ((← nowOrdered) < (expiry ^^^ signBit)) errNoOperatorProposal
  SolanaM.require (← pubkeyEq (AccountView.keyPtr candidate) (d + Cfg.pendingOperator)) errNotProposedOperator
  if (← zeroKey (d + Cfg.pendingRelease)) then
    SolanaM.require (← zeroKey (AccountView.keyPtr release)) errNotPendingRelease
  else
    cancelPending release d program
  pubkeyCopy (d + Cfg.operator) (d + Cfg.pendingOperator)
  clearProposal d

/-! ### 4 CancelOperator: [0 operator S, 1 config W]; data 1. -/
@[noinline] def cancelOperator (arr program : Ptr) : SolanaM Unit := do
  requireWritable (← acc arr 1)
  let d ← operatorConfig (← acc arr 0) (← acc arr 1) program
  clearProposal d

end PerpUpG0003.Register
