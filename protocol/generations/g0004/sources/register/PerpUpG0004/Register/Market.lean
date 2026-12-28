/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcodes 8 to 10 and 13: reservation, market record, resolution and the emptied mark
  (INTERFACE.md of the released line, sections 6, 6.1 and 6.2).
-/
import PerpUpG0004.Register.Release

open LeanSVM LeanSVM.CPI

namespace PerpUpG0004.Register

/-- The signing curve `["curv", offer, epoch, bump]` of the compiled Curve program; `data` holds
    offer @1, epoch @33 and bump @35 in both instructions. -/
@[noinline] def curveSigner (curve : AccountView) (data : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner curve) errCurveSigner
  let owner ← stackAlloc 32
  storeKeyWords owner CURVE_PROGRAM_0 CURVE_PROGRAM_1 CURVE_PROGRAM_2 CURVE_PROGRAM_3
  let packed := packTag curveTag (← loadU8 data 35)
  let diff ← epochSeedDiff packed (data + 1) (← loadU16 data 33) owner (AccountView.keyPtr curve)
  SolanaM.require (diff == 0) errCurveSigner

/-- The config of a platform whose first release was activated. -/
@[noinline] def activeConfig (a : AccountView) (program : Ptr) : SolanaM Ptr := do
  let cfg ← configRecord a program
  SolanaM.require (!(← zeroKey (cfg + Cfg.head))) errConfig
  return cfg

/-! ### 8 ReserveCurve: [0 curve S, 1 payer S W, 2 config, 3 mintSlot W, 4 system, 5 last market
    record, overtaken funding curve or system]; data 44: offer @1, epoch @33, curveBump @35, fund @36. -/

@[noinline] def newSlot (arr data program : Ptr) : SolanaM Unit := do
  let s ← stackAlloc seedBlock
  let list ← stackAlloc 40
  let slot ← acc arr 3
  seedTag s slotTag
  part (s + 16) 1 (data + 1) 32
  findSeeds s 2 program errSlot
  SolanaM.require (← pubkeyEq (AccountView.keyPtr slot) (s + 128)) errSlot
  SolanaM.require ((← loadU16 data 33) == 0) errEpoch
  SolanaM.require (← zeroKey (← keyAt arr 5)) errLastMarketAccount
  let bump ← loadU8 s 160
  let seeds ← signerFor s 2 bump
  storeU64 list 0 (← acc arr 1)
  storeU64 list 8 slot
  storeU64 list 16 (← acc arr 4)
  storeU64 list 24 program
  storeU64 list 32 seeds
  create list (← loadU64 data 36) slotSize
  let d := AccountView.dataPtr slot
  storeU64 d 0 slotMagic
  storeU8 d Slot.bump bump
  pubkeyCopy (d + Slot.mint) (data + 1)

/-- The funding curve in the slot is bound to a release older than the head. An empty curve is
    bound to none: it follows the head by itself. -/
@[noinline] def overtakenCurve (arr cfg d : Ptr) : SolanaM Unit := do
  let funding ← acc arr 5
  SolanaM.require (← pubkeyEq (AccountView.keyPtr funding) (d + Slot.fundingCurve)) errSlotHeld
  let owner ← stackAlloc 32
  storeKeyWords owner CURVE_PROGRAM_0 CURVE_PROGRAM_1 CURVE_PROGRAM_2 CURVE_PROGRAM_3
  let c ← record funding owner curveSize curveMagic errSlotHeld
  let version ← loadU64 c Crv.boundVersion
  SolanaM.require (version != 0 && version < (← loadU64 cfg Cfg.headVersion)) errSlotHeld

/-- The last market was marked resolved or emptied, or its release is no longer the head. -/
@[noinline] def finishedMarket (arr program cfg d : Ptr) : SolanaM Unit := do
  let previous ← acc arr 5
  SolanaM.require (← pubkeyEq (AccountView.keyPtr previous) (d + Slot.lastInstance)) errLastMarketAccount
  let m ← record previous program marketSize marketMagic errLastMarketAccount
  let resolved := (← loadU8 m Mkt.resolved) == 1
  let superseded := (← loadU64 cfg Cfg.headVersion) > (← loadU64 d Slot.lastReleaseSeq)
  let emptied := (← loadU8 m Mkt.emptied) == 1
  SolanaM.require (resolved || superseded || emptied) errLastMarketLive

/-- A further epoch: the next one of a slot that is free or held by an overtaken curve. -/
@[noinline] def nextEpoch (arr data program cfg : Ptr) : SolanaM Unit := do
  let d ← slotOfMint (← acc arr 3) (data + 1) program
  if !(← zeroKey (d + Slot.fundingCurve)) then overtakenCurve arr cfg d
  let last ← loadU16 d Slot.lastEpoch
  SolanaM.require (last < 65535) errEpochOverflow
  SolanaM.require ((← loadU16 data 33) == last + 1) errEpoch
  if ← zeroKey (d + Slot.fundingCurve) then finishedMarket arr program cfg d

/-- Writes the canonical bump of the market record `["mkti", offer, epoch]` to `out`. -/
@[noinline] def marketBump (data program out : Ptr) : SolanaM Unit := do
  let s ← stackAlloc seedBlock
  seedTag s marketTag
  part (s + 16) 1 (data + 1) 32
  storeU16 s 168 (← loadU16 data 33)
  part (s + 16) 2 (s + 168) 2
  findSeeds s 3 program errSlot
  storeU8 out 0 (← loadU8 s 160)

@[noinline] def recordReservation (arr data program : Ptr) : SolanaM Unit := do
  let d := AccountView.dataPtr (← acc arr 3)
  pubkeyCopy (d + Slot.fundingCurve) (← keyAt arr 0)
  storeU16 d Slot.lastEpoch (← loadU16 data 33)
  marketBump data program (d + Slot.instanceBump)

@[noinline] def reserveCurve (arr data program : Ptr) : SolanaM Unit := do
  let cfg ← activeConfig (← acc arr 2) program
  curveSigner (← acc arr 0) data
  requireSystem (← acc arr 4)
  requirePayer (← acc arr 1)
  requireWritable (← acc arr 3)
  if (← absent (← acc arr 3)) then
    newSlot arr data program
  else
    nextEpoch arr data program cfg
  recordReservation arr data program

/-! ### 9 CommitGraduation: [0 curve S, 1 payer S W, 2 config, 3 release, 4 mintSlot W,
    5 instance W, 6 system]; data 220: offer @1, epoch @33, curveBump @35, headVersion @36,
    unitId @44, market @52, aux @84, pool @116, shareMint @148, evidence @180, fund @212. -/

/-- The signing curve holds the slot, or it is of an earlier epoch. Such a curve without a market was
    overtaken: it keeps its right to one, and the slot stays with the later epoch. -/
@[noinline] def reservedEpoch (arr data d : Ptr) : SolanaM Unit := do
  let epoch ← loadU16 data 33
  let last ← loadU16 d Slot.lastEpoch
  if ← pubkeyEq (d + Slot.fundingCurve) (← keyAt arr 0) then
    SolanaM.require (last == epoch) errReservedEpoch
  else
    SolanaM.require (epoch < last) errNotSlotHolder

/-- An activated release with the supplied sequence. The Curve signs only for the release its
    holders are bound to, which need not be the head any more. -/
@[noinline] def activatedRelease (arr data program : Ptr) : SolanaM Unit := do
  let r ← releaseRecord (← acc arr 3) program
  SolanaM.require ((← loadU8 r Rel.status) == statusActivated) errNotActivated
  SolanaM.require ((← loadU64 r Rel.sequence) == (← loadU64 data 36)) errNotActivated

@[noinline] def createMarket (arr data program : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let s ← stackAlloc seedBlock
  let list ← stackAlloc 40
  let market ← acc arr 5
  let epoch ← loadU16 data 33
  let diff ← epochSeedDiff (packTag marketTag bump) (data + 1) epoch program (AccountView.keyPtr market)
  SolanaM.require (diff == 0) errMarketAddress
  SolanaM.require (← absent market) errMarketExists
  seedTag s marketTag
  part (s + 16) 1 (data + 1) 32
  storeU16 s 168 epoch
  part (s + 16) 2 (s + 168) 2
  let seeds ← signerFor s 3 bump
  storeU64 list 0 (← acc arr 1)
  storeU64 list 8 market
  storeU64 list 16 (← acc arr 6)
  storeU64 list 24 program
  storeU64 list 32 seeds
  create list (← loadU64 data 212) marketSize
  let m := AccountView.dataPtr market
  storeU8 m Mkt.bump bump
  return m

@[noinline] def writeMarket (arr data m : Ptr) : SolanaM Unit := do
  storeU64 m 0 marketMagic
  storeU16 m Mkt.epoch (← loadU16 data 33)
  pubkeyCopy (m + Mkt.mint) (data + 1)
  pubkeyCopy (m + Mkt.release) (← keyAt arr 3)
  pubkeyCopy (m + Mkt.market) (data + 52)
  pubkeyCopy (m + Mkt.aux) (data + 84)
  pubkeyCopy (m + Mkt.pool) (data + 116)
  pubkeyCopy (m + Mkt.shareMint) (data + 148)
  pubkeyCopy (m + Mkt.evidence) (data + 180)
  pubkeyCopy (m + Mkt.curve) (← keyAt arr 0)
  storeU64 m Mkt.releaseSeq (← loadU64 data 36)
  storeU64 m Mkt.committedSlot (← currentSlot)
  storeU64 m Mkt.unitId (← loadU64 data 44)

/-- The market of the curve that holds the slot; the slot is free afterwards. -/
@[noinline] def commitHolder (arr data d program : Ptr) : SolanaM Unit := do
  writeMarket arr data (← createMarket arr data program (← loadU8 d Slot.instanceBump))
  clearKey (d + Slot.fundingCurve)
  pubkeyCopy (d + Slot.lastInstance) (← keyAt arr 5)
  storeU64 d Slot.lastReleaseSeq (← loadU64 data 36)

/-- The market of an overtaken curve. Only the counter of the slot changes with it. -/
@[noinline] def commitOvertaken (arr data program : Ptr) : SolanaM Unit := do
  let bump ← stackAlloc 8
  marketBump data program bump
  writeMarket arr data (← createMarket arr data program (← loadU8 bump 0))

@[noinline] def commitGraduation (arr data program : Ptr) : SolanaM Unit := do
  let _ ← activeConfig (← acc arr 2) program
  curveSigner (← acc arr 0) data
  requirePayer (← acc arr 1)
  requireWritable (← acc arr 4)
  requireWritable (← acc arr 5)
  requireSystem (← acc arr 6)
  let d ← slotOfMint (← acc arr 4) (data + 1) program
  reservedEpoch arr data d
  activatedRelease arr data program
  let committed ← loadU32 d Slot.committed
  SolanaM.require (committed != 0xffffffff) errCommittedOverflow
  if ← pubkeyEq (d + Slot.fundingCurve) (← keyAt arr 0) then commitHolder arr data d program else commitOvertaken arr data program
  storeU32 d Slot.committed (committed + 1)

/-! ### Market records in MarkResolved and MarkEmptied -/

@[noinline] def marketOfSlot (a : AccountView) (slot program : Ptr) : SolanaM Ptr := do
  let m ← record a program marketSize marketMagic errMarketRecord
  SolanaM.require (← pubkeyEq (m + Mkt.mint) (slot + Slot.mint)) errMarketRecord
  return m

/-- `release` is the activated release the record names and `verifier` is its Verifier. -/
@[noinline] def releaseOfMarket (m : Ptr) (release verifier : AccountView) (program : Ptr) : SolanaM Unit := do
  let r ← releaseRecord release program
  SolanaM.require (← pubkeyEq (AccountView.keyPtr release) (m + Mkt.release)) errReleaseBinding
  SolanaM.require ((← loadU8 r Rel.status) == statusActivated) errReleaseBinding
  SolanaM.require (← pubkeyEq (AccountView.keyPtr verifier) (r + Rel.verifier)) errReleaseBinding

@[noinline] def bound (a : AccountView) (key : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.keyPtr a) key) errMarketBinding

/-! ### 10 MarkResolved: [0 mintSlot W, 1 instance W, 2 verifier program, 3 release, 4 market,
    5 pool]; data 1. -/

/-- Verifier.AssertResolvedV1 (9.3): [release, market, pool]; data [3]. -/
@[noinline] def assertResolved (arr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc callBuffer
  readOnlyEntry (buf + 40) (buf + 184) (← acc arr 3)
  readOnlyEntry (buf + 56) (buf + 240) (← acc arr 4)
  readOnlyEntry (buf + 72) (buf + 296) (← acc arr 5)
  storeU8 buf 688 3
  callReadOnly buf (← acc arr 2) 3 1

@[noinline] def markResolved (arr program : Ptr) : SolanaM Unit := do
  let market ← acc arr 1
  requireWritable (← acc arr 0)
  requireWritable market
  let d ← slotRecord (← acc arr 0) program
  let m ← marketOfSlot market d program
  SolanaM.require ((← loadU8 m Mkt.resolved) == 0) errAlreadyResolved
  releaseOfMarket m (← acc arr 3) (← acc arr 2) program
  bound (← acc arr 4) (m + Mkt.market)
  bound (← acc arr 5) (m + Mkt.pool)
  assertResolved arr
  storeU8 m Mkt.resolved 1
  storeU64 m Mkt.resolvedSlot (← currentSlot)

/-! ### 13 MarkEmptied, sent by anyone: [0 mintSlot W, 1 instance W, 2 verifier program, 3 release,
    4 market, 5 pool, 6 share mint]; data 1. The flag is set once and never cleared. -/

/-- Verifier.AssertEmptiedV1: [release, market, pool, share mint]; data [4]. -/
@[noinline] def assertEmptied (arr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc callBuffer
  readOnlyEntry (buf + 40) (buf + 184) (← acc arr 3)
  readOnlyEntry (buf + 56) (buf + 240) (← acc arr 4)
  readOnlyEntry (buf + 72) (buf + 296) (← acc arr 5)
  readOnlyEntry (buf + 88) (buf + 352) (← acc arr 6)
  storeU8 buf 688 4
  callReadOnly buf (← acc arr 2) 4 1

@[noinline] def markEmptied (arr program : Ptr) : SolanaM Unit := do
  let market ← acc arr 1
  requireWritable (← acc arr 0)
  requireWritable market
  let d ← slotRecord (← acc arr 0) program
  let m ← marketOfSlot market d program
  SolanaM.require ((← loadU8 m Mkt.emptied) == 0) errAlreadyEmptied
  releaseOfMarket m (← acc arr 3) (← acc arr 2) program
  bound (← acc arr 4) (m + Mkt.market)
  bound (← acc arr 5) (m + Mkt.pool)
  bound (← acc arr 6) (m + Mkt.shareMint)
  assertEmptied arr
  storeU8 m Mkt.emptied 1

end PerpUpG0004.Register
