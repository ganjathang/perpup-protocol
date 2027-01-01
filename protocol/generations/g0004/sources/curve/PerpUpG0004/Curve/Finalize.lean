/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcode 31, FinalizeHandoverV1 (INTERFACE.md sections 7.9 and 9.1).
-/
import PerpUpG0004.Curve.Handover

open LeanSVM LeanSVM.CPI

namespace PerpUpG0004.Curve

/-! [0 curve W, 1 config, 2 release, 3 evidence, 4 shareMint, 5 escrow, 6 vault, 7 reserveReceiver,
    8 instructions sysvar, 9 verifier program, 10 Register program, 11 mintSlot W, 12 instance W,
    13 payer S W, 14 system, 15 pool, 16 preState, 17.. release tail];
    data 18 + tailLen: instanceFund @1, unitId @9, tailLen @17, tail bytes @18.

    `arr` holds up to 33 accounts and, from byte 264, the accounts whose infos are passed on. Tail
    accounts may repeat others. For a repeated one the second list names account 0: the runtime
    finds infos by key, all prefix accounts are passed as infos, and the compiler can follow an
    entry only if it does not depend on input. -/

abbrev finalizeAccountsMax : UInt64 := 17 + MAX_TAIL
abbrev finalizeList : UInt64 := 776

/-- The index never exceeds 32; the mask gives the compiler a bound, which sets the list's size. -/
@[noinline] def collectTail (cur arr : Ptr) (i count : UInt64) : SolanaM Unit := do
  if h : i < count then
    let next ← AccountView.nextCursor cur
    let marker ← rawLoadU8 next
    let position := 8 * (i &&& 63)
    if marker == ABI.nonDupMarker then
      storeU64 arr position next
      storeU64 arr (264 + position) next
    else
      storeU64 arr position (← loadU64 arr (8 * (marker.toUInt64 &&& 63)))
      storeU64 arr (264 + position) (← acc arr 0)
    collectTail next arr (i + 1) count
  else return ()
termination_by (count - i).toNat
decreasing_by exact loop_step h

@[noinline] def finalizeAccounts (arr : Ptr) : SolanaM Unit := do
  requireWritable (← acc arr 0)
  requireWritable (← acc arr 11)
  requireWritable (← acc arr 12)
  requireSigner (← acc arr 13)
  requireWritable (← acc arr 13)
  requireSystem (← acc arr 14)

/-- The bound release, which is also that of the handover. -/
@[noinline] def handoverRelease (arr c : Ptr) : SolanaM Ptr := do
  let release ← acc arr 2
  requireKey release (c + Crv.release) errReleaseChanged
  let _ ← configRecord (← acc arr 1) errConfig
  releaseRecord release

@[noinline] def finalizeShares (arr c : Ptr) : SolanaM Unit := do
  let mint ← acc arr 4
  SolanaM.require ((← supply mint) == (← loadU64 c Crv.supply)) errFinalSupply
  requireMintAuthority mint (← acc arr 15) errFinalAuthority
  SolanaM.require ((← loadU32 (AccountView.dataPtr mint) Mint.freezeTag) == 0) errFreezeAuthority

@[noinline] def finalizeMoney (arr c : Ptr) : SolanaM Unit := do
  SolanaM.require ((← balance (← acc arr 5)) == (← loadU64 c Crv.escrowAfter)) errFinalEscrow
  let moved ← add (← loadU64 c Crv.capitalPaid) (← loadU64 c Crv.bufferPaid)
  let expected ← add (← loadU64 c Crv.vaultBefore) moved
  SolanaM.require ((← balance (← acc arr 6)) == expected) errVaultGrowth
  SolanaM.require ((← AccountView.lamports (← acc arr 7)) == 0) errReceiverOpen

/-- An account of `size` bytes that `owner` holds and that starts with `magic`. -/
@[noinline] def requireCoreAccount (a : AccountView) (owner : Ptr) (size : UInt64) (magic : UInt32) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr a) owner) errFinalMarket
  SolanaM.require ((← AccountView.dataLen a) == size) errFinalMarket
  SolanaM.require ((← loadU32 (AccountView.dataPtr a) 0) == magic) errFinalMarket

/-- What the Register record takes from the finalisation: the market and the portfolio are accounts of the program that
    holds the release's DEX, and the unit is the one the price record names. -/
@[noinline] def finalizeCopied (arr data : Ptr) : SolanaM Unit := do
  let core := AccountView.ownerPtr (← acc arr 16)
  requireCoreAccount (← acc arr 17) core coreMarketSize coreMarketMagic
  requireCoreAccount (← acc arr 18) core corePortfolioSize corePortfolioMagic
  let price ← acc arr 3
  SolanaM.require ((← AccountView.dataLen price) == sourceSize) errEvidence
  SolanaM.require ((← loadU64 data 9) == (← loadU8 (AccountView.dataPtr price) sourceUnit).toUInt64) errEvidence

@[noinline] def finalizeChecks (arr c program : Ptr) : SolanaM Unit := do
  SolanaM.require ((← loadU8 c Crv.phase) == phaseHandover) errNotHandover
  requireTopLevelLast (← acc arr 8) program
  let r ← handoverRelease arr c
  requireKey (← acc arr 15) (c + Crv.pool) errPoolDiffers
  requireKey (← acc arr 7) (c + Crv.reserveReceiver) errReceiverDiffers
  requireKey (← acc arr 6) (r + Rel.vault) errVault
  requireKey (← acc arr 16) (r + Rel.preState) errPreState
  requireKey (← acc arr 4) (c + Crv.shareMint) errCurveToken
  requireKey (← acc arr 5) (c + Crv.escrow) errCurveToken
  let hash ← stackAlloc 32
  evidenceCommitment (← acc arr 3) hash
  SolanaM.require (← pubkeyEq hash (c + Crv.evidence)) errEvidenceChanged
  finalizeShares arr c
  requireVault (← acc arr 6)
  finalizeMoney arr c
  requireKey (← acc arr 9) (r + Rel.verifier) errVerifierProgram
  SolanaM.require (← registerKey (← keyAt arr 10)) errRegisterProgram

/-! ### Verifier.AssertGraduationV1: [release, evidence, pool, preState, vault, tail].
    One buffer: instruction @0, metas @40 (21 entries), infos @376 (33 entries), data @2224. -/

abbrev graduationBuffer : UInt64 := 2752

@[noinline] def readOnlyMeta (entry a : UInt64) : SolanaM Unit := do
  storeU64 entry 0 (AccountView.keyPtr a)
  storeU64 entry 8 0

/-- Meta of the tail account at `slot`, and its info from the second list. -/
@[noinline] def tailEntry (slot entry info : UInt64) : SolanaM Unit := do
  readOnlyMeta entry (← acc slot 0)
  writeAccountInfo info (← loadU64 slot 264)

@[noinline] def prefixInfos (arr buf : Ptr) : SolanaM Unit := do
  writeAccountInfo (buf + 376) (← acc arr 0)
  writeAccountInfo (buf + 432) (← acc arr 1)
  writeAccountInfo (buf + 488) (← acc arr 2)
  writeAccountInfo (buf + 544) (← acc arr 3)
  writeAccountInfo (buf + 600) (← acc arr 4)
  writeAccountInfo (buf + 656) (← acc arr 5)
  writeAccountInfo (buf + 712) (← acc arr 6)
  writeAccountInfo (buf + 768) (← acc arr 7)
  writeAccountInfo (buf + 824) (← acc arr 8)
  writeAccountInfo (buf + 880) (← acc arr 9)
  writeAccountInfo (buf + 936) (← acc arr 10)
  writeAccountInfo (buf + 992) (← acc arr 11)
  writeAccountInfo (buf + 1048) (← acc arr 12)
  writeAccountInfo (buf + 1104) (← acc arr 13)
  writeAccountInfo (buf + 1160) (← acc arr 14)
  writeAccountInfo (buf + 1216) (← acc arr 15)
  writeAccountInfo (buf + 1272) (← acc arr 16)

/-- Copies `n` (at most 255) bytes; the mask gives the compiler a bound. The certified set of the
    pin has no `sol_memcpy_`. -/
@[noinline] def copyBytes (dst src i n : UInt64) : SolanaM Unit := do
  if h : i < n then
    storeU8 dst (i &&& 255) (← loadU8 src i)
    copyBytes dst src (i + 1) n
  else return ()
termination_by (n - i).toNat
decreasing_by exact loop_step h

@[noinline] def graduationData (arr data out : Ptr) : SolanaM Unit := do
  let c := AccountView.dataPtr (← acc arr 0)
  storeU8 out 0 0
  storeU64 out 1 (← loadU64 c Crv.capitalPaid)
  storeU64 out 9 (← loadU64 c Crv.bufferPaid)
  storeU64 out 17 (← loadU64 c Crv.supply)
  pubkeyCopy (out + 25) (c + Crv.mint)
  pubkeyCopy (out + 57) (← keyAt arr 0)
  pubkeyCopy (out + 89) (c + Crv.shareMint)
  storeU16 out 121 (← loadU16 c Crv.epoch)
  storeU16 out 123 (← loadU16 c Crv.tradingFeeBps)
  pubkeyCopy (out + 125) (c + Crv.reserveReceiver)
  pubkeyCopy (out + 157) (c + Crv.bufferReceiver)
  pubkeyCopy (out + 189) (c + Crv.preState)
  storeU64 out 221 (← loadU64 data 9)
  storeU8 out 229 (← loadU8 data 17)
  storeU64 out 230 (← loadU64 c Crv.target)
  storeU8 out 238 (← loadU8 c Crv.leverage)
  pubkeyCopy (out + 239) (c + Crv.priceKey)
  copyBytes (out + 271) (data + 18) 0 (← loadU8 data 17).toUInt64

@[inline] def graduationCall (arr data buf : Ptr) : SolanaM Unit := do
  prefixInfos arr buf
  graduationData arr data (buf + 2224)
  readOnlyMeta (buf + 40) (← acc arr 2)
  readOnlyMeta (buf + 56) (← acc arr 3)
  readOnlyMeta (buf + 72) (← acc arr 15)
  readOnlyMeta (buf + 88) (← acc arr 16)
  readOnlyMeta (buf + 104) (← acc arr 6)

/-- `infos` and `metas` must be literals at every use: the compiler bounds the buffer by them. -/
@[inline] def callVerifier (arr data buf infos metas : UInt64) : SolanaM Unit := do
  writeInstruction buf (← keyAt arr 9) (buf + 40) metas (buf + 2224) (271 + (← loadU8 data 17).toUInt64)
  let rc ← sysInvokeSignedC buf (buf + 376) infos 0 0
  SolanaM.require (rc == 0) rc

/-! One path per tail length: the compiler certifies a call only when every entry is written
    unconditionally and the number of accounts is a literal. -/

@[inline] def tail2 (arr buf : UInt64) : SolanaM Unit := do
  tailEntry (arr + 136) (buf + 120) (buf + 1328)
  tailEntry (arr + 144) (buf + 136) (buf + 1384)

@[inline] def tail3 (arr buf : UInt64) : SolanaM Unit := do
  tail2 arr buf
  tailEntry (arr + 152) (buf + 152) (buf + 1440)

@[inline] def tail4 (arr buf : UInt64) : SolanaM Unit := do
  tail3 arr buf
  tailEntry (arr + 160) (buf + 168) (buf + 1496)

@[inline] def tail5 (arr buf : UInt64) : SolanaM Unit := do
  tail4 arr buf
  tailEntry (arr + 168) (buf + 184) (buf + 1552)

@[inline] def tail6 (arr buf : UInt64) : SolanaM Unit := do
  tail5 arr buf
  tailEntry (arr + 176) (buf + 200) (buf + 1608)

@[inline] def tail7 (arr buf : UInt64) : SolanaM Unit := do
  tail6 arr buf
  tailEntry (arr + 184) (buf + 216) (buf + 1664)

@[inline] def tail8 (arr buf : UInt64) : SolanaM Unit := do
  tail7 arr buf
  tailEntry (arr + 192) (buf + 232) (buf + 1720)

@[inline] def tail9 (arr buf : UInt64) : SolanaM Unit := do
  tail8 arr buf
  tailEntry (arr + 200) (buf + 248) (buf + 1776)

@[inline] def tail10 (arr buf : UInt64) : SolanaM Unit := do
  tail9 arr buf
  tailEntry (arr + 208) (buf + 264) (buf + 1832)

@[inline] def tail11 (arr buf : UInt64) : SolanaM Unit := do
  tail10 arr buf
  tailEntry (arr + 216) (buf + 280) (buf + 1888)

@[inline] def tail12 (arr buf : UInt64) : SolanaM Unit := do
  tail11 arr buf
  tailEntry (arr + 224) (buf + 296) (buf + 1944)

@[inline] def tail13 (arr buf : UInt64) : SolanaM Unit := do
  tail12 arr buf
  tailEntry (arr + 232) (buf + 312) (buf + 2000)

@[inline] def tail14 (arr buf : UInt64) : SolanaM Unit := do
  tail13 arr buf
  tailEntry (arr + 240) (buf + 328) (buf + 2056)

@[inline] def tail15 (arr buf : UInt64) : SolanaM Unit := do
  tail14 arr buf
  tailEntry (arr + 248) (buf + 344) (buf + 2112)

@[inline] def tail16 (arr buf : UInt64) : SolanaM Unit := do
  tail15 arr buf
  tailEntry (arr + 256) (buf + 360) (buf + 2168)

@[noinline] def assertGraduation2 (arr data : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc graduationBuffer
  graduationCall arr data buf
  tail2 arr buf
  callVerifier arr data buf 19 7

@[noinline] def assertGraduation3 (arr data : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc graduationBuffer
  graduationCall arr data buf
  tail3 arr buf
  callVerifier arr data buf 20 8

@[noinline] def assertGraduation4 (arr data : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc graduationBuffer
  graduationCall arr data buf
  tail4 arr buf
  callVerifier arr data buf 21 9

@[noinline] def assertGraduation5 (arr data : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc graduationBuffer
  graduationCall arr data buf
  tail5 arr buf
  callVerifier arr data buf 22 10

@[noinline] def assertGraduation6 (arr data : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc graduationBuffer
  graduationCall arr data buf
  tail6 arr buf
  callVerifier arr data buf 23 11

@[noinline] def assertGraduation7 (arr data : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc graduationBuffer
  graduationCall arr data buf
  tail7 arr buf
  callVerifier arr data buf 24 12

@[noinline] def assertGraduation8 (arr data : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc graduationBuffer
  graduationCall arr data buf
  tail8 arr buf
  callVerifier arr data buf 25 13

@[noinline] def assertGraduation9 (arr data : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc graduationBuffer
  graduationCall arr data buf
  tail9 arr buf
  callVerifier arr data buf 26 14

@[noinline] def assertGraduation10 (arr data : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc graduationBuffer
  graduationCall arr data buf
  tail10 arr buf
  callVerifier arr data buf 27 15

@[noinline] def assertGraduation11 (arr data : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc graduationBuffer
  graduationCall arr data buf
  tail11 arr buf
  callVerifier arr data buf 28 16

@[noinline] def assertGraduation12 (arr data : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc graduationBuffer
  graduationCall arr data buf
  tail12 arr buf
  callVerifier arr data buf 29 17

@[noinline] def assertGraduation13 (arr data : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc graduationBuffer
  graduationCall arr data buf
  tail13 arr buf
  callVerifier arr data buf 30 18

@[noinline] def assertGraduation14 (arr data : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc graduationBuffer
  graduationCall arr data buf
  tail14 arr buf
  callVerifier arr data buf 31 19

@[noinline] def assertGraduation15 (arr data : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc graduationBuffer
  graduationCall arr data buf
  tail15 arr buf
  callVerifier arr data buf 32 20

@[noinline] def assertGraduation16 (arr data : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc graduationBuffer
  graduationCall arr data buf
  tail16 arr buf
  callVerifier arr data buf 33 21

@[noinline] def assertGraduation (arr data count : UInt64) : SolanaM Unit := do
  if count == 19 then assertGraduation2 arr data
  else if count == 20 then assertGraduation3 arr data
  else if count == 21 then assertGraduation4 arr data
  else if count == 22 then assertGraduation5 arr data
  else if count == 23 then assertGraduation6 arr data
  else if count == 24 then assertGraduation7 arr data
  else if count == 25 then assertGraduation8 arr data
  else if count == 26 then assertGraduation9 arr data
  else if count == 27 then assertGraduation10 arr data
  else if count == 28 then assertGraduation11 arr data
  else if count == 29 then assertGraduation12 arr data
  else if count == 30 then assertGraduation13 arr data
  else if count == 31 then assertGraduation14 arr data
  else if count == 32 then assertGraduation15 arr data
  else assertGraduation16 arr data

/-! ### Register.CommitGraduation: [curve S, payer S W, config, release, mintSlot W, instance W,
    system]. One buffer: instruction @0, metas @40, infos @152, data @544, seeds @768. -/

@[noinline] def commitData (arr data out : Ptr) : SolanaM Unit := do
  let c := AccountView.dataPtr (← acc arr 0)
  storeU8 out 0 9
  pubkeyCopy (out + 1) (c + Crv.offer)
  storeU16 out 33 (← loadU16 c Crv.epoch)
  storeU8 out 35 (← loadU8 c Crv.bump)
  storeU64 out 36 (← loadU64 c Crv.headVersion)
  storeU64 out 44 (← loadU64 data 9)
  pubkeyCopy (out + 52) (← keyAt arr 17)
  pubkeyCopy (out + 84) (← keyAt arr 18)
  pubkeyCopy (out + 116) (c + Crv.pool)
  pubkeyCopy (out + 148) (c + Crv.shareMint)
  pubkeyCopy (out + 180) (← keyAt arr 3)
  storeU64 out 212 (← loadU64 data 1)

@[noinline] def commitGraduation (arr data : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 952
  let curve ← acc arr 0
  let payer ← acc arr 13
  let config ← acc arr 1
  let release ← acc arr 2
  let slot ← acc arr 11
  let instanceAccount ← acc arr 12
  let system ← acc arr 14
  writeMeta (buf + 40) curve 0 1
  writeAccountInfo (buf + 152) curve
  writeMeta (buf + 56) payer 1 1
  writeAccountInfo (buf + 208) payer
  writeMeta (buf + 72) config 0 0
  writeAccountInfo (buf + 264) config
  writeMeta (buf + 88) release 0 0
  writeAccountInfo (buf + 320) release
  writeMeta (buf + 104) slot 1 0
  writeAccountInfo (buf + 376) slot
  writeMeta (buf + 120) instanceAccount 1 0
  writeAccountInfo (buf + 432) instanceAccount
  writeMeta (buf + 136) system 0 0
  writeAccountInfo (buf + 488) system
  commitData arr data (buf + 544)
  writeInstruction buf (← keyAt arr 10) (buf + 40) 7 (buf + 544) 220
  let seeds ← curveSigner (buf + 768) (AccountView.dataPtr curve)
  let rc ← sysInvokeSignedC buf (buf + 152) 7 seeds 1
  SolanaM.require (rc == 0) rc

@[noinline] def finalize (arr data program count : UInt64) : SolanaM Unit := do
  finalizeAccounts arr
  let c ← curveRecord (← acc arr 0) program
  finalizeChecks arr c program
  finalizeCopied arr data
  assertGraduation arr data count
  commitGraduation arr data
  storeU8 c Crv.phase phaseGraduated
  storeU64 c Crv.graduatedAt (← currentTime)
  pubkeyCopy (c + Crv.market) (← keyAt arr 17)
  storeU64 c Crv.reserve 0

end PerpUpG0004.Curve
