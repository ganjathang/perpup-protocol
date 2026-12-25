/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcodes 5 to 7: proposal, activation and cancellation of a release
  (INTERFACE.md sections 5.1, 6 and 14.2).
-/
import PerpUpG0004.Register.Governance

open LeanSVM LeanSVM.CPI

namespace PerpUpG0004.Register

/-! ### 5 ProposeRelease
    Accounts: [0 operator S, 1 payer S W, 2 config W, 3 release W, 4 system, 5 wrapper, 6 its
    ProgramData, 7 verifier, 8 PD, 9 feed program, 10 PD, 11 quote mint, 12 token program,
    13 vault, 14 preState, then a program and its ProgramData per component].
    Data 102: expectedHeadVersion @1, handoverIface @9, verifierIface @11, evidenceTimeOffset @13,
    evidenceSlotOffset @15, evidenceMinSize @17, componentCount @21, schemaId @22, policy @30,
    qualification @62, fund @94. -/

namespace Prop5
  abbrev headVersion   : UInt64 := 1
  abbrev interfaces    : UInt64 := 9
  abbrev verifierIface : UInt64 := 11
  abbrev timeOffset    : UInt64 := 13
  abbrev slotOffset    : UInt64 := 15
  abbrev minSize       : UInt64 := 17
  abbrev count         : UInt64 := 21
  abbrev schemaId      : UInt64 := 22
  abbrev policy        : UInt64 := 30
  abbrev qualification : UInt64 := 62
  abbrev fund          : UInt64 := 94
  abbrev length        : UInt64 := 102
end Prop5

/-! Proposal context: four words, then the executable digests of wrapper, verifier, feed program
    and up to four components (32 bytes each, contiguous). -/
namespace Ctx
  abbrev data    : UInt64 := 0
  abbrev program : UInt64 := 8
  abbrev config  : UInt64 := 16
  abbrev count   : UInt64 := 24
  abbrev digests : UInt64 := 32
  abbrev size    : UInt64 := 256
end Ctx

/-- Address of the two account entries (program, ProgramData) of component `i`. The compiler bounds
    stack accesses by literals, so helpers take this address instead of the list and an index. -/
@[inline] def componentPair (arr i : UInt64) : Ptr :=
  arr + (120 + 16 * i)

/-- Key of the account at position `i`. -/
@[inline] def keyAt (arr i : UInt64) : SolanaM Ptr := do
  return AccountView.keyPtr (← acc arr i)

@[noinline] def requireProgramDataAddress (prog pd : AccountView) : SolanaM Unit := do
  let s ← stackAlloc 88
  storeKeyWords s LOADER_V3_0 LOADER_V3_1 LOADER_V3_2 LOADER_V3_3
  storeU64 s 32 (AccountView.keyPtr prog)
  storeU64 s 40 32
  let rc ← sysTryFindProgramAddress (s + 32) 1 s (s + 48) (s + 80)
  SolanaM.require (rc == 0) errProgramData
  SolanaM.require (← pubkeyEq (AccountView.keyPtr pd) (s + 48)) errProgramData

/-- A loader-v3 program without upgrade authority; writes its executable digest to `out`. -/
@[noinline] def frozenProgram (prog pd : AccountView) (out : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isExecutable prog) errProgramAccount
  SolanaM.require (← loaderKey (AccountView.ownerPtr prog)) errProgramAccount
  SolanaM.require ((← AccountView.dataLen prog) == programAccountSize) errProgramData
  let p := AccountView.dataPtr prog
  SolanaM.require ((← loadU32 p 0) == 2) errProgramData
  SolanaM.require (← pubkeyEq (p + 4) (AccountView.keyPtr pd)) errProgramData
  requireProgramDataAddress prog pd
  SolanaM.require (← loaderKey (AccountView.ownerPtr pd)) errProgramData
  let len ← AccountView.dataLen pd
  SolanaM.require (len >= programDataHeader) errProgramData
  let q := AccountView.dataPtr pd
  SolanaM.require ((← loadU32 q 0) == 3) errProgramData
  SolanaM.require ((← loadU8 q 12) == 0) errUpgradeAuthority
  SolanaM.require (len > programDataHeader) errEmptyExecutable
  let vec ← stackAlloc 16
  part vec 0 (q + programDataHeader) (len - programDataHeader)
  let rc ← sysSha256 vec 1 out
  SolanaM.require (rc == 0) rc

@[noinline] def frozenComponent (pair ctx i : UInt64) (out : Ptr) : SolanaM Unit := do
  if i < (← loadU64 ctx Ctx.count) then
    frozenProgram (← acc pair 0) (← acc pair 1) out

@[noinline] def checkPrograms (arr ctx : Ptr) : SolanaM Unit := do
  let wrapper ← keyAt arr 5
  SolanaM.require (!(← pubkeyEq wrapper (← loadU64 ctx Ctx.program))) errWrapperIsPlatform
  SolanaM.require (!(← keyIs wrapper
    CURVE_PROGRAM_0 CURVE_PROGRAM_1 CURVE_PROGRAM_2 CURVE_PROGRAM_3)) errWrapperIsPlatform
  let out := ctx + Ctx.digests
  frozenProgram (← acc arr 5) (← acc arr 6) out
  frozenProgram (← acc arr 7) (← acc arr 8) (out + 32)
  frozenProgram (← acc arr 9) (← acc arr 10) (out + 64)
  frozenComponent (componentPair arr 0) ctx 0 (out + 96)
  frozenComponent (componentPair arr 1) ctx 1 (out + 128)
  frozenComponent (componentPair arr 2) ctx 2 (out + 160)
  frozenComponent (componentPair arr 3) ctx 3 (out + 192)

@[noinline] def checkEvidenceOffsets (data : Ptr) : SolanaM Unit := do
  let size := (← loadU32 data Prop5.minSize).toUInt64
  SolanaM.require ((← loadU16 data Prop5.timeOffset).toUInt64 + 8 <= size) errEvidenceOffsets
  SolanaM.require ((← loadU16 data Prop5.slotOffset).toUInt64 + 8 <= size) errEvidenceOffsets

/-- Vault: an initialised, unfrozen token account of the quote mint. Delegate and close authority
    are the Verifier's check (section 9.2). -/
@[noinline] def checkCollateral (arr : Ptr) : SolanaM Unit := do
  SolanaM.require (← quoteMintKey (← keyAt arr 11)) errQuoteMint
  SolanaM.require (← tokenProgramKey (← keyAt arr 12)) errTokenProgram
  let vault ← acc arr 13
  SolanaM.require (← tokenProgramKey (AccountView.ownerPtr vault)) errVault
  SolanaM.require ((← AccountView.dataLen vault) == tokenAccountSize) errVault
  let v := AccountView.dataPtr vault
  SolanaM.require (← quoteMintKey v) errVault
  SolanaM.require ((← loadU8 v 108) == 1) errVault

/-! A read-only call is built in one buffer: instruction at 0, metas at 40, infos at 184 (up to nine
    entries), data at 688. Helpers get the address of one entry, so every offset is a literal. -/

/-- Both flags are cleared with one word: from that the compiler knows that the call cannot write to
    any account. -/
@[noinline] def readOnlyEntry (entry info a : UInt64) : SolanaM Unit := do
  storeU64 entry 0 (AccountView.keyPtr a)
  storeU64 entry 8 0
  writeAccountInfo info a

abbrev callBuffer : UInt64 := 704

/-- `count` must be a literal at every use: the compiler bounds the buffer by it. -/
@[inline] def callReadOnly (buf verifier count dataLen : UInt64) : SolanaM Unit := do
  writeInstruction buf (AccountView.keyPtr verifier) (buf + 40) count (buf + 688) dataLen
  let rc ← sysInvokeSignedC buf (buf + 184) count 0 0
  SolanaM.require (rc == 0) rc

/-- Verifier.AssertReleaseV1 (9.2): [wrapper, feed program, quote mint, vault, preState,
    components]; data [1, verifierIface, schemaId, componentCount]. This writes everything but the
    components. -/
@[inline] def releaseCall (arr ctx buf : Ptr) : SolanaM Unit := do
  let data ← loadU64 ctx Ctx.data
  readOnlyEntry (buf + 40) (buf + 184) (← acc arr 5)
  readOnlyEntry (buf + 56) (buf + 240) (← acc arr 9)
  readOnlyEntry (buf + 72) (buf + 296) (← acc arr 11)
  readOnlyEntry (buf + 88) (buf + 352) (← acc arr 13)
  readOnlyEntry (buf + 104) (buf + 408) (← acc arr 14)
  storeU8 buf 688 1
  storeU16 buf 689 (← loadU16 data Prop5.verifierIface)
  storeU64 buf 691 (← loadU64 data Prop5.schemaId)
  storeU8 buf 699 (← loadU8 data Prop5.count)

/-! One outlined call per component count: the compiler certifies a call only when every entry is
    written unconditionally and the number of accounts is a literal. -/

@[noinline] def assertRelease0 (arr ctx : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc callBuffer
  releaseCall arr ctx buf
  callReadOnly buf (← acc arr 7) 5 12

@[noinline] def assertRelease1 (arr ctx : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc callBuffer
  releaseCall arr ctx buf
  readOnlyEntry (buf + 120) (buf + 464) (← acc arr 15)
  callReadOnly buf (← acc arr 7) 6 12

@[noinline] def assertRelease2 (arr ctx : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc callBuffer
  releaseCall arr ctx buf
  readOnlyEntry (buf + 120) (buf + 464) (← acc arr 15)
  readOnlyEntry (buf + 136) (buf + 520) (← acc arr 17)
  callReadOnly buf (← acc arr 7) 7 12

@[noinline] def assertRelease3 (arr ctx : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc callBuffer
  releaseCall arr ctx buf
  readOnlyEntry (buf + 120) (buf + 464) (← acc arr 15)
  readOnlyEntry (buf + 136) (buf + 520) (← acc arr 17)
  readOnlyEntry (buf + 152) (buf + 576) (← acc arr 19)
  callReadOnly buf (← acc arr 7) 8 12

@[noinline] def assertRelease4 (arr ctx : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc callBuffer
  releaseCall arr ctx buf
  readOnlyEntry (buf + 120) (buf + 464) (← acc arr 15)
  readOnlyEntry (buf + 136) (buf + 520) (← acc arr 17)
  readOnlyEntry (buf + 152) (buf + 576) (← acc arr 19)
  readOnlyEntry (buf + 168) (buf + 632) (← acc arr 21)
  callReadOnly buf (← acc arr 7) 9 12

@[noinline] def assertRelease (arr ctx : Ptr) : SolanaM Unit := do
  let count ← loadU64 ctx Ctx.count
  if count == 0 then assertRelease0 arr ctx
  else if count == 1 then assertRelease1 arr ctx
  else if count == 2 then assertRelease2 arr ctx
  else if count == 3 then assertRelease3 arr ctx
  else assertRelease4 arr ctx

/-- One hash part: the key of component `i`, or nothing. -/
@[noinline] def componentPart (pair ctx entry i : UInt64) : SolanaM Unit := do
  if i < (← loadU64 ctx Ctx.count) then
    part entry 0 (← keyAt pair 0) 32
  else
    part entry 0 (← loadU64 ctx Ctx.program) 0

/-- Four hash parts at `entries`. -/
@[noinline] def componentParts (arr ctx entries : UInt64) : SolanaM Unit := do
  componentPart (componentPair arr 0) ctx entries 0
  componentPart (componentPair arr 1) ctx (entries + 16) 1
  componentPart (componentPair arr 2) ctx (entries + 32) 2
  componentPart (componentPair arr 3) ctx (entries + 48) 3

/-- Wrapper.Identity: no accounts, data [1, commitment], the commitment of section 11.1. -/
@[noinline] def assertWrapperIdentity (arr ctx : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 320
  let vec := buf + 128
  let data ← loadU64 ctx Ctx.data
  storeU64 buf 0 wrapperDomain
  storeKeyWords (buf + 8) CURVE_PROGRAM_0 CURVE_PROGRAM_1 CURVE_PROGRAM_2 CURVE_PROGRAM_3
  part vec 0 buf 40
  part vec 1 (← keyAt arr 7) 32
  part vec 2 (← keyAt arr 9) 32
  part vec 3 (← keyAt arr 11) 32
  part vec 4 (← keyAt arr 13) 32
  part vec 5 (← keyAt arr 14) 32
  part vec 6 (data + Prop5.count) 1
  componentParts arr ctx (vec + 112)
  part vec 11 (data + Prop5.policy) 32
  let hrc ← sysSha256 vec 12 (buf + 48)
  SolanaM.require (hrc == 0) hrc
  storeU8 buf 47 1
  writeInstruction (buf + 80) (← keyAt arr 5) buf 0 (buf + 47) 33
  let rc ← sysInvokeSignedC (buf + 80) buf 0 0 0
  SolanaM.require (rc == 0) rc

/-- The manifest of section 5.1. The digests are contiguous and form the last part; its length is
    a literal per count because the compiler bounds the context by it. -/
@[noinline] def manifest (arr ctx out : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 320
  let vec := buf + 16
  let data ← loadU64 ctx Ctx.data
  let cfg ← loadU64 ctx Ctx.config
  storeU64 buf 0 manifestDomain
  part vec 0 buf 8
  part vec 1 (cfg + Cfg.nextSequence) 8
  part vec 2 (data + Prop5.interfaces) 8
  part vec 3 (data + Prop5.minSize) 5
  part vec 4 (cfg + Cfg.head) 32
  part vec 5 (← keyAt arr 5) 32
  part vec 6 (← keyAt arr 7) 32
  part vec 7 (← keyAt arr 9) 32
  part vec 8 (← keyAt arr 11) 32
  part vec 9 (← keyAt arr 12) 32
  part vec 10 (← keyAt arr 13) 32
  part vec 11 (← keyAt arr 14) 32
  componentParts arr ctx (vec + 192)
  part vec 16 (data + Prop5.policy) 64
  part vec 17 (data + Prop5.schemaId) 8
  let digests := ctx + Ctx.digests
  let count ← loadU64 ctx Ctx.count
  if count == 0 then part vec 18 digests 96
  else if count == 1 then part vec 18 digests 128
  else if count == 2 then part vec 18 digests 160
  else if count == 3 then part vec 18 digests 192
  else part vec 18 digests 224
  let rc ← sysSha256 vec 19 out
  SolanaM.require (rc == 0) rc

/-- Creates the record at the canonical address of `nextSequence` and returns its data. -/
@[noinline] def createRelease (arr ctx : Ptr) : SolanaM Ptr := do
  let s ← stackAlloc seedBlock
  let list ← stackAlloc 40
  let program ← loadU64 ctx Ctx.program
  let sequence ← loadU64 (← loadU64 ctx Ctx.config) Cfg.nextSequence
  let release ← acc arr 3
  seedTag s releaseTag
  storeU64 s 168 sequence
  part (s + 16) 1 (s + 168) 8
  findSeeds s 2 program errReleaseAddress
  SolanaM.require (← pubkeyEq (AccountView.keyPtr release) (s + 128)) errReleaseAddress
  SolanaM.require (← absent release) errReleaseAddress
  SolanaM.require (sequence != 0xffffffffffffffff) errSequenceOverflow
  let bump ← loadU8 s 160
  let seeds ← signerFor s 2 bump
  storeU64 list 0 (← acc arr 1)
  storeU64 list 8 release
  storeU64 list 16 (← acc arr 4)
  storeU64 list 24 program
  storeU64 list 32 seeds
  create list (← loadU64 (← loadU64 ctx Ctx.data) Prop5.fund) releaseSize
  let r := AccountView.dataPtr release
  storeU64 r Rel.sequence sequence
  storeU8 r Rel.bump bump
  return r

@[noinline] def copyComponent (pair ctx r i : UInt64) : SolanaM Unit := do
  if i < (← loadU64 ctx Ctx.count) then
    pubkeyCopy (r + Rel.components + 32 * i) (← keyAt pair 0)

@[noinline] def copyReleaseKeys (arr ctx r : Ptr) : SolanaM Unit := do
  pubkeyCopy (r + Rel.wrapper) (← keyAt arr 5)
  pubkeyCopy (r + Rel.verifier) (← keyAt arr 7)
  pubkeyCopy (r + Rel.feedProgram) (← keyAt arr 9)
  pubkeyCopy (r + Rel.quoteMint) (← keyAt arr 11)
  pubkeyCopy (r + Rel.tokenProgram) (← keyAt arr 12)
  pubkeyCopy (r + Rel.vault) (← keyAt arr 13)
  pubkeyCopy (r + Rel.preState) (← keyAt arr 14)
  copyComponent (componentPair arr 0) ctx r 0
  copyComponent (componentPair arr 1) ctx r 1
  copyComponent (componentPair arr 2) ctx r 2
  copyComponent (componentPair arr 3) ctx r 3

@[noinline] def writeRelease (arr ctx r : Ptr) (now eligible : UInt64) : SolanaM Unit := do
  let data ← loadU64 ctx Ctx.data
  let cfg ← loadU64 ctx Ctx.config
  storeU64 r 0 releaseMagic
  storeU64 r Rel.handoverIface (← loadU64 data Prop5.interfaces)
  storeU8 r Rel.status statusPending
  storeU8 r Rel.componentCount (← loadU8 data Prop5.count)
  storeU32 r Rel.evidenceMinSize (← loadU32 data Prop5.minSize)
  pubkeyCopy (r + Rel.predecessor) (cfg + Cfg.head)
  copyReleaseKeys arr ctx r
  pubkeyCopy (r + Rel.policy) (data + Prop5.policy)
  pubkeyCopy (r + Rel.qualification) (data + Prop5.qualification)
  storeU64 r Rel.schemaId (← loadU64 data Prop5.schemaId)
  storeU64 r Rel.proposedAt (now ^^^ signBit)
  storeU64 r Rel.eligibleAt (eligible ^^^ signBit)
  manifest arr ctx (r + Rel.manifest)

@[noinline] def proposeRelease (arr data program : Ptr) (count : UInt64) : SolanaM Unit := do
  let ctx ← stackAlloc Ctx.size
  let operator ← acc arr 0
  requirePayer (← acc arr 1)
  requireWritable (← acc arr 2)
  requireWritable (← acc arr 3)
  requireSystem (← acc arr 4)
  let cfg ← operatorConfig operator (← acc arr 2) program
  storeU64 ctx Ctx.data data
  storeU64 ctx Ctx.program program
  storeU64 ctx Ctx.config cfg
  storeU64 ctx Ctx.count count
  SolanaM.require ((← loadU64 data Prop5.headVersion) == (← loadU64 cfg Cfg.headVersion)) errHeadDiffers
  SolanaM.require (← zeroKey (cfg + Cfg.pendingRelease)) errReleasePending
  SolanaM.require ((← loadU16 data Prop5.interfaces) == IFACE_V1) errHandoverIface
  SolanaM.require ((← loadU16 data Prop5.verifierIface) == IFACE_V1) errVerifierIface
  checkPrograms arr ctx
  checkEvidenceOffsets data
  checkCollateral arr
  let now ← nowOrdered
  let eligible ← addTime now (← loadU64 cfg Cfg.noticeSeconds)
  assertRelease arr ctx
  assertWrapperIdentity arr ctx
  let r ← createRelease arr ctx
  writeRelease arr ctx r now eligible
  pubkeyCopy (cfg + Cfg.pendingRelease) (← keyAt arr 3)
  storeU64 cfg Cfg.nextSequence ((← loadU64 cfg Cfg.nextSequence) + 1)

/-! ### 6 ActivateRelease, 7 CancelRelease: [0 operator S, 1 config W, 2 release W]; data 1. -/

@[noinline] def activateRelease (arr program : Ptr) : SolanaM Unit := do
  let release ← acc arr 2
  requireWritable (← acc arr 1)
  let d ← operatorConfig (← acc arr 0) (← acc arr 1) program
  let r ← pendingRelease release d program
  let eligible ← loadU64 r Rel.eligibleAt
  SolanaM.require ((← nowOrdered) >= (eligible ^^^ signBit)) errNoticeRunning
  SolanaM.require (← pubkeyEq (r + Rel.predecessor) (d + Cfg.head)) errHeadDiffers
  storeU8 r Rel.status statusActivated
  storeU64 r Rel.activatedSlot (← currentSlot)
  pubkeyCopy (d + Cfg.head) (AccountView.keyPtr release)
  storeU64 d Cfg.headVersion (← loadU64 r Rel.sequence)
  clearKey (d + Cfg.pendingRelease)

@[noinline] def cancelRelease (arr program : Ptr) : SolanaM Unit := do
  requireWritable (← acc arr 1)
  let d ← operatorConfig (← acc arr 0) (← acc arr 1) program
  cancelPending (← acc arr 2) d program

end PerpUpG0004.Register
