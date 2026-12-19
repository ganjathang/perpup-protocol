-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
/-
  Minimal reproduction and fix of the first-run Launch compile failure under lean-svm's frame-safety check.

  `Rejected.vaultControl` is the released Launch helper reduced to its CPI shape: one `@[noinline]` helper,
  one `stackAlloc` buffer, but the signer seeds (and the instruction data) sit at an offset chosen by the
  `phase` argument. The compiler sees the seeds pointer as `buffer + [544, 616]` and refuses the
  `sol_invoke_signed_c` descriptor ("signer seeds at an offset the compiler cannot pin down").

  `Accepted.vaultControl` is the upstream pattern (`PercolatorVault.cpiInitPvPortfolio`,
  `cpiVaultTransfer7` + `writePvPdaSeeds` at percolator-lean f8be70ef): every descriptor part lives in the
  helper's own single `stackAlloc` buffer at a constant offset, each account meta and info is written at a
  constant offset, each phase is one straight branch ending in a CPI with a constant account count, and
  caller-provided instruction data is copied into that buffer instead of being referenced through a
  phase-dependent pointer. Fixing only the seed offset is not enough: with the released loop over a
  phase-dependent count, the second check (TraceSpillSafe) then refuses the CPI because it cannot prove
  every account info it may write through was written ("unsafe syscall sol_invoke_signed_c ... 16 bytes").

  Program and account semantics are illustrative only; check.sh compiles both entrypoints.
-/
import LeanSVM

open LeanSVM LeanSVM.CPI

namespace PerpUpScaffold.SignerSeeds

private def authorityTag : UInt32 := 0x6c6e6368

/-- `["lnch"(4), launch key(32), bump(1)]` as a one-signer `SolSignerSeedsC` list at `buffer`.
    Occupies `buffer[0, 72)`: tag and bump `[0, 8)`, three seed slices `[8, 56)`, the signer entry `[56, 72)`. -/
private def writeAuthoritySeeds (buffer : Ptr) (launch : AccountView) (signerBump : UInt8) : SolanaM Ptr := do
  let seeds := buffer + 8
  let list := buffer + 56
  storeU32 buffer 0 authorityTag
  storeU8 buffer 4 signerBump
  storeU64 seeds 0 buffer
  storeU64 seeds 8 4
  storeU64 seeds 16 (AccountView.keyPtr launch)
  storeU64 seeds 24 32
  storeU64 seeds 32 (buffer + 4)
  storeU64 seeds 40 1
  storeU64 list 0 seeds
  storeU64 list 8 3
  pure list

namespace Rejected

/-- Released shape: seeds at `buffer + 616` for phase 0 and `buffer + 544` otherwise; phase-0 data from the caller. -/
@[noinline] def vaultControl (launch vaultProgram : AccountView) (accounts : Ptr)
    (initData : Ptr) (signerBump : UInt8) (phase : UInt8) : SolanaM Unit := do
  let buffer ← stackAlloc 688
  let metas := buffer + 40
  let infos := buffer + 168
  let bindData := buffer + 616
  let count : UInt64 := if phase == 0 then 8 else if phase == 1 then 5 else 6
  for i in [0:count.toNat] do
    let j := i.toUInt64
    let account ← loadU64 accounts (j * 8)
    let writable : UInt8 := if j == 0 || j == 2 || (phase == 0 && j == 3) then 1 else 0
    writeMeta (metas + j * 16) account writable (if j == 1 then 1 else 0)
    writeAccountInfo (infos + j * 56) account
  let bindData := if phase == 0 then initData else bindData
  if phase != 0 then
    storeU8 bindData 0 1
    storeU8 bindData 1 (if phase == 2 then 0 else 1)
  let seeds := if phase == 0 then buffer + 616 else buffer + 544
  let signers ← writeAuthoritySeeds seeds launch signerBump
  writeInstruction buffer (AccountView.keyPtr vaultProgram) metas count bindData (if phase == 0 then 36 else 2)
  let rc ← sysInvokeSignedC buffer infos count signers 1
  SolanaM.require (rc == 0) rc

end Rejected

namespace Accepted

-- Constant layout of the helper's single buffer, sized for the largest (8-account) call:
-- instruction [0, 40), metas [40, 168), infos [168, 616), seeds [616, 688), data [688, 728).
private def metasOff : UInt64 := 40
private def infosOff : UInt64 := 168
private def seedsOff : UInt64 := 616
private def dataOff : UInt64 := 688
private def bufferSize : UInt64 := 728
private def initDataLen : UInt64 := 36

@[inline] private def invoke (buffer metas infos data signers program count dataLen : UInt64) : SolanaM Unit := do
  writeInstruction buffer program metas count data dataLen
  let rc ← sysInvokeSignedC buffer infos count signers 1
  SolanaM.require (rc == 0) rc

@[noinline] def vaultControl (launch vaultProgram : AccountView) (accounts : Ptr)
    (initData : Ptr) (signerBump : UInt8) (phase : UInt8) : SolanaM Unit := do
  let buffer ← stackAlloc bufferSize
  let metas := buffer + metasOff
  let infos := buffer + infosOff
  let data := buffer + dataOff
  let program := AccountView.keyPtr vaultProgram
  -- Accounts 0 to 4 are common to every phase; each written at a constant offset.
  let a0 ← loadU64 accounts 0
  let a1 ← loadU64 accounts 8
  let a2 ← loadU64 accounts 16
  let a3 ← loadU64 accounts 24
  let a4 ← loadU64 accounts 32
  writeMeta metas a0 1 0
  writeMeta (metas + 16) a1 0 1
  writeMeta (metas + 32) a2 1 0
  writeMeta (metas + 48) a3 (if phase == 0 then 1 else 0) 0
  writeMeta (metas + 64) a4 0 0
  writeAccountInfo infos a0
  writeAccountInfo (infos + 56) a1
  writeAccountInfo (infos + 112) a2
  writeAccountInfo (infos + 168) a3
  writeAccountInfo (infos + 224) a4
  let signers ← writeAuthoritySeeds (buffer + seedsOff) launch signerBump
  -- One straight branch per phase, each ending in a CPI with a constant account count, so the compiler
  -- sees exactly which account infos are written before the CPI may write through them.
  if phase == 0 then
    let a5 ← loadU64 accounts 40
    let a6 ← loadU64 accounts 48
    let a7 ← loadU64 accounts 56
    writeMeta (metas + 80) a5 0 0
    writeMeta (metas + 96) a6 0 0
    writeMeta (metas + 112) a7 0 0
    writeAccountInfo (infos + 280) a5
    writeAccountInfo (infos + 336) a6
    writeAccountInfo (infos + 392) a7
    -- Copy the caller's 36-byte init payload into this frame: four words and one 4-byte tail.
    storeU64 data 0 (← loadU64 initData 0)
    storeU64 data 8 (← loadU64 initData 8)
    storeU64 data 16 (← loadU64 initData 16)
    storeU64 data 24 (← loadU64 initData 24)
    storeU32 data 32 (← loadU32 initData 32)
    invoke buffer metas infos data signers program 8 initDataLen
  else if phase == 1 then
    storeU8 data 0 1
    storeU8 data 1 1
    invoke buffer metas infos data signers program 5 2
  else
    let a5 ← loadU64 accounts 40
    writeMeta (metas + 80) a5 0 0
    writeAccountInfo (infos + 280) a5
    storeU8 data 0 1
    storeU8 data 1 (if phase == 2 then 0 else 1)
    invoke buffer metas infos data signers program 6 2

end Accepted

/-- Shared caller: accounts `[launch, vaultProgram, v0..v5]`, ix data `[phase, bump, 36-byte init payload]`.
    The account list and the init payload live in the caller's frame, as in the released Launch. -/
@[inline] private def run (control : AccountView → AccountView → Ptr → Ptr → UInt8 → UInt8 → SolanaM Unit)
    (input : Ptr) : SolanaM Unit := do
  let (launch, vaultProgram, v0, v1, v2, v3, v4, v5, ix, _) ← Input.parseStrict8 input
  SolanaM.require (ix.len >= 38) Err.invalidInstructionData
  let phase ← loadU8 ix.ptr 0
  let bump ← loadU8 ix.ptr 1
  SolanaM.require (phase <= 3) Err.invalidInstructionData
  let accounts ← stackAlloc 64
  storeU64 accounts 0 v0
  storeU64 accounts 8 v1
  storeU64 accounts 16 v2
  storeU64 accounts 24 v3
  storeU64 accounts 32 v4
  storeU64 accounts 40 v5
  storeU64 accounts 48 launch
  storeU64 accounts 56 vaultProgram
  let initData ← stackAlloc 40
  storeU64 initData 0 (← loadU64 ix.ptr 2)
  storeU64 initData 8 (← loadU64 ix.ptr 10)
  storeU64 initData 16 (← loadU64 ix.ptr 18)
  storeU64 initData 24 (← loadU64 ix.ptr 26)
  storeU32 initData 32 (← loadU32 ix.ptr 34)
  control launch vaultProgram accounts initData bump phase

def rejectedEntrypoint (input : Ptr) : SolanaM Unit := run Rejected.vaultControl input

def acceptedEntrypoint (input : Ptr) : SolanaM Unit := run Accepted.vaultControl input

end PerpUpScaffold.SignerSeeds
