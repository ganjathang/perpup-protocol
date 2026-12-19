-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
/-
  Stand-in for the new Launch's migration CPI layer, for sizing only (single-transaction migration).
  One instruction performs the upstream part of a migration by CPI, with every account that upstream
  requires to sign (market, adapter state, vault, portfolio, matcher context, receipt, depositor) being a
  program-derived address of this program, signed with `invoke_signed` seeds `["pd", tag, bump]`:
    6 × System CreateAccount, Core CreateMarket (op 2), Adapter InitAdapter (op 0), Vault InitVault (op 0),
    Vault DepositVault (op 2), Matcher InitOracleAmm (op 0), Vault SetVaultMatcher (op 1).
  No Launch logic (curve state, escrow accounting, lock bonuses, checks) and no access control: it is a test
  fixture for migration_sizing.rs, never deployed.

  Accounts (23, fixed order; byte offset in the account array = 8 × index):
    0 payer (W, S)  1 System  2 Core  3 Adapter program  4 Vault program  5 Matcher program  6 Token program
    7 dex (W)  8 quote mint  9 dex vault (W)  10 feed  11 adapter admin  12 market (W, PDA tag 1)
    13 oracle authority  14 adapter state (W, PDA tag 2)  15 vault (W, PDA tag 3)  16 portfolio (W, PDA tag 4)
    17 vault authority  18 vault fee account  19 matcher context (W, PDA tag 5)  20 receipt (W, PDA tag 6)
    21 depositor (PDA tag 7)  22 depositor quote account (W)
  Data (419 bytes): bumps for tags 1..7 at [0, 7); rent lamports for tags 1..6 at [8, 56);
    upstream payloads forwarded unchanged: CreateMarket [56, 169) (with reward recipient), InitAdapter [169, 229),
    InitVault [229, 265), DepositVault [265, 274), InitOracleAmm [274, 418), SetVaultMatcher [418, 419).
-/
import LeanSVM

open LeanSVM LeanSVM.CPI

namespace PerpUpScaffold.MigrationStandIn

private def dataLen : UInt64 := 419

/-- Signer seeds `["pd", tag, bump]` for one signer: bytes at `s[0, 4)`, seed slices at `s[8, 56)`,
    the signer entry `(seeds, 3)` at `entry`. -/
@[inline] private def writeSigner (s entry : Ptr) (tag bump : UInt8) : SolanaM Unit := do
  storeU8 s 0 0x70
  storeU8 s 1 0x64
  storeU8 s 2 tag
  storeU8 s 3 bump
  storeU64 s 8 s
  storeU64 s 16 2
  storeU64 s 24 (s + 2)
  storeU64 s 32 1
  storeU64 s 40 (s + 3)
  storeU64 s 48 1
  storeU64 entry 0 (s + 8)
  storeU64 entry 8 3

/-- System CreateAccount of a PDA `target` owned by `owner`, funded by `payer`. -/
@[noinline] private def cpiCreate (payer target sysProg owner : AccountView) (lamports space : UInt64)
    (tag bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 312
  let metas := buf + 40
  let infos := buf + 72
  let data := buf + 184
  let ownerKey := AccountView.keyPtr owner
  storeU32 data 0 0
  storeU64 data 4 lamports
  storeU64 data 12 space
  storeU64 data 20 (← loadU64 ownerKey 0)
  storeU64 data 28 (← loadU64 ownerKey 8)
  storeU64 data 36 (← loadU64 ownerKey 16)
  storeU64 data 44 (← loadU64 ownerKey 24)
  writeMeta metas payer 1 1
  writeMeta (metas + 16) target 1 1
  writeAccountInfo infos payer
  writeAccountInfo (infos + 56) target
  writeSigner (buf + 240) (buf + 296) tag bump
  writeInstruction buf (AccountView.keyPtr sysProg) metas 2 data 52
  let rc ← sysInvokeSignedC buf infos 2 (buf + 296) 1
  SolanaM.require (rc == 0) rc

@[noinline] private def cpiCreateMarket (accts data : Ptr) : SolanaM Unit := do
  let core ← loadU64 accts 16
  let dex ← loadU64 accts 56
  let mint ← loadU64 accts 64
  let mkt ← loadU64 accts 96
  let orac ← loadU64 accts 104
  let buf ← stackAlloc 328
  let metas := buf + 40
  let infos := buf + 104
  writeMeta metas dex 1 0
  writeMeta (metas + 16) mkt 1 0
  writeMeta (metas + 32) mint 0 0
  writeMeta (metas + 48) orac 0 0
  writeAccountInfo infos dex
  writeAccountInfo (infos + 56) mkt
  writeAccountInfo (infos + 112) mint
  writeAccountInfo (infos + 168) orac
  writeInstruction buf (AccountView.keyPtr core) metas 4 (data + 56) 113
  let rc ← sysInvokeSignedC buf infos 4 0 0
  SolanaM.require (rc == 0) rc

@[noinline] private def cpiInitAdapter (accts data : Ptr) : SolanaM Unit := do
  let core ← loadU64 accts 16
  let adapterProg ← loadU64 accts 24
  let feed ← loadU64 accts 80
  let admin ← loadU64 accts 88
  let mkt ← loadU64 accts 96
  let adp ← loadU64 accts 112
  let buf ← stackAlloc 472
  let metas := buf + 40
  let infos := buf + 120
  writeMeta metas adp 1 1
  writeMeta (metas + 16) admin 0 0
  writeMeta (metas + 32) core 0 0
  writeMeta (metas + 48) mkt 0 0
  writeMeta (metas + 64) feed 0 0
  writeAccountInfo infos adp
  writeAccountInfo (infos + 56) admin
  writeAccountInfo (infos + 112) core
  writeAccountInfo (infos + 168) mkt
  writeAccountInfo (infos + 224) feed
  writeSigner (buf + 400) (buf + 456) 2 (← loadU8 data 1)
  writeInstruction buf (AccountView.keyPtr adapterProg) metas 5 (data + 169) 60
  let rc ← sysInvokeSignedC buf infos 5 (buf + 456) 1
  SolanaM.require (rc == 0) rc

@[noinline] private def cpiInitVault (accts data : Ptr) : SolanaM Unit := do
  let payer ← loadU64 accts 0
  let core ← loadU64 accts 16
  let vaultProg ← loadU64 accts 32
  let ammProg ← loadU64 accts 40
  let dex ← loadU64 accts 56
  let vault ← loadU64 accts 120
  let pfl ← loadU64 accts 128
  let auth ← loadU64 accts 136
  let feeTok ← loadU64 accts 144
  let buf ← stackAlloc 688
  let metas := buf + 40
  let infos := buf + 168
  writeMeta metas vault 1 1
  writeMeta (metas + 16) payer 0 0
  writeMeta (metas + 32) dex 1 0
  writeMeta (metas + 48) pfl 1 0
  writeMeta (metas + 64) auth 0 0
  writeMeta (metas + 80) feeTok 0 0
  writeMeta (metas + 96) core 0 0
  writeMeta (metas + 112) ammProg 0 0
  writeAccountInfo infos vault
  writeAccountInfo (infos + 56) payer
  writeAccountInfo (infos + 112) dex
  writeAccountInfo (infos + 168) pfl
  writeAccountInfo (infos + 224) auth
  writeAccountInfo (infos + 280) feeTok
  writeAccountInfo (infos + 336) core
  writeAccountInfo (infos + 392) ammProg
  writeSigner (buf + 616) (buf + 672) 3 (← loadU8 data 2)
  writeInstruction buf (AccountView.keyPtr vaultProg) metas 8 (data + 229) 36
  let rc ← sysInvokeSignedC buf infos 8 (buf + 672) 1
  SolanaM.require (rc == 0) rc

/-- DepositVault: the receipt (first deposit) and the depositor both sign. -/
@[noinline] private def cpiDeposit (accts data : Ptr) : SolanaM Unit := do
  let core ← loadU64 accts 16
  let vaultProg ← loadU64 accts 32
  let tokProg ← loadU64 accts 48
  let dex ← loadU64 accts 56
  let mint ← loadU64 accts 64
  let dexVault ← loadU64 accts 72
  let vault ← loadU64 accts 120
  let pfl ← loadU64 accts 128
  let receipt ← loadU64 accts 160
  let depositor ← loadU64 accts 168
  let depTok ← loadU64 accts 176
  let buf ← stackAlloc 920
  let metas := buf + 40
  let infos := buf + 200
  writeMeta metas vault 1 0
  writeMeta (metas + 16) receipt 1 1
  writeMeta (metas + 32) depositor 0 1
  writeMeta (metas + 48) depTok 1 0
  writeMeta (metas + 64) dex 1 0
  writeMeta (metas + 80) pfl 1 0
  writeMeta (metas + 96) mint 0 0
  writeMeta (metas + 112) dexVault 1 0
  writeMeta (metas + 128) tokProg 0 0
  writeMeta (metas + 144) core 0 0
  writeAccountInfo infos vault
  writeAccountInfo (infos + 56) receipt
  writeAccountInfo (infos + 112) depositor
  writeAccountInfo (infos + 168) depTok
  writeAccountInfo (infos + 224) dex
  writeAccountInfo (infos + 280) pfl
  writeAccountInfo (infos + 336) mint
  writeAccountInfo (infos + 392) dexVault
  writeAccountInfo (infos + 448) tokProg
  writeAccountInfo (infos + 504) core
  -- Two signers: entries at buf + 888 and buf + 904, seed blocks at buf + 760 and buf + 816.
  writeSigner (buf + 760) (buf + 888) 6 (← loadU8 data 5)
  writeSigner (buf + 816) (buf + 904) 7 (← loadU8 data 6)
  writeInstruction buf (AccountView.keyPtr vaultProg) metas 10 (data + 265) 9
  let rc ← sysInvokeSignedC buf infos 10 (buf + 888) 2
  SolanaM.require (rc == 0) rc

@[noinline] private def cpiInitAmm (accts data : Ptr) : SolanaM Unit := do
  let core ← loadU64 accts 16
  let ammProg ← loadU64 accts 40
  let feed ← loadU64 accts 80
  let mkt ← loadU64 accts 96
  let adp ← loadU64 accts 112
  let pfl ← loadU64 accts 128
  let ctx ← loadU64 accts 152
  let buf ← stackAlloc 544
  let metas := buf + 40
  let infos := buf + 136
  writeMeta metas ctx 1 1
  writeMeta (metas + 16) pfl 0 0
  writeMeta (metas + 32) core 0 0
  writeMeta (metas + 48) feed 0 0
  writeMeta (metas + 64) mkt 0 0
  writeMeta (metas + 80) adp 0 0
  writeAccountInfo infos ctx
  writeAccountInfo (infos + 56) pfl
  writeAccountInfo (infos + 112) core
  writeAccountInfo (infos + 168) feed
  writeAccountInfo (infos + 224) mkt
  writeAccountInfo (infos + 280) adp
  writeSigner (buf + 472) (buf + 528) 5 (← loadU8 data 4)
  writeInstruction buf (AccountView.keyPtr ammProg) metas 6 (data + 274) 144
  let rc ← sysInvokeSignedC buf infos 6 (buf + 528) 1
  SolanaM.require (rc == 0) rc

@[noinline] private def cpiSetMatcher (accts data : Ptr) : SolanaM Unit := do
  let payer ← loadU64 accts 0
  let core ← loadU64 accts 16
  let vaultProg ← loadU64 accts 32
  let vault ← loadU64 accts 120
  let pfl ← loadU64 accts 128
  let auth ← loadU64 accts 136
  let ctx ← loadU64 accts 152
  let buf ← stackAlloc 544
  let metas := buf + 40
  let infos := buf + 136
  writeMeta metas vault 1 1
  writeMeta (metas + 16) payer 0 0
  writeMeta (metas + 32) pfl 1 0
  writeMeta (metas + 48) auth 0 0
  writeMeta (metas + 64) core 0 0
  writeMeta (metas + 80) ctx 0 0
  writeAccountInfo infos vault
  writeAccountInfo (infos + 56) payer
  writeAccountInfo (infos + 112) pfl
  writeAccountInfo (infos + 168) auth
  writeAccountInfo (infos + 224) core
  writeAccountInfo (infos + 280) ctx
  writeSigner (buf + 472) (buf + 528) 3 (← loadU8 data 2)
  writeInstruction buf (AccountView.keyPtr vaultProg) metas 6 (data + 418) 1
  let rc ← sysInvokeSignedC buf infos 6 (buf + 528) 1
  SolanaM.require (rc == 0) rc

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, _) ← Input.parseIxOnly input
  SolanaM.require (n == 23 && ix.len == dataLen) Err.invalidInstructionData
  let accts ← stackAlloc 184
  storeU64 accts 0 a0
  let a1 ← AccountView.nextCursor a0
  storeU64 accts 8 a1
  let a2 ← AccountView.nextCursor a1
  storeU64 accts 16 a2
  let a3 ← AccountView.nextCursor a2
  storeU64 accts 24 a3
  let a4 ← AccountView.nextCursor a3
  storeU64 accts 32 a4
  let a5 ← AccountView.nextCursor a4
  storeU64 accts 40 a5
  let a6 ← AccountView.nextCursor a5
  storeU64 accts 48 a6
  let a7 ← AccountView.nextCursor a6
  storeU64 accts 56 a7
  let a8 ← AccountView.nextCursor a7
  storeU64 accts 64 a8
  let a9 ← AccountView.nextCursor a8
  storeU64 accts 72 a9
  let a10 ← AccountView.nextCursor a9
  storeU64 accts 80 a10
  let a11 ← AccountView.nextCursor a10
  storeU64 accts 88 a11
  let a12 ← AccountView.nextCursor a11
  storeU64 accts 96 a12
  let a13 ← AccountView.nextCursor a12
  storeU64 accts 104 a13
  let a14 ← AccountView.nextCursor a13
  storeU64 accts 112 a14
  let a15 ← AccountView.nextCursor a14
  storeU64 accts 120 a15
  let a16 ← AccountView.nextCursor a15
  storeU64 accts 128 a16
  let a17 ← AccountView.nextCursor a16
  storeU64 accts 136 a17
  let a18 ← AccountView.nextCursor a17
  storeU64 accts 144 a18
  let a19 ← AccountView.nextCursor a18
  storeU64 accts 152 a19
  let a20 ← AccountView.nextCursor a19
  storeU64 accts 160 a20
  let a21 ← AccountView.nextCursor a20
  storeU64 accts 168 a21
  let a22 ← AccountView.nextCursor a21
  storeU64 accts 176 a22
  let d := ix.ptr
  -- Create the six PDAs: market (Core), adapter state (Adapter), vault (Vault), portfolio (Core),
  -- matcher context (Matcher), receipt (Vault).
  cpiCreate a0 a12 a1 a2 (← loadU64 d 8) 464 1 (← loadU8 d 0)
  cpiCreate a0 a14 a1 a3 (← loadU64 d 16) 312 2 (← loadU8 d 1)
  cpiCreate a0 a15 a1 a4 (← loadU64 d 24) 304 3 (← loadU8 d 2)
  cpiCreate a0 a16 a1 a2 (← loadU64 d 32) 976 4 (← loadU8 d 3)
  cpiCreate a0 a19 a1 a5 (← loadU64 d 40) 1856 5 (← loadU8 d 4)
  cpiCreate a0 a20 a1 a4 (← loadU64 d 48) 152 6 (← loadU8 d 5)
  cpiCreateMarket accts d
  cpiInitAdapter accts d
  cpiInitVault accts d
  cpiDeposit accts d
  cpiInitAmm accts d
  cpiSetMatcher accts d

end PerpUpScaffold.MigrationStandIn
