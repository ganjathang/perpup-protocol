/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The release record, and opcode 1, AssertReleaseV1 (INTERFACE.md section 9.2).
-/
import PerpUpG0003.Verifier.Support

open LeanSVM

namespace PerpUpG0003.Verifier

/-- A release of the Register that names this program with its interface and schema. -/
@[noinline] def releaseRecord (release : AccountView) (program : Ptr) : SolanaM Ptr := do
  SolanaM.require (← keyIs (AccountView.ownerPtr release) REGISTER_PROGRAM_0 REGISTER_PROGRAM_1 REGISTER_PROGRAM_2 REGISTER_PROGRAM_3) errRelease
  SolanaM.require ((← AccountView.dataLen release) == releaseSize) errRelease
  let r := AccountView.dataPtr release
  SolanaM.require ((← loadU64 r 0) == releaseMagic) errRelease
  requireSame (r + Rel.verifier) program errOtherVerifier
  SolanaM.require ((← loadU16 r Rel.verifierIface) == VERIFIER_INTERFACE) errInterface
  SolanaM.require ((← loadU64 r Rel.schemaId) == SCHEMA) errSchema
  SolanaM.require ((← loadU8 r Rel.componentCount) == COMPONENTS) errComponentCount
  return r

/-- A DEX of Core over this quote mint and vault, with the freeze setting this release was built for (2.4).
    The setting says whether the issuer of the quote mint can freeze its token accounts. -/
@[noinline] def dexRecord (dex : AccountView) (core quote vault : Ptr) : SolanaM Ptr := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) core) errDexForm
  SolanaM.require ((← AccountView.dataLen dex) == dexSize) errDexForm
  let d := AccountView.dataPtr dex
  SolanaM.require ((← loadU32 d 0).toUInt64 == dexMagic && (← loadU8 d 4) == 0) errDexForm
  requireSame (d + Dex.quoteMint) quote errDexCollateral
  requireSame (d + Dex.vault) vault errDexCollateral
  SolanaM.require ((← loadU8 d Dex.decimals) == 6 && (← loadU8 d Dex.freeze) == DEX_ALLOW_FREEZE) errDexCollateral
  return d

/-- Initialised, not frozen, its own token authority, without delegate and close authority. -/
@[noinline] def checkVault (vault : AccountView) (quote : Ptr) : SolanaM Unit := do
  SolanaM.require (← keyIs (AccountView.ownerPtr vault) TOKEN_PROGRAM_0 TOKEN_PROGRAM_1 TOKEN_PROGRAM_2 TOKEN_PROGRAM_3) errVaultForm
  SolanaM.require ((← AccountView.dataLen vault) == tokenSize) errVaultForm
  let t := AccountView.dataPtr vault
  SolanaM.require ((← loadU8 t Tok.state) == 1) errVaultForm
  requireSame t quote errVaultMint
  requireSame (t + Tok.owner) (AccountView.keyPtr vault) errVaultAuthority
  SolanaM.require ((← loadU32 t Tok.delegate) == 0) errVaultDelegate
  SolanaM.require ((← loadU32 t Tok.close) == 0) errVaultClose

/-- [0 wrapper, 1 feed program, 2 quote mint, 3 vault, 4 preState, 5 Core, 6 Adapter, 7 Matcher];
    data [1, verifierIface u16, schemaId u64, componentCount u8]. -/
@[noinline] def assertRelease (arr data : Ptr) : SolanaM Unit := do
  SolanaM.require ((← loadU16 data 1) == VERIFIER_INTERFACE) errInterface
  SolanaM.require ((← loadU64 data 3) == SCHEMA) errSchema
  let quote ← keyAt arr 2
  let _ ← dexRecord (← acc arr 4) (← keyAt arr 5) quote (← keyAt arr 3)
  checkVault (← acc arr 3) quote

end PerpUpG0003.Verifier
