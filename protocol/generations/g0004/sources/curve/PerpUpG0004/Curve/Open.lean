/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcode 0, Open (INTERFACE.md sections 0, 2.2 and 7.1).
-/
import PerpUpG0004.Curve.Token

open LeanSVM LeanSVM.CPI

namespace PerpUpG0004.Curve

/-! Accounts: [0 payer S W, 1 curve W, 2 shareMint W, 3 escrow W, 4 feeEscrow W, 5 quote mint,
    6 token program, 7 system, 8 config, 9 mintSlot W, 10 Register program, 11 mint, 12 last
    market record, overtaken funding curve W or system]. Data 75: mint @1, epoch @33, rentBase @35, rentPerByte @43,
    slotFund @51, and the terms the opener signed: target @59, fee in basis points @67. -/

@[noinline] def openAccounts (arr data : Ptr) : SolanaM Unit := do
  requireToken (← acc arr 6)
  requireSystem (← acc arr 7)
  SolanaM.require (← registerKey (← keyAt arr 10)) errMalformed
  requireSigner (← acc arr 0)
  requireWritable (← acc arr 0)
  requireWritable (← acc arr 1)
  requireWritable (← acc arr 2)
  requireWritable (← acc arr 3)
  requireWritable (← acc arr 4)
  requireWritable (← acc arr 9)
  requireQuote (← acc arr 5)
  requireKey (← acc arr 11) (data + 1) errMalformed

/-- The coin mint identifies a coin of the source cluster. This cluster need not have an account at that address, so
    nothing of the account is read; only the two quote mints are refused. -/
@[noinline] def openMint (mint : AccountView) : SolanaM Unit := do
  let key := AccountView.keyPtr mint
  SolanaM.require (!(← quoteKey key)) errForbiddenMint
  SolanaM.require (!(← keyIs key
    SOURCE_QUOTE_MINT_0 SOURCE_QUOTE_MINT_1 SOURCE_QUOTE_MINT_2 SOURCE_QUOTE_MINT_3)) errForbiddenMint

/-- The config with target and fee inside the ranges compiled here and equal to the signed ones. -/
@[noinline] def openingTerms (config : AccountView) (data : Ptr) : SolanaM Ptr := do
  let g ← configRecord config errConfig
  let target ← loadU64 g Cfg.curveTarget
  let fee ← loadU64 g Cfg.curveFeeBps
  SolanaM.require (target >= TARGET_MIN && target <= TARGET_MAX) errOpeningTerms
  SolanaM.require (fee >= CURVE_FEE_MIN_BPS && fee <= CURVE_FEE_MAX_BPS) errOpeningTerms
  SolanaM.require (target == (← loadU64 data 59) && fee == (← loadU64 data 67)) errOpeningChanged
  return g

/-- What the four creations need. The seed key is first the mint, then the curve. -/
@[noinline] def openPrepare (arr data program new : Ptr) : SolanaM Unit := do
  let curve ← acc arr 1
  storeU64 new New.payer (← acc arr 0)
  storeU64 new New.system (← acc arr 7)
  storeU64 new New.program program
  storeU64 new New.key (data + 1)
  storeU64 new New.rentBase (← loadU64 data 35)
  storeU64 new New.rentPerByte (← loadU64 data 43)
  storeU8 new New.bumps (← checkIndexed new curve (packIndex curveTag (← loadU16 data 33)) errCurve)
  storeU64 new New.key (AccountView.keyPtr curve)
  storeU8 new (New.bumps + 1) (← checkIndexed new (← acc arr 2) (packIndex shareTag 0) errCurve)
  storeU8 new (New.bumps + 2) (← checkEscrow new (← acc arr 3) escrowTag errCurve)
  storeU8 new (New.bumps + 3) (← checkEscrow new (← acc arr 4) feeEscrowTag errCurve)
  checkFunding new curve curveSize
  checkFunding new (← acc arr 2) mintSize
  checkFunding new (← acc arr 3) tokenSize
  checkFunding new (← acc arr 4) tokenSize

/-- Creates the curve account, the share mint of nonce 0 and both escrows. -/
@[noinline] def openCreate (arr data program new : Ptr) : SolanaM Unit := do
  let curve ← acc arr 1
  let token ← acc arr 6
  let quote ← acc arr 5
  let curveKey := AccountView.keyPtr curve
  storeU64 new New.owner program
  storeU64 new New.key (data + 1)
  createCurve new curve (packIndex curveTag (← loadU16 data 33)) (← loadU8 new New.bumps)
  storeU64 new New.owner (AccountView.keyPtr token)
  storeU64 new New.key curveKey
  let shares ← acc arr 2
  createMint new shares (packIndex shareTag 0) (← loadU8 new (New.bumps + 1))
  initMint token shares curveKey
  let escrow ← acc arr 3
  createEscrow new escrow escrowTag (← loadU8 new (New.bumps + 2))
  tokenInitializeAccount3 token escrow quote curveKey
  let feeEscrow ← acc arr 4
  createEscrow new feeEscrow feeEscrowTag (← loadU8 new (New.bumps + 3))
  tokenInitializeAccount3 token feeEscrow quote curveKey

/-- Opening price path, no reserve, phase Open, bound to no release. Used at the opening, by the sale of the
    last shares and by the recovery reset. -/
@[noinline] def startCurve (c : Ptr) : SolanaM Unit := do
  let target ← loadU64 c Crv.target
  storeU64 c Crv.virtualQuote (VIRTUAL_QUOTE_MULT * target)
  storeU64 c Crv.virtualShares (VIRTUAL_SHARES_MULT * target)
  storeU64 c Crv.reserve 0
  storeU8 c Crv.phase phaseOpen
  storeU8 c Crv.reopened 0
  storeU64 c Crv.frozenAt 0
  clearKey (c + Crv.release)
  storeU64 c Crv.headVersion 0

@[noinline] def writeCurve (arr data g : Ptr) (bump : UInt8) : SolanaM Unit := do
  let c := AccountView.dataPtr (← acc arr 1)
  storeU64 c 0 curveMagic
  storeU8 c Crv.bump bump
  storeU16 c Crv.epoch (← loadU16 data 33)
  pubkeyCopy (c + Crv.mint) (data + 1)
  pubkeyCopy (c + Crv.shareMint) (← keyAt arr 2)
  pubkeyCopy (c + Crv.escrow) (← keyAt arr 3)
  pubkeyCopy (c + Crv.feeEscrow) (← keyAt arr 4)
  pubkeyCopy (c + Crv.payer) (← keyAt arr 0)
  storeU64 c Crv.target (← loadU64 data 59)
  storeU64 c Crv.feeBps (← loadU64 data 67)
  storeU64 c Crv.termsVersion (← loadU64 g Cfg.paramsVersion)
  storeU64 c Crv.openedAt (← currentTime)
  startCurve c

/-- Register.ReserveCurve: [curve S, payer S W, config, mintSlot W, system, account 12];
    data [8, mint, epoch, curve bump, slotFund]. -/
@[noinline] def reserveSlot (arr data : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 712
  let curve ← acc arr 1
  let payer ← acc arr 0
  let config ← acc arr 8
  let slot ← acc arr 9
  let system ← acc arr 7
  let last ← acc arr 12
  writeMeta (buf + 40) curve 0 1
  writeAccountInfo (buf + 136) curve
  writeMeta (buf + 56) payer 1 1
  writeAccountInfo (buf + 192) payer
  writeMeta (buf + 72) config 0 0
  writeAccountInfo (buf + 248) config
  writeMeta (buf + 88) slot 1 0
  writeAccountInfo (buf + 304) slot
  writeMeta (buf + 104) system 0 0
  writeAccountInfo (buf + 360) system
  writeMeta (buf + 120) last 0 0
  writeAccountInfo (buf + 416) last
  let c := AccountView.dataPtr curve
  storeU8 buf 472 8
  pubkeyCopy (buf + 473) (data + 1)
  storeU16 buf 505 (← loadU16 data 33)
  storeU8 buf 507 (← loadU8 c Crv.bump)
  storeU64 buf 508 (← loadU64 data 51)
  writeInstruction buf (← keyAt arr 10) (buf + 40) 6 (buf + 472) 44
  let seeds ← curveSigner (buf + 520) c
  let rc ← sysInvokeSignedC buf (buf + 136) 6 seeds 1
  SolanaM.require (rc == 0) rc

/-- The funding curve that lost the mint slot to this one. Its holders keep everything; once it is
    empty it does not start again. The Register has checked the account. -/
@[noinline] def markOvertaken (last : AccountView) (program : Ptr) : SolanaM Unit := do
  if ← pubkeyEq (AccountView.ownerPtr last) program then
    requireWritable last
    storeU8 (AccountView.dataPtr last) Crv.overtaken 1

@[noinline] def openCurve (arr data program : Ptr) : SolanaM Unit := do
  openAccounts arr data
  openMint (← acc arr 11)
  let g ← openingTerms (← acc arr 8) data
  let new ← stackAlloc New.block
  openPrepare arr data program new
  openCreate arr data program new
  writeCurve arr data g (← loadU8 new New.bumps)
  reserveSlot arr data
  markOvertaken (← acc arr 12) program

end PerpUpG0004.Curve
