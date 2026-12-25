/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcodes 1, 3 and 5: BuyV1, SellV1, Reopen (INTERFACE.md sections 7.2 to 7.4). The sale of
  the last shares restores the opening price path; target and fee come from the curve account.
-/
import PerpUpG0004.Curve.Open

open LeanSVM LeanSVM.Math LeanSVM.CPI

namespace PerpUpG0004.Curve

/-! Both trades: [0 user S, 1 curve W, 2 shareMint W, 3 user's shares W, 4 quote mint, 5 escrow W,
    6 user's quote W, 7 feeEscrow W, 8 token program]; a purchase adds 9 config. -/

@[noinline] def tradeAccounts (arr : Ptr) : SolanaM Unit := do
  requireSigner (← acc arr 0)
  requireWritable (← acc arr 1)
  requireWritable (← acc arr 2)
  requireWritable (← acc arr 3)
  requireWritable (← acc arr 5)
  requireWritable (← acc arr 6)
  requireWritable (← acc arr 7)
  requireQuote (← acc arr 4)
  requireToken (← acc arr 8)

@[noinline] def curveTokens (arr c : Ptr) : SolanaM Unit := do
  requireKey (← acc arr 2) (c + Crv.shareMint) errCurveToken
  requireKey (← acc arr 5) (c + Crv.escrow) errCurveToken
  requireKey (← acc arr 7) (c + Crv.feeEscrow) errCurveToken

/-- The terms the buyer signed: epoch @17, reset nonce @19, terms version @21. -/
@[noinline] def buyTerms (config : AccountView) (c data : Ptr) : SolanaM Unit := do
  SolanaM.require ((← loadU16 c Crv.epoch) == (← loadU16 data 17)) errBuyEpoch
  SolanaM.require ((← loadU16 c Crv.resetNonce) == (← loadU16 data 19)) errBuyNonce
  SolanaM.require ((← loadU64 c Crv.termsVersion) == (← loadU64 data 21)) errBuyTerms
  let _ ← configRecord config errBuyConfig

/-- The release the money can graduate into, whose version the buyer signed @29. The first
    purchase of an empty curve binds it to the head, unless a later epoch took its place; a curve
    with holders keeps its release. -/
@[noinline] def buyRelease (config shares : AccountView) (c data : Ptr) : SolanaM Unit := do
  let signed ← loadU64 data 29
  if (← supply shares) == 0 then
    SolanaM.require ((← loadU8 c Crv.overtaken) == 0) errOvertaken
    let g := AccountView.dataPtr config
    SolanaM.require ((← loadU64 g Cfg.headVersion) == signed) errBuyRelease
    pubkeyCopy (c + Crv.release) (g + Cfg.head)
    storeU64 c Crv.headVersion signed
  else
    SolanaM.require ((← loadU64 c Crv.headVersion) == signed) errBuyRelease

@[noinline] def buyTransfers (arr : Ptr) (net fee minted : UInt64) : SolanaM Unit := do
  let buyer ← acc arr 0
  let token ← acc arr 8
  let source ← acc arr 6
  let quote ← acc arr 4
  tokenTransferChecked token source quote (← acc arr 5) buyer net TOKEN_DECIMALS
  tokenTransferChecked token source quote (← acc arr 7) buyer fee TOKEN_DECIMALS
  mintByCurve token (← acc arr 2) (← acc arr 3) (← acc arr 1) minted

/-- Moves the money and reads both escrows and the supply back. -/
@[noinline] def buySettle (arr : Ptr) (net fee minted : UInt64) : SolanaM Unit := do
  let escrow ← acc arr 5
  let feeEscrow ← acc arr 7
  let shares ← acc arr 2
  let escrowAfter ← add (← balance escrow) net
  let feeAfter ← add (← balance feeEscrow) fee
  let supplyAfter ← add (← supply shares) minted
  buyTransfers arr net fee minted
  SolanaM.require ((← balance escrow) == escrowAfter) errLedger
  SolanaM.require ((← balance feeEscrow) == feeAfter) errLedger
  SolanaM.require ((← supply shares) == supplyAfter) errLedger

/-- Records the purchase and freezes a curve that is full for the first time. -/
@[noinline] def buyRecord (c : Ptr) (net fee minted : UInt64) : SolanaM Unit := do
  count (c + Crv.feeAccrued) fee
  credit (c + Crv.feeHeld) fee
  let reserve := (← loadU64 c Crv.reserve) + net
  storeU64 c Crv.reserve reserve
  storeU64 c Crv.virtualQuote ((← loadU64 c Crv.virtualQuote) + net)
  storeU64 c Crv.virtualShares ((← loadU64 c Crv.virtualShares) - minted)
  if reserve == (← loadU64 c Crv.target) && (← loadU8 c Crv.reopened) == 0 then
    storeU8 c Crv.phase phaseFrozen
    storeU64 c Crv.frozenAt (← currentTime)

/-- Data 37: maximumSpend @1, minimumShares @9, then the terms. -/
@[noinline] def buy (arr data program : Ptr) : SolanaM Unit := do
  tradeAccounts arr
  let curve ← acc arr 1
  let c ← curveRecord curve program
  let reserve ← loadU64 c Crv.reserve
  let target ← loadU64 c Crv.target
  SolanaM.require ((← loadU8 c Crv.phase) == phaseOpen && reserve < target) errBuyPhase
  buyTerms (← acc arr 9) c data
  curveTokens arr c
  buyRelease (← acc arr 9) (← acc arr 2) c data
  SolanaM.require ((← supply (← acc arr 2)) > 0 || reserve == 0) errNoHolders
  userAccount (← acc arr 3) (c + Crv.shareMint) (AccountView.keyPtr curve) program
  let feeBps ← loadU64 c Crv.feeBps
  let net := min (← mulDiv64 (← loadU64 data 1) BPS (BPS + feeBps)) (target - reserve)
  SolanaM.require (net > 0) errBuyZero
  let shares ← loadU64 c Crv.virtualShares
  let minted ← mulDiv64 net shares ((← loadU64 c Crv.virtualQuote) + net)
  SolanaM.require (minted > 0 && minted < shares && minted >= (← loadU64 data 9)) errBuyShares
  SolanaM.require ((← balance (← acc arr 5)) >= reserve) errLedger
  let fee ← mulDiv64Ceil net feeBps BPS
  buySettle arr net fee minted
  buyRecord c net fee minted

/-! ### 3 SellV1. Data 18: shares @1, minimumOut @9, flags @17. -/

@[noinline] def burnSource (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← isTokenAccount a) errUserToken
  let owner := AccountView.dataPtr a + Tok.owner
  SolanaM.require (!(← systemKey owner)) errUserToken
  SolanaM.require (!(← incineratorKey owner)) errUserToken

@[noinline] def sellTransfers (arr : Ptr) (shares net fee : UInt64) : SolanaM Unit := do
  let args ← stackAlloc 16
  let token ← acc arr 8
  let escrow ← acc arr 5
  let curve ← acc arr 1
  tokenBurn token (← acc arr 3) (← acc arr 2) (← acc arr 0) shares
  storeU64 args 0 (← acc arr 4)
  if net > 0 then
    storeU64 args 8 net
    transferByCurve token escrow (← acc arr 6) curve args
  if fee > 0 then
    storeU64 args 8 fee
    transferByCurve token escrow (← acc arr 7) curve args

@[noinline] def sellSettle (arr : Ptr) (shares net fee : UInt64) : SolanaM Unit := do
  let escrow ← acc arr 5
  let feeEscrow ← acc arr 7
  let mint ← acc arr 2
  let escrowBefore ← balance escrow
  let feeAfter ← add (← balance feeEscrow) fee
  let supplyBefore ← supply mint
  sellTransfers arr shares net fee
  SolanaM.require ((← balance escrow) == escrowBefore - (net + fee)) errLedger
  SolanaM.require ((← balance feeEscrow) == feeAfter) errLedger
  SolanaM.require ((← supply mint) == supplyBefore - shares) errLedger

@[noinline] def sellRecord (c : Ptr) (shares out fee : UInt64) : SolanaM Unit := do
  count (c + Crv.feeAccrued) fee
  credit (c + Crv.feeHeld) fee
  storeU64 c Crv.reserve ((← loadU64 c Crv.reserve) - out)
  storeU64 c Crv.virtualQuote ((← loadU64 c Crv.virtualQuote) - out)
  storeU64 c Crv.virtualShares (← add (← loadU64 c Crv.virtualShares) shares)

@[noinline] def sell (arr data program : Ptr) : SolanaM Unit := do
  tradeAccounts arr
  let flags ← loadU8 data 17
  SolanaM.require (flags <= ACCEPT_ZERO) errMalformed
  let curve ← acc arr 1
  let c ← curveRecord curve program
  SolanaM.require ((← loadU8 c Crv.phase) == phaseOpen) errSellPhase
  curveTokens arr c
  let shares ← loadU64 data 1
  let outstanding ← supply (← acc arr 2)
  SolanaM.require (shares > 0 && shares <= outstanding) errSellShares
  burnSource (← acc arr 3)
  let quote ← keyAt arr 4
  userAccount (← acc arr 6) quote (AccountView.keyPtr curve) program
  let reserve ← loadU64 c Crv.reserve
  let out ← if shares == outstanding then pure reserve else
    mulDiv64 shares (← loadU64 c Crv.virtualQuote) (← add (← loadU64 c Crv.virtualShares) shares)
  let fee ← if out == 0 then pure 0 else
    pure (min (← mulDiv64Ceil out (← loadU64 c Crv.feeBps) BPS) (out - 1))
  let net := out - fee
  SolanaM.require (net > 0 || flags == ACCEPT_ZERO) errSellZero
  SolanaM.require (net >= (← loadU64 data 9)) errSellMinimum
  SolanaM.require (out <= reserve) errLedger
  SolanaM.require ((← balance (← acc arr 5)) >= reserve) errLedger
  sellSettle arr shares net fee
  sellRecord c shares out fee
  -- Shares burned outside the Curve must not keep an empty curve below its opening price path.
  if shares == outstanding then startCurve c

/-! ### 5 Reopen: [0 curve W]. -/

@[noinline] def reopen (arr program : Ptr) : SolanaM Unit := do
  let curve ← acc arr 0
  requireWritable curve
  let c ← curveRecord curve program
  SolanaM.require ((← loadU8 c Crv.phase) == phaseFrozen) errNotFrozen
  requireElapsed (← currentTime) (← loadU64 c Crv.frozenAt) REOPEN_DELAY_SECONDS errReopenEarly
  storeU8 c Crv.phase phaseOpen
  storeU8 c Crv.reopened 1
  storeU64 c Crv.frozenAt 0

end PerpUpG0004.Curve
