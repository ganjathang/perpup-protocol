/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcodes 2, 3 and 5: Buy, Sell, Reopen, and how a fee is shared. The sale of the last shares restores the opening
  price path; target and fee come from the curve account. Opcode 1 is retired.
-/
import PerpUpG0004.Curve.Open

open LeanSVM LeanSVM.Math LeanSVM.CPI

namespace PerpUpG0004.Curve

/-! ### Sharing a fee

    A purchase first fills the buffer up to 80 bps of the reserve. A fifth of the rest is the protocol's, and what the
    division leaves over is carried to the next fee. The remainder joins the pot of the holders. -/

/-- The shares that the curve has issued and not taken back. The supply of the mint can be smaller, because everybody can
    burn tokens. -/
@[noinline] def issued (c : Ptr) : SolanaM UInt64 := do
  return VIRTUAL_SHARES_MULT * (← loadU64 c Crv.target) - (← loadU64 c Crv.virtualShares)

@[noinline] def shareFee (c : Ptr) (amount : UInt64) : SolanaM Unit := do
  let sum ← add (← loadU64 c Crv.carry) amount
  storeU64 c Crv.carry (sum % PROTOCOL_PARTS)
  credit (c + Crv.protocol) (sum / PROTOCOL_PARTS)
  credit (c + Crv.pot) (amount - sum / PROTOCOL_PARTS)

/-- The most that the pot holds. A fair launch keeps no pot. -/
@[noinline] def potLimit (c : Ptr) : SolanaM UInt64 := do
  if (← loadU8 c Crv.kind) == kindFair then return 0
  mulDiv64 (← issued c) (VIRTUAL_QUOTE_MULT * POT_CAP_BPS) (VIRTUAL_SHARES_MULT * BPS)

/-- What the pot holds above its cap goes to the part of the pool. -/
@[noinline] def capPot (c : Ptr) : SolanaM Unit := do
  let cap ← potLimit c
  let pot ← loadU64 c Crv.pot
  if pot > cap then
    storeU64 c Crv.pot cap
    credit (c + Crv.poolPart) (pot - cap)

/-- An overtaken curve without holders never starts again: what waited for the next holders is ownerless. -/
@[noinline] def retire (c : Ptr) : SolanaM Unit := do
  if (← loadU8 c Crv.overtaken) != 0 then
    let left ← add (← loadU64 c Crv.buffer) (← loadU64 c Crv.poolPart)
    count (c + Crv.ownerlessAccrued) left
    credit (c + Crv.ownerlessHeld) left
    storeU64 c Crv.buffer 0
    storeU64 c Crv.poolPart 0

/-- Moves exactly `amount` out of an escrow of `curve` and reads both balances back. `args` holds
    the quote mint account @0 and receives the amount @8. -/
@[noinline] def moveExactly (token source dest curve : AccountView) (args : Ptr) : SolanaM Unit := do
  let amount ← loadU64 args 8
  let before ← balance source
  SolanaM.require (before >= amount) errLedger
  let after ← add (← balance dest) amount
  if amount > 0 then transferByCurve token source dest curve args
  SolanaM.require ((← balance source) == before - amount) errLedger
  SolanaM.require ((← balance dest) == after) errLedger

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

/-- The epoch that the buyer signed @25. The other terms are those of the address. -/
@[noinline] def buyTerms (config : AccountView) (c data : Ptr) : SolanaM Unit := do
  SolanaM.require ((← loadU16 c Crv.epoch) == (← loadU16 data 25)) errBuyEpoch
  let _ ← configRecord config errBuyConfig

/-- The release the money can graduate into, whose version the buyer signed @27. The first
    purchase of an empty curve binds it to the head, unless a later epoch took its place; a curve
    with holders keeps its release. -/
@[noinline] def buyRelease (config shares : AccountView) (c data : Ptr) : SolanaM Unit := do
  let signed ← loadU64 data 27
  if (← supply shares) == 0 then
    SolanaM.require ((← loadU8 c Crv.overtaken) == 0) errOvertaken
    let g := AccountView.dataPtr config
    SolanaM.require ((← loadU64 g Cfg.headVersion) == signed) errBuyRelease
    pubkeyCopy (c + Crv.release) (g + Cfg.head)
    storeU64 c Crv.headVersion signed
  else
    SolanaM.require ((← loadU64 c Crv.headVersion) == signed) errBuyRelease

/-- `fees` is the fee together with the entry. -/
@[noinline] def buyTransfers (arr : Ptr) (net fees minted : UInt64) : SolanaM Unit := do
  let buyer ← acc arr 0
  let token ← acc arr 8
  let source ← acc arr 6
  let quote ← acc arr 4
  tokenTransferChecked token source quote (← acc arr 5) buyer net TOKEN_DECIMALS
  tokenTransferChecked token source quote (← acc arr 7) buyer fees TOKEN_DECIMALS
  mintByCurve token (← acc arr 2) (← acc arr 3) (← acc arr 1) minted

/-- Moves the money and reads both escrows and the supply back. -/
@[noinline] def buySettle (arr : Ptr) (net fees minted : UInt64) : SolanaM Unit := do
  let escrow ← acc arr 5
  let feeEscrow ← acc arr 7
  let shares ← acc arr 2
  let escrowAfter ← add (← balance escrow) net
  let feeAfter ← add (← balance feeEscrow) fees
  let supplyAfter ← add (← supply shares) minted
  buyTransfers arr net fees minted
  SolanaM.require ((← balance escrow) == escrowAfter) errLedger
  SolanaM.require ((← balance feeEscrow) == feeAfter) errLedger
  SolanaM.require ((← supply shares) == supplyAfter) errLedger

/-- What a buyer pays into the pot, so that the new shares do not thin out the part of the others. -/
@[noinline] def entryOf (c : Ptr) (minted : UInt64) : SolanaM UInt64 := do
  let shares ← issued c
  if shares == 0 then return 0
  mulDiv64Ceil (← loadU64 c Crv.pot) minted shares

/-- The part of a fee that the buffer takes: up to 80 bps of the recorded reserve. -/
@[noinline] def fillBuffer (c : Ptr) (fee : UInt64) : SolanaM UInt64 := do
  let due := (← loadU64 c Crv.reserve) * BUFFER_SEED_BPS / BPS
  let buffer ← loadU64 c Crv.buffer
  let part := if due > buffer then min fee (due - buffer) else 0
  storeU64 c Crv.buffer (buffer + part)
  return part

/-- Shares the fee of a purchase that stands in the record. -/
@[noinline] def buyFee (c : Ptr) (entry fee : UInt64) : SolanaM Unit := do
  count (c + Crv.feeAccrued) fee
  credit (c + Crv.pot) entry
  shareFee c (fee - (← fillBuffer c fee))
  capPot c

/-- Records the reserve and freezes a curve that is full for the first time. -/
@[noinline] def buyRecord (c : Ptr) (net minted : UInt64) : SolanaM Unit := do
  let reserve := (← loadU64 c Crv.reserve) + net
  storeU64 c Crv.reserve reserve
  storeU64 c Crv.virtualQuote ((← loadU64 c Crv.virtualQuote) + net)
  storeU64 c Crv.virtualShares ((← loadU64 c Crv.virtualShares) - minted)
  if reserve == (← loadU64 c Crv.target) && (← loadU8 c Crv.reopened) == 0 then
    storeU8 c Crv.phase phaseFrozen
    storeU64 c Crv.frozenAt (← currentTime)

/-- The shares for `net`: one price in a fair launch, else by the price path. -/
@[noinline] def mintedFor (c : Ptr) (net shares : UInt64) : SolanaM UInt64 := do
  if (← loadU8 c Crv.kind) == kindFair then return net * FAIR_SHARES
  mulDiv64 net shares ((← loadU64 c Crv.virtualQuote) + net)

/-- What the sale of `shares` takes from the reserve. The last shares take all of it. -/
@[noinline] def outFor (c : Ptr) (shares outstanding : UInt64) : SolanaM UInt64 := do
  if shares == outstanding then return (← loadU64 c Crv.reserve)
  if (← loadU8 c Crv.kind) == kindFair then return shares / FAIR_SHARES
  mulDiv64 shares (← loadU64 c Crv.virtualQuote) (← add (← loadU64 c Crv.virtualShares) shares)

/-- Data 35: the net amount @1, of which the curve takes what it still needs, the most to pay in total @9, the least
    shares @17, then the terms. -/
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
  let net := min (← loadU64 data 1) (target - reserve)
  SolanaM.require (net > 0) errBuyZero
  let shares ← loadU64 c Crv.virtualShares
  let minted ← mintedFor c net shares
  SolanaM.require (minted > 0 && minted < shares && minted >= (← loadU64 data 17)) errBuyShares
  SolanaM.require ((← balance (← acc arr 5)) >= reserve) errLedger
  let fee ← mulDiv64Ceil net feeBps BPS
  let entry ← entryOf c minted
  let fees ← add fee entry
  SolanaM.require ((← add net fees) <= (← loadU64 data 9)) errBuySpend
  buySettle arr net fees minted
  buyRecord c net minted
  buyFee c entry fee

/-! ### 3 Sell. Data 18: shares @1, the least to receive in total @9, flags @17. -/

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

/-- Takes the seller's part out of the recorded pot: all of it for the last shares, nothing in a fair launch. -/
@[noinline] def takePart (c : Ptr) (shares outstanding : UInt64) : SolanaM UInt64 := do
  if (← loadU8 c Crv.kind) == kindFair then return 0
  let pot ← loadU64 c Crv.pot
  let part ← if shares == outstanding then pure pot else mulDiv64 pot shares (← issued c)
  storeU64 c Crv.pot (pot - part)
  return part

/-- Pays the seller's part of the pot out of the fee escrow. -/
@[noinline] def payPart (arr : Ptr) (part : UInt64) : SolanaM Unit := do
  let args ← stackAlloc 16
  storeU64 args 0 (← acc arr 4)
  storeU64 args 8 part
  moveExactly (← acc arr 8) (← acc arr 7) (← acc arr 6) (← acc arr 1) args

@[noinline] def sellRecord (c : Ptr) (shares out fee : UInt64) : SolanaM Unit := do
  count (c + Crv.feeAccrued) fee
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
  let out ← outFor c shares outstanding
  let fee ← if out == 0 then pure 0 else
    pure (min (← mulDiv64Ceil out (← loadU64 c Crv.feeBps) BPS) (out - 1))
  let net := out - fee
  let least ← loadU64 data 9
  -- The seller has a part of the own fee too; the cap waits until the shares have left.
  shareFee c fee
  let part ← takePart c shares outstanding
  let total ← add net part
  SolanaM.require (total > 0 || flags == ACCEPT_ZERO) errSellZero
  SolanaM.require (total >= least) errSellMinimum
  SolanaM.require (out <= reserve) errLedger
  SolanaM.require ((← balance (← acc arr 5)) >= reserve) errLedger
  sellSettle arr shares net fee
  payPart arr part
  sellRecord c shares out fee
  -- Shares burned outside the Curve must not keep an empty curve below its opening price path.
  if shares == outstanding then
    startCurve c
    capPot c
    retire c
  else capPot c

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
