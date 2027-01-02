-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import PerpUpG0004.CurveFair
import PerpUpG0004.CurveModel
import PerpUpG0004.CurveOnce
import PerpUpG0004.CurvePlace
import PerpUpG0004.CurveSigned
import PerpUpG0004.CurveTerms
import PerpUpG0004.HandoverJoined
import PerpUpG0004.HandoverMoney
import PerpUpG0004.LoaderAsked
import PerpUpG0004.LoaderCancelled
import PerpUpG0004.LoaderCurveJoined
import PerpUpG0004.LoaderCurveGoes
import PerpUpG0004.LoaderCurveSells
import PerpUpG0004.LpAsserted
import PerpUpG0004.LpDepositValue
import PerpUpG0004.LpFeesSettled
import PerpUpG0004.LpPayees
import PerpUpG0004.LpPayouts
import PerpUpG0004.LpRedeemValue
import PerpUpG0004.LpReserve
import PerpUpG0004.MarketUse
import PerpUpG0004.PriceBound
import PerpUpG0004.RegisterProposed
import PerpUpG0004.VerifierReads
import PerpUpG0004.VerifierTerms

/-!
Main statements of this line, written out in full. Each closes with the theorem that proves it, so a theorem that is renamed or
says less stops the build. `proof_definitions.tsv` keeps a hash of every definition of the proofs that these statements use,
because a definition can come to say less under an unchanged statement. The matcher's are in `MatcherStatements.lean`.
-/
set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.Statements

section
open PerpUpG0004.Loader
open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.CallFrame PerpUpG0004.Curve
open PerpUpG0004.CurveHandlers (curve_part signer_wrote time_ok wrote16)
open PerpUpG0004.CurvePlace (Offered)
open PerpUpG0004.ReservationProofs (copy_key)
open PerpUpG0004.CurveTerms
/-- An accepted opening writes the terms that were signed into the curve's record: coin, target, fees, leverage, price
    account and kind. The address of the record is that of an offer with these terms. -/
theorem opens_with_signed_terms {x : Instr} {t : SvmState} (b : x.Small) (sizes : SystemSizes x)
    (h : entrypoint ACC_MEM_LO x.state = .ok () t) (op : byteArrayRead x.data 0 = 0) :
    let curve := ((commitIx x.chain x.metas x.signers t).acctOrEmpty (x.key 1)).data
    curve.size = curveSize.toNat ∧ byteArrayReadPubkey curve Crv.mint.toNat = byteArrayReadPubkey x.data 1 ∧
      byteArrayReadU64 curve Crv.target.toNat = byteArrayReadU64 x.data 59 ∧
      byteArrayReadU64 curve Crv.feeBps.toNat = (byteArrayReadU16 x.data 67).toUInt64 ∧
      byteArrayReadU64 curve Crv.tradingFeeBps.toNat = (byteArrayReadU16 x.data 69).toUInt64 ∧
      byteArrayReadU64 curve Crv.leverage.toNat = (byteArrayRead x.data 71).toUInt64 ∧
      (byteArrayRead x.data 71 = 2 ∨ byteArrayRead x.data 71 = 3) ∧
      byteArrayReadPubkey curve Crv.priceKey.toNat = byteArrayReadPubkey x.data 72 ∧
      byteArrayRead curve Crv.kind.toNat = byteArrayRead x.data 104 ∧
      Offered (byteArrayReadPubkey x.data 1) (byteArrayReadU64 x.data 59) (byteArrayReadU16 x.data 67) (byteArrayReadU16 x.data 69) (byteArrayRead x.data 71) (byteArrayReadPubkey x.data 72) (byteArrayRead x.data 104)
        (byteArrayReadPubkey curve Crv.offer.toNat) ∧
      CurvePlace.Place x.program (byteArrayReadPubkey curve Crv.offer.toNat) [byteArrayRead x.data 33, byteArrayRead x.data 34]
        (x.key 1) :=
  PerpUpG0004.CurveTerms.opened_with_signed b sizes h op
end

section
open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Loader PerpUpG0004.Curve
open PerpUpG0004.CurveKeeps
/-- After an accepted opening and any number of accepted instructions of the Curve, each on the data that the one before left
    (`Passed`), the record still holds the terms that were signed, the kind among them. -/
theorem terms_stay_as_signed {x : Instr} {t : SvmState} {d : ByteArray} (b : x.Small) (sizes : CurveTerms.SystemSizes x)
    (h : entrypoint ACC_MEM_LO x.state = .ok () t) (op : byteArrayRead x.data 0 = 0)
    (later : Passed x.program (x.key 1) (dataLeft x t (x.key 1)) d) :
    byteArrayReadPubkey d Crv.mint.toNat = byteArrayReadPubkey x.data 1 ∧
      byteArrayReadU64 d Crv.target.toNat = byteArrayReadU64 x.data 59 ∧
      byteArrayReadU64 d Crv.feeBps.toNat = (byteArrayReadU16 x.data 67).toUInt64 ∧
      byteArrayReadU64 d Crv.tradingFeeBps.toNat = (byteArrayReadU16 x.data 69).toUInt64 ∧
      byteArrayReadU64 d Crv.leverage.toNat = (byteArrayRead x.data 71).toUInt64 ∧
      byteArrayReadPubkey d Crv.priceKey.toNat = byteArrayReadPubkey x.data 72 ∧
      byteArrayRead d Crv.kind.toNat = byteArrayRead x.data 104 :=
  PerpUpG0004.CurveKeeps.signed_terms_stay b sizes h op later
end

section
open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Loader PerpUpG0004.Curve
open PerpUpG0004.MarketUse (seeds)
open PerpUpG0004.CurveOnce
variable {t : SvmState} {x : Instr}
/-- An accepted reopening leaves every byte of the record from 240 to 687 as it was; the price account is among them. -/
theorem reopening_keeps_terms (b : x.Small) (h : entrypoint ACC_MEM_LO x.state = .ok () t) (op : byteArrayRead x.data 0 = 5) :
    ∀ o : UInt64, 240 ≤ o.toNat → o.toNat < 688 →
      t.readU8 (x.slot 0 + 88 + o) = byteArrayRead (x.account 0).data o.toNat :=
  PerpUpG0004.CurveOnce.reopen_keeps b h op
end

section
open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Verifier PerpUpG0004.VerifierReads
open PerpUpG0004.VerifierTerms
/-- At an accepted start the market has the margins of the leverage, and the price account, that the data name. -/
theorem market_has_named_leverage {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : assertGraduation arr data program s = .ok u t)
    (deep : 3000 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < 2 ^ 63)
    (list : s.stackSp.toNat ≤ arr.toNat ∧ arr.toNat + 104 ≤ 2 ^ 63) (at_ : s.stackSp.toNat ≤ data.toNat ∧ data.toNat + 281 ≤ 2 ^ 63)
    (account : ∀ i : UInt64, i = 1 ∨ i = 5 ∨ i = 7 →
      s.stackSp.toNat ≤ (s.readU64 (arr + 8 * i)).toNat ∧ (s.readU64 (arr + 8 * i)).toNat + 1000 ≤ 2 ^ 63) :
    let leverage := s.readU8 (data + Dat.leverage)
    let market := s.readU64 (arr + 8 * 5) + 88
    (leverage = 2 ∨ leverage = 3) ∧
      s.readU64 (market + Mkt.imBps) = Policy.marketImBps leverage.toUInt64 ∧
      s.readU64 (market + Mkt.mmBps) = Policy.marketMmBps leverage.toUInt64 ∧
      s.readU64 (s.readU64 (arr + 8 * 7) + 88 + Mtx.maxOi) = s.readU64 (market + Mkt.maxOi) ∧
      readPubkey s (s.readU64 (arr + 8 * 1) + 8) = readPubkey s (data + Dat.priceKey) :=
  PerpUpG0004.VerifierTerms.graduation_same h deep top list at_ account
end

section
open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Verifier PerpUpG0004.VerifierReads
open PerpUpG0004.VerifierTerms
/-- These data have the leverage and the price account of the curve's record. -/
theorem start_names_leverage_and_price {arr data out : UInt64} {u : Unit} {s t : SvmState} (h : Curve.graduationData arr data out s = .ok u t)
    (room : out.toNat + 1000 ≤ (s.readU64 (arr + 8 * 0)).toNat) (top : (s.readU64 (arr + 8 * 0)).toNat + 1000 < 2 ^ 64) :
    let c := s.readU64 (arr + 8 * 0) + 88
    t.readU8 (out + Dat.leverage) = s.readU8 (c + Curve.Crv.leverage) ∧
      readPubkey t (out + Dat.priceKey) = readPubkey s (c + Curve.Crv.priceKey) :=
  PerpUpG0004.VerifierTerms.data_terms h room top
end

section
open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Verifier PerpUpG0004.VerifierReads
open PerpUpG0004.VerifierTerms
/-- They have its trading fee and its target too. -/
theorem start_names_fee_and_target {arr data out : UInt64} {u : Unit} {s t : SvmState} (h : Curve.graduationData arr data out s = .ok u t)
    (room : out.toNat + 1000 ≤ (s.readU64 (arr + 8 * 0)).toNat) (top : (s.readU64 (arr + 8 * 0)).toNat + 1000 < 2 ^ 64) :
    let c := s.readU64 (arr + 8 * 0) + 88
    t.readU16 (out + Dat.tradingFeeBps) = s.readU16 (c + Curve.Crv.tradingFeeBps) ∧
      t.readU64 (out + Dat.target) = s.readU64 (c + Curve.Crv.target) :=
  PerpUpG0004.VerifierTerms.data_fee_target h room top
end

section
open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Verifier
open PerpUpG0004.VerifierReads
/-- At an accepted start the market has the trading fee that the data name, from 0.1 to 10 percent, and the pool the capital
    that they name. -/
theorem market_has_named_fee {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : assertGraduation arr data program s = .ok u t)
    (deep : 3000 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < 2 ^ 63)
    (list : s.stackSp.toNat ≤ arr.toNat ∧ arr.toNat + 112 ≤ 2 ^ 63) (at_ : s.stackSp.toNat ≤ data.toNat ∧ data.toNat + 240 ≤ 2 ^ 63)
    (market : s.stackSp.toNat ≤ (s.readU64 (arr + 8 * 5)).toNat ∧ (s.readU64 (arr + 8 * 5)).toNat + 1000 ≤ 2 ^ 63)
    (portfolio : s.stackSp.toNat ≤ (s.readU64 (arr + 8 * 6)).toNat ∧ (s.readU64 (arr + 8 * 6)).toNat + 1000 ≤ 2 ^ 63) :
    s.readU64 (s.readU64 (arr + 8 * 5) + 88 + Mkt.tradeFeeBps) = (s.readU16 (data + Dat.tradingFeeBps)).toUInt64 ∧
      10 ≤ (s.readU16 (data + Dat.tradingFeeBps)).toNat ∧ (s.readU16 (data + Dat.tradingFeeBps)).toNat ≤ 1000 ∧
      s.readU64 (s.readU64 (arr + 8 * 6) + 88 + Pfl.capital) = s.readU64 (data + Dat.capital) :=
  PerpUpG0004.VerifierReads.graduation_terms h deep top list at_ market portfolio
end

section
open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Curve
open PerpUpG0004.AddressSearch (key_bytes search_found)
open PerpUpG0004.LpAccounts (role)
open PerpUpG0004.MarketUse (seeds past64 decoded_is far_bytes)
open PerpUpG0004.CurvePlace
/-- An accepted opening found no data at the address of its record, and that address belongs to its terms. -/
theorem opens_at_own_place {arr data program : UInt64} {n : Nat} {u : Unit} {s t : SvmState} (h : openCurve arr data program s = .ok u t)
    (inp : Input s arr n) (big : 11 < n) (room : 1000 ≤ s.stackSp.toNat) (nd : Near s data) (ng : Near s program) :
    s.readU64 (s.readU64 (arr + 8 * 1) + 80) = 0 ∧
      ∃ offer, Offered (readPubkey s (data + 1)) (s.readU64 (data + 59)) (s.readU16 (data + 67)) (s.readU16 (data + 69)) (s.readU8 (data + 71)) (readPubkey s (data + 72))
        (s.readU8 (data + 104)) offer ∧
        Place (readPubkey s program) offer (s.readBytes (data + 33) 2) (readPubkey s (s.readU64 (arr + 8 * 1) + 8)) :=
  PerpUpG0004.CurvePlace.open_place h inp big room nd ng
end

section
open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Curve
open PerpUpG0004.AddressSearch (key_bytes search_found)
open PerpUpG0004.LpAccounts (role)
open PerpUpG0004.MarketUse (seeds past64 decoded_is far_bytes)
open PerpUpG0004.CurvePlace
/-- A second accepted opening with the same terms and number has the same address, and found it without data again. -/
theorem same_terms_same_place {arr data program arr' data' program' : UInt64} {n n' : Nat} {u u' : Unit} {s t s' t' : SvmState}
    (first : openCurve arr data program s = .ok u t) (i : Input s arr n) (big : 11 < n) (room : 1000 ≤ s.stackSp.toNat)
    (nd : Near s data) (ng : Near s program) (second : openCurve arr' data' program' s' = .ok u' t') (i' : Input s' arr' n')
    (big' : 11 < n') (room' : 1000 ≤ s'.stackSp.toNat) (nd' : Near s' data') (ng' : Near s' program')
    (one : readPubkey s' program' = readPubkey s program) (coin : readPubkey s' (data' + 1) = readPubkey s (data + 1))
    (target : s'.readU64 (data' + 59) = s.readU64 (data + 59)) (fee : s'.readU16 (data' + 67) = s.readU16 (data + 67))
    (trading : s'.readU16 (data' + 69) = s.readU16 (data + 69))
    (leverage : s'.readU8 (data' + 71) = s.readU8 (data + 71)) (price : readPubkey s' (data' + 72) = readPubkey s (data + 72))
    (kind : s'.readU8 (data' + 104) = s.readU8 (data + 104))
    (epoch : s'.readBytes (data' + 33) 2 = s.readBytes (data + 33) 2) :
    readPubkey s' (s'.readU64 (arr' + 8 * 1) + 8) = readPubkey s (s.readU64 (arr + 8 * 1) + 8) ∧
      s'.readU64 (s'.readU64 (arr' + 8 * 1) + 80) = 0 :=
  PerpUpG0004.CurvePlace.opens_once first i big room nd ng second i' big' room' nd' ng' one coin target fee trading leverage price kind epoch
end

section
open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.EntryProofs
open PerpUpG0004.AddressSearch (key_bytes search_found)
open PerpUpG0004.LpStored
open PerpUpG0004.LpAccounts (role nameOf)
open PerpUpG0004.CallFrame (stored64)
open PerpUpG0004.GraduationMoney (Blocks Accounts slot graduation_run)
open PerpUpG0004.MarketUse
/-- A market that was reserved for one curve starts that curve and no other, if different inputs give different addresses. -/
theorem market_starts_own_curve {arr data program arr' data' program' : UInt64} {u u' : Unit} {s t s' t' : SvmState}
    (reserved : reserveMarket arr data program s = .ok u t) (a : ReservationProofs.Ten s arr) (nd : Near s data)
    (ng : Near s program) (started : graduate arr' data' program' s' = .ok u' t') (e : Laid s' arr') (nd' : Near s' data')
    (ng' : Near s' program') (one : readPubkey s' program' = readPubkey s program) (market : nameOf s' arr' 12 = nameOf s arr 1)
    (pools : Apart (readPubkey s program) (seeds poolTag (nameOf s arr 5) (epochOf s (role s arr 5)))
      (seeds poolTag (nameOf s' arr' 24) (epochOf s' (role s' arr' 24))))
    (markets : ∀ P, At (readPubkey s program) (seeds poolTag (nameOf s arr 5) (epochOf s (role s arr 5))) P →
      Apart (readPubkey s program) (seeds marketTag P (u64ToLeBytes (s.readU64 (data + 1))))
        (seeds marketTag (nameOf s' arr' 1) (u64ToLeBytes (s'.readU64 (data' + reservationAt))))) :
    nameOf s' arr' 24 = nameOf s arr 5 ∧ epochOf s' (role s' arr' 24) = epochOf s (role s arr 5) ∧
      s'.readU64 (data' + reservationAt) = s.readU64 (data + 1) ∧ IsCurve s (role s arr 5) ∧ IsCurve s' (role s' arr' 24) :=
  PerpUpG0004.MarketUse.serves_own_curve reserved a nd ng started e nd' ng' one market pools markets
end

section
open PerpUpG0004.Loader
open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.CallFrame PerpUpG0004.Curve
open PerpUpG0004.CurveHandlers (curve_part signer_wrote time_ok wrote16)
open PerpUpG0004.CurvePlace (Offered)
open PerpUpG0004.ReservationProofs (copy_key)
open PerpUpG0004.CurveTerms
/-- An accepted opening was given the price account that it names, one of the price program for the same coin. -/
theorem opens_on_named_price {x : Instr} {t : SvmState} (b : x.Small) (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (op : byteArrayRead x.data 0 = 0) :
    x.key 13 = byteArrayReadPubkey x.data 72 ∧
      (x.account 13).owner = ⟨SOURCE_PROGRAM_0, SOURCE_PROGRAM_1, SOURCE_PROGRAM_2, SOURCE_PROGRAM_3⟩ ∧
      (x.account 13).data.size = sourceSize.toNat ∧
      byteArrayReadPubkey (x.account 13).data sourceCoin.toNat = byteArrayReadPubkey x.data 1 ∧
      ∃ (s : SvmState) (at_ : UInt64), Policy.recordDiff at_ s = .ok 0 s ∧
        ∀ o < (x.account 13).data.size, s.mem (at_ + UInt64.ofNat o) = byteArrayRead (x.account 13).data o :=
  PerpUpG0004.CurveTerms.opened_on_source b h op
end

section
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TypedRecord
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open PerpUpG0004.Price PerpUpG0004.PriceRuns PerpUpG0004.PriceStep PerpUpG0004.PriceSources PerpUpG0004.PriceFields
open PerpUpG0004.PriceInit
open PerpUpG0004.PriceBound
/-- Over every history of transactions a price account keeps its kind, its coin and its two sources. -/
theorem price_source_stays (dep : Deployment) {c c' : Chain} {es : List TxEntry} (reached : Reached entry dep c)
    (path : HistoryPath (EntryStep dep) c es c') {k : Pubkey} {a : ChainAcct} (get : c.accts k = some a)
    (own : a.owner = dep.progId) (lamports : a.lamports ≠ 0) {kind flags dec : UInt8} {unit : UInt64}
    {params : Params} {mint sourceA sourceB : Pubkey}
    (names : Names a.data kind flags dec unit params mint sourceA sourceB) :
    ∃ a', c'.accts k = some a' ∧ a'.owner = dep.progId ∧ a'.lamports ≠ 0 ∧
      Names a'.data kind flags dec unit params mint sourceA sourceB :=
  PerpUpG0004.PriceBound.names_stay dep reached path get own lamports names
end

section
open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Loader PerpUpG0004.Curve
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Spaced Lengths roomOf)
open PerpUpG0004.CurveHandlers (tradeWrites)
open PerpUpG0004.HandoverMoney (held)
open PerpUpG0004.Loader.Curve
variable {x : Instr}
/-- An accepted sale is one of an open curve. The calculated payment, out of reserve and pot, reaches the minimum that was signed, and
    the recorded reserve falls by the calculated amount. -/
theorem sale_pays_minimum (b : x.Small) {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (op : byteArrayRead x.data 0 = 3) : ∃ s arr, Laid x s arr 9 ∧ sell arr x.dataAt x.programAt s = .ok () t ∧
      let curve := s.readU64 (arr + 8 * 1)
      let c := curve + 88
      let shares := byteArrayReadU64 x.data 1
      let supply := s.readU64 (s.readU64 (arr + 8 * 2) + 88 + Mint.supply)
      let out := CurveHandlers.saleOut (s.readU8 (c + Crv.kind)) shares supply (s.readU64 (c + Crv.reserve))
        (s.readU64 (c + Crv.virtualQuote)) (s.readU64 (c + Crv.virtualShares))
      let fee := CurveHandlers.saleFee out (s.readU64 (c + Crv.feeBps))
      let part := if CurveRecord.Fair s curve then 0 else
        CurveRecord.partAmount (CurveRecord.potAfter s curve fee) shares supply (CurveRecord.issuedOf s curve)
      s.readU8 (s.readU64 (arr + 8 * 0) + 1) ≠ 0 ∧ s.readU8 (c + Crv.phase) = phaseOpen ∧
        ((out - fee).toNat + part.toNat = 0 → byteArrayRead x.data 17 = ACCEPT_ZERO) ∧
        (byteArrayReadU64 x.data 9).toNat ≤ (out - fee).toNat + part.toNat ∧
        (out - fee).toNat + fee.toNat = out.toNat ∧
        (t.readU64 (c + Crv.reserve)).toNat + out.toNat = (s.readU64 (c + Crv.reserve)).toNat ∧
        (CurveRecord.Remainder s curve → supply.toNat ≤ (CurveRecord.issuedOf s curve).toNat →
          CurveRecord.SaleBooks s t curve shares supply fee part) :=
  PerpUpG0004.Loader.Curve.sell_from_loader b h op
end

section
open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Loader PerpUpG0004.Curve
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Spaced Lengths roomOf)
open PerpUpG0004.CurveHandlers (tradeWrites)
open PerpUpG0004.HandoverMoney (held)
open PerpUpG0004.Loader.Curve
variable {x : Instr}
/-- An accepted reopening is one of a frozen curve and leaves it open, with its reserve. -/
theorem reopening_opens (b : x.Small) {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (op : byteArrayRead x.data 0 = 5) : ∃ s arr, Laid x s arr 1 ∧ reopen arr x.programAt s = .ok () t ∧
      let c := s.readU64 (arr + 8 * 0) + 88
      s.readU8 (c + Crv.phase) = phaseFrozen ∧ t.readU8 (c + Crv.phase) = phaseOpen ∧
        t.readU64 (c + Crv.reserve) = s.readU64 (c + Crv.reserve) :=
  PerpUpG0004.Loader.Curve.reopen_from_loader b h op
end

section
open PerpUpG0004.CurveModel
/-- In the model of the curve: ten minutes after it froze, one step opens it again, and everybody keeps what they hold. -/
theorem frozen_curve_can_open {target feeBps : Nat} {s : State} (h : Reachable target feeBps s)
    (hp : s.phase = .opened ∨ s.phase = .frozen) (hd : s.phase = .frozen → s.now - s.frozenAt ≥ 600) :
    ∃ n t, n ≤ 1 ∧ Steps n s t ∧ Reachable target feeBps t ∧ t.phase = .opened ∧ t.supply = s.supply ∧ t.held = s.held ∧
      (∀ signer k n, MayBurn s signer k n → MayBurn t signer k n) :=
  PerpUpG0004.CurveModel.opens h hp hd
end

section
open PerpUpG0004.CurveModel
/-- In the model: the holders of all shares, each with somebody who may burn them (`MayBurn`), can sell them all, one after the
    other. -/
theorem holders_can_sell_everything {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State}
    (h : Reachable target feeBps s) (hp : s.phase = .opened ∨ s.phase = .frozen)
    (hd : s.phase = .frozen → s.now - s.frozenAt ≥ 600) (accounts : List Nat) (hnd : accounts.Nodup) (sign dest : Nat → Nat)
    (hpos : ∀ k ∈ accounts, 0 < s.held k) (hburn : ∀ k ∈ accounts, MayBurn s (sign k) k (s.held k))
    (hsum : (accounts.map s.held).sum = s.supply) (hs0 : 0 < s.supply) :
    ∃ n t, n + 1 ≤ accounts.length + 1 ∧ Steps (n + 1) s t ∧ LastSale accounts sign dest n s t ∧ AtOpening t ∧
      (t.overtaken = false → AcceptsPurchase t) :=
  PerpUpG0004.CurveModel.th7_holders_can_empty_the_curve hv h hp hd accounts hnd sign dest hpos hburn hsum hs0
end

section
open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Loader PerpUpG0004.Curve
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Spaced Lengths roomOf)
open PerpUpG0004.CurveHandlers (tradeWrites)
open PerpUpG0004.HandoverMoney (held)
open PerpUpG0004.Loader.Curve
variable {x : Instr}
/-- In an accepted purchase price, fee and entry as calculated are together at most the highest payment that was signed, and the
    calculated shares at least the least number; the recorded reserve rises by the price. -/
theorem purchase_within_limits (b : x.Small) {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (op : byteArrayRead x.data 0 = 2) : ∃ s arr, Laid x s arr 10 ∧ buy arr x.dataAt x.programAt s = .ok () t ∧
      let curve := s.readU64 (arr + 8 * 1)
      let c := curve + 88
      let net := min (byteArrayReadU64 x.data 1) (s.readU64 (c + Crv.target) - s.readU64 (c + Crv.reserve))
      let minted := CurveHandlers.mintedAmount (s.readU8 (c + Crv.kind)) net (s.readU64 (c + Crv.virtualShares))
        (s.readU64 (c + Crv.virtualQuote))
      let fee := UInt64.ofNat ((net.toNat * (s.readU64 (c + Crv.feeBps)).toNat + BPS.toNat - 1) / BPS.toNat)
      let entry := CurveRecord.entryAmount s curve minted
      s.readU8 (s.readU64 (arr + 8 * 0) + 1) ≠ 0 ∧ s.readU8 (c + Crv.phase) = phaseOpen ∧ byteArrayReadU64 x.data 17 ≤ minted ∧
        net.toNat + (fee.toNat + entry.toNat) ≤ (byteArrayReadU64 x.data 9).toNat ∧
        (t.readU64 (c + Crv.reserve)).toNat = (s.readU64 (c + Crv.reserve)).toNat + net.toNat ∧
        (CurveRecord.Remainder s curve → CurveRecord.BuyBooks s t curve entry fee) :=
  PerpUpG0004.Loader.Curve.buy_from_loader b h op
end

section
open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Loader PerpUpG0004.Curve
open PerpUpG0004.TokenTakes PerpUpG0004.CurveBurns
open PerpUpG0004.Loader.Curve
open PerpUpG0003.Orders
open PerpUpG0004.CallFrame (Slots)
open PerpUpG0004.CallRules (Stable)
variable {x : Instr}
/-- A sale that meets `Selling` is accepted, for curves of both kinds: the curve is open, the seller signed and holds the shares, the
    curve issued at least as many, the accounts are what they stand for and hold what the record says, the carry is below five, the
    three token balances together are below `2 ^ 63`, and the minimum is met. The Token program answers as the runtime model's does. -/
theorem sale_is_accepted (b : x.Small) (c : Selling x) (answers : TokenAnswers x.answers) (burns : BurnAnswers x.answers) :
    ∃ t, entrypoint ACC_MEM_LO x.state = .ok () t :=
  PerpUpG0004.Loader.Curve.sell_goes_through b c answers burns
/-- A reopening that meets `Reopening` is accepted, whoever asks for it: the record is a curve's at its own address and writable, and
    the curve has been frozen for ten minutes, by times that fit. The curve is open afterwards. -/
theorem reopening_is_accepted (b : x.Small) (c : Reopening x) :
    ∃ t, entrypoint ACC_MEM_LO x.state = .ok () t ∧ t.readU8 (x.slot 0 + 88 + Crv.phase) = phaseOpen :=
  PerpUpG0004.Loader.Curve.reopen_goes_through b c
/-- In a fair launch an accepted purchase that orders `net` base units into the reserve orders the mint of `net * 200` shares, for the
    first buyer and for the last. The product is one of 64-bit numbers, so it is two hundred times `net` if that fits in 64 bits. -/
theorem fair_launch_one_price (b : x.Small) {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok () t) (op : byteArrayRead x.data 0 = 2) :
    ∃ s arr, Laid x s arr 10 ∧ buy arr x.dataAt x.programAt s = .ok () t ∧
      let P := fun i : UInt64 => s.readU64 (arr + 8 * i)
      let c := P 1 + 88
      let net := min (byteArrayReadU64 x.data 1) (s.readU64 (c + Crv.target) - s.readU64 (c + Crv.reserve))
      let minted := CurveHandlers.mintedAmount (s.readU8 (c + Crv.kind)) net (s.readU64 (c + Crv.virtualShares)) (s.readU64 (c + Crv.virtualQuote))
      let fee := UInt64.ofNat ((net.toNat * (s.readU64 (c + Crv.feeBps)).toNat + BPS.toNat - 1) / BPS.toNat)
      let entry := CurveRecord.entryAmount s (P 1) minted
      Makes ((CurveHandlers.purchase P net (fee + entry) minted).map (Stable (Slots s arr 10) s)) (buy arr x.dataAt x.programAt) s ∧
        (CurveRecord.Fair s (P 1) → minted = net * 200 ∧ (net.toNat * 200 < 2 ^ 64 → minted.toNat = net.toNat * 200)) ∧
        byteArrayReadU64 x.data 17 ≤ minted ∧ (t.readU64 (c + Crv.reserve)).toNat = (s.readU64 (c + Crv.reserve)).toNat + net.toNat :=
  PerpUpG0004.Loader.Curve.fair_purchase b h op
/-- In a fair launch an accepted sale of `200 n` shares, if that fits in 64 bits and they are not all shares, orders their burn and the
    payment of `n` less the fee of the sale. -/
theorem fair_launch_sale (b : x.Small) {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok () t) (op : byteArrayRead x.data 0 = 3) (n : UInt64)
    (bought : byteArrayReadU64 x.data 1 = n * 200) (fits : n.toNat * 200 < 2 ^ 64) :
    ∃ s arr, Laid x s arr 9 ∧ sell arr x.dataAt x.programAt s = .ok () t ∧
      let P := fun i : UInt64 => s.readU64 (arr + 8 * i)
      let c := P 1 + 88
      let fee := CurveHandlers.saleFee n (s.readU64 (c + Crv.feeBps))
      CurveRecord.Fair s (P 1) → byteArrayReadU64 x.data 1 ≠ s.readU64 (P 2 + 88 + Mint.supply) →
        Makes ((CurveHandlers.sale P (n * 200) (n - fee) fee 0).map (Stable (Slots s arr 9) s)) (sell arr x.dataAt x.programAt) s ∧
          (t.readU64 (c + Crv.reserve)).toNat + n.toNat = (s.readU64 (c + Crv.reserve)).toNat ∧
          (byteArrayReadU64 x.data 9).toNat ≤ (n - fee).toNat ∧ (n - fee).toNat + fee.toNat = n.toNat ∧
          fee.toNat ≤ (n.toNat * (s.readU64 (c + Crv.feeBps)).toNat + 9999) / 10000 :=
  PerpUpG0004.Loader.Curve.fair_sale b h op n bought fits
end

section
open PerpUpG0004.CurveModel
/-- In the model of the curve: equal money buys equal shares at equal cost in any two states of fair launches with one fee. -/
theorem fair_launch_equal_money {target feeBps other : Nat} (hv : ValidTerms target feeBps) (hw : ValidTerms other feeBps)
    {s t : State} (h : Reachable target feeBps s) (g : Reachable other feeBps t) (hs : s.fair = true) (ht : t.fair = true) (n : Nat) :
    buyShares s n = buyShares t n ∧ buyCost s n = buyCost t n :=
  PerpUpG0004.CurveModel.fair_equal_money_equal_shares hv hw h g hs ht n
/-- In the model, in every reachable open or frozen state of a fair launch with valid terms: `200 n` shares are worth exactly `n` of
    the reserve, and at least `n` if they are all shares. Who bought them, and when, makes no difference. -/
theorem fair_launch_money_back {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State} (h : Reachable target feeBps s)
    (hk : s.fair = true) (hp : s.phase = .opened ∨ s.phase = .frozen) (n : Nat) :
    n ≤ saleOut s (fairShares * n) ∧ (fairShares * n ≠ s.supply → saleOut s (fairShares * n) = n) :=
  PerpUpG0004.CurveModel.fair_money_comes_back hv h hk hp n
end

section
open PerpUpG0004.CallFrame (Spaced Lengths)
open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Curve
open PerpUpG0004.GraduationMoney (still still_keeps still_sized row_account row_apart row_beside)
open PerpUpG0004.HandoverMoney
/-- An accepted handover moves the whole reserve, and the buffer that the curve collected. -/
theorem handover_moves_reserve {space : UInt64 → Nat} {arr data program : UInt64} {u : Unit} {s t : SvmState}
    (h : handover arr data program s = .ok u t)
    (p : Paying s arr) (room : 101000 ≤ s.stackSp.toNat) (spaced : Spaced space s arr 15) (lens : Lengths space s arr 15)
    (others : ∀ j ∈ written, readPubkey s (nth s arr 0 + 8) ≠ readPubkey s (nth s arr j + 8)) :
    let c := nth s arr 0 + 88
    let extra := extraOf s arr
    extra.toNat = min (min (CurveRecord.at_ s (nth s arr 0) Crv.pot + CurveRecord.at_ s (nth s arr 0) Crv.poolPart)
        (capitalNat s (nth s arr 0))) ((supplyAt s (nth s arr 6)).toNat - (s.readU64 (c + Crv.target)).toNat) ∧
      (s.readU64 (c + Crv.target)).toNat ≤ (supplyAt s (nth s arr 6)).toNat ∧
      (held t (nth s arr 7)).toNat = (s.readU64 (c + Crv.reserve)).toNat + extra.toNat ∧
      (held t (nth s arr 4)).toNat + (s.readU64 (c + Crv.reserve)).toNat = (held s (nth s arr 4)).toNat ∧
      (held t (nth s arr 8)).toNat + extra.toNat = CurveRecord.kept s (nth s arr 0) ∧
      (held t (nth s arr 5)).toNat + CurveRecord.kept s (nth s arr 0) = (held s (nth s arr 5)).toNat ∧
      supplyAt t (nth s arr 6) = supplyAt s (nth s arr 6) ∧ Paid s t (nth s arr 0) extra :=
  PerpUpG0004.HandoverMoney.handover_conserves h p room spaced lens others
end

section
open PerpUpG0004.EntryProofs (Start)
open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.CallFrame PerpUpG0004.GraduationMoney
open PerpUpG0004.GraduationProofs (held)
open PerpUpG0004.HandoverMoney (nth written Paying supplyAt)
open PerpUpG0004.Curve (handover Tok.amount Mint.supply tokenSize mintSize Crv.target Crv.reserve Crv.pot Crv.poolPart curveSize)
open PerpUpG0004.Wrapper (callHandover tokenAmount Mkt.buffer Pfl.capital)
open PerpUpG0004.HandoverJoined
/-- From the entry to the end of an accepted start, the reserve becomes the capital of the pool's portfolio. -/
theorem start_gives_reserve_to_pool {arr data program ctx values clock c ix id arr' : UInt64} {space : UInt64 → Nat} {s n a t x y : SvmState}
    (r : Cut arr data program ctx values clock c s n a t) (e : Start s arr) (lens : Recorded s arr 29) (who : Parties s arr)
    (ran : Ran arr data n a arr' ix id space x y) :
    let crv := s.readU64 (arr + 8 * 24)
    let R := s.readU64 (crv + 88 + Crv.reserve)
    let K := CurveRecord.kept s crv
    let X := min (min (CurveRecord.at_ s crv Crv.pot + CurveRecord.at_ s crv Crv.poolPart) (PerpUpG0004.HandoverMoney.capitalNat s crv))
      ((held s arr 9 Mint.supply).toNat - (s.readU64 (crv + 88 + Crv.target)).toNat)
    (s.readU64 (crv + 88 + Crv.target)).toNat ≤ (held s arr 9 Mint.supply).toNat ∧
      (later s t arr 25 tokenAmount).toNat + R.toNat = (held s arr 25 tokenAmount).toNat ∧
      (later s t arr 26 tokenAmount).toNat + K = (held s arr 26 tokenAmount).toNat ∧
      later s t arr 9 Mint.supply = held s arr 9 Mint.supply ∧
      s.readU64 (s.readU64 (arr + 8 * 8) + 80) = 0 ∧ s.readU64 (s.readU64 (arr + 8 * 19) + 80) = 0 ∧
      (later s a arr 8 tokenAmount).toNat = R.toNat + X ∧ (later s a arr 19 tokenAmount).toNat + X = K ∧
      later s t arr 19 tokenAmount = 0 ∧
      later s t arr 11 tokenAmount = held s arr 11 tokenAmount + (later s a arr 8 tokenAmount + later s a arr 19 tokenAmount) ∧
      (later s t arr 15 Pfl.capital).toNat = R.toNat + X ∧
      later s t arr 12 Mkt.buffer = later s a arr 12 Mkt.buffer + later s a arr 19 tokenAmount :=
  PerpUpG0004.HandoverJoined.graduate_joined r e lens who ran
end

section
open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Loader PerpUpG0004.Curve
open PerpUpG0004.MarketUse (seeds)
open PerpUpG0004.CurveOnce
/-- Over an unbroken history a curve hands over at most once. -/
theorem hands_over_at_most_once {program key : Pubkey} {p q : Option UInt8} {h f : Nat} (l : Lived program key p q h f) :
    h ≤ 1 ∧ f ≤ 1 ∧ (h = 1 → q = some phaseHandover ∨ q = some phaseGraduated) ∧ (f = 1 → q = some phaseGraduated) :=
  PerpUpG0004.CurveOnce.hands_over_once l
end

section
open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0004.Wrapper PerpUpG0004.LpExecuted PerpUpG0004.LpExecuteSteps
open PerpUpG0004.LpRedeemed (paidTo askedFor)
open PerpUpG0004.LpFeesSettled (capitalOf)
open PerpUpG0004.LpAccounts (role held)
open PerpUpG0004.LpFigures (supplyOf marginOf initialOf Figures Calm)
open PerpUpG0004.LpReturned (Returned)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.LpFeeCalls (acct)
open PerpUpG0003.Steps (Makes)
open PerpUpG0004.CallFrame (Same Beside)
open PerpUpG0003.Payment (Account)
open PerpUpG0004.LpRedeemValue
variable {s : SvmState} {arr reserve drop : UInt64} {g : Plan}
/-- A redemption pays at most the capital, and the equity covers the payment with the initial margin, and the payment with the reserve,
    each on its own. -/
theorem redemption_paid_from_free (n : Numbers s arr g reserve drop) (pays : g.out.pay ≠ 0) :
    g.out.pay.toNat ≤ (capitalOf g.values (role s arr 4)).toNat ∧
      g.out.pay.toNat + (initialOf g.values (role s arr)).toNat ≤ (equityOf g.values (role s arr)).toNat ∧
      g.out.pay.toNat + reserve.toNat ≤ (equityOf g.values (role s arr)).toNat :=
  PerpUpG0004.LpRedeemValue.paid_from_free n pays
end

section
open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0004.Wrapper PerpUpG0004.LpExecuted PerpUpG0004.LpExecuteSteps
open PerpUpG0004.LpRedeemed (paidTo askedFor)
open PerpUpG0004.LpFeesSettled (capitalOf)
open PerpUpG0004.LpAccounts (role held)
open PerpUpG0004.LpFigures (supplyOf marginOf initialOf Figures Calm)
open PerpUpG0004.LpReturned (Returned)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.LpFeeCalls (acct)
open PerpUpG0003.Steps (Makes)
open PerpUpG0004.CallFrame (Same Beside)
open PerpUpG0003.Payment (Account)
open PerpUpG0004.LpRedeemValue
variable {s : SvmState} {arr profit reserve drop : UInt64} {g : Plan}
/-- It keeps the signed bounds, in proportion to the part that was burned. -/
theorem redemption_within_signed (w : Worth s arr g profit reserve drop) :
    (s.readU64 (role s arr 13 + 88 + Req.minOut)).toNat * g.out.burned.toNat ≤ g.out.pay.toNat * (askedFor s arr).toNat ∧
      (forfeitOf g.out.burned (equityOf g.values (role s arr)) profit (supplyOf s (role s arr))).toNat * (askedFor s arr).toNat ≤
        (s.readU64 (role s arr 13 + 88 + Req.maxForfeit)).toNat * g.out.burned.toNat ∧
      (g.out.pay = 0 → flagsOf s arr &&& 1 ≠ 0) ∧ (g.out.burned < askedFor s arr → flagsOf s arr &&& 2 ≠ 0) :=
  PerpUpG0004.LpRedeemValue.signed_bounds w
end

section
open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Wrapper PerpUpG0004.LpRedeemValue PerpUpG0004.LpExecuted
open PerpUpG0004.LpFigures (Reading marginOf)
open PerpUpG0004.LpFeeCalls (acct)
open PerpUpG0004.LpFeesSettled (capitalOf)
open PerpUpG0004.LpRedeemed (askedFor)
open PerpUpG0004.LpAccounts (role)
open PerpUpG0003.Payment (Account)
open PerpUpG0004.LpReserve
variable {room : UInt64 → Nat} {s t : SvmState} {arr profit reserve drop : UInt64} {g : Plan}
/-- After a payment the pool still has the reserve for its open positions. -/
theorem reserve_stays (i : PerpUpG0003.Payment.Input s arr 19) (w : Worth s arr g profit reserve drop) (x : Executed room s t arr g)
    (n : Numbers s arr g reserve drop) (pays : g.out.pay ≠ 0) :
    let d := role s arr 3 + 88
    let long := g.values.readU64 (d + Mkt.oiLong)
    let short := g.values.readU64 (d + Mkt.oiShort)
    let mark := (g.values.readU64 (d + Mkt.markPrice)).toNat
    reserve.toNat ≤ leftOf s t arr g ∧
      (∃ value, Reading positionValue s g.values (arr + 8) value ∧
        333 * value.toNat ≤ 100 * leftOf s t arr g) ∧
      (Active s g.values arr → long ≠ 0 ∨ short ≠ 0 →
        4 * (max long.toNat short.toNat * mark) ≤ leftOf s t arr g * 1000000 ∧
          5 * ((g.values.readU64 (d + Mkt.maxOi)).toNat * mark) ≤ 2 * (leftOf s t arr g * 1000000) ∧
          1025642 ≤ leftOf s t arr g) :=
  PerpUpG0004.LpReserve.reserve_left i w x n pays
end

section
open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Wrapper PerpUpG0004.LpRedeemValue PerpUpG0004.LpExecuted
open PerpUpG0004.LpFigures (Reading marginOf)
open PerpUpG0004.LpFeeCalls (acct)
open PerpUpG0004.LpFeesSettled (capitalOf)
open PerpUpG0004.LpRedeemed (askedFor)
open PerpUpG0004.LpAccounts (role)
open PerpUpG0003.Payment (Account)
open PerpUpG0004.LpReserve
variable {s : SvmState} {arr profit reserve drop : UInt64} {g : Plan}
/-- Without open positions there is no reserve. -/
theorem no_positions_no_reserve (i : PerpUpG0003.Payment.Input s arr 19) (w : Worth s arr g profit reserve drop)
    (long : g.values.readU64 (role s arr 3 + 88 + Mkt.oiLong) = 0) (short : g.values.readU64 (role s arr 3 + 88 + Mkt.oiShort) = 0)
    (flat : Flat g.values (role s arr 4)) : reserve = 0 :=
  PerpUpG0004.LpReserve.no_reserve i w long short flat
end

section
open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls PerpUpG0004.LpFeesSettled PerpUpG0004.LpPoolBlock PerpUpG0004.LpStages
open PerpUpG0004.LpRedeemSteps PerpUpG0004.LpRequestSteps PerpUpG0004.LpPassing PerpUpG0004.LpTerminal
open PerpUpG0004.LpAccounts (role held name_at byte_at usable_moved nameOf)
open PerpUpG0004.LpFigures (supplyOf marginOf Calm Pending)
open PerpUpG0004.LpRequested (Apart entry_near block_back)
open PerpUpG0004.LpCancelled (Words)
open PerpUpG0004.LpExecuted (valued priced_split)
open PerpUpG0004.LpExecuteSteps (ByUser bind_load64)
open PerpUpG0004.LpPayees (paying Owes pass_acc)
open PerpUpG0004.LpTokens (Exact Placement Alone mint_moves)
open PerpUpG0004.LpDepositSteps
open PerpUpG0004.CallFrame (Housed Same Spaced Lengths)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.LpDepositValue
variable {s t : SvmState} {arr program : UInt64}
/-- A deposit does not lower what a share is worth at the values that it used. -/
theorem deposit_does_not_dilute {g : Plan (amountOf s arr)} (d : Deposited s t arr program g) (n : g.out.minted ≠ 0) :
    ∃ clock v z, readPriced (arr + 8) v clock g.values = .ok () z ∧ Priced s g.values arr clock v z g.out ∧
      (supplyOf t (role s arr)).toNat = (supplyOf s (role s arr)).toNat + g.out.minted.toNat ∧
      (z.readU64 (v + PoolVal.equity)).toNat * (supplyOf t (role s arr)).toNat ≤
        ((z.readU64 (v + PoolVal.equity)).toNat + g.out.cost.toNat) * (supplyOf s (role s arr)).toNat ∧
      let V := (z.readU64 (v + PoolVal.equity)).toNat + (z.readU64 (v + PoolVal.profit)).toNat +
        ((z.readU64 (v + PoolVal.buffer)).toNat + (z.readU64 (v + PoolVal.rise)).toNat)
      V * (supplyOf t (role s arr)).toNat ≤ (V + g.out.cost.toNat) * (supplyOf s (role s arr)).toNat :=
  PerpUpG0004.LpDepositValue.joined_no_dilution d n
end

section
open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0004.Wrapper PerpUpG0004.LpExecuted PerpUpG0004.LpExecuteSteps
open PerpUpG0004.LpRedeemed (paidTo askedFor)
open PerpUpG0004.LpFeesSettled (capitalOf)
open PerpUpG0004.LpAccounts (role held)
open PerpUpG0004.LpFigures (supplyOf marginOf initialOf Figures Calm)
open PerpUpG0004.LpReturned (Returned)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.LpFeeCalls (acct)
open PerpUpG0003.Steps (Makes)
open PerpUpG0004.CallFrame (Same Beside)
open PerpUpG0003.Payment (Account)
open PerpUpG0004.LpRedeemValue
variable {room : UInt64 → Nat} {s t : SvmState} {arr reserve drop : UInt64} {g : Plan}
/-- A redemption does not lower the equity for each remaining share, with the margin as it was before. -/
theorem redemption_does_not_dilute (x : Executed room s t arr g) (n : Numbers s arr g reserve drop) :
    (equityOf g.values (role s arr)).toNat * (supplyOf t (role s arr)).toNat ≤
      ((capitalOf t (role s arr 4)).toNat + (marginOf g.values (role s arr)).toNat) * (supplyOf s (role s arr)).toNat :=
  PerpUpG0004.LpRedeemValue.no_dilution x n
end

section
open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0004.Wrapper PerpUpG0004.LpExecuted PerpUpG0004.LpExecuteSteps
open PerpUpG0004.LpRedeemed (paidTo askedFor)
open PerpUpG0004.LpFeesSettled (capitalOf)
open PerpUpG0004.LpAccounts (role held)
open PerpUpG0004.LpFigures (supplyOf marginOf initialOf Figures Calm)
open PerpUpG0004.LpReturned (Returned)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.LpFeeCalls (acct)
open PerpUpG0003.Steps (Makes)
open PerpUpG0004.CallFrame (Same Beside)
open PerpUpG0003.Payment (Account)
open PerpUpG0004.LpRedeemValue
variable {room : UInt64 → Nat} {s t : SvmState} {arr reserve drop : UInt64} {g : Plan}
/-- The same at the least favourable price that the redemption looked at. -/
theorem redemption_does_not_dilute_at_look (x : Executed room s t arr g) (n : Numbers s arr g reserve drop) :
    ((equityOf g.values (role s arr)).toNat - drop.toNat) * (supplyOf t (role s arr)).toNat ≤
      ((capitalOf t (role s arr 4)).toNat + (marginOf g.values (role s arr)).toNat - drop.toNat) * (supplyOf s (role s arr)).toNat :=
  PerpUpG0004.LpRedeemValue.no_dilution_at_look x n
end

section
open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpSteps
open PerpUpG0004.LpFeeCalls PerpUpG0004.LpAccounts
open PerpUpG0004.CallRules (KeyApart AddressOf Steady steady_data address_same)
open PerpUpG0004.CallFrame (Housed Sized Beside Same)
open PerpUpG0004.LpFeesSettled
variable {big : UInt64 → Nat} {s t : SvmState} {block : UInt64}
/-- A settlement of fees that found a carry below 10,000 divides exactly what it took: the pool's part, the protocol's part and the
    carried rest. -/
theorem fees_divided_exactly (h : Accepted big s t block) (small : (carryAt s block).toNat < 10000) :
    let W := (rewardOf s block).toNat
    let c := (carryAt s block).toNat
    let pool := acct s block Blk.pool + 88
    (poolPart s block).toNat = LpModel.lpPart W c ∧ (poolPart s block).toNat + (treasuryPart s block).toNat = W ∧
      (t.readU64 (pool + Pool.treasuryHeld)).toNat = (s.readU64 (pool + Pool.treasuryHeld)).toNat + (W - LpModel.lpPart W c) ∧
      (t.readU64 (pool + Pool.feeCarry)).toNat = LpModel.carryOf W c ∧ (t.readU64 (pool + Pool.feeCarry)).toNat < 10000 :=
  PerpUpG0004.LpFeesSettled.settle_exact h small
end

section
open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls PerpUpG0004.LpFeesSettled PerpUpG0004.LpPoolBlock PerpUpG0004.LpStages
open PerpUpG0004.LpRedeemSteps PerpUpG0004.LpExecuteSteps
open PerpUpG0004.LpAccounts (role nameOf)
open PerpUpG0004.LpRedeemed (askedFor giving paidTo)
open PerpUpG0004.LpExecuted (backOf)
open PerpUpG0004.LpDepositValue (amountOf userOf)
open PerpUpG0004.LpPayees (Owes)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Spaced Lengths)
open PerpUpG0004.LpPayouts
variable {room : UInt64 → Nat} {s t : SvmState} {arr data program : UInt64}
/-- Each instruction that pays a user orders its payments only to an account of the entitled person, or records them as owed to that
    person. That what is paid and owed is settled so at the end is said where the paid accounts are distinct (`Distinct`). -/
theorem payout_paid_or_owed (p : Paying) (h : p.Premises room s arr data program) : ∃ g : p.Plan s arr,
    Runs ((p.payments s arr data g).calls s (p.person s arr))
      (fun t => p.Done room s t arr data program g ∧
        (p.Distinct s arr → Settled s t (p.person s arr) (p.payments s arr data g)))
      (p.run arr data program) s :=
  PerpUpG0004.LpPayouts.paid_or_owed p h
end

section
open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls PerpUpG0004.LpFeesSettled PerpUpG0004.LpPoolBlock PerpUpG0004.LpStages
open PerpUpG0004.LpRedeemSteps PerpUpG0004.LpRequestSteps PerpUpG0004.LpPassing PerpUpG0004.LpCancelled PerpUpG0004.LpTerminal
open PerpUpG0004.LpAccounts (role name_at byte_at usable_moved nameOf)
open PerpUpG0004.LpFigures (valuing)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Housed Same Spaced Lengths Slots housed_slots)
open PerpUpG0004.LpPayees
variable {arr program : UInt64} {s : SvmState}
/-- Collecting a receipt orders only payments to the person that it names. -/
theorem receipt_pays_its_owner (i : Input s arr 10) (own : Near s program) (stack : 4096 ≤ s.stackSp.toNat) :
    let a := role s arr
    let user := readPubkey s (a 2 + 88 + Req.user)
    Runs (paying s user ⟨a 9, a 3, a 7, a 5, a 1, s.readU64 (a 2 + 88 + Req.owedQuote)⟩ ++
        paying s user ⟨a 9, a 4, a 8, a 6, a 1, s.readU64 (a 2 + 88 + Req.owedShares)⟩)
      (fun t => RequestCollected s t a program) (collectRequest arr program) s :=
  PerpUpG0004.LpPayees.receipt_orders i own stack
end

section
open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls PerpUpG0004.LpFeesSettled PerpUpG0004.LpPoolBlock PerpUpG0004.LpStages
open PerpUpG0004.LpRedeemSteps PerpUpG0004.LpRequestSteps PerpUpG0004.LpPassing PerpUpG0004.LpCancelled PerpUpG0004.LpTerminal
open PerpUpG0004.LpAccounts (role name_at byte_at usable_moved nameOf)
open PerpUpG0004.LpFigures (valuing)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Housed Same Spaced Lengths Slots housed_slots)
open PerpUpG0004.LpPayees
variable {arr program : UInt64} {s : SvmState}
/-- Cancelling a request orders only the return to the person who made it; what cannot be sent stays owed. -/
theorem cancellation_pays_its_owner (i : Input s arr 10) (own : Near s program) (stack : 4096 ≤ s.stackSp.toNat) :
    ∃ owed, (owed = 0 ∨ owed = s.readU64 (role s arr 4 + 88 + Req.amount)) ∧
      Runs (paying s (readPubkey s (role s arr 4 + 88 + Req.user)) ⟨role s arr 9, role s arr 6, role s arr 8, role s arr 7,
          role s arr 1, s.readU64 (role s arr 4 + 88 + Req.amount) - owed⟩)
        (fun t => RequestCancelled s t arr program owed) (cancelLpRequest arr program) s :=
  PerpUpG0004.LpPayees.cancel_orders i own stack
end

section
open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0004.Loader PerpUpG0004.Wrapper PerpUpG0004.LpSteps PerpUpG0004.LpAsked PerpUpG0004.TokenTakes
open PerpUpG0004.Loader.Wrapper
open LeanSVM.Verify.CpiCallerFrame LeanSVM.Verify.CallAccepted
variable {x : Instr}
/-- A holder's request for a redemption that meets `Asks` is accepted and stands as it was asked for. -/
theorem request_is_accepted (b : x.Small) {bump : UInt8} (c : Asks x bump) (policy : CpiPolicyNested x.program x.answers) :
    ∃ t, entrypoint ACC_MEM_LO x.state = .ok () t ∧
      Filed t (x.slot 4) kindRedemption.toUInt8 (byteArrayRead x.data 17) (byteArrayReadU32 x.data 18) (x.key 1) (x.key 0)
        (x.key 6) (x.key 5) (byteArrayReadU64 x.data 1) (byteArrayReadU64 x.data 9) (byteArrayReadU64 x.data 22) :=
  PerpUpG0004.Loader.Wrapper.request_goes_through b c policy
/-- A cancellation of a waiting redemption that meets `Cancels`, signed by its owner, is accepted. Afterwards the
    request's owner field, current length and first 104 data bytes are zero (`Closed`), with no conclusion about its lamports. -/
theorem cancellation_is_accepted (b : x.Small) {amount : UInt64} (c : Cancels x amount) (answers : TokenAnswers x.answers) :
    ∃ t, entrypoint ACC_MEM_LO x.state = .ok () t ∧ PerpUpG0004.LpSteps.Closed t (x.slot 4) :=
  PerpUpG0004.Loader.Wrapper.cancel_goes_through b c answers
end

section
open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Register PerpUpG0004.RegisterSteps
open PerpUpG0004.RegisterProposed
/-- The check of a proposed release passes only if each of its programs, with the code account given for it, has no upgrade authority, and
    it writes nothing but the hashes of what it found. That the code is the one that was published is not part of it. -/
theorem release_names_frozen_programs {arr ctx : UInt64} {n : Nat} {u : Unit} {s t : SvmState} (h : checkPrograms arr ctx s = .ok u t) (inp : Input s arr n)
    (off : ctx.toNat + 256 ≤ arr.toNat) (low : s.stackSp.toNat ≤ ctx.toNat) (room : 728 ≤ s.stackSp.toNat)
    (few : 15 + 2 * (s.readU64 (ctx + Ctx.count)).toNat ≤ n) :
    Programs s arr (s.readU64 (ctx + Ctx.program)) (s.readU64 (ctx + Ctx.count)) ∧
      Moved s.stackSp.toNat 728 (Digests ctx) s t :=
  PerpUpG0004.RegisterProposed.programs_ok h inp off low room few
end

section
open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Register PerpUpG0004.RegisterSteps
open PerpUpG0004.RegisterProposed
/-- A program that passes as frozen has no upgrade authority. -/
theorem frozen_program_has_no_authority {prog pd out : UInt64} {u : Unit} {s t : SvmState} (h : frozenProgram prog pd out s = .ok u t)
    (room : 104 ≤ s.stackSp.toNat) (a : Account prog) (b : Account pd) (low : s.stackSp.toNat ≤ out.toNat)
    (high : out.toNat + 32 ≤ ACC_MEM_LO.toNat) : Frozen s prog pd ∧ Moved s.stackSp.toNat 104 (At out) s t :=
  PerpUpG0004.RegisterProposed.frozen_ok h room a b low high
end

section
open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.MarketClosing (Handed)
open PerpUpG0004.LpPoolBlock (coreProgram)
open PerpUpG0004.LpFounded (dex)
open Percolator (Rec.Market Rec.Portfolio Rec.Leg SIDE_LONG)
open Percolator.Core.Audit (positionIn noPosition sideUnits sideContracts)
open Percolator.Core.Audit.Positions (contracts)
open PerpUpG0004.LpAsserted
variable {s t : SvmState} {u : Unit} {portfolio market data : UInt64} {dp dm : ByteArray}
/-- An accepted assertion found the portfolio and the market as the data say, and changed nothing. -/
theorem assertion_holds (h : assertPortfolio portfolio market data s = .ok u t) (a : Account portfolio)
    (p : Shown dp s portfolio) (m : Shown dm s market) :
    t = s ∧ Portfolio s portfolio dp ∧ Market s market dm (s.readU64 (data + Said.marketId)) ∧
      ∃ l, PositionOf dp (readPubkey s (market + 8)) (s.readU64 (data + Said.marketId)) l ∧
        Holds s data (Rec.Portfolio.readBytes dp) (Rec.Market.readBytes dm) l :=
  PerpUpG0004.LpAsserted.accepted_holds h a p m
end

end PerpUpG0004.Statements
