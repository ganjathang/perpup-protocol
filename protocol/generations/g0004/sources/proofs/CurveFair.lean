/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Purchases and sales in a fair launch, with the amounts that the Curve orders. An accepted purchase that orders `n` base units
  into the reserve orders the mint of `200 n` shares, as a product of 64-bit numbers: two hundred for every unit if `200 n` fits in
  64 bits. An accepted sale of `200 n` shares, if that fits in 64 bits and they are not all shares, orders their burn and the payment
  of `n` less the fee. The run is accepted only if each order returns success. That the Token
  program then moves, mints and burns these amounts is its own part.
-/
import PerpUpG0004.CurveModel
import PerpUpG0004.LoaderCurveJoined

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.Loader.Curve

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Loader PerpUpG0004.Curve
open PerpUpG0004.CallFrame (Slots)
open PerpUpG0004.CallRules (Stable)

variable {x : Instr}

/-- **Equal money buys equal shares.** An accepted purchase made the orders of `purchase` and no other calls: `net` out of the
    buyer's account into the curve's escrow, fee and entry into the fee escrow, and the mint of `minted` shares to the account
    given. In a fair launch `minted` is `net * 200`, whoever came before and however full the curve is; it is a number of 64 bits, so
    it is two hundred times `net` if that fits. The recorded reserve rose by `net`, and `minted` reaches the minimum that the buyer
    named. -/
theorem fair_purchase (b : x.Small) {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok () t) (op : byteArrayRead x.data 0 = 2) :
    ∃ s arr, Laid x s arr 10 ∧ buy arr x.dataAt x.programAt s = .ok () t ∧
      let P := fun i : UInt64 => s.readU64 (arr + 8 * i)
      let c := P 1 + 88
      let net := min (byteArrayReadU64 x.data 1) (s.readU64 (c + Crv.target) - s.readU64 (c + Crv.reserve))
      let minted := CurveHandlers.mintedAmount (s.readU8 (c + Crv.kind)) net (s.readU64 (c + Crv.virtualShares)) (s.readU64 (c + Crv.virtualQuote))
      let fee := UInt64.ofNat ((net.toNat * (s.readU64 (c + Crv.feeBps)).toNat + BPS.toNat - 1) / BPS.toNat)
      let entry := CurveRecord.entryAmount s (P 1) minted
      Makes ((CurveHandlers.purchase P net (fee + entry) minted).map (Stable (Slots s arr 10) s)) (buy arr x.dataAt x.programAt) s ∧
        (CurveRecord.Fair s (P 1) → minted = net * 200 ∧ (net.toNat * 200 < 2 ^ 64 → minted.toNat = net.toNat * 200)) ∧
        byteArrayReadU64 x.data 17 ≤ minted ∧ (t.readU64 (c + Crv.reserve)).toNat = (s.readU64 (c + Crv.reserve)).toNat + net.toNat := by
  cases accepted_ready b h with
  | @buying s arr o run p beside keys =>
    have room := p.room
    have r := CurveHandlers.buy_pays (program := x.programAt) p.input p.data (by omega) p.top (.inr (Nat.le_trans (Nat.le_refl _) beside))
    have amount : s.readU64 (x.dataAt + 1) = byteArrayReadU64 x.data 1 := p.keeps.data_word b (by rw [o.bytes]; decide)
    have most : s.readU64 (x.dataAt + 9) = byteArrayReadU64 x.data 9 := p.keeps.data_word b (by rw [o.bytes]; decide)
    have least : s.readU64 (x.dataAt + 17) = byteArrayReadU64 x.data 17 := p.keeps.data_word b (by rw [o.bytes]; decide)
    rw [amount, most, least] at r
    obtain ⟨made, r⟩ := r
    obtain ⟨-, -, -, -, g, -, -, -, -, -, last⟩ := r () t run
    refine ⟨s, arr, p, run, made, fun f => ?_, g, (last _ p.spaced p.lengths keys).1⟩
    have same : CurveHandlers.mintedAmount (s.readU8 (s.readU64 (arr + 8 * 1) + 88 + Crv.kind))
        (min (byteArrayReadU64 x.data 1) (s.readU64 (s.readU64 (arr + 8 * 1) + 88 + Crv.target) - s.readU64 (s.readU64 (arr + 8 * 1) + 88 + Crv.reserve)))
        (s.readU64 (s.readU64 (arr + 8 * 1) + 88 + Crv.virtualShares)) (s.readU64 (s.readU64 (arr + 8 * 1) + 88 + Crv.virtualQuote)) =
        min (byteArrayReadU64 x.data 1) (s.readU64 (s.readU64 (arr + 8 * 1) + 88 + Crv.target) - s.readU64 (s.readU64 (arr + 8 * 1) + 88 + Crv.reserve)) * 200 := by
      unfold CurveHandlers.mintedAmount
      exact ite_eq_left f
    refine ⟨same, fun fits => ?_⟩
    rw [same, UInt64.toNat_mul]
    exact Nat.mod_eq_of_lt fits
  | opening o | selling o | reopening o | sweeping o | resetting o | handing o | finalizing o => exact (o.other op (by decide)).elim

/-- **The same money comes back.** An accepted sale of `n * 200` shares in a fair launch, if that fits in 64 bits and unless they
    are all shares that exist, made the orders of `sale` and no other calls: the burn of the shares with the seller's signature, the payment of `n` less the fee out
    of the curve's escrow to the account given, and the fee into the fee escrow; nothing comes out of a pot. The recorded reserve fell
    by `n`. The fee is at most the curve's rate, rounded up. -/
theorem fair_sale (b : x.Small) {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok () t) (op : byteArrayRead x.data 0 = 3) (n : UInt64)
    (bought : byteArrayReadU64 x.data 1 = n * 200) (fits : n.toNat * 200 < 2 ^ 64) :
    ∃ s arr, Laid x s arr 9 ∧ sell arr x.dataAt x.programAt s = .ok () t ∧
      let P := fun i : UInt64 => s.readU64 (arr + 8 * i)
      let c := P 1 + 88
      let fee := CurveHandlers.saleFee n (s.readU64 (c + Crv.feeBps))
      CurveRecord.Fair s (P 1) → byteArrayReadU64 x.data 1 ≠ s.readU64 (P 2 + 88 + Mint.supply) →
        Makes ((CurveHandlers.sale P (n * 200) (n - fee) fee 0).map (Stable (Slots s arr 9) s)) (sell arr x.dataAt x.programAt) s ∧
          (t.readU64 (c + Crv.reserve)).toNat + n.toNat = (s.readU64 (c + Crv.reserve)).toNat ∧
          (byteArrayReadU64 x.data 9).toNat ≤ (n - fee).toNat ∧ (n - fee).toNat + fee.toNat = n.toNat ∧
          fee.toNat ≤ (n.toNat * (s.readU64 (c + Crv.feeBps)).toNat + 9999) / 10000 := by
  cases accepted_ready b h with
  | @selling s arr o run p keys =>
    have room := p.room
    have r := CurveHandlers.sell_pays (program := x.programAt) p.input p.data (by omega) p.top
    have shares : s.readU64 (x.dataAt + 1) = byteArrayReadU64 x.data 1 := p.keeps.data_word b (by rw [o.bytes]; decide)
    have least : s.readU64 (x.dataAt + 9) = byteArrayReadU64 x.data 9 := p.keeps.data_word b (by rw [o.bytes]; decide)
    rw [shares, least] at r
    refine ⟨s, arr, p, run, ?_⟩
    dsimp only
    intro f some
    have out : CurveHandlers.saleOut (s.readU8 (s.readU64 (arr + 8 * 1) + 88 + Crv.kind)) (byteArrayReadU64 x.data 1)
        (s.readU64 (s.readU64 (arr + 8 * 2) + 88 + Mint.supply)) (s.readU64 (s.readU64 (arr + 8 * 1) + 88 + Crv.reserve))
        (s.readU64 (s.readU64 (arr + 8 * 1) + 88 + Crv.virtualQuote)) (s.readU64 (s.readU64 (arr + 8 * 1) + 88 + Crv.virtualShares)) = n := by
      unfold CurveHandlers.saleOut
      rw [ite_eq_right some, ite_eq_left (show s.readU8 (s.readU64 (arr + 8 * 1) + 88 + Crv.kind) = kindFair from f), bought]
      have two : (200 : UInt64).toNat = 200 := rfl
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_div, UInt64.toNat_mul, two, Nat.mod_eq_of_lt fits]
      exact Nat.mul_div_cancel _ (by decide)
    dsimp only at r
    rw [out, ite_eq_left f] at r
    obtain ⟨made, r⟩ := r
    obtain ⟨-, -, -, -, g1, -, -, -, -, -, g2, last⟩ := r () t run
    rw [bought] at made
    exact ⟨made, (last _ p.spaced p.lengths keys).1, g1, g2, (CurveHandlers.saleFee_bound n _).1⟩
  | opening o | buying o | reopening o | sweeping o | resetting o | handing o | finalizing o => exact (o.other op (by decide)).elim

end PerpUpG0004.Loader.Curve
