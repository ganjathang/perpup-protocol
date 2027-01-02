/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The bookkeeping of a sale goes through: each step is accepted under its own bounds, in which no sum that the program checks leaves 64
  bits. For the fee these are what the fee escrow owes (`owed`) and the fee that comes in. The lifetime counter of the fees
  (`feeAccrued`) is none of these sums; it may wrap. What the steps write is not said here.
-/
import PerpUpG0004.CurveRecord

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.CurveRecordGoes

open LeanSVM LeanSVM.Math PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Curve PerpUpG0004.CurveRecord

variable {x : UInt64} {s : SvmState}

theorem after {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {a : α} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  show SolanaM.bind m f s = _
  unfold SolanaM.bind
  rw [h]

theorem add_goes {a b : UInt64} (s : SvmState) (h : a.toNat + b.toNat < 2 ^ 64) : Curve.add a b s = .ok (a + b) s := by
  unfold Curve.add
  refine bind_ok.mpr ⟨(), s, require_ok.mpr ⟨decide_eq_true (UInt64.le_iff_toNat_le.mpr ?_), rfl⟩, pure_ok.mpr ⟨rfl, rfl⟩⟩
  rw [plus h]; omega

theorem credit_goes {p a : UInt64} (s : SvmState) (h : (s.readU64 p).toNat + a.toNat < 2 ^ 64) :
    credit p a s = .ok () (s.writeU64 p (s.readU64 p + a)) := by
  unfold credit
  refine bind_ok.mpr ⟨_, s, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, s, add_goes s (by rw [UInt64.add_zero]; exact h), store64_ok.mpr ?_⟩⟩
  rw [UInt64.add_zero]

theorem count_goes (p a : UInt64) (s : SvmState) : count p a s = .ok () (s.writeU64 p (s.readU64 p + a)) := by
  unfold count
  refine bind_ok.mpr ⟨_, s, load64_ok.mpr ⟨rfl, rfl⟩, store64_ok.mpr ?_⟩
  rw [UInt64.add_zero]

theorem issued_goes (s : SvmState) : issued (x + 88) s = .ok (issuedOf s x) s := by
  unfold issued issuedOf
  exact bind_ok.mpr ⟨_, s, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, s, load64_ok.mpr ⟨rfl, rfl⟩, pure_ok.mpr ⟨rfl, rfl⟩⟩⟩

theorem div_goes {a b d : UInt64} (s : SvmState) (pos : d.toNat ≠ 0) (fits : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∃ q, mulDiv64 a b d s = .ok q s ∧ q.toNat = a.toNat * b.toNat / d.toNat := by
  have e : (UInt64.ofNat (a.toNat * b.toNat / d.toNat)).toNat = a.toNat * b.toNat / d.toNat := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt fits
  exact ⟨_, (mulDiv64_ok_iff ..).mpr ⟨Nat.pos_of_ne_zero pos, e, rfl⟩, e⟩

theorem store_word (c o v : UInt64) (s : SvmState) : storeU64 c o v s = .ok () (s.writeU64 (c + o) v) := rfl
theorem load_word (c o : UInt64) (s : SvmState) : loadU64 c o s = .ok (s.readU64 (c + o)) s := rfl
theorem load_byte (c o : UInt64) (s : SvmState) : loadU8 c o s = .ok (s.readU8 (c + o)) s := rfl

/-- The step that shares a fee is accepted. -/
theorem share_goes {amount : UInt64} (a : Account x) (r : Remainder s x) (fits : owed s x + amount.toNat + 5 ≤ 2 ^ 64) :
    ∃ t, shareFee (x + 88) amount s = .ok () t := by
  have five : PROTOCOL_PARTS.toNat = 5 := rfl
  unfold Remainder owed kept at_ at *
  have e1 : (s.readU64 (x + 88 + Crv.carry) + amount).toNat = (s.readU64 (x + 88 + Crv.carry)).toNat + amount.toNat := plus (by omega)
  have q : ((s.readU64 (x + 88 + Crv.carry) + amount) / PROTOCOL_PARTS).toNat = ((s.readU64 (x + 88 + Crv.carry)).toNat + amount.toNat) / 5 := by
    rw [UInt64.toNat_div, five, e1]
  have rest : (amount - (s.readU64 (x + 88 + Crv.carry) + amount) / PROTOCOL_PARTS).toNat ≤ amount.toNat := by
    rw [sub_ok (by rw [q]; omega)]; omega
  generalize sum_ : s.readU64 (x + 88 + Crv.carry) + amount = sum at q rest
  have w1 := in_record a s (o := Crv.carry) (v := sum % PROTOCOL_PARTS) (b := 632) (n := 8) (by decide) (by decide) (by decide)
  have p1 := at_same (s := s) a (o := Crv.protocol) (by decide) w1 (by decide)
  have g1 := credit_goes (p := x + 88 + Crv.protocol) (a := sum / PROTOCOL_PARTS) (s.writeU64 (x + 88 + Crv.carry) (sum % PROTOCOL_PARTS)) (by rw [p1]; omega)
  have w2 := in_record a (s.writeU64 (x + 88 + Crv.carry) (sum % PROTOCOL_PARTS)) (o := Crv.protocol)
    (v := (s.writeU64 (x + 88 + Crv.carry) (sum % PROTOCOL_PARTS)).readU64 (x + 88 + Crv.protocol) + sum / PROTOCOL_PARTS)
    (b := Crv.protocol.toNat) (n := 8) (by decide) (by decide) (by decide)
  have p2 := (at_same a (o := Crv.pot) (by decide) w2 (by decide)).trans (at_same a (o := Crv.pot) (by decide) w1 (by decide))
  apply Exists.intro
  unfold shareFee
  rw [after (load_word _ _ _), after (add_goes s (by omega)), sum_, after (store_word _ _ _ _), after g1]
  exact credit_goes _ (by rw [p2]; omega)

/-- The step that caps the pot is accepted. -/
theorem cap_goes (a : Account x) (fits : owed s x < 2 ^ 64) : ∃ t, capPot (x + 88) s = .ok () t := by
  obtain ⟨cap, run⟩ : ∃ v, potLimit (x + 88) s = .ok v s := by
    unfold potLimit
    by_cases f : (s.readU8 (x + 88 + Crv.kind) == kindFair) = true
    · exact ⟨0, bind_ok.mpr ⟨_, s, load_byte _ _ _, by rw [ite_eq_left f]; rfl⟩⟩
    · have most := (issuedOf s x).toNat_lt
      have n1 : (VIRTUAL_QUOTE_MULT * POT_CAP_BPS).toNat = 18000 := by decide
      have n2 : (VIRTUAL_SHARES_MULT * BPS).toNat = 20000000 := by decide
      obtain ⟨v, e, -⟩ := div_goes (a := issuedOf s x) (b := VIRTUAL_QUOTE_MULT * POT_CAP_BPS) (d := VIRTUAL_SHARES_MULT * BPS) s
        (by rw [n2]; decide) (by rw [n1, n2]; omega)
      refine ⟨v, bind_ok.mpr ⟨_, s, load_byte _ _ _, ?_⟩⟩
      rw [ite_eq_right f]
      exact bind_ok.mpr ⟨_, s, issued_goes s, e⟩
  unfold capPot
  by_cases g : s.readU64 (x + 88 + Crv.pot) > cap
  · have g' := UInt64.lt_iff_toNat_lt.mp g
    have w1 := in_record a s (o := Crv.pot) (v := cap) (b := Crv.pot.toNat) (n := 8) (by decide) (by decide) (by decide)
    have p1 := at_same (s := s) a (o := Crv.poolPart) (by decide) w1 (by decide)
    unfold owed kept at_ at fits
    have g1 := credit_goes (p := x + 88 + Crv.poolPart) (a := s.readU64 (x + 88 + Crv.pot) - cap) (s.writeU64 (x + 88 + Crv.pot) cap)
      (by rw [p1, sub_ok (by omega)]; omega)
    rw [after run, after (load_word _ _ _), ite_eq_left g, after (store_word _ _ _ _)]
    exact ⟨_, g1⟩
  · refine ⟨s, bind_ok.mpr ⟨cap, s, run, bind_ok.mpr ⟨_, s, load_word _ _ _, ?_⟩⟩⟩
    rw [ite_eq_right g]; rfl

/-- The step that retires an overtaken curve is accepted, whether the curve is overtaken or not. -/
theorem retire_goes (a : Account x) (fits : owed s x < 2 ^ 64) : ∃ t, retire (x + 88) s = .ok () t := by
  unfold retire
  by_cases o : (s.readU8 (x + 88 + Crv.overtaken) != 0) = true
  · unfold owed kept at_ at fits
    have e1 := add_goes (a := s.readU64 (x + 88 + Crv.buffer)) (b := s.readU64 (x + 88 + Crv.poolPart)) s (by omega)
    have t1 : (s.readU64 (x + 88 + Crv.buffer) + s.readU64 (x + 88 + Crv.poolPart)).toNat =
      (s.readU64 (x + 88 + Crv.buffer)).toNat + (s.readU64 (x + 88 + Crv.poolPart)).toNat := plus (by omega)
    generalize s.readU64 (x + 88 + Crv.buffer) + s.readU64 (x + 88 + Crv.poolPart) = left at e1 t1
    have w1 := in_record a s (o := Crv.ownerlessAccrued) (v := s.readU64 (x + 88 + Crv.ownerlessAccrued) + left) (b := Crv.ownerlessAccrued.toNat) (n := 8)
      (by decide) (by decide) (by decide)
    have p1 := at_same (s := s) a (o := Crv.ownerlessHeld) (by decide) w1 (by decide)
    have g1 := credit_goes (p := x + 88 + Crv.ownerlessHeld) (a := left) (s.writeU64 (x + 88 + Crv.ownerlessAccrued) (s.readU64 (x + 88 + Crv.ownerlessAccrued) + left))
      (by rw [p1]; omega)
    rw [after (load_byte _ _ _), ite_eq_left o, after (load_word _ _ _), after (load_word _ _ _), after e1, after (count_goes _ _ _), after g1,
      after (store_word _ _ _ _)]
    exact ⟨_, store_word _ _ _ _⟩
  · refine ⟨s, bind_ok.mpr ⟨_, s, load_byte _ _ _, ?_⟩⟩
    rw [ite_eq_right o]; rfl

/-- The step that takes the seller's part out of the pot is accepted. -/
theorem part_goes {shares outstanding : UInt64} (s : SvmState) (some : 0 < shares.toNat) (le : shares.toNat ≤ (issuedOf s x).toNat) :
    ∃ v t, takePart (x + 88) shares outstanding s = .ok v t := by
  unfold takePart
  by_cases f : (s.readU8 (x + 88 + Crv.kind) == kindFair) = true
  · refine ⟨0, s, bind_ok.mpr ⟨_, s, load_byte _ _ _, ?_⟩⟩
    rw [ite_eq_left f]; rfl
  by_cases e : (shares == outstanding) = true
  · rw [after (load_byte _ _ _), ite_eq_right f, after (load_word _ _ _)]
    dsimp only
    rw [ite_eq_left e]
    exact ⟨_, _, rfl⟩
  · have most := (s.readU64 (x + 88 + Crv.pot)).toNat_lt
    obtain ⟨v, r, -⟩ := div_goes (a := s.readU64 (x + 88 + Crv.pot)) (b := shares) (d := issuedOf s x) s (by omega)
      (Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul (by rw [Nat.mul_comm (issuedOf s x).toNat]; exact Nat.mul_le_mul_left _ le)) most)
    rw [after (load_byte _ _ _), ite_eq_right f, after (load_word _ _ _)]
    dsimp only
    rw [ite_eq_right e]
    rw [after (issued_goes s), after r]
    exact ⟨_, _, rfl⟩

/-- The step that records the sale is accepted. -/
theorem sale_goes {shares out fee : UInt64} (a : Account x) (fits : (s.readU64 (x + 88 + Crv.virtualShares)).toNat + shares.toNat < 2 ^ 64) :
    ∃ t, sellRecord (x + 88) shares out fee s = .ok () t := by
  unfold sellRecord
  have w1 := in_record a s (o := Crv.feeAccrued) (v := s.readU64 (x + 88 + Crv.feeAccrued) + fee) (b := Crv.feeAccrued.toNat) (n := 8) (by decide) (by decide) (by decide)
  generalize e1 : s.writeU64 (x + 88 + Crv.feeAccrued) (s.readU64 (x + 88 + Crv.feeAccrued) + fee) = s1 at w1
  have w2 := in_record a s1 (o := Crv.reserve) (v := s1.readU64 (x + 88 + Crv.reserve) - out) (b := Crv.reserve.toNat) (n := 8) (by decide) (by decide) (by decide)
  generalize e2 : s1.writeU64 (x + 88 + Crv.reserve) (s1.readU64 (x + 88 + Crv.reserve) - out) = s2 at w2
  have w3 := in_record a s2 (o := Crv.virtualQuote) (v := s2.readU64 (x + 88 + Crv.virtualQuote) - out) (b := Crv.virtualQuote.toNat) (n := 8) (by decide) (by decide) (by decide)
  generalize e3 : s2.writeU64 (x + 88 + Crv.virtualQuote) (s2.readU64 (x + 88 + Crv.virtualQuote) - out) = s3 at w3
  have v : s3.readU64 (x + 88 + Crv.virtualShares) = s.readU64 (x + 88 + Crv.virtualShares) :=
    (at_same a (by decide) w3 (by decide)).trans ((at_same a (by decide) w2 (by decide)).trans (at_same a (by decide) w1 (by decide)))
  have r1 : count (x + 88 + Crv.feeAccrued) fee s = .ok () s1 := by rw [← e1]; exact count_goes _ _ _
  have r2 : storeU64 (x + 88) Crv.reserve (s1.readU64 (x + 88 + Crv.reserve) - out) s1 = .ok () s2 := by rw [← e2]; rfl
  have r3 : storeU64 (x + 88) Crv.virtualQuote (s2.readU64 (x + 88 + Crv.virtualQuote) - out) s2 = .ok () s3 := by rw [← e3]; rfl
  rw [after r1, after (load_word _ _ _), after r2, after (load_word _ _ _), after r3, after (load_word _ _ _),
    after (add_goes s3 (by rw [v]; exact fits))]
  exact ⟨_, store_word _ _ _ _⟩

theorem start_goes (c : UInt64) (s : SvmState) : ∃ t, startCurve c s = .ok () t := ⟨_, rfl⟩

end PerpUpG0004.CurveRecordGoes
