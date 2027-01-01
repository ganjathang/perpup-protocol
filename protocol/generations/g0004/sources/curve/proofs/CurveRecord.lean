/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What the Curve writes into its record about the money in the fee escrow. Every theorem is about a function that the
  program calls, for every state of the memory. `owed` is the sum of the counters: what the escrow holds for somebody.
-/
import PerpUpG0003.Payment
import PerpUpG0004.Curve.Handover
import LeanSVM.Verify.DslArith

namespace PerpUpG0004.CurveRecord

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.DslArith PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Curve

/-! ### Words of the record -/

theorem field_at {x o : UInt64} (a : Account x) (l : o.toNat ≤ 640) : (x + 88 + o).toNat = x.toNat + 88 + o.toNat := by
  have h2 := a.2
  have e : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  rw [plus (by omega), e]

theorem other_word {u : SvmState} {x o p v : UInt64} (a : Account x) (l : o.toNat ≤ 640) (k : p.toNat ≤ 640)
    (d : o.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ o.toNat) :
    (u.writeU64 (x + 88 + o) v).readU64 (x + 88 + p) = u.readU64 (x + 88 + p) := by
  have h2 := a.2
  have e1 := field_at a l
  have e2 := field_at a k
  exact (wrote64 u (p := x + 88 + o) (v := v) (by omega)).r64 (by omega) (by omega)

theorem in_record {x o v : UInt64} (a : Account x) (s : SvmState) {b n : Nat} (l : o.toNat ≤ 640) (lo : b ≤ o.toNat) (hi : o.toNat + 8 ≤ b + n) :
    Wrote (x.toNat + 88 + b) n s (s.writeU64 (x + 88 + o) v) := by
  have h2 := a.2
  have e1 := field_at a l
  exact (wrote64 s (p := x + 88 + o) (v := v) (by omega)).wide (by omega) (by omega)

theorem sum_ok {a b : UInt64} (h : decide (a + b ≥ a) = true) : (a + b).toNat = a.toNat + b.toNat := by
  have h1 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true h)
  rw [UInt64.toNat_add] at h1 ⊢
  have := a.toNat_lt; have := b.toNat_lt
  omega

theorem sub_ok {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)

/-! ### The counters -/

/-- The number in the word at offset `o` of the record of the curve account `x`. -/
def at_ (s : SvmState) (x o : UInt64) : Nat := (s.readU64 (x + 88 + o)).toNat

/-- Buffer, pot and part of the pool: what a sweep leaves in the fee escrow. -/
def kept (s : SvmState) (x : UInt64) : Nat := at_ s x Crv.buffer + at_ s x Crv.pot + at_ s x Crv.poolPart

/-- All that the fee escrow holds for somebody. -/
def owed (s : SvmState) (x : UInt64) : Nat := kept s x + at_ s x Crv.protocol + at_ s x Crv.ownerlessHeld

/-- The carry of the division by five is a remainder. -/
def Remainder (s : SvmState) (x : UInt64) : Prop := at_ s x Crv.carry < 5

theorem at_same {s t : SvmState} {x o : UInt64} (a : Account x) (l : o.toNat ≤ 640) {b n : Nat} (w : Wrote (x.toNat + 88 + b) n s t)
    (d : o.toNat + 8 ≤ b ∨ b + n ≤ o.toNat) : t.readU64 (x + 88 + o) = s.readU64 (x + 88 + o) := by
  have h2 := a.2
  have e := field_at a l
  exact w.r64 (by omega) (by omega)

/-! ### Sharing a fee -/

/-- The word that the pot holds after a fee of `amount` was shared. -/
def potAfter (s : SvmState) (x amount : UInt64) : UInt64 :=
  s.readU64 (x + 88 + Crv.pot) + (amount - (s.readU64 (x + 88 + Crv.carry) + amount) / PROTOCOL_PARTS)

theorem fee_words {x amount : UInt64} {u : Unit} {s t : SvmState} (a : Account x) (h : shareFee (x + 88) amount s = .ok u t) :
    t.readU64 (x + 88 + Crv.pot) = potAfter s x amount ∧ Wrote (x.toNat + 88 + 608) 32 s t := by
  steps [shareFee, credit, Curve.add] at h
  obtain ⟨-, -, -, rfl⟩ := h
  unfold potAfter
  simp (discharger := decide) only [other_word a, SvmState.readU64_writeU64_same]
  exact ⟨trivial, ((in_record a _ (by decide) (by decide) (by decide)).also (in_record a _ (by decide) (by decide) (by decide))).also
    (in_record a _ (by decide) (by decide) (by decide))⟩

/-- A fifth of the amount, with the carry, is the protocol's; the rest joins the pot. -/
theorem fee_shared {x amount : UInt64} {u : Unit} {s t : SvmState} (a : Account x) (r : Remainder s x)
    (h : shareFee (x + 88) amount s = .ok u t) :
    at_ t x Crv.protocol = at_ s x Crv.protocol + (at_ s x Crv.carry + amount.toNat) / 5 ∧
    at_ t x Crv.pot = at_ s x Crv.pot + (amount.toNat - (at_ s x Crv.carry + amount.toNat) / 5) ∧
    at_ t x Crv.carry = (at_ s x Crv.carry + amount.toNat) % 5 ∧ at_ t x Crv.poolPart = at_ s x Crv.poolPart ∧
    Remainder t x ∧ Wrote (x.toNat + 88 + 608) 32 s t := by
  steps [shareFee, credit, Curve.add] at h
  obtain ⟨h1, h2, h3, rfl⟩ := h
  have five : PROTOCOL_PARTS.toNat = 5 := rfl
  have e1 := sum_ok h1
  unfold Remainder at_ at *
  simp (discharger := decide) only [other_word a, SvmState.readU64_writeU64_same] at h2 h3 ⊢
  have e2 := sum_ok h2
  have q : (s.readU64 (x + 88 + Crv.carry) + amount).toNat / 5 ≤ amount.toNat := by omega
  have e4 : (amount - (s.readU64 (x + 88 + Crv.carry) + amount) / PROTOCOL_PARTS).toNat
      = amount.toNat - (s.readU64 (x + 88 + Crv.carry) + amount).toNat / 5 := by
    rw [sub_ok (by rw [UInt64.toNat_div, five]; exact q), UInt64.toNat_div, five]
  have e3 := sum_ok h3
  rw [e2, e3, e4, UInt64.toNat_div, UInt64.toNat_mod, five, e1]
  refine ⟨rfl, rfl, rfl, trivial, Nat.mod_lt _ (by decide), ?_⟩
  exact ((in_record a _ (by decide) (by decide) (by decide)).also (in_record a _ (by decide) (by decide) (by decide))).also
    (in_record a _ (by decide) (by decide) (by decide))

theorem fee_shared_owed {x amount : UInt64} {u : Unit} {s t : SvmState} (a : Account x) (r : Remainder s x)
    (h : shareFee (x + 88) amount s = .ok u t) : owed t x = owed s x + amount.toNat := by
  obtain ⟨h1, h2, -, h4, -, w⟩ := fee_shared a r h
  have b : at_ t x Crv.buffer = at_ s x Crv.buffer := congrArg UInt64.toNat (at_same a (by decide) w (.inl (by decide)))
  have o : at_ t x Crv.ownerlessHeld = at_ s x Crv.ownerlessHeld := congrArg UInt64.toNat (at_same a (by decide) w (.inl (by decide)))
  unfold Remainder at r
  unfold owed kept
  omega

/-! ### The cap of the pot -/

/-- The shares that the record counts as issued. -/
def issuedOf (s : SvmState) (x : UInt64) : UInt64 := VIRTUAL_SHARES_MULT * s.readU64 (x + 88 + Crv.target) - s.readU64 (x + 88 + Crv.virtualShares)

theorem issued_ok {x v : UInt64} {s t : SvmState} (h : issued (x + 88) s = .ok v t) : v = issuedOf s x ∧ t = s := by
  steps [issued] at h
  exact h

/-- The most the pot may hold for these shares: 2,000 of 10,000 parts of the opening price, 9 to 2,000. -/
def capOf (shares : UInt64) : Nat := shares.toNat * (9 * 2000) / (2000 * 10000)

/-- The record is that of a fair launch. -/
def Fair (s : SvmState) (x : UInt64) : Prop := s.readU8 (x + 88 + Crv.kind) = kindFair

instance (s : SvmState) (x : UInt64) : Decidable (Fair s x) := inferInstanceAs (Decidable (_ = _))

/-- The most that the pot of this record may hold: nothing in a fair launch. -/
def limitOf (s : SvmState) (x : UInt64) : Nat := if Fair s x then 0 else capOf (issuedOf s x)

theorem limit_le (s : SvmState) (x : UInt64) : limitOf s x ≤ capOf (issuedOf s x) := by
  unfold limitOf; split <;> omega

theorem limit_ok {x v : UInt64} {s t : SvmState} (h : potLimit (x + 88) s = .ok v t) : v.toNat = limitOf s x ∧ t = s := by
  unfold potLimit at h
  obtain ⟨k, _, h1, k1⟩ := bind_ok.mp h
  obtain ⟨rfl, q⟩ := load8_ok.mp h1
  obtain rfl := q.symm
  unfold limitOf
  split at k1
  · rename_i z
    have z := eq_of_beq z
    obtain ⟨rfl, rfl⟩ := pure_ok.mp k1
    exact ⟨by rw [ite_eq_left (show Fair t x from z)]; rfl, rfl⟩
  · rename_i z
    have z : s.readU8 (x + 88 + Crv.kind) ≠ kindFair := fun e => z (by rw [e]; exact beq_self_eq_true _)
    obtain ⟨n, _, h2, k2⟩ := bind_ok.mp k1
    obtain ⟨rfl, q⟩ := issued_ok h2
    obtain rfl := q.symm
    obtain ⟨-, hc, q⟩ := (mulDiv64_ok_iff ..).mp k2
    exact ⟨by rw [ite_eq_right (show ¬Fair s x from z)]; exact hc, q⟩

/-- The excess over the cap goes to the part of the pool; together they stay the same. -/
theorem pot_capped {x : UInt64} {u : Unit} {s t : SvmState} (a : Account x) (h : capPot (x + 88) s = .ok u t) :
    at_ t x Crv.pot = min (at_ s x Crv.pot) (limitOf s x) ∧
    at_ t x Crv.poolPart = at_ s x Crv.poolPart + (at_ s x Crv.pot - limitOf s x) ∧
    Wrote (x.toNat + 88 + 608) 32 s t := by
  unfold capPot at h
  obtain ⟨cap, _, h2, k2⟩ := bind_ok.mp h
  obtain ⟨hc, q⟩ := limit_ok h2
  obtain rfl := q.symm
  obtain ⟨pot, _, h3, k3⟩ := bind_ok.mp k2
  obtain ⟨rfl, q⟩ := load64_ok.mp h3
  obtain rfl := q.symm
  unfold at_
  split at k3
  · rename_i g
    have g := UInt64.lt_iff_toNat_lt.mp g
    steps [credit, Curve.add] at k3
    obtain ⟨h4, rfl⟩ := k3
    simp (discharger := decide) only [other_word a, SvmState.readU64_writeU64_same] at h4 ⊢
    rw [sum_ok h4, sub_ok (by omega), hc]
    refine ⟨by omega, rfl, ?_⟩
    exact (in_record a _ (by decide) (by decide) (by decide)).also (in_record a _ (by decide) (by decide) (by decide))
  · rename_i g
    have g := Nat.le_of_not_lt fun q => g (UInt64.lt_iff_toNat_lt.mpr q)
    obtain ⟨-, rfl⟩ := pure_ok.mp k3
    exact ⟨by omega, by omega, ⟨fun _ _ => rfl, rfl, rfl⟩⟩

/-- A write that leaves pot, part of the pool, the protocol's part and the carry to themselves changes nothing else. -/
theorem outside_same {x : UInt64} {s t : SvmState} (a : Account x) (w : Wrote (x.toNat + 88 + 608) 32 s t) :
    at_ t x Crv.buffer = at_ s x Crv.buffer ∧ at_ t x Crv.ownerlessHeld = at_ s x Crv.ownerlessHeld ∧
    t.readU64 (x + 88 + Crv.reserve) = s.readU64 (x + 88 + Crv.reserve) ∧ issuedOf t x = issuedOf s x :=
  ⟨congrArg UInt64.toNat (at_same a (by decide) w (.inl (by decide))), congrArg UInt64.toNat (at_same a (by decide) w (.inl (by decide))),
    at_same a (by decide) w (.inl (by decide)), by
      unfold issuedOf
      rw [at_same a (by decide) w (.inl (by decide)), at_same a (by decide) w (.inl (by decide))]⟩

theorem pot_capped_owed {x : UInt64} {u : Unit} {s t : SvmState} (a : Account x) (h : capPot (x + 88) s = .ok u t) :
    kept t x = kept s x ∧ at_ t x Crv.protocol = at_ s x Crv.protocol ∧ at_ t x Crv.carry = at_ s x Crv.carry := by
  obtain ⟨h1, h2, w⟩ := pot_capped a h
  have o := outside_same a w
  have rest : at_ t x Crv.protocol = at_ s x Crv.protocol ∧ at_ t x Crv.carry = at_ s x Crv.carry := by
    clear h1 h2 w o
    unfold capPot at h
    obtain ⟨cap, _, h2, k2⟩ := bind_ok.mp h
    obtain ⟨-, q⟩ := limit_ok h2
    obtain rfl := q.symm
    obtain ⟨pot, _, h3, k3⟩ := bind_ok.mp k2
    obtain ⟨rfl, q⟩ := load64_ok.mp h3
    obtain rfl := q.symm
    clear h h2 h3 k2
    unfold at_
    split at k3
    · steps [credit, Curve.add] at k3
      obtain ⟨-, rfl⟩ := k3
      constructor <;> simp (discharger := decide) only [other_word a]
    · obtain ⟨-, rfl⟩ := pure_ok.mp k3
      exact ⟨rfl, rfl⟩
  refine ⟨?_, rest⟩
  unfold kept
  omega

/-! ### A purchase -/

/-- What the pot asks of a buyer of `minted` shares: `ceil(pot x minted / issued)`, nothing if no share is out. -/
def entryAmount (s : SvmState) (x minted : UInt64) : UInt64 :=
  if issuedOf s x = 0 then 0 else
    UInt64.ofNat (((s.readU64 (x + 88 + Crv.pot)).toNat * minted.toNat + (issuedOf s x).toNat - 1) / (issuedOf s x).toNat)

theorem entry_ok {x minted e : UInt64} {s t : SvmState} (h : entryOf (x + 88) minted s = .ok e t) :
    e = entryAmount s x minted ∧ t = s ∧ (issuedOf s x ≠ 0 →
      e.toNat = (at_ s x Crv.pot * minted.toNat + (issuedOf s x).toNat - 1) / (issuedOf s x).toNat) := by
  unfold entryOf at h
  obtain ⟨v, _, h1, k1⟩ := bind_ok.mp h
  obtain ⟨rfl, q⟩ := issued_ok h1
  obtain rfl := q.symm
  unfold entryAmount
  split at k1
  · rename_i z
    have z := eq_of_beq z
    obtain ⟨rfl, rfl⟩ := pure_ok.mp k1
    exact ⟨by rw [z]; rfl, rfl, fun n => absurd z n⟩
  · rename_i z
    have z : issuedOf s x ≠ 0 := fun e => z (by rw [e]; rfl)
    obtain ⟨p, _, h2, k2⟩ := bind_ok.mp k1
    obtain ⟨rfl, q⟩ := load64_ok.mp h2
    obtain rfl := q.symm
    rw [mulDiv64Ceil_eval] at k2
    split at k2 <;> cases k2
    rename_i fits
    exact ⟨by rw [ite_eq_right z], rfl, fun _ => by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits.2]; rfl⟩

/-- The buffer takes of a fee what is missing to 80 of 10,000 parts of the recorded reserve. -/
theorem buffer_filled {x fee v : UInt64} {s t : SvmState} (h : fillBuffer (x + 88) fee s = .ok v t) :
    v.toNat = min fee.toNat ((s.readU64 (x + 88 + Crv.reserve) * 80 / 10000).toNat - at_ s x Crv.buffer) ∧
    t = s.writeU64 (x + 88 + Crv.buffer) (s.readU64 (x + 88 + Crv.buffer) + v) ∧ at_ t x Crv.buffer = at_ s x Crv.buffer + v.toNat := by
  steps [fillBuffer] at h
  obtain ⟨hv, rfl⟩ := h
  have e : v.toNat = min fee.toNat ((s.readU64 (x + 88 + Crv.reserve) * 80 / 10000).toNat - at_ s x Crv.buffer) := by
    subst hv
    unfold at_
    split
    · rename_i g
      have g := UInt64.lt_iff_toNat_lt.mp g
      have small (p q : UInt64) : (min p q).toNat = min p.toNat q.toNat := by
        unfold min instMinUInt64 minOfLe instMinNat minOfLe
        simp only [UInt64.le_iff_toNat_le]
        split <;> rfl
      rw [small, sub_ok (by omega)]
    · rename_i g
      have g := Nat.le_of_not_lt fun q => g (UInt64.lt_iff_toNat_lt.mpr q)
      have : (0 : UInt64).toNat = 0 := rfl
      have g : (s.readU64 (x + 88 + Crv.reserve) * 80 / 10000).toNat ≤ (s.readU64 (x + 88 + Crv.buffer)).toNat := g
      omega
  refine ⟨e, by rw [hv], ?_⟩
  unfold at_ at e ⊢
  rw [← hv]
  simp only [SvmState.readU64_writeU64_same]
  have := (s.readU64 (x + 88 + Crv.reserve) * 80 / 10000).toNat_lt
  have := (s.readU64 (x + 88 + Crv.buffer)).toNat_lt
  rw [UInt64.toNat_add]
  omega

/-- **The record of a purchase's fee and entry**: buffer, pot, part of the pool and the protocol's part grow together by
    exactly entry and fee. The buffer takes what it misses, and the pot ends within its cap. -/
theorem fee_bought {x entry fee : UInt64} {u : Unit} {s t : SvmState} (a : Account x) (r : Remainder s x)
    (h : buyFee (x + 88) entry fee s = .ok u t) :
    owed t x = owed s x + entry.toNat + fee.toNat ∧ at_ t x Crv.ownerlessHeld = at_ s x Crv.ownerlessHeld ∧
    at_ t x Crv.buffer = at_ s x Crv.buffer + min fee.toNat ((s.readU64 (x + 88 + Crv.reserve) * 80 / 10000).toNat - at_ s x Crv.buffer) ∧
    at_ t x Crv.pot ≤ capOf (issuedOf t x) ∧ Remainder t x ∧ t.readU64 (x + 88 + Crv.reserve) = s.readU64 (x + 88 + Crv.reserve) := by
  unfold buyFee at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok.mp h
  steps [count] at h1
  obtain rfl := h1
  obtain ⟨_, s2, h2, h⟩ := bind_ok.mp h
  steps [credit, Curve.add] at h2
  obtain ⟨g2, rfl⟩ := h2
  obtain ⟨v, s3, h3, h⟩ := bind_ok.mp h
  obtain ⟨hv, q3, b3⟩ := buffer_filled h3
  obtain ⟨_, s4, h4, h5⟩ := bind_ok.mp h
  have e2 := sum_ok g2
  simp (discharger := decide) only [other_word a] at e2
  have f3 : at_ s3 x Crv.pot = at_ s x Crv.pot + entry.toNat ∧ at_ s3 x Crv.poolPart = at_ s x Crv.poolPart ∧
      at_ s3 x Crv.protocol = at_ s x Crv.protocol ∧ at_ s3 x Crv.ownerlessHeld = at_ s x Crv.ownerlessHeld ∧
      at_ s3 x Crv.carry = at_ s x Crv.carry ∧ s3.readU64 (x + 88 + Crv.reserve) = s.readU64 (x + 88 + Crv.reserve) := by
    unfold at_
    subst q3
    simp (discharger := decide) only [other_word a, SvmState.readU64_writeU64_same]
    exact ⟨e2, trivial, trivial, trivial, trivial, trivial⟩
  unfold at_ at hv b3
  simp (discharger := decide) only [other_word a] at hv b3
  have r3 : Remainder s3 x := by unfold Remainder; rw [f3.2.2.2.2.1]; exact r
  have o4 := fee_shared_owed a r3 h4
  obtain ⟨-, -, -, -, r4, w4⟩ := fee_shared a r3 h4
  have k4 := outside_same a w4
  obtain ⟨p5, -, w5⟩ := pot_capped a h5
  obtain ⟨k5, q5, c5⟩ := pot_capped_owed a h5
  have o5 := outside_same a w5
  have low : v.toNat ≤ fee.toNat := by rw [hv]; exact Nat.min_le_left _ _
  rw [sub_ok low] at o4
  have b3 : at_ s3 x Crv.buffer = at_ s x Crv.buffer + v.toNat := b3
  refine ⟨?_, by omega, ?_, ?_, by unfold Remainder; rw [c5]; exact r4, o5.2.2.1.trans (k4.2.2.1.trans f3.2.2.2.2.2)⟩
  · unfold owed kept at *; omega
  · rw [o5.1, k4.1, b3, hv]; rfl
  · rw [p5, o5.2.2.2]; exact Nat.le_trans (Nat.min_le_right _ _) (limit_le _ _)

theorem fee_bought_reserve {x entry fee : UInt64} {u : Unit} {s t : SvmState} (a : Account x)
    (h : buyFee (x + 88) entry fee s = .ok u t) : t.readU64 (x + 88 + Crv.reserve) = s.readU64 (x + 88 + Crv.reserve) := by
  unfold buyFee at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok.mp h
  steps [count] at h1
  obtain rfl := h1
  obtain ⟨_, s2, h2, h⟩ := bind_ok.mp h
  steps [credit, Curve.add] at h2
  obtain ⟨-, rfl⟩ := h2
  obtain ⟨v, s3, h3, h⟩ := bind_ok.mp h
  obtain ⟨-, rfl, -⟩ := buffer_filled h3
  obtain ⟨_, s4, h4, h5⟩ := bind_ok.mp h
  rw [(outside_same a (pot_capped a h5).2.2).2.2.1, (outside_same a (fee_words a h4).2).2.2.1]
  simp (discharger := decide) only [other_word a]

/-! ### A sale -/

/-- The seller's part of the pot: `floor(pot x shares / issued)`, and all of it for the last shares. -/
def partAmount (pot shares outstanding out : UInt64) : UInt64 :=
  if shares = outstanding then pot else UInt64.ofNat (pot.toNat * shares.toNat / out.toNat)

/-- The seller's part leaves the pot, and nothing else changes. A fair launch has no part and writes nothing. -/
theorem part_taken {x shares outstanding v : UInt64} {s t : SvmState} (h : takePart (x + 88) shares outstanding s = .ok v t) :
    (Fair s x → v = 0 ∧ t = s) ∧ (¬Fair s x →
    v = partAmount (s.readU64 (x + 88 + Crv.pot)) shares outstanding (issuedOf s x) ∧
    t = s.writeU64 (x + 88 + Crv.pot) (s.readU64 (x + 88 + Crv.pot) - v) ∧
    (shares ≠ outstanding → v.toNat = at_ s x Crv.pot * shares.toNat / (issuedOf s x).toNat)) := by
  unfold takePart at h
  obtain ⟨kind, _, h0, k0⟩ := bind_ok.mp h
  obtain ⟨rfl, q⟩ := load8_ok.mp h0
  obtain rfl := q.symm
  unfold Fair
  split at k0
  · rename_i z
    have z := eq_of_beq z
    obtain ⟨rfl, rfl⟩ := pure_ok.mp k0
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun n => absurd z n⟩
  rename_i z
  have z : s.readU8 (x + 88 + Crv.kind) ≠ kindFair := fun e => z (by rw [e]; exact beq_self_eq_true _)
  refine ⟨fun f => absurd f z, fun _ => ?_⟩
  obtain ⟨pot, _, h1, k1⟩ := bind_ok.mp k0
  obtain ⟨rfl, q⟩ := load64_ok.mp h1
  obtain rfl := q.symm
  unfold partAmount
  dsimp only at k1
  split at k1
  · rename_i z
    have z := eq_of_beq z
    obtain ⟨_, _, e1, e2⟩ := bind_ok.mp k1
    obtain ⟨rfl, q⟩ := pure_ok.mp e1
    obtain rfl := q.symm
    obtain ⟨_, _, e3, e4⟩ := bind_ok.mp e2
    obtain rfl := store64_ok.mp e3
    obtain ⟨rfl, rfl⟩ := pure_ok.mp e4
    exact ⟨by rw [ite_eq_left z], rfl, fun n => absurd z n⟩
  · rename_i z
    have z : shares ≠ outstanding := fun e => z (by rw [e]; exact beq_self_eq_true _)
    obtain ⟨n, _, h2, k2⟩ := bind_ok.mp k1
    obtain ⟨rfl, q⟩ := issued_ok h2
    obtain rfl := q.symm
    obtain ⟨q, _, h3, k3⟩ := bind_ok.mp k2
    obtain ⟨-, hq, q⟩ := (mulDiv64_ok_iff ..).mp h3
    obtain rfl := q.symm
    obtain ⟨_, _, e3, e4⟩ := bind_ok.mp k3
    obtain rfl := store64_ok.mp e3
    obtain ⟨rfl, rfl⟩ := pure_ok.mp e4
    exact ⟨by rw [ite_eq_right z, ← hq, UInt64.ofNat_toNat], rfl, fun _ => hq⟩

theorem part_taken_owed {x shares outstanding v : UInt64} {s t : SvmState} (a : Account x)
    (h : takePart (x + 88) shares outstanding s = .ok v t) (le : shares.toNat ≤ (issuedOf s x).toNat) :
    owed t x + v.toNat = owed s x ∧ v.toNat ≤ at_ s x Crv.pot ∧ Wrote (x.toNat + 88 + 608) 32 s t := by
  obtain ⟨fair, other⟩ := part_taken h
  by_cases f : Fair s x
  · obtain ⟨rfl, rfl⟩ := fair f
    exact ⟨Nat.add_zero _, Nat.zero_le _, ⟨fun _ _ => rfl, rfl, rfl⟩⟩
  obtain ⟨h1, rfl, h2⟩ := other f
  have small : v.toNat ≤ at_ s x Crv.pot := by
    by_cases z : shares = outstanding
    · rw [h1]; unfold partAmount; rw [ite_eq_left z]; exact Nat.le_refl _
    · rw [h2 z]
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm (issuedOf s x).toNat]
      exact Nat.mul_le_mul_left _ le
  have e := sub_ok small
  refine ⟨?_, small, in_record a _ (by decide) (by decide) (by decide)⟩
  unfold owed kept at_ at *
  simp (discharger := decide) only [other_word a, SvmState.readU64_writeU64_same]
  omega

/-! ### The endings -/

/-- **What an overtaken curve without holders gives up**: buffer and part of the pool become ownerless, and all counters
    together stay the same. A curve that nobody overtook keeps both for the next holders. -/
theorem buffer_retired {x : UInt64} {u : Unit} {s t : SvmState} (a : Account x) (h : retire (x + 88) s = .ok u t) :
    owed t x = owed s x ∧ at_ t x Crv.pot = at_ s x Crv.pot ∧ at_ t x Crv.protocol = at_ s x Crv.protocol ∧
    at_ t x Crv.carry = at_ s x Crv.carry ∧ t.readU64 (x + 88 + Crv.reserve) = s.readU64 (x + 88 + Crv.reserve) ∧
    (s.readU8 (x + 88 + Crv.overtaken) = 0 → t = s) ∧
    (s.readU8 (x + 88 + Crv.overtaken) ≠ 0 → at_ t x Crv.buffer = 0 ∧ at_ t x Crv.poolPart = 0) := by
  unfold retire at h
  obtain ⟨o, _, h1, k1⟩ := bind_ok.mp h
  obtain ⟨rfl, q⟩ := load8_ok.mp h1
  obtain rfl := q.symm
  split at k1
  · rename_i z
    steps [count, credit, Curve.add] at k1
    obtain ⟨g1, g2, rfl⟩ := k1
    unfold owed kept at_
    simp (discharger := decide) only [other_word a, SvmState.readU64_writeU64_same] at g2 ⊢
    have e1 := sum_ok g1
    have e2 := sum_ok g2
    refine ⟨?_, trivial, trivial, trivial, trivial, fun q => absurd q (by simpa using z), fun _ => ⟨rfl, rfl⟩⟩
    have : (0 : UInt64).toNat = 0 := rfl
    omega
  · rename_i z
    obtain ⟨-, rfl⟩ := pure_ok.mp k1
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun q => absurd (by simpa using z) q⟩

/-- The words that count the money in the fee escrow, the carry, and the mark of an overtaken curve are the same. -/
structure SameCounters (s t : SvmState) (x : UInt64) : Prop where
  buffer : t.readU64 (x + 88 + Crv.buffer) = s.readU64 (x + 88 + Crv.buffer)
  pot : t.readU64 (x + 88 + Crv.pot) = s.readU64 (x + 88 + Crv.pot)
  poolPart : t.readU64 (x + 88 + Crv.poolPart) = s.readU64 (x + 88 + Crv.poolPart)
  protocol : t.readU64 (x + 88 + Crv.protocol) = s.readU64 (x + 88 + Crv.protocol)
  ownerless : t.readU64 (x + 88 + Crv.ownerlessHeld) = s.readU64 (x + 88 + Crv.ownerlessHeld)
  carry : t.readU64 (x + 88 + Crv.carry) = s.readU64 (x + 88 + Crv.carry)
  overtaken : t.readU8 (x + 88 + Crv.overtaken) = s.readU8 (x + 88 + Crv.overtaken)

theorem SameCounters.trans {s t w : SvmState} {x : UInt64} (h : SameCounters s t x) (k : SameCounters t w x) : SameCounters s w x :=
  ⟨k.1.trans h.1, k.2.trans h.2, k.3.trans h.3, k.4.trans h.4, k.5.trans h.5, k.6.trans h.6, k.7.trans h.7⟩

theorem SameCounters.owed {s t : SvmState} {x : UInt64} (h : SameCounters s t x) : owed t x = owed s x := by
  unfold CurveRecord.owed kept at_
  rw [h.buffer, h.pot, h.poolPart, h.protocol, h.ownerless]

theorem SameCounters.remainder {s t : SvmState} {x : UInt64} (h : SameCounters s t x) (r : Remainder s x) : Remainder t x := by
  unfold Remainder at_ at *
  rw [h.carry]; exact r

theorem word_byte {u : SvmState} {x o p v : UInt64} (a : Account x) (l : o.toNat ≤ 640) (k : p.toNat ≤ 640)
    (d : o.toNat + 8 ≤ p.toNat ∨ p.toNat + 1 ≤ o.toNat) :
    (u.writeU64 (x + 88 + o) v).readU8 (x + 88 + p) = u.readU8 (x + 88 + p) := by
  have h2 := a.2
  have e1 := field_at a l
  have e2 := field_at a k
  exact (wrote64 u (p := x + 88 + o) (v := v) (by omega)).mem _ (by omega)

theorem byte_word {u : SvmState} {x o p : UInt64} {v : UInt8} (a : Account x) (l : o.toNat ≤ 640) (k : p.toNat ≤ 640)
    (d : o.toNat + 1 ≤ p.toNat ∨ p.toNat + 8 ≤ o.toNat) :
    (u.writeU8 (x + 88 + o) v).readU64 (x + 88 + p) = u.readU64 (x + 88 + p) := by
  have h2 := a.2
  have e1 := field_at a l
  have e2 := field_at a k
  exact (wrote8 u (p := x + 88 + o) (v := v)).r64 (by omega) (by omega)

theorem byte_byte {u : SvmState} {x o p : UInt64} {v : UInt8} (a : Account x) (l : o.toNat ≤ 640) (k : p.toNat ≤ 640) (d : o.toNat ≠ p.toNat) :
    (u.writeU8 (x + 88 + o) v).readU8 (x + 88 + p) = u.readU8 (x + 88 + p) := by
  have h2 := a.2
  have e1 := field_at a l
  have e2 := field_at a k
  exact (wrote8 u (p := x + 88 + o) (v := v)).mem _ (by omega)

/-- The record of a sale: the reserve falls by the price, the issued shares by those sold, and no counter changes. -/
theorem sale_recorded {x shares out fee : UInt64} {u : Unit} {s t : SvmState} (a : Account x)
    (h : sellRecord (x + 88) shares out fee s = .ok u t) :
    SameCounters s t x ∧ t.readU64 (x + 88 + Crv.reserve) = s.readU64 (x + 88 + Crv.reserve) - out ∧
    t.readU64 (x + 88 + Crv.target) = s.readU64 (x + 88 + Crv.target) ∧
    (t.readU64 (x + 88 + Crv.virtualShares)).toNat = (s.readU64 (x + 88 + Crv.virtualShares)).toNat + shares.toNat := by
  steps [sellRecord, count, Curve.add] at h
  obtain ⟨g, rfl⟩ := h
  simp (discharger := decide) only [other_word a] at g
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor <;> simp (discharger := decide) only [other_word a, word_byte a]
  · simp (discharger := decide) only [other_word a, SvmState.readU64_writeU64_same]
  · simp (discharger := decide) only [other_word a]
  · simp (discharger := decide) only [other_word a, SvmState.readU64_writeU64_same]
    exact sum_ok g

/-- A restart of the price path leaves no reserve and no issued share, and changes no counter. -/
theorem restart_recorded {x : UInt64} {u : Unit} {s t : SvmState} (a : Account x) (h : startCurve (x + 88) s = .ok u t) :
    SameCounters s t x ∧ t.readU64 (x + 88 + Crv.reserve) = 0 ∧ issuedOf t x = 0 := by
  have e376 (o : UInt64) : x + 88 + Crv.release + o = x + 88 + (Crv.release + o) := UInt64.add_assoc _ _ _
  steps [startCurve, clearKey] at h
  obtain rfl := h
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> simp (discharger := decide) only [e376, other_word a, word_byte a, byte_word a, byte_byte a]
  · simp (discharger := decide) only [e376, other_word a, byte_word a, SvmState.readU64_writeU64_same]
  · unfold issuedOf
    simp (discharger := decide) only [e376, other_word a, byte_word a, SvmState.readU64_writeU64_same]
    exact UInt64.sub_self _

/-- **The record of a recovery reset**: the reserve joins the counters, the pot becomes ownerless, and the curve starts
    again without reserve. -/
theorem reset_recorded {x reserve : UInt64} {u : Unit} {s t : SvmState} (a : Account x) (h : resetRecord (x + 88) reserve s = .ok u t) :
    owed t x = owed s x + reserve.toNat ∧ at_ t x Crv.pot = 0 ∧ t.readU64 (x + 88 + Crv.reserve) = 0 ∧
    (s.readU8 (x + 88 + Crv.overtaken) = 0 → at_ t x Crv.buffer = at_ s x Crv.buffer) := by
  unfold resetRecord at h
  obtain ⟨p, _, h1, k1⟩ := bind_ok.mp h
  obtain ⟨rfl, q⟩ := load64_ok.mp h1
  obtain rfl := q.symm
  obtain ⟨left, s1, h2, k2⟩ := bind_ok.mp k1
  steps [Curve.add] at h2
  obtain ⟨g1, rfl, q⟩ := h2
  obtain rfl := q.symm
  obtain ⟨_, s2, h3, k3⟩ := bind_ok.mp k2
  steps [count] at h3
  obtain rfl := h3
  obtain ⟨_, s3, h4, k4⟩ := bind_ok.mp k3
  steps [credit, Curve.add] at h4
  obtain ⟨g2, rfl⟩ := h4
  obtain ⟨_, s4, h5, k5⟩ := bind_ok.mp k4
  obtain rfl := store64_ok.mp h5
  obtain ⟨_, s5, h6, h7⟩ := bind_ok.mp k5
  obtain ⟨same, r6, -⟩ := restart_recorded a h6
  obtain ⟨o7, p7, -, -, r7, n7, -⟩ := buffer_retired a h7
  have e1 := sum_ok g1
  have e2 := sum_ok g2
  simp (discharger := decide) only [other_word a] at e2
  refine ⟨?_, ?_, r7.trans r6, fun l => ?_⟩
  · rw [o7, same.owed]
    unfold owed kept at_
    simp (discharger := decide) only [other_word a, SvmState.readU64_writeU64_same]
    have : (0 : UInt64).toNat = 0 := rfl
    omega
  · rw [p7]; unfold at_; rw [same.pot, SvmState.readU64_writeU64_same]; rfl
  · rw [n7 (by rw [same.overtaken]; simp (discharger := decide) only [word_byte a]; exact l)]
    unfold at_; rw [same.buffer]
    simp (discharger := decide) only [other_word a]

/-- **What a handover records**: the reserve receiver gets the reserve and `extra`, the buffer receiver the rest of buffer,
    pot and part of the pool, together exactly what the record held. Nothing of the three stays. -/
theorem paid_recorded {x extra : UInt64} {u : Unit} {s t : SvmState} (a : Account x) (le : extra.toNat ≤ kept s x)
    (h : recordPaid (x + 88) extra s = .ok u t) :
    at_ t x Crv.capitalPaid = at_ s x Crv.reserve + extra.toNat ∧ at_ t x Crv.capitalPaid + at_ t x Crv.bufferPaid = at_ s x Crv.reserve + kept s x ∧
    kept t x = 0 ∧ at_ t x Crv.protocol = at_ s x Crv.protocol ∧ at_ t x Crv.ownerlessHeld = at_ s x Crv.ownerlessHeld ∧
    t.readU64 (x + 88 + Crv.reserve) = s.readU64 (x + 88 + Crv.reserve) := by
  steps [recordPaid, feesKept, Curve.add] at h
  obtain ⟨g1, g2, g3, rfl⟩ := h
  have e1 := sum_ok g1
  have e2 := sum_ok g2
  unfold kept at_ at *
  simp (discharger := decide) only [other_word a, SvmState.readU64_writeU64_same] at g3 ⊢
  have e3 := sum_ok g3
  have e4 := sub_ok (a := s.readU64 (x + 88 + Crv.buffer) + (s.readU64 (x + 88 + Crv.pot) + s.readU64 (x + 88 + Crv.poolPart))) (b := extra)
    (by omega)
  refine ⟨e3, by omega, rfl, trivial, trivial, trivial⟩

/-- **What a sweep records**: the protocol's part and the ownerless money are paid; buffer, pot and part of the pool stay. -/
theorem sweep_recorded {x plan : UInt64} {u : Unit} {s t : SvmState} (a : Account x) (h : commitSweep (x + 88) plan s = .ok u t) :
    at_ t x Crv.buffer = at_ s x Crv.buffer ∧ at_ t x Crv.pot = at_ s x Crv.pot ∧ at_ t x Crv.poolPart = at_ s x Crv.poolPart ∧
    at_ t x Crv.protocol = 0 ∧ at_ t x Crv.ownerlessHeld = 0 ∧ t.readU64 (x + 88 + Crv.reserve) = s.readU64 (x + 88 + Crv.reserve) := by
  steps [commitSweep, count] at h
  obtain rfl := h
  unfold at_
  simp (discharger := decide) only [other_word a, SvmState.readU64_writeU64_same]
  exact ⟨trivial, trivial, trivial, rfl, rfl, trivial⟩

/-! ### Whole trades: the counters before the first and after the last write -/

/-- The words and bytes of the record are the same, except for the release and the evidence at 376 to 503. -/
def SameBooks (s t : SvmState) (x : UInt64) : Prop :=
  ∀ o : UInt64, o.toNat ≤ 640 → o.toNat + 8 ≤ 376 ∨ 504 ≤ o.toNat →
    t.readU64 (x + 88 + o) = s.readU64 (x + 88 + o) ∧ t.readU8 (x + 88 + o) = s.readU8 (x + 88 + o)

theorem SameBooks.counters {s t : SvmState} {x : UInt64} (h : SameBooks s t x) : SameCounters s t x :=
  ⟨(h _ (by decide) (by decide)).1, (h _ (by decide) (by decide)).1, (h _ (by decide) (by decide)).1, (h _ (by decide) (by decide)).1,
    (h _ (by decide) (by decide)).1, (h _ (by decide) (by decide)).1, (h _ (by decide) (by decide)).2⟩

theorem SameBooks.reserve {s t : SvmState} {x : UInt64} (h : SameBooks s t x) : t.readU64 (x + 88 + Crv.reserve) = s.readU64 (x + 88 + Crv.reserve) :=
  (h _ (by decide) (by decide)).1

theorem SameBooks.issued {s t : SvmState} {x : UInt64} (h : SameBooks s t x) : issuedOf t x = issuedOf s x := by
  unfold issuedOf
  rw [(h Crv.target (by decide) (by decide)).1, (h Crv.virtualShares (by decide) (by decide)).1]

/-- What the record says after a sale: the counters grew by the fee and fell by the seller's part of the pot, the pot is
    within its cap, and the buffer is the same, unless the last shares of an overtaken curve were sold. -/
structure SaleBooks (s t : SvmState) (x shares supply fee part : UInt64) : Prop where
  owed : owed t x + part.toNat = owed s x + fee.toNat
  carry : Remainder t x
  buffer : shares ≠ supply ∨ s.readU8 (x + 88 + Crv.overtaken) = 0 → at_ t x Crv.buffer = at_ s x Crv.buffer
  pot : at_ t x Crv.pot ≤ capOf (issuedOf t x)
  whole : shares = supply → at_ t x Crv.pot = 0

theorem sale_books {x shares supply out fee part : UInt64} {u1 u3 u4 : Unit} {s b a1 a2 y z t : SvmState} (a : Account x)
    (e0 : SameBooks s b x) (h1 : shareFee (x + 88) fee b = .ok u1 a1) (h2 : takePart (x + 88) shares supply a1 = .ok part a2)
    (e2 : SameBooks a2 y x) (h3 : sellRecord (x + 88) shares out fee y = .ok u3 z)
    (h4 : (if (shares == supply) = true then (startCurve (x + 88) >>= fun _ => capPot (x + 88) >>= fun _ => retire (x + 88))
      else capPot (x + 88)) z = .ok u4 t)
    (r : Remainder s x) (le : shares.toNat ≤ (issuedOf s x).toNat) : SaleBooks s t x shares supply fee part := by
  have rb := e0.counters.remainder r
  have o1 := fee_shared_owed a rb h1
  obtain ⟨-, -, -, -, r1, w1⟩ := fee_shared a rb h1
  have k1 := outside_same a w1
  obtain ⟨o2, -, w2⟩ := part_taken_owed a h2 (by rw [k1.2.2.2, e0.issued]; exact le)
  have k2 := outside_same a w2
  have over2 : a2.readU8 (x + 88 + Crv.overtaken) = s.readU8 (x + 88 + Crv.overtaken) := by
    have big := a.2
    have e := field_at a (o := Crv.overtaken) (by decide)
    have n : Crv.overtaken.toNat = 11 := rfl
    exact (w2.mem _ (by omega)).trans ((w1.mem _ (by omega)).trans (e0 Crv.overtaken (by decide) (by decide)).2)
  have c2 : a2.readU64 (x + 88 + Crv.carry) = a1.readU64 (x + 88 + Crv.carry) := by
    obtain ⟨fair, other⟩ := part_taken h2
    by_cases f : Fair a1 x
    · rw [(fair f).2]
    · rw [(other f).2.1]
      exact other_word a (by decide) (by decide) (by decide)
  have r2 : Remainder a2 x := by unfold Remainder at_; rw [c2]; exact r1
  obtain ⟨same, -, -, -⟩ := sale_recorded a h3
  have all := e2.counters.trans same
  have ob := e0.counters.owed
  have oz : CurveRecord.owed z x + part.toNat = CurveRecord.owed s x + fee.toNat := by rw [all.owed]; omega
  have rz := all.remainder r2
  have bz : at_ z x Crv.buffer = at_ s x Crv.buffer := by
    unfold at_
    rw [all.buffer]
    exact k2.1.trans (k1.1.trans (congrArg UInt64.toNat e0.counters.buffer))
  split at h4
  · rename_i q
    have q := eq_of_beq q
    obtain ⟨_, v, h5, h6'⟩ := bind_ok.mp h4
    obtain ⟨_, v', hc, h6⟩ := bind_ok.mp h6'
    obtain ⟨sv, -, iv⟩ := restart_recorded a h5
    obtain ⟨p7, -, w7⟩ := pot_capped a hc
    have k7 := outside_same a w7
    obtain ⟨o7, q7, c7⟩ := pot_capped_owed a hc
    obtain ⟨o6, p6, -, c6, -, n6, -⟩ := buffer_retired a h6
    have none : limitOf v x = 0 := by
      have := limit_le v x
      rw [iv] at this
      have z : capOf 0 = 0 := by decide
      omega
    have zero : at_ t x Crv.pot = 0 := by rw [p6, p7, none]; omega
    have o7' : CurveRecord.owed v' x = CurveRecord.owed v x := by unfold CurveRecord.owed at *; omega
    refine ⟨by rw [o6, o7', sv.owed]; exact oz,
      by unfold Remainder; rw [c6, c7]; exact sv.remainder rz, fun l => ?_, by omega, fun _ => zero⟩
    have l := l.resolve_left fun n => n q
    have over7 : v'.readU8 (x + 88 + Crv.overtaken) = v.readU8 (x + 88 + Crv.overtaken) := by
      have big := a.2
      have e := field_at a (o := Crv.overtaken) (by decide)
      have n : Crv.overtaken.toNat = 11 := rfl
      exact w7.mem _ (by omega)
    rw [n6 (by rw [over7, sv.overtaken, all.overtaken, over2]; exact l)]
    rw [k7.1, ← bz]; unfold at_; rw [sv.buffer]
  · rename_i q
    obtain ⟨p6, -, w6⟩ := pot_capped a h4
    have k6 := outside_same a w6
    obtain ⟨o6, q6, c6⟩ := pot_capped_owed a h4
    refine ⟨?_, by unfold Remainder; rw [c6]; exact rz, fun _ => k6.1.trans bz,
      by rw [p6, k6.2.2.2]; exact Nat.le_trans (Nat.min_le_right _ _) (limit_le _ _),
      fun e => absurd (by rw [e]; exact beq_self_eq_true _) q⟩
    have k := k6.2.1
    unfold CurveRecord.owed at oz ⊢
    omega

/-- A sale takes exactly `out` from the recorded reserve. -/
theorem sale_reserve {x shares supply out fee : UInt64} {u3 u4 : Unit} {y z t : SvmState} (a : Account x)
    (h3 : sellRecord (x + 88) shares out fee y = .ok u3 z)
    (h4 : (if (shares == supply) = true then (startCurve (x + 88) >>= fun _ => capPot (x + 88) >>= fun _ => retire (x + 88))
      else capPot (x + 88)) z = .ok u4 t)
    (le : out.toNat ≤ (y.readU64 (x + 88 + Crv.reserve)).toNat) (all : shares = supply → out = y.readU64 (x + 88 + Crv.reserve)) :
    (t.readU64 (x + 88 + Crv.reserve)).toNat + out.toNat = (y.readU64 (x + 88 + Crv.reserve)).toNat := by
  obtain ⟨-, r3, -, -⟩ := sale_recorded a h3
  split at h4
  · rename_i q
    obtain ⟨_, v, h5, h6'⟩ := bind_ok.mp h4
    obtain ⟨_, v', hc, h6⟩ := bind_ok.mp h6'
    obtain ⟨-, r5, -⟩ := restart_recorded a h5
    obtain ⟨-, -, w7⟩ := pot_capped a hc
    obtain ⟨-, -, -, -, r6, -, -⟩ := buffer_retired a h6
    rw [r6, (outside_same a w7).2.2.1, r5, all (eq_of_beq q)]
    exact Nat.zero_add _
  · obtain ⟨-, -, w⟩ := pot_capped a h4
    rw [(outside_same a w).2.2.1, r3, sub_ok le]
    omega

/-- What the record says after a purchase: the counters grew by the entry and the fee, the buffer took what it missed to
    80 of 10,000 parts of the new reserve, and the pot is within its cap. -/
structure BuyBooks (s t : SvmState) (x entry fee : UInt64) : Prop where
  owed : owed t x = owed s x + entry.toNat + fee.toNat
  carry : Remainder t x
  buffer : at_ t x Crv.buffer = at_ s x Crv.buffer + min fee.toNat ((t.readU64 (x + 88 + Crv.reserve) * 80 / 10000).toNat - at_ s x Crv.buffer)
  pot : at_ t x Crv.pot ≤ capOf (issuedOf t x)

theorem buy_books {x entry fee : UInt64} {u : Unit} {s z t : SvmState} (a : Account x) (e : SameCounters s z x)
    (h : buyFee (x + 88) entry fee z = .ok u t) (r : Remainder s x) : BuyBooks s t x entry fee := by
  obtain ⟨o, -, b, p, c, q⟩ := fee_bought a (e.remainder r) h
  have eb : at_ z x Crv.buffer = at_ s x Crv.buffer := congrArg UInt64.toNat e.buffer
  exact ⟨by rw [o, e.owed], c, by rw [b, eb, q], p⟩

end PerpUpG0004.CurveRecord
