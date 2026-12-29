-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import PerpUpG0004.PriceStep

/-!
# A look moves `M` by at most the cap, toward the sample, within the range of prices

`mark_moves` speaks of one look at a state with `M` and the pending value in the range and parameters that `Init`
accepts. `PriceHistory.lean` shows that every state of a price account that the program ever reaches is such a state.
-/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith

namespace PerpUpG0004.PriceCap
open PerpUpG0004.Price PerpUpG0004.PriceStep

/-- The range of a price, 0.01 to 1,000,000 USDC in millionths, in plain numbers. -/
theorem fits_iff (p : UInt64) : priceFits p = true ↔ 10000 ≤ p.toNat ∧ p.toNat ≤ 1000000000000 := by
  unfold priceFits
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le]
  exact Iff.rfl

/-- The bounds of the parameters in plain numbers. -/
structure Fit (p : Params) : Prop where
  rest : 1 ≤ (low16 p.timing).toNat
  gap : (low16 p.timing).toNat < (third16 p.timing).toNat
  cap : 1 ≤ (top16 p.timing).toNat ∧ (top16 p.timing).toNat ≤ 1000
  least : 1 ≤ (low16 p.counts).toNat
  first : (low16 p.counts).toNat ≤ (second16 p.counts).toNat
  floor : (third16 p.counts).toNat ≤ (top16 p.counts).toNat
  ceiling : (top16 p.counts).toNat ≤ 10000

theorem fit_of {p : Params} (h : paramsFit p = true) : Fit p := by
  unfold paramsFit at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, ⟨h3, h4⟩, h5, h6, h7, h8⟩

/-- A share of a price in basis points, rounded down. -/
theorem share {a b q : UInt64} (h : (Scalar.mulDiv a b BPS).eval = .ok q) :
    q.toNat = a.toNat * b.toNat / 10000 := (mulDivFloor_exact h).2.2.1

theorem share_le {a b q : UInt64} (h : (Scalar.mulDiv a b BPS).eval = .ok q) (few : b.toNat ≤ 1000) :
    q.toNat ≤ a.toNat / 10 := by
  rw [share h]
  have := Nat.mul_le_mul_left a.toNat few
  omega

/-! ### The choices of a look are among its three values -/

theorem pick_cases {P : UInt64 → Prop} (c : Bool) {a b : UInt64} (yes : c = true → P a) (no : c = false → P b) :
    P (pick c a b) := by
  cases c
  · exact no rfl
  · exact yes rfl

theorem closer_among (pending look mark : UInt64) :
    closer pending look mark = mark ∨ closer pending look mark = look ∨ closer pending look mark = pending := by
  unfold closer
  split
  · exact .inl rfl
  · split
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

theorem nearest_among (pending look mark : UInt64) :
    nearest pending look mark = look ∨ nearest pending look mark = pending := by
  unfold nearest
  split
  · exact .inl rfl
  · exact .inr rfl

/-- `w` lies between `m` and `v`, no further than `most` from `m`, and it is `v` unless it is exactly `most` away. -/
structure Toward (m v most w : Nat) : Prop where
  up : w ≤ m + most
  down : m ≤ w + most
  rises : m ≤ v → m ≤ w ∧ w ≤ v
  falls : v ≤ m → v ≤ w ∧ w ≤ m
  whole : w = v ∨ w = m + most ∧ w < v ∨ w + most = m ∧ v < w

theorem clamp_toward {v mark most : UInt64} (low : most.toNat ≤ mark.toNat) (high : mark.toNat + most.toNat < 2 ^ 64) :
    Toward mark.toNat v.toNat most.toNat (clamp v mark most).toNat := by
  have less : (mark - most).toNat = mark.toNat - most.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr low)
  have more : (mark + most).toNat = mark.toNat + most.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt high]
  unfold clamp
  split
  · next h =>
    rw [UInt64.lt_iff_toNat_lt, less] at h
    rw [less]
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · next h =>
    rw [UInt64.lt_iff_toNat_lt, less] at h
    split
    · next h' =>
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, more] at h'
      rw [more]
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · next h' =>
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, more] at h'
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- What a look does to `M`. Without a sample `M` stays. With a sample it moves toward the value `v` of the sample by at
most `capBps` ten-thousandths of itself, rounded down, never past `v`, and it reaches `v` unless the cap stops it. -/
theorem mark_moves {s : State} {x : Looked} {slot time : UInt64} {r : Price.Step} {most low high : UInt64}
    (looks : Looks s x slot time r most low high) (mark : priceFits s.mark = true)
    (params : paramsFit ⟨s.timing, s.counts⟩ = true) :
    most.toNat = s.mark.toNat * (top16 s.timing).toNat / 10000 ∧
    (sampleAt s slot time = 0 → r.mark = s.mark) ∧
    (sampleAt s slot time ≠ 0 →
      Toward s.mark.toNat (valueOf s x.spot).toNat most.toNat r.mark.toNat) := by
  have cap := (fit_of params).cap
  have range := (fits_iff _).mp mark
  have small := share_le looks.most_is cap.2
  refine ⟨share looks.most_is, fun none => ?_, fun some_ => ?_⟩
  · rw [looks.mark, none]
    rfl
  · rw [looks.mark, show (sampleAt s slot time != 0) = true from bne_iff_ne.mpr some_]
    exact clamp_toward (by omega) (by omega)

/-- `M` changes by at most `capBps` ten-thousandths of itself, whatever the look saw. -/
theorem mark_within {s : State} {x : Looked} {slot time : UInt64} {r : Price.Step} {most low high : UInt64}
    (looks : Looks s x slot time r most low high) (mark : priceFits s.mark = true)
    (params : paramsFit ⟨s.timing, s.counts⟩ = true) :
    r.mark.toNat ≤ s.mark.toNat + s.mark.toNat * (top16 s.timing).toNat / 10000 ∧
      s.mark.toNat ≤ r.mark.toNat + s.mark.toNat * (top16 s.timing).toNat / 10000 := by
  obtain ⟨is, stays, moves⟩ := mark_moves looks mark params
  rw [← is]
  by_cases sample : sampleAt s slot time = 0
  · rw [stays sample]
    exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  · exact ⟨(moves sample).up, (moves sample).down⟩

/-- `M`, the pending value and a price that the look publishes are in the range. -/
theorem mark_in_range {s : State} {x : Looked} {slot time : UInt64} {r : Price.Step} {most low high : UInt64}
    (looks : Looks s x slot time r most low high) (mark : priceFits s.mark = true)
    (pending : priceFits s.pending = true) (params : paramsFit ⟨s.timing, s.counts⟩ = true) :
    priceFits r.mark = true ∧ priceFits r.pending = true := by
  obtain ⟨_, stays, moves⟩ := mark_moves looks mark params
  constructor
  · by_cases sample : sampleAt s slot time = 0
    · rw [stays sample]
      exact mark
    · have toward := moves sample
      have value : priceFits (valueOf s x.spot) = true := by
        rcases closer_among s.pending x.spot s.mark with h | h | h
        all_goals
          unfold valueOf
          rw [h]
          first | exact mark | exact looks.fits | exact pending
      rw [fits_iff] at mark value ⊢
      have := toward.rises
      have := toward.falls
      omega
  · rw [looks.pending]
    refine pick_cases (P := fun p => priceFits p = true) _ (fun _ => looks.fits) fun _ => ?_
    rcases nearest_among s.pending x.spot s.mark with h | h
    · rw [h]
      exact looks.fits
    · rw [h]
      exact pending

end PerpUpG0004.PriceCap
