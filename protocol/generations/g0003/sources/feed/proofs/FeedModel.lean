/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Arithmetic and transition model of the FEED (INTERFACE.md sections 8.3, 8.4 and 8.6) and the FEED
  theorems of section 17: TH-24, 25, 26, 28, 29 and 33.

  Two kinds of statements:
  * TH-24, 25, 28 and 33 are about the definitions of `PerpUpG0003/Feed/Math.lean`, which the program
    imports and computes with, on 64-bit words. They say what those definitions return. They do not
    say that the compiled program calls them with the right account fields.
  * TH-26 and 29 are about the transition model below. It decides with the same definitions, but
    how it reads and stores accounts is written here a second time. Nothing here shows that a
    compiled program implements the model.

  Modelling choices
  * A round is taken after steps 1 to 10 of section 8.3. That it was signed, fresh, rebuilt to its
    digest and agreed by two venues is an assumption, not a result.
  * Digests are numbers and are only compared. No statement says that different rounds have
    different digests.
  * Times and slots are 64-bit words. The program refuses times before 1970 (1010).
  * Account 4 is a predecessor state or nothing. That the program reads the right account there
    (1036) is outside the model.
  * One step is one `Aggregate` or one `Publish`. A refusal is `none`; that a failed instruction
    leaves no trace is a property of the runtime.

  Left out, per instruction
  * Observe: the whole instruction with signature, message, clock, address and time ordering of a
    record.
  * Aggregate: data length, account list, privileges, owners, sizes, magics, addresses and reserved
    bytes; peers, venues, pools, freshness, digest and WSOL pairing; the refusals 1009, 1013, 1015,
    1018 and 1039.
  * InitMintRef, InitPrice: the whole instructions with address search and funding.
  * Publish: account checks and the constant fields of a price account.
  No theorem bounds the number of consecutive armings, and none says that a publisher publishes.
-/
import PerpUpG0003.Feed.Math

namespace PerpUpG0003.FeedModel
open PerpUpG0003.Feed

/-! ### TH-33: a round below the threshold is never accepted

    `signerBit` turns the three comparisons of the signing key with the compiled keys into the signer
    that `Observe` stores in the record and in its address. `Aggregate` asks `oneSigner` or, with a
    threshold of two, `twoSigners`. -/

/-- A key that is none of the compiled ones has no signer, and with 0 `Observe` refuses (1004). -/
theorem th33_unknown_key_has_no_signer (count : UInt64) : signerBit count false false false = 0 := by simp [signerBit]

/-- A signer stands for one compiled key, and an empty key slot has none. -/
theorem th33_signer_is_one_key (count : UInt64) (a b c : Bool) :
    signerBit count a b c = 0 ∨ (signerBit count a b c = 1 ∧ a = true) ∨
      (signerBit count a b c = 2 ∧ b = true ∧ 2 ≤ count.toNat) ∨ (signerBit count a b c = 4 ∧ c = true ∧ 3 ≤ count.toNat) := by
  have h2 : count ≥ 2 ↔ 2 ≤ count.toNat := UInt64.le_iff_toNat_le
  have h3 : count ≥ 3 ↔ 3 ≤ count.toNat := UInt64.le_iff_toNat_le
  unfold signerBit
  cases a <;> cases b <;> cases c <;> by_cases x : 2 ≤ count.toNat <;> by_cases y : 3 ≤ count.toNat <;> simp [h2, h3, x, y] <;> omega

/-- One report is accepted only from a compiled key, both of its records from the same one. -/
theorem th33_one_of_one (a b : UInt64) : oneSigner a b = true ↔ a = b ∧ a ≠ 0 := by
  simp only [oneSigner, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; exact And.comm

/-- Two reports are accepted only from two different compiled keys. -/
theorem th33_two_reports (a b c d : UInt64) : twoSigners a b c d = true ↔ a = b ∧ c = d ∧ a ≠ 0 ∧ c ≠ 0 ∧ a ≠ c := by
  simp only [twoSigners, oneSigner, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; grind

/-- How many different compiled keys are behind a list of signers. -/
def keysBehind (signers : List UInt64) : Nat := ([1, 2, 4].filter fun k => signers.contains k).length

/-- **A round below the threshold is never accepted.** With a threshold of two, records whose signers
    are compiled keys pass only when at least two different keys are behind them. -/
theorem th33_below_the_threshold (count : UInt64) (k : Fin 4 → Bool × Bool × Bool)
    (h : twoSigners (signerBit count (k 0).1 (k 0).2.1 (k 0).2.2) (signerBit count (k 1).1 (k 1).2.1 (k 1).2.2)
      (signerBit count (k 2).1 (k 2).2.1 (k 2).2.2) (signerBit count (k 3).1 (k 3).2.1 (k 3).2.2) = true) :
    2 ≤ keysBehind [signerBit count (k 0).1 (k 0).2.1 (k 0).2.2, signerBit count (k 1).1 (k 1).2.1 (k 1).2.2,
      signerBit count (k 2).1 (k 2).2.1 (k 2).2.2, signerBit count (k 3).1 (k 3).2.1 (k 3).2.2] := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (th33_two_reports _ _ _ _).1 h
  rw [← h1, ← h2]
  have a := th33_signer_is_one_key count (k 0).1 (k 0).2.1 (k 0).2.2
  have c := th33_signer_is_one_key count (k 2).1 (k 2).2.1 (k 2).2.2
  generalize signerBit count (k 0).1 (k 0).2.1 (k 0).2.2 = x at *
  generalize signerBit count (k 2).1 (k 2).2.1 (k 2).2.2 = y at *
  rcases a with a | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ <;> rcases c with c | ⟨c, -⟩ | ⟨c, -⟩ | ⟨c, -⟩ <;> subst a <;> subst c <;>
    first
    | contradiction
    | decide

/-- With one key alone no choice of records reaches a threshold of two. -/
theorem th33_one_key_is_not_enough (a b c d key : UInt64) (h : ∀ x ∈ [a, b, c, d], x = key ∨ x = 0) : twoSigners a b c d = false := by
  rw [Bool.eq_false_iff]
  intro t
  have := (th33_two_reports a b c d).1 t
  have := h a (by simp); have := h c (by simp)
  grind

/-! ### Words and numbers -/

theorem min_toNat (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
  by_cases h : a ≤ b
  · have h' := UInt64.le_iff_toNat_le.mp h
    simp only [UInt64.min_def, h, ite_true]; omega
  · have h' : ¬ a.toNat ≤ b.toNat := fun x => h (UInt64.le_iff_toNat_le.mpr x)
    simp only [UInt64.min_def, h, ite_false]; omega

theorem max_toNat (a b : UInt64) : (max a b).toNat = max a.toNat b.toNat := by
  by_cases h : a ≤ b
  · have h' := UInt64.le_iff_toNat_le.mp h
    simp only [UInt64.max_def, h, ite_true]; omega
  · have h' : ¬ a.toNat ≤ b.toNat := fun x => h (UInt64.le_iff_toNat_le.mpr x)
    simp only [UInt64.max_def, h, ite_false]; omega

theorem sub_toNat (a b : UInt64) (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr h)

theorem add_toNat (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem mul_toNat (a b : UInt64) (h : a.toNat * b.toNat < 2 ^ 64) : (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

/-- Distance of two numbers. -/
def gap (a b : Nat) : Nat := max a b - min a b

theorem distance_toNat (a b : UInt64) : (distance a b).toNat = gap a.toNat b.toNat := by
  unfold distance gap
  rw [sub_toNat _ _ (by rw [min_toNat, max_toNat]; omega), min_toNat, max_toNat]

theorem satSub_toNat (a b : UInt64) : (satSub a b).toNat = a.toNat - b.toNat := by
  unfold satSub
  by_cases h : a > b
  · have h' := UInt64.lt_iff_toNat_lt.mp h
    rw [ite_eq_left h, sub_toNat _ _ (by omega)]
  · have h' : ¬ b.toNat < a.toNat := fun x => h (UInt64.lt_iff_toNat_lt.mpr x)
    rw [ite_eq_right h]
    have : (0 : UInt64).toNat = 0 := rfl
    omega

theorem eq_of_toNat {a : UInt64} {n : Nat} (hn : n < 2 ^ 64) (h : a.toNat = n) : a = UInt64.ofNat n := by
  apply UInt64.toNat_inj.mp
  rw [h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]

/-- Every power the program forms is exact up to the exponent 8. -/
theorem pow10_toNat (k : UInt64) (h : k.toNat ≤ 8) : (pow10 k).toNat = 10 ^ k.toNat := by
  have hk : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 ∨ k.toNat = 8 := by omega
  rcases hk with h | h | h | h | h | h | h | h | h <;>
    (rw [eq_of_toNat (by decide) h]; decide)

theorem inBand_iff (p : UInt64) : inBand p = true ↔ 10000 ≤ p.toNat ∧ p.toNat < 100000000 := by
  unfold inBand
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  exact Iff.rfl

theorem eligible_iff (p : UInt64) : eligible p = true ↔ 10000000 ≤ p.toNat ∧ p.toNat < 1000000000 := by
  unfold eligible
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  exact Iff.rfl

theorem pow_le_of_le {a b : Nat} (h : a ≤ b) : 10 ^ a ≤ 10 ^ b := Nat.pow_le_pow_right (by decide) h

theorem band_scaled (p k : UInt64) (hp : p.toNat < 100000000) (hk : k.toNat ≤ 4) :
    (p * pow10 k).toNat = p.toNat * 10 ^ k.toNat ∧ p.toNat * 10 ^ k.toNat ≤ 999999990000 := by
  have h1 : 10 ^ k.toNat ≤ 10 ^ 4 := pow_le_of_le hk
  have h2 : p.toNat * 10 ^ k.toNat ≤ 99999999 * 10 ^ 4 := Nat.mul_le_mul (by omega) h1
  have h3 := pow10_toNat k (by omega)
  refine ⟨?_, by omega⟩
  rw [mul_toNat _ _ (by rw [h3]; omega), h3]

/-! ### TH-25: comparison, publication and intermediates -/

theorem allowance_toNat (dt : UInt64) : (allowance dt).toNat = min 3500 (500 + 50 * min dt.toNat 1000) := by
  unfold allowance
  have hm : (min dt 1000).toNat = min dt.toNat 1000 := min_toNat dt 1000
  have h50 : (50 * min dt 1000).toNat = 50 * min dt.toNat 1000 := by
    rw [mul_toNat _ _ (by rw [hm]; show 50 * min dt.toNat 1000 < _; omega), hm]; rfl
  have h500 : (500 + 50 * min dt 1000).toNat = 500 + 50 * min dt.toNat 1000 := by
    rw [add_toNat _ _ (by rw [h50]; show 500 + 50 * min dt.toNat 1000 < _; omega), h50]; rfl
  rw [min_toNat, h500]; rfl

theorem th25_allowance_bounds (dt : UInt64) : 500 ≤ (allowance dt).toNat ∧ (allowance dt).toNat ≤ 3500 := by
  rw [allowance_toNat]; omega

/-- A price at `unit` in the coarser of two units at most 4 apart: exact and at most 999,999,990,000. -/
theorem th25_operand (p u v : UInt64) (hp : inBand p = true) (hd : distance u v ≤ 4) :
    (atCoarser p u v).toNat = p.toNat * 10 ^ (v.toNat - u.toNat) ∧ (atCoarser p u v).toNat ≤ 999999990000 := by
  have hb := (inBand_iff p).mp hp
  have hg : gap u.toNat v.toNat ≤ 4 := by rw [← distance_toNat]; exact UInt64.le_iff_toNat_le.mp hd
  unfold atCoarser
  by_cases h : v > u
  · have h' := UInt64.lt_iff_toNat_lt.mp h
    have hs := sub_toNat v u (by omega)
    have hk : (v - u).toNat ≤ 4 := by unfold gap at hg; omega
    obtain ⟨h1, h2⟩ := band_scaled p (v - u) hb.2 hk
    rw [ite_eq_left h, h1, hs]
    rw [hs] at h2
    exact ⟨rfl, h2⟩
  · have h' : ¬ u.toNat < v.toNat := fun x => h (UInt64.lt_iff_toNat_lt.mpr x)
    rw [ite_eq_right h, show v.toNat - u.toNat = 0 by omega, Nat.pow_zero, Nat.mul_one]
    exact ⟨rfl, by omega⟩

/-- The comparison with the reference is exact for a distance of at most 4, and false beyond it. -/
theorem th25_inside_exact (p u p0 u0 dt : UInt64) (hp : inBand p = true) (hp0 : inBand p0 = true) :
    inside p u p0 u0 dt = true ↔
      gap u.toNat u0.toNat ≤ 4 ∧
        gap (p.toNat * 10 ^ (u0.toNat - u.toNat)) (p0.toNat * 10 ^ (u.toNat - u0.toNat)) * 10000 ≤
          p0.toNat * 10 ^ (u.toNat - u0.toNat) * min 3500 (500 + 50 * min dt.toNat 1000) := by
  unfold inside
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, UInt64.le_iff_toNat_le, distance_toNat]
  refine and_congr_right fun hg => ?_
  have hd : distance u u0 ≤ 4 := by rw [UInt64.le_iff_toNat_le, distance_toNat]; exact hg
  have hd' : distance u0 u ≤ 4 := by
    rw [UInt64.le_iff_toNat_le, distance_toNat]; unfold gap at hg ⊢; rw [Nat.max_comm, Nat.min_comm]; exact hg
  obtain ⟨a1, a2⟩ := th25_operand p u u0 hp hd
  obtain ⟨b1, b2⟩ := th25_operand p0 u0 u hp0 hd'
  have hgap : (distance (atCoarser p u u0) (atCoarser p0 u0 u)).toNat ≤ 999999990000 := by
    rw [distance_toNat]; unfold gap; omega
  have hal := (th25_allowance_bounds dt).2
  have hprod : (atCoarser p0 u0 u).toNat * (allowance dt).toNat ≤ 999999990000 * 3500 := Nat.mul_le_mul b2 hal
  rw [UInt64.le_iff_toNat_le, mul_toNat _ 10000 (by show _ * 10000 < _; omega), mul_toNat _ _ (by omega), distance_toNat, a1, b1, allowance_toNat]
  exact Iff.rfl

theorem th25_agrees_exact (p u pc uc : UInt64) (hp : inBand p = true) (hpc : inBand pc = true) :
    agrees p u pc uc = true ↔
      gap u.toNat uc.toNat ≤ 4 ∧
        gap (p.toNat * 10 ^ (uc.toNat - u.toNat)) (pc.toNat * 10 ^ (u.toNat - uc.toNat)) * 10000 ≤
          min (p.toNat * 10 ^ (uc.toNat - u.toNat)) (pc.toNat * 10 ^ (u.toNat - uc.toNat)) * 100 := by
  unfold agrees
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, UInt64.le_iff_toNat_le, distance_toNat]
  refine and_congr_right fun hg => ?_
  have hd : distance u uc ≤ 4 := by rw [UInt64.le_iff_toNat_le, distance_toNat]; exact hg
  have hd' : distance uc u ≤ 4 := by
    rw [UInt64.le_iff_toNat_le, distance_toNat]; unfold gap at hg ⊢; rw [Nat.max_comm, Nat.min_comm]; exact hg
  obtain ⟨a1, a2⟩ := th25_operand p u uc hp hd
  obtain ⟨b1, b2⟩ := th25_operand pc uc u hpc hd'
  have hgap : (distance (atCoarser p u uc) (atCoarser pc uc u)).toNat ≤ 999999990000 := by
    rw [distance_toNat]; unfold gap; omega
  have hmin := min_toNat (atCoarser p u uc) (atCoarser pc uc u)
  rw [UInt64.le_iff_toNat_le, mul_toNat _ 10000 (by show _ * 10000 < _; omega),
    mul_toNat _ 100 (by show _ * 100 < _; rw [hmin]; omega), distance_toNat, hmin, a1, b1]
  exact Iff.rfl

/-- Refusing every distance of 5 or more loses nothing: at such a distance two prices of the band
    differ by more than any allowance, and by more than the agreement limit. -/
theorem th25_far_apart (p p0 k allow : Nat) (hp : 10000 ≤ p ∧ p < 100000000) (hp0 : 10000 ≤ p0 ∧ p0 < 100000000)
    (hk : 5 ≤ k) (ha : allow ≤ 3500) :
    ¬ gap (p * 10 ^ k) p0 * 10000 ≤ p0 * allow ∧ ¬ gap p (p0 * 10 ^ k) * 10000 ≤ p0 * 10 ^ k * allow ∧
      ¬ gap (p * 10 ^ k) p0 * 10000 ≤ min (p * 10 ^ k) p0 * 100 := by
  have hpow : 10 ^ 5 ≤ 10 ^ k := pow_le_of_le hk
  have hA : 10000 * 10 ^ 5 ≤ p * 10 ^ k := Nat.mul_le_mul hp.1 hpow
  have hB : 10000 * 10 ^ 5 ≤ p0 * 10 ^ k := Nat.mul_le_mul hp0.1 hpow
  have h1 : p0 * allow ≤ p0 * 3500 := Nat.mul_le_mul_left _ ha
  have h2 : p0 * 10 ^ k * allow ≤ p0 * 10 ^ k * 3500 := Nat.mul_le_mul_left _ ha
  unfold gap
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- `Publish` forms no power above 10^8; the shown price is the exact multiple and at most 10^12. -/
theorem th25_publish_exact (p d : UInt64) (h : publishable p d = true) :
    d.toNat ≤ 8 ∧ (pow10 d).toNat = 10 ^ d.toNat ∧ (p * pow10 d).toNat = p.toNat * 10 ^ d.toNat ∧ p.toNat * 10 ^ d.toNat ≤ 1000000000000 := by
  unfold publishable at h
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, UInt64.toNat_div] at h
  have hd : d.toNat ≤ 8 := h.1
  have hpow := pow10_toNat d hd
  have hle : p.toNat ≤ 1000000000000 / 10 ^ d.toNat := by rw [← hpow]; exact h.2
  have hprod : p.toNat * 10 ^ d.toNat ≤ 1000000000000 :=
    Nat.le_trans (Nat.mul_le_mul_right _ hle) (Nat.div_mul_le_self _ _)
  exact ⟨hd, hpow, by rw [mul_toNat _ _ (by rw [hpow]; omega), hpow], hprod⟩

/-- For a price of the band the domain check is exactly `price * 10^d <= 10^12`; distances above 8
    never pass it. -/
theorem th25_publish_domain (p d : UInt64) (hp : inBand p = true) :
    publishable p d = true ↔ p.toNat * 10 ^ d.toNat ≤ 1000000000000 := by
  have hb := (inBand_iff p).mp hp
  constructor
  · exact fun h => (th25_publish_exact p d h).2.2.2
  · intro h
    have hd : d.toNat ≤ 8 := by
      apply Classical.byContradiction
      intro hn
      have h1 : 10 ^ 9 ≤ 10 ^ d.toNat := pow_le_of_le (by omega)
      have h2 : 10000 * 10 ^ 9 ≤ p.toNat * 10 ^ d.toNat := Nat.mul_le_mul hb.1 h1
      omega
    have hpow := pow10_toNat d hd
    unfold publishable
    rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, UInt64.toNat_div, hpow]
    exact ⟨hd, (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr h⟩

/-- The guard before a conversion refuses exactly the prices at or above the band. -/
theorem th25_price_guard (p r : UInt64) (hr : 0 < r.toNat) :
    convertible p r = true ↔ p.toNat * r.toNat / 1000000 < 100000000 := by
  unfold convertible
  rw [decide_eq_true_iff, UInt64.le_iff_toNat_le, UInt64.toNat_div, Nat.div_lt_iff_lt_mul (by decide)]
  show p.toNat ≤ 99999999999999 / r.toNat ↔ _
  rw [Nat.le_div_iff_mul_le hr]
  omega

/-- Behind the guard no intermediate of the converted price and confidence wraps. `r` is at most
    10^12 and both confidences at most a twentieth, as the program has checked before. -/
theorem th25_conversion_exact (p c r dr : UInt64) (h : convertible p r = true) (hr : 0 < r.toNat)
    (hr' : r.toNat ≤ 1000000000000) (hc : c.toNat * 20 ≤ p.toNat) (hdr : dr.toNat * 20 ≤ r.toNat) :
    (convertPrice p r).toNat = p.toNat * r.toNat / 1000000 ∧
      (convertUpper p c r dr).toNat = ((p.toNat + c.toNat) * (r.toNat + dr.toNat) + 999999) / 1000000 ∧
      (convertLower p c r dr).toNat = (p.toNat - c.toNat) * (r.toNat - dr.toNat) / 1000000 := by
  have hp := (th25_price_guard p r hr).mp h
  rw [Nat.div_lt_iff_lt_mul (by decide)] at hp
  have hp1 : p.toNat ≤ p.toNat * r.toNat := Nat.le_mul_of_pos_right _ hr
  have h1 : (p.toNat + c.toNat) * 20 ≤ p.toNat * 21 := by omega
  have h2 : (r.toNat + dr.toNat) * 20 ≤ r.toNat * 21 := by omega
  have h3 : ((p.toNat + c.toNat) * (r.toNat + dr.toNat)) * 400 ≤ (p.toNat * r.toNat) * 441 := by
    calc ((p.toNat + c.toNat) * (r.toNat + dr.toNat)) * 400 = ((p.toNat + c.toNat) * 20) * ((r.toNat + dr.toNat) * 20) := by
          rw [Nat.mul_mul_mul_comm]
      _ ≤ (p.toNat * 21) * (r.toNat * 21) := Nat.mul_le_mul h1 h2
      _ = (p.toNat * r.toNat) * 441 := by rw [Nat.mul_mul_mul_comm]
  have h4 : (p.toNat - c.toNat) * (r.toNat - dr.toNat) ≤ p.toNat * r.toNat := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hpc := add_toNat p c (by omega)
  have hrd := add_toNat r dr (by omega)
  have hm := mul_toNat (p + c) (r + dr) (by rw [hpc, hrd]; omega)
  rw [hpc, hrd] at hm
  refine ⟨?_, ?_, ?_⟩
  · unfold convertPrice
    rw [UInt64.toNat_div, mul_toNat _ _ (by omega)]; rfl
  · unfold convertUpper
    rw [UInt64.toNat_div, add_toNat _ _ (by rw [hm]; show _ + 999999 < _; omega), hm]; rfl
  · unfold convertLower
    rw [UInt64.toNat_div, mul_toNat _ _ (by rw [satSub_toNat, satSub_toNat]; omega), satSub_toNat, satSub_toNat]; rfl

/-- The split product equals the plain one. -/
theorem split_product (d l m : Nat) (hm : 0 < m) : d * l / m = d * (l / m) + d / m * (l % m) + d % m * (l % m) / m := by
  have h1 : d * l = (d * (l / m) + d / m * (l % m)) * m + d % m * (l % m) := by
    calc d * l = d * (m * (l / m) + l % m) := by rw [Nat.div_add_mod]
      _ = d * (l / m) * m + d * (l % m) := by rw [Nat.mul_add, Nat.mul_comm m, Nat.mul_assoc]
      _ = d * (l / m) * m + (m * (d / m) + d % m) * (l % m) := by rw [Nat.div_add_mod]
      _ = (d * (l / m) + d / m * (l % m)) * m + d % m * (l % m) := by
          rw [Nat.add_mul (m * (d / m)), Nat.add_mul (d * (l / m)), Nat.mul_comm m (d / m), Nat.mul_right_comm (d / m) m (l % m), Nat.add_assoc]
  rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.add_comm]

/-- The converted depth is exact, although the plain product may need more than 64 bits. -/
theorem th25_depth_exact (d l : UInt64) (hd : d.toNat ≤ 100000000000000000) (hg : depthConvertible d l = true) :
    (convertDepth d l).toNat = d.toNat * l.toNat / 1000000 := by
  have hq : (l / 1000000).toNat = l.toNat / 1000000 := UInt64.toNat_div l 1000000
  have hm : (l % 1000000).toNat = l.toNat % 1000000 := UInt64.toNat_mod l 1000000
  have hdq : (d / 1000000).toNat = d.toNat / 1000000 := UInt64.toNat_div d 1000000
  have hdm : (d % 1000000).toNat = d.toNat % 1000000 := UInt64.toNat_mod d 1000000
  have h1 : d.toNat * (l.toNat / 1000000) ≤ 100000000000000000 := by
    unfold depthConvertible at hg
    rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_div, hq] at hg
    rcases hg with hg | hg
    · have hg' : l.toNat < 1000000 := hg
      rw [Nat.div_eq_of_lt hg', Nat.mul_zero]; omega
    · exact Nat.le_trans (Nat.mul_le_mul_right _ hg) (Nat.div_mul_le_self _ _)
  have hlm : l.toNat % 1000000 ≤ 999999 := by omega
  have h2 : d.toNat / 1000000 * (l.toNat % 1000000) ≤ 100000000000 * 999999 := Nat.mul_le_mul (by omega) hlm
  have h3 : d.toNat % 1000000 * (l.toNat % 1000000) ≤ 999999 * 999999 := Nat.mul_le_mul (by omega) hlm
  have e1 : (d * (l / 1000000)).toNat = d.toNat * (l.toNat / 1000000) := by rw [mul_toNat _ _ (by rw [hq]; omega), hq]
  have e2 : (d / 1000000 * (l % 1000000)).toNat = d.toNat / 1000000 * (l.toNat % 1000000) := by
    rw [mul_toNat _ _ (by rw [hdq, hm]; omega), hdq, hm]
  have e3 : (d % 1000000 * (l % 1000000) / 1000000).toNat = d.toNat % 1000000 * (l.toNat % 1000000) / 1000000 := by
    rw [UInt64.toNat_div, mul_toNat _ _ (by rw [hdm, hm]; omega), hdm, hm]; rfl
  unfold convertDepth
  rw [add_toNat _ _ (by rw [add_toNat _ _ (by omega)]; omega), add_toNat _ _ (by omega), e1, e2, e3]
  exact (split_product d.toNat l.toNat 1000000 (by decide)).symm

/-- A depth that the guard refuses is above the maximum of 10^17 after the conversion too. -/
theorem th25_depth_guard (d l : UInt64) (h : depthConvertible d l = false) :
    100000000000000000 < d.toNat * l.toNat / 1000000 := by
  have hq : (l / 1000000).toNat = l.toNat / 1000000 := UInt64.toNat_div l 1000000
  unfold depthConvertible at h
  rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_div, hq] at h
  have h0 : ¬ l.toNat < 1000000 := h.1
  have h1 : ¬ d.toNat ≤ 100000000000000000 / (l.toNat / 1000000) := h.2
  rw [Nat.le_div_iff_mul_le (Nat.div_pos (by omega) (by decide))] at h1
  rw [split_product _ _ 1000000 (by decide)]
  omega

/-! ### TH-28: mean, confidence and two-hop conversion -/

theorem th28_mean (a b : UInt64) :
    (meanOf a b).toNat = (a.toNat + b.toNat) / 2 ∧ min a.toNat b.toNat ≤ (meanOf a b).toNat ∧ (meanOf a b).toNat ≤ max a.toNat b.toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hd : (distance a b / 2).toNat = gap a.toNat b.toNat / 2 := by rw [UInt64.toNat_div, distance_toNat]; rfl
  have h : (meanOf a b).toNat = min a.toNat b.toNat + gap a.toNat b.toNat / 2 := by
    unfold meanOf
    rw [add_toNat _ _ (by rw [hd, min_toNat]; unfold gap; omega), hd, min_toNat]
  rw [h]; unfold gap; omega

/-- The widened confidence covers both venues' prices around the mean. -/
theorem th28_confidence (pa pb ca cb : UInt64) (ha : pa.toNat < 2 ^ 62) (hb : pb.toNat < 2 ^ 62) (hca : ca.toNat < 2 ^ 62) (hcb : cb.toNat < 2 ^ 62) :
    (widenedConf pa pb ca cb).toNat = max ca.toNat cb.toNat + (gap pa.toNat pb.toNat - gap pa.toNat pb.toNat / 2) ∧
      max pa.toNat pb.toNat ≤ (meanOf pa pb).toNat + (widenedConf pa pb ca cb).toNat ∧
      (meanOf pa pb).toNat ≤ min pa.toNat pb.toNat + (widenedConf pa pb ca cb).toNat := by
  have hd := distance_toNat pa pb
  have hh : (distance pa pb / 2).toNat = gap pa.toNat pb.toNat / 2 := by rw [UInt64.toNat_div, hd]; rfl
  have hs := sub_toNat (distance pa pb) (distance pa pb / 2) (by rw [hh, hd]; omega)
  have hw : (widenedConf pa pb ca cb).toNat = max ca.toNat cb.toNat + (gap pa.toNat pb.toNat - gap pa.toNat pb.toNat / 2) := by
    unfold widenedConf
    rw [add_toNat _ _ (by rw [hs, hh, hd, max_toNat]; unfold gap; omega), hs, hh, hd, max_toNat]
  have hm := (th28_mean pa pb).1
  rw [hw, hm]; unfold gap; omega

/-- A round whose widened confidence is within a twentieth of its price has both venue confidences
    within a twentieth of the lower venue price, hence each within its own limit. -/
theorem th28_venue_confidence (pa pb ca cb : UInt64) (ha : pa.toNat < 2 ^ 62) (hb : pb.toNat < 2 ^ 62) (hca : ca.toNat < 2 ^ 62) (hcb : cb.toNat < 2 ^ 62)
    (h : widenedConf pa pb ca cb <= meanOf pa pb / 20) :
    ca.toNat ≤ min pa.toNat pb.toNat / 20 ∧ cb.toNat ≤ min pa.toNat pb.toNat / 20 := by
  have hw := (th28_confidence pa pb ca cb ha hb hca hcb).1
  have hm := (th28_mean pa pb).1
  have h' := UInt64.le_iff_toNat_le.mp h
  have h20 : (meanOf pa pb / 20).toNat = (meanOf pa pb).toNat / 20 := by rw [UInt64.toNat_div]; rfl
  rw [h20, hw, hm] at h'
  unfold gap at h'; omega

theorem widest_side (lower mid upper z : Nat) (h1 : lower * 1000000 ≤ z) (h2 : z ≤ upper * 1000000) (h3 : lower ≤ mid) :
    (mid - max (upper - mid) (mid - lower)) * 1000000 ≤ z ∧ z ≤ (mid + max (upper - mid) (mid - lower)) * 1000000 := by omega

/-- The converted interval contains every product of a token price and a WSOL price inside their
    intervals. Prices are in input atoms, the converted ones in quote atoms, hence the factor 10^6. -/
theorem th28_interval (p c r dr x y : Nat) (hx : p - c ≤ x ∧ x ≤ p + c) (hy : r - dr ≤ y ∧ y ≤ r + dr) :
    let mid := p * r / 1000000
    let upper := ((p + c) * (r + dr) + 999999) / 1000000
    let lower := (p - c) * (r - dr) / 1000000
    let conf := max (upper - mid) (mid - lower)
    (mid - conf) * 1000000 ≤ x * y ∧ x * y ≤ (mid + conf) * 1000000 := by
  intro mid upper lower conf
  have h1 : (p - c) * (r - dr) ≤ x * y := Nat.mul_le_mul hx.1 hy.1
  have h2 : x * y ≤ (p + c) * (r + dr) := Nat.mul_le_mul hx.2 hy.2
  have h3 : lower * 1000000 ≤ (p - c) * (r - dr) := Nat.div_mul_le_self _ _
  have h4 : (p + c) * (r + dr) ≤ upper * 1000000 := by simp only [upper]; omega
  have h5 : lower ≤ mid := Nat.div_le_div_right (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
  exact widest_side _ _ _ _ (Nat.le_trans h3 h1) (Nat.le_trans h2 h4) h5

/-- The upper end of a converted interval, for confidences of at most a twentieth. -/
theorem upper_bound (p c r dr : Nat) (hc : c * 20 ≤ p) (hdr : dr * 20 ≤ r) (h : p * r / 1000000 < 100000000) :
    ((p + c) * (r + dr) + 999999) / 1000000 < 2 ^ 62 := by
  have h1 : (p + c) * (r + dr) ≤ (2 * p) * (2 * r) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (2 * p) * (2 * r) = 4 * (p * r) := by rw [Nat.mul_mul_mul_comm]
  omega

theorem convertConf_toNat (p c r dr : UInt64) (h : convertible p r = true) (hr : 0 < r.toNat)
    (hr' : r.toNat ≤ 1000000000000) (hc : c.toNat * 20 ≤ p.toNat) (hdr : dr.toNat * 20 ≤ r.toNat) :
    (convertConf p c r dr).toNat = max (((p.toNat + c.toNat) * (r.toNat + dr.toNat) + 999999) / 1000000 - p.toNat * r.toNat / 1000000)
      (p.toNat * r.toNat / 1000000 - (p.toNat - c.toNat) * (r.toNat - dr.toNat) / 1000000) := by
  obtain ⟨h1, h2, h3⟩ := th25_conversion_exact p c r dr h hr hr' hc hdr
  have hu : p.toNat * r.toNat ≤ (p.toNat + c.toNat) * (r.toNat + dr.toNat) := Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hl : (p.toNat - c.toNat) * (r.toNat - dr.toNat) ≤ p.toNat * r.toNat := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  unfold convertConf
  rw [max_toNat, sub_toNat _ _ (by rw [h1, h2]; exact Nat.div_le_div_right (by omega)), sub_toNat _ _ (by rw [h1, h3]; exact Nat.div_le_div_right hl), h1, h2, h3]

/-- Mean and widened confidence reach as far as either venue's own price and confidence. -/
theorem mean_side (a b ca cb : Nat) :
    (a + b) / 2 - (max ca cb + (gap a b - gap a b / 2)) ≤ a - ca ∧ a + ca ≤ (a + b) / 2 + (max ca cb + (gap a b - gap a b / 2)) ∧
      (a + b) / 2 - (max ca cb + (gap a b - gap a b / 2)) ≤ b - cb ∧ b + cb ≤ (a + b) / 2 + (max ca cb + (gap a b - gap a b / 2)) := by
  unfold gap; omega

/-- What the round stores covers one venue's interval once it covers the venue's own mean and confidence. -/
theorem covers_scaled (m w mid conf z : Nat) (hl : m - w ≤ mid - conf) (hu : mid + conf ≤ m + w)
    (h : (mid - conf) * 1000000 ≤ z ∧ z ≤ (mid + conf) * 1000000) : (m - w) * 1000000 ≤ z ∧ z ≤ (m + w) * 1000000 :=
  ⟨Nat.le_trans (Nat.mul_le_mul_right _ hl) h.1, Nat.le_trans h.2 (Nat.mul_le_mul_right _ hu)⟩

/-- The whole two-hop path on the program's words: the round's price plus or minus its confidence
    contains every product of a token price inside either venue's signed interval and a WSOL price
    inside the reference's interval. -/
theorem th28_round_covers (pa ca pb cb r dr : UInt64) (hr : 0 < r.toNat) (hr' : r.toNat ≤ 1000000000000) (hdr : dr.toNat * 20 ≤ r.toNat)
    (ha : convertible pa r = true) (hca : ca.toNat * 20 ≤ pa.toNat) (hb : convertible pb r = true) (hcb : cb.toNat * 20 ≤ pb.toNat)
    (x y : Nat) (hy : r.toNat - dr.toNat ≤ y ∧ y ≤ r.toNat + dr.toNat)
    (hx : (pa.toNat - ca.toNat ≤ x ∧ x ≤ pa.toNat + ca.toNat) ∨ (pb.toNat - cb.toNat ≤ x ∧ x ≤ pb.toNat + cb.toNat)) :
    let price := (meanOf (convertPrice pa r) (convertPrice pb r)).toNat
    let conf := (widenedConf (convertPrice pa r) (convertPrice pb r) (convertConf pa ca r dr) (convertConf pb cb r dr)).toNat
    (price - conf) * 1000000 ≤ x * y ∧ x * y ≤ (price + conf) * 1000000 := by
  have ea := (th25_conversion_exact pa ca r dr ha hr hr' hca hdr).1
  have eb := (th25_conversion_exact pb cb r dr hb hr hr' hcb hdr).1
  have fa := convertConf_toNat pa ca r dr ha hr hr' hca hdr
  have fb := convertConf_toNat pb cb r dr hb hr hr' hcb hdr
  have ba := (th25_price_guard pa r hr).mp ha
  have bb := (th25_price_guard pb r hr).mp hb
  have ua := upper_bound pa.toNat ca.toNat r.toNat dr.toNat hca hdr ba
  have ub := upper_bound pb.toNat cb.toNat r.toNat dr.toNat hcb hdr bb
  obtain ⟨w1, _, _⟩ := th28_confidence (convertPrice pa r) (convertPrice pb r) (convertConf pa ca r dr) (convertConf pb cb r dr)
    (by rw [ea]; omega) (by rw [eb]; omega) (by rw [fa]; omega) (by rw [fb]; omega)
  have m1 := (th28_mean (convertPrice pa r) (convertPrice pb r)).1
  have side := mean_side (convertPrice pa r).toNat (convertPrice pb r).toNat (convertConf pa ca r dr).toNat (convertConf pb cb r dr).toNat
  rw [← m1, ← w1] at side
  intro price conf
  rcases hx with hx | hx
  · have hi := th28_interval pa.toNat ca.toNat r.toNat dr.toNat x y hx hy
    simp only at hi
    rw [← fa, ← ea] at hi
    exact covers_scaled _ _ _ _ _ side.1 side.2.1 hi
  · have hi := th28_interval pb.toNat cb.toNat r.toNat dr.toNat x y hx hy
    simp only at hi
    rw [← fb, ← eb] at hi
    exact covers_scaled _ _ _ _ _ side.2.2.1 side.2.2.2 hi

/-- A converted depth never exceeds the depth at any WSOL price inside the confidence interval. -/
theorem th28_depth (d r dr y : Nat) (hy : r - dr ≤ y) : d * (r - dr) / 1000000 * 1000000 ≤ d * y :=
  Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_left d hy)

/-! ### TH-24: unit selection. Units are bytes XOR 128, from 119 (-9) to 146 (18); 0 is no selection. -/

theorem chosenStep_spec (p : UInt64) (hp : inBand p = true) :
    (chosenStep p).toNat ≤ 4 ∧ 30000000 ≤ p.toNat * 10 ^ (chosenStep p).toNat ∧ p.toNat * 10 ^ (chosenStep p).toNat < 300000000 ∧
      ∀ k, k < (chosenStep p).toNat → p.toNat * 10 ^ k < 30000000 := by
  have hb := (inBand_iff p).mp hp
  unfold chosenStep
  have small : ∀ k n : Nat, k < n → p.toNat * 10 ^ k ≤ p.toNat * 10 ^ (n - 1) := fun k n h => Nat.mul_le_mul_left _ (pow_le_of_le (by omega))
  split
  · rename_i h; have h := UInt64.le_iff_toNat_le.mp h
    have h : 30000000 ≤ p.toNat := h
    show 0 ≤ 4 ∧ _ ≤ p.toNat * 10 ^ 0 ∧ p.toNat * 10 ^ 0 < _ ∧ ∀ k, k < 0 → _
    exact ⟨by omega, by omega, by omega, fun k hk => by omega⟩
  split
  · rename_i g h; have h : 3000000 ≤ p.toNat := UInt64.le_iff_toNat_le.mp h
    have g : ¬ 30000000 ≤ p.toNat := fun x => g (UInt64.le_iff_toNat_le.mpr x)
    show 1 ≤ 4 ∧ _ ≤ p.toNat * 10 ^ 1 ∧ p.toNat * 10 ^ 1 < _ ∧ ∀ k, k < 1 → _
    exact ⟨by omega, by omega, by omega, fun k hk => by have := small k 1 hk; simp at this; omega⟩
  split
  · rename_i _ g h; have h : 300000 ≤ p.toNat := UInt64.le_iff_toNat_le.mp h
    have g : ¬ 3000000 ≤ p.toNat := fun x => g (UInt64.le_iff_toNat_le.mpr x)
    show 2 ≤ 4 ∧ _ ≤ p.toNat * 10 ^ 2 ∧ p.toNat * 10 ^ 2 < _ ∧ ∀ k, k < 2 → _
    exact ⟨by omega, by omega, by omega, fun k hk => by have := small k 2 hk; simp at this; omega⟩
  split
  · rename_i _ _ g h; have h : 30000 ≤ p.toNat := UInt64.le_iff_toNat_le.mp h
    have g : ¬ 300000 ≤ p.toNat := fun x => g (UInt64.le_iff_toNat_le.mpr x)
    show 3 ≤ 4 ∧ _ ≤ p.toNat * 10 ^ 3 ∧ p.toNat * 10 ^ 3 < _ ∧ ∀ k, k < 3 → _
    exact ⟨by omega, by omega, by omega, fun k hk => by have := small k 3 hk; simp at this; omega⟩
  · rename_i _ _ _ g
    have g : ¬ 30000 ≤ p.toNat := fun x => g (UInt64.le_iff_toNat_le.mpr x)
    show 4 ≤ 4 ∧ _ ≤ p.toNat * 10 ^ 4 ∧ p.toNat * 10 ^ 4 < _ ∧ ∀ k, k < 4 → _
    exact ⟨by omega, by omega, by omega, fun k hk => by have := small k 4 hk; simp at this; omega⟩

/-- A selected unit is supported, not finer than the reference unit and at most 4 steps coarser, and
    its price is 10 to below 1,000 quote per lot. -/
theorem th24_selected_unit (p u sel : UInt64) (hp : inBand p = true) (hu : 119 ≤ u.toNat ∧ u.toNat ≤ 146) (hs : sel.toNat ≤ 146)
    (h : selectUnit p u sel ≠ 0) :
    u.toNat ≤ (selectUnit p u sel).toNat ∧ (selectUnit p u sel).toNat ≤ 146 ∧ (selectUnit p u sel).toNat - u.toNat ≤ 4 ∧
      10000000 ≤ p.toNat * 10 ^ ((selectUnit p u sel).toNat - u.toNat) ∧ p.toNat * 10 ^ ((selectUnit p u sel).toNat - u.toNat) < 1000000000 := by
  have hb := (inBand_iff p).mp hp
  unfold selectUnit at h ⊢
  by_cases hr : retains p u sel = true
  · rw [ite_eq_left hr]
    unfold retains at hr
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, eligible_iff] at hr
    obtain ⟨⟨⟨_, h1⟩, h2⟩, h3⟩ := hr
    have hk := sub_toNat sel u h1
    have h2' : (sel - u).toNat ≤ 4 := h2
    rw [(band_scaled p (sel - u) hb.2 h2').1, hk] at h3
    exact ⟨h1, hs, by omega, h3⟩
  · rw [ite_eq_right hr] at h ⊢
    obtain ⟨c1, c2, c3, _⟩ := chosenStep_spec p hp
    have ha := add_toNat u (chosenStep p) (by omega)
    unfold choose at h ⊢
    by_cases hc : u + chosenStep p ≤ 146
    · rw [ite_eq_left hc, ha]
      have hc' : (u + chosenStep p).toNat ≤ 146 := UInt64.le_iff_toNat_le.mp hc
      rw [ha] at hc'
      rw [show u.toNat + (chosenStep p).toNat - u.toNat = (chosenStep p).toNat by omega]
      exact ⟨by omega, hc', c1, by omega, by omega⟩
    · have hc' : ¬ (u + chosenStep p).toNat ≤ 146 := fun x => hc (UInt64.le_iff_toNat_le.mpr x)
      rw [ha] at hc'
      rw [ite_eq_right hc] at h ⊢
      by_cases he : eligible (p * pow10 (146 - u)) = true
      · rw [ite_eq_left he]
        have hk : (146 - u).toNat = 146 - u.toNat := sub_toNat 146 u hu.2
        rw [eligible_iff, (band_scaled p (146 - u) hb.2 (by omega)).1, hk] at he
        exact ⟨hu.2, Nat.le_refl _, by show 146 - u.toNat ≤ 4; omega, he⟩
      · rw [ite_eq_right he] at h
        exact absurd rfl h

/-- There is no selection exactly when no supported unit from the reference unit on is eligible. -/
theorem th24_no_selection (p u sel : UInt64) (hp : inBand p = true) (hu : 119 ≤ u.toNat ∧ u.toNat ≤ 146) (hs : sel.toNat ≤ 146) :
    selectUnit p u sel = 0 ↔
      ∀ v, u.toNat ≤ v → v ≤ 146 → ¬ (10000000 ≤ p.toNat * 10 ^ (v - u.toNat) ∧ p.toNat * 10 ^ (v - u.toNat) < 1000000000) := by
  have hb := (inBand_iff p).mp hp
  constructor
  · intro h v h1 h2 he
    unfold selectUnit at h
    by_cases hr : retains p u sel = true
    · rw [ite_eq_left hr] at h
      unfold retains at hr
      rw [h] at hr
      simp at hr
    · rw [ite_eq_right hr] at h
      obtain ⟨c1, c2, c3, c4⟩ := chosenStep_spec p hp
      have ha := add_toNat u (chosenStep p) (by omega)
      unfold choose at h
      by_cases hc : u + chosenStep p ≤ 146
      · rw [ite_eq_left hc] at h
        rw [h] at ha
        have : (0 : UInt64).toNat = 0 := rfl
        omega
      · have hc' : ¬ (u + chosenStep p).toNat ≤ 146 := fun x => hc (UInt64.le_iff_toNat_le.mpr x)
        rw [ha] at hc'
        rw [ite_eq_right hc] at h
        by_cases hel : eligible (p * pow10 (146 - u)) = true
        · rw [ite_eq_left hel] at h
          exact absurd h (by decide)
        · have hk : (146 - u).toNat = 146 - u.toNat := sub_toNat 146 u hu.2
          rw [eligible_iff, (band_scaled p (146 - u) hb.2 (by omega)).1, hk] at hel
          have top := c4 (146 - u.toNat) (by omega)
          have mono : p.toNat * 10 ^ (v - u.toNat) ≤ p.toNat * 10 ^ (146 - u.toNat) := Nat.mul_le_mul_left _ (pow_le_of_le (by omega))
          omega
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨h1, h2, _, h4, h5⟩ := th24_selected_unit p u sel hp hu hs hn
    exact h _ h1 h2 ⟨h4, h5⟩

/-- An eligible selection in force is kept, whatever unit a first round would get. -/
theorem th24_retained (p u sel : UInt64) (h : retains p u sel = true) : selectUnit p u sel = sel := by
  unfold selectUnit; rw [ite_eq_left h]

/-- Otherwise the result does not depend on the selection in force. -/
theorem th24_otherwise_fresh (p u sel : UInt64) (h : retains p u sel = false) : selectUnit p u sel = choose p u := by
  unfold selectUnit; rw [h]; rfl

/-! ### The transition model -/

/-- A round after steps 1 to 10 of section 8.3. -/
structure Round where
  price : UInt64
  conf : UInt64
  unit : UInt64
  time : UInt64
  obsSlot : UInt64
  signedSlot : UInt64
  depthA : UInt64
  depthB : UInt64
  venueA : UInt64
  venueB : UInt64
  flags : UInt64
  digest : Nat

/-- An accepted round and the local slot of its acceptance. -/
structure Reference where
  round : Round
  postedSlot : UInt64

/-- Arming and candidate as stored. `armed = 0` with every other field 0 is the cleared state. -/
structure Arming where
  armed : UInt64
  at_ : UInt64
  refTime : UInt64
  price : UInt64
  unit : UInt64
  time : UInt64
  signedSlot : UInt64
  postedSlot : UInt64
  digest : Nat

def cleared : Arming := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- A mint reference account. `none` stands for `hasHistory = 0`. -/
structure MintRef where
  reference : Option Reference
  selection : UInt64
  arming : Arming

/-- Local time and slot. -/
structure Clock where
  now : UInt64
  slot : UInt64

/-- The reference in force: the own one, else that of the predecessor. -/
def base (s : MintRef) (pred : Option MintRef) : Option Reference :=
  match s.reference with
  | some x => some x
  | none => pred.bind (·.reference)

def selectionInForce (s : MintRef) (pred : Option MintRef) : UInt64 :=
  match s.reference with
  | some _ => s.selection
  | none => match pred with
    | some q => if q.reference.isSome then q.selection else 0
    | none => 0

def isLive (s : MintRef) (b : Reference) (c : Clock) : Bool :=
  armingLive s.arming.armed c.now s.arming.at_ s.arming.refTime b.round.time

/-- The row of the table, computed as the program does. -/
def rowOf (s : MintRef) (pred : Option MintRef) (r : Round) (c : Clock) : UInt64 :=
  match base s pred with
  | none => 1
  | some b =>
    firstRow false (decide (r.digest = b.round.digest) && r.time == b.round.time) (r.time <= b.round.time) (isLive s b c)
      (decide (r.digest = s.arming.digest)) (r.time <= s.arming.time)
      (inside r.price r.unit b.round.price b.round.unit (satSub r.time b.round.time))
      (ripe c.now s.arming.at_ s.arming.time c.slot s.arming.signedSlot && agrees r.price r.unit s.arming.price s.arming.unit)

def accept (s : MintRef) (pred : Option MintRef) (r : Round) (c : Clock) : MintRef :=
  { reference := some ⟨r, c.slot⟩, selection := selectUnit r.price r.unit (selectionInForce s pred), arming := cleared }

def adopt (s : MintRef) (pred : Option MintRef) (r : Round) (c : Clock) (live : Bool) : MintRef :=
  { reference := some ⟨r, c.slot⟩, selection := selectionInForce s pred, arming := if live then s.arming else cleared }

/-- The arming with `r` as its candidate, stored at the local slot `slot`. -/
def candidate (r : Round) (at_ refTime slot : UInt64) : Arming := ⟨1, at_, refTime, r.price, r.unit, r.time, r.signedSlot, slot, r.digest⟩

/-- What a row stores. The time and liveness of the reference in force come from the inputs. -/
def store (row : UInt64) (s : MintRef) (pred : Option MintRef) (r : Round) (c : Clock) : Option MintRef :=
  if row = 1 ∨ row = 6 ∨ row = 8 then some (accept s pred r c)
  else if row = 2 then
    match s.reference, base s pred with
    | none, some b => some (adopt s pred r c (isLive s b c))
    | _, _ => some s
  else if row = 4 then some s
  else if row = 7 then some { s with arming := candidate r c.now (((base s pred).map (·.round.time)).getD 0) c.slot }
  else if row = 9 then some { s with arming := candidate r s.arming.at_ s.arming.refTime c.slot }
  else none

/-- One `Aggregate`. `none` is the refusal 1011. -/
def aggregate (s : MintRef) (pred : Option MintRef) (r : Round) (c : Clock) : Option MintRef := store (rowOf s pred r c) s pred r c

/-! ### TH-26: the transition table -/

/-- The row is the first one whose condition holds, so it is unique. -/
theorem th26_first_match (noRef same old live dup oldCand ins conf : Bool) :
    let row := firstRow noRef same old live dup oldCand ins conf
    (row = 1 ↔ noRef = true) ∧
      (row = 2 ↔ noRef = false ∧ same = true) ∧
      (row = 3 ↔ noRef = false ∧ same = false ∧ old = true) ∧
      (row = 4 ↔ noRef = false ∧ same = false ∧ old = false ∧ live = true ∧ dup = true) ∧
      (row = 5 ↔ noRef = false ∧ same = false ∧ old = false ∧ live = true ∧ dup = false ∧ oldCand = true) ∧
      (row = 6 ↔ noRef = false ∧ same = false ∧ old = false ∧ (live = true → dup = false ∧ oldCand = false) ∧ ins = true) ∧
      (row = 7 ↔ noRef = false ∧ same = false ∧ old = false ∧ live = false ∧ ins = false) ∧
      (row = 8 ↔ noRef = false ∧ same = false ∧ old = false ∧ live = true ∧ dup = false ∧ oldCand = false ∧ ins = false ∧ conf = true) ∧
      (row = 9 ↔ noRef = false ∧ same = false ∧ old = false ∧ live = true ∧ dup = false ∧ oldCand = false ∧ ins = false ∧ conf = false) := by
  dsimp only
  cases noRef <;> cases same <;> cases old <;> cases live <;> cases dup <;> cases oldCand <;> cases ins <;> cases conf <;> decide

/-- Every evaluation ends in one of the nine rows. -/
theorem th26_total (s : MintRef) (pred : Option MintRef) (r : Round) (c : Clock) :
    1 ≤ (rowOf s pred r c).toNat ∧ (rowOf s pred r c).toNat ≤ 9 := by
  have all : ∀ a b d e f g h i, 1 ≤ (firstRow a b d e f g h i).toNat ∧ (firstRow a b d e f g h i).toNat ≤ 9 := by decide
  unfold rowOf
  split
  · decide
  · exact all _ _ _ _ _ _ _ _

/-- Only rows 3 and 5 refuse. -/
theorem th26_refusals (s : MintRef) (pred : Option MintRef) (r : Round) (c : Clock) :
    aggregate s pred r c = none ↔ rowOf s pred r c = 3 ∨ rowOf s pred r c = 5 := by
  obtain ⟨h1, h9⟩ := th26_total s pred r c
  unfold aggregate
  generalize rowOf s pred r c = row at *
  have hrow : row.toNat = 1 ∨ row.toNat = 2 ∨ row.toNat = 3 ∨ row.toNat = 4 ∨ row.toNat = 5 ∨ row.toNat = 6 ∨ row.toNat = 7 ∨ row.toNat = 8 ∨ row.toNat = 9 := by omega
  rcases hrow with h | h | h | h | h | h | h | h | h <;> rw [eq_of_toNat (by decide) h] <;> simp [store]
  split <;> simp

/-- With a reference in force, a row above 1 is a row of `firstRow`. -/
theorem row_of_base (s : MintRef) (pred : Option MintRef) (r : Round) (c : Clock) (b : Reference) (hb : base s pred = some b) :
    rowOf s pred r c = firstRow false (decide (r.digest = b.round.digest) && r.time == b.round.time) (r.time <= b.round.time) (isLive s b c)
      (decide (r.digest = s.arming.digest)) (r.time <= s.arming.time)
      (inside r.price r.unit b.round.price b.round.unit (satSub r.time b.round.time))
      (ripe c.now s.arming.at_ s.arming.time c.slot s.arming.signedSlot && agrees r.price r.unit s.arming.price s.arming.unit) := by
  unfold rowOf; rw [hb]

/-- Rows 4, 5, 8 and 9 are the only ones that use an arming, and they need a live one: armed, at most
    1,199 local seconds old and judged against the reference that is in force now. -/
theorem th26_arming_is_bound (s : MintRef) (pred : Option MintRef) (r : Round) (c : Clock) (b : Reference) (hb : base s pred = some b)
    (h : rowOf s pred r c = 4 ∨ rowOf s pred r c = 5 ∨ rowOf s pred r c = 8 ∨ rowOf s pred r c = 9) :
    s.arming.armed = 1 ∧ s.arming.at_.toNat ≤ c.now.toNat ∧ c.now.toNat - s.arming.at_.toNat < 1200 ∧ s.arming.refTime = b.round.time := by
  rw [row_of_base s pred r c b hb] at h
  have hl : isLive s b c = true := by
    obtain ⟨_, _, _, h4, h5, _, _, h8, h9⟩ := th26_first_match false (decide (r.digest = b.round.digest) && r.time == b.round.time) (r.time <= b.round.time)
      (isLive s b c) (decide (r.digest = s.arming.digest)) (r.time <= s.arming.time)
      (inside r.price r.unit b.round.price b.round.unit (satSub r.time b.round.time))
      (ripe c.now s.arming.at_ s.arming.time c.slot s.arming.signedSlot && agrees r.price r.unit s.arming.price s.arming.unit)
    rcases h with h | h | h | h
    · exact (h4.mp h).2.2.2.1
    · exact (h5.mp h).2.2.2.1
    · exact (h8.mp h).2.2.2.1
    · exact (h9.mp h).2.2.2.1
  unfold isLive armingLive at hl
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, decide_eq_true_iff, decide_eq_true_iff] at hl
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hl
  have h2' := UInt64.le_iff_toNat_le.mp h2
  have h3' := UInt64.lt_iff_toNat_lt.mp h3
  rw [sub_toNat _ _ h2'] at h3'
  exact ⟨h1, h2', h3', h4⟩

/-- A confirmation comes from a strictly newer, distinct round, at least 300 local seconds after the
    arming, with a candidate that is fresh by time and slot and agrees with the round. -/
theorem th26_confirmation (s : MintRef) (pred : Option MintRef) (r : Round) (c : Clock) (b : Reference) (hb : base s pred = some b)
    (h : rowOf s pred r c = 8) :
    r.digest ≠ s.arming.digest ∧ s.arming.time.toNat < r.time.toNat ∧ 300 ≤ c.now.toNat - s.arming.at_.toNat ∧
      c.now.toNat - s.arming.time.toNat ≤ 60 ∧ c.slot.toNat - s.arming.signedSlot.toNat ≤ 286 ∧
      agrees r.price r.unit s.arming.price s.arming.unit = true := by
  have hlive := th26_arming_is_bound s pred r c b hb (Or.inr (Or.inr (Or.inl h)))
  rw [row_of_base s pred r c b hb] at h
  have h8 := (th26_first_match _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.1.mp h
  obtain ⟨_, _, _, _, hdup, hold, _, hconf⟩ := h8
  rw [Bool.and_eq_true] at hconf
  have hr := hconf.1
  unfold ripe at hr
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hr
  have fresh : ∀ (n t l : UInt64), notOlder n t l = true → n.toNat - t.toNat ≤ l.toNat := by
    intro n t l hf
    unfold notOlder at hf
    rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hf
    by_cases hx : n.toNat ≤ t.toNat
    · omega
    · rcases hf with hf | hf
      · have := UInt64.le_iff_toNat_le.mp hf; omega
      · have := UInt64.le_iff_toNat_le.mp hf
        rw [sub_toNat _ _ (by omega)] at this
        exact this
  have h300 := UInt64.le_iff_toNat_le.mp hr.1.1.2
  rw [sub_toNat _ _ hlive.2.1] at h300
  refine ⟨of_decide_eq_false hdup, ?_, h300, fresh _ _ 60 hr.1.2, fresh _ _ 286 hr.2, hconf.2⟩
  have := of_decide_eq_false hold
  rw [UInt64.le_iff_toNat_le] at this
  omega

/-- Row 9 replaces the candidate and nothing else: the arming time does not move. -/
theorem th26_replacement (s : MintRef) (pred : Option MintRef) (r : Round) (c : Clock) (h : rowOf s pred r c = 9) :
    aggregate s pred r c = some { s with arming := candidate r s.arming.at_ s.arming.refTime c.slot } := by
  unfold aggregate; rw [h]; rfl

/-- Row 7 arms at the local time and against the reference in force; reference and selection stay. -/
theorem th26_arming (s : MintRef) (pred : Option MintRef) (r : Round) (c : Clock) (b : Reference) (hb : base s pred = some b) (h : rowOf s pred r c = 7) :
    aggregate s pred r c = some { s with arming := candidate r c.now b.round.time c.slot } := by
  unfold aggregate; rw [h]; simp [store, hb]

/-- Duplicates of the own reference and of the candidate succeed and store nothing. -/
theorem th26_duplicates (s : MintRef) (pred : Option MintRef) (r : Round) (c : Clock)
    (h : rowOf s pred r c = 4 ∨ (rowOf s pred r c = 2 ∧ s.reference ≠ none)) : aggregate s pred r c = some s := by
  unfold aggregate
  rcases h with h | ⟨h, hr⟩
  · rw [h]; rfl
  · rw [h]
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hr
    simp [store, hx]

/-- Adoption takes over the inherited reference with its selection. The stored round has the digest
    and the time of the inherited one, so nothing is confirmed. A live arming stays as it is. -/
theorem th26_adoption (s : MintRef) (pred : Option MintRef) (r : Round) (c : Clock) (b : Reference) (hs : s.reference = none)
    (hb : base s pred = some b) (h : rowOf s pred r c = 2) :
    r.digest = b.round.digest ∧ r.time = b.round.time ∧
      aggregate s pred r c = some { reference := some ⟨r, c.slot⟩, selection := selectionInForce s pred, arming := if isLive s b c then s.arming else cleared } := by
  have h2 := h
  rw [row_of_base s pred r c b hb] at h2
  have hsame := ((th26_first_match _ _ _ _ _ _ _ _).2.1.mp h2).2
  rw [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at hsame
  refine ⟨hsame.1, hsame.2, ?_⟩
  unfold aggregate; rw [h]; simp [store, hs, hb, adopt]

/-- A local clock that went back behind the arming: the arming is not live, nothing is ripe, and the
    guard in front of the subtraction decides both. An outside round then arms anew if it passes the
    earlier checks for a duplicate of the reference (row 2) and for order (row 3). -/
theorem th26_clock_behind (s : MintRef) (b : Reference) (c : Clock) (h : c.now.toNat < s.arming.at_.toNat) :
    isLive s b c = false ∧ ripe c.now s.arming.at_ s.arming.time c.slot s.arming.signedSlot = false := by
  have hn : decide (s.arming.at_ <= c.now) = false := decide_eq_false (fun x => by have := UInt64.le_iff_toNat_le.mp x; omega)
  unfold isLive armingLive ripe
  rw [hn]; simp

/-- The slot of storage: an `Aggregate` leaves the arming as it is, clears it, or stores a candidate
    with the local slot of this very instruction. -/
theorem th26_candidate_slot (s : MintRef) (pred : Option MintRef) (r : Round) (c : Clock) (s' : MintRef) (h : aggregate s pred r c = some s') :
    s'.arming = s.arming ∨ s'.arming = cleared ∨
      (s'.arming.postedSlot = c.slot ∧ s'.arming.signedSlot = r.signedSlot ∧ s'.arming.time = r.time ∧ s'.arming.digest = r.digest) := by
  unfold aggregate at h
  generalize rowOf s pred r c = row at h
  unfold store at h
  split at h
  · injection h with h; rw [← h]; exact Or.inr (Or.inl rfl)
  split at h
  · split at h
    · injection h with h; rw [← h]
      simp only [adopt]
      split
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · injection h with h; rw [← h]; exact Or.inl rfl
  split at h
  · injection h with h; rw [← h]; exact Or.inl rfl
  split at h
  · injection h with h; rw [← h]; exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
  split at h
  · injection h with h; rw [← h]; exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
  · exact absurd h (by simp)

/-- A successor without history that receives the inherited round itself acquires its own history. -/
theorem th26_successor_adopts (s : MintRef) (pred : Option MintRef) (r : Round) (c : Clock) (b : Reference) (hs : s.reference = none)
    (hb : base s pred = some b) (h : r.digest = b.round.digest ∧ r.time = b.round.time) :
    ∃ s', aggregate s pred r c = some s' ∧ s'.reference = some ⟨r, c.slot⟩ ∧ s'.selection = selectionInForce s pred := by
  have hrow : rowOf s pred r c = 2 := by
    rw [row_of_base s pred r c b hb]
    exact (th26_first_match _ _ _ _ _ _ _ _).2.1.mpr ⟨rfl, by rw [h.1, h.2]; simp⟩
  exact ⟨_, (th26_adoption s pred r c b hs hb hrow).2.2, rfl, rfl⟩

/-- What a successor without history does with a round newer than the inherited reference and than a
    live candidate. Either it acquires its own history (inside, or confirmed), or it stores the round
    as its candidate and still has no history, or the round is the live candidate and nothing changes.
    Only the first is progress in the sense of an own price. The statement also holds with own history. -/
theorem th26_successor_newer (s : MintRef) (pred : Option MintRef) (r : Round) (c : Clock) (b : Reference)
    (hb : base s pred = some b) (h1 : b.round.time.toNat < r.time.toNat) (h2 : isLive s b c = true → s.arming.time.toNat < r.time.toNat) :
    (aggregate s pred r c = some (accept s pred r c) ∧ (rowOf s pred r c = 6 ∨ rowOf s pred r c = 8)) ∨
      (∃ at_ t, aggregate s pred r c = some { s with arming := candidate r at_ t c.slot } ∧
        ((isLive s b c = false ∧ at_ = c.now ∧ t = b.round.time) ∨ (isLive s b c = true ∧ at_ = s.arming.at_ ∧ t = s.arming.refTime))) ∨
      (aggregate s pred r c = some s ∧ isLive s b c = true ∧ r.digest = s.arming.digest) := by
  have hrows := th26_first_match false (decide (r.digest = b.round.digest) && r.time == b.round.time) (r.time <= b.round.time) (isLive s b c)
    (decide (r.digest = s.arming.digest)) (r.time <= s.arming.time)
    (inside r.price r.unit b.round.price b.round.unit (satSub r.time b.round.time))
    (ripe c.now s.arming.at_ s.arming.time c.slot s.arming.signedSlot && agrees r.price r.unit s.arming.price s.arming.unit)
  have hrow := row_of_base s pred r c b hb
  rw [← hrow] at hrows
  obtain ⟨r1, r2, r3, r4, r5, _, r7, _, r9⟩ := hrows
  obtain ⟨lo, hi⟩ := th26_total s pred r c
  have cases9 : (rowOf s pred r c).toNat = 1 ∨ (rowOf s pred r c).toNat = 2 ∨ (rowOf s pred r c).toNat = 3 ∨ (rowOf s pred r c).toNat = 4 ∨
      (rowOf s pred r c).toNat = 5 ∨ (rowOf s pred r c).toNat = 6 ∨ (rowOf s pred r c).toNat = 7 ∨ (rowOf s pred r c).toNat = 8 ∨ (rowOf s pred r c).toNat = 9 := by omega
  rcases cases9 with e | e | e | e | e | e | e | e | e <;> have e := eq_of_toNat (by decide) e
  · exact absurd (r1.mp e) (by decide)
  · have := (r2.mp e).2
    rw [Bool.and_eq_true, beq_iff_eq] at this
    rw [this.2] at h1; omega
  · have := of_decide_eq_true (r3.mp e).2.2
    rw [UInt64.le_iff_toNat_le] at this; omega
  · have := r4.mp e
    exact Or.inr (Or.inr ⟨th26_duplicates s pred r c (Or.inl e), this.2.2.2.1, of_decide_eq_true this.2.2.2.2⟩)
  · obtain ⟨_, _, _, hl, _, ho⟩ := r5.mp e
    have := of_decide_eq_true ho
    rw [UInt64.le_iff_toNat_le] at this
    have := h2 hl
    omega
  · exact Or.inl ⟨by unfold aggregate; rw [e]; rfl, Or.inl e⟩
  · exact Or.inr (Or.inl ⟨_, _, th26_arming s pred r c b hb e, Or.inl ⟨(r7.mp e).2.2.2.1, rfl, rfl⟩⟩)
  · exact Or.inl ⟨by unfold aggregate; rw [e]; rfl, Or.inr e⟩
  · exact Or.inr (Or.inl ⟨_, _, th26_replacement s pred r c e, Or.inr ⟨(r9.mp e).2.2.2.1, rfl, rfl⟩⟩)

/-- A round older than the reference in force is refused, whoever delivers it and however often. -/
theorem th26_superseded_round (s : MintRef) (pred : Option MintRef) (r : Round) (c : Clock) (b : Reference) (hb : base s pred = some b)
    (h : r.time.toNat < b.round.time.toNat) : aggregate s pred r c = none := by
  apply (th26_refusals s pred r c).mpr
  left
  rw [row_of_base s pred r c b hb]
  refine (th26_first_match _ _ _ _ _ _ _ _).2.2.1.mpr ⟨rfl, ?_, ?_⟩
  · have : r.time ≠ b.round.time := fun x => by rw [x] at h; omega
    simp [this]
  · exact decide_eq_true (UInt64.le_iff_toNat_le.mpr (by omega))

/-- A mint's own reference only ever moves to a strictly newer observation. No path makes an old
    price look new: the stored time is that of the accepted round. -/
theorem th26_reference_moves_forward (s : MintRef) (pred : Option MintRef) (r : Round) (c : Clock) (x : Reference) (hx : s.reference = some x)
    (s' : MintRef) (h : aggregate s pred r c = some s') :
    s'.reference = some x ∨ (s'.reference = some ⟨r, c.slot⟩ ∧ x.round.time.toNat < r.time.toNat) := by
  have hb : base s pred = some x := by unfold base; rw [hx]
  obtain ⟨h1, h9⟩ := th26_total s pred r c
  have hrows := th26_first_match false (decide (r.digest = x.round.digest) && r.time == x.round.time) (r.time <= x.round.time) (isLive s x c)
    (decide (r.digest = s.arming.digest)) (r.time <= s.arming.time)
    (inside r.price r.unit x.round.price x.round.unit (satSub r.time x.round.time))
    (ripe c.now s.arming.at_ s.arming.time c.slot s.arming.signedSlot && agrees r.price r.unit s.arming.price s.arming.unit)
  have hrow := row_of_base s pred r c x hb
  rw [← hrow] at hrows
  have newer : (decide (r.time <= x.round.time)) = false → x.round.time.toNat < r.time.toNat := by
    intro ho
    have := of_decide_eq_false ho
    rw [UInt64.le_iff_toNat_le] at this
    omega
  unfold aggregate at h
  have cases9 : (rowOf s pred r c).toNat = 1 ∨ (rowOf s pred r c).toNat = 2 ∨ (rowOf s pred r c).toNat = 3 ∨ (rowOf s pred r c).toNat = 4 ∨
      (rowOf s pred r c).toNat = 5 ∨ (rowOf s pred r c).toNat = 6 ∨ (rowOf s pred r c).toNat = 7 ∨ (rowOf s pred r c).toNat = 8 ∨ (rowOf s pred r c).toNat = 9 := by omega
  rcases cases9 with e | e | e | e | e | e | e | e | e <;> have e := eq_of_toNat (by decide) e <;> rw [e] at h
  · exact absurd (hrows.1.mp e) (by decide)
  · simp [store, hx] at h; rw [← h]; exact Or.inl hx
  · simp [store] at h
  · simp [store] at h; rw [← h]; exact Or.inl hx
  · simp [store] at h
  · simp [store, accept] at h; rw [← h]
    exact Or.inr ⟨rfl, newer (hrows.2.2.2.2.2.1.mp e).2.2.1⟩
  · simp [store] at h; rw [← h]; exact Or.inl hx
  · simp [store, accept] at h; rw [← h]
    exact Or.inr ⟨rfl, newer (hrows.2.2.2.2.2.2.2.1.mp e).2.2.1⟩
  · simp [store] at h; rw [← h]; exact Or.inl hx

/-! ### TH-29: `Publish` -/

/-- The fields of a price account that a publication writes, without `previousPublishTime`. -/
structure Shown where
  price : UInt64
  conf : UInt64
  emaPrice : UInt64
  emaConf : UInt64
  time : UInt64
  postedSlot : UInt64
  obsSlot : UInt64
  signedSlot : UInt64
  depthA : UInt64
  depthB : UInt64
  venueA : UInt64
  venueB : UInt64
  flags : UInt64
  digest : Nat

structure PriceAccount where
  shown : Option Shown
  previousTime : UInt64

/-- What a price account at `unit` shows of a reference. The two EMA fields are copies of price and
    confidence; no average is computed. -/
def view (b : Reference) (unit : UInt64) : Shown :=
  let factor := pow10 (unit - b.round.unit)
  ⟨b.round.price * factor, b.round.conf * factor, b.round.price * factor, b.round.conf * factor, b.round.time, b.postedSlot, b.round.obsSlot, b.round.signedSlot, b.round.depthA, b.round.depthB,
    b.round.venueA, b.round.venueB, b.round.flags, b.round.digest⟩

/-- One `Publish`: refused without history, for a finer unit and outside the price domain. An account
    that already shows this digest and time stays as it is. -/
def publish (s : MintRef) (unit : UInt64) (a : PriceAccount) : Option PriceAccount :=
  match s.reference with
  | none => none
  | some b =>
    if b.round.unit ≤ unit ∧ publishable b.round.price (unit - b.round.unit) = true then
      match a.shown with
      | some x => if x.digest = b.round.digest ∧ x.time = b.round.time then some a else some ⟨some (view b unit), x.time⟩
      | none => some ⟨some (view b unit), 0⟩
    else none

/-- Publishing the same accepted round again changes nothing. -/
theorem th29_idempotent (s : MintRef) (unit : UInt64) (a a' : PriceAccount) (h : publish s unit a = some a') : publish s unit a' = some a' := by
  unfold publish at h ⊢
  split at h
  · exact absurd h (by simp)
  · rename_i b _
    split at h
    · rename_i hc
      rw [ite_eq_left hc]
      split at h
      · rename_i x hx
        split at h
        · rename_i hsame
          injection h with h
          rw [← h, hx]
          simp [hsame]
        · injection h with h
          rw [← h]
          simp [view]
      · injection h with h
        rw [← h]
        simp [view]
    · exact absurd h (by simp)

/-- A FEED and one price account over time: accepted rounds and publications in any order. -/
inductive Reachable (unit : UInt64) : MintRef → PriceAccount → Prop
  | start (s : MintRef) (h : s.reference = none) : Reachable unit s ⟨none, 0⟩
  | aggregate {s s' : MintRef} {a : PriceAccount} (pred : Option MintRef) (r : Round) (c : Clock) (h : Reachable unit s a)
      (step : aggregate s pred r c = some s') : Reachable unit s' a
  | publish {s : MintRef} {a a' : PriceAccount} (h : Reachable unit s a) (step : publish s unit a = some a') : Reachable unit s a'

/-- Whatever an account shows came from the current reference or from an older observation. -/
theorem shown_is_current_or_older (unit : UInt64) (s : MintRef) (a : PriceAccount) (h : Reachable unit s a) (x : Shown) (hx : a.shown = some x) :
    ∃ b, s.reference = some b ∧ (x = view b unit ∨ x.time.toNat < b.round.time.toNat) := by
  induction h with
  | start s h => exact absurd hx (by simp)
  | @aggregate s s' a pred r c _ step ih =>
    obtain ⟨b, hb, hv⟩ := ih hx
    rcases th26_reference_moves_forward s pred r c b hb s' step with h' | ⟨h', newer⟩
    · exact ⟨b, h', hv⟩
    · refine ⟨_, h', Or.inr ?_⟩
      rcases hv with hv | hv
      · rw [hv]; exact newer
      · exact Nat.lt_trans hv newer
  | @publish s a a' _ step ih =>
    unfold publish at step
    split at step
    · exact absurd step (by simp)
    · rename_i b hb
      split at step
      · split at step
        · rename_i y hy
          split at step
          · injection step with step
            rw [← step] at hx
            exact ih hx
          · injection step with step
            rw [← step] at hx
            injection hx with hx
            exact ⟨b, hb, Or.inl hx.symm⟩
        · injection step with step
          rw [← step] at hx
          injection hx with hx
          exact ⟨b, hb, Or.inl hx.symm⟩
      · exact absurd step (by simp)

/-- After a publication the account shows exactly the view of the current reference at its unit:
    every field a publication writes, except `previousPublishTime`, is a function of the mint reference
    and the unit. -/
theorem th29_function_of_reference (unit : UInt64) (s : MintRef) (a a' : PriceAccount) (h : Reachable unit s a) (step : publish s unit a = some a') :
    ∃ b, s.reference = some b ∧ a'.shown = some (view b unit) := by
  have hr := Reachable.publish h step
  have hidem := th29_idempotent s unit a a' step
  unfold publish at step
  split at step
  · exact absurd step (by simp)
  · rename_i b hb
    refine ⟨b, hb, ?_⟩
    split at step
    · split at step
      · rename_i y hy
        split at step
        · rename_i hsame
          injection step with step
          obtain ⟨b', hb', hv⟩ := shown_is_current_or_older unit s a h y hy
          rw [hb] at hb'
          injection hb' with hb'
          rw [← step, hy]
          rcases hv with hv | hv
          · rw [hv, hb']
          · rw [← hb', hsame.2] at hv
            exact absurd hv (Nat.lt_irrefl _)
        · injection step with step
          rw [← step]
      · injection step with step
        rw [← step]
    · exact absurd step (by simp)

/-- The shown price is the reference price times a power of ten, without rounding, at most 10^12. -/
theorem th29_exact_multiple (s : MintRef) (unit : UInt64) (a a' : PriceAccount) (h : publish s unit a = some a') :
    ∃ b, s.reference = some b ∧ b.round.unit.toNat ≤ unit.toNat ∧
      (view b unit).price.toNat = b.round.price.toNat * 10 ^ (unit.toNat - b.round.unit.toNat) ∧ (view b unit).price.toNat ≤ 1000000000000 := by
  unfold publish at h
  split at h
  · exact absurd h (by simp)
  · rename_i b hb
    split at h
    · rename_i hc
      have hu := UInt64.le_iff_toNat_le.mp hc.1
      obtain ⟨_, _, h3, h4⟩ := th25_publish_exact _ _ hc.2
      rw [sub_toNat _ _ hu] at h3 h4
      have he : (view b unit).price.toNat = b.round.price.toNat * 10 ^ (unit.toNat - b.round.unit.toNat) := h3
      exact ⟨b, hb, hu, he, by rw [he]; exact h4⟩
    · exact absurd h (by simp)

end PerpUpG0003.FeedModel
