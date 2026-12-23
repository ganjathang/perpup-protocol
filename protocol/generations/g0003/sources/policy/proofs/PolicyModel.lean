/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The arithmetic of a graduation (INTERFACE.md sections 9.1, 9.4 and 12.2): the formulas of
  `Policy.capacity` over natural numbers, and the comparisons of the Verifier over 64-bit words.

  The theorems speak about these definitions. Nothing here shows that a compiled program implements
  them, and none says that the limits are economically sufficient.
-/

namespace PerpUpG0003.PolicyModel

/-! ### Capacity (12.2) -/

def scale : Nat := 1000000
def notionalMax : Nat := 100000000000000
def quantityMax : Nat := 10000000000000

def depthRisk (depth : Nat) : Nat := depth * 15 / 100
def riskBase (equity depth : Nat) : Nat := min equity (depthRisk depth)
def inventory (equity depth price : Nat) : Nat := riskBase equity depth / 15 * scale / price
def fill (equity depth price : Nat) : Nat := riskBase equity depth / 90 * scale / price
def notional (depth : Nat) : Nat := min notionalMax (depthRisk depth * 4 / 45)
def maxOi (depth price : Nat) : Nat := min quantityMax (notional depth * scale / price)

theorem risk_base_bounds (equity depth : Nat) :
    riskBase equity depth ≤ equity ∧ riskBase equity depth * 100 ≤ depth * 15 := by
  unfold riskBase depthRisk
  omega

/-- The largest inventory is worth at most a fifteenth of the pool's equity. -/
theorem inventory_value (equity depth price : Nat) :
    inventory equity depth price * price * 15 ≤ equity * scale := by
  have h : inventory equity depth price * price ≤ riskBase equity depth / 15 * scale := Nat.div_mul_le_self _ _
  have b := (risk_base_bounds equity depth).1
  unfold scale at *
  omega

/-- The largest order is worth at most a ninetieth of the pool's equity. -/
theorem fill_value (equity depth price : Nat) :
    fill equity depth price * price * 90 ≤ equity * scale := by
  have h : fill equity depth price * price ≤ riskBase equity depth / 90 * scale := Nat.div_mul_le_self _ _
  have b := (risk_base_bounds equity depth).1
  unfold scale at *
  omega

/-- The open-interest ceiling is worth at most a seventy-fifth of the depth, and 10^14 atoms. -/
theorem ceiling_value (depth price : Nat) :
    maxOi depth price * price * 75 ≤ depth * scale ∧ maxOi depth price * price ≤ notionalMax * scale := by
  have m : maxOi depth price ≤ notional depth * scale / price := Nat.min_le_right _ _
  have h : maxOi depth price * price ≤ notional depth * scale :=
    Nat.le_trans (Nat.mul_le_mul_right price m) (Nat.div_mul_le_self _ _)
  unfold notional depthRisk notionalMax scale at *
  omega

theorem capacity_monotone {equity equity' depth depth' : Nat} (price : Nat) (he : equity ≤ equity') (hd : depth ≤ depth') :
    inventory equity depth price ≤ inventory equity' depth' price ∧ fill equity depth price ≤ fill equity' depth' price
      ∧ maxOi depth price ≤ maxOi depth' price := by
  have b : riskBase equity depth ≤ riskBase equity' depth' := by unfold riskBase depthRisk; omega
  have d : depthRisk depth ≤ depthRisk depth' := Nat.div_le_div_right (Nat.mul_le_mul_right _ hd)
  have q : depthRisk depth * 4 / 45 ≤ depthRisk depth' * 4 / 45 := Nat.div_le_div_right (Nat.mul_le_mul_right _ d)
  have n : notional depth ≤ notional depth' := by unfold notional; omega
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.div_le_div_right b))
  · exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.div_le_div_right b))
  · have q : notional depth * scale / price ≤ notional depth' * scale / price :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ n)
    unfold maxOi
    omega

/-- An empty reserve gives no order size: the Verifier refuses it as 1308 before it reaches 1524. -/
theorem empty_reserve_has_no_capacity (depth price : Nat) : fill 0 depth price = 0 := by
  simp [fill, riskBase]

/-- Where an order size exists, a ceiling exists: the ceiling is never the reason of a refusal. -/
theorem ceiling_exists {equity depth price : Nat} (hp : 0 < price) (hw : price < 2 ^ 64)
    (h : 0 < fill equity depth price) : 0 < maxOi depth price := by
  have f : price ≤ riskBase equity depth / 90 * scale := by
    have := (Nat.le_div_iff_mul_le hp).mp (Nat.succ_le_of_lt h)
    omega
  have n : price ≤ notional depth * scale := by
    have b : riskBase equity depth / 90 ≤ depthRisk depth * 4 / 45 := by unfold riskBase; omega
    have c : price ≤ depthRisk depth * 4 / 45 * scale := Nat.le_trans f (Nat.mul_le_mul_right _ b)
    have d : price ≤ notionalMax * scale := Nat.le_trans (Nat.le_of_lt hw) (by decide)
    unfold notional
    rcases Nat.le_total notionalMax (depthRisk depth * 4 / 45) with l | l
    · rw [Nat.min_eq_left l]; exact d
    · rw [Nat.min_eq_right l]; exact c
  have q : 0 < notional depth * scale / price := Nat.div_pos n hp
  unfold maxOi quantityMax
  omega

/-- The listed quotients fit 64 bits for a total depth below 2^64 and a price of at least 10,000,000.
    Nothing is claimed for the products before the division. -/
theorem capacity_fits {equity depth price : Nat} (hd : depth < 2 ^ 64) (hp : 10000000 ≤ price) :
    depthRisk depth < 2 ^ 64 ∧ depthRisk depth * 4 / 45 < 2 ^ 64 ∧ inventory equity depth price < 2 ^ 64
      ∧ fill equity depth price < 2 ^ 64 ∧ notional depth * scale / price < 2 ^ 64 := by
  have r : depthRisk depth < 2 ^ 64 := by unfold depthRisk; omega
  have b : riskBase equity depth < 2 ^ 64 := by unfold riskBase; omega
  have small : ∀ x : Nat, x < 2 ^ 64 → x * scale / price < 2 ^ 64 := by
    intro x hx
    have : x * scale / price ≤ x * scale / 10000000 := Nat.div_le_div_left hp (by decide)
    unfold scale at *
    omega
  have n : notional depth < 2 ^ 64 := by unfold notional notionalMax; omega
  exact ⟨r, by omega, small _ (by omega), small _ (by omega), small _ n⟩

/-! ### Supply (9.1) -/

/-- With at least as many share atoms as reserve atoms, no holding is worth more quote atoms than
    it has share atoms. -/
theorem share_value {reserve supply held : Nat} (h : reserve ≤ supply) : reserve * held / supply ≤ held := by
  refine Nat.div_le_of_le_mul ?_
  exact Nat.mul_le_mul_right held h

/-! ### Comparisons over 64-bit words, as the Verifier writes them -/

/-- `requireEligible`, second condition. -/
def confident (price conf : UInt64) : Prop := conf ≤ price ∧ conf * 10000 ≤ price * 500

/-- For an eligible price the products do not wrap: the condition is `conf <= 5 % of price`. -/
theorem confident_iff {price conf : UInt64} (hp : price.toNat ≤ 999999999) :
    confident price conf ↔ conf.toNat * 20 ≤ price.toNat := by
  unfold confident
  rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, UInt64.toNat_mul, UInt64.toNat_mul]
  have a : (10000 : UInt64).toNat = 10000 := rfl
  have b : (500 : UInt64).toNat = 500 := rfl
  rw [a, b, Nat.mod_eq_of_lt (show price.toNat * 500 < 2 ^ 64 by omega)]
  constructor
  · intro ⟨h, k⟩
    rw [Nat.mod_eq_of_lt (show conf.toNat * 10000 < 2 ^ 64 by omega)] at k
    omega
  · intro h
    rw [Nat.mod_eq_of_lt (show conf.toNat * 10000 < 2 ^ 64 by omega)]
    omega

/-- `requireFresh`, times: two's-complement words. -/
def timely (now time : UInt64) : Prop :=
  if now - time < 0x8000000000000000 then now - time ≤ 60 else time - now ≤ 30

/-- For a clock of at least 60 and below 2^62 and every signed 64-bit observation time, the wrapping
    test accepts exactly -60 s to +30 s. -/
theorem timely_iff {now time : UInt64} {t : Int} (hn : now.toNat < 2 ^ 62) (h60 : 60 ≤ now.toNat)
    (ht : -2 ^ 63 ≤ t ∧ t < 2 ^ 63) (word : (time.toNat : Int) = if t < 0 then t + 2 ^ 64 else t) :
    timely now time ↔ -60 ≤ t - now.toNat ∧ t - now.toNat ≤ 30 := by
  have hb := time.toBitVec.isLt
  have hb' : time.toNat < 2 ^ 64 := hb
  unfold timely
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_sub]
  have a : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := rfl
  have b : (60 : UInt64).toNat = 60 := rfl
  have c : (30 : UInt64).toNat = 30 := rfl
  rw [a, b, c]
  split at word <;> split <;> omega

/-- `requireNotArmed`: for a clock below 2^62 and an arming time below 2^63 the wrapping
    age is below 1,200 exactly in the 1,200 s after the arming. The flag is not part of this. -/
theorem armed_iff {now at_ : UInt64} (hn : now.toNat < 2 ^ 62) (ha : at_.toNat < 2 ^ 63) :
    now - at_ < 1200 ↔ at_.toNat ≤ now.toNat ∧ now.toNat < at_.toNat + 1200 := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub]
  have a : (1200 : UInt64).toNat = 1200 := rfl
  rw [a]
  omega

/-- Under the four conditions checked before the pre-state hash, the sum and the three differences are
    exact. This rebuilds neither the DEX account nor its hash. -/
theorem pre_state_exact {reserve buffer held capital buffers : UInt64}
    (h1 : reserve ≤ reserve + buffer) (h2 : reserve + buffer ≤ held) (h3 : reserve ≤ capital) (h4 : buffer ≤ buffers) :
    (held - (reserve + buffer)).toNat + reserve.toNat + buffer.toNat = held.toNat
      ∧ (capital - reserve).toNat + reserve.toNat = capital.toNat ∧ (buffers - buffer).toNat + buffer.toNat = buffers.toNat := by
  rw [UInt64.toNat_sub_of_le _ _ h2, UInt64.toNat_sub_of_le _ _ h3, UInt64.toNat_sub_of_le _ _ h4]
  rw [UInt64.le_iff_toNat_le] at h1 h2 h3 h4
  rw [UInt64.toNat_add] at h1 h2 ⊢
  have r := reserve.toBitVec.isLt
  have b := buffer.toBitVec.isLt
  have r' : reserve.toNat < 2 ^ 64 := r
  have b' : buffer.toNat < 2 ^ 64 := b
  omega

end PerpUpG0003.PolicyModel
