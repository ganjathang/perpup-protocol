/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Source-definition proofs for Generation 2 FEED.
  They cover aggregation arithmetic, two-hop interval containment, depth monotonicity,
  circuit-breaker bounds, rent-ceiling exactness, PDA tag separation and layout invariants.
-/
import PerpUpG0002.Feed

namespace PerpUpG0002.FeedProofs
open PerpUpG0002.Feed

/-! ### 1. Aggregation arithmetic (`meanOf`, `widenedConf`) -/

theorem minmax_toNat (a b : UInt64) :
    (min a b).toNat = min a.toNat b.toNat ∧ (max a b).toNat = max a.toNat b.toNat ∧ min a b ≤ max a b := by
  by_cases h : a ≤ b
  · have h' := UInt64.le_iff_toNat_le.mp h
    simp only [UInt64.min_def, UInt64.max_def, h, ite_true]
    exact ⟨by omega, by omega, trivial⟩
  · have h' : ¬ a.toNat ≤ b.toNat := fun x => h (UInt64.le_iff_toNat_le.mpr x)
    simp only [UInt64.min_def, UInt64.max_def, h, ite_false]
    exact ⟨by omega, by omega, UInt64.le_iff_toNat_le.mpr (by omega)⟩

theorem meanOf_toNat (a b : UInt64) : (meanOf a b).toNat = (a.toNat + b.toNat) / 2 := by
  unfold meanOf
  obtain ⟨h1, h2, h3⟩ := minmax_toNat a b
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  rw [UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ h3, h1, h2]
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem meanOf_between (a b : UInt64) :
    min a.toNat b.toNat ≤ (meanOf a b).toNat ∧ (meanOf a b).toNat ≤ max a.toNat b.toNat := by
  rw [meanOf_toNat]; omega

theorem widenedConf_covers (pa pb ca cb : UInt64) (hpa : pa.toNat ≤ 1_000_000_000_000)
    (hpb : pb.toNat ≤ 1_000_000_000_000) (hca : ca.toNat ≤ pa.toNat) (hcb : cb.toNat ≤ pb.toNat) :
    (widenedConf pa pb ca cb).toNat =
        max ca.toNat cb.toNat + ((max pa.toNat pb.toNat - min pa.toNat pb.toNat) -
          (max pa.toNat pb.toNat - min pa.toNat pb.toNat) / 2) ∧
      (meanOf pa pb).toNat + (widenedConf pa pb ca cb).toNat ≥ max pa.toNat pb.toNat ∧
      (meanOf pa pb).toNat ≤ min pa.toNat pb.toNat + (widenedConf pa pb ca cb).toNat := by
  obtain ⟨h1, h2, h3⟩ := minmax_toNat pa pb
  obtain ⟨_, hc, _⟩ := minmax_toNat ca cb
  have hhalf : ((max pa pb - min pa pb) / 2) ≤ (max pa pb - min pa pb) := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_div]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  have hconf : (widenedConf pa pb ca cb).toNat =
      max ca.toNat cb.toNat + ((max pa.toNat pb.toNat - min pa.toNat pb.toNat) -
        (max pa.toNat pb.toNat - min pa.toNat pb.toNat) / 2) := by
    unfold widenedConf
    rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ hhalf, UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ h3, h1, h2, hc]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  refine ⟨hconf, ?_, ?_⟩ <;> rw [meanOf_toNat, hconf] <;> omega

/-! ### 2. Two-hop WSOL-to-USDC interval containment & depth monotonicity -/

/-- Outward-rounded integer product interval `[pUsdc - cUsdc, pUsdc + cUsdc]` contains the exact scaled
    product `p * r / 10^6` for every `p ∈ [pT - cT, pT + cT]` and `r ∈ [R - dR, R + dR]`. -/
theorem twoHop_interval_containment (pT cT R dR p r : Nat)
    (hpLo : pT - cT ≤ p) (hpHi : p ≤ pT + cT)
    (hrLo : R - dR ≤ r) (hrHi : r ≤ R + dR) :
    let scale := 1_000_000
    let pUsdc := pT * R / scale
    let hiProd := (pT + cT) * (R + dR) / scale + (if ((pT + cT) * (R + dR)) % scale == 0 then 0 else 1)
    let loProd := (pT - cT) * (R - dR) / scale
    let cUsdc := max (hiProd - pUsdc) (pUsdc - loProd)
    (pUsdc - cUsdc) * scale ≤ p * r ∧ p * r ≤ (pUsdc + cUsdc) * scale := by
  intro scale pUsdc hiProd loProd cUsdc
  have hprodLo : (pT - cT) * (R - dR) ≤ p * r := Nat.mul_le_mul hpLo hrLo
  have hprodHi : p * r ≤ (pT + cT) * (R + dR) := Nat.mul_le_mul hpHi hrHi
  have hloDiv : loProd ≤ p * r / scale := Nat.div_le_div_right hprodLo
  have hloLeP : loProd ≤ pUsdc := Nat.div_le_div_right (Nat.mul_le_mul (Nat.sub_le pT cT) (Nat.sub_le R dR))
  have hpLeLo : pUsdc - cUsdc ≤ loProd := by
    have : pUsdc - loProd ≤ cUsdc := Nat.le_max_right _ _
    exact Nat.sub_le_iff_le_add.mpr (by omega)
  have hloBound : loProd * scale ≤ (pT - cT) * (R - dR) := Nat.div_mul_le_self _ scale
  have hleft : (pUsdc - cUsdc) * scale ≤ p * r := by
    calc (pUsdc - cUsdc) * scale ≤ loProd * scale := Nat.mul_le_mul_right scale hpLeLo
      _ ≤ (pT - cT) * (R - dR) := hloBound
      _ ≤ p * r := hprodLo
  have hhiLe : pUsdc + cUsdc ≥ hiProd := by omega
  have hhiCeil : (pT + cT) * (R + dR) ≤ hiProd * scale := by
    dsimp only [hiProd]
    have hdiv := Nat.div_add_mod ((pT + cT) * (R + dR)) scale
    by_cases hm : ((pT + cT) * (R + dR)) % scale = 0
    · simp [hm]; omega
    · have hm' : (((pT + cT) * (R + dR)) % scale == 0) = false := by
        exact beq_false_of_ne hm
      simp [hm']
      have hlt : ((pT + cT) * (R + dR)) % scale < scale := Nat.mod_lt _ (by decide)
      omega
  have hright : p * r ≤ (pUsdc + cUsdc) * scale := by
    calc p * r ≤ (pT + cT) * (R + dR) := hprodHi
      _ ≤ hiProd * scale := hhiCeil
      _ ≤ (pUsdc + cUsdc) * scale := Nat.mul_le_mul_right scale hhiLe
  exact ⟨hleft, hright⟩

/-- Conservative USDC depth conversion never exceeds the exact product at any valid reference price. -/
theorem twoHop_depth_monotone (dWsol R dR r : Nat) (hrLo : R - dR ≤ r) :
    let scale := 1_000_000
    (dWsol * (R - dR) / scale) * scale ≤ dWsol * r := by
  intro scale
  calc (dWsol * (R - dR) / scale) * scale ≤ dWsol * (R - dR) := Nat.div_mul_le_self _ scale
    _ ≤ dWsol * r := Nat.mul_le_mul_left dWsol hrLo

/-! ### 3. Circuit breaker bound -/

theorem circuitAllowedBps_bounded (dt : UInt64) :
    500 ≤ (circuitAllowedBps dt).toNat ∧ (circuitAllowedBps dt).toNat ≤ 3500 := by
  unfold circuitAllowedBps
  have hc : (min dt 1000).toNat ≤ 1000 := by
    by_cases h : dt ≤ 1000
    · have := UInt64.le_iff_toNat_le.mp h
      simp only [UInt64.min_def, h, ite_true]
      exact this
    · simp only [UInt64.min_def, h, ite_false]
      decide
  have hsum :
      (PerpUpG0002.FeedConfig.CIRCUIT_BASE_MOVE_BPS + min dt 1000 * PerpUpG0002.FeedConfig.CIRCUIT_MOVE_BPS_PER_SEC).toNat =
        500 + (min dt 1000).toNat * 50 := by
    change (500 + min dt 1000 * 50 : UInt64).toNat = 500 + (min dt 1000).toNat * 50
    rw [UInt64.toNat_add, UInt64.toNat_mul]
    have h500 : (500 : UInt64).toNat = 500 := by decide
    have h50 : (50 : UInt64).toNat = 50 := by decide
    rw [h500, h50]
    omega
  have hcap : PerpUpG0002.FeedConfig.CIRCUIT_MAX_WINDOW_MOVE_BPS.toNat = 3500 := by decide
  rw [UInt64.min_def]
  by_cases h : PerpUpG0002.FeedConfig.CIRCUIT_MAX_WINDOW_MOVE_BPS ≤
      PerpUpG0002.FeedConfig.CIRCUIT_BASE_MOVE_BPS + min dt 1000 * PerpUpG0002.FeedConfig.CIRCUIT_MOVE_BPS_PER_SEC
  · rw [ite_eq_left h, hcap]; omega
  · rw [ite_eq_right h, hsum]
    have hlt : ¬ 3500 ≤ 500 + (min dt 1000).toNat * 50 := by
      intro x; exact h (UInt64.le_iff_toNat_le.mpr (by rw [hcap, hsum]; exact x))
    omega

/-! ### 4. Rent exemption integer ceiling -/

private theorem ceilDiv_pow_self (n k : Nat) : (n * 2 ^ k + (2 ^ k - 1)) / 2 ^ k = n := by
  have hd : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ k), Nat.zero_add]

private theorem ceilDiv_pow_double (n k : Nat) : (n * (2 * 2 ^ k) + (2 ^ k - 1)) / 2 ^ k = n * 2 := by
  have hrew : n * (2 * 2 ^ k) = (n * 2) * 2 ^ k := by ac_rfl
  rw [hrew]
  exact ceilDiv_pow_self (n * 2) k

private theorem ceilDiv_pow_three_halves (n k : Nat) :
    (n * (3 * 2 ^ k) + (2 * 2 ^ k - 1)) / (2 * 2 ^ k) = (n * 3 + 1) / 2 := by
  have hd : 0 < 2 ^ k := Nat.two_pow_pos k
  have hD : 0 < 2 * 2 ^ k := by omega
  by_cases hp : n * 3 % 2 = 0
  · let q := n * 3 / 2
    have hq : n * 3 = 2 * q := by omega
    have hnum : n * (3 * 2 ^ k) = q * (2 * 2 ^ k) := by
      calc n * (3 * 2 ^ k) = (n * 3) * 2 ^ k := (Nat.mul_assoc n 3 (2 ^ k)).symm
        _ = (2 * q) * 2 ^ k := by rw [hq]
        _ = q * (2 * 2 ^ k) := by ac_rfl
    rw [hnum, Nat.add_comm, Nat.add_mul_div_right _ _ hD,
      Nat.div_eq_of_lt (by omega : 2 * 2 ^ k - 1 < 2 * 2 ^ k), Nat.zero_add]
    omega
  · let q := n * 3 / 2
    have hq : n * 3 = 2 * q + 1 := by omega
    have hnum : n * (3 * 2 ^ k) + (2 * 2 ^ k - 1) =
        (2 ^ k + (2 * 2 ^ k - 1)) + q * (2 * 2 ^ k) := by
      calc n * (3 * 2 ^ k) + (2 * 2 ^ k - 1)
          = (n * 3) * 2 ^ k + (2 * 2 ^ k - 1) := by rw [Nat.mul_assoc]
        _ = (2 * q + 1) * 2 ^ k + (2 * 2 ^ k - 1) := by rw [hq]
        _ = q * (2 * 2 ^ k) + 2 ^ k + (2 * 2 ^ k - 1) := by
            rw [Nat.add_mul, Nat.one_mul]
            have hswap : 2 * q * 2 ^ k = q * (2 * 2 ^ k) := by ac_rfl
            rw [hswap]
        _ = (2 ^ k + (2 * 2 ^ k - 1)) + q * (2 * 2 ^ k) := by omega
    rw [hnum, Nat.add_mul_div_right _ _ hD]
    have hrem : (2 ^ k + (2 * 2 ^ k - 1)) / (2 * 2 ^ k) = 1 := by
      have hsplit : 2 ^ k + (2 * 2 ^ k - 1) = (2 ^ k - 1) + 1 * (2 * 2 ^ k) := by omega
      rw [hsplit, Nat.add_mul_div_right _ _ hD,
        Nat.div_eq_of_lt (by omega : 2 ^ k - 1 < 2 * 2 ^ k), Nat.zero_add]
    rw [hrem]
    omega

private theorem rentCeilPure_lt_branch (rate bytes bits : UInt64)
    (hsign : (bits >>> 63) = 0)
    (hexpLo : ¬ ((bits >>> 52) &&& 0x7ff) < (1012 : UInt64))
    (hexpHi : ¬ ((bits >>> 52) &&& 0x7ff) > (1086 : UInt64))
    (hexpLt : ((bits >>> 52) &&& 0x7ff) < (1075 : UInt64))
    (hfit : rate.toNat * bytes.toNat < 2 ^ 62) (h0 : rate * bytes ≠ 0) :
    let mant := ((1 : UInt64) <<< 52) ||| (bits &&& 0xfffffffffffff)
    let denom := (1 : UInt64) <<< ((1075 : UInt64) - ((bits >>> 52) &&& 0x7ff))
    let q := (rate.toNat * bytes.toNat * mant.toNat + denom.toNat - 1) / denom.toNat
    rentCeilPure rate bytes bits = if q < 2 ^ 64 then some q.toUInt64 else none := by
  have hbase : (rate * bytes).toNat = rate.toNat * bytes.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega : rate.toNat * bytes.toNat < 2 ^ 64)]
  have hnoov : ¬ (rate != 0 && rate * bytes / rate != bytes) = true := by
    by_cases hr : rate = 0
    · simp only [hr, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
    · have hrPos : 0 < rate.toNat := by
        have hne : rate.toNat ≠ 0 := fun hz => hr (UInt64.toNat_inj.mp (by rw [hz]; rfl))
        omega
      have heq : rate * bytes / rate = bytes :=
        UInt64.toNat_inj.mp (by rw [UInt64.toNat_div, hbase]; exact Nat.mul_div_cancel_left _ hrPos)
      simp only [heq, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, not_false_eq_true]
  unfold rentCeilPure
  dsimp only
  rw [hsign, ite_eq_right (by
    simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq]
    exact fun hx => hx.elim hexpLo hexpHi)]
  rw [ite_eq_right hnoov, ite_eq_right (by simp only [beq_iff_eq]; exact h0)]
  rw [ite_eq_left hexpLt, hbase]

theorem rentCeilPure_exact_one_two_half (rate bytes : UInt64)
    (hfit : rate.toNat * bytes.toNat < 2 ^ 62) :
    rentCeilPure rate bytes 0x3ff0000000000000 = some (rate.toNat * bytes.toNat).toUInt64 ∧
    rentCeilPure rate bytes 0x4000000000000000 = some (rate.toNat * bytes.toNat * 2).toUInt64 ∧
    rentCeilPure rate bytes 0x3ff8000000000000 = some ((rate.toNat * bytes.toNat * 3 + 1) / 2).toUInt64 := by
  have hbase : (rate * bytes).toNat = rate.toNat * bytes.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega : rate.toNat * bytes.toNat < 2 ^ 64)]
  by_cases h0 : rate * bytes = 0
  · have hz : rate.toNat * bytes.toNat = 0 := by rw [← hbase, h0]; rfl
    have hnoov : ¬ (rate != 0 && rate * bytes / rate != bytes) = true := by
      by_cases hr : rate = 0
      · simp only [hr, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
      · have hrPos : 0 < rate.toNat := by
          have hne : rate.toNat ≠ 0 := fun hz' => hr (UInt64.toNat_inj.mp (by rw [hz']; rfl))
          omega
        have heq : rate * bytes / rate = bytes :=
          UInt64.toNat_inj.mp (by rw [UInt64.toNat_div, hbase]; exact Nat.mul_div_cancel_left _ hrPos)
        simp only [heq, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, not_false_eq_true]
    have hzero : ∀ b : UInt64, b >>> 63 = 0 →
        ¬ (b >>> 52 &&& 0x7ff) < (1012 : UInt64) → ¬ (b >>> 52 &&& 0x7ff) > (1086 : UInt64) →
        rentCeilPure rate bytes b = some 0 := by
      intro b hs hlo hhi
      unfold rentCeilPure
      dsimp only
      rw [hs, ite_eq_right (by
        simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq]
        exact fun hx => hx.elim hlo hhi)]
      rw [ite_eq_right hnoov, ite_eq_left (by simp only [beq_iff_eq]; exact h0)]
    refine ⟨?_, ?_, ?_⟩
    · rw [hz, hzero _ (by decide) (by decide) (by decide)]; rfl
    · rw [hz, hzero _ (by decide) (by decide) (by decide)]; rfl
    · rw [hz, hzero _ (by decide) (by decide) (by decide)]; rfl
  · refine ⟨?_, ?_, ?_⟩
    · have h := rentCeilPure_lt_branch rate bytes 0x3ff0000000000000
        (by decide) (by decide) (by decide) (by decide) hfit h0
      dsimp only at h
      have hmant : (((1 : UInt64) <<< 52) ||| ((0x3ff0000000000000 : UInt64) &&& (0xfffffffffffff : UInt64))).toNat = 2 ^ 52 := by
        rw [show ((1 : UInt64) <<< 52) ||| ((0x3ff0000000000000 : UInt64) &&& (0xfffffffffffff : UInt64)) = (1 : UInt64) <<< 52 by decide]
        change (1 * 2 ^ 52) % 2 ^ 64 = 2 ^ 52
        rw [Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]
      have hden : ((1 : UInt64) <<< ((1075 : UInt64) - (((0x3ff0000000000000 : UInt64) >>> 52) &&& 0x7ff))).toNat = 2 ^ 52 := by
        rw [show ((1075 : UInt64) - (((0x3ff0000000000000 : UInt64) >>> 52) &&& 0x7ff)) = 52 by decide]
        change (1 * 2 ^ 52) % 2 ^ 64 = 2 ^ 52
        rw [Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]
      rw [hmant, hden, Nat.add_sub_assoc (Nat.two_pow_pos 52), ceilDiv_pow_self] at h
      rw [h, ite_eq_left (by omega)]
    · have h := rentCeilPure_lt_branch rate bytes 0x4000000000000000
        (by decide) (by decide) (by decide) (by decide) hfit h0
      dsimp only at h
      have hmant : (((1 : UInt64) <<< 52) ||| ((0x4000000000000000 : UInt64) &&& (0xfffffffffffff : UInt64))).toNat = 2 * 2 ^ 51 := by
        rw [show ((1 : UInt64) <<< 52) ||| ((0x4000000000000000 : UInt64) &&& (0xfffffffffffff : UInt64)) = (1 : UInt64) <<< 52 by decide]
        change (1 * 2 ^ 52) % 2 ^ 64 = 2 * 2 ^ 51
        rw [Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega)), show (52 : Nat) = 1 + 51 from rfl, Nat.pow_add, Nat.pow_one]
      have hden : ((1 : UInt64) <<< ((1075 : UInt64) - (((0x4000000000000000 : UInt64) >>> 52) &&& 0x7ff))).toNat = 2 ^ 51 := by
        rw [show ((1075 : UInt64) - (((0x4000000000000000 : UInt64) >>> 52) &&& 0x7ff)) = 51 by decide]
        change (1 * 2 ^ 51) % 2 ^ 64 = 2 ^ 51
        rw [Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]
      rw [hmant, hden, Nat.add_sub_assoc (Nat.two_pow_pos 51), ceilDiv_pow_double] at h
      rw [h, ite_eq_left (by omega)]
    · have h := rentCeilPure_lt_branch rate bytes 0x3ff8000000000000
        (by decide) (by decide) (by decide) (by decide) hfit h0
      dsimp only at h
      have hmant : (((1 : UInt64) <<< 52) ||| ((0x3ff8000000000000 : UInt64) &&& (0xfffffffffffff : UInt64))).toNat = 3 * 2 ^ 51 := by
        rw [show ((1 : UInt64) <<< 52) ||| ((0x3ff8000000000000 : UInt64) &&& (0xfffffffffffff : UInt64)) = (3 : UInt64) <<< 51 by decide]
        change (3 * 2 ^ 51) % 2 ^ 64 = 3 * 2 ^ 51
        have hlt : 3 * 2 ^ 51 < 2 ^ 64 := by
          calc 3 * 2 ^ 51 < 4 * 2 ^ 51 := by have := Nat.two_pow_pos 51; omega
            _ = 2 ^ 53 := by rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]
            _ < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
        exact Nat.mod_eq_of_lt hlt
      have hden : ((1 : UInt64) <<< ((1075 : UInt64) - (((0x3ff8000000000000 : UInt64) >>> 52) &&& 0x7ff))).toNat = 2 * 2 ^ 51 := by
        rw [show ((1075 : UInt64) - (((0x3ff8000000000000 : UInt64) >>> 52) &&& 0x7ff)) = 52 by decide]
        change (1 * 2 ^ 52) % 2 ^ 64 = 2 * 2 ^ 51
        rw [Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega)), show (52 : Nat) = 1 + 51 from rfl, Nat.pow_add, Nat.pow_one]
      rw [hmant, hden, Nat.add_sub_assoc (by have := Nat.two_pow_pos 51; omega), ceilDiv_pow_three_halves] at h
      rw [h, ite_eq_left (by omega)]

/-! ### 5. Address and format constants -/

theorem recordTag_toNat (v : UInt64) (hv : v.toNat < 65536) : (recordTag v).toNat = 0x7665 + v.toNat * 65536 := by
  unfold recordTag
  simp only [UInt32.toNat_add, UInt32.toNat_mul, UInt64.toNat_toUInt32, RECORD_TAG, UInt32.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod]
  omega

theorem recordTag_ne_feedTag (v : UInt64) (hv : v.toNat < 65536) : recordTag v ≠ FEED_TAG := by
  intro h
  have := congrArg UInt32.toNat h
  rw [recordTag_toNat v hv] at this
  simp only [FEED_TAG, UInt32.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this
  omega

theorem recordTag_injective (v w : UInt64) (hv : v.toNat < 65536) (hw : w.toNat < 65536)
    (h : recordTag v = recordTag w) : v = w := by
  have := congrArg UInt32.toNat h
  rw [recordTag_toNat v hv, recordTag_toNat w hw] at this
  exact UInt64.toNat_inj.mp (by omega)

theorem ed_header_fields :
    ED_HEADER_0 &&& 0xFF = 1 ∧ (ED_HEADER_0 >>> 8) &&& 0xFF = 0 ∧
    (ED_HEADER_0 >>> 16) &&& 0xFFFF = 48 ∧ (ED_HEADER_0 >>> 32) &&& 0xFFFF = 0xFFFF ∧
    (ED_HEADER_0 >>> 48) &&& 0xFFFF = 16 ∧ ED_HEADER_1 &&& 0xFFFF = 0xFFFF ∧
    (ED_HEADER_1 >>> 16) &&& 0xFFFF = 112 ∧ (ED_HEADER_1 >>> 32) &&& 0xFFFF = MSG_LEN ∧
    (ED_HEADER_1 >>> 48) &&& 0xFFFF = 0xFFFF ∧ ED_DATA_LEN = 112 + MSG_LEN ∧ ED_IX_LEN = 2 + 32 + 2 + ED_DATA_LEN := by
  decide

theorem signedDepth_sum_fits (a b : Nat)
    (ha : a ≤ 100_000_000_000_000_000) (hb : b ≤ 100_000_000_000_000_000) :
    a + b < 2 ^ 64 := by omega

theorem feedExtension_fits :
    FeedSrc.recordA + 32 = FeedSrc.recordB ∧ FeedSrc.recordB + 32 = FeedSrc.obsSlot ∧
    FeedSrc.depthA + 8 = FeedSrc.depthB ∧ FeedSrc.depthB + 8 = FeedSrc.lotExp ∧
    FeedSrc.venueB + 2 = FeedSrc.flags ∧ FeedSrc.flags + 1 = FeedSrc.breakerState ∧
    FeedSrc.breakerState + 1 = FeedSrc.refObsSlot ∧
    FeedSrc.refObsSlot + 8 = FeedSrc.pendingBreakerPrice ∧
    FeedSrc.pendingBreakerPrice + 8 = FeedSrc.pendingBreakerTime ∧
    FeedSrc.pendingBreakerTime + 8 = FeedSrc.lastPairDigest ∧
    FeedSrc.lastPairDigest + 24 = FEED_SIZE := by decide

theorem minimumPrice_markSteps (p : Nat)
    (h : PerpUpG0002.FeedConfig.MIN_PRICE.toNat ≤ p) :
    37 ≤ p * 37 / 10_000 ∧ 100 ≤ p * 100 / 10_000 := by
  have floorSize : PerpUpG0002.FeedConfig.MIN_PRICE.toNat = 10_000 := by decide
  rw [floorSize] at h
  omega

theorem recordLayout_fits :
    RecOff.mint + 32 = RecOff.pool ∧ RecOff.pool + 32 = RecOff.peerPool ∧
    RecOff.peerPool + 32 = RecOff.venue ∧ RecOff.signedSlot + 8 = RecOff.signerMask ∧
    RecOff.signerMask + 1 = RecOff.flags ∧ RecOff.flags + 7 = RecOff.pairDigest ∧
    RecOff.pairDigest + 24 = RECORD_SIZE := by decide

#print axioms minmax_toNat
#print axioms meanOf_toNat
#print axioms meanOf_between
#print axioms widenedConf_covers
#print axioms twoHop_interval_containment
#print axioms twoHop_depth_monotone
#print axioms circuitAllowedBps_bounded
#print axioms rentCeilPure_exact_one_two_half
#print axioms recordTag_toNat
#print axioms recordTag_ne_feedTag
#print axioms recordTag_injective
#print axioms ed_header_fields
#print axioms signedDepth_sum_fits
#print axioms feedExtension_fits
#print axioms minimumPrice_markSteps
#print axioms recordLayout_fits

end PerpUpG0002.FeedProofs
