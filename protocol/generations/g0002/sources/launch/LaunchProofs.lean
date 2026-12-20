/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Source-definition Lean 4 proofs for Generation 2 Launch:
  1. Positioned SettleLocked non-dilution and 5x initial-margin reserve preservation.
  2. lotPayment exact telescoping conservation (zero stranded atoms).
  3. Forward-priced Deposit cost bound (`ceil(floor(amount*T/E)*E/T) <= amount`).
  4. RefundResetHolder exact zero-dust conservation.
  5. feeSplit exact conservation modulo bps carry.
  6. rentCeilPure exactness for 1.0, 2.0, 1.5 (parametric-in-k, zero 52-bit decide).
  7. Account layout fit & pairwise distinctness of all 18 PDA tags.
-/
import PerpUpG0002.Launch.Common
import PerpUpG0002.Launch.PoolMath

namespace PerpUpG0002.LaunchProofs
open PerpUpG0002.Launch

/-! ### 1. Positioned SettleLocked non-dilution & 5x IM reserve preservation -/

theorem settleLocked_non_dilutive (E L T : Nat) (hL : L ≤ T) (hT : 0 < T) :
    let A := T - L
    let pay := L * E / T
    (E - pay) * T ≥ E * A := by
  intro A pay
  have hpay : pay * T ≤ L * E := Nat.div_mul_le_self (L * E) T
  have hle : pay ≤ E := by
    have : L * E ≤ T * E := Nat.mul_le_mul_right E hL
    calc pay = L * E / T := rfl
      _ ≤ T * E / T := Nat.div_le_div_right this
      _ = E := Nat.mul_div_cancel_left E hT
  have hsub : (E - pay) * T = E * T - pay * T := Nat.sub_mul E pay T
  have hA : E * T = E * A + E * L := by
    calc E * T = E * (A + L) := by rw [Nat.sub_add_cancel hL]
      _ = E * A + E * L := Nat.mul_add E A L
  have hcomm : E * L = L * E := Nat.mul_comm E L
  omega

theorem settleLocked_preserves_reserve (f E I pay : Nat)
    (hguard : I ≤ E / 5) (hpay : pay ≤ min f (E - 5 * I)) :
    5 * I ≤ E - pay := by
  have h1 : 5 * I ≤ E := by omega
  have h2 : pay ≤ E - 5 * I := Nat.le_trans hpay (Nat.min_le_right _ _)
  omega

theorem availableQuote_spec (capital equity im : UInt64) :
    (availableQuote capital equity im).toNat =
      if im.toNat > equity.toNat / 5 then 0
      else min capital.toNat (equity.toNat - 5 * im.toNat) := by
  unfold availableQuote
  have h5 : (5 : UInt64).toNat = 5 := by decide
  by_cases h : im > equity / 5
  · have h' : im.toNat > equity.toNat / 5 := by
      have := UInt64.lt_iff_toNat_lt.mp h
      rwa [UInt64.toNat_div, h5] at this
    rw [ite_eq_left h, ite_eq_left h']; rfl
  · have h' : ¬ im.toNat > equity.toNat / 5 := by
      intro x
      exact h (UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_div, h5]; exact x))
    rw [ite_eq_right h, ite_eq_right h']
    have hmul : (5 * im).toNat = 5 * im.toNat := by
      rw [UInt64.toNat_mul, h5, Nat.mod_eq_of_lt (by have := equity.toNat_lt; omega)]
    have hle : 5 * im ≤ equity := UInt64.le_iff_toNat_le.mpr (by rw [hmul]; omega)
    have hsub : (equity - 5 * im).toNat = equity.toNat - 5 * im.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ hle, hmul]
    rw [UInt64.min_def]
    by_cases hm : capital ≤ equity - 5 * im
    · have hm' := UInt64.le_iff_toNat_le.mp hm
      rw [ite_eq_left hm]; rw [hsub] at hm'; omega
    · have hm' : ¬ capital.toNat ≤ equity.toNat - 5 * im.toNat :=
        fun x => hm (UInt64.le_iff_toNat_le.mpr (by rw [hsub]; exact x))
      rw [ite_eq_right hm, hsub]; omega

/-! ### 2. lotPayment exact telescoping conservation -/

theorem lotPayment_telescoping (start shares next quote total : Nat) :
    (quote * (start + shares) / total - quote * start / total) +
    (quote * (start + shares + next) / total - quote * (start + shares) / total) =
    quote * (start + shares + next) / total - quote * start / total := by
  have h1 : quote * start / total ≤ quote * (start + shares) / total :=
    Nat.div_le_div_right (Nat.mul_le_mul_left quote (Nat.le_add_right start shares))
  have h2 : quote * (start + shares) / total ≤ quote * (start + shares + next) / total :=
    Nat.div_le_div_right (Nat.mul_le_mul_left quote (Nat.le_add_right (start + shares) next))
  omega

/-! ### 3. Forward-priced Deposit cost bound -/

theorem deposit_cost_le_amount (amount total E : Nat) (hT : 0 < total) :
    let minted := amount * total / E
    (minted * E + total - 1) / total ≤ amount := by
  intro minted
  have hle : minted * E ≤ amount * total := by
    by_cases hE : E = 0
    · simp [hE]
    · exact Nat.div_mul_le_self (amount * total) E
  have hnum : minted * E + total - 1 ≤ amount * total + (total - 1) := by omega
  calc (minted * E + total - 1) / total
      ≤ (amount * total + (total - 1)) / total := Nat.div_le_div_right hnum
    _ = ((total - 1) + amount * total) / total := by rw [Nat.add_comm]
    _ = (total - 1) / total + amount := Nat.add_mul_div_right _ _ hT
    _ = amount := by rw [Nat.div_eq_of_lt (by omega : total - 1 < total), Nat.zero_add]

/-! ### 4. RefundResetHolder zero-dust conservation -/

theorem resetRefund_bounded (shares remSup remRes : Nat) (hS : shares ≤ remSup) :
    let due := if shares = remSup then remRes else shares * remRes / remSup
    due ≤ remRes ∧ (shares = remSup → remRes - due = 0) := by
  intro due
  by_cases heq : shares = remSup
  · simp [due, heq]
  · have hpos : 0 < remSup := by omega
    have hle : shares * remRes / remSup ≤ remRes := by
      calc shares * remRes / remSup ≤ remSup * remRes / remSup :=
            Nat.div_le_div_right (Nat.mul_le_mul_right remRes hS)
        _ = remRes := Nat.mul_div_cancel_left remRes hpos
    exact ⟨by simp [due, heq]; exact hle, fun h => absurd h heq⟩

/-! ### 5. feeSplit exact conservation -/

theorem feeSplit_conserves (accrued carry : Nat) :
    let tail := (accrued % 5) * 8000 + carry
    let lp := (accrued / 5) * 4 + tail / 10000
    let nextCarry := tail % 10000
    lp * 10000 + nextCarry = accrued * 8000 + carry := by
  intro tail lp nextCarry
  have h5 := Nat.div_add_mod accrued 5
  have ht := Nat.div_add_mod tail 10000
  have hrew : (accrued / 5) * 4 * 10000 = (accrued / 5) * 5 * 8000 := by
    have : 4 * 10000 = 5 * 8000 := by omega
    calc (accrued / 5) * 4 * 10000 = (accrued / 5) * (4 * 10000) := Nat.mul_assoc _ _ _
      _ = (accrued / 5) * (5 * 8000) := by rw [this]
      _ = (accrued / 5) * 5 * 8000 := (Nat.mul_assoc _ _ _).symm
  have hacc : accrued * 8000 = (accrued / 5) * 5 * 8000 + (accrued % 5) * 8000 := by
    have hsplit : accrued = (accrued / 5) * 5 + accrued % 5 := by
      rw [Nat.mul_comm]; exact h5.symm
    calc accrued * 8000 = ((accrued / 5) * 5 + accrued % 5) * 8000 := by rw [← hsplit]
      _ = (accrued / 5) * 5 * 8000 + (accrued % 5) * 8000 := Nat.add_mul _ _ _
  calc lp * 10000 + nextCarry
      = ((accrued / 5) * 4 * 10000 + (tail / 10000) * 10000) + nextCarry := by
          rw [Nat.add_mul]
    _ = (accrued / 5) * 4 * 10000 + ((tail / 10000) * 10000 + tail % 10000) := by
          rw [Nat.add_assoc]
    _ = (accrued / 5) * 4 * 10000 + tail := by
          rw [Nat.mul_comm (tail / 10000) 10000, ht]
    _ = (accrued / 5) * 5 * 8000 + ((accrued % 5) * 8000 + carry) := by
          rw [hrew]
    _ = ((accrued / 5) * 5 * 8000 + (accrued % 5) * 8000) + carry := by
          rw [Nat.add_assoc]
    _ = accrued * 8000 + carry := by rw [← hacc]

theorem feeSplit_carry_lt_bps (accrued carry : Nat) :
    let tail := (accrued % 5) * 8000 + carry
    tail % 10000 < 10000 := by
  exact Nat.mod_lt _ (by omega)

theorem feeSplit_lp_le_accrued (accrued carry : Nat) (hcarry : carry < 10000) :
    let tail := (accrued % 5) * 8000 + carry
    let lp := (accrued / 5) * 4 + tail / 10000
    lp ≤ accrued := by
  intro tail lp
  have hc := feeSplit_conserves accrued carry
  dsimp only [tail, lp] at hc ⊢
  omega

/-! ### 6. rentCeilPure exactness for 1.0, 2.0, 1.5 (parametric-in-k) -/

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

/-! ### 7. Account layouts & PDA tag pairwise distinctness -/

theorem launchLayouts_fit :
    CurveOff.openedAt + 8 = curveSize ∧
    MintStateOff.activeMarket + 1 ≤ mintStateSize ∧
    LpReqOff.lockLot + 8 = lpReqSize ∧
    ResetOff.remainingReserve + 8 = resetSize := by
  decide

theorem pdaTags_nodup :
    ([curveTag, mintStateTag, shareTag, escrowTag, feeTag, releaseTag,
      depEscrowTag, shareEscrowTag, resetEscrowTag, resetRecordTag, lpReqTag,
      marketTag, adapterTag, portfolioTag, matcherTag, rewardTag, lotTag, epochEndTag] : List UInt32).Nodup := by
  decide

#print axioms settleLocked_non_dilutive
#print axioms settleLocked_preserves_reserve
#print axioms availableQuote_spec
#print axioms lotPayment_telescoping
#print axioms deposit_cost_le_amount
#print axioms resetRefund_bounded
#print axioms feeSplit_conserves
#print axioms feeSplit_carry_lt_bps
#print axioms feeSplit_lp_le_accrued
#print axioms rentCeilPure_exact_one_two_half
#print axioms launchLayouts_fit
#print axioms pdaTags_nodup

end PerpUpG0002.LaunchProofs
