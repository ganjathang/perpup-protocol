-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import PerpUpG0004.PriceBound
import PerpUpG0004.PriceCap

/-!
# The state after a look, as the next look reads it
-/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.TypedRecord
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)

namespace PerpUpG0004.PriceWord
open PerpUpG0004.Price PerpUpG0004.PriceStep PerpUpG0004.PriceInit PerpUpG0004.PriceCap

/-- The state word as a look and `Init` put it together. -/
def packed (kind flags dec seeded run : UInt64) : UInt64 :=
  (kind &&& (0xFF : UInt64)) ||| ((flags &&& 0xFF) <<< 8) ||| ((dec &&& 0xFF) <<< 16) ||| (seeded <<< 24) ||| (run <<< 32)

theorem mask_bit (i : Nat) (h : ¬ i < 8) : (255 : UInt64).toBitVec.getLsbD i = false := by
  have is : (255 : UInt64).toBitVec.getLsbD i = Nat.testBit (2 ^ 8 - 1) i := rfl
  rw [is, Nat.testBit_two_pow_sub_one, decide_eq_false h]

theorem unit_bit (i : Nat) (h : ¬ i < 1) : (1 : UInt64).toBitVec.getLsbD i = false := by
  have is : (1 : UInt64).toBitVec.getLsbD i = Nat.testBit (2 ^ 1 - 1) i := rfl
  rw [is, Nat.testBit_two_pow_sub_one, decide_eq_false h]

theorem bit_bit {seeded : UInt64} (bit : seeded = 0 ∨ seeded = 1) (i : Nat) (h : ¬ i < 1) :
    seeded.toBitVec.getLsbD i = false := by
  rcases bit with rfl | rfl
  · exact BitVec.getLsbD_zero
  · exact unit_bit i h

/-- One bit of the packed word, shifted down by `t`. -/
theorem packed_bit (kind flags dec seeded run : UInt64) (t i : Nat) (small : t < 64) :
    (packed kind flags dec seeded run >>> UInt64.ofNat t).toBitVec.getLsbD i =
      (decide (t + i < 64) &&
      ((kind.toBitVec.getLsbD (t + i) && (255 : UInt64).toBitVec.getLsbD (t + i)) ||
        (!decide (t + i < 8) && (flags.toBitVec.getLsbD (t + i - 8) && (255 : UInt64).toBitVec.getLsbD (t + i - 8))) ||
        (!decide (t + i < 16) && (dec.toBitVec.getLsbD (t + i - 16) && (255 : UInt64).toBitVec.getLsbD (t + i - 16))) ||
        (!decide (t + i < 24) && seeded.toBitVec.getLsbD (t + i - 24)) ||
        (!decide (t + i < 32) && run.toBitVec.getLsbD (t + i - 32)))) := by
  unfold packed
  have shift : ((UInt64.ofNat t).toBitVec % 64).toNat = t := by
    change t % 2 ^ 64 % 64 = t
    omega
  have eight : ((8 : UInt64).toBitVec % 64).toNat = 8 := rfl
  have sixteen : ((16 : UInt64).toBitVec % 64).toNat = 16 := rfl
  have two_dozen : ((24 : UInt64).toBitVec % 64).toNat = 24 := rfl
  have half : ((32 : UInt64).toBitVec % 64).toNat = 32 := rfl
  simp only [UInt64.toBitVec_shiftRight, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_and,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', shift, eight, sixteen, two_dozen, half, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h : t + i < 64
  · simp only [h, decide_true, Bool.true_and]
  · simp only [h, decide_false, Bool.false_and, Bool.or_false, BitVec.getLsbD_of_ge _ _ (Nat.not_lt.mp h)]

theorem packed_seeded (kind flags dec seeded run : UInt64) (bit : seeded = 0 ∨ seeded = 1) :
    (packed kind flags dec seeded run >>> 24) &&& 0xFF = seeded := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and, show (24 : UInt64) = UInt64.ofNat 24 from rfl,
    packed_bit kind flags dec seeded run 24 i (by decide)]
  by_cases low : i < 8
  · rw [mask_bit (24 + i) (by omega), mask_bit (24 + i - 8) (by omega), mask_bit (24 + i - 16) (by omega),
      show 24 + i - 24 = i by omega]
    have own : (255 : UInt64).toBitVec.getLsbD i = true := by
      have is : (255 : UInt64).toBitVec.getLsbD i = Nat.testBit (2 ^ 8 - 1) i := rfl
      rw [is, Nat.testBit_two_pow_sub_one, decide_eq_true low]
    simp only [own, decide_eq_true (show 24 + i < 64 by omega), decide_eq_true (show 24 + i < 32 by omega),
      decide_eq_false (show ¬ 24 + i < 24 by omega), Bool.and_false, Bool.false_or, Bool.not_true, Bool.not_false,
      Bool.false_and, Bool.true_and, Bool.or_false, Bool.and_true]
  · rw [mask_bit i low, bit_bit bit i (by omega), Bool.and_false]

theorem packed_run (kind flags dec seeded run : UInt64) (bit : seeded = 0 ∨ seeded = 1)
    (small : run.toNat < 2 ^ 32) : packed kind flags dec seeded run >>> 32 = run := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show (32 : UInt64) = UInt64.ofNat 32 from rfl, packed_bit kind flags dec seeded run 32 i (by decide),
    mask_bit (32 + i) (by omega), mask_bit (32 + i - 8) (by omega), mask_bit (32 + i - 16) (by omega),
    bit_bit bit (32 + i - 24) (by omega), show 32 + i - 32 = i by omega]
  by_cases low : i < 32
  · simp [show 32 + i < 64 by omega]
  · have none : run.toBitVec.getLsbD i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp low)))
    simp [none]

theorem packed_dec (kind flags dec seeded run : UInt64) :
    (packed kind flags dec seeded run >>> 16) &&& 0xFF = dec &&& 0xFF := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [UInt64.toBitVec_and, UInt64.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_and,
    show (16 : UInt64) = UInt64.ofNat 16 from rfl, packed_bit kind flags dec seeded run 16 i (by decide)]
  by_cases low : i < 8
  · rw [mask_bit (16 + i) (by omega), mask_bit (16 + i - 8) (by omega), show 16 + i - 16 = i by omega]
    have own : (255 : UInt64).toBitVec.getLsbD i = true := by
      have is : (255 : UInt64).toBitVec.getLsbD i = Nat.testBit (2 ^ 8 - 1) i := rfl
      rw [is, Nat.testBit_two_pow_sub_one, decide_eq_true low]
    simp only [own, decide_eq_true (show 16 + i < 64 by omega), decide_eq_true (show 16 + i < 24 by omega),
      decide_eq_true (show 16 + i < 32 by omega), decide_eq_false (show ¬ 16 + i < 16 by omega), Bool.and_false,
      Bool.false_or, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.or_false, Bool.and_true]
  · rw [mask_bit i low, Bool.and_false, Bool.and_false]

end PerpUpG0004.PriceWord
