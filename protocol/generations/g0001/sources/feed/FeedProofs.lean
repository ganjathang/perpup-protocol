/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Source-definition proofs for Generation 1 FEED. They do not prove handler execution or ELF behavior.
-/
import PerpUpG0001.Feed

namespace PerpUpG0001.FeedProofs
open PerpUpG0001.Feed

/-! ### 1. Aggregation arithmetic (`meanOf`, `widenedConf`, used by `writeFeed`) -/

theorem minmax_toNat (a b : UInt64) :
    (min a b).toNat = min a.toNat b.toNat ∧ (max a b).toNat = max a.toNat b.toNat ∧ min a b ≤ max a b := by
  by_cases h : a ≤ b
  · have h' := UInt64.le_iff_toNat_le.mp h
    simp only [UInt64.min_def, UInt64.max_def, h, ite_true]
    exact ⟨by omega, by omega, trivial⟩
  · have h' : ¬ a.toNat ≤ b.toNat := fun x => h (UInt64.le_iff_toNat_le.mpr x)
    simp only [UInt64.min_def, UInt64.max_def, h, ite_false]
    exact ⟨by omega, by omega, UInt64.le_iff_toNat_le.mpr (by omega)⟩

/-- `meanOf` is exactly the floor of the arithmetic mean, for every pair of `UInt64` prices (no overflow). -/
theorem meanOf_toNat (a b : UInt64) : (meanOf a b).toNat = (a.toNat + b.toNat) / 2 := by
  unfold meanOf
  obtain ⟨h1, h2, h3⟩ := minmax_toNat a b
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  rw [UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ h3, h1, h2]
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

/-- The market price lies between the two venue prices. -/
theorem meanOf_between (a b : UInt64) :
    min a.toNat b.toNat ≤ (meanOf a b).toNat ∧ (meanOf a b).toNat ≤ max a.toNat b.toNat := by
  rw [meanOf_toNat]; omega

/-- With each venue confidence at most its price (Observe checks the stricter `MAX_CONF_BPS` of price) and prices
    at most upstream `MAX_PRICE`, the widened confidence does not overflow and the band
    `[mean - conf, mean + conf]` contains both venue prices. -/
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

/-! ### 2. Address and format constants -/

theorem recordTag_toNat (v : UInt64) (hv : v.toNat < 65536) : (recordTag v).toNat = 0x7665 + v.toNat * 65536 := by
  unfold recordTag
  simp only [UInt32.toNat_add, UInt32.toNat_mul, UInt64.toNat_toUInt32, RECORD_TAG, UInt32.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod]
  omega

/-- Record seed tags never equal the market-feed seed tag for any u16 venue id: a record PDA and a feed PDA of the
    same mint are derived from different first seeds. -/
theorem recordTag_ne_feedTag (v : UInt64) (hv : v.toNat < 65536) : recordTag v ≠ FEED_TAG := by
  intro h
  have := congrArg UInt32.toNat h
  rw [recordTag_toNat v hv] at this
  simp only [FEED_TAG, UInt32.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this
  omega

/-- Distinct u16 venue ids give distinct record seed tags (one record PDA per mint and venue). -/
theorem recordTag_injective (v w : UInt64) (hv : v.toNat < 65536) (hw : w.toNat < 65536)
    (h : recordTag v = recordTag w) : v = w := by
  have := congrArg UInt32.toNat h
  rw [recordTag_toNat v hv, recordTag_toNat w hw] at this
  exact UInt64.toNat_inj.mp (by omega)

/-- The Ed25519 header words are exactly one signature with signature, public key and message offsets 48, 16 and
    112 inside the instruction itself (index 0xFFFF) and a 256-byte message, as solana-ed25519-program lays out
    `Ed25519SignatureOffsets`. -/
theorem ed_header_fields :
    ED_HEADER_0 &&& 0xFF = 1 ∧ (ED_HEADER_0 >>> 8) &&& 0xFF = 0 ∧
    (ED_HEADER_0 >>> 16) &&& 0xFFFF = 48 ∧ (ED_HEADER_0 >>> 32) &&& 0xFFFF = 0xFFFF ∧
    (ED_HEADER_0 >>> 48) &&& 0xFFFF = 16 ∧ ED_HEADER_1 &&& 0xFFFF = 0xFFFF ∧
    (ED_HEADER_1 >>> 16) &&& 0xFFFF = 112 ∧ (ED_HEADER_1 >>> 32) &&& 0xFFFF = MSG_LEN ∧
    (ED_HEADER_1 >>> 48) &&& 0xFFFF = 0xFFFF ∧ ED_DATA_LEN = 112 + MSG_LEN ∧ ED_IX_LEN = 2 + 32 + 2 + ED_DATA_LEN := by
  decide

/-- Two admissible pool depths always fit the 64-bit sum used by Launch. -/
theorem signedDepth_sum_fits (a b : Nat)
    (ha : a ≤ 100_000_000_000_000_000) (hb : b ≤ 100_000_000_000_000_000) :
    a + b < 2 ^ 64 := by omega

theorem feedExtension_fits :
    FeedSrc.recordA + 32 = FeedSrc.recordB ∧ FeedSrc.recordB + 32 = FeedSrc.obsSlot ∧
    FeedSrc.depthA + 8 = FeedSrc.depthB ∧ FeedSrc.depthB + 8 = FeedSrc.lotExp ∧
    FeedSrc.venueB + 4 = FEED_SIZE := by decide

/-- The configured minimum price guarantees nonzero mark steps at 37 and 100 bps. -/
theorem minimumPrice_markSteps (p : Nat)
    (h : PerpUpG0001.FeedConfig.MIN_PRICE.toNat ≤ p) :
    37 ≤ p * 37 / 10_000 ∧ 100 ≤ p * 100 / 10_000 := by
  have floorSize : PerpUpG0001.FeedConfig.MIN_PRICE.toNat = 10_000 := by decide
  rw [floorSize] at h
  omega

theorem recordLayout_fits :
    RecOff.mint + 32 = RecOff.pool ∧ RecOff.pool + 32 = RecOff.peerPool ∧
    RecOff.peerPool + 32 = RecOff.venue ∧ RecOff.signedSlot + 8 = RecOff.signerMask ∧
    RecOff.signerMask + 32 = RECORD_SIZE := by decide

#print axioms minmax_toNat
#print axioms meanOf_toNat
#print axioms meanOf_between
#print axioms widenedConf_covers
#print axioms recordTag_toNat
#print axioms recordTag_ne_feedTag
#print axioms recordTag_injective
#print axioms ed_header_fields
#print axioms signedDepth_sum_fits
#print axioms feedExtension_fits
#print axioms minimumPrice_markSteps
#print axioms recordLayout_fits

end PerpUpG0001.FeedProofs
