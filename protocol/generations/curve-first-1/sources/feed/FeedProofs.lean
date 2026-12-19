/-
  SPDX-License-Identifier: Apache-2.0
  Lean proofs about the SOURCE DEFINITIONS of PerpUpCurveFirst.Feed (sources/feed/Feed.lean), the definitions the
  lean-svm compiler is given. Level: Lean definitions (pure functions and constants), not SolanaM handler
  semantics and not the compiled ELF; lean-svm compiler correctness is not proved here. What is not proved is
  listed in sources/feed/proofs/README.md.
-/
import PerpUpCurveFirst.Feed

namespace PerpUpCurveFirst.FeedProofs
open PerpUpCurveFirst.Feed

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

/-- The record and market-feed layouts fit their account sizes, and the Launch's fields sit where it reads them
    (Launch.lean `evidencePrice`: 0 magic, 8 mint, 40 venue, 112 price, 136 observation time, 144 signed slot). -/
theorem layouts_fit :
    RecOff.bump + 1 ≤ RECORD_SIZE ∧ RecOff.quoteMint + 32 ≤ RecOff.baseDecimals ∧
    RecOff.mint = 8 ∧ RecOff.venue = 40 ∧ RecOff.price = 112 ∧ RecOff.obsTime = 136 ∧ RecOff.signedSlot = 144 ∧
    Percolator.OracleAdapter.PythOff.postedSlot + 8 ≤ FEED_SIZE ∧ PythExtra.emaConf + 8 ≤ Percolator.OracleAdapter.PythOff.postedSlot ∧
    MsgOff.signedSlot + 8 = MSG_LEN ∧
    Percolator.OracleAdapter.PythOff.postedSlot + 8 ≤ FeedSrc.recordA ∧ FeedSrc.recordA + 32 = FeedSrc.recordB ∧
    FeedSrc.recordB + 32 = FeedSrc.obsTimeA ∧ FeedSrc.obsTimeB + 8 = FEED_SIZE := by
  decide

/-- Witness: the values of the LiteSVM aggregation test (feed_tests.rs) satisfy every premise above. -/
theorem aggregation_witness :
    meanOf 200_000_000 201_000_001 = 200_500_000 ∧ widenedConf 200_000_000 201_000_001 150_000 90_000 = 650_001 := by
  decide

#print axioms aggregation_witness
#print axioms minmax_toNat
#print axioms meanOf_toNat
#print axioms meanOf_between
#print axioms widenedConf_covers
#print axioms recordTag_toNat
#print axioms recordTag_ne_feedTag
#print axioms recordTag_injective
#print axioms ed_header_fields
#print axioms layouts_fit

end PerpUpCurveFirst.FeedProofs
