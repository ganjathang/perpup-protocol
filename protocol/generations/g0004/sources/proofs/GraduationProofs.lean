/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What a successful `Graduate` has checked: the reserved market, the evidence, the quantities it
  derives for the matcher and the exact growth after the deposits. The statements are about the
  program's own steps; what Core, the Adapter and the matcher do is not proved here.
-/
import PerpUpG0004.Steps
import PerpUpG0004.GraduationSpec
import PerpUpG0004.Wrapper.Graduate

set_option autoImplicit false

namespace PerpUpG0004.GraduationProofs

open LeanSVM LeanSVM.Math LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Wrapper

theorem acc_ok {arr i v : UInt64} {s t : SvmState} : acc arr i s = .ok v t ↔ v = s.readU64 (arr + 8 * i) ∧ t = s := load64_ok

theorem mul_ok {a b d q : UInt64} {s t : SvmState} (h : mulDiv64 a b d s = .ok q t) :
    q.toNat = a.toNat * b.toNat / d.toNat ∧ t = s := ((mulDiv64_ok_iff a b d q s t).mp h).2

/-- A comparison of two keys and the requirement that they are equal. -/
theorem equal_ok {p q e : UInt64} {o : Bool} {u : Unit} {s t v : SvmState} (h1 : pubkeyEq p q s = .ok o t)
    (h2 : SolanaM.require o e t = .ok u v) : readPubkey s p = readPubkey s q ∧ v = s := by
  obtain ⟨rfl, rfl⟩ := (pubkeyEq_ok_iff p q o s t).mp h1
  obtain ⟨h, rfl⟩ := require_ok.mp h2
  exact ⟨of_decide_eq_true h, rfl⟩

theorem min_toNat (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
  show (if a ≤ b then a else b).toNat = _
  split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le] at h <;> omega

/-- The program's ceiling is the one of the specification. -/
theorem ceiling_ok {price depth c : UInt64} {s t : SvmState} (h : Policy.marketCeiling price depth s = .ok c t) :
    c.toNat = GraduationSpec.ceiling price.toNat depth.toNat ∧ t = s := by
  unfold Policy.marketCeiling at h
  obtain ⟨r, s1, h1, h_1⟩ := bind_ok.mp h
  obtain ⟨er, rfl⟩ := mul_ok h1
  obtain ⟨n, s2, h2, h_2⟩ := bind_ok.mp h_1
  obtain ⟨en, rfl⟩ := mul_ok h2
  obtain ⟨q, s3, h3, h_3⟩ := bind_ok.mp h_2
  obtain ⟨eq, rfl⟩ := mul_ok h3
  obtain ⟨ec, rfl⟩ := pure_ok.mp h_3
  refine ⟨?_, rfl⟩
  rw [ec, min_toNat, eq, min_toNat, en, er]
  rfl

/-! ### The reserved market -/

/-- The account at `m` is a market of the program at `core`, active, never priced and created before the slot
    in the clock block, for this DEX and paying its reward to the address in the program's block. -/
structure Reserved (v : SvmState) (ctx arr clock : UInt64) : Prop where
  size : v.readU64 (v.readU64 (arr + 8 * 12) + 80) = marketSize
  magic : v.readU32 (v.readU64 (arr + 8 * 12) + 88) = marketMagic
  active : v.readU8 (v.readU64 (arr + 8 * 12) + 88 + Mkt.status) = 0
  unpriced : v.readU64 (v.readU64 (arr + 8 * 12) + 88 + Mkt.markPrice) = 0
  earlier : v.readU64 (v.readU64 (arr + 8 * 12) + 88 + Mkt.lastOracleSlot) < v.readU64 clock
  core : readPubkey v (v.readU64 (arr + 8 * 12) + 40) = readPubkey v (v.readU64 (arr + 8 * 4) + 8)
  dex : readPubkey v (v.readU64 (arr + 8 * 12) + 88 + Mkt.dex) = readPubkey v (v.readU64 (arr + 8 * 10) + 8)
  reward : readPubkey v (v.readU64 (arr + 8 * 12) + 88 + Mkt.rewardRecipient) = readPubkey v (ctx + Ctx.reward)

/-! ### The evidence -/

/-- What `readEvidence` accepts and leaves in `values`. -/
structure Evidence (v w : SvmState) (arr values clock : UInt64) : Prop where
  price : w.readU64 values = v.readU64 (v.readU64 (arr + 8 * 18) + 88 + Price.price)
  floor : Policy.PRICE_MIN ≤ w.readU64 values
  top : w.readU64 values ≤ Policy.PRICE_MAX
  signed : v.readU64 (v.readU64 (arr + 8 * 18) + 88 + Price.signedSlot) ≤ v.readU64 clock
  recent : v.readU64 clock - v.readU64 (v.readU64 (arr + 8 * 18) + 88 + Price.signedSlot) ≤ Policy.EVIDENCE_MAX_AGE_SLOTS
  depth : w.readU64 (values + Val.depth) = v.readU64 (v.readU64 (arr + 8 * 18) + 88 + Price.depthA) +
    v.readU64 (v.readU64 (arr + 8 * 18) + 88 + Price.depthB)
  whole : v.readU64 (v.readU64 (arr + 8 * 18) + 88 + Price.depthA) ≤ w.readU64 (values + Val.depth)

theorem keyIs_same {p a b c d : UInt64} {o : Bool} {s t : SvmState} (h : keyIs p a b c d s = .ok o t) : t = s := by
  unfold keyIs at h
  obtain ⟨_, s1, h1, h_1⟩ := bind_ok.mp h
  obtain ⟨_, rfl⟩ := load64_ok.mp h1
  obtain ⟨_, s2, h2, h_2⟩ := bind_ok.mp h_1
  obtain ⟨_, rfl⟩ := load64_ok.mp h2
  obtain ⟨_, s3, h3, h_3⟩ := bind_ok.mp h_2
  obtain ⟨_, rfl⟩ := load64_ok.mp h3
  obtain ⟨_, s4, h4, h_4⟩ := bind_ok.mp h_3
  obtain ⟨_, rfl⟩ := load64_ok.mp h4
  exact (pure_ok.mp h_4).2

theorem evidence_checked {arr c clock values : UInt64} {u : Unit} {s t : SvmState} (h : readEvidence arr c clock values s = .ok u t)
    (room : values.toNat + 56 < 2 ^ 64) : Evidence s t arr values clock := by
  unfold readEvidence at h
  obtain ⟨a, s1, h1, h_1⟩ := bind_ok.mp h
  obtain ⟨ea, rfl⟩ := acc_ok.mp h1
  obtain ⟨o, s2, h2, h_2⟩ := bind_ok.mp h_1
  have e2 := keyIs_same h2
  subst s2
  obtain ⟨_, s3, h3, h_3⟩ := bind_ok.mp h_2
  obtain ⟨_, rfl⟩ := require_ok.mp h3
  obtain ⟨len, s4, h4, h_4⟩ := bind_ok.mp h_3
  obtain ⟨_, rfl⟩ := len_ok.mp h4
  obtain ⟨_, s5, h5, h_5⟩ := bind_ok.mp h_4
  obtain ⟨_, rfl⟩ := require_ok.mp h5
  obtain ⟨magic, s6, h6, h_6⟩ := bind_ok.mp h_5
  obtain ⟨_, rfl⟩ := load64_ok.mp h6
  obtain ⟨_, s7, h7, h_7⟩ := bind_ok.mp h_6
  obtain ⟨_, rfl⟩ := require_ok.mp h7
  obtain ⟨same, s8, h8, h_8⟩ := bind_ok.mp h_7
  obtain ⟨_, s9, h9, h_9⟩ := bind_ok.mp h_8
  obtain ⟨_, rfl⟩ := equal_ok h8 h9
  obtain ⟨price, s10, h10, h_10⟩ := bind_ok.mp h_9
  obtain ⟨ep, rfl⟩ := load64_ok.mp h10
  obtain ⟨_, s11, h11, h_11⟩ := bind_ok.mp h_10
  obtain ⟨bounds, rfl⟩ := require_ok.mp h11
  obtain ⟨slot, s12, h12, h_12⟩ := bind_ok.mp h_11
  obtain ⟨es, rfl⟩ := load64_ok.mp h12
  obtain ⟨signed, s13, h13, h_13⟩ := bind_ok.mp h_12
  obtain ⟨eg, rfl⟩ := load64_ok.mp h13
  obtain ⟨_, s14, h14, h_14⟩ := bind_ok.mp h_13
  obtain ⟨before, rfl⟩ := require_ok.mp h14
  obtain ⟨_, s15, h15, h_15⟩ := bind_ok.mp h_14
  obtain ⟨age, rfl⟩ := require_ok.mp h15
  obtain ⟨depthA, s16, h16, h_16⟩ := bind_ok.mp h_15
  obtain ⟨eda, rfl⟩ := load64_ok.mp h16
  obtain ⟨depthB, s17, h17, h_17⟩ := bind_ok.mp h_16
  obtain ⟨edb, rfl⟩ := load64_ok.mp h17
  obtain ⟨_, s18, h18, h_18⟩ := bind_ok.mp h_17
  obtain ⟨whole, rfl⟩ := require_ok.mp h18
  obtain ⟨_, s19, h19, h_19⟩ := bind_ok.mp h_18
  have e19 := store64_ok.mp h19
  have e20 := store64_ok.mp h_19
  subst s19 t
  have zero : values + 0 = values := UInt64.add_zero values
  have at8 : (values + Val.depth).toNat = values.toNat + 8 := plus (by show values.toNat + 8 < _; omega)
  have readPrice : ((s18.writeU64 (values + Val.price) price).writeU64 (values + Val.depth) (depthA + depthB)).readU64 values = price := by
    simp only [Val.price, zero]
    rw [(wrote64 _ (by omega)).r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
  simp only [AccountView.dataPtr] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [readPrice, ep, ea]
  · rw [readPrice]; exact bounds.1
  · rw [readPrice]; exact bounds.2
  · rw [show s18.readU64 (s18.readU64 (arr + 8 * 18) + 88 + Price.signedSlot) = signed by rw [eg, ea],
      show s18.readU64 clock = slot by rw [es, UInt64.add_zero]]
    exact of_decide_eq_true before
  · rw [show s18.readU64 (s18.readU64 (arr + 8 * 18) + 88 + Price.signedSlot) = signed by rw [eg, ea],
      show s18.readU64 clock = slot by rw [es, UInt64.add_zero]]
    exact of_decide_eq_true age
  · rw [ea] at eda edb
    rw [SvmState.readU64_writeU64_same, eda, edb]
  · rw [ea] at eda
    rw [SvmState.readU64_writeU64_same, show s18.readU64 (s18.readU64 (arr + 8 * 18) + 88 + Price.depthA) = depthA from eda.symm]
    exact of_decide_eq_true whole

/-- What `checkReservation` accepts. -/
theorem reservation_checked {ctx arr clock : UInt64} {u : Unit} {s t : SvmState} (h : checkReservation ctx arr clock s = .ok u t) :
    Reserved s ctx arr clock ∧ t = s := by
  unfold checkReservation keyAt at h
  simp only [bind_assoc, pure_bind] at h
  obtain ⟨m, s1, h1, h_1⟩ := bind_ok.mp h
  obtain ⟨em, rfl⟩ := acc_ok.mp h1
  obtain ⟨k4, s2, h2, h_2⟩ := bind_ok.mp h_1
  obtain ⟨e4, rfl⟩ := acc_ok.mp h2
  obtain ⟨own, s3, h3, h_3⟩ := bind_ok.mp h_2
  obtain ⟨_, s4, h4, h_4⟩ := bind_ok.mp h_3
  obtain ⟨core, rfl⟩ := equal_ok h3 h4
  obtain ⟨len, s5, h5, h_5⟩ := bind_ok.mp h_4
  obtain ⟨el, rfl⟩ := len_ok.mp h5
  obtain ⟨_, s6, h6, h_6⟩ := bind_ok.mp h_5
  obtain ⟨q1, rfl⟩ := require_ok.mp h6
  obtain ⟨magic, s7, h7, h_7⟩ := bind_ok.mp h_6
  obtain ⟨emg, rfl⟩ := load32_ok.mp h7
  obtain ⟨_, s8, h8, h_8⟩ := bind_ok.mp h_7
  obtain ⟨q2, rfl⟩ := require_ok.mp h8
  obtain ⟨status, s9, h9, h_9⟩ := bind_ok.mp h_8
  obtain ⟨est, rfl⟩ := load8_ok.mp h9
  obtain ⟨_, s10, h10, h_10⟩ := bind_ok.mp h_9
  obtain ⟨q3, rfl⟩ := require_ok.mp h10
  obtain ⟨mark, s11, h11, h_11⟩ := bind_ok.mp h_10
  obtain ⟨emk, rfl⟩ := load64_ok.mp h11
  obtain ⟨_, s12, h12, h_12⟩ := bind_ok.mp h_11
  obtain ⟨q4, rfl⟩ := require_ok.mp h12
  obtain ⟨last, s13, h13, h_13⟩ := bind_ok.mp h_12
  obtain ⟨elast, rfl⟩ := load64_ok.mp h13
  obtain ⟨slot, s14, h14, h_14⟩ := bind_ok.mp h_13
  obtain ⟨eslot, rfl⟩ := load64_ok.mp h14
  obtain ⟨_, s15, h15, h_15⟩ := bind_ok.mp h_14
  obtain ⟨q5, rfl⟩ := require_ok.mp h15
  obtain ⟨k10, s16, h16, h_16⟩ := bind_ok.mp h_15
  obtain ⟨e10, rfl⟩ := acc_ok.mp h16
  obtain ⟨sameDex, s17, h17, h_17⟩ := bind_ok.mp h_16
  obtain ⟨_, s18, h18, h_18⟩ := bind_ok.mp h_17
  obtain ⟨dex, rfl⟩ := equal_ok h17 h18
  obtain ⟨sameReward, s19, h19, h_19⟩ := bind_ok.mp h_18
  obtain ⟨reward, rfl⟩ := equal_ok h19 h_19
  have zero : ∀ x : UInt64, x + 0 = x := UInt64.add_zero
  simp only [AccountView.dataPtr, AccountView.keyPtr, AccountView.ownerPtr, zero] at *
  rw [em] at el emg est emk elast core dex reward
  rw [e4] at core
  rw [e10] at dex
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, core, dex, reward⟩, trivial⟩
  · rw [show t.readU64 (t.readU64 (arr + 8 * 12) + 80) = len from el.symm]; exact eq_of_beq q1
  · rw [show t.readU32 (t.readU64 (arr + 8 * 12) + 88) = magic from emg.symm]; exact eq_of_beq q2
  · rw [show t.readU8 (t.readU64 (arr + 8 * 12) + 88 + Mkt.status) = status from est.symm]; exact eq_of_beq q3
  · rw [show t.readU64 (t.readU64 (arr + 8 * 12) + 88 + Mkt.markPrice) = mark from emk.symm]; exact eq_of_beq q4
  · rw [show t.readU64 (t.readU64 (arr + 8 * 12) + 88 + Mkt.lastOracleSlot) = last from elast.symm, ← eslot]
    exact of_decide_eq_true q5

/-! ### The quantities -/

/-- After `deriveCapacity`: the reserved ceiling `r` is at most the current one and at least half of it, and the
    three words for the matcher are those of the specification, with a positive base capacity. -/
structure Derived (v w : SvmState) (arr c values : UInt64) : Prop where
  atMost : (v.readU64 (v.readU64 (arr + 8 * 12) + 88 + Mkt.maxOi)).toNat ≤
    GraduationSpec.ceiling (v.readU64 values).toNat (v.readU64 (values + Val.depth)).toNat
  atLeast : GraduationSpec.ceiling (v.readU64 values).toNat (v.readU64 (values + Val.depth)).toNat / 2 ≤
    (v.readU64 (v.readU64 (arr + 8 * 12) + 88 + Mkt.maxOi)).toNat
  risk : (w.readU64 (values + Val.risk)).toNat = GraduationSpec.risk (v.readU64 (values + Val.depth)).toNat
  base : (w.readU64 (values + Val.base)).toNat =
    GraduationSpec.base (v.readU64 values).toNat (v.readU64 (values + Val.depth)).toNat (v.readU64 (c + Crv.reserve)).toNat
  maxOi : (w.readU64 (values + Val.maxOi)).toNat =
    GraduationSpec.maxOi (v.readU64 values).toNat (v.readU64 (values + Val.depth)).toNat (v.readU64 (c + Crv.reserve)).toNat
  positive : (w.readU64 (values + Val.base)).toNat ≠ 0

/-- What `deriveCapacity` accepts. The price is within the policy's bounds, which `readEvidence` shows. -/
theorem derived {arr c values : UInt64} {u : Unit} {s t : SvmState} (h : deriveCapacity arr c values s = .ok u t)
    (bounded : s.readU64 values ≤ Policy.PRICE_MAX) (room : values.toNat + 56 < 2 ^ 64) :
    Derived s t arr c values := by
  unfold deriveCapacity dataAt at h
  simp only [bind_assoc, pure_bind] at h
  obtain ⟨price, s1, h1, h_1⟩ := bind_ok.mp h
  obtain ⟨ep, rfl⟩ := load64_ok.mp h1
  obtain ⟨depth, s2, h2, h_2⟩ := bind_ok.mp h_1
  obtain ⟨ed, rfl⟩ := load64_ok.mp h2
  obtain ⟨cap, s3, h3, h_3⟩ := bind_ok.mp h_2
  obtain ⟨ec, rfl⟩ := ceiling_ok h3
  obtain ⟨m, s4, h4, h_4⟩ := bind_ok.mp h_3
  obtain ⟨em, rfl⟩ := acc_ok.mp h4
  obtain ⟨reserved, s5, h5, h_5⟩ := bind_ok.mp h_4
  obtain ⟨er, rfl⟩ := load64_ok.mp h5
  obtain ⟨_, s6, h6, h_6⟩ := bind_ok.mp h_5
  obtain ⟨upper, rfl⟩ := require_ok.mp h6
  obtain ⟨_, s7, h7, h_7⟩ := bind_ok.mp h_6
  obtain ⟨lower, rfl⟩ := require_ok.mp h7
  obtain ⟨r, s8, h8, h_8⟩ := bind_ok.mp h_7
  obtain ⟨erisk, rfl⟩ := mul_ok h8
  obtain ⟨money, s9, h9, h_9⟩ := bind_ok.mp h_8
  obtain ⟨emoney, rfl⟩ := load64_ok.mp h9
  obtain ⟨q, s10, h10, h_10⟩ := bind_ok.mp h_9
  obtain ⟨eq, rfl⟩ := mul_ok h10
  obtain ⟨_, s11, h11, h_11⟩ := bind_ok.mp h_10
  obtain ⟨some, rfl⟩ := require_ok.mp h11
  obtain ⟨_, s12, h12, h_12⟩ := bind_ok.mp h_11
  have e12 := store64_ok.mp h12
  obtain ⟨_, s13, h13, h_13⟩ := bind_ok.mp h_12
  have e13 := store64_ok.mp h13
  have e14 := store64_ok.mp h_13
  subst s12 s13 t
  have zero : values + 0 = values := UInt64.add_zero values
  simp only [Val.price, zero] at ep
  have ep' : price = s11.readU64 values := ep
  have priceSmall : price.toNat ≤ 999999999 := by
    rw [ep']; exact UInt64.le_iff_toNat_le.mp bounded
  have capNat : cap.toNat ≤ 10000000000000 := by rw [ec]; exact Nat.min_le_left _ _
  have rv : r.toNat = GraduationSpec.risk depth.toNat := by rw [erisk]; rfl
  have denom : (Matcher.Policy.INVENTORY_DEN * price).toNat = 15 * price.toNat := by
    rw [UInt64.toNat_mul]; show 15 * price.toNat % 2 ^ 64 = _; omega
  have baseNat : (min Policy.OI_QUANTITY_MAX q).toNat = GraduationSpec.base price.toNat depth.toNat money.toNat := by
    rw [min_toNat, eq, min_toNat, denom, rv]; rfl
  have baseSmall : (min Policy.OI_QUANTITY_MAX q).toNat ≤ 10000000000000 := by rw [baseNat]; exact Nat.min_le_left _ _
  have twice : (min Policy.OI_QUANTITY_MAX q * Matcher.Policy.MAX_OI_CAPACITIES).toNat =
      (min Policy.OI_QUANTITY_MAX q).toNat * 2 := by
    rw [UInt64.toNat_mul]; show (min Policy.OI_QUANTITY_MAX q).toNat * 2 % 2 ^ 64 = _; omega
  have maxNat : (min Policy.OI_QUANTITY_MAX (min Policy.OI_QUANTITY_MAX q * Matcher.Policy.MAX_OI_CAPACITIES)).toNat =
      GraduationSpec.maxOi price.toNat depth.toNat money.toNat := by
    rw [min_toNat, twice, baseNat]; rfl
  have at16 : (values + Val.risk).toNat = values.toNat + 16 := plus (by show values.toNat + 16 < _; omega)
  have at24 : (values + Val.base).toNat = values.toNat + 24 := plus (by show values.toNat + 24 < _; omega)
  have at32 : (values + Val.maxOi).toNat = values.toNat + 32 := plus (by show values.toNat + 32 < _; omega)
  have readRisk : (((s11.writeU64 (values + Val.risk) r).writeU64 (values + Val.base) (min Policy.OI_QUANTITY_MAX q)).writeU64
      (values + Val.maxOi) (min Policy.OI_QUANTITY_MAX (min Policy.OI_QUANTITY_MAX q * Matcher.Policy.MAX_OI_CAPACITIES))).readU64
      (values + Val.risk) = r := by
    rw [(wrote64 _ (by omega)).r64 (by omega) (by omega), (wrote64 _ (by omega)).r64 (by omega) (by omega),
      SvmState.readU64_writeU64_same]
  have readBase : (((s11.writeU64 (values + Val.risk) r).writeU64 (values + Val.base) (min Policy.OI_QUANTITY_MAX q)).writeU64
      (values + Val.maxOi) (min Policy.OI_QUANTITY_MAX (min Policy.OI_QUANTITY_MAX q * Matcher.Policy.MAX_OI_CAPACITIES))).readU64
      (values + Val.base) = min Policy.OI_QUANTITY_MAX q := by
    rw [(wrote64 _ (by omega)).r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
  have dv : depth = s11.readU64 (values + Val.depth) := ed
  have mv : money = s11.readU64 (c + Crv.reserve) := emoney
  have rs : reserved = s11.readU64 (s11.readU64 (arr + 8 * 12) + 88 + Mkt.maxOi) := by
    rw [em] at er; exact er
  have up : reserved.toNat ≤ cap.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true upper)
  have low : cap.toNat / 2 ≤ reserved.toNat := by
    have l := UInt64.le_iff_toNat_le.mp (of_decide_eq_true lower)
    have half : (cap * Policy.RESERVATION_MIN_NUM / Policy.RESERVATION_MIN_DEN).toNat = cap.toNat / 2 := by
      rw [UInt64.toNat_div, UInt64.toNat_mul]; show cap.toNat * 1 % 2 ^ 64 / 2 = _; omega
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← rs, ← ep', ← dv, ← ec]; exact up
  · rw [← rs, ← ep', ← dv, ← ec]; exact low
  · rw [readRisk, rv, dv]
  · rw [readBase, baseNat, ep', dv, mv]
  · rw [SvmState.readU64_writeU64_same, maxNat, ep', dv, mv]
  · rw [readBase]
    intro z
    have : min Policy.OI_QUANTITY_MAX q = 0 := UInt64.toNat_inj.mp z
    simp [this] at some

/-! ### After the deposits -/

/-- What `checkDeposited` accepts. `values` holds what the market's buffer and the vault were before anything moved. -/
structure Deposited (v : SvmState) (ctx arr values : UInt64) : Prop where
  reserveEmpty : v.readU64 (v.readU64 (arr + 8 * 8) + 88 + tokenAmount) = 0
  bufferEmpty : v.readU64 (v.readU64 (arr + 8 * 19) + 88 + tokenAmount) = 0
  /-- The capital of the portfolio is the curve's reserve. -/
  capital : v.readU64 (v.readU64 (arr + 8 * 15) + 88 + Pfl.capital) = v.readU64 (v.readU64 (ctx + Ctx.curve) + Crv.reserve)
  owner : readPubkey v (v.readU64 (arr + 8 * 15) + 88 + Pfl.owner) = readPubkey v (v.readU64 (arr + 8 * 1) + 8)
  matcher : readPubkey v (v.readU64 (arr + 8 * 15) + 88 + Pfl.matcher) = readPubkey v (v.readU64 (arr + 8 * 16) + 8)
  /-- The market's buffer grew by the paid buffer, whatever was in it before. -/
  buffer : v.readU64 (v.readU64 (arr + 8 * 12) + 88 + Mkt.buffer) - v.readU64 (values + Val.buffer) =
    v.readU64 (v.readU64 (ctx + Ctx.curve) + Crv.bufferPaid)
  /-- The vault grew by the reserve and the buffer, whatever was in it before. -/
  vault : v.readU64 (v.readU64 (arr + 8 * 11) + 88 + tokenAmount) - v.readU64 (values + Val.vault) =
    v.readU64 (v.readU64 (ctx + Ctx.curve) + Crv.reserve) + v.readU64 (v.readU64 (ctx + Ctx.curve) + Crv.bufferPaid)
  /-- The market's mark is the evidence price. -/
  price : v.readU64 (v.readU64 (arr + 8 * 12) + 88 + Mkt.markPrice) = v.readU64 values

theorem deposited {ctx arr values : UInt64} {u : Unit} {s t : SvmState} (h : checkDeposited ctx arr values s = .ok u t) :
    Deposited s ctx arr values ∧ t = s := by
  unfold checkDeposited dataAt keyAt balance at h
  simp only [bind_assoc, pure_bind] at h
  obtain ⟨c, s1, h1, h_1⟩ := bind_ok.mp h
  obtain ⟨ec, rfl⟩ := load64_ok.mp h1
  obtain ⟨m, s2, h2, h_2⟩ := bind_ok.mp h_1
  obtain ⟨em, rfl⟩ := acc_ok.mp h2
  obtain ⟨p, s3, h3, h_3⟩ := bind_ok.mp h_2
  obtain ⟨ep, rfl⟩ := acc_ok.mp h3
  obtain ⟨reserve, s4, h4, h_4⟩ := bind_ok.mp h_3
  obtain ⟨eres, rfl⟩ := load64_ok.mp h4
  obtain ⟨buffer, s5, h5, h_5⟩ := bind_ok.mp h_4
  obtain ⟨ebuf, rfl⟩ := load64_ok.mp h5
  obtain ⟨a8, s6, h6, h_6⟩ := bind_ok.mp h_5
  obtain ⟨e8, rfl⟩ := acc_ok.mp h6
  obtain ⟨b8, s7, h7, h_7⟩ := bind_ok.mp h_6
  obtain ⟨eb8, rfl⟩ := load64_ok.mp h7
  obtain ⟨_, s8, h8, h_8⟩ := bind_ok.mp h_7
  obtain ⟨q1, rfl⟩ := require_ok.mp h8
  obtain ⟨a19, s9, h9, h_9⟩ := bind_ok.mp h_8
  obtain ⟨e19, rfl⟩ := acc_ok.mp h9
  obtain ⟨b19, s10, h10, h_10⟩ := bind_ok.mp h_9
  obtain ⟨eb19, rfl⟩ := load64_ok.mp h10
  obtain ⟨_, s11, h11, h_11⟩ := bind_ok.mp h_10
  obtain ⟨q2, rfl⟩ := require_ok.mp h11
  obtain ⟨cap, s12, h12, h_12⟩ := bind_ok.mp h_11
  obtain ⟨ecap, rfl⟩ := load64_ok.mp h12
  obtain ⟨_, s13, h13, h_13⟩ := bind_ok.mp h_12
  obtain ⟨q3, rfl⟩ := require_ok.mp h13
  obtain ⟨a1, s14, h14, h_14⟩ := bind_ok.mp h_13
  obtain ⟨e1, rfl⟩ := acc_ok.mp h14
  obtain ⟨own, s15, h15, h_15⟩ := bind_ok.mp h_14
  obtain ⟨_, s16, h16, h_16⟩ := bind_ok.mp h_15
  obtain ⟨q4, rfl⟩ := equal_ok h15 h16
  obtain ⟨a16, s17, h17, h_17⟩ := bind_ok.mp h_16
  obtain ⟨e16, rfl⟩ := acc_ok.mp h17
  obtain ⟨mat, s18, h18, h_18⟩ := bind_ok.mp h_17
  obtain ⟨_, s19, h19, h_19⟩ := bind_ok.mp h_18
  obtain ⟨q5, rfl⟩ := equal_ok h18 h19
  obtain ⟨mb, s20, h20, h_20⟩ := bind_ok.mp h_19
  obtain ⟨emb, rfl⟩ := load64_ok.mp h20
  obtain ⟨before, s21, h21, h_21⟩ := bind_ok.mp h_20
  obtain ⟨ebefore, rfl⟩ := load64_ok.mp h21
  obtain ⟨_, s22, h22, h_22⟩ := bind_ok.mp h_21
  obtain ⟨q6, rfl⟩ := require_ok.mp h22
  obtain ⟨a11, s23, h23, h_23⟩ := bind_ok.mp h_22
  obtain ⟨e11, rfl⟩ := acc_ok.mp h23
  obtain ⟨vb, s24, h24, h_24⟩ := bind_ok.mp h_23
  obtain ⟨evb, rfl⟩ := load64_ok.mp h24
  obtain ⟨vbefore, s25, h25, h_25⟩ := bind_ok.mp h_24
  obtain ⟨evbefore, rfl⟩ := load64_ok.mp h25
  obtain ⟨_, s26, h26, h_26⟩ := bind_ok.mp h_25
  obtain ⟨q7, rfl⟩ := require_ok.mp h26
  obtain ⟨mark, s27, h27, h_27⟩ := bind_ok.mp h_26
  obtain ⟨emark, rfl⟩ := load64_ok.mp h27
  obtain ⟨price, s28, h28, h_28⟩ := bind_ok.mp h_27
  obtain ⟨eprice, rfl⟩ := load64_ok.mp h28
  obtain ⟨q8, rfl⟩ := require_ok.mp h_28
  have zero : values + 0 = values := UInt64.add_zero values
  simp only [AccountView.dataPtr, AccountView.keyPtr] at *
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, trivial⟩
  · rw [← e8, ← eb8]; exact eq_of_beq q1
  · rw [← e19, ← eb19]; exact eq_of_beq q2
  · rw [← ep, ← ecap, ← ec, ← eres]; exact eq_of_beq q3
  · rw [← ep, ← e1]; exact q4
  · rw [← ep, ← e16]; exact q5
  · rw [← em, ← emb, ← ebefore, ← ec, ← ebuf]; exact eq_of_beq q6
  · rw [← e11, ← evb, ← evbefore, ← ec, ← eres, ← ebuf]; exact eq_of_beq q7
  · rw [← em, ← emark]
    have last := eq_of_beq q8
    rw [eprice] at last
    simpa only [Val.price, zero] using last

/-! ### A successful run -/

/-- Every successful `graduate` passed, in this order, the check of the reservation, the check of the evidence, the
    derivation of the quantities, the steps that move money and the check of their result. -/
theorem graduate_runs {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : graduate arr data program s = .ok u t) :
    ∃ (ctx values clock c : UInt64) (s1 s2 s3 s4 s5 s6 s7 s8 : SvmState),
      checkReservation ctx arr clock s1 = .ok () s2 ∧ readEvidence arr c clock values s2 = .ok () s3 ∧
      deriveCapacity arr c values s3 = .ok () s4 ∧ createAccounts ctx s5 = .ok () s6 ∧ openMarket ctx arr values s6 = .ok () s7 ∧
      checkDeposited ctx arr values s7 = .ok () s8 := by
  unfold graduate at h
  obtain ⟨ctx, _, _, h_1⟩ := bind_ok.mp h
  obtain ⟨values, _, _, h_2⟩ := bind_ok.mp h_1
  obtain ⟨clock, _, _, h_3⟩ := bind_ok.mp h_2
  obtain ⟨_, _, _, h_4⟩ := bind_ok.mp h_3
  obtain ⟨_, _, _, h_5⟩ := bind_ok.mp h_4
  obtain ⟨_, _, _, h_6⟩ := bind_ok.mp h_5
  obtain ⟨_, _, _, h_7⟩ := bind_ok.mp h_6
  obtain ⟨_, _, _, h_8⟩ := bind_ok.mp h_7
  obtain ⟨_, _, _, h_9⟩ := bind_ok.mp h_8
  obtain ⟨c, _, _, h_10⟩ := bind_ok.mp h_9
  obtain ⟨_, _, _, h_11⟩ := bind_ok.mp h_10
  obtain ⟨_, _, _, h_12⟩ := bind_ok.mp h_11
  obtain ⟨_, _, _, h_13⟩ := bind_ok.mp h_12
  obtain ⟨_, s2, reservation, h_14⟩ := bind_ok.mp h_13
  obtain ⟨_, s3, evidence, h_15⟩ := bind_ok.mp h_14
  obtain ⟨_, s4, quantities, h_16⟩ := bind_ok.mp h_15
  obtain ⟨_, s5, _, h_17⟩ := bind_ok.mp h_16
  obtain ⟨_, s6, created, h_18⟩ := bind_ok.mp h_17
  obtain ⟨_, s7, market, h_19⟩ := bind_ok.mp h_18
  obtain ⟨_, s8, checked, _⟩ := bind_ok.mp h_19
  exact ⟨ctx, values, clock, c, _, s2, s3, s4, s5, s6, s7, s8, reservation, evidence, quantities, created, market, checked⟩

/-- The same with what each check means: a successful run used a reserved market of an earlier slot, recent
    evidence inside the price bounds, matcher quantities of the specification and exact growth with the mark at the
    evidence price. `values` is the program's block on its stack. -/
theorem graduate_means {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : graduate arr data program s = .ok u t) :
    ∃ (ctx values clock c : UInt64) (s1 s2 s3 s4 s7 : SvmState), Reserved s1 ctx arr clock ∧ Deposited s7 ctx arr values ∧
      (values.toNat + 56 < 2 ^ 64 → Evidence s2 s3 arr values clock ∧ Derived s3 s4 arr c values) := by
  obtain ⟨ctx, values, clock, c, s1, s2, s3, s4, _, _, s7, _, reservation, evidence, quantities, _, _, checked⟩ := graduate_runs h
  obtain ⟨reserved, e⟩ := reservation_checked reservation
  refine ⟨ctx, values, clock, c, s1, s2, s3, s4, s7, reserved, (deposited checked).1, fun room => ?_⟩
  have found := evidence_checked evidence room
  exact ⟨found, derived quantities found.top room⟩

end PerpUpG0004.GraduationProofs
