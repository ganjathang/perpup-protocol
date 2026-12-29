/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What a successful `Graduate` has checked: the reserved market, the evidence, the quantities it
  derives for the matcher and the exact growth after the deposits. The statements are about the
  program's own steps; what Core, the Adapter and the matcher do is not proved here.
-/
import PerpUpG0003.Steps
import PerpUpG0004.GraduationSpec
import PerpUpG0004.Wrapper.Graduate
import PerpUpG0004.Wrapper.Reserve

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

/-- What the account at position `i` of the list holds in the word at `o` of its data. -/
def held (v : SvmState) (arr i o : UInt64) : UInt64 := v.readU64 (v.readU64 (arr + 8 * i) + 88 + o)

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

local instance (p : UInt64) : Reads (rawLoadU64 p) :=
  ⟨fun s a t h => (load64_ok.mp (show loadU64 p 0 s = .ok a t by simpa [loadU64] using h)).2⟩
instance (p a b c d : UInt64) : Reads (keyIs p a b c d) := by only_reads [keyIs]
instance (e : UInt64) : Reads (Policy.recordDiff e) := by only_reads [Policy.recordDiff]

theorem keyIs_same {p a b c d : UInt64} {o : Bool} {s t : SvmState} (h : keyIs p a b c d s = .ok o t) : t = s := Reads.same _ _ _ h

theorem key_is {p a b c d : UInt64} {r : Bool} {s t : SvmState} (h : keyIs p a b c d s = .ok r t) :
    r = decide (readPubkey s p = ⟨a, b, c, d⟩) ∧ t = s := by
  steps [keyIs] at h
  refine ⟨h.1.trans ?_, h.2⟩
  rw [Bool.eq_iff_iff]; simp [readPubkey, and_assoc]

/-- The price account asked for is the one that the curve record names, by its whole address. -/
theorem source_key {c source : UInt64} {u : Unit} {s t : SvmState} (h : requireSourceKey c source s = .ok u t) :
    readPubkey s (source + 8) = readPubkey s (c + Crv.priceKey) ∧ t = s := by
  unfold requireSourceKey at h
  obtain ⟨_, _, h1, h2⟩ := bind_ok.mp h
  exact equal_ok h1 h2

/-- `sourceRecord` returns the place of the data of an account of the price program for the mint at `mint`. -/
structure Source (v : SvmState) (account mint : UInt64) : Prop where
  program : readPubkey v (account + 40) = ⟨PRICE_PROGRAM_0, PRICE_PROGRAM_1, PRICE_PROGRAM_2, PRICE_PROGRAM_3⟩
  size : v.readU64 (account + 80) = priceSize
  form : ∃ w, Policy.recordDiff (account + 88) v = .ok 0 w
  mint : readPubkey v (account + 88 + Price.feedId) = readPubkey v mint

theorem source_record {account mint e : UInt64} {s t : SvmState} (h : sourceRecord account mint s = .ok e t) :
    e = account + 88 ∧ Source s account mint ∧ t = s := by
  unfold sourceRecord at h
  obtain ⟨own, s1, h1, h_1⟩ := bind_ok.mp h
  obtain rfl := keyIs_same h1
  obtain ⟨_, s2, h2, h_2⟩ := bind_ok.mp h_1
  obtain ⟨owned, rfl⟩ := require_ok.mp h2
  obtain ⟨len, s3, h3, h_3⟩ := bind_ok.mp h_2
  obtain ⟨el, rfl⟩ := len_ok.mp h3
  obtain ⟨_, s4, h4, h_4⟩ := bind_ok.mp h_3
  obtain ⟨sized, rfl⟩ := require_ok.mp h4
  obtain ⟨diff, s5, h5, h_5⟩ := bind_ok.mp h_4
  have same := Reads.same _ _ _ h5
  subst s5
  obtain ⟨_, s6, h6, h_6⟩ := bind_ok.mp h_5
  obtain ⟨none, rfl⟩ := require_ok.mp h6
  obtain ⟨_, s7, h7, h_7⟩ := bind_ok.mp h_6
  obtain ⟨_, s8, h8, h_8⟩ := bind_ok.mp h_7
  obtain ⟨mint, rfl⟩ := equal_ok h7 h8
  obtain ⟨rfl, rfl⟩ := pure_ok.mp h_8
  refine ⟨rfl, ⟨?_, by rw [← el]; exact eq_of_beq sized, ⟨_, by rw [← eq_of_beq none]; exact h5⟩, mint⟩, rfl⟩
  rw [(key_is h1).1] at owned
  exact of_decide_eq_true owned

/-- `D` is ten times what the curve was opened to collect. -/
theorem depth_ok {target depth : UInt64} {s t : SvmState} (h : Policy.openerDepth target s = .ok depth t) :
    depth.toNat = target.toNat * 10 ∧ t = s := by
  unfold Policy.openerDepth at h
  obtain ⟨_, s1, h1, h_1⟩ := bind_ok.mp h
  obtain ⟨fits, rfl⟩ := require_ok.mp h1
  obtain ⟨rfl, rfl⟩ := pure_ok.mp h_1
  have l : target.toNat ≤ 1844674407370955161 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true fits)
  refine ⟨?_, rfl⟩
  rw [UInt64.toNat_mul]; show target.toNat * 10 % 2 ^ 64 = _; omega

/-- What `readEvidence` accepts and leaves in `values`. The price account is the one that the curve record at `c` names. -/
structure Evidence (v w : SvmState) (arr c values clock : UInt64) : Prop where
  named : readPubkey v (v.readU64 (arr + 8 * 18) + 8) = readPubkey v (c + Crv.priceKey)
  source : Source v (v.readU64 (arr + 8 * 18)) (c + Crv.mint)
  settled : v.readU64 (v.readU64 (arr + 8 * 18) + 88 + Price.settled) = 1
  price : w.readU64 values = v.readU64 (v.readU64 (arr + 8 * 18) + 88 + Price.price)
  floor : Policy.PRICE_MIN ≤ w.readU64 values
  top : w.readU64 values ≤ Policy.PRICE_MAX
  signed : v.readU64 (v.readU64 (arr + 8 * 18) + 88 + Price.signedSlot) ≤ v.readU64 clock
  recent : v.readU64 clock - v.readU64 (v.readU64 (arr + 8 * 18) + 88 + Price.signedSlot) ≤ Policy.EVIDENCE_MAX_AGE_SLOTS
  depth : (w.readU64 (values + Val.depth)).toNat = (v.readU64 (c + Crv.target)).toNat * 10

theorem evidence_checked {arr c clock values : UInt64} {u : Unit} {s t : SvmState} (h : readEvidence arr c clock values s = .ok u t)
    (room : values.toNat + 56 < 2 ^ 64) (apart : c.toNat + 688 ≤ 2 ^ 64 ∧ (c.toNat + 688 ≤ values.toNat ∨ values.toNat + 56 ≤ c.toNat)) :
    Evidence s t arr c values clock := by
  unfold readEvidence at h
  obtain ⟨a, s1, h1, h_1⟩ := bind_ok.mp h
  obtain ⟨ea, rfl⟩ := acc_ok.mp h1
  obtain ⟨_, s2, h2, h_2⟩ := bind_ok.mp h_1
  obtain ⟨named, rfl⟩ := source_key h2
  obtain ⟨e, s3, h3, h_3⟩ := bind_ok.mp h_2
  obtain ⟨ee, source, rfl⟩ := source_record h3
  obtain ⟨settled, s4, h4, h_4⟩ := bind_ok.mp h_3
  obtain ⟨est, rfl⟩ := load64_ok.mp h4
  obtain ⟨_, s5, h5, h_9⟩ := bind_ok.mp h_4
  obtain ⟨one, rfl⟩ := require_ok.mp h5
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
  obtain ⟨_, s16, h16, h_16⟩ := bind_ok.mp h_15
  have e16 := store64_ok.mp h16
  obtain ⟨target, s17, h17, h_17⟩ := bind_ok.mp h_16
  obtain ⟨et, rfl⟩ := load64_ok.mp h17
  obtain ⟨depth, s18, h18, h_18⟩ := bind_ok.mp h_17
  obtain ⟨ed, rfl⟩ := depth_ok h18
  have e19 := store64_ok.mp h_18
  subst s18 t
  have zero : values + 0 = values := UInt64.add_zero values
  have at8 : (values + Val.depth).toNat = values.toNat + 8 := plus (by show values.toNat + 8 < _; omega)
  have readPrice : ((s15.writeU64 (values + Val.price) price).writeU64 (values + Val.depth) depth).readU64 values = price := by
    simp only [Val.price, zero]
    rw [(wrote64 _ (by omega)).r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
  have atTarget : (c + Crv.target).toNat = c.toNat + Crv.target.toNat := plus (by have : Crv.target.toNat ≤ 680 := by decide
                                                                                  omega)
  have small : Crv.target.toNat ≤ 680 := by decide
  have et' : target = s15.readU64 (c + Crv.target) := by
    rw [et]; simp only [Val.price, zero]
    exact (wrote64 _ (by omega)).r64 (by omega) (by omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
  subst e a
  refine ⟨named, source, by rw [← est]; exact eq_of_beq one, by rw [readPrice, ep], by rw [readPrice]; exact bounds.1,
    by rw [readPrice]; exact bounds.2, ?_, ?_, ?_⟩
  · rw [← eg, show s15.readU64 clock = slot by rw [es, UInt64.add_zero]]
    exact of_decide_eq_true before
  · rw [← eg, show s15.readU64 clock = slot by rw [es, UInt64.add_zero]]
    exact of_decide_eq_true age
  · rw [SvmState.readU64_writeU64_same, ed, et']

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

/-- What `checkReservedCeiling` accepts: the reserved ceiling is at most the current one and at least half of it rounded up. -/
structure CeilingKept (v : SvmState) (arr values : UInt64) : Prop where
  atMost : (v.readU64 (v.readU64 (arr + 8 * 12) + 88 + Mkt.maxOi)).toNat ≤
    GraduationSpec.ceiling (v.readU64 values).toNat (v.readU64 (values + Val.depth)).toNat
  atLeast : (GraduationSpec.ceiling (v.readU64 values).toNat (v.readU64 (values + Val.depth)).toNat + 1) / 2 ≤
    (v.readU64 (v.readU64 (arr + 8 * 12) + 88 + Mkt.maxOi)).toNat

/-- **The ceiling that goes to the matcher is the one in the market's record:** the check leaves that number, and nothing else, in the
    program's block. -/
theorem ceiling_checked {arr values : UInt64} {u : Unit} {s t : SvmState} (h : checkReservedCeiling arr values s = .ok u t) :
    CeilingKept s arr values ∧ t = s.writeU64 (values + Val.maxOi) (s.readU64 (s.readU64 (arr + 8 * 12) + 88 + Mkt.maxOi)) := by
  unfold checkReservedCeiling dataAt at h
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
  have e8 := store64_ok.mp h_7
  have zero : values + 0 = values := UInt64.add_zero values
  simp only [Val.price, zero] at ep
  have capNat : cap.toNat ≤ 10000000000000 := by rw [ec]; exact Nat.min_le_left _ _
  rw [em] at er
  have up : reserved.toNat ≤ cap.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true upper)
  have low : (cap.toNat + 1) / 2 ≤ reserved.toNat := by
    have l := UInt64.le_iff_toNat_le.mp (of_decide_eq_true lower)
    have half : ((cap * Policy.RESERVATION_MIN_NUM + (Policy.RESERVATION_MIN_DEN - 1)) / Policy.RESERVATION_MIN_DEN).toNat =
        (cap.toNat + 1) / 2 := by
      rw [UInt64.toNat_div, UInt64.toNat_add, UInt64.toNat_mul]; show (cap.toNat * 1 % 2 ^ 64 + 1) % 2 ^ 64 / 2 = _; omega
    omega
  rw [ec, ep, ed] at up low
  rw [er] at up low
  exact ⟨⟨up, low⟩, by rw [e8, er]; rfl⟩

/-- After `deriveCapacity`: the two words for the matcher are those of the specification for the price and the depth in
    `values` and the capital that the curve record says was paid, with a positive base capacity. -/
structure Derived (v w : SvmState) (c values : UInt64) : Prop where
  risk : (w.readU64 (values + Val.risk)).toNat = GraduationSpec.risk (v.readU64 (values + Val.depth)).toNat
  base : (w.readU64 (values + Val.base)).toNat =
    GraduationSpec.base (v.readU64 values).toNat (v.readU64 (values + Val.depth)).toNat (v.readU64 (c + Crv.capitalPaid)).toNat
  positive : (w.readU64 (values + Val.base)).toNat ≠ 0

/-- `deriveCapacity` writes two words of the program's block `values` and nothing else. -/
theorem capacity_ok {c values : UInt64} {u : Unit} {s t : SvmState} (h : deriveCapacity c values s = .ok u t) :
    ∃ risk base, t = (s.writeU64 (values + Val.risk) risk).writeU64 (values + Val.base) base := by
  unfold deriveCapacity at h
  obtain ⟨_, _, h1, h_1⟩ := bind_ok.mp h
  obtain ⟨_, rfl⟩ := load64_ok.mp h1
  obtain ⟨_, _, h2, h_2⟩ := bind_ok.mp h_1
  obtain ⟨_, rfl⟩ := load64_ok.mp h2
  obtain ⟨_, _, h3, h_3⟩ := bind_ok.mp h_2
  obtain ⟨_, rfl⟩ := mul_ok h3
  obtain ⟨_, _, h4, h_4⟩ := bind_ok.mp h_3
  obtain ⟨_, rfl⟩ := load64_ok.mp h4
  obtain ⟨_, _, h5, h_5⟩ := bind_ok.mp h_4
  obtain ⟨_, rfl⟩ := mul_ok h5
  obtain ⟨_, _, h6, h_6⟩ := bind_ok.mp h_5
  obtain ⟨_, rfl⟩ := require_ok.mp h6
  obtain ⟨_, _, h7, h_7⟩ := bind_ok.mp h_6
  obtain rfl := store64_ok.mp h7
  exact ⟨_, _, store64_ok.mp h_7⟩

theorem capacity_writes {c values : UInt64} {u : Unit} {s t : SvmState} (h : deriveCapacity c values s = .ok u t)
    (w : values.toNat + 56 < 2 ^ 64) : Wrote values.toNat 56 s t := by
  obtain ⟨_, _, rfl⟩ := capacity_ok h
  exact (in64 (o := Val.risk) (by decide) w).also (in64 (o := Val.base) (by decide) w)

/-- The ceiling for the matcher stays as `checkReservedCeiling` left it. -/
theorem capacity_keeps_ceiling {c values : UInt64} {u : Unit} {s t : SvmState} (h : deriveCapacity c values s = .ok u t)
    (w : values.toNat + 56 < 2 ^ 64) : t.readU64 (values + Val.maxOi) = s.readU64 (values + Val.maxOi) := by
  obtain ⟨_, _, rfl⟩ := capacity_ok h
  have at16 : (values + Val.risk).toNat = values.toNat + 16 := plus (by show values.toNat + 16 < _; omega)
  have at24 : (values + Val.base).toNat = values.toNat + 24 := plus (by show values.toNat + 24 < _; omega)
  have at32 : (values + Val.maxOi).toNat = values.toNat + 32 := plus (by show values.toNat + 32 < _; omega)
  rw [(wrote64 _ (by omega)).r64 (by omega) (by omega), (wrote64 _ (by omega)).r64 (by omega) (by omega)]

/-- What `deriveCapacity` accepts. The price is within the policy's bounds, which `readEvidence` shows. -/
theorem derived {c values : UInt64} {u : Unit} {s t : SvmState} (h : deriveCapacity c values s = .ok u t)
    (bounded : s.readU64 values ≤ Policy.PRICE_MAX) (room : values.toNat + 56 < 2 ^ 64) :
    Derived s t c values := by
  unfold deriveCapacity at h
  obtain ⟨price, s1, h1, h_1⟩ := bind_ok.mp h
  obtain ⟨ep, rfl⟩ := load64_ok.mp h1
  obtain ⟨depth, s2, h2, h_7⟩ := bind_ok.mp h_1
  obtain ⟨ed, rfl⟩ := load64_ok.mp h2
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
  have e13 := store64_ok.mp h_12
  subst s12 t
  have zero : values + 0 = values := UInt64.add_zero values
  simp only [Val.price, zero] at ep
  have ep' : price = s11.readU64 values := ep
  have priceSmall : price.toNat ≤ 999999999 := by
    rw [ep']; exact UInt64.le_iff_toNat_le.mp bounded
  have rv : r.toNat = GraduationSpec.risk depth.toNat := by rw [erisk]; rfl
  have denom : (Matcher.Policy.INVENTORY_DEN * price).toNat = 15 * price.toNat := by
    rw [UInt64.toNat_mul]; show 15 * price.toNat % 2 ^ 64 = _; omega
  have baseNat : (min Policy.OI_QUANTITY_MAX q).toNat = GraduationSpec.base price.toNat depth.toNat money.toNat := by
    rw [min_toNat, eq, min_toNat, denom, rv]; rfl
  have baseSmall : (min Policy.OI_QUANTITY_MAX q).toNat ≤ 10000000000000 := by rw [baseNat]; exact Nat.min_le_left _ _
  have at16 : (values + Val.risk).toNat = values.toNat + 16 := plus (by show values.toNat + 16 < _; omega)
  have at24 : (values + Val.base).toNat = values.toNat + 24 := plus (by show values.toNat + 24 < _; omega)
  have readRisk : ((s11.writeU64 (values + Val.risk) r).writeU64 (values + Val.base) (min Policy.OI_QUANTITY_MAX q)).readU64
      (values + Val.risk) = r := by
    rw [(wrote64 _ (by omega)).r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
  have dv : depth = s11.readU64 (values + Val.depth) := ed
  have mv : money = s11.readU64 (c + Crv.capitalPaid) := emoney
  refine ⟨?_, ?_, ?_⟩
  · rw [readRisk, rv, dv]
  · rw [SvmState.readU64_writeU64_same, baseNat, ep', dv, mv]
  · rw [SvmState.readU64_writeU64_same]
    intro z
    have : min Policy.OI_QUANTITY_MAX q = 0 := UInt64.toNat_inj.mp z
    simp [this] at some

/-! ### After the deposits -/

/-- What `checkDeposited` accepts. `values` is the program's block for two snapshots, of the market's buffer and of the
    vault. Growth here is a difference of 64-bit words against these two words: it does not say that the balance did not
    wrap, nor where the words in the block come from. -/
structure Deposited (v : SvmState) (ctx arr values : UInt64) : Prop where
  reserveEmpty : v.readU64 (v.readU64 (arr + 8 * 8) + 88 + tokenAmount) = 0
  bufferEmpty : v.readU64 (v.readU64 (arr + 8 * 19) + 88 + tokenAmount) = 0
  /-- The capital of the portfolio is the capital that the curve record says was paid. -/
  capital : v.readU64 (v.readU64 (arr + 8 * 15) + 88 + Pfl.capital) = v.readU64 (v.readU64 (ctx + Ctx.curve) + Crv.capitalPaid)
  owner : readPubkey v (v.readU64 (arr + 8 * 15) + 88 + Pfl.owner) = readPubkey v (v.readU64 (arr + 8 * 1) + 8)
  matcher : readPubkey v (v.readU64 (arr + 8 * 15) + 88 + Pfl.matcher) = readPubkey v (v.readU64 (arr + 8 * 16) + 8)
  /-- The market's buffer less its snapshot word, in 64-bit arithmetic, is the paid buffer. -/
  buffer : v.readU64 (v.readU64 (arr + 8 * 12) + 88 + Mkt.buffer) - v.readU64 (values + Val.buffer) =
    v.readU64 (v.readU64 (ctx + Ctx.curve) + Crv.bufferPaid)
  /-- The vault's balance less its snapshot word is the paid capital and the buffer, all in 64-bit arithmetic. -/
  vault : v.readU64 (v.readU64 (arr + 8 * 11) + 88 + tokenAmount) - v.readU64 (values + Val.vault) =
    v.readU64 (v.readU64 (ctx + Ctx.curve) + Crv.capitalPaid) + v.readU64 (v.readU64 (ctx + Ctx.curve) + Crv.bufferPaid)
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

/-! ### What the handover paid -/

theorem received_checked {arr c : UInt64} {u : Unit} {s t : SvmState} (h : checkReceived arr c s = .ok u t) :
    held s arr 8 tokenAmount = s.readU64 (c + Crv.capitalPaid) ∧ held s arr 19 tokenAmount = s.readU64 (c + Crv.bufferPaid) ∧ t = s := by
  unfold checkReceived balance at h
  obtain ⟨a8, s1, h1, h_1⟩ := bind_ok.mp h
  obtain ⟨e8, rfl⟩ := acc_ok.mp h1
  obtain ⟨b8, s2, h2, h_2⟩ := bind_ok.mp h_1
  obtain ⟨eb8, rfl⟩ := load64_ok.mp h2
  obtain ⟨r, s3, h3, h_3⟩ := bind_ok.mp h_2
  obtain ⟨er, rfl⟩ := load64_ok.mp h3
  obtain ⟨_, s4, h4, h_4⟩ := bind_ok.mp h_3
  obtain ⟨q1, rfl⟩ := require_ok.mp h4
  obtain ⟨a19, s5, h5, h_5⟩ := bind_ok.mp h_4
  obtain ⟨e19, rfl⟩ := acc_ok.mp h5
  obtain ⟨b19, s6, h6, h_6⟩ := bind_ok.mp h_5
  obtain ⟨eb19, rfl⟩ := load64_ok.mp h6
  obtain ⟨p, s7, h7, h_7⟩ := bind_ok.mp h_6
  obtain ⟨ep, rfl⟩ := load64_ok.mp h7
  obtain ⟨q2, rfl⟩ := require_ok.mp h_7
  simp only [AccountView.dataPtr] at *
  refine ⟨?_, ?_, trivial⟩
  · unfold held; rw [← e8, ← eb8, ← er]; exact eq_of_beq q1
  · unfold held; rw [← e19, ← eb19, ← ep]; exact eq_of_beq q2

/-! ### A successful run -/

/-- In every `openMarket` that succeeds the quantities are derived from the curve record right after the check of what the
    handover paid, with nothing in between. -/
theorem market_quantities {ctx arr values : UInt64} {u : Unit} {s t : SvmState} (h : openMarket ctx arr values s = .ok u t) :
    ∃ (c : UInt64) (a b : SvmState), c = s.readU64 (ctx + Ctx.curve) ∧ checkReceived arr c a = .ok () a ∧
      deriveCapacity c values a = .ok () b := by
  unfold openMarket at h
  obtain ⟨c, _, h1, h_1⟩ := bind_ok.mp h
  obtain ⟨ec, rfl⟩ := load64_ok.mp h1
  obtain ⟨_, _, _, h_2⟩ := bind_ok.mp h_1
  obtain ⟨_, _, _, h_3⟩ := bind_ok.mp h_2
  obtain ⟨_, _, _, h_4⟩ := bind_ok.mp h_3
  obtain ⟨_, a, _, h_5⟩ := bind_ok.mp h_4
  obtain ⟨_, a', received, h_6⟩ := bind_ok.mp h_5
  obtain ⟨_, b, quantities, _⟩ := bind_ok.mp h_6
  obtain rfl := (received_checked received).2.2
  exact ⟨c, _, b, ec, received, quantities⟩

/-- Every successful `graduate` passed, in this order, the check of the reservation, the check of the evidence, the check
    of the reserved ceiling, the steps that move money and the check of their result. The quantities are derived within
    `openMarket` (`market_quantities`). -/
theorem graduate_runs {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : graduate arr data program s = .ok u t) :
    ∃ (ctx values clock c : UInt64) (s1 s2 s3 s4 s5 s6 s7 s8 : SvmState),
      checkReservation ctx arr clock s1 = .ok () s2 ∧ readEvidence arr c clock values s2 = .ok () s3 ∧
      checkReservedCeiling arr values s3 = .ok () s4 ∧ createAccounts ctx s5 = .ok () s6 ∧ openMarket ctx arr values s6 = .ok () s7 ∧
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

/-- At the entry of `graduate` the stack has room for the program's two blocks, which gives the bound on `values` that
    the checks' statements need. -/
theorem blocks_fit {s t u : SvmState} {ctx values : UInt64} (first : stackAlloc Ctx.block s = .ok ctx t)
    (second : stackAlloc Val.block t = .ok values u) (room : 120 ≤ s.stackSp.toNat) : values.toNat + 56 < 2 ^ 64 := by
  have n64 : Ctx.block.toNat = 64 := rfl
  have n56 : Val.block.toNat = 56 := rfl
  obtain ⟨a, sp, _⟩ := alloc_ok first (by decide) (by omega)
  obtain ⟨b, _, _⟩ := alloc_ok second (by decide) (by rw [sp]; omega)
  have := s.stackSp.toNat_lt
  rw [sp] at b
  omega

/-- What a successful run has passed and what each check means, with the steps that lead from one state to the next:
    a reserved market of an earlier slot, recent evidence inside the price bounds, a reserved ceiling
    within the policy, then the fundings, the new accounts, the market's opening with the matcher quantities of the
    specification for the paid capital, and `Deposited`: the differences to the
    snapshot words, in 64-bit arithmetic, and the mark at the evidence price. `values` and `ctx` are the program's blocks on its stack. -/
theorem graduate_means {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : graduate arr data program s = .ok u t)
    (room : 120 ≤ s.stackSp.toNat) :
    ∃ (ctx values clock c : UInt64) (s1 s2 s3 s4 s5 s6 s7 s8 : SvmState), values.toNat + 56 < 2 ^ 64 ∧
      checkReservation ctx arr clock s1 = .ok () s1 ∧ Reserved s1 ctx arr clock ∧
      readEvidence arr c clock values s1 = .ok () s2 ∧
      (c.toNat + 688 ≤ 2 ^ 64 ∧ (c.toNat + 688 ≤ values.toNat ∨ values.toNat + 56 ≤ c.toNat) → Evidence s1 s2 arr c values clock) ∧
      checkReservedCeiling arr values s2 = .ok () s3 ∧ CeilingKept s2 arr values ∧
      s3.readU64 (values + Val.maxOi) = held s2 arr 12 Mkt.maxOi ∧
      checkFundings arr data s3 = .ok () s4 ∧ createAccounts ctx s4 = .ok () s5 ∧ openMarket ctx arr values s5 = .ok () s6 ∧
      (∃ (c' : UInt64) (a b : SvmState), checkReceived arr c' a = .ok () a ∧ deriveCapacity c' values a = .ok () b ∧
        (a.readU64 values ≤ Policy.PRICE_MAX → Derived a b c' values)) ∧
      checkDeposited ctx arr values s6 = .ok () s7 ∧ Deposited s6 ctx arr values ∧
      closeReceiver ctx arr s7 = .ok () s8 ∧ writePool ctx arr values clock s8 = .ok () t := by
  unfold graduate at h
  obtain ⟨ctx, a1, first, h_1⟩ := bind_ok.mp h
  obtain ⟨values, a2, second, h_2⟩ := bind_ok.mp h_1
  have fit := blocks_fit first second room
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
  obtain ⟨_, s5, fundings, h_17⟩ := bind_ok.mp h_16
  obtain ⟨_, s6, created, h_18⟩ := bind_ok.mp h_17
  obtain ⟨_, s7, market, h_19⟩ := bind_ok.mp h_18
  obtain ⟨_, s8, checked, h_20⟩ := bind_ok.mp h_19
  obtain ⟨_, s9, closed, written⟩ := bind_ok.mp h_20
  obtain ⟨reserved, e⟩ := reservation_checked reservation
  subst s2
  obtain ⟨kept, e⟩ := ceiling_checked quantities
  have passed : s4.readU64 (values + Val.maxOi) = held s3 arr 12 Mkt.maxOi := by rw [e, SvmState.readU64_writeU64_same]; rfl
  obtain ⟨c', a, b, _, received, capacity⟩ := market_quantities market
  exact ⟨ctx, values, clock, c, _, _, _, _, _, _, _, _, fit, reservation, reserved, evidence, evidence_checked evidence fit, quantities, kept,
    passed, fundings, created, market, ⟨c', a, b, received, capacity, fun bounded => derived capacity bounded fit⟩, checked, (deposited checked).1, closed, written⟩

/-! ### Conservation -/

/-- What `openMarket` calls after the handover, from `w` to `t`: the buffer's deposit, the pool's portfolio, the
    capital's deposit, the matcher and its binding, in this order. -/
def Deposits (ctx arr values : UInt64) (w t : SvmState) : Prop :=
  ∃ (d1 d2 d3 d4 : SvmState) (buffer reserve : UInt64),
    callDeposit ctx (w.readU64 (arr + 8 * 12)) (w.readU64 (arr + 8 * 19)) 24 buffer w = .ok () d1 ∧
    callInitPortfolio ctx arr d1 = .ok () d2 ∧
    callDeposit ctx (d2.readU64 (arr + 8 * 15)) (d2.readU64 (arr + 8 * 8)) 6 reserve d2 = .ok () d3 ∧
    callInitMatcher ctx arr values d3 = .ok () d4 ∧ callBindMatcher ctx arr d4 = .ok () t

/-- What the calls after the handover have to leave alone for the deposits to be read against the state before them.
    The program does not ask for it, and it is not proved here: the calls get neither the program's stack nor, as a
    writable account, anything named here, but what a called program does is no part of these proofs. -/
structure Untouched (a w t : SvmState) (ctx arr values c : UInt64) : Prop where
  curve : t.readU64 (ctx + Ctx.curve) = c
  list : ∀ i : UInt64, i = 8 ∨ i = 11 ∨ i = 12 ∨ i = 15 ∨ i = 19 → t.readU64 (arr + 8 * i) = a.readU64 (arr + 8 * i)
  buffer : t.readU64 (values + Val.buffer) = w.readU64 (values + Val.buffer)
  vault : t.readU64 (values + Val.vault) = w.readU64 (values + Val.vault)
  capital : t.readU64 (c + Crv.capitalPaid) = a.readU64 (c + Crv.capitalPaid)
  paid : t.readU64 (c + Crv.bufferPaid) = a.readU64 (c + Crv.bufferPaid)

theorem grown {after before amount : UInt64} (h : after - before = amount) (fits : before.toNat + amount.toNat < 2 ^ 64) :
    after.toNat = before.toNat + amount.toNat := by
  have e := congrArg UInt64.toNat h
  rw [UInt64.toNat_sub] at e
  have := after.toNat_lt
  have := before.toNat_lt
  omega

/-- What the state after the deposits says about the state `a` after the handover, word by word: the vault has the paid
    capital and the buffer more, the market's buffer has the buffer more, both in 64-bit arithmetic, the portfolio's capital is the
    paid one and both receivers are empty. -/
theorem conserved_words {ctx arr values c : UInt64} {a w t : SvmState} {buffer vault : UInt64}
    (received : checkReceived arr c a = .ok () a) (stored : w.readU64 (values + Val.buffer) = buffer ∧ w.readU64 (values + Val.vault) = vault)
    (same : Untouched a w t ctx arr values c) (after : Deposited t ctx arr values) :
    held a arr 8 tokenAmount = a.readU64 (c + Crv.capitalPaid) ∧
    held a arr 19 tokenAmount = a.readU64 (c + Crv.bufferPaid) ∧
    held t arr 8 tokenAmount = 0 ∧ held t arr 19 tokenAmount = 0 ∧
    held t arr 11 tokenAmount = vault + (a.readU64 (c + Crv.capitalPaid) + a.readU64 (c + Crv.bufferPaid)) ∧
    held t arr 12 Mkt.buffer = buffer + a.readU64 (c + Crv.bufferPaid) ∧
    held t arr 15 Pfl.capital = a.readU64 (c + Crv.capitalPaid) := by
  obtain ⟨r8, r19, _⟩ := received_checked received
  have capital := after.capital
  have pots := after.buffer
  have all := after.vault
  rw [same.curve, same.capital] at capital
  rw [same.curve, same.paid, same.buffer, stored.1] at pots
  rw [same.curve, same.capital, same.paid, same.vault, stored.2] at all
  have grew {x y d : UInt64} (h : x - y = d) : x = y + d := by rw [← h, UInt64.add_comm, UInt64.sub_add_cancel]
  exact ⟨r8, r19, after.reserveEmpty, after.bufferEmpty, grew all, grew pots, capital⟩

/-- Conservation over whole numbers, from the state `a` after the handover to the state `t` at the end: the capital
    and the buffer that the receivers held are gone from them, the vault has exactly both more, the market's buffer has the
    buffer more and the pool's portfolio has the paid capital. `vault` and `buffer` are what was there before,
    which with the deposits has to fit in a word, as the supply of a mint does. -/
theorem conserved {ctx arr values c : UInt64} {a w t : SvmState} {buffer vault : UInt64}
    (received : checkReceived arr c a = .ok () a) (stored : w.readU64 (values + Val.buffer) = buffer ∧ w.readU64 (values + Val.vault) = vault)
    (same : Untouched a w t ctx arr values c) (after : Deposited t ctx arr values)
    (fits : vault.toNat + (a.readU64 (c + Crv.capitalPaid)).toNat + (a.readU64 (c + Crv.bufferPaid)).toNat < 2 ^ 64)
    (pot : buffer.toNat + (a.readU64 (c + Crv.bufferPaid)).toNat < 2 ^ 64) :
    (held a arr 8 tokenAmount).toNat = (a.readU64 (c + Crv.capitalPaid)).toNat ∧
    (held a arr 19 tokenAmount).toNat = (a.readU64 (c + Crv.bufferPaid)).toNat ∧
    held t arr 8 tokenAmount = 0 ∧ held t arr 19 tokenAmount = 0 ∧
    (held t arr 11 tokenAmount).toNat = vault.toNat + (a.readU64 (c + Crv.capitalPaid)).toNat + (a.readU64 (c + Crv.bufferPaid)).toNat ∧
    (held t arr 12 Mkt.buffer).toNat = buffer.toNat + (a.readU64 (c + Crv.bufferPaid)).toNat ∧
    (held t arr 15 Pfl.capital).toNat = (a.readU64 (c + Crv.capitalPaid)).toNat := by
  obtain ⟨r8, r19, empty8, empty19, all, pots, capital⟩ := conserved_words received stored same after
  have sum : (a.readU64 (c + Crv.capitalPaid) + a.readU64 (c + Crv.bufferPaid)).toNat =
      (a.readU64 (c + Crv.capitalPaid)).toNat + (a.readU64 (c + Crv.bufferPaid)).toNat := plus (by omega)
  refine ⟨congrArg UInt64.toNat r8, congrArg UInt64.toNat r19, empty8, empty19, ?_, ?_, congrArg UInt64.toNat capital⟩
  · rw [all, plus (by omega)]; omega
  · rw [pots, plus (by omega)]

/-! ### The conditions can be met -/

/-- Words written one after the other. -/
def put (s : SvmState) : List (UInt64 × UInt64) → SvmState
  | [] => s
  | (p, v) :: rest => put (s.writeU64 p v) rest

/-- What the list `l` leaves at `q`: the last word written there, nothing if a later write overlaps it. -/
def seen (q : UInt64) : List (UInt64 × UInt64) → Option UInt64 → Option UInt64
  | [], found => found
  | (p, v) :: rest, found =>
    seen q rest (if p = q then some v else if p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat then found else none)

theorem read_put {q x : UInt64} (fits : q.toNat + 8 ≤ 2 ^ 64) (l : List (UInt64 × UInt64)) :
    ∀ (s : SvmState) (found : Option UInt64), (∀ a, found = some a → s.readU64 q = a) → (∀ w ∈ l, w.1.toNat + 8 < 2 ^ 64) →
      seen q l found = some x → (put s l).readU64 q = x := by
  induction l with
  | nil => intro s found held _ h; exact held x h
  | cons w rest ih =>
    obtain ⟨p, v⟩ := w
    intro s found held small h
    have here : p.toNat + 8 < 2 ^ 64 := small (p, v) List.mem_cons_self
    refine ih _ _ (fun a e => ?_) (fun w m => small w (List.mem_cons_of_mem _ m)) h
    split at e
    · rename_i same
      injection e with e
      rw [← e, ← same, SvmState.readU64_writeU64_same]
    · split at e
      · rename_i apart
        rw [(wrote64 s here).r64 (by omega) fits]
        exact held a e
      · cases e

/-- A word of `put s l`, by evaluation of the list. -/
theorem word {s : SvmState} {l : List (UInt64 × UInt64)} {q x : UInt64} (h : seen q l none = some x)
    (fits : q.toNat + 8 ≤ 2 ^ 64 := by decide) (small : ∀ w ∈ l, w.1.toNat + 8 < 2 ^ 64 := by decide) :
    (put s l).readU64 q = x :=
  read_put fits l s none (fun _ e => nomatch e) small h

/-- A list of accounts at 0x1000, the program's blocks at 0x2000 and 0x3000, the curve record at 0x900000, and account
    `i`'s record at `0x10000 * i`. -/
def before : List (UInt64 × UInt64) :=
  [(0x1008, 0x10000), (0x1040, 0x80000), (0x1058, 0xB0000), (0x1060, 0xC0000), (0x1078, 0xF0000), (0x1080, 0x100000),
   (0x1098, 0x130000), (0x2000 + Ctx.curve, 0x900000), (0x900000 + Crv.capitalPaid, 500000000),
   (0x900000 + Crv.bufferPaid, 4000000), (0x80000 + 88 + tokenAmount, 500000000), (0x130000 + 88 + tokenAmount, 4000000),
   (0x3000 + Val.price, 40000000)]

/-- The pool's and the matcher's keys, and the same as the portfolio's owner and matcher. -/
def keys : List (UInt64 × UInt64) :=
  [(0x10008, 1), (0x10010, 2), (0x10018, 3), (0x10020, 4), (0x100008, 5), (0x100010, 6), (0x100018, 7), (0x100020, 8),
   (0xF0000 + 88 + Pfl.owner, 1), (0xF0000 + 88 + Pfl.owner + 8, 2), (0xF0000 + 88 + Pfl.owner + 16, 3),
   (0xF0000 + 88 + Pfl.owner + 24, 4), (0xF0000 + 88 + Pfl.matcher, 5), (0xF0000 + 88 + Pfl.matcher + 8, 6),
   (0xF0000 + 88 + Pfl.matcher + 16, 7), (0xF0000 + 88 + Pfl.matcher + 24, 8)]

/-- What the deposits leave: a vault that held 1,000 and a market buffer that held 7 have grown by the curve's
    500,000,000 and 4,000,000. -/
def later : List (UInt64 × UInt64) :=
  keys ++ [(0x80000 + 88 + tokenAmount, 0), (0x130000 + 88 + tokenAmount, 0), (0xF0000 + 88 + Pfl.capital, 500000000),
    (0xC0000 + 88 + Mkt.buffer, 4000007), (0xB0000 + 88 + tokenAmount, 504001000), (0xC0000 + 88 + Mkt.markPrice, 40000000)]

/-- Both receivers holding what the curve record names passes the check. -/
theorem received_met {arr c : UInt64} {s : SvmState} (reserve : held s arr 8 tokenAmount = s.readU64 (c + Crv.capitalPaid))
    (buffer : held s arr 19 tokenAmount = s.readU64 (c + Crv.bufferPaid)) : checkReceived arr c s = .ok () s := by
  unfold checkReceived balance
  refine bind_ok.mpr ⟨_, s, acc_ok.mpr ⟨rfl, rfl⟩, ?_⟩
  refine bind_ok.mpr ⟨_, s, load64_ok.mpr ⟨rfl, rfl⟩, ?_⟩
  refine bind_ok.mpr ⟨_, s, load64_ok.mpr ⟨rfl, rfl⟩, ?_⟩
  refine bind_ok.mpr ⟨(), s, require_ok.mpr ⟨beq_iff_eq.mpr reserve, rfl⟩, ?_⟩
  refine bind_ok.mpr ⟨_, s, acc_ok.mpr ⟨rfl, rfl⟩, ?_⟩
  refine bind_ok.mpr ⟨_, s, load64_ok.mpr ⟨rfl, rfl⟩, ?_⟩
  refine bind_ok.mpr ⟨_, s, load64_ok.mpr ⟨rfl, rfl⟩, ?_⟩
  exact require_ok.mpr ⟨beq_iff_eq.mpr buffer, rfl⟩

/-- **The premises of `conserved` can be met,** with these figures, whatever else is in memory. This is about the
    premises; that `graduate` accepts a run is what the harness shows. -/
theorem conserved_premises_met (s : SvmState) :
    ∃ (ctx arr values c : UInt64) (a w t : SvmState), checkReceived arr c a = .ok () a ∧
      (w.readU64 (values + Val.buffer) = 7 ∧ w.readU64 (values + Val.vault) = 1000) ∧ Untouched a w t ctx arr values c ∧
      Deposited t ctx arr values ∧ a.readU64 (c + Crv.capitalPaid) = 500000000 ∧ a.readU64 (c + Crv.bufferPaid) = 4000000 := by
  let snap : List (UInt64 × UInt64) := [(0x3000 + Val.buffer, 7), (0x3000 + Val.vault, 1000)]
  refine ⟨0x2000, 0x1000, 0x3000, 0x900000, put s before, put s (before ++ snap), put s (before ++ snap ++ later),
    ?_, ?_, ?_, ?_, word (by decide), word (by decide)⟩
  · refine received_met ?_ ?_ <;> unfold held
    · rw [word (q := 0x1000 + 8 * 8) (x := 0x80000) (by decide), word (q := 0x80000 + 88 + tokenAmount) (x := 500000000) (by decide),
        word (q := 0x900000 + Crv.capitalPaid) (x := 500000000) (by decide)]
    · rw [word (q := 0x1000 + 8 * 19) (x := 0x130000) (by decide), word (q := 0x130000 + 88 + tokenAmount) (x := 4000000) (by decide),
        word (q := 0x900000 + Crv.bufferPaid) (x := 4000000) (by decide)]
  · exact ⟨word (by decide), word (by decide)⟩
  · have curve : (put s (before ++ snap ++ later)).readU64 (0x2000 + Ctx.curve) = 0x900000 := word (by decide)
    have list : ∀ i : UInt64, i = 8 ∨ i = 11 ∨ i = 12 ∨ i = 15 ∨ i = 19 →
        (put s (before ++ snap ++ later)).readU64 (0x1000 + 8 * i) = (put s before).readU64 (0x1000 + 8 * i) := by
      rintro i (rfl | rfl | rfl | rfl | rfl)
      · exact (word (x := 0x80000) (by decide)).trans (word (by decide)).symm
      · exact (word (x := 0xB0000) (by decide)).trans (word (by decide)).symm
      · exact (word (x := 0xC0000) (by decide)).trans (word (by decide)).symm
      · exact (word (x := 0xF0000) (by decide)).trans (word (by decide)).symm
      · exact (word (x := 0x130000) (by decide)).trans (word (by decide)).symm
    exact ⟨curve, list, (word (x := 7) (by decide)).trans (word (by decide)).symm,
      (word (x := 1000) (by decide)).trans (word (by decide)).symm,
      (word (x := 500000000) (by decide)).trans (word (by decide)).symm,
      (word (x := 4000000) (by decide)).trans (word (by decide)).symm⟩
  · have r8 : (put s (before ++ snap ++ later)).readU64 (0x1000 + 8 * 8) = 0x80000 := word (by decide)
    have r19 : (put s (before ++ snap ++ later)).readU64 (0x1000 + 8 * 19) = 0x130000 := word (by decide)
    have r15 : (put s (before ++ snap ++ later)).readU64 (0x1000 + 8 * 15) = 0xF0000 := word (by decide)
    have r12 : (put s (before ++ snap ++ later)).readU64 (0x1000 + 8 * 12) = 0xC0000 := word (by decide)
    have r11 : (put s (before ++ snap ++ later)).readU64 (0x1000 + 8 * 11) = 0xB0000 := word (by decide)
    have r1 : (put s (before ++ snap ++ later)).readU64 (0x1000 + 8 * 1) = 0x10000 := word (by decide)
    have r16 : (put s (before ++ snap ++ later)).readU64 (0x1000 + 8 * 16) = 0x100000 := word (by decide)
    have curve : (put s (before ++ snap ++ later)).readU64 (0x2000 + Ctx.curve) = 0x900000 := word (by decide)
    constructor
    · rw [r8]; exact word (by decide)
    · rw [r19]; exact word (by decide)
    · rw [r15, curve]; exact (word (x := 500000000) (by decide)).trans (word (by decide)).symm
    · rw [r15, r1]; unfold readPubkey
      rw [word (q := 0xF0000 + 88 + Pfl.owner) (x := 1) (by decide), word (q := 0xF0000 + 88 + Pfl.owner + 8) (x := 2) (by decide), word (q := 0xF0000 + 88 + Pfl.owner + 16) (x := 3) (by decide), word (q := 0xF0000 + 88 + Pfl.owner + 24) (x := 4) (by decide),
        word (q := 0x10000 + 8) (x := 1) (by decide), word (q := 0x10000 + 8 + 8) (x := 2) (by decide), word (q := 0x10000 + 8 + 16) (x := 3) (by decide), word (q := 0x10000 + 8 + 24) (x := 4) (by decide)]
    · rw [r15, r16]; unfold readPubkey
      rw [word (q := 0xF0000 + 88 + Pfl.matcher) (x := 5) (by decide), word (q := 0xF0000 + 88 + Pfl.matcher + 8) (x := 6) (by decide), word (q := 0xF0000 + 88 + Pfl.matcher + 16) (x := 7) (by decide), word (q := 0xF0000 + 88 + Pfl.matcher + 24) (x := 8) (by decide),
        word (q := 0x100000 + 8) (x := 5) (by decide), word (q := 0x100000 + 8 + 8) (x := 6) (by decide), word (q := 0x100000 + 8 + 16) (x := 7) (by decide), word (q := 0x100000 + 8 + 24) (x := 8) (by decide)]
    · rw [r12, curve]
      rw [word (q := 0xC0000 + 88 + Mkt.buffer) (x := 4000007) (by decide),
        word (q := 0x3000 + Val.buffer) (x := 7) (by decide), word (q := 0x900000 + Crv.bufferPaid) (x := 4000000) (by decide)]
      decide
    · rw [r11, curve]
      rw [word (q := 0xB0000 + 88 + tokenAmount) (x := 504001000) (by decide),
        word (q := 0x3000 + Val.vault) (x := 1000) (by decide), word (q := 0x900000 + Crv.capitalPaid) (x := 500000000) (by decide),
        word (q := 0x900000 + Crv.bufferPaid) (x := 4000000) (by decide)]
      decide
    · rw [r12]; exact (word (x := 40000000) (by decide)).trans (word (by decide)).symm

/-! ### The reservation -/

/-- What `reservedCeiling` returns: the reservation of the price account's price and of the opener's depth. The account is the one that
    the curve record at `c` names, and its price is inside the policy's bounds. -/
theorem reserved_ceiling {arr c ceiling : UInt64} {s t : SvmState} (h : reservedCeiling arr c s = .ok ceiling t) :
    ∃ price : UInt64, price = s.readU64 (s.readU64 (arr + 8 * 7) + 88 + Price.price) ∧
      readPubkey s (s.readU64 (arr + 8 * 7) + 8) = readPubkey s (c + Crv.priceKey) ∧
      Source s (s.readU64 (arr + 8 * 7)) (c + Crv.mint) ∧ Policy.PRICE_MIN ≤ price ∧ price ≤ Policy.PRICE_MAX ∧
      ceiling.toNat = GraduationSpec.reservation price.toNat ((s.readU64 (c + Crv.target)).toNat * 10) ∧ t = s := by
  unfold reservedCeiling at h
  obtain ⟨a, s1, h1, h_1⟩ := bind_ok.mp h
  obtain ⟨ea, rfl⟩ := acc_ok.mp h1
  obtain ⟨_, s2, h2, h_2⟩ := bind_ok.mp h_1
  obtain ⟨named, rfl⟩ := source_key h2
  obtain ⟨b, s3, h3, h_3⟩ := bind_ok.mp h_2
  obtain ⟨eb, rfl⟩ := acc_ok.mp h3
  obtain ⟨e, s4, h4, h_9⟩ := bind_ok.mp h_3
  obtain ⟨ee, source, rfl⟩ := source_record h4
  obtain ⟨price, s10, h10, h_10⟩ := bind_ok.mp h_9
  obtain ⟨ep, rfl⟩ := load64_ok.mp h10
  obtain ⟨_, s11, h11, h_11⟩ := bind_ok.mp h_10
  obtain ⟨bounds, rfl⟩ := require_ok.mp h11
  obtain ⟨target, s12, h12, h_12⟩ := bind_ok.mp h_11
  obtain ⟨et, rfl⟩ := load64_ok.mp h12
  obtain ⟨depth, s13, h13, h_14⟩ := bind_ok.mp h_12
  obtain ⟨ed, rfl⟩ := depth_ok h13
  obtain ⟨cap, s15, h15, h_15⟩ := bind_ok.mp h_14
  obtain ⟨ec, rfl⟩ := ceiling_ok h15
  obtain ⟨_, s16, h16, h_16⟩ := bind_ok.mp h_15
  obtain ⟨_, rfl⟩ := require_ok.mp h16
  obtain ⟨er, rfl⟩ := pure_ok.mp h_16
  subst e a b
  simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
  have capNat : cap.toNat ≤ 10000000000000 := by rw [ec]; exact Nat.min_le_left _ _
  refine ⟨price, ep, named, source, bounds.1, bounds.2, ?_, rfl⟩
  unfold GraduationSpec.reservation
  rw [← et, ← ed, ← ec, er, UInt64.toNat_div, UInt64.toNat_add, UInt64.toNat_mul]
  show (cap.toNat * 3 % 2 ^ 64 + 3) % 2 ^ 64 / 4 = _
  omega

/-- A successful `reserveMarket` asks Core, after creating the account, for the ceiling that `reserved_ceiling`
    describes, with the terms in the curve's record. -/
theorem reserve_runs {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : reserveMarket arr data program s = .ok u t) :
    ∃ (keys c ceiling : UInt64) (s1 s2 s3 s4 : SvmState), reservedCeiling arr c s1 = .ok ceiling s2 ∧
      createReserved arr data keys s3 = .ok () s4 ∧ callCreateMarket arr keys ceiling c s4 = .ok () t := by
  unfold reserveMarket at h
  obtain ⟨keys, _, _, h_1⟩ := bind_ok.mp h
  obtain ⟨_, _, _, h_2⟩ := bind_ok.mp h_1
  obtain ⟨_, _, _, h_3⟩ := bind_ok.mp h_2
  obtain ⟨_, _, _, h_4⟩ := bind_ok.mp h_3
  obtain ⟨c, _, _, h_5⟩ := bind_ok.mp h_4
  obtain ⟨ceiling, s2, found, h_7⟩ := bind_ok.mp h_5
  obtain ⟨_, _, _, h_8⟩ := bind_ok.mp h_7
  obtain ⟨_, _, _, h_9⟩ := bind_ok.mp h_8
  obtain ⟨_, _, _, h_10⟩ := bind_ok.mp h_9
  obtain ⟨_, s4, created, asked⟩ := bind_ok.mp h_10
  exact ⟨keys, c, ceiling, _, s2, _, s4, found, created, asked⟩

end PerpUpG0004.GraduationProofs
