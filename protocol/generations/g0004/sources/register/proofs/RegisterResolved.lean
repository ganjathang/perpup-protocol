/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A successful run of `markResolved` has asked the Verifier about the release, the market and the pool that the market record
  names, and the record says resolved only after that call succeeded.
-/
import PerpUpG0004.RegisterEmptied

set_option autoImplicit false

namespace PerpUpG0004.RegisterResolved

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Register PerpUpG0004.RegisterSteps
  PerpUpG0004.RegisterHandlers PerpUpG0004.RegisterEmptied

/-- What lies at `buf` when the Verifier is called: its program at `verifier`, three accounts `a0` to `a2`, none of them writable
    or signing, and the data [3]. -/
structure Asked (u : SvmState) (buf verifier a0 a1 a2 : UInt64) : Prop where
  head : Head u buf (verifier + 8) (buf + 40) 3 (buf + 688) 1
  data : u.mem (buf + 688) = 3
  first : u.readU64 (buf + 40) = a0 + 8 ∧ u.readU64 (buf + 48) = 0
  second : u.readU64 (buf + 56) = a1 + 8 ∧ u.readU64 (buf + 64) = 0
  third : u.readU64 (buf + 72) = a2 + 8 ∧ u.readU64 (buf + 80) = 0

/-- The end of the run: the header, then the call, which succeeded. -/
theorem call_at_end {b a0 a1 a2 verifier : UInt64} {s t : SvmState} (h : callReadOnly b verifier 3 1 s = .ok () t)
    (w : b.toNat + 704 < 2 ^ 64) (data : s.mem (b + 688) = 3)
    (first : s.readU64 (b + 40) = a0 + 8 ∧ s.readU64 (b + 48) = 0) (second : s.readU64 (b + 56) = a1 + 8 ∧ s.readU64 (b + 64) = 0)
    (third : s.readU64 (b + 72) = a2 + 8 ∧ s.readU64 (b + 80) = 0) :
    ∃ u, (∀ p : UInt64, (p.toNat < b.toNat ∨ b.toNat + 40 ≤ p.toNat) → u.mem p = s.mem p) ∧
      sysInvokeSignedC b (b + 184) 3 0 0 u = .ok 0 t ∧ Asked u b verifier a0 a1 a2 := by
  unfold callReadOnly at h
  obtain ⟨_, u, hd, h⟩ := bind_ok.mp h
  obtain ⟨head, wh⟩ := head_ok hd (by omega)
  obtain ⟨rc, x, call, h⟩ := bind_ok.mp h
  obtain ⟨z, tx⟩ := require_ok.mp h
  have zero : rc = 0 := eq_of_beq z
  rw [zero, ← tx] at call
  have stays (o : UInt64) (r : 40 ≤ o.toNat) (l : o.toNat + 8 ≤ 704) : u.readU64 (b + o) = s.readU64 (b + o) :=
    word_stays w l fun p _ _ => wh.mem p (by omega)
  have far : (b + 688).toNat = b.toNat + 688 := plus (by simp; omega)
  refine ⟨u, fun p out => wh.mem p (by omega), call, head, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [wh.mem _ (by omega)]; exact data
  · rw [stays 40 (by decide) (by decide)]; exact first.1
  · rw [stays 48 (by decide) (by decide)]; exact first.2
  · rw [stays 56 (by decide) (by decide)]; exact second.1
  · rw [stays 64 (by decide) (by decide)]; exact second.2
  · rw [stays 72 (by decide) (by decide)]; exact third.1
  · rw [stays 80 (by decide) (by decide)]; exact third.2

/-- **A successful `assertResolved` is one call of the program at position 2 with the accounts at positions 3 to 5.** -/
theorem resolved_names {arr : UInt64} {s t : SvmState} (h : assertResolved arr s = .ok () t) (low : s.stackSp.toNat ≤ arr.toNat)
    (high : arr.toNat + 48 ≤ 2 ^ 63) (room : 704 ≤ s.stackSp.toNat) (top : s.stackSp.toNat ≤ ACC_MEM_LO.toNat) :
    ∃ buf u, buf.toNat + 704 = s.stackSp.toNat ∧ (∀ p : UInt64, s.stackSp.toNat ≤ p.toNat → u.mem p = s.mem p) ∧
      sysInvokeSignedC buf (buf + 184) 3 0 0 u = .ok 0 t ∧
      Asked u buf (Acc s arr 2) (Acc s arr 3) (Acc s arr 4) (Acc s arr 5) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have n48 : (48 : UInt64).toNat = 48 := rfl
  have n56 : (56 : UInt64).toNat = 56 := rfl
  have n64 : (64 : UInt64).toNat = 64 := rfl
  have n72 : (72 : UInt64).toNat = 72 := rfl
  have n80 : (80 : UInt64).toNat = 80 := rfl
  have n184 : (184 : UInt64).toNat = 184 := rfl
  have n240 : (240 : UInt64).toNat = 240 := rfl
  have n296 : (296 : UInt64).toNat = 296 := rfl
  unfold assertResolved at h
  obtain ⟨b, s0, al, h⟩ := bind_ok.mp h
  obtain ⟨e, -, m0⟩ := alloc_moved (top := s.stackSp.toNat) al (by decide) (by change 704 ≤ _; omega)
  change b.toNat + 704 = s.stackSp.toNat at e
  have w : b.toNat + 704 < 2 ^ 64 := by omega
  have word (i : UInt64) (l : i.toNat ≤ 5) : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by
    have : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
    rw [plus (by omega), this]
  have same (x : SvmState) (keeps : ∀ p : UInt64, s.stackSp.toNat ≤ p.toNat → x.mem p = s.mem p) (i : UInt64) (l : i.toNat ≤ 5) :
      x.readU64 (arr + 8 * i) = Acc s arr i := by
    have q := word i l
    exact read64_same (by omega) fun y a _ => keeps y (by omega)
  have k0 : ∀ p : UInt64, s.stackSp.toNat ≤ p.toNat → s0.mem p = s.mem p := fun p l => m0.mem p l (fun z => z)
  obtain ⟨a3, s1, l3, h⟩ := bind_ok.mp h
  obtain ⟨v3, q⟩ := load64_ok.mp l3
  rw [q] at h
  rw [same s0 k0 3 (by decide)] at v3
  obtain ⟨_, s2, r3, h⟩ := bind_ok.mp h
  obtain ⟨x3, y3, m3⟩ := entry_at r3 w (by decide) (by decide)
  have k2 : ∀ p : UInt64, s.stackSp.toNat ≤ p.toNat → s2.mem p = s.mem p := fun p l =>
    (m3 p (.inr (by omega)) (.inr (by omega))).trans (k0 p l)
  obtain ⟨a4, s3, l4, h⟩ := bind_ok.mp h
  obtain ⟨v4, q4⟩ := load64_ok.mp l4
  rw [q4] at h
  rw [same s2 k2 4 (by decide)] at v4
  obtain ⟨_, s4, r4, h⟩ := bind_ok.mp h
  obtain ⟨x4, y4, m4⟩ := entry_at r4 w (by decide) (by decide)
  have k4 : ∀ p : UInt64, s.stackSp.toNat ≤ p.toNat → s4.mem p = s.mem p := fun p l =>
    (m4 p (.inr (by omega)) (.inr (by omega))).trans (k2 p l)
  obtain ⟨a5, s5, l5, h⟩ := bind_ok.mp h
  obtain ⟨v5, q5⟩ := load64_ok.mp l5
  rw [q5] at h
  rw [same s4 k4 5 (by decide)] at v5
  obtain ⟨_, s6, r5, h⟩ := bind_ok.mp h
  obtain ⟨x5, y5, m5⟩ := entry_at r5 w (by decide) (by decide)
  have k6 : ∀ p : UInt64, s.stackSp.toNat ≤ p.toNat → s6.mem p = s.mem p := fun p l =>
    (m5 p (.inr (by omega)) (.inr (by omega))).trans (k4 p l)
  have p48 : b + 40 + 8 = b + 48 := by rw [UInt64.add_assoc]; rfl
  have p64 : b + 56 + 8 = b + 64 := by rw [UInt64.add_assoc]; rfl
  have p80 : b + 72 + 8 = b + 80 := by rw [UInt64.add_assoc]; rfl
  rw [p48] at y3; rw [p64] at y4; rw [p80] at y5
  obtain ⟨_, s7, d, h⟩ := bind_ok.mp h
  have q7 : s7 = s6.writeU8 (b + 688) 3 := store8_ok.mp d
  have far : (b + 688).toNat = b.toNat + 688 := plus (by simp; omega)
  have w7 : Wrote (b + 688).toNat 1 s6 s7 := q7 ▸ wrote8 s6
  have k7 : ∀ p : UInt64, s.stackSp.toNat ≤ p.toNat → s7.mem p = s.mem p := fun p l => (w7.mem p (by omega)).trans (k6 p l)
  -- each word stays over what is written after it
  have later4 (o : UInt64) (l : o.toNat + 8 ≤ 56) (r : 40 ≤ o.toNat) : s4.readU64 (b + o) = s2.readU64 (b + o) :=
    word_stays w (by omega) fun p _ _ => m4 p (by omega) (by omega)
  have later5 (o : UInt64) (l : o.toNat + 8 ≤ 72) (r : 40 ≤ o.toNat) : s6.readU64 (b + o) = s4.readU64 (b + o) :=
    word_stays w (by omega) fun p _ _ => m5 p (by omega) (by omega)
  have later7 (o : UInt64) (l : o.toNat + 8 ≤ 688) : s7.readU64 (b + o) = s6.readU64 (b + o) :=
    word_stays w (by omega) fun p _ _ => w7.mem p (by omega)
  obtain ⟨a2, s8, l2, h⟩ := bind_ok.mp h
  obtain ⟨v2, q2⟩ := load64_ok.mp l2
  rw [q2] at h
  rw [same s7 k7 2 (by decide)] at v2
  obtain ⟨u, stays, call, asked⟩ := call_at_end (a0 := a3) (a1 := a4) (a2 := a5) h w (by rw [q7]; simp [SvmState.writeU8])
    ⟨by rw [later7 40 (by omega), later5 40 (by omega) (by omega), later4 40 (by omega) (by omega)]; exact x3,
      by rw [later7 48 (by omega), later5 48 (by omega) (by omega), later4 48 (by omega) (by omega)]; exact y3⟩
    ⟨by rw [later7 56 (by omega), later5 56 (by omega) (by omega)]; exact x4,
      by rw [later7 64 (by omega), later5 64 (by omega) (by omega)]; exact y4⟩
    ⟨by rw [later7 72 (by omega)]; exact x5, by rw [later7 80 (by omega)]; exact y5⟩
  rw [v2, v3, v4, v5] at asked
  exact ⟨b, u, e, fun p l => (stays p (.inr (by omega))).trans (k7 p l), call, asked⟩

/-- **A successful `markResolved` asked the program that the market's release names as its Verifier, about that release, that
    market and its pool: the accounts at positions 3 to 5 carry the keys that the record at position 1 names, and the call hands
    on exactly these accounts.** At the call every byte from the stack pointer of the entry on is still that of the entry. The
    record did not say resolved before, and the word that it does is written after the call succeeded. -/
theorem resolved_asks {arr program : UInt64} {u : Unit} {s t : SvmState} (h : markResolved arr program s = .ok u t)
    (i : Input s arr 6) (room : 2048 ≤ s.stackSp.toNat) :
    (s.readU8 (Acc s arr 1 + 88 + Mkt.resolved) = 0 ∧
      readPubkey s (Acc s arr 3 + 8) = readPubkey s (Acc s arr 1 + 88 + Mkt.release) ∧
      s.readU8 (Acc s arr 3 + 88 + Rel.status) = statusActivated ∧
      readPubkey s (Acc s arr 2 + 8) = readPubkey s (Acc s arr 3 + 88 + Rel.verifier) ∧
      readPubkey s (Acc s arr 4 + 8) = readPubkey s (Acc s arr 1 + 88 + Mkt.market) ∧
      readPubkey s (Acc s arr 5 + 8) = readPubkey s (Acc s arr 1 + 88 + Mkt.pool)) ∧
    ∃ buf v w w', (∀ p : UInt64, s.stackSp.toNat ≤ p.toNat → v.mem p = s.mem p) ∧
      sysInvokeSignedC buf (buf + 184) 3 0 0 v = .ok 0 w ∧
      Asked v buf (Acc s arr 2) (Acc s arr 3) (Acc s arr 4) (Acc s arr 5) ∧
      storeU8 (Acc s arr 1 + 88) Mkt.resolved 1 w = .ok () w' := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have low := i.low
  have high := i.high
  have top : s.stackSp.toNat ≤ ACC_MEM_LO.toNat := by omega
  unfold markResolved at h
  obtain ⟨market, x1, l1, h⟩ := bind_ok.mp h
  obtain ⟨v1, q1⟩ := load64_ok.mp l1
  rw [q1] at h
  obtain ⟨_, x2, l2, h⟩ := bind_ok.mp h
  obtain ⟨-, q2⟩ := load64_ok.mp l2
  rw [q2] at h
  obtain ⟨_, x3, l3, h⟩ := bind_ok.mp h
  rw [writable_same l3] at h
  obtain ⟨_, x4, l4, h⟩ := bind_ok.mp h
  rw [writable_same l4] at h
  obtain ⟨_, x5, l5, h⟩ := bind_ok.mp h
  obtain ⟨-, q5⟩ := load64_ok.mp l5
  rw [q5] at h
  obtain ⟨d, x6, l6, h⟩ := bind_ok.mp h
  obtain ⟨-, -, m1⟩ := slot_ok (top := s.stackSp.toNat) l6 (by omega) (Nat.le_refl _) (by omega)
  obtain ⟨m, x7, l7, h⟩ := bind_ok.mp h
  obtain ⟨q7, em⟩ := market_same l7
  rw [q7] at h
  have word (j : UInt64) (l : j.toNat < 6) : (arr + 8 * j).toNat = arr.toNat + 8 * j.toNat := by
    have : (8 * j).toNat = 8 * j.toNat := by rw [UInt64.toNat_mul]; simp; omega
    rw [plus (by omega), this]
  have listed {k : Nat} {y : SvmState} (mv : Moved s.stackSp.toNat k Nowhere s y) (j : UInt64) (l : j.toNat < 6) :
      y.readU64 (arr + 8 * j) = Acc s arr j := by
    have q := word j l
    exact mv.r64 (by omega) (by omega) (fun _ _ _ z => z)
  have market1 : m = Acc s arr 1 + 88 := by rw [em, v1]
  obtain ⟨before, x8, l8, h⟩ := bind_ok.mp h
  obtain ⟨e8, q8⟩ := load8_ok.mp l8
  rw [q8] at h
  obtain ⟨_, x9, l9, h⟩ := bind_ok.mp h
  obtain ⟨c9, q9⟩ := require_ok.mp l9
  rw [q9] at h
  obtain ⟨a3, x10, l10, h⟩ := bind_ok.mp h
  obtain ⟨v3, q10⟩ := load64_ok.mp l10
  rw [q10] at h
  rw [listed m1 3 (by decide)] at v3
  obtain ⟨a2, x11, l11, h⟩ := bind_ok.mp h
  obtain ⟨v2, q11⟩ := load64_ok.mp l11
  rw [q11] at h
  rw [listed m1 2 (by decide)] at v2
  obtain ⟨_, x12, l12, h⟩ := bind_ok.mp h
  have r1 := m1.room
  have r2 := m1.low
  obtain ⟨m2, rel, status, ver⟩ := release_of_market (top := s.stackSp.toNat) l12 (by omega) r2 (by omega)
  have both := m1.trans m2
  obtain ⟨a4, x13, l13, h⟩ := bind_ok.mp h
  obtain ⟨v4, q13⟩ := load64_ok.mp l13
  rw [q13] at h
  rw [listed both 4 (by decide)] at v4
  obtain ⟨_, x14, l14, h⟩ := bind_ok.mp h
  obtain ⟨q14, market4⟩ := bound_same l14
  rw [q14] at h
  obtain ⟨a5, x15, l15, h⟩ := bind_ok.mp h
  obtain ⟨v5, q15⟩ := load64_ok.mp l15
  rw [q15] at h
  rw [listed both 5 (by decide)] at v5
  obtain ⟨_, x16, l16, h⟩ := bind_ok.mp h
  obtain ⟨q16, pool5⟩ := bound_same l16
  rw [q16] at h
  obtain ⟨_, w, asked, h⟩ := bind_ok.mp h
  obtain ⟨_, w', written, -⟩ := bind_ok.mp h
  have r3 := both.room
  have r4 := both.low
  obtain ⟨buf, v, -, still, call, list⟩ := resolved_names asked (by omega) (by omega) (by omega) (by omega)
  have at' (j : UInt64) (l : j.toNat < 6) : Acc x12 arr j = Acc s arr j := listed both j l
  rw [at' 2 (by decide), at' 3 (by decide), at' 4 (by decide), at' 5 (by decide)] at list
  have key (j o : UInt64) (l : j.toNat < 6) (small : o.toNat ≤ 1024) : readPubkey x12 (Acc s arr j + o) = readPubkey s (Acc s arr j + o) := by
    have a := i.acc j l
    have a1 := a.1
    have a2 := a.2
    have e : (Acc s arr j + o).toNat = (Acc s arr j).toNat + o.toNat := plus (by unfold RegisterHandlers.Acc; omega)
    exact both.key (by unfold RegisterHandlers.Acc at e ⊢; omega) (by unfold RegisterHandlers.Acc at e ⊢; omega) (fun _ _ _ z => z)
  have inner (j o p : UInt64) (l : j.toNat < 6) (small : (o + p).toNat ≤ 1024) :
      readPubkey x12 (Acc s arr j + o + p) = readPubkey s (Acc s arr j + o + p) := by
    rw [UInt64.add_assoc]; exact key j (o + p) l small
  have byte {k : Nat} {y : SvmState} (mv : Moved s.stackSp.toNat k Nowhere s y) (j o : UInt64) (l : j.toNat < 6) (small : (88 + o).toNat ≤ 1024) :
      y.readU8 (Acc s arr j + 88 + o) = s.readU8 (Acc s arr j + 88 + o) := by
    have a := i.acc j l
    have a1 := a.1
    have a2 := a.2
    rw [UInt64.add_assoc]
    have e : (Acc s arr j + (88 + o)).toNat = (Acc s arr j).toNat + (88 + o).toNat := plus (by unfold RegisterHandlers.Acc; omega)
    exact mv.r8 (by unfold RegisterHandlers.Acc at e ⊢; omega) (fun z => z)
  rw [market1, byte m1 1 Mkt.resolved (by decide) (by decide)] at e8
  rw [v3, market1] at rel
  rw [v3] at status ver
  rw [v2] at ver
  rw [v4, market1] at market4
  rw [v5, market1] at pool5
  rw [key 3 8 (by decide) (by decide), inner 1 88 Mkt.release (by decide) (by decide)] at rel
  rw [byte both 3 Rel.status (by decide) (by decide)] at status
  rw [key 2 8 (by decide) (by decide), inner 3 88 Rel.verifier (by decide) (by decide)] at ver
  rw [key 4 8 (by decide) (by decide), inner 1 88 Mkt.market (by decide) (by decide)] at market4
  rw [key 5 8 (by decide) (by decide), inner 1 88 Mkt.pool (by decide) (by decide)] at pool5
  rw [market1] at written
  exact ⟨⟨e8.symm.trans (eq_of_beq c9), rel, status, ver, market4, pool5⟩, buf, v, w, w',
    fun p l => (still p (Nat.le_trans both.low l)).trans (both.mem p l fun z => z), call, list, written⟩

end PerpUpG0004.RegisterResolved
