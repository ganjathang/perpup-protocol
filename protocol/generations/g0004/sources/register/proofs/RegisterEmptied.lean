/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A successful run of `markEmptied` has asked the Verifier about the accounts the market record names, and the flag is
  written only after that call succeeded. `mark_asks` gives the call, its accounts and the flag at the end.
-/
import PerpUpG0004.RegisterHandlers

namespace PerpUpG0004.RegisterEmptied

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Register PerpUpG0004.RegisterSteps
  PerpUpG0004.RegisterHandlers

/-- The run is its checks, then `assertEmptied`, then the flag. -/
theorem mark_after_assertion {arr program : UInt64} {u : Unit} {s t : SvmState}
    (h : markEmptied arr program s = .ok u t) :
    ∃ record v w x, assertEmptied arr v = .ok () w ∧ storeU8 record Mkt.emptied 1 w = .ok () x := by
  unfold markEmptied at h
  iterate 6 obtain ⟨_, _, _, h⟩ := bind_ok.mp h
  obtain ⟨m, _, _, h⟩ := bind_ok.mp h
  iterate 11 obtain ⟨_, _, _, h⟩ := bind_ok.mp h
  obtain ⟨_, w, asked, h⟩ := bind_ok.mp h
  obtain ⟨_, x, written, _⟩ := bind_ok.mp h
  exact ⟨m, _, w, x, asked, written⟩

/-! ### The call: its program, its accounts, its data -/

/-- What lies at `buf` when the Verifier is called: its program at `verifier`, four accounts `a0` to `a3`, none of them
    writable or signing, and the data [4]. -/
structure Asked (u : SvmState) (buf verifier a0 a1 a2 a3 : UInt64) : Prop where
  head : Head u buf (verifier + 8) (buf + 40) 4 (buf + 688) 1
  data : u.mem (buf + 688) = 4
  first : u.readU64 (buf + 40) = a0 + 8 ∧ u.readU64 (buf + 48) = 0
  second : u.readU64 (buf + 56) = a1 + 8 ∧ u.readU64 (buf + 64) = 0
  third : u.readU64 (buf + 72) = a2 + 8 ∧ u.readU64 (buf + 80) = 0
  fourth : u.readU64 (buf + 88) = a3 + 8 ∧ u.readU64 (buf + 96) = 0

/-- One read-only account of a call: its two words, then its 56-byte description. -/
theorem read_only {entry info a : UInt64} {u : Unit} {s t : SvmState} (h : readOnlyEntry entry info a s = .ok u t)
    (k : entry.toNat + 16 < 2 ^ 64) (k' : info.toNat + 56 < 2 ^ 64) (apart : entry.toNat + 16 ≤ info.toNat) :
    t.readU64 entry = a + 8 ∧ t.readU64 (entry + 8) = 0 ∧ ∃ v, Wrote entry.toNat 16 s v ∧ Wrote info.toNat 56 v t := by
  have e8 : (entry + 8).toNat = entry.toNat + 8 := plus (by simp; omega)
  unfold readOnlyEntry at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨_, s2, h2, h3⟩ := bind_ok.mp h
  have q1 : s1 = s.writeU64 entry (a + 8) := by
    have := store64_ok.mp h1
    rwa [UInt64.add_zero] at this
  have q2 : s2 = s1.writeU64 (entry + 8) 0 := store64_ok.mp h2
  have w1 : Wrote entry.toNat 8 s s1 := q1 ▸ wrote64 s (by omega)
  have w2 : Wrote (entry + 8).toNat 8 s1 s2 := q2 ▸ wrote64 s1 (by omega)
  have w3 := (info_ok h3 k').2
  have both : Wrote entry.toNat 16 s s2 := (w1.wide (Nat.le_refl _) (by omega)).also (w2.wide (by omega) (by omega))
  refine ⟨?_, ?_, s2, both, w3⟩
  · rw [w3.r64 (by omega) (by omega), w2.r64 (by omega) (by omega), q1, SvmState.readU64_writeU64_same]
  · rw [w3.r64 (by omega) (by omega), q2, SvmState.readU64_writeU64_same]

/-- The same, in a buffer of `callBuffer` bytes: its two words, and every byte outside the two places stays. -/
theorem entry_at {b o q a : UInt64} {u : Unit} {s t : SvmState} (h : readOnlyEntry (b + o) (b + q) a s = .ok u t) (w : b.toNat + 704 < 2 ^ 64)
    (ho : o.toNat + 16 ≤ q.toNat) (hq : q.toNat + 56 ≤ 704) :
    t.readU64 (b + o) = a + 8 ∧ t.readU64 (b + o + 8) = 0 ∧ ∀ p : UInt64, (p.toNat < b.toNat + o.toNat ∨ b.toNat + o.toNat + 16 ≤ p.toNat) →
      (p.toNat < b.toNat + q.toNat ∨ b.toNat + q.toNat + 56 ≤ p.toNat) → t.mem p = s.mem p := by
  have eo : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have eq : (b + q).toNat = b.toNat + q.toNat := plus (by omega)
  obtain ⟨x, y, v, w1, w2⟩ := read_only h (by omega) (by omega) (by omega)
  exact ⟨x, y, fun p h1 h2 => (w2.mem p (by omega)).trans (w1.mem p (by omega))⟩

theorem word_stays {s t : SvmState} {b o : UInt64} (w : b.toNat + 704 < 2 ^ 64) (l : o.toNat + 8 ≤ 704)
    (h : ∀ p : UInt64, b.toNat + o.toNat ≤ p.toNat → p.toNat < b.toNat + o.toNat + 8 → t.mem p = s.mem p) : t.readU64 (b + o) = s.readU64 (b + o) := by
  have eo : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  exact read64_same (by omega) fun p h1 h2 => h p (by omega) (by omega)

/-- The four accounts of the call, written into the buffer at `b`. -/
theorem entries_written {b a3 a4 a5 a6 : UInt64} {u3 u4 u5 u6 : Unit} {s0 s1 s2 s3 s4 s5 s6 s7 : SvmState} (w : b.toNat + 704 < 2 ^ 64)
    (h3 : readOnlyEntry (b + 40) (b + 184) a3 s0 = .ok u3 s1) (l4 : s1 = s2) (h4 : readOnlyEntry (b + 56) (b + 240) a4 s2 = .ok u4 s3)
    (l5 : s3 = s4) (h5 : readOnlyEntry (b + 72) (b + 296) a5 s4 = .ok u5 s5) (l6 : s5 = s6)
    (h6 : readOnlyEntry (b + 88) (b + 352) a6 s6 = .ok u6 s7) :
    (s7.readU64 (b + 40) = a3 + 8 ∧ s7.readU64 (b + 48) = 0) ∧ (s7.readU64 (b + 56) = a4 + 8 ∧ s7.readU64 (b + 64) = 0) ∧
    (s7.readU64 (b + 72) = a5 + 8 ∧ s7.readU64 (b + 80) = 0) ∧ (s7.readU64 (b + 88) = a6 + 8 ∧ s7.readU64 (b + 96) = 0) ∧
    ∀ p : UInt64, (p.toNat < b.toNat ∨ b.toNat + 704 ≤ p.toNat) → s7.mem p = s0.mem p := by
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have n48 : (48 : UInt64).toNat = 48 := rfl
  have n56 : (56 : UInt64).toNat = 56 := rfl
  have n64 : (64 : UInt64).toNat = 64 := rfl
  have n72 : (72 : UInt64).toNat = 72 := rfl
  have n80 : (80 : UInt64).toNat = 80 := rfl
  have n88 : (88 : UInt64).toNat = 88 := rfl
  have n96 : (96 : UInt64).toNat = 96 := rfl
  have n184 : (184 : UInt64).toNat = 184 := rfl
  have n240 : (240 : UInt64).toNat = 240 := rfl
  have n296 : (296 : UInt64).toNat = 296 := rfl
  have n352 : (352 : UInt64).toNat = 352 := rfl
  subst l4 l5 l6
  obtain ⟨x3, y3, m3⟩ := entry_at h3 w (by omega) (by omega)
  obtain ⟨x4, y4, m4⟩ := entry_at h4 w (by omega) (by omega)
  obtain ⟨x5, y5, m5⟩ := entry_at h5 w (by omega) (by omega)
  obtain ⟨x6, y6, m6⟩ := entry_at h6 w (by omega) (by omega)
  have p48 : b + 40 + 8 = b + 48 := by rw [UInt64.add_assoc]; rfl
  have p64 : b + 56 + 8 = b + 64 := by rw [UInt64.add_assoc]; rfl
  have p80 : b + 72 + 8 = b + 80 := by rw [UInt64.add_assoc]; rfl
  have p96 : b + 88 + 8 = b + 96 := by rw [UInt64.add_assoc]; rfl
  rw [p48] at y3; rw [p64] at y4; rw [p80] at y5; rw [p96] at y6
  -- each word stays over the entries written after it
  have later4 (o : UInt64) (l : o.toNat + 8 ≤ 56) (r : 40 ≤ o.toNat) : s3.readU64 (b + o) = s1.readU64 (b + o) :=
    word_stays w (by omega) fun p _ _ => m4 p (by omega) (by omega)
  have later5 (o : UInt64) (l : o.toNat + 8 ≤ 72) (r : 40 ≤ o.toNat) : s5.readU64 (b + o) = s3.readU64 (b + o) :=
    word_stays w (by omega) fun p _ _ => m5 p (by omega) (by omega)
  have later6 (o : UInt64) (l : o.toNat + 8 ≤ 88) (r : 40 ≤ o.toNat) : s7.readU64 (b + o) = s5.readU64 (b + o) :=
    word_stays w (by omega) fun p _ _ => m6 p (by omega) (by omega)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨x6, y6⟩, fun p out => ?_⟩
  · rw [later6 40 (by omega) (by omega), later5 40 (by omega) (by omega), later4 40 (by omega) (by omega)]; exact x3
  · rw [later6 48 (by omega) (by omega), later5 48 (by omega) (by omega), later4 48 (by omega) (by omega)]; exact y3
  · rw [later6 56 (by omega) (by omega), later5 56 (by omega) (by omega)]; exact x4
  · rw [later6 64 (by omega) (by omega), later5 64 (by omega) (by omega)]; exact y4
  · rw [later6 72 (by omega) (by omega)]; exact x5
  · rw [later6 80 (by omega) (by omega)]; exact y5
  · rw [m6 p (by omega) (by omega), m5 p (by omega) (by omega), m4 p (by omega) (by omega), m3 p (by omega) (by omega)]

/-- The end of the run: the header, then the call, which succeeded. -/
theorem call_at_end {b a0 a1 a2 a3 verifier : UInt64} {s t : SvmState} (h : callReadOnly b verifier 4 1 s = .ok () t)
    (w : b.toNat + 704 < 2 ^ 64) (data : s.mem (b + 688) = 4)
    (first : s.readU64 (b + 40) = a0 + 8 ∧ s.readU64 (b + 48) = 0) (second : s.readU64 (b + 56) = a1 + 8 ∧ s.readU64 (b + 64) = 0)
    (third : s.readU64 (b + 72) = a2 + 8 ∧ s.readU64 (b + 80) = 0) (fourth : s.readU64 (b + 88) = a3 + 8 ∧ s.readU64 (b + 96) = 0) :
    ∃ u, (∀ p : UInt64, (p.toNat < b.toNat ∨ b.toNat + 40 ≤ p.toNat) → u.mem p = s.mem p) ∧
      sysInvokeSignedC b (b + 184) 4 0 0 u = .ok 0 t ∧ Asked u b verifier a0 a1 a2 a3 := by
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
  refine ⟨u, fun p out => wh.mem p (by omega), call, head, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [wh.mem _ (by omega)]; exact data
  · rw [stays 40 (by decide) (by decide)]; exact first.1
  · rw [stays 48 (by decide) (by decide)]; exact first.2
  · rw [stays 56 (by decide) (by decide)]; exact second.1
  · rw [stays 64 (by decide) (by decide)]; exact second.2
  · rw [stays 72 (by decide) (by decide)]; exact third.1
  · rw [stays 80 (by decide) (by decide)]; exact third.2
  · rw [stays 88 (by decide) (by decide)]; exact fourth.1
  · rw [stays 96 (by decide) (by decide)]; exact fourth.2

/-- **A successful `assertEmptied` is one call of the program at position 2 with the accounts at positions 3 to 6.** -/
theorem assert_names {arr : UInt64} {s t : SvmState} (h : assertEmptied arr s = .ok () t) (low : s.stackSp.toNat ≤ arr.toNat)
    (high : arr.toNat + 56 ≤ 2 ^ 63) (room : 704 ≤ s.stackSp.toNat) (top : s.stackSp.toNat ≤ ACC_MEM_LO.toNat) :
    ∃ buf u, buf.toNat + 704 = s.stackSp.toNat ∧ (∀ p : UInt64, s.stackSp.toNat ≤ p.toNat → u.mem p = s.mem p) ∧
      sysInvokeSignedC buf (buf + 184) 4 0 0 u = .ok 0 t ∧
      Asked u buf (Acc s arr 2) (Acc s arr 3) (Acc s arr 4) (Acc s arr 5) (Acc s arr 6) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold assertEmptied at h
  obtain ⟨b, s0, al, h⟩ := bind_ok.mp h
  obtain ⟨e, -, m0⟩ := alloc_moved (top := s.stackSp.toNat) al (by decide) (by change 704 ≤ _; omega)
  change b.toNat + 704 = s.stackSp.toNat at e
  have w : b.toNat + 704 < 2 ^ 64 := by omega
  have word (i : UInt64) (l : i.toNat ≤ 6) : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by
    have : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
    rw [plus (by omega), this]
  have same (x : SvmState) (keeps : ∀ p : UInt64, s.stackSp.toNat ≤ p.toNat → x.mem p = s.mem p) (i : UInt64) (l : i.toNat ≤ 6) :
      x.readU64 (arr + 8 * i) = Acc s arr i := by
    have q := word i l
    exact read64_same (by omega) fun y a _ => keeps y (by omega)
  have k0 : ∀ p : UInt64, s.stackSp.toNat ≤ p.toNat → s0.mem p = s.mem p := fun p l => m0.mem p l (fun z => z)
  obtain ⟨a3, s1, l3, h⟩ := bind_ok.mp h
  obtain ⟨v3, q⟩ := load64_ok.mp l3
  rw [q] at h
  rw [same s0 k0 3 (by decide)] at v3
  obtain ⟨_, s2, r3, h⟩ := bind_ok.mp h
  have k2 : ∀ p : UInt64, s.stackSp.toNat ≤ p.toNat → s2.mem p = s.mem p := fun p l =>
    ((entry_at r3 w (by decide) (by decide)).2.2 p (.inr (by have : (40 : UInt64).toNat = 40 := rfl; omega))
      (.inr (by have : (184 : UInt64).toNat = 184 := rfl; omega))).trans (k0 p l)
  obtain ⟨a4, s3, l4, h⟩ := bind_ok.mp h
  obtain ⟨v4, q4⟩ := load64_ok.mp l4
  rw [q4] at h
  rw [same s2 k2 4 (by decide)] at v4
  obtain ⟨_, s4, r4, h⟩ := bind_ok.mp h
  have k4 : ∀ p : UInt64, s.stackSp.toNat ≤ p.toNat → s4.mem p = s.mem p := fun p l =>
    ((entry_at r4 w (by decide) (by decide)).2.2 p (.inr (by have : (56 : UInt64).toNat = 56 := rfl; omega))
      (.inr (by have : (240 : UInt64).toNat = 240 := rfl; omega))).trans (k2 p l)
  obtain ⟨a5, s5, l5, h⟩ := bind_ok.mp h
  obtain ⟨v5, q5⟩ := load64_ok.mp l5
  rw [q5] at h
  rw [same s4 k4 5 (by decide)] at v5
  obtain ⟨_, s6, r5, h⟩ := bind_ok.mp h
  have k6 : ∀ p : UInt64, s.stackSp.toNat ≤ p.toNat → s6.mem p = s.mem p := fun p l =>
    ((entry_at r5 w (by decide) (by decide)).2.2 p (.inr (by have : (72 : UInt64).toNat = 72 := rfl; omega))
      (.inr (by have : (296 : UInt64).toNat = 296 := rfl; omega))).trans (k4 p l)
  obtain ⟨a6, s7, l6, h⟩ := bind_ok.mp h
  obtain ⟨v6, q6⟩ := load64_ok.mp l6
  rw [q6] at h
  rw [same s6 k6 6 (by decide)] at v6
  obtain ⟨_, s8, r6, h⟩ := bind_ok.mp h
  obtain ⟨one, two, three, four, keeps⟩ := entries_written w r3 rfl r4 rfl r5 rfl r6
  have k8 : ∀ p : UInt64, s.stackSp.toNat ≤ p.toNat → s8.mem p = s.mem p := fun p l => (keeps p (.inr (by omega))).trans (k0 p l)
  obtain ⟨_, s9, d, h⟩ := bind_ok.mp h
  have q9 : s9 = s8.writeU8 (b + 688) 4 := store8_ok.mp d
  have far : (b + 688).toNat = b.toNat + 688 := plus (by simp; omega)
  have w9 : Wrote (b + 688).toNat 1 s8 s9 := q9 ▸ wrote8 s8
  have k9 : ∀ p : UInt64, s.stackSp.toNat ≤ p.toNat → s9.mem p = s.mem p := fun p l => (w9.mem p (by omega)).trans (k8 p l)
  obtain ⟨a2, s10, l2, h⟩ := bind_ok.mp h
  obtain ⟨v2, q2⟩ := load64_ok.mp l2
  rw [q2] at h
  rw [same s9 k9 2 (by decide)] at v2
  have nine (o : UInt64) (l : o.toNat + 8 ≤ 688) : s9.readU64 (b + o) = s8.readU64 (b + o) :=
    word_stays w (by omega) fun p _ _ => w9.mem p (by omega)
  obtain ⟨u, stays, call, asked⟩ := call_at_end (a0 := a3) (a1 := a4) (a2 := a5) (a3 := a6) h w (by rw [q9]; simp [SvmState.writeU8])
    ⟨(nine 40 (by decide)).trans one.1, (nine 48 (by decide)).trans one.2⟩ ⟨(nine 56 (by decide)).trans two.1, (nine 64 (by decide)).trans two.2⟩
    ⟨(nine 72 (by decide)).trans three.1, (nine 80 (by decide)).trans three.2⟩
    ⟨(nine 88 (by decide)).trans four.1, (nine 96 (by decide)).trans four.2⟩
  rw [v2, v3, v4, v5, v6] at asked
  exact ⟨b, u, e, fun p l => (stays p (.inr (by omega))).trans (k9 p l), call, asked⟩

/-! ### emptied_only_by_assertion, the Register's half: **mark_asks** -/

theorem writable_same {a : UInt64} {u : Unit} {s t : SvmState} (h : Register.requireWritable a s = .ok u t) : t = s := by
  unfold Register.requireWritable at h
  obtain ⟨_, x, h1, h2⟩ := bind_ok.mp h
  rw [(require_ok.mp h2).2]
  exact (writable_ok.mp h1).2

theorem bound_same {a key : UInt64} {u : Unit} {s t : SvmState} (h : bound a key s = .ok u t) :
    t = s ∧ readPubkey s (a + 8) = readPubkey s key := by
  unfold bound at h
  obtain ⟨c, x, h1, h2⟩ := bind_ok.mp h
  obtain ⟨e, q⟩ := (pubkeyEq_ok_iff ..).mp h1
  obtain ⟨z, r⟩ := require_ok.mp h2
  rw [e] at z
  exact ⟨by rw [r, q], of_decide_eq_true z⟩

theorem market_same {a slot program d : UInt64} {s t : SvmState} (h : marketOfSlot a slot program s = .ok d t) : t = s ∧ d = a + 88 := by
  unfold marketOfSlot at h
  obtain ⟨m, x, h1, h⟩ := bind_ok.mp h
  obtain ⟨x1, ed, -⟩ := record_ok h1
  rw [x1] at h
  obtain ⟨c, y, h2, h⟩ := bind_ok.mp h
  obtain ⟨-, q⟩ := (pubkeyEq_ok_iff ..).mp h2
  rw [q] at h
  obtain ⟨_, z, h3, h4⟩ := bind_ok.mp h
  rw [(require_ok.mp h3).2] at h4
  obtain ⟨e, r⟩ := pure_ok.mp h4
  exact ⟨r, e.trans ed⟩

theorem release_of_market {m release verifier program : UInt64} {u : Unit} {s t : SvmState} {top : Nat}
    (h : releaseOfMarket m release verifier program s = .ok u t) (room : 168 ≤ s.stackSp.toNat) (sp : s.stackSp.toNat ≤ top) (hi : top < 2 ^ 63) :
    Moved top 168 Nowhere s t ∧ readPubkey t (release + 8) = readPubkey t (m + Mkt.release) ∧
      t.readU8 (release + 88 + Rel.status) = statusActivated ∧ readPubkey t (verifier + 8) = readPubkey t (release + 88 + Rel.verifier) := by
  unfold releaseOfMarket at h
  obtain ⟨r, x, h1, h⟩ := bind_ok.mp h
  obtain ⟨er, -, moved⟩ := release_ok h1 room sp hi
  rw [er] at h
  obtain ⟨c1, y1, k1, h⟩ := bind_ok.mp h
  obtain ⟨e1, q1⟩ := (pubkeyEq_ok_iff ..).mp k1
  rw [q1] at h
  obtain ⟨_, y2, k2, h⟩ := bind_ok.mp h
  obtain ⟨z2, q2⟩ := require_ok.mp k2
  rw [q2] at h
  obtain ⟨st, y3, k3, h⟩ := bind_ok.mp h
  obtain ⟨e3, q3⟩ := load8_ok.mp k3
  rw [q3] at h
  obtain ⟨_, y4, k4, h⟩ := bind_ok.mp h
  obtain ⟨z4, q4⟩ := require_ok.mp k4
  rw [q4] at h
  obtain ⟨c5, y5, k5, h⟩ := bind_ok.mp h
  obtain ⟨e5, q5⟩ := (pubkeyEq_ok_iff ..).mp k5
  rw [q5] at h
  obtain ⟨z6, q6⟩ := require_ok.mp h
  rw [q6]
  rw [e1] at z2
  rw [e5] at z6
  exact ⟨moved, of_decide_eq_true z2, e3.symm.trans (eq_of_beq z4), of_decide_eq_true z6⟩

/-- What `markEmptied` does behind the flag: at most it clears the recommended market of the slot at `a`. -/
theorem recommendation_only {a k : UInt64} {u : Unit} {s t : SvmState} (w : a.toNat + 232 < 2 ^ 64)
    (h : (do if (← pubkeyEq (a + 200) k) then clearKey (a + 200)) s = .ok u t) :
    (∀ p : UInt64, p.toNat < a.toNat + 200 ∨ a.toNat + 232 ≤ p.toNat → t.mem p = s.mem p) ∧
      readPubkey t (a + 200) = if readPubkey s (a + 200) = readPubkey s k then Pubkey.zero else readPubkey s (a + 200) := by
  obtain ⟨c, x, h1, h⟩ := bind_ok.mp h
  obtain ⟨same, q⟩ := (pubkeyEq_ok_iff ..).mp h1
  rw [q, same] at h
  simp only [decide_eq_true_eq] at h
  split at h
  · have at_ (o : UInt64) (l : o.toNat ≤ 24) : (a + 200 + o).toNat = a.toNat + 200 + o.toNat := by
      have b : (a + 200).toNat = a.toNat + 200 := plus (by simp; omega)
      rw [plus (by omega), b]
    have e0 := at_ 0 (by decide)
    have e8 := at_ 8 (by decide)
    have e16 := at_ 16 (by decide)
    have e24 := at_ 24 (by decide)
    simp only [show (0 : UInt64).toNat = 0 from rfl, show (8 : UInt64).toNat = 8 from rfl,
      show (16 : UInt64).toNat = 16 from rfl, show (24 : UInt64).toNat = 24 from rfl] at e0 e8 e16 e24
    unfold clearKey at h
    obtain ⟨_, s1, h1, h⟩ := bind_ok.mp h
    obtain ⟨_, s2, h2, h⟩ := bind_ok.mp h
    obtain ⟨_, s3, h3, h⟩ := bind_ok.mp h
    have w1 := store64_ok.mp h1 ▸ wrote64 s (p := a + 200 + 0) (v := 0) (by omega)
    have w2 := store64_ok.mp h2 ▸ wrote64 s1 (p := a + 200 + 8) (v := 0) (by omega)
    have w3 := store64_ok.mp h3 ▸ wrote64 s2 (p := a + 200 + 16) (v := 0) (by omega)
    have w4 := store64_ok.mp h ▸ wrote64 s3 (p := a + 200 + 24) (v := 0) (by omega)
    have r1 : s1.readU64 (a + 200 + 0) = 0 := by rw [store64_ok.mp h1]; exact SvmState.readU64_writeU64_same ..
    have r2 : s2.readU64 (a + 200 + 8) = 0 := by rw [store64_ok.mp h2]; exact SvmState.readU64_writeU64_same ..
    have r3 : s3.readU64 (a + 200 + 16) = 0 := by rw [store64_ok.mp h3]; exact SvmState.readU64_writeU64_same ..
    have r4 : t.readU64 (a + 200 + 24) = 0 := by rw [store64_ok.mp h]; exact SvmState.readU64_writeU64_same ..
    refine ⟨fun p out => ?_, ?_⟩
    · rw [w4.mem p (by omega), w3.mem p (by omega), w2.mem p (by omega), w1.mem p (by omega)]
    · rw [ite_eq_left (by assumption)]
      rw [← w2.r64 (by omega) (by omega), ← w3.r64 (by omega) (by omega), ← w4.r64 (by omega) (by omega), UInt64.add_zero] at r1
      rw [← w3.r64 (by omega) (by omega), ← w4.r64 (by omega) (by omega)] at r2
      rw [← w4.r64 (by omega) (by omega)] at r3
      unfold readPubkey
      rw [r1, r2, r3, r4]; rfl
  · rw [(pure_ok.mp h).2]; exact ⟨fun _ _ => rfl, (ite_eq_right (by assumption)).symm⟩

/-- **A successful `markEmptied` asked the program that the market's release names as its Verifier, about that release,
    that market, its pool and its share mint: the accounts at positions 3 to 6 carry the keys that the record at
    position 1 names, and the call hands on exactly these accounts.** At the call every byte from the stack pointer of the entry on
    is still that of the entry. The flag is written after the call succeeded. Behind it the recommendation in the account at
    position 0 becomes zero if it is the key of the market in the state `x` with the flag, and stays if not. Nothing else is
    written after the flag, and at the end the flag is 1. -/
theorem mark_asks {arr program : UInt64} {u : Unit} {s t : SvmState} (h : markEmptied arr program s = .ok u t)
    (i : Input s arr 7) (room : 2048 ≤ s.stackSp.toNat) :
    (readPubkey s (Acc s arr 3 + 8) = readPubkey s (Acc s arr 1 + 88 + Mkt.release) ∧
      s.readU8 (Acc s arr 3 + 88 + Rel.status) = statusActivated ∧
      readPubkey s (Acc s arr 2 + 8) = readPubkey s (Acc s arr 3 + 88 + Rel.verifier) ∧
      readPubkey s (Acc s arr 4 + 8) = readPubkey s (Acc s arr 1 + 88 + Mkt.market) ∧
      readPubkey s (Acc s arr 5 + 8) = readPubkey s (Acc s arr 1 + 88 + Mkt.pool) ∧
      readPubkey s (Acc s arr 6 + 8) = readPubkey s (Acc s arr 1 + 88 + Mkt.shareMint)) ∧
    ∃ buf v w x, (∀ p : UInt64, s.stackSp.toNat ≤ p.toNat → v.mem p = s.mem p) ∧
      sysInvokeSignedC buf (buf + 184) 4 0 0 v = .ok 0 w ∧
      Asked v buf (Acc s arr 2) (Acc s arr 3) (Acc s arr 4) (Acc s arr 5) (Acc s arr 6) ∧
      storeU8 (Acc s arr 1 + 88) Mkt.emptied 1 w = .ok () x ∧
      (∀ p : UInt64, p.toNat < (Acc s arr 0).toNat + 200 ∨ (Acc s arr 0).toNat + 232 ≤ p.toNat → t.mem p = x.mem p) ∧
      (readPubkey t (Acc s arr 0 + 200) = if readPubkey x (Acc s arr 0 + 200) = readPubkey x (Acc s arr 1 + 8) then Pubkey.zero
        else readPubkey x (Acc s arr 0 + 200)) ∧
      t.readU8 (Acc s arr 1 + 88 + Mkt.emptied) = 1 := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have low := i.low
  have high := i.high
  have top : s.stackSp.toNat ≤ ACC_MEM_LO.toNat := by omega
  unfold markEmptied at h
  -- the checks up to the market's record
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
  obtain ⟨v0, q5⟩ := load64_ok.mp l5
  rw [q5] at h
  obtain ⟨d, x6, l6, h⟩ := bind_ok.mp h
  obtain ⟨ed, -, m1⟩ := slot_ok (top := s.stackSp.toNat) l6 (by omega) (Nat.le_refl _) (by omega)
  obtain ⟨m, x7, l7, h⟩ := bind_ok.mp h
  obtain ⟨q7, em⟩ := market_same l7
  rw [q7] at h
  -- every word from `s.stackSp` on is as it was
  have word (j : UInt64) (l : j.toNat < 7) : (arr + 8 * j).toNat = arr.toNat + 8 * j.toNat := by
    have : (8 * j).toNat = 8 * j.toNat := by rw [UInt64.toNat_mul]; simp; omega
    rw [plus (by omega), this]
  have listed {k : Nat} {y : SvmState} (mv : Moved s.stackSp.toNat k Nowhere s y) (j : UInt64) (l : j.toNat < 7) :
      y.readU64 (arr + 8 * j) = Acc s arr j := by
    have q := word j l
    exact mv.r64 (by omega) (by omega) (fun _ _ _ z => z)
  have market1 : m = Acc s arr 1 + 88 := by rw [em, v1]
  obtain ⟨_, x8, l8, h⟩ := bind_ok.mp h
  obtain ⟨-, q8⟩ := load8_ok.mp l8
  rw [q8] at h
  obtain ⟨_, x9, l9, h⟩ := bind_ok.mp h
  rw [(require_ok.mp l9).2] at h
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
  obtain ⟨a6, x17, l17, h⟩ := bind_ok.mp h
  obtain ⟨v6, q17⟩ := load64_ok.mp l17
  rw [q17] at h
  rw [listed both 6 (by decide)] at v6
  obtain ⟨_, x18, l18, h⟩ := bind_ok.mp h
  obtain ⟨q18, mint6⟩ := bound_same l18
  rw [q18] at h
  -- the assertion, then the flag
  obtain ⟨_, w, asked, h⟩ := bind_ok.mp h
  obtain ⟨_, x, written, h⟩ := bind_ok.mp h
  have r3 := both.room
  have r4 := both.low
  have stays (j : UInt64) (l : j.toNat < 7) : x12.readU64 (arr + 8 * j) = Acc s arr j := listed both j l
  have w0 := word 2 (by decide)
  obtain ⟨buf, v, -, still, call, list⟩ := assert_names asked (by have : (7 : Nat) * 8 = 56 := rfl; omega) (by omega) (by omega) (by omega)
  have at' (j : UInt64) (l : j.toNat < 7) : Acc x12 arr j = Acc s arr j := stays j l
  rw [at' 2 (by decide), at' 3 (by decide), at' 4 (by decide), at' 5 (by decide), at' 6 (by decide)] at list
  -- a key in an account is the same before the run and at the checks
  have key (j o : UInt64) (l : j.toNat < 7) (small : o.toNat ≤ 1024) : readPubkey x12 (Acc s arr j + o) = readPubkey s (Acc s arr j + o) := by
    have a := i.acc j l
    have a1 := a.1
    have a2 := a.2
    have e : (Acc s arr j + o).toNat = (Acc s arr j).toNat + o.toNat := plus (by unfold RegisterHandlers.Acc; omega)
    exact both.key (by unfold RegisterHandlers.Acc at e ⊢; omega) (by unfold RegisterHandlers.Acc at e ⊢; omega) (fun _ _ _ z => z)
  have inner (j o p : UInt64) (l : j.toNat < 7) (small : (o + p).toNat ≤ 1024) :
      readPubkey x12 (Acc s arr j + o + p) = readPubkey s (Acc s arr j + o + p) := by
    rw [UInt64.add_assoc]; exact key j (o + p) l small
  have byte : x12.readU8 (Acc s arr 3 + 88 + Rel.status) = s.readU8 (Acc s arr 3 + 88 + Rel.status) := by
    have a := i.acc 3 (by decide)
    have a1 := a.1
    have a2 := a.2
    rw [UInt64.add_assoc]
    have e : (Acc s arr 3 + (88 + Rel.status)).toNat = (Acc s arr 3).toNat + 113 := plus (by unfold RegisterHandlers.Acc; change _ + 113 < _; omega)
    exact both.r8 (by unfold RegisterHandlers.Acc at e ⊢; omega) (fun z => z)
  rw [v3, market1] at rel
  rw [v3] at status ver
  rw [v2] at ver
  rw [v4, market1] at market4
  rw [v5, market1] at pool5
  rw [v6, market1] at mint6
  rw [key 3 8 (by decide) (by decide), inner 1 88 Mkt.release (by decide) (by decide)] at rel
  rw [byte] at status
  rw [key 2 8 (by decide) (by decide), inner 3 88 Rel.verifier (by decide) (by decide)] at ver
  rw [key 4 8 (by decide) (by decide), inner 1 88 Mkt.market (by decide) (by decide)] at market4
  rw [key 5 8 (by decide) (by decide), inner 1 88 Mkt.pool (by decide) (by decide)] at pool5
  rw [key 6 8 (by decide) (by decide), inner 1 88 Mkt.shareMint (by decide) (by decide)] at mint6
  rw [market1] at written
  have a0 := i.acc 0 (by decide)
  have a1 := i.acc 1 (by decide)
  have slot : d + Slot.recommended = Acc s arr 0 + 200 := by
    rw [ed, v0, UInt64.add_assoc]; rfl
  rw [show AccountView.keyPtr market = Acc s arr 1 + 8 from congrArg (· + 8) v1] at h
  obtain ⟨rest, now⟩ := recommendation_only (a := Acc s arr 0) (by unfold RegisterHandlers.Acc; have := a0.2; omega) (slot ▸ h)
  refine ⟨⟨rel, status, ver, market4, pool5, mint6⟩, buf, v, w, x,
    fun p l => (still p (Nat.le_trans both.low l)).trans (both.mem p l fun z => z), call, list, written, rest, now, ?_⟩
  have e : (Acc s arr 1 + 88 + Mkt.emptied).toNat = (Acc s arr 1).toNat + 100 := by
    rw [UInt64.add_assoc]; exact plus (by unfold RegisterHandlers.Acc; have := a1.2; change _ + 100 < _; omega)
  have far : (Acc s arr 1 + 88 + Mkt.emptied).toNat < (Acc s arr 0).toNat + 200 ∨
      (Acc s arr 0).toNat + 232 ≤ (Acc s arr 1 + 88 + Mkt.emptied).toNat := by
    rcases i.apart 0 1 (by decide) (by decide) with same | q | q
    · left; rw [e]; unfold RegisterHandlers.Acc; rw [same]; omega
    · right; rw [e]; unfold RegisterHandlers.Acc; unfold extent at q; omega
    · left; rw [e]; unfold RegisterHandlers.Acc; unfold extent at q; omega
  change t.mem _ = 1
  rw [rest _ far, store8_ok.mp written]
  simp [SvmState.writeU8]

end PerpUpG0004.RegisterEmptied
