/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  `Graduate` and `ReserveMarket` from the entry of their functions. The layout that `GraduationMoney` and
  `ReservationProofs` ask for in a state inside the run (`Entered`, `Ten`) is derived here from the layout at the entry.

  Called programs are not modelled. What their calls leave alone follows from the runtime (`CallFrame.call_outside`), if
  the runtime's windows for the data they write end in the room that the loader gave it (`RunFits`, `CallsFit`).
-/
import PerpUpG0004.ReservationProofs

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.EntryProofs

open LeanSVM LeanSVM.CPI LeanSVM.Math LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment
  PerpUpG0004.Wrapper PerpUpG0004.CallFrame PerpUpG0004.GraduationMoney PerpUpG0004.ReservationProofs
open PerpUpG0004.GraduationProofs hiding later

/-! ### Steps that only read, and steps that call nobody -/

/-- Shows that the functions named only read, from what is known of their steps. -/
macro "mere_reads" " [" ds:ident,* "]" : tactic =>
  `(tactic| (unfold $[$ds]*; repeat' (first | with_reducible refine @reads_bind _ _ _ _ ?_ (fun _ => ?_) | infer_instance | split)))

/-- Shows that the functions named call nobody, from what is known of their steps. -/
macro "mere_silent" " [" ds:ident,* "]" : tactic =>
  `(tactic| (unfold $[$ds]*; repeat' (first | with_reducible refine @silent_bind _ _ _ _ ?_ (fun _ => ?_) | infer_instance | split)))

instance (a i : UInt64) : Reads (Wrapper.acc a i) := by mere_reads [Wrapper.acc]
instance (a i : UInt64) : Reads (Wrapper.keyAt a i) := by mere_reads [Wrapper.keyAt]
instance (a i : UInt64) : Reads (Wrapper.dataAt a i) := by mere_reads [Wrapper.dataAt]
instance (p a b c d : UInt64) : Reads (keyIs p a b c d) := ⟨fun _ _ _ h => keyIs_same h⟩
instance (p : UInt64) : Reads (systemKey p) := by mere_reads [systemKey]
instance (a k e : UInt64) : Reads (requireKey a k e) := by mere_reads [requireKey]
instance (a : UInt64) : Reads (Wrapper.requireWritable a) := by mere_reads [Wrapper.requireWritable]
instance (a : UInt64) : Reads (absent a) := by mere_reads [absent]
instance (a b d : UInt64) : Reads (mulDiv64 a b d) := ⟨fun _ _ _ h => (mul_ok h).2⟩
instance (p d : UInt64) : Reads (Policy.marketCeiling p d) := ⟨fun _ _ _ h => (ceiling_ok h).2⟩
instance (d a n : UInt64) : Reads (checkFunding d a n) := ⟨fun _ _ _ h => funding_reads h⟩
instance (arr : UInt64) : Reads (checkFixed arr) := by mere_reads [checkFixed]
instance (arr c p : UInt64) : Reads (checkRelease arr c p) := by mere_reads [checkRelease]
instance (arr d : UInt64) : Reads (checkFundings arr d) := by mere_reads [checkFundings, checkTokenFunding]
instance (arr : UInt64) : Reads (checkReserveFixed arr) := by mere_reads [checkReserveFixed]
instance (arr p : UInt64) : Reads (checkReserveCurve arr p) := by mere_reads [checkReserveCurve]
instance (arr c : UInt64) : Reads (reservedCeiling arr c) := by mere_reads [reservedCeiling]

instance (p a b c d : UInt64) : Silent (keyIs p a b c d) := by mere_silent [keyIs]
instance (p : UInt64) : Silent (systemKey p) := by mere_silent [systemKey]
instance (a k e : UInt64) : Silent (requireKey a k e) := by mere_silent [requireKey]
instance (a : UInt64) : Silent (Wrapper.requireWritable a) := by mere_silent [Wrapper.requireWritable]
instance (a : UInt64) : Silent (absent a) := by mere_silent [absent]
instance (a b d : UInt64) : Silent (mulDiv64 a b d) :=
  ⟨fun _ _ => by rw [mulDiv64_eval, mulDiv64_eval]; split <;> rfl, fun _ _ _ h => by rw [(mul_ok h).2]⟩
instance (p d : UInt64) : Silent (Policy.marketCeiling p d) := by mere_silent [Policy.marketCeiling]
instance (a b n : UInt64) : Silent (fundTarget a b n) := by mere_silent [fundTarget]
instance (d a n : UInt64) : Silent (checkFunding d a n) := by mere_silent [checkFunding]
instance (arr : UInt64) : Silent (checkFixed arr) := by mere_silent [checkFixed]
instance (arr : UInt64) : Silent (curveRecord arr) := by mere_silent [curveRecord]
instance (arr c p : UInt64) : Silent (checkRelease arr c p) := by mere_silent [checkRelease]
instance (arr d : UInt64) : Silent (checkFundings arr d) := by mere_silent [checkFundings, checkTokenFunding]
instance (s n p t : UInt64) : Silent (seedsDiff s n p t) := by mere_silent [seedsDiff]
instance (k y p t : UInt64) : Silent (addressDiff k y p t) := by mere_silent [addressDiff]
instance (c a : UInt64) (t : UInt32) (b : UInt64) : Silent (Wrapper.checkOwned c a t b) := by mere_silent [Wrapper.checkOwned]
instance (c a : UInt64) (t : UInt32) (b : UInt64) : Silent (numberedDiff c a t b) := by mere_silent [numberedDiff]
instance (c a : UInt64) : Silent (checkPool c a) := by mere_silent [checkPool]
instance (c a : UInt64) : Silent (checkMatcher c a) := by mere_silent [checkMatcher]
instance (c : UInt64) : Silent (deriveReward c) := by mere_silent [deriveReward]
instance (c : UInt64) : Silent (checkAddresses c) := by mere_silent [checkAddresses]
instance (c a k : UInt64) : Silent (checkReservation c a k) := by mere_silent [checkReservation]
instance (a c k v : UInt64) : Silent (readEvidence a c k v) := by mere_silent [readEvidence]
instance (a c v : UInt64) : Silent (deriveCapacity a c v) := by mere_silent [deriveCapacity]
instance (arr : UInt64) : Silent (checkReserveFixed arr) := by mere_silent [checkReserveFixed]
instance (arr p : UInt64) : Silent (checkReserveCurve arr p) := by mere_silent [checkReserveCurve]
instance (arr c : UInt64) : Silent (reservedCeiling arr c) := by mere_silent [reservedCeiling]
instance (t : UInt32) (k p o : UInt64) : Silent (findPair t k p o) := by mere_silent [findPair]
instance (t : UInt32) (k p n o : UInt64) : Silent (findNumbered t k p n o) := by mere_silent [findNumbered]
instance (c p o : UInt64) : Silent (findPool c p o) := by mere_silent [findPool]
instance (p a b c d : UInt64) : Silent (storeKey p a b c d) := by mere_silent [storeKey]
instance (c p k : UInt64) : Silent (derivePool c p k) := by mere_silent [derivePool]
instance (a p k : UInt64) : Silent (checkReserveAddresses a p k) := by mere_silent [checkReserveAddresses]

/-- Leaves out the next step, which only reads. -/
macro "past " h:ident : tactic =>
  `(tactic|
    (have next := bind_ok.mp $h
     clear $h
     obtain ⟨_, _, e, $h:ident⟩ := next
     rw [reads e] at $h:ident
     clear e))

/-- Takes the next step: names what it returns, the state after it and its equation. -/
macro "take_step " x:ident u:ident e:ident " at " h:ident : tactic =>
  `(tactic| (have next := bind_ok.mp $h; clear $h; obtain ⟨$x:ident, $u:ident, $e:ident, $h:ident⟩ := next))

/-! ### Writes into the stack in use -/

/-- `t` came from `s` without a call, by writing to at most `k` bytes of new stack and to addresses in `A`. -/
structure Writes (A : Nat → Prop) (k : Nat) (s t : SvmState) : Prop where
  mem : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → ¬ A a.toNat → t.mem a = s.mem a
  low : t.stackSp.toNat ≤ s.stackSp.toNat
  room : s.stackSp.toNat ≤ t.stackSp.toNat + k
  calls : t.cpiTrace = s.cpiTrace

theorem Writes.refl (A : Nat → Prop) (s : SvmState) : Writes A 0 s s := ⟨fun _ _ _ => rfl, Nat.le_refl _, Nat.le_refl _, rfl⟩

theorem Writes.of_uses {A : Nat → Prop} {k : Nat} {s t : SvmState} (u : Uses k s t) : Writes A k s t :=
  ⟨fun a h _ => u.mem a h, u.low, u.room, u.calls⟩

theorem Writes.trans {A : Nat → Prop} {j k : Nat} {s t u : SvmState} (a : Writes A j s t) (b : Writes A k t u) : Writes A (j + k) s u :=
  ⟨fun x h n => (b.mem x (Nat.le_trans a.low h) n).trans (a.mem x h n), Nat.le_trans b.low a.low,
    by have := a.room; have := b.room; omega, b.calls.trans a.calls⟩

theorem Writes.more {A : Nat → Prop} {j k : Nat} {s t : SvmState} (a : Writes A j s t) (h : j ≤ k) : Writes A k s t :=
  { a with room := Nat.le_trans a.room (by omega) }

theorem Writes.mono {A B : Nat → Prop} {k : Nat} {s t : SvmState} (a : Writes A k s t) (h : ∀ x, A x → B x) : Writes B k s t :=
  { a with mem := fun x l n => a.mem x l fun z => n (h _ z) }

/-- A write into `A`, or into stack that `s` did not use. -/
theorem Writes.wrote {A : Nat → Prop} {k p n : Nat} {s t u : SvmState} (a : Writes A k s t) (w : Wrote p n t u)
    (h : ∀ x, p ≤ x → x < p + n → x < s.stackSp.toNat ∨ A x) : Writes A k s u :=
  ⟨fun x l q => (w.mem x (by
      by_cases c : x.toNat < p ∨ p + n ≤ x.toNat
      · exact c
      · exact ((h x.toNat (by omega) (by omega)).elim (fun z => absurd z (by omega)) (fun z => absurd z q)))).trans (a.mem x l q),
    by rw [w.sp]; exact a.low, by rw [w.sp]; exact a.room, w.calls.trans a.calls⟩

/-- Everything written lies below the stack that `s` used. -/
theorem Writes.uses {A : Nat → Prop} {k : Nat} {s t : SvmState} (a : Writes A k s t) (h : ∀ x, A x → x < s.stackSp.toNat) : Uses k s t :=
  ⟨fun x l => a.mem x l fun z => absurd (h _ z) (by omega), a.low, a.room, a.calls⟩

theorem Writes.r64 {A : Nat → Prop} {k : Nat} {s t : SvmState} (a : Writes A k s t) {p : UInt64} (h : s.stackSp.toNat ≤ p.toNat)
    (n : ∀ x, p.toNat ≤ x → x < p.toNat + 8 → ¬ A x) (w : p.toNat + 8 ≤ 2 ^ 64) : t.readU64 p = s.readU64 p :=
  read64_same w fun x l r => a.mem x (by omega) (n _ l r)

/-! ### The checks before the first account is created -/

theorem seeds_diff_wrote {p n program target v : UInt64} {s t : SvmState} (h : seedsDiff p n program target s = .ok v t)
    (hn : n.toNat ≤ 3) (w : p.toNat + 184 < 2 ^ 64) : Wrote p.toNat 184 s t := by
  unfold seedsDiff at h
  have n1 : (n + 1).toNat = n.toNat + 1 := plus (by simp; omega)
  have n2 : (n + 2).toNat = n.toNat + 2 := plus (by simp; omega)
  take_step _x a1 h1 at h
  obtain rfl := store64_ok.mp h1
  take_step _x a2 h2 at h
  obtain rfl := store64_ok.mp h2
  take_step _x a3 h3 at h
  obtain rfl := store32_ok.mp h3
  take_step _x a4 h4 at h
  obtain rfl := store8_ok.mp h4
  take_step _x a5 h5 at h
  take_step _x a6 h6 at h
  take_step _x a7 h7 at h
  take_step rc a8 h8 at h
  have whole := ((((((in64 (o := 8) (by decide) w).also (in64 (o := 16) (by decide) w)).also ((in32 (o := 24) (by decide) w).also
    (in8 (o := 28) (by decide) w))).also (part_wrote h5 (by simp; omega) w)).also (part_wrote h6 (by simp; omega) w)).also
      (part_wrote h7 (by simp; omega) w)).also (in_sha (o := 144) h8 (by decide) w)
  past h
  past h
  split at h
  · obtain ⟨-, rfl⟩ := pure_ok.mp h; exact whole
  · obtain ⟨-, rfl⟩ := pure_ok.mp h; exact whole

theorem seed_block : seedBlock.toNat = 184 := rfl

theorem address_uses {packed key program target v : UInt64} {s t : SvmState} (h : addressDiff packed key program target s = .ok v t)
    (room : 184 ≤ s.stackSp.toNat) : Uses 184 s t := by
  unfold addressDiff at h
  take_step p a al at h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  rw [seed_block] at e us
  have top := s.stackSp.toNat_lt
  by_cases z : p.toNat + 184 < 2 ^ 64
  · obtain ⟨_, b, h1, h2⟩ := bind_ok.mp h
    exact (us.wrote (seed_start_wrote h1 (by omega)) (by omega)).wrote (seeds_diff_wrote h2 (by decide) z) (by omega)
  · omega

/-- `target` is unused: its data is empty. -/
theorem absent_ok {a : UInt64} {o : Bool} {e : UInt64} {u : Unit} {s t v : SvmState} (h1 : absent a s = .ok o t)
    (h2 : SolanaM.require o e t = .ok u v) : s.readU64 (a + 80) = 0 ∧ v = s := by
  obtain ⟨yes, rfl⟩ := require_ok.mp h2
  have same := reads h1
  subst same
  unfold absent at h1
  obtain ⟨len, b, q, h⟩ := bind_ok.mp h1
  obtain ⟨el, rfl⟩ := len_ok.mp q
  take_step own b' q' at h
  obtain ⟨eo, -⟩ := pure_ok.mp h
  rw [yes] at eo
  have := (Bool.and_eq_true _ _).mp eo.symm
  exact ⟨el ▸ eq_of_beq this.1, rfl⟩

theorem owned_uses {ctx target bump : UInt64} {tag : UInt32} {u : Unit} {s t : SvmState} (h : Wrapper.checkOwned ctx target tag bump s = .ok u t)
    (room : 184 ≤ s.stackSp.toNat) : Uses 184 s t ∧ t.readU64 (target + 80) = 0 := by
  unfold Wrapper.checkOwned at h
  past h
  past h
  past h
  past h
  past h
  take_step _x a h1 at h
  past h
  obtain ⟨o, b, h2, h3⟩ := bind_ok.mp h
  obtain ⟨z, rfl⟩ := absent_ok h2 h3
  exact ⟨address_uses h1 room, z⟩

theorem numbered_uses {ctx target bump v : UInt64} {tag : UInt32} {s t : SvmState} (h : numberedDiff ctx target tag bump s = .ok v t)
    (room : 184 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : Uses 184 s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold numberedDiff at h
  take_step p a al at h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  rw [seed_block] at e us
  take_step _x b h1 at h
  past h
  exact (us.wrote (numbered_seeds_wrote h1 (by omega)) (by omega)).wrote (seeds_diff_wrote h (by decide) (by omega)) (by omega)

theorem pool_seeds_wrote {p ctx : UInt64} {u : Unit} {s t : SvmState} (h : poolSeeds p ctx s = .ok u t) (w : p.toNat + 144 < 2 ^ 64) :
    Wrote p.toNat 144 s t := by
  unfold poolSeeds at h
  past h
  past h
  past h
  obtain ⟨_, _, h1, h2⟩ := bind_ok.mp h
  exact (seed_start_wrote h1 w).also (part_wrote h2 (by decide) w)

theorem pool_uses {ctx target : UInt64} {u : Unit} {s t : SvmState} (h : checkPool ctx target s = .ok u t)
    (room : 184 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : Uses 184 s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold checkPool at h
  take_step p a al at h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  rw [seed_block] at e us
  take_step _x b h1 at h
  past h
  take_step _x c h2 at h
  past h
  past h
  rw [reads h]
  exact (us.wrote (pool_seeds_wrote h1 (by omega)) (by omega)).wrote (seeds_diff_wrote h2 (by decide) (by omega)) (by omega)

theorem matcher_uses {ctx target : UInt64} {u : Unit} {s t : SvmState} (h : checkMatcher ctx target s = .ok u t)
    (room : 184 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : Uses 184 s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold checkMatcher at h
  take_step p a al at h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  rw [seed_block] at e us
  take_step _x b h1 at h
  past h
  take_step _x c h2 at h
  past h
  past h
  rw [reads h]
  exact (us.wrote (matcher_seeds_wrote h1 (by omega)) (by omega)).wrote (seeds_diff_wrote h2 (by decide) (by omega)) (by omega)

/-- The bytes of the program's block for the reward address. -/
abbrev Reward (ctx : UInt64) (x : Nat) : Prop := ctx.toNat + 32 ≤ x ∧ x < ctx.toNat + 64

theorem reward_writes {ctx : UInt64} {u : Unit} {s t : SvmState} (h : deriveReward ctx s = .ok u t)
    (room : 184 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (high : ctx.toNat + 64 ≤ ACC_MEM_LO.toNat) :
    Writes (Reward ctx) 184 s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold deriveReward at h
  take_step p a al at h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  rw [seed_block] at e us
  past h
  past h
  past h
  past h
  take_step _x b h1 at h
  past h
  take_step _x c h2 at h
  have all := (us.wrote (seed_start_wrote h1 (by omega)) (by omega)).wrote (seeds_diff_wrote h2 (by decide) (by omega)) (by omega)
  have e32 : (ctx + Ctx.reward).toNat = ctx.toNat + 32 := plus (show ctx.toNat + 32 < _ by omega)
  rw [← UInt64.add_zero (ctx + Ctx.reward)] at h
  have w := copy_wrote h (n := 32) (by decide) (by omega)
  exact (Writes.of_uses all).wrote w fun x l r => Or.inr ⟨by omega, by omega⟩

/-- The checks of the addresses write to new stack and to the program's word for the reward address, and have found the two
    receivers unused. -/
theorem addresses_writes {ctx arr : UInt64} {u : Unit} {s t : SvmState} (b : Blocks s ctx arr) (a : Accounts s arr)
    (above : ctx.toNat + 64 ≤ arr.toNat) (room : 3000 ≤ s.stackSp.toNat) (h : checkAddresses ctx s = .ok u t) :
    Writes (Reward ctx) 2392 s t ∧ s.readU64 (s.readU64 (arr + 8 * 8) + 80) = 0 ∧ s.readU64 (s.readU64 (arr + 8 * 19) + 80) = 0 := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := b.top
  have high := b.high
  have word {k : Nat} {v : SvmState} (w : Writes (Reward ctx) k s v) (i : UInt64) (li : i.toNat < 30) :
      v.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := by
    have at_ := slot a.input i li
    have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have e2 : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by have := a.input.high; rw [plus (by omega), e1]
    exact w.r64 at_.1 (fun x l _ z => by have := z.2; omega) (by omega)
  have size {k : Nat} {v : SvmState} (w : Writes (Reward ctx) k s v) (i : UInt64) (li : i.toNat < 30) :
      v.readU64 (s.readU64 (arr + 8 * i) + 80) = s.readU64 (s.readU64 (arr + 8 * i) + 80) := by
    have ai := a.input.acc i li
    have a1 := ai.1; have a2 := ai.2
    have e : (s.readU64 (arr + 8 * i) + 80).toNat = (s.readU64 (arr + 8 * i)).toNat + 80 := plus (by simp; omega)
    exact w.r64 (by omega) (fun x l _ z => by have := z.2; omega) (by omega)
  have grow {k : Nat} {v x : SvmState} (w : Writes (Reward ctx) k s v) (n : Uses 184 v x) : Writes (Reward ctx) (k + 184) s x :=
    w.trans (.of_uses n)
  unfold checkAddresses at h
  take_step list v0 q at h
  obtain ⟨el, rfl⟩ := load64_ok.mp q
  rw [b.list] at el
  subst el
  past h
  take_step _x v1 h1 at h
  have w1 := grow (.refl _ _) (pool_uses h1 (by omega) top)
  have r1 := w1.room; have l1 := w1.low
  take_step a8 v q at h
  obtain ⟨e8, rfl⟩ := acc_ok.mp q
  take_step _x v2 h2 at h
  obtain ⟨u2, z8⟩ := owned_uses h2 (by omega)
  have w2 := grow w1 u2
  have r2 := w2.room; have l2 := w2.low
  past h
  take_step _x v3 h3 at h
  have w3 := grow w2 (numbered_uses h3 (by omega) (by omega))
  have r3 := w3.room; have l3 := w3.low
  past h
  past h
  take_step _x v4 h4 at h
  have w4 := grow w3 (numbered_uses h4 (by omega) (by omega))
  have r4 := w4.room; have l4 := w4.low
  past h
  past h
  past h
  past h
  past h
  past h
  past h
  past h
  past h
  take_step _x v5 h5 at h
  have w5 := grow w4 (address_uses h5 (by omega))
  have r5 := w5.room; have l5 := w5.low
  past h
  take_step _x v6 h6 at h
  have w6 := w5.trans (reward_writes h6 (by omega) (by omega) high)
  have r6 := w6.room; have l6 := w6.low
  past h
  take_step _x v7 h7 at h
  have w7 := grow w6 (owned_uses h7 (by omega)).1
  have r7 := w7.room; have l7 := w7.low
  past h
  take_step _x v8 h8 at h
  have w8 := grow w7 (matcher_uses h8 (by omega) (by omega))
  have r8 := w8.room; have l8 := w8.low
  past h
  take_step _x v9 h9 at h
  have w9 := grow w8 (owned_uses h9 (by omega)).1
  have r9 := w9.room; have l9 := w9.low
  past h
  take_step _x v10 h10 at h
  have w10 := grow w9 (owned_uses h10 (by omega)).1
  have r10 := w10.room; have l10 := w10.low
  past h
  take_step _x v11 h11 at h
  have w11 := grow w10 (owned_uses h11 (by omega)).1
  have r11 := w11.room; have l11 := w11.low
  take_step a19 v q at h
  obtain ⟨e19, rfl⟩ := acc_ok.mp q
  obtain ⟨u12, z19⟩ := owned_uses h (by omega)
  have w12 := grow w11 u12
  rw [e8, word w1 8 (by decide), size w2 8 (by decide)] at z8
  rw [e19, word w11 19 (by decide), size w12 19 (by decide)] at z19
  exact ⟨w12.more (by omega), z8, z19⟩

/-- The bytes of the block `values`. -/
abbrev Values (values : UInt64) (x : Nat) : Prop := values.toNat ≤ x ∧ x < values.toNat + 56

theorem evidence_writes {arr c clock values : UInt64} {u : Unit} {s t : SvmState} (h : readEvidence arr c clock values s = .ok u t)
    (w : values.toNat + 56 < 2 ^ 64) : Wrote values.toNat 56 s t := by
  unfold readEvidence at h
  repeat past h
  obtain ⟨_, v, h1, h2⟩ := bind_ok.mp h
  obtain rfl := store64_ok.mp h1
  obtain rfl := store64_ok.mp h2
  exact (in64 (o := Val.price) (by decide) w).also (in64 (o := Val.depth) (by decide) w)

theorem capacity_writes {arr c values : UInt64} {u : Unit} {s t : SvmState} (h : deriveCapacity arr c values s = .ok u t)
    (w : values.toNat + 56 < 2 ^ 64) : Wrote values.toNat 56 s t := by
  unfold deriveCapacity at h
  repeat past h
  take_step _x v h1 at h
  obtain rfl := store64_ok.mp h1
  obtain ⟨_, v, h2, h3⟩ := bind_ok.mp h
  obtain rfl := store64_ok.mp h2
  obtain rfl := store64_ok.mp h3
  exact ((in64 (o := Val.risk) (by decide) w).also (in64 (o := Val.base) (by decide) w)).also (in64 (o := Val.maxOi) (by decide) w)

theorem curve_record_ok {arr c : UInt64} {s t : SvmState} (h : curveRecord arr s = .ok c t) : c = s.readU64 (arr + 8 * 24) + 88 ∧ t = s := by
  unfold curveRecord at h
  take_step curve v q at h
  obtain ⟨e, rfl⟩ := acc_ok.mp q
  repeat past h
  obtain ⟨rfl, rfl⟩ := pure_ok.mp h
  exact ⟨by rw [e]; rfl, rfl⟩

/-- `graduate` as far as the last check before the first account is created: its statements up to there, unchanged. -/
def toChecked (arr data program : UInt64) : SolanaM (UInt64 × UInt64 × UInt64 × UInt64) := do
  let ctx ← stackAlloc Ctx.block
  let values ← stackAlloc Val.block
  let clock ← stackAlloc 40
  let rc ← sysGetClock clock
  SolanaM.require (rc == 0) rc
  storeU64 ctx Ctx.list arr
  storeU64 ctx Ctx.data data
  storeU64 ctx Ctx.program program
  checkFixed arr
  let c ← curveRecord arr
  storeU64 ctx Ctx.curve c
  checkRelease arr c program
  checkAddresses ctx
  checkReservation ctx arr clock
  readEvidence arr c clock values
  deriveCapacity arr c values
  checkFundings arr data
  pure (ctx, values, clock, c)

/-- From there to the call of the Curve's `handover`. -/
def toCall (arr ctx : UInt64) : SolanaM UInt64 := do
  createAccounts ctx
  let c ← loadU64 ctx Ctx.curve
  callInitAdapter ctx arr
  callRecord arr
  callCrank arr
  pure c

theorem handover_split (arr data program : UInt64) : toHandover arr data program =
    toChecked arr data program >>= fun r => toCall arr r.1 >>= fun c => callHandover r.1 arr >>= fun _ =>
      pure (r.1, r.2.1, r.2.2.1, c) := by
  unfold toHandover toChecked toCall
  simp only [bind_assoc, pure_bind]

instance (arr data program : UInt64) : Silent (toChecked arr data program) := by mere_silent [toChecked]

/-- **What the caller of `graduate` has to have laid out:** in the state `s` in which the function starts, the list of the
    thirty accounts lies at `arr` on the stack in use, each account named once and apart from the others, with room for the
    length of its data in `s` and 10240 bytes more before the next one begins, and the stack has room. -/
structure Start (s : SvmState) (arr : UInt64) : Prop where
  accounts : Accounts s arr
  spaced : Spaced (roomOf s) s arr 30
  top : s.stackSp.toNat < ACC_MEM_LO.toNat
  room : 120000 ≤ s.stackSp.toNat

/-- The program's blocks when every check has passed, and what the checks have found in the entry state `s`. -/
structure Checked (s m : SvmState) (arr ctx values c : UInt64) : Prop where
  uses : Uses 3000 s m
  handler : m.cpiHandler = s.cpiHandler
  block : ctx.toNat + 64 = s.stackSp.toNat
  under : values.toNat + 56 = ctx.toNat
  below : m.stackSp.toNat ≤ values.toNat
  list : m.readU64 ctx = arr
  curve : m.readU64 (ctx + Ctx.curve) = c
  record : c = s.readU64 (arr + 8 * 24) + 88
  noReserve : s.readU64 (s.readU64 (arr + 8 * 8) + 80) = 0
  noBuffer : s.readU64 (s.readU64 (arr + 8 * 19) + 80) = 0

theorem checked_layout {arr data program ctx values clock c : UInt64} {s m : SvmState} (e : Start s arr)
    (h : toChecked arr data program s = .ok (ctx, values, clock, c) m) : Checked s m arr ctx values c := by
  have handled := handler_ok h
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := e.top; have room := e.room
  have alow := e.accounts.input.low
  have ahigh := e.accounts.input.high
  unfold toChecked at h
  take_step ctx' v1 al1 at h
  take_step values' v2 al2 at h
  take_step clock' v3 al3 at h
  have n64 : Ctx.block.toNat = 64 := rfl
  have n56 : Val.block.toNat = 56 := rfl
  have n40 : (40 : UInt64).toNat = 40 := rfl
  obtain ⟨p1, sp1, u1⟩ := alloc_ok al1 (by decide) (by omega)
  have z1 : v1.stackSp.toNat = ctx'.toNat := by rw [sp1]
  obtain ⟨p2, sp2, u2⟩ := alloc_ok al2 (by decide) (by omega)
  have z2 : v2.stackSp.toNat = values'.toNat := by rw [sp2]
  obtain ⟨p3, sp3, u3⟩ := alloc_ok al3 (by decide) (by omega)
  rw [z1] at p2
  rw [z2] at p3
  rw [n64] at p1 u1; rw [n56] at p2 u2; rw [n40] at p3 u3
  have fresh : Uses 160 s v3 := ((u1.trans u2).trans u3).more (by omega)
  take_step rc v4 ck at h
  have clocked := clock_wrote ck (by omega)
  past h
  take_step _x v5 d1 at h
  take_step _x v6 d2 at h
  take_step _x v7 d3 at h
  past h
  take_step c' v8 cr at h
  take_step _x v9 d4 at h
  past h
  have a0 : (ctx' + Ctx.list).toNat = ctx'.toNat := by rw [show ctx' + Ctx.list = ctx' from UInt64.add_zero _]
  have a8 : (ctx' + Ctx.data).toNat = ctx'.toNat + 8 := plus (show ctx'.toNat + 8 < _ by omega)
  have a16 : (ctx' + Ctx.program).toNat = ctx'.toNat + 16 := plus (show ctx'.toNat + 16 < _ by omega)
  have a24 : (ctx' + Ctx.curve).toNat = ctx'.toNat + 24 := plus (show ctx'.toNat + 24 < _ by omega)
  have w1 := stored64 d1 (by omega)
  have w2 := stored64 d2 (by omega)
  have w3 := stored64 d3 (by omega)
  have w4 := stored64 d4 (by omega)
  have before : Uses 160 s v7 := (((fresh.wrote clocked (by omega)).wrote w1 (by omega)).wrote w2 (by omega)).wrote w3 (by omega)
  obtain ⟨ec, same8⟩ := curve_record_ok cr
  subst same8
  have at24 := slot e.accounts.input 24 (by decide)
  rw [before.r64 at24.1 (by omega)] at ec
  have use9 : Uses 160 s v9 := before.wrote w4 (by omega)
  have list9 : v9.readU64 (ctx' + Ctx.list) = arr := by
    rw [w4.r64 (by omega) (by omega), w3.r64 (by omega) (by omega), w2.r64 (by omega) (by omega), store64_ok.mp d1,
      SvmState.readU64_writeU64_same]
  have curve9 : v9.readU64 (ctx' + Ctx.curve) = c' := by rw [store64_ok.mp d4, SvmState.readU64_writeU64_same]
  have sp9 : v9.stackSp.toNat = clock'.toNat := by rw [w4.sp, w3.sp, w2.sp, w1.sp, clocked.sp, sp3]
  have b9 : Blocks v9 ctx' arr := ⟨by omega, by omega, by omega, list9⟩
  have names (i : UInt64) (li : i.toNat < 30) : v9.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := by
    have := slot e.accounts.input i li
    exact use9.r64 this.1 (by omega)
  have acc9 : Accounts v9 arr :=
    { input :=
        { low := by omega
          high := ahigh
          acc := fun i li => by rw [names i li]; exact e.accounts.input.acc i li
          apart := fun i j li lj => by rw [names i li, names j lj]; exact e.accounts.input.apart i j li lj }
      distinct := fun i j li lj q => e.accounts.distinct i j li lj (by rwa [names i li, names j lj] at q) }
  take_step _x v10 ad at h
  obtain ⟨w5, z8, z19⟩ := addresses_writes b9 acc9 (by omega) (by omega) ad
  have use10 : Uses 2552 s v10 := ((Writes.of_uses use9).trans w5).uses fun x z => by have := z.2; omega
  take_step _x v11 rs at h
  have q := (reservation_checked rs).2
  subst q
  take_step _x v12 ev at h
  have w6 := evidence_writes ev (by omega)
  take_step _x v13 dc at h
  have w7 := capacity_writes dc (by omega)
  past h
  obtain ⟨eq, same⟩ := pure_ok.mp h
  subst same
  injection eq with q1 eq
  injection eq with q2 eq
  injection eq with q3 q4
  subst q1 q2 q3 q4
  have l5 := w5.low
  have kept (p : UInt64) (l : ctx.toNat ≤ p.toNat) (r : p.toNat + 8 ≤ ctx.toNat + 32) : m.readU64 p = v9.readU64 p := by
    rw [w7.r64 (by omega) (by omega), w6.r64 (by omega) (by omega)]
    exact w5.r64 (by omega) (fun x _ r z => by have := z.1; omega) (by omega)
  have size (i : UInt64) (li : i.toNat < 30) : v9.readU64 (v9.readU64 (arr + 8 * i) + 80) = s.readU64 (s.readU64 (arr + 8 * i) + 80) := by
    have ai := e.accounts.input.acc i li
    have a1 := ai.1; have a2 := ai.2
    have ei : (s.readU64 (arr + 8 * i) + 80).toNat = (s.readU64 (arr + 8 * i)).toNat + 80 := plus (by simp; omega)
    rw [names i li]
    exact use9.r64 (by omega) (by omega)
  exact
    { uses := ((use10.wrote w6 (by omega)).wrote w7 (by omega)).more (by omega)
      handler := handled
      block := p1
      under := p2
      below := by rw [w7.sp, w6.sp]; omega
      list := by
        rw [kept ctx (Nat.le_refl _) (by omega)]
        rwa [show ctx + Ctx.list = ctx from UInt64.add_zero _] at list9
      curve := by rw [kept _ (by omega) (by omega)]; exact curve9
      record := ec
      noReserve := by rw [← size 8 (by decide)]; exact z8
      noBuffer := by rw [← size 19 (by decide)]; exact z19 }

/-! ### The accounts that are created -/

/-- The positions of `l` are among those of `k`. -/
theorem among {l k : List UInt64} (h : l.all (fun i => k.contains i) = true) : ∀ i ∈ l, i ∈ k := fun i m =>
  List.contains_iff_mem.mp (List.all_eq_true.mp h i m)

/-- Every position of `l` is one of the thirty. -/
theorem thirty {l : List UInt64} (h : l.all (fun i => decide (i.toNat < 30)) = true) : ∀ i ∈ l, i.toNat < 30 := fun i m =>
  of_decide_eq_true (List.all_eq_true.mp h i m)

/-- Funding, allocation and assignment of the account at position `j`. -/
theorem create_signed_frame {ctx arr target j size owner seeds : UInt64} {u : Unit} {s t : SvmState} (b : Blocks s ctx arr)
    (a : Accounts s arr) (room : 480 ≤ s.stackSp.toNat) (lj : j.toNat < 30) (tg : target = s.readU64 (arr + 8 * j))
    (h : createSigned ctx target size owner seeds s = .ok u t) : Frame (At s arr [0, j]) 480 s t := by
  unfold createSigned at h
  take_step list v0 q at h
  obtain ⟨el, same⟩ := load64_ok.mp q
  subst same
  rw [b.list] at el
  subst el
  past h
  take_step system v0 q at h
  obtain ⟨-, same⟩ := acc_ok.mp q
  subst same
  take_step payer v0 q at h
  obtain ⟨ep, same⟩ := acc_ok.mp q
  subst same
  past h
  past h
  have top := b.top
  have a0 := a.input.acc 0 (by decide)
  have aj := a.input.acc j lj
  rw [← ep] at a0
  rw [← tg] at aj
  have mine : ∀ y, y ∈ [payer, target] → At v0 list [0, j] y := by
    intro y m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · rw [ep]; exact at_mem (by simp)
    · rw [tg]; exact at_mem (by simp)
  take_step _x v1 fa at h
  have f1 := (fund_frame (by omega) top a0 aj fa).mono mine
  have r1 := f1.room; have l1 := f1.low
  take_step _x v2 al at h
  have f2 := (allocate_frame (by omega) (by omega) aj al).mono (L := At v0 list [0, j]) fun y m => mine y (List.mem_cons_of_mem _ m)
  have r2 := f2.room; have l2 := f2.low
  have f3 := (assign_frame (by omega) (by omega) aj h).mono (L := At v0 list [0, j]) fun y m => mine y (List.mem_cons_of_mem _ m)
  exact (f1.trans f2).trans f3

/-- The same after a block for the seeds was taken and filled. -/
theorem seeded_frame {ctx arr target j size owner seeds block : UInt64} {u : Unit} {s v0 v t : SvmState} (b : Blocks s ctx arr)
    (a : Accounts s arr) (room : 664 ≤ s.stackSp.toNat) (lj : j.toNat < 30) (tg : target = s.readU64 (arr + 8 * j))
    (al : stackAlloc seedBlock s = .ok block v0) (w : block.toNat + 184 < 2 ^ 64 → Wrote block.toNat 184 v0 v)
    (hh : v.cpiHandler = s.cpiHandler) (h : createSigned ctx target size owner seeds v = .ok u t) :
    Frame (At s arr [0, j]) 664 s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := b.top
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show seedBlock.toNat ≤ _ by rw [seed_block]; omega)
  rw [seed_block] at e us
  have f0 : Frame (At s arr [0, j]) 184 s v := Frame.of_uses (us.wrote (w (by omega)) (by omega)) hh top
  have r0 := f0.room
  exact frame_next a f0 (create_signed_frame (b.keep f0) (a.keep f0) (by omega) lj (tg.trans (a.same f0 j lj).symm) h)
    (fun _ m => m) (by
      intro i m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · decide
      · exact lj)

theorem create_pool_frame {ctx arr target j : UInt64} {u : Unit} {s t : SvmState} (b : Blocks s ctx arr) (a : Accounts s arr)
    (room : 664 ≤ s.stackSp.toNat) (lj : j.toNat < 30) (tg : target = s.readU64 (arr + 8 * j))
    (h : createPool ctx target s = .ok u t) : Frame (At s arr [0, j]) 664 s t := by
  unfold createPool at h
  take_step block v0 al at h
  have hh := handler_ok al
  past h
  nx seeds v1 sg at h hh
  exact seeded_frame b a room lj tg al (fun w => (pool_signer_wrote sg (by omega)).wide (Nat.le_refl _) (by omega)) hh h

theorem create_adapter_frame {ctx arr target j : UInt64} {u : Unit} {s t : SvmState} (b : Blocks s ctx arr) (a : Accounts s arr)
    (room : 664 ≤ s.stackSp.toNat) (lj : j.toNat < 30) (tg : target = s.readU64 (arr + 8 * j))
    (h : createAdapter ctx target s = .ok u t) : Frame (At s arr [0, j]) 664 s t := by
  unfold createAdapter at h
  take_step block v0 al at h
  have hh := handler_ok al
  past h
  past h
  nx _x v1 sd at h hh
  nx seeds v2 sg at h hh
  exact seeded_frame b a room lj tg al (fun w => ((numbered_seeds_wrote sd (by omega)).also (signer_for_wrote sg (by decide) (by omega)).1).wide
    (Nat.le_refl _) (by omega)) hh h

theorem create_portfolio_frame {ctx arr target j : UInt64} {u : Unit} {s t : SvmState} (b : Blocks s ctx arr) (a : Accounts s arr)
    (room : 664 ≤ s.stackSp.toNat) (lj : j.toNat < 30) (tg : target = s.readU64 (arr + 8 * j))
    (h : createPortfolio ctx target s = .ok u t) : Frame (At s arr [0, j]) 664 s t := by
  unfold createPortfolio at h
  take_step block v0 al at h
  have hh := handler_ok al
  past h
  past h
  nx seeds v1 sg at h hh
  exact seeded_frame b a room lj tg al (fun w => (owned_signer_wrote sg (by omega)).wide (Nat.le_refl _) (by omega)) hh h

theorem create_matcher_frame {ctx arr target j : UInt64} {u : Unit} {s t : SvmState} (b : Blocks s ctx arr) (a : Accounts s arr)
    (room : 664 ≤ s.stackSp.toNat) (lj : j.toNat < 30) (tg : target = s.readU64 (arr + 8 * j))
    (h : createMatcher ctx target s = .ok u t) : Frame (At s arr [0, j]) 664 s t := by
  unfold createMatcher at h
  take_step block v0 al at h
  have hh := handler_ok al
  past h
  past h
  nx _x v1 sd at h hh
  nx seeds v2 sg at h hh
  exact seeded_frame b a room lj tg al (fun w => (matcher_seeds_wrote sd w).also
    ((signer_for_wrote sg (by decide) (by omega)).1.wide (Nat.le_refl _) (by omega))) hh h

/-- `InitializeAccount3` of the Token program: it is given the account and its mint. -/
theorem init_account_frame {token target mint owner : UInt64} {u : Unit} {s t : SvmState} (room : 224 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account target) (a2 : Account mint)
    (h : tokenInitializeAccount3 token target mint owner s = .ok u t) : Frame (fun y => y ∈ [target, mint]) 224 s t := by
  unfold tokenInitializeAccount3 at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨buf, s0, al, h⟩ := next
  have hh := handler_ok al
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (224 : UInt64).toNat ≤ s.stackSp.toNat from room)
  have n : (224 : UInt64).toNat = 224 := rfl
  rw [n] at e us
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have w : buf.toNat + 224 < 2 ^ 64 := by omega
  have q : (buf + 184).toNat = buf.toNat + 184 := plus (by simp; omega)
  nx _x v1 d1 at h hh
  obtain rfl := store8_ok.mp d1
  have us1 := us.wrote (in8 (p := buf + 184) (o := 0) (v := 18) (n := 40) (s := s0) (by decide) (by omega)) (by omega)
  nx _x v2 d2 at h hh
  have us2 := us1.wrote (copy_wrote d2 (n := 40) (by decide) (by omega)) (by omega)
  nx _x v3 m1 at h hh
  nx _x v4 m2 at h hh
  nx _x v5 i1 at h hh
  nx _x v6 i2 at h hh
  nx _x v7 hd at h hh
  have r : Rest buf 184 224 v6 v6 := .refl
  have r := r.wrote (head_ok hd (by omega)).2 (by omega)
  have p40 : (buf + 40).toNat = buf.toNat + 40 := plus (n := 40) (by simp; omega)
  have p56 : (buf + 40 + 16).toNat = buf.toNat + 56 := by rw [UInt64.add_assoc]; exact plus (n := 56) (by simp; omega)
  have p72 : (buf + 72).toNat = buf.toNat + 72 := plus (n := 72) (by simp; omega)
  have p128 : (buf + 72 + 56).toNat = buf.toNat + 128 := by rw [UInt64.add_assoc]; exact plus (n := 128) (by simp; omega)
  have f : Filled v2 v6 buf 72 184 [(target, 1, 0), (mint, 0, 0)] := by
    obtain ⟨E1, W1⟩ := entry_ok m1 (by omega)
    obtain ⟨E2, W2⟩ := entry_ok m2 (by omega)
    obtain ⟨I1, W3⟩ := info_ok i1 (by omega)
    obtain ⟨I2, W4⟩ := info_ok i2 (by omega)
    have t2 := W2.touched; have t3 := W3.touched; have t4 := W4.touched
    have p80 : (buf + 72 + 8).toNat = buf.toNat + 80 := by rw [UInt64.add_assoc]; exact plus (n := 80) (by simp; omega)
    refine ⟨⟨⟨((E1.keep t2 (by omega) (fun x h => by omega)).keep t3 (by omega) (fun x h => by omega)).keep t4 (by omega)
        (fun x h => by omega), t4.word I1 (by omega) (fun x h => by omega)⟩,
      ⟨(E2.keep t3 (by omega) (fun x h => by omega)).keep t4 (by omega) (fun x h => by omega), I2⟩, trivial⟩,
      ⟨fun x h => ?_, W4.sp.trans (W3.sp.trans (W2.sp.trans W1.sp)), W4.calls.trans (W3.calls.trans (W2.calls.trans W1.calls))⟩⟩
    exact (W4.mem x (by omega)).trans ((W3.mem x (by omega)).trans ((W2.mem x (by omega)).trans (W1.mem x (by omega))))
  refine send_frame (b := buf) (i := 72) (cnt := 2) (n := 184) us2 e top f r hh rfl (by simp) h fun p m => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · exact ⟨by simp, a1⟩
  · exact ⟨by simp, a2⟩

theorem create_token_frame {ctx arr target mint j k bump : UInt64} {tag : UInt32} {u : Unit} {s t : SvmState} (b : Blocks s ctx arr)
    (a : Accounts s arr) (room : 888 ≤ s.stackSp.toNat) (lj : j.toNat < 30) (lk : k.toNat < 30)
    (tg : target = s.readU64 (arr + 8 * j)) (mt : mint = s.readU64 (arr + 8 * k))
    (h : createToken ctx target mint tag bump s = .ok u t) : Frame (At s arr [0, j, k]) 888 s t := by
  unfold createToken at h
  take_step block v0 al at h
  have hh := handler_ok al
  past h
  past h
  nx seeds v1 sg at h hh
  take_step _x v2 made at h
  past h
  have f1 := (seeded_frame b a (by omega) lj tg al (fun w => (owned_signer_wrote sg (by omega)).wide (Nat.le_refl _) (by omega)) hh made).mono
    (L := At s arr [0, j, k]) fun y m => m.mono (by simp)
  have r1 := f1.room; have l1 := f1.low
  have top := b.top
  have f2 := (init_account_frame (by omega) (by omega) (tg ▸ a.input.acc j lj) (mt ▸ a.input.acc k lk) h).mono (L := At s arr [0, j, k])
    fun y m => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · rw [tg]; exact at_mem (by simp)
      · rw [mt]; exact at_mem (by simp)
  exact f1.trans f2

/-- The positions of the payer, the nine accounts that are created and the two mints. -/
def made : List UInt64 := [0, 1, 7, 8, 9, 14, 15, 16, 17, 19, 21, 22]

theorem create_accounts_frame {ctx arr : UInt64} {u : Unit} {s t : SvmState} (b : Blocks s ctx arr) (a : Accounts s arr)
    (room : 10000 ≤ s.stackSp.toNat) (h : createAccounts ctx s = .ok u t) : Frame (At s arr made) 7096 s t := by
  have small : ∀ i ∈ made, i.toNat < 30 := thirty (by decide)
  unfold createAccounts at h
  take_step list v0 q at h
  obtain ⟨el, same⟩ := load64_ok.mp q
  subst same
  rw [b.list] at el
  subst el
  take_step quote v0 q at h
  obtain ⟨eq, same⟩ := acc_ok.mp q
  subst same
  have f0 : Frame (At v0 list made) 0 v0 v0 := .refl _ _

  take_step t1 x1 q at h
  obtain ⟨e1, same⟩ := acc_ok.mp q
  subst same
  take_step _x v1 m1 at h
  have r1 := f0.room
  have f1 := frame_next a f0 (create_pool_frame (j := 1) (b.keep f0) (a.keep f0) (by omega) (by decide) e1 m1)
    (among (by decide)) small
  take_step t2 x2 q at h
  obtain ⟨e2, same⟩ := acc_ok.mp q
  subst same
  take_step _x v2 m2 at h
  have r2 := f1.room
  have f2 := frame_next a f1 (create_adapter_frame (j := 14) (b.keep f1) (a.keep f1) (by omega) (by decide) e2 m2)
    (among (by decide)) small
  take_step t3 x3 q at h
  obtain ⟨e3, same⟩ := acc_ok.mp q
  subst same
  take_step _x v3 m3 at h
  have r3 := f2.room
  have f3 := frame_next a f2 (create_portfolio_frame (j := 15) (b.keep f2) (a.keep f2) (by omega) (by decide) e3 m3)
    (among (by decide)) small
  take_step t4 x4 q at h
  obtain ⟨e4, same⟩ := acc_ok.mp q
  subst same
  take_step _x v4 m4 at h
  have r4 := f3.room
  have f4 := frame_next a f3 (create_matcher_frame (j := 16) (b.keep f3) (a.keep f3) (by omega) (by decide) e4 m4)
    (among (by decide)) small
  take_step t5 x5 q at h
  obtain ⟨e5, same⟩ := acc_ok.mp q
  subst same
  take_step _x v5 m5 at h
  have r5 := f4.room
  have f5 := frame_next a f4 (create_token_frame (j := 8) (k := 7) (b.keep f4) (a.keep f4) (by omega) (by decide) (by decide) e5
    (eq.trans (a.same f4 7 (by decide)).symm) m5) (among (by decide)) small
  take_step t6 x6 q at h
  obtain ⟨e6, same⟩ := acc_ok.mp q
  subst same
  take_step _x v6 m6 at h
  have r6 := f5.room
  have f6 := frame_next a f5 (create_token_frame (j := 21) (k := 7) (b.keep f5) (a.keep f5) (by omega) (by decide) (by decide) e6
    (eq.trans (a.same f5 7 (by decide)).symm) m6) (among (by decide)) small
  take_step t7 x7 q at h
  obtain ⟨e7, same⟩ := acc_ok.mp q
  subst same
  take_step shares y7 q at h
  obtain ⟨es, same⟩ := acc_ok.mp q
  subst same
  take_step _x v7 m7 at h
  have r7 := f6.room
  have f7 := frame_next a f6 (create_token_frame (j := 22) (k := 9) (b.keep f6) (a.keep f6) (by omega) (by decide) (by decide) e7
    es m7) (among (by decide)) small
  take_step t8 x8 q at h
  obtain ⟨e8, same⟩ := acc_ok.mp q
  subst same
  take_step _x v8 m8 at h
  have r8 := f7.room
  have f8 := frame_next a f7 (create_token_frame (j := 17) (k := 7) (b.keep f7) (a.keep f7) (by omega) (by decide) (by decide) e8
    (eq.trans (a.same f7 7 (by decide)).symm) m8) (among (by decide)) small
  take_step t9 x9 q at h
  obtain ⟨e9, same⟩ := acc_ok.mp q
  subst same
  have r9 := f8.room
  have f9 := frame_next a f8 (create_token_frame (j := 19) (k := 7) (b.keep f8) (a.keep f8) (by omega) (by decide) (by decide) e9
    (eq.trans (a.same f8 7 (by decide)).symm) h) (among (by decide)) small
  exact f9.more (by omega)

/-! ### The calls before the handover -/

theorem init_adapter_frame {ctx arr : UInt64} {u : Unit} {s t : SvmState} (b : Blocks s ctx arr) (a : Accounts s arr)
    (room : 800 ≤ s.stackSp.toNat) (h : callInitAdapter ctx arr s = .ok u t) : Frame (At s arr [14, 13, 4, 12, 18]) 800 s t := by
  unfold callInitAdapter at h
  simp only [entry, keyAt, Wrapper.acc, bind_assoc, pure_bind] at h
  take_step buf s0 al at h
  have hh := handler_ok al
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (800 : UInt64).toNat ≤ s.stackSp.toNat from room)
  have n : (800 : UInt64).toNat = 800 := rfl
  rw [n] at e us
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := b.top
  have w : buf.toNat + 800 < 2 ^ 64 := by omega
  have f0 : Filled s0 s0 buf 120 400 [] := .start
  nx a1 u1 g1 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g1
  nx _x t1 m1 at h hh
  nx _x v1 i1 at h hh
  have f1 := f0.add m1 i1 (a' := s.readU64 (arr + 8 * 14)) (listed_word a.input us f0 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx a2 u2 g2 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g2
  nx _x t2 m2 at h hh
  nx _x v2 i2 at h hh
  have f2 := f1.add m2 i2 (a' := s.readU64 (arr + 8 * 13)) (listed_word a.input us f1 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx a3 u3 g3 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g3
  nx _x t3 m3 at h hh
  nx _x v3 i3 at h hh
  have f3 := f2.add m3 i3 (a' := s.readU64 (arr + 8 * 4)) (listed_word a.input us f2 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx a4 u4 g4 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g4
  nx _x t4 m4 at h hh
  nx _x v4 i4 at h hh
  have f4 := f3.add m4 i4 (a' := s.readU64 (arr + 8 * 12)) (listed_word a.input us f3 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx a5 u5 g5 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g5
  nx _x t5 m5 at h hh
  nx _x v5 i5 at h hh
  have f5 := f4.add m5 i5 (a' := s.readU64 (arr + 8 * 18)) (listed_word a.input us f4 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  have q : (buf + 400).toNat = buf.toNat + 400 := plus (by simp; omega)
  have r : Rest buf 400 800 v5 v5 := .refl
  have i8 (x : SvmState) (o : UInt64) (v : UInt8) (l : o.toNat + 1 ≤ 112) : Wrote (buf.toNat + 400) 112 x (x.writeU8 (buf + 400 + o) v) := by
    rw [← q]; exact in8 l (by omega)
  have i64 (x : SvmState) (o v : UInt64) (l : o.toNat + 8 ≤ 112) : Wrote (buf.toNat + 400) 112 x (x.writeU64 (buf + 400 + o) v) := by
    rw [← q]; exact in64 l (by omega)
  nx _x x1 d1 at h hh
  have r := r.wrote (u := x1) (by rw [store8_ok.mp d1]; exact i8 _ _ _ (by decide)) (by omega)
  nx _x x2 d2 at h hh
  have r := r.wrote (u := x2) (by rw [store8_ok.mp d2]; exact i8 _ _ _ (by decide)) (by omega)
  nx _x x3 d3 at h hh
  have r := r.wrote (u := x3) (by rw [store8_ok.mp d3]; exact i8 _ _ _ (by decide)) (by omega)
  nx _x x4 d4 at h hh
  have r := r.wrote (u := x4) (by rw [store8_ok.mp d4]; exact i8 _ _ _ (by decide)) (by omega)
  nx _x x5 d5 at h hh
  have r := r.wrote (u := x5) (by rw [store64_ok.mp d5]; exact i64 _ _ _ (by decide)) (by omega)
  nx _x x6 d6 at h hh
  have r := r.wrote (u := x6) (by rw [store64_ok.mp d6]; exact i64 _ _ _ (by decide)) (by omega)
  nx src y0 g0 at h hh
  obtain rfl := load64_same g0
  nx _x y1 dk at h hh
  have r := r.wrote (copy_wrote dk (n := 112) (by decide) (by omega)) (by omega)
  nx _x x7 d7 at h hh
  have r := r.wrote (u := x7) (by rw [store64_ok.mp d7]; exact i64 _ _ _ (by decide)) (by omega)
  nx _x x8 d8 at h hh
  have r := r.wrote (u := x8) (by rw [store64_ok.mp d8]; exact i64 _ _ _ (by decide)) (by omega)
  nx _x x9 d9 at h hh
  have r := r.wrote (u := x9) (by rw [store64_ok.mp d9]; exact i64 _ _ _ (by decide)) (by omega)
  nx _x x10 d10 at h hh
  have r := r.wrote (u := x10) (by rw [store64_ok.mp d10]; exact i64 _ _ _ (by decide)) (by omega)
  nx _x x11 d11 at h hh
  have r := r.wrote (u := x11) (by rw [store8_ok.mp d11]; exact i8 _ _ _ (by decide)) (by omega)
  nx _x x12 d12 at h hh
  have r := r.wrote (u := x12) (by rw [store64_ok.mp d12]; exact i64 _ _ _ (by decide)) (by omega)
  nx _x x13 d13 at h hh
  have r := r.wrote (u := x13) (by rw [store64_ok.mp d13]; exact i64 _ _ _ (by decide)) (by omega)
  nx k5 y2 g5 at h hh
  obtain ⟨-, rfl⟩ := load64_ok.mp g5
  nx _x y3 hd at h hh
  have r := r.wrote (head_ok hd (by omega)).2 (by omega)
  have q' : (buf + 512).toNat = buf.toNat + 512 := plus (by simp; omega)
  nx _x y4 sd at h hh
  have r := r.wrote (numbered_seeds_wrote sd (by omega)) (by omega)
  nx seeds y5 sg at h hh
  have r := r.wrote (signer_for_wrote sg (by decide) (by omega)).1 (by omega)
  refine send_frame (b := buf) (i := 120) (cnt := 5) (n := 400) us e top f5 r hh rfl (by simp) h fun p m => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl
  · exact ⟨at_mem (by simp), a.input.acc 14 (by decide)⟩
  · exact ⟨at_mem (by simp), a.input.acc 13 (by decide)⟩
  · exact ⟨at_mem (by simp), a.input.acc 4 (by decide)⟩
  · exact ⟨at_mem (by simp), a.input.acc 12 (by decide)⟩
  · exact ⟨at_mem (by simp), a.input.acc 18 (by decide)⟩

theorem record_frame {ctx arr : UInt64} {u : Unit} {s t : SvmState} (b : Blocks s ctx arr) (a : Accounts s arr)
    (room : 256 ≤ s.stackSp.toNat) (h : callRecord arr s = .ok u t) : Frame (At s arr [14, 18]) 256 s t := by
  unfold callRecord at h
  simp only [entry, keyAt, Wrapper.acc, bind_assoc, pure_bind] at h
  take_step buf s0 al at h
  have hh := handler_ok al
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (256 : UInt64).toNat ≤ s.stackSp.toNat from room)
  have n : (256 : UInt64).toNat = 256 := rfl
  rw [n] at e us
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := b.top
  have w : buf.toNat + 256 < 2 ^ 64 := by omega
  have f0 : Filled s0 s0 buf 72 184 [] := .start
  nx a1 u1 g1 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g1
  nx _x t1 m1 at h hh
  nx _x v1 i1 at h hh
  have f1 := f0.add m1 i1 (a' := s.readU64 (arr + 8 * 14)) (listed_word a.input us f0 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx a2 u2 g2 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g2
  nx _x t2 m2 at h hh
  nx _x v2 i2 at h hh
  have f2 := f1.add m2 i2 (a' := s.readU64 (arr + 8 * 18)) (listed_word a.input us f1 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  have r : Rest buf 184 256 v2 v2 := .refl
  nx _x x1 d1 at h hh
  have q1 : (buf + 192).toNat = buf.toNat + 192 := plus (by simp; omega)
  have r := r.wrote (stored8 d1) (by omega)
  nx _x x2 d2 at h hh
  have q2 : (buf + 193).toNat = buf.toNat + 193 := plus (by simp; omega)
  have r := r.wrote (stored8 d2) (by omega)
  nx k5 y2 g5 at h hh
  obtain ⟨-, rfl⟩ := load64_ok.mp g5
  nx _x y3 hd at h hh
  have r := r.wrote (head_ok hd (by omega)).2 (by omega)
  refine send_frame (b := buf) (i := 72) (cnt := 2) (n := 184) us e top f2 r hh rfl (by simp) h fun p m => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · exact ⟨at_mem (by simp), a.input.acc 14 (by decide)⟩
  · exact ⟨at_mem (by simp), a.input.acc 18 (by decide)⟩

theorem crank_frame {ctx arr : UInt64} {u : Unit} {s t : SvmState} (b : Blocks s ctx arr) (a : Accounts s arr)
    (room : 512 ≤ s.stackSp.toNat) (h : callCrank arr s = .ok u t) : Frame (At s arr [14, 12, 13, 4]) 512 s t := by
  unfold callCrank at h
  simp only [entry, keyAt, Wrapper.acc, bind_assoc, pure_bind] at h
  take_step buf s0 al at h
  have hh := handler_ok al
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (512 : UInt64).toNat ≤ s.stackSp.toNat from room)
  have n : (512 : UInt64).toNat = 512 := rfl
  rw [n] at e us
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := b.top
  have w : buf.toNat + 512 < 2 ^ 64 := by omega
  have f0 : Filled s0 s0 buf 104 328 [] := .start
  nx a1 u1 g1 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g1
  nx _x t1 m1 at h hh
  nx _x v1 i1 at h hh
  have f1 := f0.add m1 i1 (a' := s.readU64 (arr + 8 * 14)) (listed_word a.input us f0 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx a2 u2 g2 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g2
  nx _x t2 m2 at h hh
  nx _x v2 i2 at h hh
  have f2 := f1.add m2 i2 (a' := s.readU64 (arr + 8 * 12)) (listed_word a.input us f1 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx a3 u3 g3 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g3
  nx _x t3 m3 at h hh
  nx _x v3 i3 at h hh
  have f3 := f2.add m3 i3 (a' := s.readU64 (arr + 8 * 13)) (listed_word a.input us f2 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx a4 u4 g4 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g4
  nx _x t4 m4 at h hh
  nx _x v4 i4 at h hh
  have f4 := f3.add m4 i4 (a' := s.readU64 (arr + 8 * 4)) (listed_word a.input us f3 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  have r : Rest buf 328 512 v4 v4 := .refl
  nx _x x1 d1 at h hh
  have q1 : (buf + 336).toNat = buf.toNat + 336 := plus (by simp; omega)
  have r := r.wrote (stored8 d1) (by omega)
  nx k5 y2 g5 at h hh
  obtain ⟨-, rfl⟩ := load64_ok.mp g5
  nx _x y3 hd at h hh
  have r := r.wrote (head_ok hd (by omega)).2 (by omega)
  refine send_frame (b := buf) (i := 104) (cnt := 4) (n := 328) us e top f4 r hh rfl (by simp) h fun p m => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  · exact ⟨at_mem (by simp), a.input.acc 14 (by decide)⟩
  · exact ⟨at_mem (by simp), a.input.acc 12 (by decide)⟩
  · exact ⟨at_mem (by simp), a.input.acc 13 (by decide)⟩
  · exact ⟨at_mem (by simp), a.input.acc 4 (by decide)⟩

/-- The positions of the accounts that the Curve's `handover` is given as writable. -/
def paying : List UInt64 := [8, 9, 19, 24, 25, 26]

/-- One account of a call: it is read from the list and written behind the accounts before it. -/
theorem next_seat {arr b i m k j : UInt64} {n size c : Nat} {l : List Seat} {x y : UInt8} {f : SolanaM Unit} {u : Unit} {s s0 v t : SvmState}
    (inp : Input s arr 30) (us : Uses size s s0) (e : b.toNat + size = s.stackSp.toNat) (le : n ≤ size) (z : b.toNat + n < 2 ^ 64)
    (g : Filled s0 v b i n l) (hh : v.cpiHandler = s.cpiHandler) (lj : j.toNat < 30) (len : l.length = c)
    (at_ : m.toNat = 40 + 16 * c ∧ k.toNat = i.toNat + 56 * c ∧ 40 + 16 * (c + 1) ≤ i.toNat ∧ i.toNat + 56 * (c + 1) ≤ n)
    (h : (Wrapper.acc arr j >>= fun a => entry (b + m) (b + k) a x y >>= fun _ => f) v = .ok u t) :
    ∃ w, Filled s0 w b i n (l ++ [(s.readU64 (arr + 8 * j), x, y)]) ∧ w.cpiHandler = s.cpiHandler ∧ f w = .ok u t := by
  unfold entry Wrapper.acc at h
  simp only [bind_assoc] at h
  nx a v1 q at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp q
  nx _x v2 q1 at h hh
  nx _x v3 q2 at h hh
  exact ⟨v3, g.add q1 q2 (listed_word inp us g e le lj) len at_ z, hh, h⟩

/-- The fifteen accounts of that call: where each lies, whether it is writable and whether it signs. -/
def handed (s : SvmState) (arr : UInt64) : List Seat :=
  [(s.readU64 (arr + 8 * 24), 1, 0), (s.readU64 (arr + 8 * 20), 0, 0), (s.readU64 (arr + 8 * 27), 0, 0),
    (s.readU64 (arr + 8 * 1), 0, 1), (s.readU64 (arr + 8 * 25), 1, 0), (s.readU64 (arr + 8 * 26), 1, 0),
    (s.readU64 (arr + 8 * 9), 1, 0), (s.readU64 (arr + 8 * 8), 1, 0), (s.readU64 (arr + 8 * 19), 1, 0),
    (s.readU64 (arr + 8 * 7), 0, 0), (s.readU64 (arr + 8 * 3), 0, 0), (s.readU64 (arr + 8 * 28), 0, 0),
    (s.readU64 (arr + 8 * 11), 0, 0), (s.readU64 (arr + 8 * 18), 0, 0), (s.readU64 (arr + 8 * 10), 0, 0)]

/-- `callHandover` after its accounts are written: its statements from there on, unchanged. -/
def handoverRest (ctx arr buf : UInt64) : SolanaM Unit := do
  let data ← loadU64 ctx Ctx.data
  storeU8 buf 1120 30
  storeU64 buf 1121 (← loadU64 data 1)
  storeU8 buf 1129 (← loadU8 data Bump.pool)
  writeInstruction buf (← keyAt arr 23) (buf + 40) 15 (buf + 1120) 10
  let seeds ← poolSigner (buf + 1136) ctx
  let rc ← sysInvokeSignedC buf (buf + 280) 15 seeds 1
  SolanaM.require (rc == 0) rc

theorem handover_seats {ctx arr : UInt64} {u : Unit} {s t : SvmState} (b : Blocks s ctx arr) (a : Accounts s arr)
    (room : 1320 ≤ s.stackSp.toNat) (h : callHandover ctx arr s = .ok u t) : ∃ buf s0 v, buf.toNat + 1320 = s.stackSp.toNat ∧
      Uses 1320 s s0 ∧ Filled s0 v buf 280 1120 (handed s arr) ∧ v.cpiHandler = s.cpiHandler ∧
      handoverRest ctx arr buf v = .ok u t := by
  unfold callHandover at h
  take_step buf s0 al at h
  have hh := handler_ok al
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (1320 : UInt64).toNat ≤ s.stackSp.toNat from room)
  have n : (1320 : UInt64).toNat = 1320 := rfl
  rw [n] at e us
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := b.top
  have w : buf.toNat + 1320 < 2 ^ 64 := by omega
  have f0 : Filled s0 s0 buf 280 1120 [] := .start
  obtain ⟨v1, f1, hh, h⟩ := next_seat (c := 0) a.input us e (by decide) (by omega) f0 hh (by decide) rfl (by decide) h
  obtain ⟨v2, f2, hh, h⟩ := next_seat (c := 1) a.input us e (by decide) (by omega) f1 hh (by decide) rfl (by decide) h
  obtain ⟨v3, f3, hh, h⟩ := next_seat (c := 2) a.input us e (by decide) (by omega) f2 hh (by decide) rfl (by decide) h
  obtain ⟨v4, f4, hh, h⟩ := next_seat (c := 3) a.input us e (by decide) (by omega) f3 hh (by decide) rfl (by decide) h
  obtain ⟨v5, f5, hh, h⟩ := next_seat (c := 4) a.input us e (by decide) (by omega) f4 hh (by decide) rfl (by decide) h
  obtain ⟨v6, f6, hh, h⟩ := next_seat (c := 5) a.input us e (by decide) (by omega) f5 hh (by decide) rfl (by decide) h
  obtain ⟨v7, f7, hh, h⟩ := next_seat (c := 6) a.input us e (by decide) (by omega) f6 hh (by decide) rfl (by decide) h
  obtain ⟨v8, f8, hh, h⟩ := next_seat (c := 7) a.input us e (by decide) (by omega) f7 hh (by decide) rfl (by decide) h
  obtain ⟨v9, f9, hh, h⟩ := next_seat (c := 8) a.input us e (by decide) (by omega) f8 hh (by decide) rfl (by decide) h
  obtain ⟨v10, f10, hh, h⟩ := next_seat (c := 9) a.input us e (by decide) (by omega) f9 hh (by decide) rfl (by decide) h
  obtain ⟨v11, f11, hh, h⟩ := next_seat (c := 10) a.input us e (by decide) (by omega) f10 hh (by decide) rfl (by decide) h
  obtain ⟨v12, f12, hh, h⟩ := next_seat (c := 11) a.input us e (by decide) (by omega) f11 hh (by decide) rfl (by decide) h
  obtain ⟨v13, f13, hh, h⟩ := next_seat (c := 12) a.input us e (by decide) (by omega) f12 hh (by decide) rfl (by decide) h
  obtain ⟨v14, f14, hh, h⟩ := next_seat (c := 13) a.input us e (by decide) (by omega) f13 hh (by decide) rfl (by decide) h
  obtain ⟨v15, f15, hh, h⟩ := next_seat (c := 14) a.input us e (by decide) (by omega) f14 hh (by decide) rfl (by decide) h
  exact ⟨buf, s0, v15, e, us, f15, hh, h⟩

/-- The call of the Curve's `handover`, by the accounts it is given. The vault of Core, account 11, is given as read only: it
    keeps the bytes `Inside` it if no writable account has its key and the called programs are `Within` their room. -/
theorem handover_call {ctx arr : UInt64} {u : Unit} {s t : SvmState} (b : Blocks s ctx arr) (a : Accounts s arr)
    (room : 1320 ≤ s.stackSp.toNat) (h : callHandover ctx arr s = .ok u t) :
    Frame (At s arr [24, 20, 27, 1, 25, 26, 9, 8, 19, 7, 3, 28, 11, 18, 10]) 1320 s t ∧
      (∀ space : UInt64 → Nat, Spaced space s arr 30 → Within space s →
        (∀ j ∈ paying, readPubkey s (s.readU64 (arr + 8 * 11) + 8) ≠ readPubkey s (s.readU64 (arr + 8 * j) + 8)) →
        Same (s.readU64 (arr + 8 * 11)) s t) := by
  obtain ⟨buf, s0, v, e, us, f15, hh, h⟩ := handover_seats b a room h
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := b.top
  have w : buf.toNat + 1320 < 2 ^ 64 := by omega
  unfold handoverRest at h
  simp only [keyAt, Wrapper.acc, bind_assoc, pure_bind] at h
  have r : Rest buf 1120 1320 v v := .refl
  nx data x0 g0 at h hh
  obtain rfl := load64_same g0
  nx _x x1 d1 at h hh
  have q1 : (buf + 1120).toNat = buf.toNat + 1120 := plus (by simp; omega)
  have r := r.wrote (stored8 d1) (by omega)
  nx epoch x2 g1 at h hh
  obtain rfl := load64_same g1
  nx _x x3 d2 at h hh
  have q2 : (buf + 1121).toNat = buf.toNat + 1121 := plus (by simp; omega)
  have r := r.wrote (stored64 d2 (by omega)) (by omega)
  nx bump x4 g2 at h hh
  obtain rfl := load8_same g2
  nx _x x5 d3 at h hh
  have q3 : (buf + 1129).toNat = buf.toNat + 1129 := plus (by simp; omega)
  have r := r.wrote (stored8 d3) (by omega)
  nx k23 x6 g3 at h hh
  obtain ⟨-, rfl⟩ := load64_ok.mp g3
  nx _x x7 hd at h hh
  have r := r.wrote (head_ok hd (by omega)).2 (by omega)
  nx seeds x8 sg at h hh
  have q4 : (buf + 1136).toNat = buf.toNat + 1136 := plus (by simp; omega)
  have signed := pool_signer_wrote sg (by omega)
  have r := r.wrote signed (by omega)
  have head := (head_ok hd (by omega)).1.keep signed.touched (by omega) (fun x h => by omega)
  refine ⟨?_, fun space spaced rule named => ?_⟩
  · refine send_frame (b := buf) (i := 280) (cnt := 15) (n := 1120) us e top f15 r hh rfl (by simp [handed]) h fun p m => ?_
    simp only [handed, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨at_mem (by simp), a.input.acc 24 (by decide)⟩
    · exact ⟨at_mem (by simp), a.input.acc 20 (by decide)⟩
    · exact ⟨at_mem (by simp), a.input.acc 27 (by decide)⟩
    · exact ⟨at_mem (by simp), a.input.acc 1 (by decide)⟩
    · exact ⟨at_mem (by simp), a.input.acc 25 (by decide)⟩
    · exact ⟨at_mem (by simp), a.input.acc 26 (by decide)⟩
    · exact ⟨at_mem (by simp), a.input.acc 9 (by decide)⟩
    · exact ⟨at_mem (by simp), a.input.acc 8 (by decide)⟩
    · exact ⟨at_mem (by simp), a.input.acc 19 (by decide)⟩
    · exact ⟨at_mem (by simp), a.input.acc 7 (by decide)⟩
    · exact ⟨at_mem (by simp), a.input.acc 3 (by decide)⟩
    · exact ⟨at_mem (by simp), a.input.acc 28 (by decide)⟩
    · exact ⟨at_mem (by simp), a.input.acc 11 (by decide)⟩
    · exact ⟨at_mem (by simp), a.input.acc 18 (by decide)⟩
    · exact ⟨at_mem (by simp), a.input.acc 10 (by decide)⟩
  · refine send_reads (b := buf) (i := 280) (cnt := 15) (n := 1120) us e top f15 r hh rfl (by simp [handed]) h head (a.input.acc 11 (by decide))
      (fun p m => ?_) rule fun p m writable => ?_
    · simp only [handed, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨spaced 24 11 (by decide) (by decide), a.input.acc 24 (by decide)⟩
      · exact ⟨spaced 20 11 (by decide) (by decide), a.input.acc 20 (by decide)⟩
      · exact ⟨spaced 27 11 (by decide) (by decide), a.input.acc 27 (by decide)⟩
      · exact ⟨spaced 1 11 (by decide) (by decide), a.input.acc 1 (by decide)⟩
      · exact ⟨spaced 25 11 (by decide) (by decide), a.input.acc 25 (by decide)⟩
      · exact ⟨spaced 26 11 (by decide) (by decide), a.input.acc 26 (by decide)⟩
      · exact ⟨spaced 9 11 (by decide) (by decide), a.input.acc 9 (by decide)⟩
      · exact ⟨spaced 8 11 (by decide) (by decide), a.input.acc 8 (by decide)⟩
      · exact ⟨spaced 19 11 (by decide) (by decide), a.input.acc 19 (by decide)⟩
      · exact ⟨spaced 7 11 (by decide) (by decide), a.input.acc 7 (by decide)⟩
      · exact ⟨spaced 3 11 (by decide) (by decide), a.input.acc 3 (by decide)⟩
      · exact ⟨spaced 28 11 (by decide) (by decide), a.input.acc 28 (by decide)⟩
      · exact ⟨spaced 11 11 (by decide) (by decide), a.input.acc 11 (by decide)⟩
      · exact ⟨spaced 18 11 (by decide) (by decide), a.input.acc 18 (by decide)⟩
      · exact ⟨spaced 10 11 (by decide) (by decide), a.input.acc 10 (by decide)⟩
    · simp only [handed, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact named 24 (by decide)
      · exact absurd rfl writable
      · exact absurd rfl writable
      · exact absurd rfl writable
      · exact named 25 (by decide)
      · exact named 26 (by decide)
      · exact named 9 (by decide)
      · exact named 8 (by decide)
      · exact named 19 (by decide)
      · exact absurd rfl writable
      · exact absurd rfl writable
      · exact absurd rfl writable
      · exact absurd rfl writable
      · exact absurd rfl writable
      · exact absurd rfl writable

/-! ### From the entry to the return of the handover -/

/-- The positions of the accounts that the program's own calls before the handover are given. -/
def opened : List UInt64 := [0, 1, 4, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22]

/-- The positions of the accounts that the Curve's `handover` is given. -/
def given : List UInt64 := [24, 20, 27, 1, 25, 26, 9, 8, 19, 7, 3, 28, 11, 18, 10]

/-- The positions of the accounts that some call of `graduate` is given, or that it writes itself. -/
def named : List UInt64 := opened ++ given ++ moved

theorem to_call_frame {arr ctx c : UInt64} {s t : SvmState} (b : Blocks s ctx arr) (a : Accounts s arr)
    (room : 20000 ≤ s.stackSp.toNat) (h : toCall arr ctx s = .ok c t) :
    Frame (At s arr opened) 8664 s t ∧ c = s.readU64 (ctx + Ctx.curve) := by
  have small : ∀ i ∈ opened, i.toNat < 30 := thirty (by decide)
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have high := b.high
  have low := b.low
  unfold toCall at h
  take_step _x v1 m1 at h
  have f1 := (create_accounts_frame b a (by omega) m1).mono (L := At s arr opened) fun y m => m.mono (among (by decide))
  have r1 := f1.room
  take_step c' v2 q at h
  obtain ⟨ec, same⟩ := load64_ok.mp q
  subst same
  have e24 : (ctx + Ctx.curve).toNat = ctx.toNat + 24 := plus (show ctx.toNat + 24 < _ by omega)
  take_step _x v3 m2 at h
  have f2 := frame_next a f1 (init_adapter_frame (b.keep f1) (a.keep f1) (by omega) m2) (among (by decide)) small
  have r2 := f2.room
  take_step _x v4 m3 at h
  have f3 := frame_next a f2 (record_frame (b.keep f2) (a.keep f2) (by omega) m3) (among (by decide)) small
  have r3 := f3.room
  take_step _x v5 m4 at h
  have f4 := frame_next a f3 (crank_frame (b.keep f3) (a.keep f3) (by omega) m4) (among (by decide)) small
  obtain ⟨er, same⟩ := pure_ok.mp h
  subst same
  exact ⟨f4, by rw [er, ec]; exact f1.word (by omega) (by omega)⟩

/-- What the run of `graduate` up to the return of the handover looks like from the entry state `s`: `m` is the state after
    the checks, `n` the one in which the handover is called, `a` the one it leaves. -/
structure Reached (s m n a : SvmState) (arr ctx values c : UInt64) : Prop where
  checked : Checked s m arr ctx values c
  opening : Frame (At s arr opened) 11664 s n
  handing : Frame (At n arr given) 1320 n a
  vault : ∀ space : UInt64 → Nat, Spaced space n arr 30 → Within space n →
    (∀ j ∈ paying, readPubkey n (n.readU64 (arr + 8 * 11) + 8) ≠ readPubkey n (n.readU64 (arr + 8 * j) + 8)) →
    Same (n.readU64 (arr + 8 * 11)) n a
  entered : Entered a ctx arr values c

/-- **`Entered` from the entry.** A successful run of `graduate` up to the return of the Curve's `handover` that starts
    with the thirty accounts on the stack in use (`Start`) ends with the program's blocks as `Entered` says. Nothing
    has to be assumed about the called programs for this: a call changes no memory outside the accounts it is given, and
    these lie above the stack. -/
theorem reached {arr data program ctx values clock c : UInt64} {s a : SvmState} (e : Start s arr)
    (h : toHandover arr data program s = .ok (ctx, values, clock, c) a) : ∃ m n, Reached s m n a arr ctx values c := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := e.top; have room := e.room
  have alow := e.accounts.input.low
  have ahigh := e.accounts.input.high
  rw [handover_split] at h
  take_step r m first at h
  obtain ⟨ctx', values', clock', c'⟩ := r
  dsimp only at h
  take_step c'' n calls at h
  take_step _x a' hand at h
  obtain ⟨eq, same⟩ := pure_ok.mp h
  subst same
  injection eq with q1 eq
  injection eq with q2 eq
  injection eq with q3 q4
  subst q1 q2 q3 q4
  have k := checked_layout e first
  have k1 := k.block; have k2 := k.under; have k3 := k.below; have k4 := k.uses.room; have k5 := k.uses.low
  have fm (K : UInt64 → Prop) : Frame K 3000 s m := Frame.of_uses k.uses k.handler top
  have am := e.accounts.keep (fm (At s arr opened))
  have bm : Blocks m ctx arr := ⟨by omega, by omega, by omega, by
    rw [show ctx + Ctx.list = ctx from UInt64.add_zero _]; exact k.list⟩
  obtain ⟨f1, ec⟩ := to_call_frame bm am (by omega) calls
  have r1 := f1.room
  have f0 := frame_next e.accounts (fm (At s arr opened)) f1 (fun _ q => q) (thirty (by decide))
  have an := am.keep f1
  have bn := bm.keep f1
  obtain ⟨f2, vault⟩ := handover_call bn an (by omega) hand
  have r2 := f2.room
  have low1 := f1.low; have low2 := f2.low
  have e24 : (ctx + Ctx.curve).toNat = ctx.toNat + 24 := plus (show ctx.toNat + 24 < _ by omega)
  rw [k.curve] at ec
  subst ec
  exact ⟨m, n,
    { checked := k
      opening := f0
      handing := f2
      vault := vault
      entered :=
        { accounts := an.keep f2
          blocks := bn.keep f2
          curve := by rw [f2.word (by omega) (by omega), f1.word (by omega) (by omega)]; exact k.curve
          record := by rw [an.same f2 24 (by decide), e.accounts.same f0 24 (by decide)]; exact k.record
          stack := by omega
          below := by omega
          above := by omega
          room := by omega } }⟩

/-- `Entered` and the called programs of the state after the handover, from the entry state alone. -/
theorem entered_of_entry {arr data program ctx values clock c : UInt64} {s a : SvmState} (e : Start s arr)
    (h : toHandover arr data program s = .ok (ctx, values, clock, c) a) :
    Entered a ctx arr values c ∧ a.cpiHandler = s.cpiHandler ∧
      ∀ i : UInt64, i.toNat < 30 → a.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := by
  obtain ⟨m, n, r⟩ := reached e h
  exact ⟨r.entered, r.handing.handler.trans r.opening.handler, fun i li =>
    ((e.accounts.keep r.opening).same r.handing i li).trans (e.accounts.same r.opening i li)⟩

/-- `Start` speaks of memory and stack only: it holds with any called programs. -/
theorem Start.with {s : SvmState} {arr : UInt64} (e : Start s arr)
    (h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)) : Start { s with cpiHandler := h } arr :=
  ⟨⟨⟨e.accounts.input.low, e.accounts.input.high, e.accounts.input.acc, e.accounts.input.apart⟩, e.accounts.distinct⟩, e.spaced,
    e.top, e.room⟩

/-- `RunFits` for both parts of the run: `graduate` from `s` until the handover returns, and from `a` on. Each has the same
    outcome if the called programs also refuse the calls that do not fit. -/
structure CallsFit (room : UInt64 → Nat) (arr data program ctx values clock c : UInt64) (s a : SvmState) : Prop where
  before : RunFits room (toHandover arr data program) s
  after : RunFits room (afterHandover arr ctx values clock c) a

/-- The same run with called programs that are `Within` everywhere. -/
theorem CallsFit.run {room : UInt64 → Nat} {arr data program ctx values clock c : UInt64} {s a t : SvmState}
    (calls : CallsFit room arr data program ctx values clock c s a) (run : GraduationRun arr data program ctx values clock c s a t)
    (e : Start s arr) :
    GraduationRun arr data program ctx values clock c (guarded (Fitting room s) s) (guarded (Fitting room s) a) (guarded (Fitting room s) t) := by
  have same : Fitting room a = Fitting room s := by
    unfold Fitting
    rw [(entered_of_entry e run.before).2.1]
  exact ⟨calls.before.run run.before, by rw [← same]; exact calls.after.run run.after⟩

/-- `graduate_money_from_entry` for called programs that are `Within` everywhere. -/
theorem graduate_money_within {arr data program ctx values clock c : UInt64} {s a t : SvmState}
    (run : GraduationRun arr data program ctx values clock c s a t) (e : Start s arr)
    (rule : Within (roomOf s) s) :
    c = s.readU64 (arr + 8 * 24) + 88 ∧
      s.readU64 (s.readU64 (arr + 8 * 8) + 80) = 0 ∧
      s.readU64 (s.readU64 (arr + 8 * 19) + 80) = 0 ∧
      later s a arr 8 tokenAmount = a.readU64 (c + Crv.reserve) ∧
      later s a arr 19 tokenAmount = a.readU64 (c + Crv.bufferPaid) ∧
      later s t arr 19 tokenAmount = 0 ∧
      later s t arr 11 tokenAmount =
        later s a arr 11 tokenAmount + (a.readU64 (c + Crv.reserve) + a.readU64 (c + Crv.bufferPaid)) ∧
      later s t arr 12 Mkt.buffer = later s a arr 12 Mkt.buffer + a.readU64 (c + Crv.bufferPaid) ∧
      later s t arr 15 Pfl.capital = a.readU64 (c + Crv.reserve) ∧
      t.readU64 (c + Crv.reserve) = a.readU64 (c + Crv.reserve) ∧
      t.readU64 (c + Crv.bufferPaid) = a.readU64 (c + Crv.bufferPaid) ∧
      ∀ x : UInt64, Account x → (∀ i ∈ named, s.readU64 (arr + 8 * i) ≠ x ∧ Beside (roomOf s) (s.readU64 (arr + 8 * i)) x) → Same x s t := by
  obtain ⟨m, n, r⟩ := reached e run.before
  have hn := r.opening.handler
  have ha := r.handing.handler.trans hn
  have an := e.accounts.keep r.opening
  have names (i : UInt64) (li : i.toNat < 30) : a.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) :=
    (an.same r.handing i li).trans (e.accounts.same r.opening i li)
  have words := graduate_words run.after r.entered (e.spaced.of names) (rule.of ha)
  unfold later held at words
  rw [names 8 (by decide), names 19 (by decide), names 11 (by decide), names 12 (by decide), names 15 (by decide)] at words
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, rest⟩ := words
  refine ⟨r.checked.record, r.checked.noReserve, r.checked.noBuffer, w1, w2, w3, w4, w5, w6, w7, w8, fun x ax apart => ?_⟩
  have in1 : ∀ i ∈ opened, i ∈ named := fun i q => List.mem_append_left _ (List.mem_append_left _ q)
  have in2 : ∀ i ∈ given, i ∈ named := fun i q => List.mem_append_left _ (List.mem_append_right _ q)
  have in3 : ∀ i ∈ moved, i ∈ named := fun i q => List.mem_append_right _ q
  have one : Same x s n := r.opening.keeps x ax (fun y ⟨i, mi, q⟩ => by rw [q]; exact apart i (in1 i mi)) rule
  have two : Same x n a := r.handing.keeps x ax (fun y ⟨i, mi, q⟩ => by
    rw [q, e.accounts.same r.opening i (thirty (l := given) (by decide) i mi)]; exact apart i (in2 i mi)) (rule.of hn)
  exact (one.trans two).trans (rest x ax fun i mi => by rw [names i (moved_small i mi)]; exact apart i (in3 i mi))

/-- **The money of the market start, with premises about the entry state and the calls of the run only.** Let `s` be the state in which an accepted
    `graduate` starts and `a` the state of that run that the Curve's `handover` leaves (`GraduationRun`). If the accounts are laid
    out as `Start` says and the calls of the run write data only within the room that the loader gave its account
    (`CallsFit`), then, with every account the one the list named in `s` and sums in 64-bit arithmetic:

    the curve record is the data of account 24; both receivers had no data in `s`; in `a` they hold exactly the reserve
    and the buffer that the curve record names in `a`; from `a` to the end the buffer receiver is emptied, Core's vault
    gets both, the market's buffer gets the buffer, the portfolio's capital is the reserve and the curve's two words stay;
    and from `s` to the end every account at none of the positions `named` that lies beside those keeps its
    header except lamports and its first 4,104 data bytes. -/
theorem graduate_money_from_entry {arr data program ctx values clock c : UInt64} {s a t : SvmState}
    (run : GraduationRun arr data program ctx values clock c s a t) (e : Start s arr)
    (calls : CallsFit (roomOf s) arr data program ctx values clock c s a) :
    c = s.readU64 (arr + 8 * 24) + 88 ∧
      s.readU64 (s.readU64 (arr + 8 * 8) + 80) = 0 ∧
      s.readU64 (s.readU64 (arr + 8 * 19) + 80) = 0 ∧
      later s a arr 8 tokenAmount = a.readU64 (c + Crv.reserve) ∧
      later s a arr 19 tokenAmount = a.readU64 (c + Crv.bufferPaid) ∧
      later s t arr 19 tokenAmount = 0 ∧
      later s t arr 11 tokenAmount =
        later s a arr 11 tokenAmount + (a.readU64 (c + Crv.reserve) + a.readU64 (c + Crv.bufferPaid)) ∧
      later s t arr 12 Mkt.buffer = later s a arr 12 Mkt.buffer + a.readU64 (c + Crv.bufferPaid) ∧
      later s t arr 15 Pfl.capital = a.readU64 (c + Crv.reserve) ∧
      t.readU64 (c + Crv.reserve) = a.readU64 (c + Crv.reserve) ∧
      t.readU64 (c + Crv.bufferPaid) = a.readU64 (c + Crv.bufferPaid) ∧
      ∀ x : UInt64, Account x → (∀ i ∈ named, s.readU64 (arr + 8 * i) ≠ x ∧ Beside (roomOf s) (s.readU64 (arr + 8 * i)) x) → Same x s t := by
  have all := graduate_money_within (calls.run run e) (e.with _) (within_guarded (roomOf s) s)
  exact all

/-- Until the `handover` returns, the vault of Core keeps the bytes `Inside` it, for called programs that are `Within`
    everywhere, if none of the accounts that the Curve's `handover` may write (`paying`) has its key. -/
theorem vault_kept {arr data program ctx values clock c : UInt64} {s a : SvmState} (e : Start s arr)
    (h : toHandover arr data program s = .ok (ctx, values, clock, c) a) (rule : Within (roomOf s) s)
    (other : ∀ j ∈ paying, readPubkey s (s.readU64 (arr + 8 * 11) + 8) ≠ readPubkey s (s.readU64 (arr + 8 * j) + 8)) :
    Same (s.readU64 (arr + 8 * 11)) s a := by
  obtain ⟨m, n, r⟩ := reached e h
  have small : ∀ i ∈ opened, i.toNat < 30 := thirty (by decide)
  have a11 := e.accounts.input.acc 11 (by decide)
  have name (i : UInt64) (li : i.toNat < 30) := e.accounts.same r.opening i li
  have one : Same (s.readU64 (arr + 8 * 11)) s n :=
    r.opening.keeps _ a11 (e.accounts.outside e.spaced opened 11 (by decide) (by decide) small) rule
  have key (i : UInt64) (li : i.toNat < 30) :
      readPubkey n (s.readU64 (arr + 8 * i) + 8) = readPubkey s (s.readU64 (arr + 8 * i) + 8) :=
    r.opening.key (e.accounts.input.acc i li) (fun y ⟨j, mj, q⟩ => by rw [q]; exact e.spaced j i (small j mj) li) rule
  refine one.trans ?_
  have v := r.vault _ (e.spaced.of name) (rule.of r.opening.handler)
  rw [name 11 (by decide)] at v
  refine v fun j mj => ?_
  have lj : j.toNat < 30 := thirty (l := paying) (by decide) j mj
  rw [name j lj, key 11 (by decide), key j lj]
  exact other j mj

/-- **The vault's change in a market start, from the entry of `graduate` to its end.** To the premises of
    `graduate_money_from_entry` this adds one about the entry state: the vault's key is none of the keys of the accounts that
    the Curve's `handover` may write (`paying`). Then the balance of the vault at the end is its balance **at the entry** and
    the reserve and buffer, in 64-bit arithmetic: the sum may wrap.

    The reserve and the buffer are the two words of the curve record in `a`, where the `handover` has returned. That they are
    what left the curve's escrows is not stated: it would need that the call ran the Curve program. Nor is it stated that the
    reserve receiver is empty at the end. The market's buffer is compared with its value in `a`, since the Adapter's `Crank`
    before the `handover` is given the market as writable. -/
theorem graduate_vault_delta {arr data program ctx values clock c : UInt64} {s a t : SvmState}
    (run : GraduationRun arr data program ctx values clock c s a t) (e : Start s arr)
    (calls : CallsFit (roomOf s) arr data program ctx values clock c s a)
    (other : ∀ j ∈ paying, readPubkey s (s.readU64 (arr + 8 * 11) + 8) ≠ readPubkey s (s.readU64 (arr + 8 * j) + 8)) :
    s.readU64 (s.readU64 (arr + 8 * 8) + 80) = 0 ∧
      s.readU64 (s.readU64 (arr + 8 * 19) + 80) = 0 ∧
      later s a arr 8 tokenAmount = a.readU64 (c + Crv.reserve) ∧
      later s a arr 19 tokenAmount = a.readU64 (c + Crv.bufferPaid) ∧
      later s a arr 11 tokenAmount = held s arr 11 tokenAmount ∧
      later s t arr 19 tokenAmount = 0 ∧
      later s t arr 11 tokenAmount =
        held s arr 11 tokenAmount + (a.readU64 (c + Crv.reserve) + a.readU64 (c + Crv.bufferPaid)) ∧
      later s t arr 12 Mkt.buffer = later s a arr 12 Mkt.buffer + a.readU64 (c + Crv.bufferPaid) ∧
      later s t arr 15 Pfl.capital = a.readU64 (c + Crv.reserve) := by
  obtain ⟨-, z1, z2, w1, w2, w3, w4, w5, w6, -, -, -⟩ := graduate_money_from_entry run e calls
  have kept := vault_kept (e.with _) (calls.before.run run.before) (within_guarded (roomOf s) s) other
  have before : later s a arr 11 tokenAmount = held s arr 11 tokenAmount :=
    kept.word (e.accounts.input.acc 11 (by decide)) (by decide)
  exact ⟨z1, z2, w1, w2, before, w3, by rw [w4, before], w5, w6⟩

/-! ### The premises about the entry can be met -/

theorem listed_row {base : SvmState} {l : List (UInt64 × UInt64)}
    (listed : ∀ k : Fin 30, (still base l).readU64 (0x300000000 + 8 * UInt64.ofNat k.val) = 0x400000000 + 0x10000 * UInt64.ofNat k.val)
    (i : UInt64) (li : i.toNat < 30) : (still base l).readU64 (0x300000000 + 8 * i) = 0x400000000 + 0x10000 * i := by
  have := listed ⟨i.toNat, li⟩
  simpa using this

/-- **The premises of `graduate_money_from_entry` and `graduate_vault_delta` hold together** in one memory with
    a called program that changes nothing, so they do not contradict each other. `CallsFit` holds there for every state with
    the same called programs. That the program accepts a run from such a state is not shown here. -/
theorem start_premises_met (base : SvmState) : ∃ (s : SvmState) (arr : UInt64), Start s arr ∧
    (∀ (data program ctx values clock c : UInt64) (a : SvmState), a.cpiHandler = s.cpiHandler →
      CallsFit (roomOf s) arr data program ctx values clock c s a) ∧
    ∀ j ∈ paying, readPubkey s (s.readU64 (arr + 8 * 11) + 8) ≠ readPubkey s (s.readU64 (arr + 8 * j) + 8) := by
  let l : List (UInt64 × UInt64) := rows 30 ++ (empty 30 ++ [(0x4000B0008, 1), (0x400080008, 2), (0x400090008, 2), (0x400130008, 2),
    (0x400180008, 2), (0x400190008, 2), (0x4001A0008, 2)])
  have at_ : ∀ i : UInt64, i.toNat < 30 → (still base l).readU64 (0x300000000 + 8 * i) = 0x400000000 + 0x10000 * i :=
    listed_row fun k => word (by revert k; decide) (by revert k; decide) (by decide)
  have sp := (still_keeps base l).1
  have none : ∀ k : Fin 30, (still base l).readU64 (0x400000000 + 0x10000 * UInt64.ofNat k.val + 80) = 0 :=
    fun k => word (by revert k; decide) (by revert k; decide) (by decide)
  have lengths (i : UInt64) (li : i.toNat < 30) : roomOf (still base l) (0x400000000 + 0x10000 * i) = 10240 := by
    have := none ⟨i.toNat, li⟩
    unfold roomOf
    simp only [UInt64.ofNat_toNat] at this
    rw [this]
    rfl
  have fits : Within (roomOf (still base l)) (still base l) := still_within base l fun y => Nat.le_add_left _ _
  refine ⟨still base l, 0x300000000, ?_, fun _ _ _ _ _ _ a same => ⟨fits.run_fits _, (fits.of same).run_fits _⟩, fun j mj => ?_⟩
  · exact
      { accounts :=
          { input :=
              { low := by rw [sp]; decide
                high := by decide
                acc := fun i li => by rw [at_ i li]; exact row_account li
                apart := fun i j li lj => by
                  rw [at_ i li, at_ j lj]
                  rcases row_apart li lj with q | q
                  · exact Or.inl q.1
                  · exact Or.inr q.2 }
            distinct := fun i j li lj q => by
              rw [at_ i li, at_ j lj] at q
              rcases row_apart li lj with r | r
              · exact r.2
              · have := congrArg UInt64.toNat q
                have := r.2
                omega }
        spaced := fun i j li lj => by
          rw [at_ i li, at_ j lj]
          exact row_beside li lj (by rw [lengths i li]; decide)
        top := by rw [sp]; decide
        room := by rw [sp]; decide }
  · have one : (still base l).readU64 (0x400000000 + 0x10000 * 11 + 8) = 1 := word (by decide)
    have two : (still base l).readU64 (0x400000000 + 0x10000 * j + 8) = 2 := by
      simp only [paying, List.mem_cons, List.not_mem_nil, or_false] at mj
      rcases mj with rfl | rfl | rfl | rfl | rfl | rfl <;> exact word (by decide)
    rw [at_ 11 (by decide), at_ j (thirty (l := paying) (by decide) j mj)]
    intro q
    have first := congrArg Pubkey.w0 q
    simp only [readPubkey] at first
    rw [one, two] at first
    exact absurd first (by decide)

/-! ### `ReserveMarket` from its entry -/

instance (arr d p : UInt64) : Silent (toCreate arr d p) := by mere_silent [toCreate]

/-- The `n` bytes at `p`. -/
abbrev Span (p : UInt64) (n x : Nat) : Prop := p.toNat ≤ x ∧ x < p.toNat + n

/-- The end of every search: the address found is copied to `out`. -/
theorem found_writes {p n program out rc : UInt64} {u : Unit} {s0 s v w t : SvmState} (us : Uses 120 s0 s)
    (e : p.toNat + 120 = s0.stackSp.toNat) (top : s0.stackSp.toNat < ACC_MEM_LO.toNat) (fit : out.toNat + 32 ≤ ACC_MEM_LO.toNat)
    (f : sysTryFindProgramAddress (p + 16) n program (p + 80) (p + 112) s = .ok rc v) (same : w = v)
    (c : pubkeyCopy out (p + 80) w = .ok u t) : Writes (Span out 32) 120 s0 t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  subst same
  have a := us.wrote (find_wrote (m := 120) f (by decide) (by omega)) (by omega)
  rw [← UInt64.add_zero out] at c
  exact (Writes.of_uses a).wrote (copy_wrote c (n := 32) (by decide) (by omega)) fun x l r => Or.inr ⟨by omega, by omega⟩

theorem find_pair_writes {tag : UInt32} {key program out v : UInt64} {s t : SvmState} (h : findPair tag key program out s = .ok v t)
    (room : 120 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (fit : out.toNat + 32 ≤ ACC_MEM_LO.toNat) :
    Writes (Span out 32) 120 s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold findPair at h
  take_step p a al at h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show searchBlock.toNat ≤ _ from room)
  have n120 : searchBlock.toNat = 120 := rfl
  rw [n120] at e us
  take_step _x a1 h1 at h
  obtain rfl := store32_ok.mp h1
  take_step _x a2 h2 at h
  take_step _x a3 h3 at h
  take_step rc a4 h4 at h
  take_step _x a5 h5 at h
  take_step _x a6 h6 at h
  past h
  obtain ⟨-, rfl⟩ := pure_ok.mp h
  have all := ((us.wrote (in32 (o := 0) (n := 120) (by decide) (by omega)) (by omega)).wrote (part_wrote h2 (n := 120) (by decide) (by omega)) (by omega)).wrote
    (part_wrote h3 (n := 120) (by decide) (by omega)) (by omega)
  exact found_writes all e top fit h4 (require_ok.mp h5).2 h6

theorem find_numbered_writes {tag : UInt32} {key program number out v : UInt64} {s t : SvmState} (h : findNumbered tag key program number out s = .ok v t)
    (room : 120 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (fit : out.toNat + 32 ≤ ACC_MEM_LO.toNat) :
    Writes (Span out 32) 120 s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold findNumbered at h
  take_step p a al at h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show searchBlock.toNat ≤ _ from room)
  have n120 : searchBlock.toNat = 120 := rfl
  rw [n120] at e us
  take_step _x a1 h1 at h
  obtain rfl := store32_ok.mp h1
  take_step _x a2 h2 at h
  take_step _x a3 h3 at h
  take_step _x a4 h4 at h
  take_step rc a5 h5 at h
  take_step _x a6 h6 at h
  take_step _x a7 h7 at h
  past h
  obtain ⟨-, rfl⟩ := pure_ok.mp h
  have all := (((us.wrote (in32 (o := 0) (n := 120) (by decide) (by omega)) (by omega)).wrote (part_wrote h2 (n := 120) (by decide) (by omega)) (by omega)).wrote
    (part_wrote h3 (n := 120) (by decide) (by omega)) (by omega)).wrote (part_wrote h4 (n := 120) (by decide) (by omega)) (by omega)
  exact found_writes all e top fit h5 (require_ok.mp h6).2 h7

theorem find_pool_writes {c program out : UInt64} {u : Unit} {s t : SvmState} (h : findPool c program out s = .ok u t)
    (room : 120 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (fit : out.toNat + 32 ≤ ACC_MEM_LO.toNat) :
    Writes (Span out 32) 120 s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold findPool at h
  take_step p a al at h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show searchBlock.toNat ≤ _ from room)
  have n120 : searchBlock.toNat = 120 := rfl
  rw [n120] at e us
  take_step _x a1 h1 at h
  obtain rfl := store32_ok.mp h1
  take_step _x a2 h2 at h
  take_step _x a3 h3 at h
  take_step _x a4 h4 at h
  take_step rc a5 h5 at h
  take_step _x a6 h6 at h
  have h7 := h
  have all := (((us.wrote (in32 (o := 0) (n := 120) (by decide) (by omega)) (by omega)).wrote (part_wrote h2 (n := 120) (by decide) (by omega)) (by omega)).wrote
    (part_wrote h3 (n := 120) (by decide) (by omega)) (by omega)).wrote (part_wrote h4 (n := 120) (by decide) (by omega)) (by omega)
  exact found_writes all e top fit h5 (require_ok.mp h6).2 h7

theorem store_key_wrote {p a b c d : UInt64} {u : Unit} {s t : SvmState} (h : storeKey p a b c d s = .ok u t) (w : p.toNat + 32 < 2 ^ 64) :
    Wrote p.toNat 32 s t := by
  unfold storeKey at h
  take_step _x v1 h1 at h
  take_step _x v2 h2 at h
  take_step _x v3 h3 at h
  obtain rfl := store64_ok.mp h1
  obtain rfl := store64_ok.mp h2
  obtain rfl := store64_ok.mp h3
  obtain rfl := store64_ok.mp h
  exact (((in64 (o := 0) (by decide) w).also (in64 (o := 8) (by decide) w)).also (in64 (o := 16) (by decide) w)).also (in64 (o := 24) (by decide) w)

/-- Everything `ReserveMarket` writes before the first account is created lies below the stack in use. -/
theorem to_create_uses {arr data program keys c ceiling : UInt64} {s m : SvmState} (room : 1000 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (h : toCreate arr data program s = .ok (keys, c, ceiling) m) : Uses 784 s m := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold toCreate at h
  take_step k v0 al at h
  obtain ⟨e, sp0, us⟩ := alloc_ok al (by decide) (show Keys.block.toNat ≤ _ by have : Keys.block.toNat = 184 := rfl; omega)
  have n184 : Keys.block.toNat = 184 := rfl
  rw [n184] at e us
  past h
  take_step _x v1 h1 at h
  past h
  past h
  past h
  take_step _x v2 h2 at h
  take_step _x v3 h3 at h
  obtain ⟨-, rfl⟩ := pure_ok.mp h
  have at_ (o : UInt64) (l : o.toNat ≤ 184) : (k + o).toNat = k.toNat + o.toNat := plus (by omega)
  have p0 := at_ Keys.pool (by decide)
  have p32 := at_ Keys.reward (by decide)
  have p64 := at_ Keys.adapter (by decide)
  have p96 := at_ Keys.program (by decide)
  have p128 := at_ Keys.bump (by decide)
  have p136 := at_ Keys.number (by decide)
  have p144 := at_ Keys.found (by decide)
  have o0 : Keys.pool.toNat = 0 := rfl
  have o32 : Keys.reward.toNat = 32 := rfl
  have o64 : Keys.adapter.toNat = 64 := rfl
  have o96 : Keys.program.toNat = 96 := rfl
  have o128 : Keys.bump.toNat = 128 := rfl
  have o136 : Keys.number.toNat = 136 := rfl
  have o144 : Keys.found.toNat = 144 := rfl
  have w1 : Writes (Span k 184) 184 s v1 :=
    (Writes.of_uses us).wrote (stored64 h1 (by omega)) fun x l r => Or.inr ⟨by omega, by omega⟩
  have grow {j : Nat} {o : UInt64} {x y : SvmState} (a : Writes (Span k 184) j s x) (f : o.toNat ≤ 152)
      (b : Writes (Span (k + o) 32) 120 x y) : Writes (Span k 184) (j + 120) s y :=
    a.trans (b.mono fun x z => by have := at_ o (by omega); have z1 := z.1; have z2 := z.2; exact ⟨by omega, by omega⟩)
  unfold derivePool at h2
  take_step _x v4 q1 at h2
  take_step _x v5 q2 at h2
  obtain ⟨-, rfl⟩ := pure_ok.mp h2
  have r1 := w1.room; have l1 := w1.low
  have w2 := grow w1 (by decide) (find_pool_writes q1 (by omega) (by omega) (by omega))
  have r2 := w2.room; have l2 := w2.low
  have w3 := grow w2 (by decide) (find_pair_writes q2 (by omega) (by omega) (by omega))
  have r3 := w3.room; have l3 := w3.low
  unfold checkReserveAddresses at h3
  take_step _x v6 q3 at h3
  have w4 := grow w3 (by decide) (find_numbered_writes q3 (by omega) (by omega) (by omega))
  past h3
  past h3
  take_step _x v7 q4 at h3
  have w5 := w4.wrote (stored8 q4) fun x l r => Or.inr ⟨by omega, by omega⟩
  have r5 := w5.room; have l5 := w5.low
  past h3
  past h3
  take_step _x v8 q5 at h3
  have w6 := grow w5 (by decide) (find_numbered_writes q5 (by omega) (by omega) (by omega))
  take_step _x v9 q6 at h3
  have w7 := w6.wrote (store_key_wrote q6 (by omega)) fun x l r => Or.inr ⟨by omega, by omega⟩
  have r7 := w7.room; have l7 := w7.low
  take_step _x v10 q7 at h3
  have w8 := grow w7 (by decide) (find_pair_writes q7 (by omega) (by omega) (by omega))
  past h3
  rw [reads h3]
  exact w8.uses fun x z => by have := z.2; omega

/-- **`Ten` from the entry.** A successful run of `reserveMarket` up to the creation of the accounts leaves the list of the
    ten accounts as it was in the entry state. It calls nobody. -/
theorem ten_of_entry {arr data program keys c ceiling : UInt64} {s m : SvmState} (a : Ten s arr) (room : 21000 ≤ s.stackSp.toNat)
    (h : toCreate arr data program s = .ok (keys, c, ceiling) m) :
    Ten m arr ∧ 20000 ≤ m.stackSp.toNat ∧ Frame (At s arr [0, 1, 2, 3, 4]) 784 s m := by
  have f : Frame (At s arr [0, 1, 2, 3, 4]) 784 s m := Frame.of_uses (to_create_uses (by omega) a.top h) (handler_ok h) a.top
  have r := f.room
  have names (i : UInt64) (li : i.toNat < 10) : m.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := a.same f li
  refine ⟨?_, by omega, f⟩
  exact
    { input :=
        { low := Nat.le_trans f.low a.input.low
          high := a.input.high
          acc := fun i li => by rw [names i li]; exact a.input.acc i li
          apart := fun i j li lj => by rw [names i li, names j lj]; exact a.input.apart i j li lj }
      distinct := fun i j li lj q => a.distinct i j li lj (by rwa [names i li, names j lj] at q)
      room := by omega
      top := Nat.lt_of_le_of_lt f.low a.top }

/-- **What a reservation leaves alone, and what its call block says, from the entry state.** It is `reserve_money` for the
    entry state `s` of an accepted `reserveMarket`, which calls nobody before `m`; the calls from `m` on write data
    only within the room that the loader gave its account (`RunFits`). From `s` to the end every account other than the
    payer, the market, the DEX, the quote mint and the price-key address that lies beside these keeps its header except
    lamports and its first 4,104 data bytes. The accounts named in the block are those the list named in `s`; the payer's
    key is the one read in `n`, after the accounts were created. The list of accounts in the block is not part of this. -/
theorem reserve_money_from_entry {arr data program keys c ceiling buf seeds : UInt64} {s m n x t : SvmState}
    (run : ReserveRun arr data program keys c ceiling buf seeds s m n x t) (a : Ten s arr)
    (room : 21000 ≤ s.stackSp.toNat) (calls : RunFits (roomOf s) (fromCreate arr data keys ceiling) m) :
    (∀ y : UInt64, Account y → (∀ i : UInt64, i ∈ [0, 1, 2, 3, 4] → s.readU64 (arr + 8 * i) ≠ y ∧ Beside (roomOf s) (s.readU64 (arr + 8 * i)) y) →
        Same y s t) ∧
      x.readU64 buf = s.readU64 (arr + 8 * 8) + 8 ∧ x.mem (buf + 328) = 2 ∧ x.readU64 (buf + 328 + 41) = ceiling ∧
      x.readU64 (buf + 328 + 49) = Policy.MARKET_MAX_STALENESS_SLOTS ∧
      (∀ k : UInt64, k = 0 ∨ k = 8 ∨ k = 16 ∨ k = 24 →
        x.readU64 (buf + 328 + 177 + k) = n.readU64 (s.readU64 (arr + 8 * 0) + 8 + k)) := by
  obtain ⟨am, rm, f⟩ := ten_of_entry a room run.prefix_
  have names (i : UInt64) (li : i.toNat < 10) : m.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := a.same f li
  have small : ∀ i : UInt64, i ∈ [0, 1, 2, 3, 4] → i.toNat < 10 := by
    intro i mi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mi
    rcases mi with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨kept, program_, op, cap, age, rent⟩ := reserve_money run am rm calls
  refine ⟨fun y ay apart => ?_, by rw [program_, names 8 (by decide)], op, cap, age, fun k hk => by rw [rent k hk, names 0 (by decide)]⟩
  have first : Same y s m := fun b hb => (to_create_uses (by omega) a.top run.prefix_).mem b (by
    have := ay.1; have := hb.1; have := a.top; omega)
  exact first.trans (kept y ay fun i mi => by rw [names i (small i mi)]; exact apart i mi)

/-- **The premises of `reserve_money_from_entry` about the entry state hold together** in one memory with a called program
    that changes nothing. That the program accepts a run from such a state is not shown here. -/
theorem reserve_start_premises_met (base : SvmState) : ∃ (s : SvmState) (arr : UInt64), Ten s arr ∧ 21000 ≤ s.stackSp.toNat ∧
    ∀ (data keys ceiling : UInt64) (m : SvmState), m.cpiHandler = s.cpiHandler →
      RunFits (roomOf s) (fromCreate arr data keys ceiling) m := by
  have listed : ∀ k : Fin 10, (still base (rows 10)).readU64 (0x300000000 + 8 * UInt64.ofNat k.val) =
      0x400000000 + 0x10000 * UInt64.ofNat k.val :=
    fun k => word (by revert k; decide) (by revert k; decide) (by decide)
  have at_ (i : UInt64) (li : i.toNat < 10) :
      (still base (rows 10)).readU64 (0x300000000 + 8 * i) = 0x400000000 + 0x10000 * i := by
    have := listed ⟨i.toNat, li⟩
    simpa using this
  have sp := (still_keeps base (rows 10)).1
  refine ⟨still base (rows 10), 0x300000000, ?_, by rw [sp]; decide, fun _ _ _ m same =>
    ((still_within base _ fun y => Nat.le_add_left _ _).of same).run_fits _⟩
  exact
    { input :=
        { low := by rw [sp]; decide
          high := by decide
          acc := fun i li => by rw [at_ i li]; exact row_account (by omega)
          apart := fun i j li lj => by
            rw [at_ i li, at_ j lj]
            rcases row_apart (i := i) (j := j) (by omega) (by omega) with q | q
            · exact Or.inl q.1
            · exact Or.inr q.2 }
      distinct := fun i j li lj q => by
        rw [at_ i li, at_ j lj] at q
        rcases row_apart (i := i) (j := j) (by omega) (by omega) with r | r
        · exact r.2
        · have := congrArg UInt64.toNat q
          have := r.2
          omega
      room := by rw [sp]; decide
      top := by rw [sp]; decide }

end PerpUpG0004.EntryProofs
