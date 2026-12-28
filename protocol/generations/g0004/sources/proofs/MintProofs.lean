/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Where the depositors' instructions can create a share: nowhere but in the execution of a deposit, and there not
  while the pool counts no share. A run is said to make no mint call when it behaves the same with every MintTo
  refused. Every theorem is about the function that the program calls, for every state of the memory and for every
  behaviour of the called programs.
-/
import PerpUpG0003.Steps
import PerpUpG0004.Wrapper.LpDispatch
import PerpUpG0004.EmptiedProofs

set_option autoImplicit false

namespace PerpUpG0004.MintProofs

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004 PerpUpG0004.Wrapper

/-- Every call but a Token MintTo (7) or MintToChecked (14) with its three accounts. -/
def NotMint : Calls := fun m i => ¬ (i.metasLen = 3 ∧ (m i.dataPtr = 7 ∨ m i.dataPtr = 14))

/-- `f` makes no mint call, wherever it is started. -/
class NoMint {α : Type} (f : SolanaM α) : Prop where
  none : ∀ s, Only NotMint f s

instance (priority := low) silent_noMint {α : Type} (f : SolanaM α) [Silent f] : NoMint f := ⟨fun s => (quiet f s).only _⟩

instance bind_noMint {α β : Type} (m : SolanaM α) (f : α → SolanaM β) [a : NoMint m] [b : ∀ x, NoMint (f x)] : NoMint (m >>= f) :=
  ⟨fun s => only_bind (a.none s) fun x t _ => (b x).none t⟩

instance ite_noMint {α : Type} (c : Prop) [Decidable c] (f g : SolanaM α) [a : NoMint f] [b : NoMint g] : NoMint (if c then f else g) := by
  split <;> assumption

/-- Shows that the functions named make no mint call, given that what they call makes none. -/
macro "no_mint" " [" ds:ident,* "]" : tactic =>
  `(tactic| (unfold $[$ds]*; repeat' (first | infer_instance | refine @bind_noMint _ _ _ _ ?_ (fun _ => ?_) | split | dsimp only)))

/-! ### What a call is given: the words written before it are still there -/

/-- The bytes below `p + lo` are as they were. -/
def Kept (p : UInt64) (lo : Nat) (s t : SvmState) : Prop := ∀ k : UInt64, k.toNat < lo → t.mem (p + k) = s.mem (p + k)

theorem Kept.refl (p : UInt64) (lo : Nat) (s : SvmState) : Kept p lo s s := fun _ _ => rfl

theorem Kept.trans {p : UInt64} {lo : Nat} {s t u : SvmState} (a : Kept p lo s t) (b : Kept p lo t u) : Kept p lo s u :=
  fun k l => (b k l).trans (a k l)

theorem Kept.of_mem {p : UInt64} {lo : Nat} {s t : SvmState} (h : t = s) : Kept p lo s t := h ▸ Kept.refl p lo s

theorem put8 {r : SvmState} {a q : UInt64} {v : UInt8} (h : q ≠ a) : (r.writeU8 a v).mem q = r.mem q := by
  simp [SvmState.writeU8, h]

theorem put16 {r : SvmState} {a q : UInt64} {v : UInt16} (h0 : q ≠ a) (h1 : q ≠ a + 1) : (r.writeU16 a v).mem q = r.mem q := by
  unfold SvmState.writeU16
  rw [put8 h1, put8 h0]

theorem put32 {r : SvmState} {a q : UInt64} {v : UInt32} (h0 : q ≠ a) (h1 : q ≠ a + 1) (h2 : q ≠ a + 2) (h3 : q ≠ a + 3) :
    (r.writeU32 a v).mem q = r.mem q := by
  unfold SvmState.writeU32
  rw [put16 h2 (by rw [UInt64.add_assoc]; exact h3), put16 h0 h1]

theorem put64 {r : SvmState} {a q v : UInt64} (h : ∀ j : UInt64, j.toNat < 8 → q ≠ a + j) : (r.writeU64 a v).mem q = r.mem q := by
  have h0 := h 0 (by decide)
  rw [UInt64.add_zero] at h0
  unfold SvmState.writeU64
  rw [put32 (h 4 (by decide)) (by rw [UInt64.add_assoc]; exact h 5 (by decide)) (by rw [UInt64.add_assoc]; exact h 6 (by decide))
    (by rw [UInt64.add_assoc]; exact h 7 (by decide)), put32 h0 (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide))]

theorem apart {p o k : UInt64} (j : UInt64) (l : k.toNat < o.toNat + j.toNat) (w : o.toNat + j.toNat < 2 ^ 64) : p + k ≠ p + o + j := by
  rw [UInt64.add_assoc]
  intro e
  have z := congrArg UInt64.toNat ((UInt64.add_right_inj p).mp e)
  rw [UInt64.toNat_add] at z
  omega

theorem kept8 {p o : UInt64} {lo : Nat} {s : SvmState} {v : UInt8} (a : lo ≤ o.toNat) : Kept p lo s (s.writeU8 (p + o) v) := by
  intro k l
  have w := o.toNat_lt
  have z := apart (p := p) (o := o) (k := k) 0 (by simp; omega) (by simp; omega)
  rw [UInt64.add_zero] at z
  exact put8 z

theorem kept32 {p o : UInt64} {lo : Nat} {s : SvmState} {v : UInt32} (a : lo ≤ o.toNat) (w : o.toNat + 4 ≤ 2 ^ 64) :
    Kept p lo s (s.writeU32 (p + o) v) := by
  intro k l
  have z (j : UInt64) (i : j.toNat < 4) : p + k ≠ p + o + j := apart j (by omega) (by omega)
  have z0 := z 0 (by decide)
  rw [UInt64.add_zero] at z0
  exact put32 z0 (z 1 (by decide)) (z 2 (by decide)) (z 3 (by decide))

theorem kept64 {p o v : UInt64} {lo : Nat} {s : SvmState} (a : lo ≤ o.toNat) (w : o.toNat + 8 ≤ 2 ^ 64) : Kept p lo s (s.writeU64 (p + o) v) :=
  fun k l => put64 fun j i => apart j (by omega) (by omega)

theorem store8_kept {p o q : UInt64} {lo : Nat} {v : UInt8} {u : Unit} {s t : SvmState} (h : storeU8 (p + o) q v s = .ok u t)
    (a : lo ≤ (o + q).toNat) : Kept p lo s t := by
  rw [store8_ok.mp h, UInt64.add_assoc]; exact kept8 a

theorem store32_kept {p o q : UInt64} {lo : Nat} {v : UInt32} {u : Unit} {s t : SvmState} (h : storeU32 (p + o) q v s = .ok u t)
    (a : lo ≤ (o + q).toNat) (w : (o + q).toNat + 4 ≤ 2 ^ 64) : Kept p lo s t := by
  simp only [storeU32, rawStoreU32, SvmStep.ok.injEq, true_and] at h
  rw [← h, UInt64.add_assoc]; exact kept32 a w

theorem store64_kept {p o q v : UInt64} {lo : Nat} {u : Unit} {s t : SvmState} (h : storeU64 (p + o) q v s = .ok u t)
    (a : lo ≤ (o + q).toNat) (w : (o + q).toNat + 8 ≤ 2 ^ 64) : Kept p lo s t := by
  rw [store64_ok.mp h, UInt64.add_assoc]; exact kept64 a w

theorem get16 {s t : SvmState} {a : UInt64} (h0 : t.mem a = s.mem a) (h1 : t.mem (a + 1) = s.mem (a + 1)) : t.readU16 a = s.readU16 a := by
  simp only [SvmState.readU16, h0, h1]

theorem get32 {s t : SvmState} {a : UInt64} (h0 : t.mem a = s.mem a) (h1 : t.mem (a + 1) = s.mem (a + 1)) (h2 : t.mem (a + 2) = s.mem (a + 2))
    (h3 : t.mem (a + 3) = s.mem (a + 3)) : t.readU32 a = s.readU32 a := by
  simp only [SvmState.readU32, h0, h1, h2, h3]

theorem get64 {s t : SvmState} {a : UInt64} (h : ∀ j : UInt64, j.toNat < 8 → t.mem (a + j) = s.mem (a + j)) : t.readU64 a = s.readU64 a := by
  have h0 := h 0 (by decide)
  rw [UInt64.add_zero] at h0
  have e (j i : UInt64) (l : (j + i).toNat < 8) : t.mem (a + j + i) = s.mem (a + j + i) := by rw [UInt64.add_assoc]; exact h _ l
  unfold SvmState.readU64
  rw [get32 h0 (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide)), get32 (a := a + 4) (h 4 (by decide)) (e 4 1 (by decide))
    (e 4 2 (by decide)) (e 4 3 (by decide))]

theorem read_kept {p o : UInt64} {lo : Nat} {s t : SvmState} (h : Kept p lo s t) (l : o.toNat + 8 ≤ lo) (w : o.toNat + 8 ≤ 2 ^ 64) :
    t.readU64 (p + o) = s.readU64 (p + o) :=
  get64 fun j i => by rw [UInt64.add_assoc]; exact h _ (by rw [UInt64.toNat_add]; omega)

/-- The words that `writeInstruction` leaves: how many accounts, and where the data lies. -/
theorem instruction_words {p program list n data len : UInt64} {u : Unit} {s t : SvmState}
    (h : CPI.writeInstruction p program list n data len s = .ok u t) :
    t.readU64 (p + 16) = n ∧ t.readU64 (p + 24) = data ∧ Kept p 0 s t ∧ ∀ k : UInt64, 40 ≤ k.toNat → t.mem (p + k) = s.mem (p + k) := by
  steps [CPI.writeInstruction] at h
  subst h
  have keep {o q v : UInt64} {r : SvmState} (l : o.toNat + 8 ≤ q.toNat) (w : q.toNat + 8 ≤ 2 ^ 64) :
      (r.writeU64 (p + q) v).readU64 (p + o) = r.readU64 (p + o) :=
    read_kept (lo := q.toNat) (kept64 (Nat.le_refl _) w) l (by omega)
  refine ⟨?_, ?_, fun k l => absurd l (Nat.not_lt_zero _), fun k l => ?_⟩
  · rw [keep (by decide) (by decide), keep (by decide) (by decide), SvmState.readU64_writeU64_same]
  · rw [keep (by decide) (by decide), SvmState.readU64_writeU64_same]
  · have out {o v : UInt64} {r : SvmState} (l8 : o.toNat + 8 ≤ 40) : (r.writeU64 (p + o) v).mem (p + k) = r.mem (p + k) := by
      refine put64 fun j i => ?_
      rw [UInt64.add_assoc]
      intro e
      have z := congrArg UInt64.toNat ((UInt64.add_right_inj p).mp e)
      rw [UInt64.toNat_add] at z
      omega
    have z := out (o := 0) (v := program) (r := s) (by decide)
    rw [UInt64.add_zero] at z
    rw [out (by decide), out (by decide), out (by decide), out (by decide), z]

/-- A call with another number of accounts than three is no mint. -/
theorem other_count {ix infos n seeds k count : UInt64} {s : SvmState} (h : s.readU64 (ix + 16) = count) (c : count ≠ 3) :
    Only NotMint (sysInvokeSignedC ix infos n seeds k) s :=
  only_call fun m => c (h.symm.trans m.1)

/-- A call whose first data byte is neither 7 nor 14 is no mint. -/
theorem other_data {ix infos n seeds k data : UInt64} {s : SvmState} {b : UInt8} (h : s.readU64 (ix + 24) = data) (d : s.mem data = b)
    (b7 : b ≠ 7) (b14 : b ≠ 14) : Only NotMint (sysInvokeSignedC ix infos n seeds k) s :=
  only_call fun m => by
    have z : s.mem (s.readU64 (ix + 24)) = 7 ∨ s.mem (s.readU64 (ix + 24)) = 14 := m.2
    rw [h, d] at z
    exact z.elim b7 b14

/-! ### The signer seeds are written past the instruction -/

instance (v i p l : UInt64) : Silent (part v i p l) := by silent [part]
instance (s : UInt64) (tag : UInt32) (b : UInt8) (k : UInt64) : Silent (seedStart s tag b k) := by silent [seedStart]
instance (s n : UInt64) : Silent (signerFor s n) := by silent [signerFor]
instance (arr i : UInt64) : Silent (acc arr i) := by silent [acc]
instance (a i : UInt64) : Silent (keyAt a i) := by silent [keyAt]
instance (s p : UInt64) : Silent (poolSigns s p) := by silent [poolSigns]

theorem part_kept {p o i q len : UInt64} {lo : Nat} {u : Unit} {s t : SvmState} (h : part (p + o) i q len s = .ok u t)
    (a : lo ≤ (o + 16 * i).toNat) (b : (o + 16 * i).toNat + 8 ≤ 2 ^ 64) (c : lo ≤ (o + (16 * i + 8)).toNat) (d : (o + (16 * i + 8)).toNat + 8 ≤ 2 ^ 64) :
    Kept p lo s t := by
  unfold part at h
  obtain ⟨_, _, h1, h2⟩ := bind_ok.mp h
  exact (store64_kept h1 a b).trans (store64_kept h2 c d)

theorem start_kept {lo : Nat} {p o key : UInt64} {tag : UInt32} {bump : UInt8} {u : Unit} {s t : SvmState} (h : seedStart (p + o) tag bump key s = .ok u t)
    (l : lo ≤ o.toNat) (w : o.toNat ≤ 4096) : Kept p lo s t := by
  have ad (c : UInt64) (small : c.toNat ≤ 64) : (o + c).toNat = o.toNat + c.toNat := by rw [UInt64.toNat_add]; omega
  unfold seedStart at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  obtain ⟨_, _, h3, h4⟩ := bind_ok.mp h
  rw [UInt64.add_assoc p o 32] at h3 h4
  have e32 := ad 32 (by decide)
  have n32 : (32 : UInt64).toNat = 32 := rfl
  refine (store32_kept h1 ?_ ?_).trans ((store8_kept h2 ?_).trans ((part_kept h3 ?_ ?_ ?_ ?_).trans (part_kept h4 ?_ ?_ ?_ ?_)))
  all_goals simp [UInt64.toNat_add]
  all_goals omega

theorem signer_kept {lo : Nat} {p o n v : UInt64} {s t : SvmState} (h : signerFor (p + o) n s = .ok v t) (l : lo ≤ o.toNat) (w : o.toNat ≤ 4096)
    (few : n.toNat ≤ 8) : Kept p lo s t := by
  unfold signerFor at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  obtain ⟨_, _, h3, h4⟩ := bind_ok.mp h
  obtain ⟨-, x⟩ := pure_ok.mp h4
  rw [x]
  rw [UInt64.add_assoc p o 32] at h1
  have n32 : (32 : UInt64).toNat = 32 := rfl
  refine (part_kept h1 ?_ ?_ ?_ ?_).trans ((store64_kept h2 ?_ ?_).trans (store64_kept h3 ?_ ?_))
  all_goals simp [UInt64.toNat_add, UInt64.toNat_mul]
  all_goals omega

theorem pool_kept {lo : Nat} {p o pool v : UInt64} {s t : SvmState} (h : poolSigns (p + o) pool s = .ok v t) (l : lo ≤ o.toNat) (w : o.toNat ≤ 4000) :
    Kept p lo s t := by
  have n32' : (32 : UInt64).toNat = 32 := rfl
  have e32 : (o + 32).toNat = o.toNat + 32 := by rw [UInt64.toNat_add]; omega
  unfold poolSigns at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨_, x⟩ := load8_ok.mp h1
  rw [x] at h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  obtain ⟨_, _, h3, h4⟩ := bind_ok.mp h
  rw [UInt64.add_assoc p o 32] at h3
  have n2 : (2 : UInt64).toNat = 2 := rfl
  refine (start_kept h2 l (by omega)).trans ((part_kept h3 ?_ ?_ ?_ ?_).trans (signer_kept h4 l (by omega) (by decide)))
  all_goals simp [UInt64.toNat_add]
  all_goals omega

/-! ### Every call of the depositors' part -/

theorem key_same_state {a i x : UInt64} {s t : SvmState} (h : keyAt a i s = .ok x t) : t = s := by
  steps [keyAt, acc] at h
  obtain ⟨_, _, ⟨-, rfl⟩, -, rfl⟩ := h
  rfl

instance (e v : UInt64) (w g : UInt64) (a : UInt64) : Silent (entry e v a w.toUInt8 g.toUInt8) := by silent [entry]
instance (a b c d e : UInt64) : Silent (collateralCall a b c d e) := by silent [collateralCall, entry]
instance (a b c d e : UInt64) : Silent (payoutCall a b c d e) := by silent [payoutCall, entry]

/-- Seven or eight accounts, then the pool's seeds, then the call. -/
theorem signed_tail {buf pool infos k n count program list data len : UInt64} {s : SvmState} (c : count ≠ 3) :
    Only NotMint (CPI.writeInstruction buf program list count data len >>= fun _ => poolSigns (buf + 632) pool >>= fun seeds =>
      sysInvokeSignedC buf infos n seeds k >>= fun rc => SolanaM.require (rc == 0) rc) s := by
  refine only_bind (NoMint.none _) fun _ t h1 => only_bind (NoMint.none _) fun seeds v h2 =>
    only_bind (other_count ?_ c) fun _ _ _ => NoMint.none _
  exact (read_kept (pool_kept (lo := 40) h2 (by decide) (by decide)) (by decide) (by decide)).trans (instruction_words h1).1

instance moveCollateral_noMint (block tokens op amount : UInt64) : NoMint (moveCollateral block tokens op amount) := ⟨fun s => by
  unfold moveCollateral
  refine only_bind (NoMint.none _) fun buf _ _ => only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ => ?_
  refine only_bind (NoMint.none _) fun _ t h1 => only_bind (NoMint.none _) fun _ u h2 => only_bind (NoMint.none _) fun _ v h3 =>
    only_bind (other_count (count := 7) ?_ (by decide)) fun _ _ _ => NoMint.none _
  rw [(load64_ok.mp h2).2] at h3
  exact (read_kept (pool_kept (lo := 40) h3 (by decide) (by decide)) (by decide) (by decide)).trans (instruction_words h1).1⟩

instance withdrawPositioned_noMint (block tokens amount : UInt64) : NoMint (withdrawPositioned block tokens amount) := ⟨fun s => by
  unfold withdrawPositioned
  refine only_bind (NoMint.none _) fun buf _ _ => only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ =>
    only_bind (by unfold entry; exact NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ => ?_
  refine only_bind (NoMint.none _) fun _ t h1 => only_bind (NoMint.none _) fun _ u h2 => only_bind (NoMint.none _) fun _ v h3 =>
    only_bind (other_count (count := 8) ?_ (by decide)) fun _ _ _ => NoMint.none _
  rw [(load64_ok.mp h2).2] at h3
  exact (read_kept (pool_kept (lo := 40) h3 (by decide) (by decide)) (by decide) (by decide)).trans (instruction_words h1).1⟩

instance withdrawBuffer_noMint (block amount : UInt64) : NoMint (withdrawBuffer block amount) := ⟨fun s => by
  unfold withdrawBuffer
  refine only_bind (NoMint.none _) fun buf _ _ => only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ =>
    only_bind (NoMint.none _) fun _ _ _ => ?_
  refine only_bind (NoMint.none _) fun _ t h1 => only_bind (NoMint.none _) fun _ u h2 => only_bind (NoMint.none _) fun _ v h3 =>
    only_bind (other_count (count := 7) ?_ (by decide)) fun _ _ _ => NoMint.none _
  rw [(load64_ok.mp h2).2] at h3
  exact (read_kept (pool_kept (lo := 40) h3 (by decide) (by decide)) (by decide) (by decide)).trans (instruction_words h1).1⟩

instance claimReward_noMint (block amount : UInt64) : NoMint (claimReward block amount) := ⟨fun s => by
  unfold claimReward
  refine only_bind (NoMint.none _) fun buf _ _ => only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ =>
    only_bind (NoMint.none _) fun _ _ _ => ?_
  refine only_bind (NoMint.none _) fun _ t h1 => only_bind (NoMint.none _) fun pool u h2 => only_bind (NoMint.none _) fun bump v h3 =>
    only_bind (NoMint.none _) fun _ w h4 => only_bind (NoMint.none _) fun _ x h5 => only_bind (other_count (count := 7) ?_ (by decide))
      fun _ _ _ => NoMint.none _
  rw [(load64_ok.mp h2).2] at h3
  rw [(load8_ok.mp h3).2] at h4
  exact (read_kept ((start_kept (lo := 40) h4 (by decide) (by decide)).trans (signer_kept (lo := 40) h5 (by decide) (by decide) (by decide))) (by decide)
    (by decide)).trans (instruction_words h1).1⟩

instance callRefresh_noMint (block : UInt64) : NoMint (callRefresh block) := ⟨fun s => by
  unfold callRefresh
  refine only_bind (NoMint.none _) fun buf _ _ => only_bind (NoMint.none _) fun _ _ _ =>
    only_bind (by unfold entry; exact NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ =>
    only_bind (by unfold entry; exact NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ =>
    only_bind (by unfold entry; exact NoMint.none _) fun _ _ _ => ?_
  refine only_bind (NoMint.none _) fun _ t h1 => only_bind (NoMint.none _) fun _ u h2 => only_bind (NoMint.none _) fun _ v h3 =>
    only_bind (other_data (data := buf + 256) (b := 10) ?_ ?_ (by decide) (by decide)) fun _ _ _ => NoMint.none _
  all_goals rw [key_same_state h2] at h3
  · exact (instruction_words h3).2.1
  · rw [(instruction_words h3).2.2.2 256 (by decide), store8_ok.mp h1]
    simp [SvmState.writeU8]⟩

instance claimResolved_noMint (block place : UInt64) : NoMint (claimResolved block place) := ⟨fun s => by
  unfold claimResolved
  refine only_bind (NoMint.none _) fun buf _ _ => only_bind (NoMint.none _) fun _ _ _ =>
    only_bind (by unfold entry; exact NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ =>
    only_bind (by unfold entry; exact NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ =>
    only_bind (NoMint.none _) fun _ _ _ => ?_
  refine only_bind (NoMint.none _) fun _ t h1 => only_bind (NoMint.none _) fun _ u h2 =>
    only_bind (other_count (count := 2) (instruction_words h2).1 (by decide)) fun _ _ _ => NoMint.none _⟩

/-- Burn (8) is not MintTo (7): the one call of the two that changes shares. -/
instance changeShares_noMint (block tokens amount : UInt64) : NoMint (changeShares block tokens 8 amount) := ⟨fun s => by
  unfold changeShares
  refine only_bind (NoMint.none _) fun buf _ _ => only_bind (NoMint.none _) fun pool _ _ => only_bind (NoMint.none _) fun _ _ _ =>
    only_bind (by unfold entry; exact NoMint.none _) fun _ _ _ => only_bind (by unfold entry; exact NoMint.none _) fun _ _ _ =>
    only_bind (by unfold entry; exact NoMint.none _) fun _ _ _ => ?_
  refine only_bind (NoMint.none _) fun _ t h1 => only_bind (NoMint.none _) fun _ u h2 => only_bind (NoMint.none _) fun _ v h3 =>
    only_bind (NoMint.none _) fun _ w h4 => only_bind (NoMint.none _) fun seeds x h5 =>
    only_bind (other_data (data := buf + 256) (b := 8) ?_ ?_ (by decide) (by decide)) fun _ _ _ => NoMint.none _
  all_goals rw [key_same_state h3] at h4
  · exact (read_kept (pool_kept (lo := 40) h5 (by decide) (by decide)) (by decide) (by decide)).trans (instruction_words h4).2.1
  · have keeps : Kept buf 257 w x := pool_kept (lo := 257) h5 (by decide) (by decide)
    rw [keeps 256 (by decide), (instruction_words h4).2.2.2 256 (by decide), store64_ok.mp h2, kept64 (p := buf) (o := 257) (lo := 257) (by decide) (by decide) 256 (by decide),
      store8_ok.mp h1]
    simp [SvmState.writeU8]⟩

/-! ### The calls of payments, records and the Token program -/

instance transferSigned_noMint (token source dest pool args : UInt64) : NoMint (transferSigned token source dest pool args) := ⟨fun s => by
  unfold transferSigned
  refine only_bind (NoMint.none _) fun buf _ _ => only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ =>
    only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ =>
    only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ =>
    only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ =>
    only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ => ?_
  refine only_bind (NoMint.none _) fun _ t h1 => only_bind (NoMint.none _) fun bump u h2 => only_bind (NoMint.none _) fun _ v h3 =>
    only_bind (NoMint.none _) fun _ w h4 => only_bind (NoMint.none _) fun _ x h5 =>
    only_bind (other_count (count := 4) ?_ (by decide)) fun _ _ _ => NoMint.none _
  rw [(load8_ok.mp h2).2] at h3
  rw [UInt64.add_assoc buf 344 32] at h4
  have keeps : Kept buf 40 t x := (start_kept (lo := 40) h3 (by decide) (by decide)).trans
    ((part_kept (lo := 40) h4 (by decide) (by decide) (by decide) (by decide)).trans (signer_kept (lo := 40) h5 (by decide) (by decide) (by decide)))
  exact (read_kept keeps (by decide) (by decide)).trans (instruction_words h1).1⟩

instance allocateSigned_noMint (system target size seeds : UInt64) : NoMint (allocateSigned system target size seeds) := ⟨fun s => by
  unfold allocateSigned
  refine only_bind (NoMint.none _) fun buf _ _ => only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ =>
    only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ => ?_
  exact only_bind (NoMint.none _) fun _ t h1 => only_bind (other_count (count := 1) (instruction_words h1).1 (by decide)) fun _ _ _ => NoMint.none _⟩

instance assignSigned_noMint (system target owner seeds : UInt64) : NoMint (assignSigned system target owner seeds) := ⟨fun s => by
  unfold assignSigned
  refine only_bind (NoMint.none _) fun buf _ _ => only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ =>
    only_bind (NoMint.none _) fun _ _ _ => only_bind (by unfold pubkeyCopy; exact NoMint.none _) fun _ _ _ => ?_
  exact only_bind (NoMint.none _) fun _ t h1 => only_bind (other_count (count := 1) (instruction_words h1).1 (by decide)) fun _ _ _ => NoMint.none _⟩

instance systemTransfer_noMint (system source dest amount : UInt64) : NoMint (systemTransfer system source dest amount) := ⟨fun s => by
  unfold systemTransfer
  refine only_bind (NoMint.none _) fun buf _ _ => only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ =>
    only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ =>
    only_bind (NoMint.none _) fun _ _ _ => ?_
  exact only_bind (NoMint.none _) fun _ t h1 => only_bind (other_count (count := 2) (instruction_words h1).1 (by decide)) fun _ _ _ => NoMint.none _⟩

/-- The library's transfer, whose body is private: the same steps. -/
def transferBody (token accounts amount : UInt64) (decimals : UInt8) (signers : Ptr) : SolanaM Unit := do
  let source ← loadU64 accounts 0
  let mint ← loadU64 accounts 8
  let dest ← loadU64 accounts 16
  let authority ← loadU64 accounts 24
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 104
  let data := buf + 328
  storeU8 data 0 12
  storeU64 data 1 amount
  storeU8 data 9 decimals
  CPI.writeMeta metas source 1 0
  CPI.writeMeta (metas + 16) mint 0 0
  CPI.writeMeta (metas + 32) dest 1 0
  CPI.writeMeta (metas + 48) authority 0 1
  CPI.writeAccountInfo infos source
  CPI.writeAccountInfo (infos + 56) mint
  CPI.writeAccountInfo (infos + 112) dest
  CPI.writeAccountInfo (infos + 168) authority
  CPI.writeInstruction buf (AccountView.keyPtr token) metas 4 data 10
  let signersLen : UInt64 := if signers == 0 then 0 else 1
  let rc ← sysInvokeSignedC buf infos 4 signers signersLen
  SolanaM.require (rc == 0) rc

instance transferBody_noMint (token accounts amount : UInt64) (decimals : UInt8) (signers : Ptr) :
    NoMint (transferBody token accounts amount decimals signers) := ⟨fun s => by
  unfold transferBody
  refine only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ =>
    only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun buf _ _ => only_bind (NoMint.none _) fun _ _ _ =>
    only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ =>
    only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ =>
    only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ =>
    only_bind (NoMint.none _) fun _ _ _ => ?_
  exact only_bind (NoMint.none _) fun _ t h1 => only_bind (other_count (count := 4) (instruction_words h1).1 (by decide)) fun _ _ _ => NoMint.none _⟩

instance tokenTransferChecked_noMint (token source mint dest authority amount : UInt64) (decimals : UInt8) :
    NoMint (tokenTransferChecked token source mint dest authority amount decimals) := ⟨fun s => by
  unfold tokenTransferChecked
  refine only_bind (NoMint.none _) fun p _ _ => only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ =>
    only_bind (NoMint.none _) fun _ _ _ => only_bind (NoMint.none _) fun _ _ _ => ?_
  exact (transferBody_noMint token p amount decimals 0).none _⟩

/-- A store below byte 256 of a buffer leaves that byte. -/
theorem data_kept {p o v : UInt64} {r : SvmState} (l : o.toNat + 8 ≤ 256) : (r.writeU64 (p + o) v).mem (p + 256) = r.mem (p + 256) := by
  refine put64 fun j i e => ?_
  rw [UInt64.add_assoc] at e
  have z := congrArg UInt64.toNat ((UInt64.add_right_inj p).mp e)
  rw [UInt64.toNat_add] at z
  have n : (256 : UInt64).toNat = 256 := rfl
  omega

theorem data_kept8 {p o : UInt64} {r : SvmState} {v : UInt8} (l : o.toNat < 256) : (r.writeU8 (p + o) v).mem (p + 256) = r.mem (p + 256) := by
  refine put8 fun e => ?_
  have z : (256 : UInt64) = o := (UInt64.add_right_inj p).mp e
  rw [← z] at l
  exact absurd l (by decide)

theorem meta_data {p o a : UInt64} {w g : UInt8} {u : Unit} {s t : SvmState} (h : CPI.writeMeta (p + o) a w g s = .ok u t)
    (l : o.toNat + 16 ≤ 256) : t.mem (p + 256) = s.mem (p + 256) := by
  have ad (c : UInt64) (small : c.toNat ≤ 64) : (o + c).toNat = o.toNat + c.toNat := by rw [UInt64.toNat_add]; omega
  steps [CPI.writeMeta] at h
  subst h
  simp only [UInt64.add_assoc]
  rw [data_kept8, data_kept8, data_kept]
  all_goals first | (rw [ad _ (by decide)]; simp; omega) | (simp; omega)

theorem info_data {p o a : UInt64} {u : Unit} {s t : SvmState} (h : CPI.writeAccountInfo (p + o) a s = .ok u t)
    (l : o.toNat + 56 ≤ 256) : t.mem (p + 256) = s.mem (p + 256) := by
  have ad (c : UInt64) (small : c.toNat ≤ 64) : (o + c).toNat = o.toNat + c.toNat := by rw [UInt64.toNat_add]; omega
  steps [CPI.writeAccountInfo] at h
  obtain ⟨_, u1, r1, _, u2, r2, _, u3, r3, h⟩ := h
  have e1 : u1 = s := by cases r1; rfl
  have e2 : u2 = u1 := by cases r2; rfl
  have e3 : u3 = u2 := by cases r3; rfl
  rw [e3, e2, e1] at h
  subst h
  simp only [UInt64.add_assoc]
  rw [data_kept8, data_kept8, data_kept8, data_kept, data_kept, data_kept, data_kept, data_kept, data_kept]
  all_goals first | (rw [ad _ (by decide)]; simp; omega) | (simp; omega)

instance burn_noMint (token account mint authority amount : UInt64) : NoMint (tokenBurn token account mint authority amount) := ⟨fun s => by
  unfold tokenBurn
  refine only_bind (NoMint.none _) fun buf _ _ => ?_
  refine only_bind (NoMint.none _) fun _ s1 h1 => only_bind (NoMint.none _) fun _ s2 h2 => only_bind (NoMint.none _) fun _ s3 h3 =>
    only_bind (NoMint.none _) fun _ s4 h4 => only_bind (NoMint.none _) fun _ s5 h5 => only_bind (NoMint.none _) fun _ s6 h6 =>
    only_bind (NoMint.none _) fun _ s7 h7 => only_bind (NoMint.none _) fun _ s8 h8 => only_bind (NoMint.none _) fun _ s9 h9 =>
    only_bind (other_data (data := buf + 256) (b := 8) (instruction_words h9).2.1 ?_ (by decide) (by decide)) fun _ _ _ => NoMint.none _
  have b1 : s1.mem (buf + 256) = 8 := by
    rw [store8_ok.mp h1, UInt64.add_zero]; simp [SvmState.writeU8]
  have b2 : s2.mem (buf + 256) = s1.mem (buf + 256) := by
    rw [store64_ok.mp h2]
    refine put64 fun j i e => ?_
    rw [UInt64.add_assoc (buf + 256), UInt64.add_assoc buf] at e
    have z := congrArg UInt64.toNat ((UInt64.add_right_inj buf).mp e)
    simp [UInt64.toNat_add] at z
    omega
  rw [UInt64.add_assoc] at h4 h5 h7 h8
  rw [(instruction_words h9).2.2.2 256 (by decide), info_data h8 (by decide), info_data h7 (by decide), info_data h6 (by decide),
    meta_data h5 (by decide), meta_data h4 (by decide), meta_data h3 (by decide), b2, b1]⟩

/-! ### Up the call graph: what calls only these makes no mint call either -/

instance (a : AccountView) : NoMint (Wrapper.requireWritable a) := by no_mint [Wrapper.requireWritable]
instance (s n program target : UInt64) : NoMint (seedsDiff s n program target) := by no_mint [seedsDiff]
instance (pool : AccountView) (program : Ptr) : NoMint (lpPool pool program) := by no_mint [lpPool]
instance (a : AccountView) (key : Ptr) (err : UInt64) : NoMint (requireKey a key err) := by no_mint [requireKey]
instance (block p : Ptr) : NoMint (marketBindings block p) := by no_mint [marketBindings]
instance (packed key program target : UInt64) : NoMint (addressDiff packed key program target) := by no_mint [addressDiff]
instance (p : Ptr) (w0 w1 w2 w3 : UInt64) : NoMint (keyIs p w0 w1 w2 w3) := by no_mint [keyIs]
instance (a : AccountView) : NoMint (requireQuoteMint a) := by no_mint [requireQuoteMint]
instance (a : AccountView) : NoMint (requireTokenProgram a) := by no_mint [requireTokenProgram]
instance (a : AccountView) : NoMint (requireCore a) := by no_mint [requireCore]
instance (block p program : Ptr) : NoMint (paymentBindings block p program) := by no_mint [paymentBindings]
instance (a : AccountView) : NoMint (ownedByCore a) := by no_mint [ownedByCore]
instance (market : AccountView) (p : Ptr) : NoMint (marketStatus market p) := by no_mint [marketStatus]
instance (market : AccountView) (p : Ptr) : NoMint (knownMarket market p) := by no_mint [knownMarket]
instance (arr : Ptr) (i : UInt64) : NoMint (dataAt arr i) := by no_mint [dataAt]
instance (a mint : AccountView) : NoMint (holdsMint a mint) := by no_mint [holdsMint]
instance (a : AccountView) : NoMint (initialised a) := by no_mint [initialised]
instance (a mint : AccountView) (owner : Ptr) : NoMint (tokensOf a mint owner) := by no_mint [tokensOf]
instance (block : Ptr) : NoMint (checkFeeAccounts block) := by no_mint [checkFeeAccounts]
instance (field : Ptr) (amount : UInt64) : NoMint (raise field amount) := by no_mint [raise]
instance (p : Ptr) (amount : UInt64) : NoMint (creditTreasury p amount) := by no_mint [creditTreasury]
instance (a : AccountView) : NoMint (balance a) := by no_mint [balance]
instance (entryPtr info : UInt64) (a : AccountView) (writable signer : UInt8) : NoMint (entry entryPtr info a writable signer) := by no_mint [entry]
instance (block : Ptr) (reward : UInt64) : NoMint (collectReward block reward) := by no_mint [collectReward]
instance (portfolio : AccountView) : NoMint (capital portfolio) := by no_mint [capital]
instance (block : Ptr) (amount : UInt64) : NoMint (depositEscrowed block amount) := by no_mint [depositEscrowed]
instance (block p : Ptr) (reward : UInt64) : NoMint (splitReward block p reward) := by no_mint [splitReward]
instance (block : Ptr) (status : UInt64) : NoMint (takeBuffer block status) := by no_mint [takeBuffer]
instance (block p : Ptr) : NoMint (settleFees block p) := by no_mint [settleFees]
instance (arr program : Ptr) : NoMint (settleFeesAlone arr program) := by no_mint [settleFeesAlone]
instance (a mint : AccountView) (owner : Ptr) : NoMint (usable a mint owner) := by no_mint [usable]
instance (dest quote : AccountView) : NoMint (requireTreasury dest quote) := by no_mint [requireTreasury]
instance (field : Ptr) (amount : UInt64) : NoMint (lower field amount) := by no_mint [lower]
instance (arr program : Ptr) : NoMint (claimFees arr program) := by no_mint [claimFees]
instance (a : AccountView) : NoMint (requireSigned a) := by no_mint [requireSigned]
instance (arr : Ptr) : NoMint (checkAsker arr) := by no_mint [checkAsker]
instance (p : Ptr) : NoMint (systemKey p) := by no_mint [systemKey]
instance (a : AccountView) : NoMint (requireSystem a) := by no_mint [requireSystem]
instance (a : AccountView) : NoMint (undelegated a) := by no_mint [undelegated]
instance (arr data p : Ptr) : NoMint (checkDeposit arr data p) := by no_mint [checkDeposit]
instance (clock : Ptr) : NoMint (readClock clock) := by no_mint [readClock]
instance (ask : Ptr) : NoMint (askTime ask) := by no_mint [askTime]
instance (ask arr data program : Ptr) : NoMint (startAsk ask arr data program) := by no_mint [startAsk]
instance (s pool user : Ptr) (nonce : UInt32) : NoMint (requestSeeds s pool user nonce) := by no_mint [requestSeeds]
instance (s n program : UInt64) (target : AccountView) (err : UInt64) : NoMint (canonicalBump s n program target err) := by no_mint [canonicalBump]
instance (a : AccountView) : NoMint (absent a) := by no_mint [absent]
instance (ask : Ptr) : NoMint (checkNewRequest ask) := by no_mint [checkNewRequest]
instance (target : AccountView) (fund : UInt64) : NoMint (requireFunded target fund) := by no_mint [requireFunded]
instance (s n : UInt64) (bump : UInt8) : NoMint (recordSigner s n bump) := by no_mint [recordSigner]
instance (payer target system : AccountView) (fund : UInt64) : NoMint (fundAddress payer target system fund) := by no_mint [fundAddress]
instance (payer system target : AccountView) (program fund size seeds : UInt64) : NoMint (createRecord payer system target program fund size seeds) := by no_mint [createRecord]
instance (ask : Ptr) : NoMint (createRequest ask) := by no_mint [createRequest]
instance (ask : Ptr) : NoMint (writeRequest ask) := by no_mint [writeRequest]
instance (arr data program : Ptr) : NoMint (requestDeposit arr data program) := by no_mint [requestDeposit]
instance (a : AccountView) (owner : Ptr) : NoMint (quoteAccountOf a owner) := by no_mint [quoteAccountOf]
instance (arr data p : Ptr) : NoMint (checkRedeem arr data p) := by no_mint [checkRedeem]
instance (s pool holder : Ptr) (number : UInt32) : NoMint (lotSeeds s pool holder number) := by no_mint [lotSeeds]
instance (ask : Ptr) (lot : AccountView) : NoMint (checkNewLot ask lot) := by no_mint [checkNewLot]
instance (rentBase rentPerByte size : UInt64) : NoMint (fundTarget rentBase rentPerByte size) := by no_mint [fundTarget]
instance (data : Ptr) : NoMint (redeemFund data) := by no_mint [redeemFund]
instance (data : Ptr) : NoMint (lotFund data) := by no_mint [lotFund]
instance (arr way : Ptr) (lock : UInt64) : NoMint (lockShares arr way lock) := by no_mint [lockShares]
instance (ask p : Ptr) (lot : AccountView) (fund : UInt64) (bump : UInt8) : NoMint (reserveLot ask p lot fund bump) := by no_mint [reserveLot]
instance (ask p data : Ptr) (lot : AccountView) : NoMint (openWithLot ask p data lot) := by no_mint [openWithLot]
instance (ask p data : Ptr) : NoMint (openWithoutLot ask p data) := by no_mint [openWithoutLot]
instance (arr data program : Ptr) : NoMint (requestRedeem arr data program) := by no_mint [requestRedeem]
instance (dest mint : AccountView) : NoMint (requireDestinationWritable dest mint) := by no_mint [requireDestinationWritable]
instance (arr p : Ptr) : NoMint (collectAccounts arr p) := by no_mint [collectAccounts]
instance (s n program : UInt64) (target : AccountView) (err : UInt64) : NoMint (requireStored s n program target err) := by no_mint [requireStored]
instance (a pool : AccountView) (program : Ptr) : NoMint (lpRequest a pool program) := by no_mint [lpRequest]
instance (dest mint : AccountView) (owner : Ptr) (owed : UInt64) : NoMint (checkComponent dest mint owner owed) := by no_mint [checkComponent]
instance (token source dest pool : AccountView) (args : Ptr) : NoMint (payFromEscrow token source dest pool args) := by no_mint [payFromEscrow]
instance (arr : Ptr) (escrow dest mint amount : UInt64) : NoMint (payComponent arr escrow dest mint amount) := by no_mint [payComponent]
instance (p : Ptr) : NoMint (clearKey p) := by no_mint [clearKey]
instance (a dest : AccountView) : NoMint (giveBack a dest) := by no_mint [giveBack]
instance (a dest : AccountView) : NoMint (closeRequest a dest) := by no_mint [closeRequest]
instance (arr program : Ptr) : NoMint (collectRequest arr program) := by no_mint [collectRequest]
instance (lot pool holder : AccountView) (program : Ptr) : NoMint (recordedLot lot pool holder program) := by no_mint [recordedLot]
instance (d e : Ptr) : NoMint (Wrapper.lotDue d e) := by no_mint [Wrapper.lotDue]
instance (s pool : Ptr) (epoch : UInt64) : NoMint (epochEndSeeds s pool epoch) := by no_mint [epochEndSeeds]
instance (epochEnd pool : AccountView) (program : Ptr) (epoch : UInt64) : NoMint (settledEpoch epochEnd pool program epoch) := by no_mint [settledEpoch]
instance (a dest : AccountView) : NoMint (closeLot a dest) := by no_mint [closeLot]
instance (arr program : Ptr) : NoMint (collectLocked arr program) := by no_mint [collectLocked]
instance (way : Ptr) (dest mint : AccountView) (amount : UInt64) : NoMint (owedTo way dest mint amount) := by no_mint [owedTo]
instance (way : Ptr) (owedQuote owedShares : UInt64) : NoMint (recordEnd way owedQuote owedShares) := by no_mint [recordEnd]
instance (way : Ptr) (escrow dest mint : AccountView) (amount : UInt64) : NoMint (payAsset way escrow dest mint amount) := by no_mint [payAsset]
instance (way : Ptr) : NoMint (closeEnded way) := by no_mint [closeEnded]
instance (way : Ptr) (escrow dest mint : AccountView) : NoMint (giveAssetBack way escrow dest mint) := by no_mint [giveAssetBack]
instance (arr way r : Ptr) : NoMint (returnAsset arr way r) := by no_mint [returnAsset]
instance (terms : Ptr) (trial : UInt64) : NoMint (productFits terms trial) := by no_mint [productFits]
theorem search_noMint (terms : Ptr) (n : Nat) : ∀ low high : UInt64, high.toNat - low.toNat = n → NoMint (searchQuotient terms low high) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro low high e
    rw [searchQuotient]
    split
    · rename_i h
      refine @bind_noMint _ _ _ _ inferInstance (fun _ => ?_)
      split
      · exact ih _ (e ▸ search_up h) _ _ rfl
      · exact ih _ (e ▸ search_down h) _ _ rfl
    · infer_instance

instance (terms : Ptr) (low high : UInt64) : NoMint (searchQuotient terms low high) := search_noMint terms _ low high rfl
instance (shares ordinary total equity available : UInt64) : NoMint (payableShares shares ordinary total equity available) := by no_mint [payableShares]
instance (mint : AccountView) : NoMint (supply mint) := by no_mint [supply]
instance (block v : Ptr) (dest : AccountView) (amount : UInt64) : NoMint (withdraw block v dest amount) := by no_mint [withdraw]
instance (arr way v : Ptr) (pay lock : UInt64) : NoMint (redeem arr way v pay lock) := by no_mint [redeem]
instance (arr way r v : Ptr) : NoMint (executeRedemption arr way r v) := by no_mint [executeRedemption]
instance (arr program count : UInt64) : NoMint (checkCancelAccounts arr program count) := by no_mint [checkCancelAccounts]
instance (r : Ptr) : NoMint (hasLot r) := by no_mint [hasLot]
instance (arr p r : Ptr) : NoMint (checkCancelAsset arr p r) := by no_mint [checkCancelAsset]
instance (lot pool : AccountView) (r program : Ptr) : NoMint (reservedLot lot pool r program) := by no_mint [reservedLot]
instance (a : AccountView) (size magic : UInt64) : NoMint (feedRecord a size magic) := by no_mint [feedRecord]
instance (f clock : Ptr) : NoMint (publicationInterrupted f clock) := by no_mint [publicationInterrupted]
instance (e f r : Ptr) : NoMint (roundExists e f r) := by no_mint [roundExists]
instance (f clock : Ptr) : NoMint (limitIsArmed f clock) := by no_mint [limitIsArmed]
instance (arr r : Ptr) (byOwner : Bool) : NoMint (checkCancellation arr r byOwner) := by no_mint [checkCancellation]
instance (arr way r : Ptr) (byOwner : Bool) : NoMint (returnCancelled arr way r byOwner) := by no_mint [returnCancelled]
instance (arr program count : UInt64) : NoMint (cancelLpRequest arr program count) := by no_mint [cancelLpRequest]
instance (block : Ptr) : NoMint (blockWritable block) := by no_mint [blockWritable]
instance (block p program : Ptr) : NoMint (blockBindings block p program) := by no_mint [blockBindings]
instance (arr program : Ptr) : NoMint (checkSettleAccounts arr program) := by no_mint [checkSettleAccounts]
instance (arr p program : Ptr) : NoMint (checkEpochEnd arr p program) := by no_mint [checkEpochEnd]
instance (leg key : Ptr) (index found : UInt64) : NoMint (seePlace leg key index found) := by no_mint [seePlace]
instance (block : Ptr) : NoMint (poolPlace block) := by no_mint [poolPlace]
instance (block : Ptr) : NoMint (claimPool block) := by no_mint [claimPool]
instance (market : AccountView) (p : Ptr) : NoMint (marketSwept market p) := by no_mint [marketSwept]
instance (block : Ptr) (place : UInt64) : NoMint (legAt block place) := by no_mint [legAt]
instance (block : Ptr) : NoMint (holdsPosition block) := by no_mint [holdsPosition]
instance (price mintRef : AccountView) (clock : Ptr) : NoMint (evidenceUsable price mintRef clock) := by no_mint [evidenceUsable]
instance (block clock : Ptr) (status : UInt64) (priced : Bool) : NoMint (checkValuation block clock status priced) := by no_mint [checkValuation]
instance (block : Ptr) (status : UInt64) : NoMint (refreshPool block status) := by no_mint [refreshPool]
instance (block p : Ptr) : NoMint (prepareSettlement block p) := by no_mint [prepareSettlement]
instance (a b : UInt64) : NoMint (sum64 a b) := by no_mint [sum64]
instance (block : Ptr) : NoMint (pendingProfit block) := by no_mint [pendingProfit]
instance (market : AccountView) (p : Ptr) : NoMint (poolBuffer market p) := by no_mint [poolBuffer]
instance (block v : Ptr) : NoMint (readValues block v) := by no_mint [readValues]
instance (v : Ptr) : NoMint (cohortPayment v) := by no_mint [cohortPayment]
instance (arr program : Ptr) (bump : UInt8) (fund pay : UInt64) : NoMint (writeEpochEnd arr program bump fund pay) := by no_mint [writeEpochEnd]
instance (arr data program : Ptr) : NoMint (settleLocked arr data program) := by no_mint [settleLocked]
instance (arr data program : Ptr) : NoMint (checkRedeemer arr data program) := by no_mint [checkRedeemer]
instance (data v : Ptr) : NoMint (terminalPayment data v) := by no_mint [terminalPayment]
instance (arr data program : Ptr) : NoMint (redeemResolved arr data program) := by no_mint [redeemResolved]
instance (block p : Ptr) : NoMint (requireOwnerless block p) := by no_mint [requireOwnerless]
instance (block program : Ptr) : NoMint (recoverOrphan block program) := by no_mint [recoverOrphan]
instance (arr program count : UInt64) : NoMint (checkExecution arr program count) := by no_mint [checkExecution]
instance (arr r clock : Ptr) : NoMint (pricesRequest arr r clock) := by no_mint [pricesRequest]
instance (market : AccountView) (slot : UInt64) : NoMint (overdue market slot) := by no_mint [overdue]

/-! ### No share is created, path by path -/

/-- **The depositors' instructions other than the execution of a request make no mint call**, whatever the accounts
    hold. -/
theorem no_share_outside_execution (arr data program count : UInt64) (s : SvmState) :
    Only NotMint (requestDeposit arr data program) s ∧ Only NotMint (requestRedeem arr data program) s ∧
    Only NotMint (cancelLpRequest arr program count) s ∧ Only NotMint (collectRequest arr program) s ∧
    Only NotMint (collectLocked arr program) s ∧ Only NotMint (settleLocked arr data program) s ∧
    Only NotMint (redeemResolved arr data program) s ∧ Only NotMint (recoverOrphan arr program) s ∧
    Only NotMint (settleFeesAlone arr program) s ∧ Only NotMint (claimFees arr program) s :=
  ⟨NoMint.none s, NoMint.none s, NoMint.none s, NoMint.none s, NoMint.none s, NoMint.none s, NoMint.none s, NoMint.none s,
    NoMint.none s, NoMint.none s⟩

/-- Inside the execution of a request, neither the return nor the redemption makes a mint call. -/
theorem no_share_by_redemption (arr way r v : UInt64) (s : SvmState) :
    Only NotMint (returnAsset arr way r) s ∧ Only NotMint (executeRedemption arr way r v) s :=
  ⟨NoMint.none s, NoMint.none s⟩

/-- **A deposit executed while the pool counts no share makes no mint call.** `v` holds the values that the
    execution read. -/
theorem no_share_by_deposit {arr way r v : UInt64} {s : SvmState} (zero : s.readU64 (v + PoolVal.total) = 0) :
    Only NotMint (executeDeposit arr way r v) s := by
  unfold executeDeposit
  refine only_bind (NoMint.none _) fun amount s1 h1 => ?_
  obtain ⟨-, x1⟩ := load64_ok.mp h1
  rw [x1]
  refine only_bind (NoMint.none _) fun total s2 h2 => ?_
  obtain ⟨e2, x2⟩ := load64_ok.mp h2
  rw [x2]
  refine only_bind (NoMint.none _) fun equity s3 h3 => ?_
  obtain ⟨-, x3⟩ := load64_ok.mp h3
  rw [x3]
  refine only_bind (NoMint.none _) fun profit s4 h4 => ?_
  obtain ⟨-, x4⟩ := load64_ok.mp h4
  rw [x4]
  refine only_bind (NoMint.none _) fun buffer s5 h5 => ?_
  obtain ⟨-, x5⟩ := load64_ok.mp h5
  rw [x5]
  refine only_bind (NoMint.none _) fun least s6 _ => ?_
  rw [show total = 0 from e2.trans zero, EmptiedProofs.nothing_deposited]
  exact (inferInstance : NoMint (returnAsset arr way r)).none s6

/-- **A redemption that is priced and executed makes no mint call.** The kind of the request is read before any call. -/
theorem no_share_by_priced_redemption {arr way r clock : UInt64} {s : SvmState} (redeem : s.readU8 (r + Req.kind) ≠ 0) :
    Only NotMint (executePriced arr way r clock) s := by
  unfold executePriced
  refine only_bind (NoMint.none _) fun v s1 h1 => only_bind (NoMint.none _) fun e s2 h2 => only_bind (NoMint.none _) fun kind s3 h3 => ?_
  have m1 : s1.mem = s.mem := by
    simp only [stackAlloc, rawStackAlloc, SvmStep.ok.injEq] at h1
    rw [← h1.2]
  have m2 : s2 = s1 := by
    steps [dataAt, acc] at h2
    obtain ⟨_, _, ⟨-, rfl⟩, -, rfl⟩ := h2
    rfl
  obtain ⟨e3, -⟩ := load8_ok.mp h3
  have k : (kind == 0) = false := by
    rw [beq_eq_false_iff_ne, e3, m2]
    unfold SvmState.readU8 at redeem ⊢
    rwa [m1]
  simp only [k, Bool.false_eq_true, ite_false]
  repeat' (first | infer_instance | exact NoMint.none _ | refine only_bind (NoMint.none _) (fun _ _ _ => ?_) | split | dsimp only)

end PerpUpG0004.MintProofs
