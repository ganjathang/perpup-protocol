/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A record account can be created: the System program accepts the three calls of `createRecord`. lean-svm proves that for the
  same calls of its own `allocateRecord`, which fills the tables of two of them in another order; here both orders are shown to
  leave the same tables.
-/
import LeanSVM.Verify.DslCreateRecordWorks
import PerpUpG0004.LpCreated
import PerpUpG0004.CheckGoes

set_option autoImplicit false

namespace PerpUpG0004.RecordGoes

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open LeanSVM.Verify.SystemCall LeanSVM.Verify.CallAccepted LeanSVM.Verify.CpiInvokeAuto

/-! ### Two orders of writing -/

section
variable {s t : SvmState} {p x : UInt64}

/-- One byte written to two memories: they agree wherever they did, and in the byte. -/
theorem byte_both (v : UInt8) (h : s.mem x = t.mem x ∨ x = p) : (s.writeU8 p v).mem x = (t.writeU8 p v).mem x := by
  simp only [SvmState.writeU8]
  rcases h with h | h
  · rw [h]
  · simp [h]

theorem both8 (v : UInt8) (h : s.mem x = t.mem x) : (s.writeU8 p v).mem x = (t.writeU8 p v).mem x := byte_both v (.inl h)

theorem both16 (v : UInt16) (h : s.mem x = t.mem x ∨ x = p ∨ x = p + 1) : (s.writeU16 p v).mem x = (t.writeU16 p v).mem x := by
  unfold SvmState.writeU16
  rcases h with h | h | h
  · exact byte_both _ (.inl (byte_both _ (.inl h)))
  · exact byte_both _ (.inl (byte_both _ (.inr h)))
  · exact byte_both _ (.inr h)

theorem both32 (v : UInt32) (w : p.toNat + 4 < 2 ^ 64) (h : s.mem x = t.mem x ∨ p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 4) :
    (s.writeU32 p v).mem x = (t.writeU32 p v).mem x := by
  have at_ (o : UInt64) (l : o.toNat < 4) (e : x.toNat = p.toNat + o.toNat) : x = p + o := UInt64.toNat_inj.mp (by rw [plus (by omega)]; exact e)
  have three : p + 3 = p + 2 + 1 := by rw [UInt64.add_assoc]; rfl
  unfold SvmState.writeU32
  by_cases a : x.toNat = p.toNat
  · exact both16 _ (.inl (both16 _ (.inr (.inl (UInt64.toNat_inj.mp a)))))
  by_cases b : x.toNat = p.toNat + 1
  · exact both16 _ (.inl (both16 _ (.inr (.inr (at_ 1 (by decide) b)))))
  by_cases c : x.toNat = p.toNat + 2
  · exact both16 _ (.inr (.inl (at_ 2 (by decide) c)))
  by_cases d : x.toNat = p.toNat + 3
  · exact both16 _ (.inr (.inr ((at_ 3 (by decide) d).trans three)))
  exact both16 _ (.inl (both16 _ (.inl (h.resolve_right (by omega)))))

/-- One word written to two memories. -/
theorem both64 (v : UInt64) (w : p.toNat + 8 < 2 ^ 64) (h : s.mem x = t.mem x ∨ p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 8) :
    (s.writeU64 p v).mem x = (t.writeU64 p v).mem x := by
  have p4 : (p + 4).toNat = p.toNat + 4 := plus (n := 4) (by simp; omega)
  unfold SvmState.writeU64
  by_cases c : p.toNat + 4 ≤ x.toNat ∧ x.toNat < p.toNat + 8
  · exact both32 _ (by omega) (.inr (by omega))
  · exact both32 _ (by omega) (.inl (both32 _ (by omega) (h.imp_right fun r => by omega)))
end

/-- The entry and the description of the account at `a` in the block at `b`, with what is read from the account. -/
def seated (b a len : UInt64) (g w e : UInt8) (s : SvmState) : SvmState :=
  let s := ((s.writeU64 (b + 40 + 0) (a + 8)).writeU8 (b + 40 + 8) 1).writeU8 (b + 40 + 9) 1
  let s := (((s.writeU64 (b + 56 + 0) (a + 8)).writeU64 (b + 56 + 8) (a + 72)).writeU64 (b + 56 + 16) len).writeU64 (b + 56 + 24) (a + 88)
  ((((s.writeU64 (b + 56 + 32) (a + 40)).writeU64 (b + 56 + 40) 0).writeU8 (b + 56 + 48) g).writeU8 (b + 56 + 49) w).writeU8 (b + 56 + 50) e

section
variable {b a : UInt64} {s t : SvmState}

theorem seated_both {x len : UInt64} {g w e : UInt8} (fit : b.toNat + 112 < 2 ^ 64) (h : s.mem x = t.mem x) :
    (seated b a len g w e s).mem x = (seated b a len g w e t).mem x := by
  have n (o p : UInt64) (l : o.toNat + p.toNat ≤ 104) : (b + o + p).toNat + 8 < 2 ^ 64 := by
    have e : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
    rw [plus (by omega)]; omega
  unfold seated
  dsimp only
  refine both8 _ (both8 _ (both8 _ (both64 _ (n _ _ (by decide)) (.inl (both64 _ (n _ _ (by decide)) (.inl ?_))))))
  refine both64 _ (n _ _ (by decide)) (.inl (both64 _ (n _ _ (by decide)) (.inl (both64 _ (n _ _ (by decide)) (.inl (both64 _ (n _ _ (by decide)) (.inl ?_)))))))
  exact both8 _ (both8 _ (both64 _ (n _ _ (by decide)) (.inl h)))

theorem seat_goes {β : Type} (f : SolanaM β) (fit : b.toNat + 112 ≤ STACK_MEM_HI.toNat) (l : Account a) :
    (writeMeta (b + 40) a 1 1 >>= fun _ => writeAccountInfo (b + 56) a >>= fun _ => f) s =
      f (seated b a (s.readU64 (a + 80)) (s.readU8 (a + 1)) (s.readU8 (a + 2)) (s.readU8 (a + 3)) s) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have h1 := l.1; have h2 := l.2
  have e40 : (b + 40).toNat = b.toNat + 40 := plus (n := 40) (by simp; omega)
  obtain ⟨s1, m⟩ : ∃ t, writeMeta (b + 40) a 1 1 s = .ok () t := ⟨_, rfl⟩
  have k := (entry_ok m (by omega)).2
  have ad (o : UInt64) (l : o.toNat ≤ 88) : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  have v0 : s1.readU64 (a + 80) = s.readU64 (a + 80) := k.r64 (by rw [ad 80 (by decide)]; simp; omega) (by rw [ad 80 (by decide)]; simp; omega)
  have v1 : s1.readU8 (a + 1) = s.readU8 (a + 1) := k.mem _ (by rw [ad 1 (by decide)]; omega)
  have v2 : s1.readU8 (a + 2) = s.readU8 (a + 2) := k.mem _ (by rw [ad 2 (by decide)]; omega)
  have v3 : s1.readU8 (a + 3) = s.readU8 (a + 3) := k.mem _ (by rw [ad 3 (by decide)]; omega)
  rw [← v0, ← v1, ← v2, ← v3]
  cases m
  rfl

theorem seated_wrote {len : UInt64} {g w e : UInt8} (fit : b.toNat + 112 < 2 ^ 64) : Wrote (b.toNat + 40) 72 s (seated b a len g w e s) := by
  have n (o p : UInt64) (l : 40 ≤ o.toNat + p.toNat ∧ o.toNat + p.toNat ≤ 104) {v : UInt64} {y : SvmState} :
      Wrote (b.toNat + 40) 72 y (y.writeU64 (b + o + p) v) := by
    have e : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
    have e : (b + o + p).toNat = b.toNat + o.toNat + p.toNat := by rw [plus (by omega), e]
    exact (wrote64 y (by omega)).wide (by omega) (by omega)
  have m (o p : UInt64) (l : 40 ≤ o.toNat + p.toNat ∧ o.toNat + p.toNat ≤ 111) {v : UInt8} {y : SvmState} :
      Wrote (b.toNat + 40) 72 y (y.writeU8 (b + o + p) v) := by
    have e : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
    have e : (b + o + p).toNat = b.toNat + o.toNat + p.toNat := by rw [plus (by omega), e]
    exact (wrote8 y).wide (by omega) (by omega)
  unfold seated
  dsimp only
  have h := ((n 40 0 (by decide) (v := a + 8) (y := s)).also (m 40 8 (by decide) (v := 1))).also (m 40 9 (by decide) (v := 1))
  have h := (((h.also (n 56 0 (by decide) (v := a + 8))).also (n 56 8 (by decide) (v := a + 72))).also (n 56 16 (by decide) (v := len))).also
    (n 56 24 (by decide) (v := a + 88))
  exact (((h.also (n 56 32 (by decide) (v := a + 40))).also (n 56 40 (by decide) (v := 0))).also (m 56 48 (by decide) (v := g))).also
    (m 56 49 (by decide) (v := w)) |>.also (m 56 50 (by decide) (v := e))

/-- **The order does not matter.** `D` are the data of the call, written behind the tables: the same bytes to every memory. -/
theorem either_order {D : SvmState → SvmState} {len n : UInt64} {g w e : UInt8} (fit : b.toNat + 112 + n.toNat < 2 ^ 64)
    (wr : ∀ y, Wrote (b.toNat + 112) n.toNat y (D y)) (same : ∀ y z x, b.toNat + 112 ≤ x.toNat ∧ x.toNat < b.toNat + 112 + n.toNat → (D y).mem x = (D z).mem x)
    (only : ∀ y, D y = { y with mem := (D y).mem }) : D (seated b a len g w e s) = seated b a len g w e (D s) := by
  have m : (D (seated b a len g w e s)).mem = (seated b a len g w e (D s)).mem := by
    funext x
    by_cases r : b.toNat + 112 ≤ x.toNat ∧ x.toNat < b.toNat + 112 + n.toNat
    · exact (same _ s x r).trans ((seated_wrote (by omega)).mem x (by omega)).symm
    · exact ((wr _).mem x (by omega)).trans (seated_both (by omega) ((wr s).mem x (by omega)).symm)
  have h1 := only (seated b a len g w e s)
  have h2 : seated b a len g w e (D s) = { D s with mem := (seated b a len g w e (D s)).mem } := rfl
  rw [h1, h2, m, only s]
  rfl
end

/-! ### The two calls in both orders -/

theorem after {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {a : α} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  show SolanaM.bind m f s = _
  unfold SolanaM.bind
  rw [h]

theorem allocate_same {j a size g : UInt64} {s : SvmState} (l : Account a) (room : 128 < s.stackSp.toNat) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    allocateSigned j a size g s = DslCreateRecord.cpiExecAllocate j a size g s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have h1 := l.1; have h2 := l.2
  obtain ⟨b, s0, al⟩ : ∃ b s0, stackAlloc 128 s = .ok b s0 := ⟨_, _, rfl⟩
  obtain ⟨e, -, -⟩ := alloc_ok al (by decide) (Nat.le_of_lt room)
  have n128 : (128 : UInt64).toNat = 128 := rfl
  have b112 : (b + 112).toNat = b.toNat + 112 := plus (n := 112) (by simp; omega)
  have b116 : (b + 116).toNat = b.toNat + 116 := plus (n := 116) (by simp; omega)
  have q4 : b + 112 + 4 = b + 116 := by rw [UInt64.add_assoc]; rfl
  let D (y : SvmState) := (y.writeU32 (b + 112) 8).writeU64 (b + 116) size
  have wr (y : SvmState) : Wrote (b.toNat + 112) (12 : UInt64).toNat y (D y) := by
    have n12 : (12 : UInt64).toNat = 12 := rfl
    exact ((wrote32 y (by omega)).wide (by omega) (by omega)).also ((wrote64 _ (by omega)).wide (by omega) (by omega))
  have order := either_order (a := a) (s := s0) (D := D) (n := 12) (len := s0.readU64 (a + 80)) (g := s0.readU8 (a + 1)) (w := s0.readU8 (a + 2))
    (e := s0.readU8 (a + 3)) (b := b) (by simp; omega) wr (fun y z x r => by
      have n12 : (12 : UInt64).toNat = 12 := rfl
      by_cases c : x.toNat < b.toNat + 116
      · exact both64 _ (by omega) (.inl (both32 _ (by omega) (.inr (by omega))))
      · exact both64 _ (by omega) (.inr (by omega))) (fun _ => rfl)
  have ad (o : UInt64) (l : o.toNat ≤ 88) : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  have b80 : (80 : UInt64).toNat = 80 := rfl
  have n12 : (12 : UInt64).toNat = 12 := rfl
  have v0 : (D s0).readU64 (a + 80) = s0.readU64 (a + 80) := (wr s0).r64 (by rw [ad 80 (by decide)]; omega) (by rw [ad 80 (by decide)]; omega)
  have v1 : (D s0).readU8 (a + 1) = s0.readU8 (a + 1) := (wr s0).mem _ (by rw [ad 1 (by decide)]; omega)
  have v2 : (D s0).readU8 (a + 2) = s0.readU8 (a + 2) := (wr s0).mem _ (by rw [ad 2 (by decide)]; omega)
  have v3 : (D s0).readU8 (a + 3) = s0.readU8 (a + 3) := (wr s0).mem _ (by rw [ad 3 (by decide)]; omega)
  unfold allocateSigned DslCreateRecord.cpiExecAllocate
  rw [after al, after al, seat_goes _ (by omega) l]
  refine (after (a := ()) (store32_ok.mpr rfl)).trans ((after (a := ()) (store64_ok.mpr rfl)).trans ?_)
  refine Eq.trans ?_ (after (a := ()) (store32_ok.mpr rfl)).symm
  refine Eq.trans ?_ (after (a := ()) (store64_ok.mpr rfl)).symm
  rw [UInt64.add_zero, q4, show (s0.writeU32 (b + 112) 8).writeU64 (b + 116) size = D s0 from rfl, seat_goes _ (by omega) l, v0, v1, v2, v3, ← order]

/-- The id of the program lies above the stack. -/
theorem assign_same {j a own g : UInt64} {s : SvmState} (l : Account a) (room : 152 < s.stackSp.toNat) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (ng : STACK_MEM_HI.toNat ≤ own.toNat ∧ own.toNat + 32 < 2 ^ 64) : assignSigned j a own g s = DslCreateRecord.cpiExecAssign j a own g s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have h1 := l.1; have h2 := l.2
  obtain ⟨b, s0, al⟩ : ∃ b s0, stackAlloc 152 s = .ok b s0 := ⟨_, _, rfl⟩
  obtain ⟨e, -, -⟩ := alloc_ok al (by decide) (Nat.le_of_lt room)
  have n152 : (152 : UInt64).toNat = 152 := rfl
  have b112 : (b + 112).toNat = b.toNat + 112 := plus (n := 112) (by simp; omega)
  have bd (o : UInt64) (l : o.toNat ≤ 24) : (b + 116 + o).toNat = b.toNat + 116 + o.toNat := by
    have b116 : (b + 116).toNat = b.toNat + 116 := plus (n := 116) (by simp; omega)
    rw [plus (by omega), b116]
  have b0 : (b + 116).toNat = b.toNat + 116 := plus (n := 116) (by simp; omega)
  have b8 := bd 8 (by decide); have b16 := bd 16 (by decide); have b24 := bd 24 (by decide)
  have m8 : (8 : UInt64).toNat = 8 := rfl
  have m16 : (16 : UInt64).toNat = 16 := rfl
  have m24 : (24 : UInt64).toNat = 24 := rfl
  have q4 : b + 112 + 4 = b + 116 := by rw [UInt64.add_assoc]; rfl
  have n36 : (36 : UInt64).toNat = 36 := rfl
  obtain ⟨k, ek⟩ : ∃ k, k = readPubkey s0 own := ⟨_, rfl⟩
  let D (y : SvmState) := writePubkey (y.writeU32 (b + 112) 1) (b + 116) k
  have wr (y : SvmState) : Wrote (b.toNat + 112) (36 : UInt64).toNat y (D y) :=
    ((((wrote32 y (by omega)).wide (by omega) (by omega)).also ((wrote64 _ (by omega)).wide (by omega) (by omega))).also
      ((wrote64 _ (by omega)).wide (by omega) (by omega))).also ((wrote64 _ (by omega)).wide (by omega) (by omega)) |>.also
      ((wrote64 _ (by omega)).wide (by omega) (by omega))
  have copy (y : SvmState) (h : readPubkey y own = k) : pubkeyCopy (b + 116) own (y.writeU32 (b + 112) 1) = .ok () (D y) := by
    have w := wrote32 y (p := b + 112) (v := 1) (by omega)
    have r : readPubkey (y.writeU32 (b + 112) 1) own = k := (key_same (by omega) fun x l _ => w.mem x (by omega)).trans h
    refine (pubkeyCopy_ok_iff _ _ _ _ ?_ (by omega) (by omega)).mpr (by rw [r])
    unfold spansDisjoint; left; show (b + 116).toNat + 32 ≤ _; omega
  have order := either_order (a := a) (s := s0) (D := D) (n := 36) (len := s0.readU64 (a + 80)) (g := s0.readU8 (a + 1)) (w := s0.readU8 (a + 2))
    (e := s0.readU8 (a + 3)) (b := b) (by simp; omega) wr (fun y z x r => by
      show (((((y.writeU32 (b + 112) 1).writeU64 (b + 116) k.w0).writeU64 (b + 116 + 8) k.w1).writeU64 (b + 116 + 16) k.w2).writeU64 (b + 116 + 24) k.w3).mem x =
        (((((z.writeU32 (b + 112) 1).writeU64 (b + 116) k.w0).writeU64 (b + 116 + 8) k.w1).writeU64 (b + 116 + 16) k.w2).writeU64 (b + 116 + 24) k.w3).mem x
      by_cases c4 : b.toNat + 140 ≤ x.toNat
      · exact both64 _ (by omega) (.inr (by omega))
      refine both64 _ (by omega) (.inl ?_)
      by_cases c3 : b.toNat + 132 ≤ x.toNat
      · exact both64 _ (by omega) (.inr (by omega))
      refine both64 _ (by omega) (.inl ?_)
      by_cases c2 : b.toNat + 124 ≤ x.toNat
      · exact both64 _ (by omega) (.inr (by omega))
      refine both64 _ (by omega) (.inl ?_)
      by_cases c1 : b.toNat + 116 ≤ x.toNat
      · exact both64 _ (by omega) (.inr (by omega))
      exact both64 _ (by omega) (.inl (both32 _ (by omega) (.inr (by omega))))) (fun _ => rfl)
  have ad (o : UInt64) (l : o.toNat ≤ 88) : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  have b80 : (80 : UInt64).toNat = 80 := rfl
  have v0 : (D s0).readU64 (a + 80) = s0.readU64 (a + 80) := (wr s0).r64 (by rw [ad 80 (by decide)]; omega) (by rw [ad 80 (by decide)]; omega)
  have v1 : (D s0).readU8 (a + 1) = s0.readU8 (a + 1) := (wr s0).mem _ (by rw [ad 1 (by decide)]; omega)
  have v2 : (D s0).readU8 (a + 2) = s0.readU8 (a + 2) := (wr s0).mem _ (by rw [ad 2 (by decide)]; omega)
  have v3 : (D s0).readU8 (a + 3) = s0.readU8 (a + 3) := (wr s0).mem _ (by rw [ad 3 (by decide)]; omega)
  have far : readPubkey (seated b a (s0.readU64 (a + 80)) (s0.readU8 (a + 1)) (s0.readU8 (a + 2)) (s0.readU8 (a + 3)) s0) own = k :=
    (key_same (by omega) fun x l _ => (seated_wrote (by omega)).mem x (by omega)).trans ek.symm
  unfold assignSigned DslCreateRecord.cpiExecAssign
  rw [after al, after al, seat_goes _ (by omega) l]
  refine (after (a := ()) (store32_ok.mpr rfl)).trans ((after (copy _ far)).trans ?_)
  refine Eq.trans ?_ (after (a := ()) (store32_ok.mpr rfl)).symm
  rw [UInt64.add_zero, q4]
  refine Eq.trans ?_ (after (copy s0 ek.symm)).symm
  rw [seat_goes _ (by omega) l, v0, v1, v2, v3, ← order]

/-- The stack that the allocation uses. -/
theorem allocate_ran {j a size g : UInt64} {s t : SvmState} (run : DslCreateRecord.cpiExecAllocate j a size g s = .ok () t) (l : Account a)
    (room : 128 < s.stackSp.toNat) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) : t.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ t.stackSp.toNat + 128 := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have h := (LpCreated.allocate_runs (system := j) (size := size) (seeds := g) (by omega) (by omega) l).2 _ _ ((allocate_same l room top).trans run)
  exact ⟨h.ran.low, h.ran.room⟩

/-! ### The account -/

section
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ixd : ByteArray} {pid : Pubkey} {B : TxSlotBundle c ms sg ixd pid ms.length}
  {s : SvmState} {i j k : Fin ms.length}

/-- **A record account can be created.** The address is unused and may be written; the payer signed; if the address lacks lamports, the
    payer is a wallet that has them; and the seeds sign for the address in every memory in which only what the first calls change is
    different. Every called program obeys the rule `CpiPolicyNested`, under which the System program answers as the runtime model's. -/
theorem create_goes (R : Ready B s) (full : B.nonDup j = true) (system : B.key j = systemProgId) (P : Granted B i true true) (T : Granted B k true false)
    (differ : B.key i ≠ B.key k) {program fund size seeds : UInt64} (safe : DslCreateRecord.KeySafe (B.slotPtr i.val) (B.slotPtr k.val) program)
    (below : (B.slotPtr k.val).toNat < 2 ^ 62) (room : STACK_MEM_LO.toNat + 480 < s.stackSp.toNat) (policy : CpiPolicyNested pid s.cpiHandler)
    (empty : s.readU64 (B.slotPtr k.val + 80) = 0) (owner : accOwner s (B.slotPtr k.val) = systemProgId)
    (pays : s.readU64 (B.slotPtr k.val + 72) < fund → s.readU64 (B.slotPtr i.val + 80) = 0 ∧ accOwner s (B.slotPtr i.val) = systemProgId ∧
      fund.toNat ≤ (s.readU64 (B.slotPtr k.val + 72)).toNat + (s.readU64 (B.slotPtr i.val + 72)).toNat)
    (small : size ≤ 10240) (allocated : s.txDataAllocated.toNat + 40960 ≤ MAX_TX_DATA_ALLOC.toNat)
    (signs : ∀ m : UInt64 → UInt8, (∀ x, s.stackSp.toNat ≤ x.toNat → ¬ Moved (B.slotPtr i.val) (B.slotPtr k.val) size x → m x = s.mem x) →
      cpiSignedBySeeds m (pubkeyToBytes pid) (B.slotPtr k.val + 8) seeds 1 = true) :
    ∃ t, createRecord (B.slotPtr i.val) (B.slotPtr j.val) (B.slotPtr k.val) program fund size seeds s = .ok () t ∧ SameCaller 40960 s t ∧
      DslCreateRecord.CreateRecordPost s t (B.slotPtr j.val) (B.slotPtr i.val) (B.slotPtr k.val) program size
        (DslCreateRecord.topUp (s.readU64 (B.slotPtr k.val + 72)) fund) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have low : STACK_MEM_LO.toNat = 0x200000000 := rfl
  have top := R.top
  obtain ⟨t, run, same⟩ := allocateRecord_works R full system P.full (P.write rfl).1 T differ safe room policy empty owner
    (fun l => ⟨P, pays l⟩) small allocated signs
  have ne : i ≠ k := fun h => differ (congrArg B.key h)
  have L := { DslCreateRecord.layout_of_slots B full P.full T.full ne with ownerSafe := safe }
  refine ⟨t, ?_, same, DslCreateRecord.allocateRecord_ok policy rfl ⟨by omega, top⟩ L run⟩
  have at_ : Account (B.slotPtr k.val) := by
    have h := DslCreateRecord.slot_bounds B T.full
    exact ⟨by omega, below⟩
  have idj := (R.slot full).1.trans system
  unfold DslCreateRecord.allocateRecord at run
  obtain ⟨_, z, c0, run⟩ := bind_ok.mp run
  rw [requireCreatable_works R full system P.full (P.write rfl).1 T differ empty owner] at c0
  obtain rfl : s = z := (SvmStep.ok.inj c0).2
  obtain ⟨_, s1, f, run⟩ := bind_ok.mp run
  obtain ⟨_, s2, a1, a2⟩ := bind_ok.mp run
  obtain ⟨d1, u1, hand, -⟩ := DslCreateRecord.topUp_ok policy rfl (by omega) top L idj
    (fun h => differ ((R.slot P.full).1.symm.trans (h.trans (R.slot T.full).1))) f
  have two := allocate_ran a1 at_ (by omega) (by omega)
  unfold createRecord
  refine bind_ok.mpr ⟨(), s1, f, bind_ok.mpr ⟨(), s2, (allocate_same at_ (by omega) (by omega)).trans a1, ?_⟩⟩
  exact (assign_same at_ (by omega) (by omega) ⟨by have := safe.lo; omega, safe.noWrap⟩).trans a2
end

end PerpUpG0004.RecordGoes
