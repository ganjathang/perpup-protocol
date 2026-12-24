/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What the proofs of the Wrapper and of the Curve share: a signed `TransferChecked` as it lies in the stack block, the
  accounts of an instruction, and steps through a handler that make no call.
-/
import PerpUpG0003.Steps

namespace PerpUpG0003.Payment

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps

/-- An account of the instruction lies where the runtime puts accounts. -/
def Account (a : UInt64) : Prop := ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat < 2 ^ 62

/-- A token transfer, named by the accounts of the instruction that take part in it. -/
structure Transfer where
  token : UInt64
  source : UInt64
  mint : UInt64
  dest : UInt64
  signer : UInt64
  amount : UInt64

/-- The call `inv`, made with the memory `m`, asks for exactly this transfer: `TransferChecked` with six decimals. -/
def Asks (c : Transfer) (m : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  inv.progKeyPtr = c.token + 8 ∧ inv.metasLen = 4 ∧ inv.dataLen = 10 ∧
    decodeCpiMetas m inv.metasPtr 4 = [⟨c.source + 8, true, false⟩, ⟨c.mint + 8, false, false⟩, ⟨c.dest + 8, true, false⟩, ⟨c.signer + 8, false, true⟩] ∧
    m inv.dataPtr = 12 ∧ memReadU64 m (inv.dataPtr + 1) = c.amount ∧ m (inv.dataPtr + 9) = 6 ∧
    InfosOf [c.source, c.mint, c.dest, c.signer] inv

/-- The four accounts of a transfer in a block at `b`, as `transferSigned` lays them out. -/
def Laid (u : SvmState) (b : UInt64) (c : Transfer) : Prop :=
  (Entry u (b + 40) (c.source + 8) 1 0 ∧ Entry u (b + 56) (c.mint + 8) 0 0 ∧ Entry u (b + 72) (c.dest + 8) 1 0 ∧ Entry u (b + 88) (c.signer + 8) 0 1) ∧
  (u.readU64 (b + 104 + 8) = c.source + 72 ∧ u.readU64 (b + 160 + 8) = c.mint + 72 ∧ u.readU64 (b + 216 + 8) = c.dest + 72 ∧ u.readU64 (b + 272 + 8) = c.signer + 72)

theorem laid_ok {b : UInt64} {c : Transfer} {v1 v2 v3 v4 v5 v6 v7 v8 : Unit} {s0 s1 s2 s3 s4 s5 s6 s7 s8 : SvmState} (w : b.toNat + 512 < 2 ^ 64)
    (m1 : writeMeta (b + 40) c.source 1 0 s0 = .ok v1 s1) (i1 : writeAccountInfo (b + 104) c.source s1 = .ok v2 s2)
    (m2 : writeMeta (b + 56) c.mint 0 0 s2 = .ok v3 s3) (i2 : writeAccountInfo (b + 160) c.mint s3 = .ok v4 s4)
    (m3 : writeMeta (b + 72) c.dest 1 0 s4 = .ok v5 s5) (i3 : writeAccountInfo (b + 216) c.dest s5 = .ok v6 s6)
    (m4 : writeMeta (b + 88) c.signer 0 1 s6 = .ok v7 s7) (i4 : writeAccountInfo (b + 272) c.signer s7 = .ok v8 s8) :
    Laid s8 b c ∧ Touched (fun x => b.toNat + 40 ≤ x ∧ x < b.toNat + 328) s0 s8 := by
  have ad (o : UInt64) (l : o.toNat ≤ 511) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have ad8 (o : UInt64) (l : o.toNat ≤ 500) : (b + o + 8).toNat = b.toNat + o.toNat + 8 := by
    have e8 : (8 : UInt64).toNat = 8 := rfl
    rw [plus (by rw [ad o (by omega)]; omega), ad o (by omega)]; rfl
  obtain ⟨e1, f1, t1⟩ := seat_ok (n := 512) m1 i1 (by decide) w
  obtain ⟨e2, f2, t2⟩ := seat_ok (n := 512) m2 i2 (by decide) w
  obtain ⟨e3, f3, t3⟩ := seat_ok (n := 512) m3 i3 (by decide) w
  obtain ⟨e4, f4, t4⟩ := seat_ok (n := 512) m4 i4 (by decide) w
  have t34 := t3.trans t4
  have t24 := t2.trans t34
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have n56 : (56 : UInt64).toNat = 56 := rfl
  have n72 : (72 : UInt64).toNat = 72 := rfl
  have n88 : (88 : UInt64).toNat = 88 := rfl
  have n104 : (104 : UInt64).toNat = 104 := rfl
  have n160 : (160 : UInt64).toNat = 160 := rfl
  have n216 : (216 : UInt64).toNat = 216 := rfl
  have n272 : (272 : UInt64).toNat = 272 := rfl
  simp only [n40, n56, n72, n88, n104, n160, n216, n272] at t1 t2 t3 t4 t34 t24
  have b40 := ad 40 (by decide); have b56 := ad 56 (by decide); have b72 := ad 72 (by decide)
  have b104 := ad8 104 (by decide); have b160 := ad8 160 (by decide); have b216 := ad8 216 (by decide)
  refine ⟨⟨⟨e1.keep t24 (by omega) (fun x h => by omega), e2.keep t34 (by omega) (fun x h => by omega), e3.keep t4 (by omega) (fun x h => by omega), e4⟩,
    t24.word f1 (by omega) (fun x h => by omega), t34.word f2 (by omega) (fun x h => by omega), t4.word f3 (by omega) (fun x h => by omega), f4⟩, ?_⟩
  have all := t1.trans t24
  exact ⟨fun x h => all.mem x (by omega), all.sp, all.calls⟩

theorem Laid.keep {A : Nat → Prop} {s t : SvmState} {b : UInt64} {c : Transfer} (l : Laid s b c) (k : Touched A s t) (w : b.toNat + 512 < 2 ^ 64)
    (h : ∀ x, A x → x < b.toNat + 40 ∨ b.toNat + 328 ≤ x) : Laid t b c := by
  have ad (o : UInt64) (l : o.toNat ≤ 511) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have ad8 (o : UInt64) (l : o.toNat ≤ 500) : (b + o + 8).toNat = b.toNat + o.toNat + 8 := by
    have e8 : (8 : UInt64).toNat = 8 := rfl
    rw [plus (by rw [ad o (by omega)]; omega), ad o (by omega)]; rfl
  have en {o key : UInt64} {x y : UInt8} (e : Entry s (b + o) key x y) (h1 : 40 ≤ o.toNat ∧ o.toNat ≤ 312) : Entry t (b + o) key x y := by
    have := ad o (by omega)
    exact e.keep k (by omega) (fun x z => by have := h x z; omega)
  have wo {o v : UInt64} (e : s.readU64 (b + o + 8) = v) (h1 : 32 ≤ o.toNat ∧ o.toNat ≤ 312) : t.readU64 (b + o + 8) = v := by
    have := ad8 o (by omega)
    exact k.word e (by omega) (fun x z => by have := h x z; omega)
  obtain ⟨⟨e1, e2, e3, e4⟩, f1, f2, f3, f4⟩ := l
  exact ⟨⟨en e1 (by decide), en e2 (by decide), en e3 (by decide), en e4 (by decide)⟩, wo f1 (by decide), wo f2 (by decide), wo f3 (by decide), wo f4 (by decide)⟩

/-- Sending what lies in the block at `b`. -/
theorem Laid.send {u : SvmState} {b seeds k : UInt64} {c : Transfer} (l : Laid u b c) (hd : Head u b (c.token + 8) (b + 40) 4 (b + 328) 10)
    (d : u.readU8 (b + 328) = 12 ∧ u.readU64 (b + 328 + 1) = c.amount ∧ u.readU8 (b + 328 + 9) = 6) (w : b.toNat + 344 < ACC_MEM_LO.toNat)
    (a : Account c.source ∧ Account c.mint ∧ Account c.dest ∧ Account c.signer)
    : Asks c u.mem (callOf u b (b + 104) 4 seeds k) ∧
      Listing (fun y => y ∈ [c.source, c.mint, c.dest, c.signer]) (callOf u b (b + 104) 4 seeds k) ∧ ∀ rc t x, sysInvokeSignedC b (b + 104) 4 seeds k u = .ok rc t →
      b.toNat + 328 ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → t.mem x = u.mem x := by
  obtain ⟨⟨e1, e2, e3, e4⟩, f1, f2, f3, f4⟩ := l
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  have listed : Listing (fun y => y ∈ [c.source, c.mint, c.dest, c.signer]) (callOf u b (b + 104) 4 seeds k) := by
    intro info hm
    change info ∈ decodeCpiInfos u.mem (b + 104) 4 at hm
    have q1 : b + 104 + 56 = b + 160 := by rw [UInt64.add_assoc]; rfl
    have q2 : b + 160 + 56 = b + 216 := by rw [UInt64.add_assoc]; rfl
    have q3 : b + 216 + 56 = b + 272 := by rw [UInt64.add_assoc]; rfl
    have r (q : UInt64) : memReadU64 u.mem q = u.readU64 q := rfl
    have lo4 : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have ad (o : UInt64) (l : o.toNat ≤ 511) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
    have b1 : (b + 104).toNat = b.toNat + 104 := ad 104 (by decide)
    have b2 : (b + 160).toNat = b.toNat + 160 := ad 160 (by decide)
    have b3 : (b + 216).toNat = b.toNat + 216 := ad 216 (by decide)
    have b4 : (b + 272).toNat = b.toNat + 272 := ad 272 (by decide)
    simp only [decodeCpiInfos, q1, q2, q3, r, f1, f2, f3, f4, List.mem_cons, List.not_mem_nil, or_false] at hm
    obtain ⟨g1, g2, g3, g4⟩ := a
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨by dsimp only; omega, c.source, g1.1, g1.2, rfl, by simp⟩
    · exact ⟨by dsimp only; omega, c.mint, g2.1, g2.2, rfl, by simp⟩
    · exact ⟨by dsimp only; omega, c.dest, g3.1, g3.2, rfl, by simp⟩
    · exact ⟨by dsimp only; omega, c.signer, g4.1, g4.2, rfl, by simp⟩
  refine ⟨⟨h1, h3, h5, ?_, ?_, ?_, ?_, ?_⟩, listed, ?_⟩
  · have q1 : b + 40 + 16 = b + 56 := by rw [UInt64.add_assoc]; rfl
    have q2 : b + 56 + 16 = b + 72 := by rw [UInt64.add_assoc]; rfl
    have q3 : b + 72 + 16 = b + 88 := by rw [UInt64.add_assoc]; rfl
    have r (q : UInt64) : memReadU64 u.mem q = u.readU64 q := rfl
    refine (congrArg (fun q => decodeCpiMetas u.mem q 4) h2).trans ?_
    simp only [decodeCpiMetas, q1, q2, q3, r, e1.1, e1.2.1, e1.2.2, e2.1, e2.2.1, e2.2.2, e3.1, e3.2.1, e3.2.2, e4.1, e4.2.1, e4.2.2]
    rfl
  · exact (congrArg u.readU8 h4).trans d.1
  · exact (congrArg (fun q => u.readU64 (q + 1)) h4).trans d.2.1
  · exact (congrArg (fun q => u.readU8 (q + 9)) h4).trans d.2.2
  · intro info hm
    change info ∈ decodeCpiInfos u.mem (b + 104) 4 at hm
    have q1 : b + 104 + 56 = b + 160 := by rw [UInt64.add_assoc]; rfl
    have q2 : b + 160 + 56 = b + 216 := by rw [UInt64.add_assoc]; rfl
    have q3 : b + 216 + 56 = b + 272 := by rw [UInt64.add_assoc]; rfl
    have r (q : UInt64) : memReadU64 u.mem q = u.readU64 q := rfl
    simp only [decodeCpiInfos, q1, q2, q3, r, f1, f2, f3, f4, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨c.source, by simp, rfl⟩
    · exact ⟨c.mint, by simp, rfl⟩
    · exact ⟨c.dest, by simp, rfl⟩
    · exact ⟨c.signer, by simp, rfl⟩
  · intro rc t x call lo hi
    refine call_keeps call hi ?_
    have q1 : b + 104 + 56 = b + 160 := by rw [UInt64.add_assoc]; rfl
    have q2 : b + 160 + 56 = b + 216 := by rw [UInt64.add_assoc]; rfl
    have q3 : b + 216 + 56 = b + 272 := by rw [UInt64.add_assoc]; rfl
    have r (q : UInt64) : memReadU64 u.mem q = u.readU64 q := rfl
    have lo4 : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have ad (o : UInt64) (l : o.toNat ≤ 511) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
    have b1 : (b + 104).toNat = b.toNat + 104 := ad 104 (by decide)
    have b2 : (b + 160).toNat = b.toNat + 160 := ad 160 (by decide)
    have b3 : (b + 216).toNat = b.toNat + 216 := ad 216 (by decide)
    have b4 : (b + 272).toNat = b.toNat + 272 := ad 272 (by decide)
    have up {y : UInt64} (g : Account y) : ACC_MEM_LO.toNat + 32 ≤ (y + 72).toNat ∧ (y + 72).toNat < 2 ^ 63 := by
      have := g.1; have := g.2
      have e : (y + 72).toNat = y.toNat + 72 := plus (by simp; omega)
      omega
    intro info hm
    change info ∈ decodeCpiInfos u.mem (b + 104) 4 at hm
    simp only [decodeCpiInfos, q1, q2, q3, r, f1, f2, f3, f4, List.mem_cons, List.not_mem_nil, or_false] at hm
    obtain ⟨g1, g2, g3, g4⟩ := a
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨(up g1).1, (up g1).2, by dsimp only; omega, Or.inr (by dsimp only; omega)⟩
    · exact ⟨(up g2).1, (up g2).2, by dsimp only; omega, Or.inr (by dsimp only; omega)⟩
    · exact ⟨(up g3).1, (up g3).2, by dsimp only; omega, Or.inr (by dsimp only; omega)⟩
    · exact ⟨(up g4).1, (up g4).2, by dsimp only; omega, Or.inr (by dsimp only; omega)⟩

/-- The ten bytes of the instruction and the head of the call. -/
theorem data_ok {b key list amount : UInt64} {v : Unit} {s t : SvmState} (w : b.toNat + 512 < 2 ^ 64)
    (h : writeInstruction b key list 4 (b + 328) 10 (((s.writeU8 (b + 328) 12).writeU64 (b + 329) amount).writeU8 (b + 337) 6) = .ok v t) :
    Head t b key list 4 (b + 328) 10 ∧ (t.readU8 (b + 328) = 12 ∧ t.readU64 (b + 328 + 1) = amount ∧ t.readU8 (b + 328 + 9) = 6) ∧
      Touched (fun x => x < b.toNat + 40 ∧ b.toNat ≤ x ∨ b.toNat + 328 ≤ x ∧ x < b.toNat + 338) s t := by
  have q1 : b + 328 + 1 = b + 329 := by rw [UInt64.add_assoc]; rfl
  have q9 : b + 328 + 9 = b + 337 := by rw [UInt64.add_assoc]; rfl
  have b0 : (b + 328).toNat = b.toNat + 328 := plus (by simp; omega)
  have b1 : (b + 329).toNat = b.toNat + 329 := plus (by simp; omega)
  have b9 : (b + 337).toNat = b.toNat + 337 := plus (by simp; omega)
  obtain ⟨hd, w4⟩ := head_ok h (by omega)
  have w1 := wrote8 s (p := b + 328) (v := 12)
  have w2 := wrote64 (s.writeU8 (b + 328) 12) (p := b + 329) (v := amount) (by omega)
  have w3 := wrote8 ((s.writeU8 (b + 328) 12).writeU64 (b + 329) amount) (p := b + 337) (v := 6)
  refine ⟨hd, ⟨?_, ?_, ?_⟩, fun x k => ?_, w4.sp, w4.calls⟩
  · refine (w4.mem _ (by omega)).trans ((w3.mem _ (by omega)).trans ((w2.mem _ (by omega)).trans ?_)); simp [SvmState.writeU8]
  · rw [q1, w4.r64 (by omega) (by omega), w3.r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
  · rw [q9]; refine (w4.mem _ (by omega)).trans ?_; simp [SvmState.writeU8]
  · exact (w4.mem _ (by omega)).trans ((w3.mem _ (by omega)).trans ((w2.mem _ (by omega)).trans (w1.mem _ (by omega))))

/-- A payment of nothing is no call. -/
def payment (c : Transfer) : List Calls := if c.amount = 0 then [] else [Asks c]

section
variable {α : Type} {l : List Calls} {P : SvmState → Prop} {s : SvmState}

theorem next_require {c : Bool} {e : UInt64} {f : Unit → SolanaM α} (h : c = true → Runs l P (f ()) s) : Runs l P (SolanaM.require c e >>= f) s :=
  .next fun x t e => by obtain ⟨k, rfl⟩ := require_ok.mp e; exact h k
theorem next_load8 {p o : UInt64} {f : UInt8 → SolanaM α} (h : Runs l P (f (s.readU8 (p + o))) s) : Runs l P (loadU8 p o >>= f) s :=
  .next fun x t e => by obtain ⟨rfl, rfl⟩ := load8_ok.mp e; exact h
theorem next_load64 {p o : UInt64} {f : UInt64 → SolanaM α} (h : Runs l P (f (s.readU64 (p + o))) s) : Runs l P (loadU64 p o >>= f) s :=
  .next fun x t e => by obtain ⟨rfl, rfl⟩ := load64_ok.mp e; exact h
/-- A check that leaves the state as it is. -/
theorem next_same {m : SolanaM Unit} [Silent m] {f : Unit → SolanaM α} (k : ∀ {x t}, m s = .ok x t → t = s) (h : Runs l P (f ()) s) : Runs l P (m >>= f) s :=
  .next fun x t e => by rw [k e]; exact h
theorem next_fact {m : SolanaM Unit} [Silent m] {f : Unit → SolanaM α} {Q : Prop} (k : ∀ {x t}, m s = .ok x t → t = s ∧ Q) (h : Q → Runs l P (f ()) s) :
    Runs l P (m >>= f) s := .next fun x t e => by rw [(k e).1]; exact h (k e).2
end

/-- What an account takes up: header, data and the room for growth. -/
abbrev extent : Nat := 10328

/-- The accounts of an instruction: `n` of them, named by the words of `arr`, which lies in the used stack. The runtime
    places accounts above the stack, and no two of them overlap. -/
structure Input (s : SvmState) (arr : UInt64) (n : Nat) : Prop where
  low : s.stackSp.toNat ≤ arr.toNat
  high : arr.toNat + 8 * n ≤ ACC_MEM_LO.toNat
  acc : ∀ i : UInt64, i.toNat < n → Account (s.readU64 (arr + 8 * i))
  apart : ∀ i j : UInt64, i.toNat < n → j.toNat < n → s.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * j) ∨
    (s.readU64 (arr + 8 * i)).toNat + extent ≤ (s.readU64 (arr + 8 * j)).toNat ∨ (s.readU64 (arr + 8 * j)).toNat + extent ≤ (s.readU64 (arr + 8 * i)).toNat

theorem Input.same {s t : SvmState} {arr : UInt64} {n k : Nat} (h : Input s arr n) (r : Ran k s t) (i : UInt64) (l : i.toNat < n) :
    t.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a := h.low; have b := h.high
  have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
  have e2 : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by rw [plus (by omega), e1]
  exact r.r64 (by omega) (by omega)

theorem Input.keep {s t : SvmState} {arr : UInt64} {n k : Nat} (h : Input s arr n) (r : Ran k s t) : Input t arr n where
  low := Nat.le_trans r.low h.low
  high := h.high
  acc i l := by rw [h.same r i l]; exact h.acc i l
  apart i j l m := by rw [h.same r i l, h.same r j m]; exact h.apart i j l m

/-- Every account of the instruction is such an account. -/
theorem Input.clear {s : SvmState} {arr : UInt64} {n : Nat} (h : Input s arr n) (i : UInt64) (l : i.toNat < n) : Clear s arr n (s.readU64 (arr + 8 * i)) :=
  fun j m => h.apart j i m l

theorem near {s : SvmState} {x : UInt64} (a : Account x) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : Near s x ∧ Near s (x + 88) := by
  have h1 := a.1; have h2 := a.2
  have e : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  unfold Near; omega
/-- A field of an account that the instruction writes. -/
theorem field_high {x o : UInt64} (a : Account x) (l : o.toNat ≤ 4096) : ACC_MEM_LO.toNat ≤ (x + 88 + o).toNat ∧ (x + 88 + o).toNat + 8 < 2 ^ 64 := by
  have h1 := a.1; have h2 := a.2
  have e : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  have e' : (x + 88 + o).toNat = x.toNat + 88 + o.toNat := by rw [plus (by omega), e]
  omega
theorem ran_field {k : Nat} {s t : SvmState} {x o v : UInt64} (r : Ran k s t) (a : Account x) (l : o.toNat ≤ 4096) : Ran k s (t.writeU64 (x + 88 + o) v) :=
  r.wrote (wrote64 _ (field_high a l).2) (field_high a l).1
end PerpUpG0003.Payment
