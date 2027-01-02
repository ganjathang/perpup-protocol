/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The terms of a curve stay as they are in an accepted sale, purchase, reopening or reset: the Curve writes into the record only
  outside the bytes that hold them, and the calls in between may not write the curve account.
-/
import PerpUpG0004.CurveOnce
import PerpUpG0004.CurveTerms

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.CurveKeeps

open LeanSVM LeanSVM.Math LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Curve
  PerpUpG0004.CurveHandlers PerpUpG0004.CallFrame
open PerpUpG0004.CallRules (At KeyApart Unwritten Holds Fenced unwritten_slot address_same AddressOf)

/-! ### The bytes of the terms -/

/-- The bytes of a record that no later instruction writes: the mark, the bump, the epoch, the kind, the coin, the share mint, both
    escrows, the payer and the target (12 to 183), both fees and the time of the opening (208 to 231), the offer (576 to 607), the
    leverage and the price account (648 to 687). -/
def Term (o : UInt64) : Prop :=
  o.toNat < 8 ∨ o.toNat = 9 ∨ 12 ≤ o.toNat ∧ o.toNat < 184 ∨ 208 ≤ o.toNat ∧ o.toNat < 232 ∨ 576 ≤ o.toNat ∧ o.toNat < 608 ∨
    648 ≤ o.toNat ∧ o.toNat < 688

/-- The other bytes of a record. -/
def Own (o : UInt64) : Prop := o.toNat < 688 ∧ ¬ Term o

instance : DecidablePred Term := fun o => by unfold Term; infer_instance
instance : DecidablePred Own := fun o => by unfold Own; infer_instance

/-! ### Functions that write into one block -/

/-- From `s` to `t` only bytes at `b + o` with `P o` changed. -/
structure Put (b : UInt64) (P : UInt64 → Prop) (s t : SvmState) : Prop where
  mem : ∀ a : UInt64, (∀ o, P o → a ≠ b + o) → t.mem a = s.mem a
  sp : t.stackSp = s.stackSp
  setting : settingOf t = settingOf s

theorem Put.refl (b : UInt64) (P : UInt64 → Prop) (s : SvmState) : Put b P s s := ⟨fun _ _ => rfl, rfl, rfl⟩
theorem Put.trans {b : UInt64} {P : UInt64 → Prop} {s t u : SvmState} (x : Put b P s t) (y : Put b P t u) : Put b P s u :=
  ⟨fun a h => (y.mem a h).trans (x.mem a h), y.sp.trans x.sp, y.setting.trans x.setting⟩
theorem Put.mono {b : UInt64} {P Q : UInt64 → Prop} {s t : SvmState} (x : Put b P s t) (h : ∀ o, P o → Q o) : Put b Q s t :=
  ⟨fun a k => x.mem a fun o p => k o (h o p), x.sp, x.setting⟩

/-- Every accepted run of `f` writes only such bytes. -/
class Puts {α : Type} (b : UInt64) (P : UInt64 → Prop) (f : SolanaM α) : Prop where
  put : ∀ (s : SvmState) (a : α) (t : SvmState), f s = .ok a t → Put b P s t

section
variable {α β : Type} {b : UInt64} {P : UInt64 → Prop}

instance (priority := low) puts_reads (f : SolanaM α) [i : Reads f] : Puts b P f := ⟨fun s a t e => by rw [i.same s a t e]; exact .refl ..⟩
theorem puts_bind {m : SolanaM α} {f : α → SolanaM β} (i : Puts b P m) (j : ∀ a, Puts b P (f a)) : Puts b P (m >>= f) := ⟨fun s a t e => by
  obtain ⟨x, u, h1, h2⟩ := bind_ok.mp e
  exact (i.put s x u h1).trans ((j x).put u a t h2)⟩
theorem puts_ite {c : Prop} [Decidable c] {f g : SolanaM α} (i : Puts b P f) (j : Puts b P g) : Puts b P (if c then f else g) := by
  split <;> assumption

theorem write8_mem (s : SvmState) {p a : UInt64} {v : UInt8} (h : a ≠ p) : (s.writeU8 p v).mem a = s.mem a := by
  simp [SvmState.writeU8, h]
theorem write16_mem (s : SvmState) {p a : UInt64} {v : UInt16} (h0 : a ≠ p) (h1 : a ≠ p + 1) : (s.writeU16 p v).mem a = s.mem a := by
  unfold SvmState.writeU16; exact (write8_mem _ h1).trans (write8_mem _ h0)
theorem write32_mem (s : SvmState) {p a : UInt64} {v : UInt32} (h : ∀ k : Fin 4, a ≠ p + UInt64.ofNat k.val) : (s.writeU32 p v).mem a = s.mem a := by
  unfold SvmState.writeU32
  refine (write16_mem _ (h 2) ?_).trans (write16_mem _ ?_ (h 1))
  · rw [UInt64.add_assoc]; exact h 3
  · have := h 0; rwa [show UInt64.ofNat (0 : Fin 4).val = 0 from rfl, UInt64.add_zero] at this
theorem write64_mem (s : SvmState) {p a v : UInt64} (h : ∀ k : Fin 8, a ≠ p + UInt64.ofNat k.val) : (s.writeU64 p v).mem a = s.mem a := by
  unfold SvmState.writeU64
  refine (write32_mem _ fun k => ?_).trans (write32_mem _ fun k => h ⟨k.val, by omega⟩)
  rw [UInt64.add_assoc]
  have := h ⟨4 + k.val, by omega⟩
  rwa [UInt64.ofNat_add] at this

theorem put64 {s : SvmState} {p o v : UInt64} (e : p = b + o) (h : ∀ k : Fin 8, P (o + UInt64.ofNat k.val)) : Put b P s (s.writeU64 p v) :=
  ⟨fun a far => write64_mem s fun k => by rw [e, UInt64.add_assoc]; exact far _ (h k), rfl, rfl⟩
theorem put32 {s : SvmState} {p o : UInt64} {v : UInt32} (e : p = b + o) (h : ∀ k : Fin 4, P (o + UInt64.ofNat k.val)) :
    Put b P s (s.writeU32 p v) :=
  ⟨fun a far => write32_mem s fun k => by rw [e, UInt64.add_assoc]; exact far _ (h k), rfl, rfl⟩
theorem put16 {s : SvmState} {p o : UInt64} {v : UInt16} (e : p = b + o) (h : P o ∧ P (o + 1)) : Put b P s (s.writeU16 p v) :=
  ⟨fun a far => write16_mem s (by rw [e]; exact far _ h.1) (by rw [e, UInt64.add_assoc]; exact far _ h.2), rfl, rfl⟩
theorem put8 {s : SvmState} {p o : UInt64} {v : UInt8} (e : p = b + o) (h : P o) : Put b P s (s.writeU8 p v) :=
  ⟨fun a far => write8_mem s (by rw [e]; exact far _ h), rfl, rfl⟩

/-- A store at `p + off`, where `p` lies `o` behind the block. -/
theorem puts64 {p o off v : UInt64} (e : p = b + o) (h : ∀ k : Fin 8, P (o + off + UInt64.ofNat k.val)) : Puts b P (storeU64 p off v) :=
  ⟨fun s _ t q => by rw [store64_ok.mp q]; exact put64 (by rw [e, UInt64.add_assoc]) h⟩
theorem puts32 {p o off : UInt64} {v : UInt32} (e : p = b + o) (h : ∀ k : Fin 4, P (o + off + UInt64.ofNat k.val)) : Puts b P (storeU32 p off v) :=
  ⟨fun s _ t q => by rw [store32_ok.mp q]; exact put32 (by rw [e, UInt64.add_assoc]) h⟩
theorem puts16 {p o off : UInt64} {v : UInt16} (e : p = b + o) (h : P (o + off) ∧ P (o + off + 1)) : Puts b P (storeU16 p off v) :=
  ⟨fun s _ t q => by cases q; exact put16 (by rw [e, UInt64.add_assoc]) h⟩
theorem puts8 {p o off : UInt64} {v : UInt8} (e : p = b + o) (h : P (o + off)) : Puts b P (storeU8 p off v) :=
  ⟨fun s _ t q => by rw [store8_ok.mp q]; exact put8 (by rw [e, UInt64.add_assoc]) h⟩
/-- A key copied to `p`. -/
theorem puts_key {p o q : UInt64} (e : p = b + o) (h : ∀ k : Fin 32, P (o + UInt64.ofNat k.val)) : Puts b P (pubkeyCopy p q) := by
  have part (i : Nat) (l : i + 8 ≤ 32) (v : UInt64) : Puts b P (rawStoreU64 (p + UInt64.ofNat i) v) := ⟨fun s _ t q => by
    rw [put64_ok.mp q]
    refine put64 (by rw [e, UInt64.add_assoc]) fun k => ?_
    have := h ⟨i + k.val, by omega⟩
    rwa [UInt64.ofNat_add, ← UInt64.add_assoc] at this⟩
  have first (v : UInt64) : Puts b P (rawStoreU64 p v) := by
    have := part 0 (by decide) v
    rwa [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at this
  unfold pubkeyCopy
  exact puts_bind inferInstance fun _ => puts_bind (first _) fun _ => puts_bind inferInstance fun _ => puts_bind (part 8 (by decide) _) fun _ =>
    puts_bind inferInstance fun _ => puts_bind (part 16 (by decide) _) fun _ => puts_bind inferInstance fun _ => part 24 (by decide) _
theorem three {i j k : UInt64} : b + i + j + k = b + (i + j + k) := by simp only [UInt64.add_assoc]

/-- A sum added to the word at `o`. -/
theorem puts_credit {o v : UInt64} (h : ∀ k : Fin 8, P (o + UInt64.ofNat k.val)) : Puts b P (credit (b + o) v) := by
  unfold credit Curve.add
  exact puts_bind (puts_reads _) fun _ => puts_bind (puts_reads _) fun _ =>
    puts64 (o := o) rfl (by simpa only [UInt64.add_zero] using h)
theorem puts_count {o v : UInt64} (h : ∀ k : Fin 8, P (o + UInt64.ofNat k.val)) : Puts b P (count (b + o) v) := by
  unfold count
  exact puts_bind (puts_reads _) fun _ => puts64 (o := o) rfl (by simpa only [UInt64.add_zero] using h)
/-- A store at an offset of the block itself. -/
theorem puts_own64 {o v : UInt64} (h : ∀ k : Fin 8, P (o + UInt64.ofNat k.val)) : Puts b P (storeU64 b o v) :=
  puts64 (o := 0) (UInt64.add_zero _).symm (by simpa only [UInt64.zero_add] using h)
theorem puts_own8 {o : UInt64} {v : UInt8} (h : P o) : Puts b P (storeU8 b o v) :=
  puts8 (o := 0) (UInt64.add_zero _).symm (by simpa only [UInt64.zero_add] using h)
theorem puts_clear {o : UInt64} (h : ∀ i : Fin 4, ∀ k : Fin 8, P (o + UInt64.ofNat (8 * i.val) + UInt64.ofNat k.val)) :
    Puts b P (clearKey (b + o)) := by
  unfold clearKey
  exact puts_bind (puts64 (o := o) rfl (h 0)) fun _ => puts_bind (puts64 (o := o) rfl (h 1)) fun _ =>
    puts_bind (puts64 (o := o) rfl (h 2)) fun _ => puts64 (o := o) rfl (h 3)
end

/-- Shows that the functions named write only the bytes allowed, store by store. -/
macro "puts" " [" ds:ident,* "]" : tactic => `(tactic| (
  unfold $[$ds]*
  repeat' (first
    | with_reducible refine puts_bind ?_ (fun _ => ?_)
    | with_reducible refine puts_ite ?_ ?_
    | (with_reducible refine puts_own64 ?_; decide +kernel)
    | (with_reducible refine puts_own8 ?_; decide +kernel)
    | (with_reducible refine puts_credit ?_; decide +kernel)
    | (with_reducible refine puts_count ?_; decide +kernel)
    | (with_reducible refine puts_clear ?_; decide +kernel)
    | (with_reducible refine puts64 rfl ?_; decide +kernel)
    | (with_reducible refine puts64 (UInt64.add_assoc _ _ _) ?_; decide +kernel) | (with_reducible refine puts64 three ?_; decide +kernel)
    | (with_reducible refine puts8 rfl ?_; decide +kernel)
    | (with_reducible refine puts8 (UInt64.add_assoc _ _ _) ?_; decide +kernel)
    | (with_reducible refine puts16 (UInt64.add_zero _).symm ?_; decide +kernel) | (with_reducible refine puts16 rfl ?_; decide +kernel)
    | (with_reducible refine puts32 (UInt64.add_zero _).symm ?_; decide +kernel) | (with_reducible refine puts32 rfl ?_; decide +kernel)
    | (with_reducible refine puts_key rfl ?_; decide +kernel) | (with_reducible refine puts_key (UInt64.add_assoc _ _ _) ?_; decide +kernel)
    | infer_instance)))

instance (a b d : UInt64) : Reads (mulDiv64Ceil a b d) := ⟨fun s _ t h => by
  rw [LeanSVM.Verify.DslArith.mulDiv64Ceil_eval] at h; split at h <;> cases h; rfl⟩
instance (c a b : UInt64) : Reads (outFor c a b) := by only_reads [outFor]
instance (c a : UInt64) : Reads (feeStep c a) := by only_reads [feeStep]
instance (c a b : UInt64) : Reads (mintedFor c a b) := by only_reads [mintedFor]
instance (a b d e : UInt64) : Reads (requireElapsed a b d e) := by only_reads [requireElapsed]
instance (c a : UInt64) : Reads (entryOf c a) := by only_reads [entryOf]

/-! ### The functions that write the record write none of the terms -/

section
variable (c : UInt64)
instance (a : UInt64) : Puts c Own (shareFee c a) := by puts [shareFee]
instance : Reads (potLimit c) := by only_reads [potLimit]
instance : Puts c Own (capPot c) := by puts [capPot]
instance : Puts c Own (retire c) := by puts [retire]
instance : Puts c Own (startCurve c) := by puts [startCurve]
instance (a b : UInt64) : Puts c Own (takePart c a b) := by puts [takePart]
instance (a b d : UInt64) : Puts c Own (sellRecord c a b d) := by puts [sellRecord]
instance (a : UInt64) : Puts c Own (resetRecord c a) := by puts [resetRecord]
instance (p : UInt64) : Puts c Own (commitSweep c p) := by puts [commitSweep]
instance (a b d : UInt64) : Puts c Own (buyRelease a b c d) := by puts [buyRelease]
instance (a : UInt64) : Puts c Own (fillBuffer c a) := by puts [fillBuffer]
instance (a b : UInt64) : Puts c Own (buyFee c a b) := by puts [buyFee]
instance (a : UInt64) : Puts c Own (recordPaid c a) := by puts [recordPaid]
end

/-! ### From the start of an instruction to a later state -/

/-- The length in the header of the account at `x`, and the terms in its record. -/
def Fixed (x a : UInt64) : Prop := x.toNat + 80 ≤ a.toNat ∧ a.toNat < x.toNat + 88 ∨ ∃ o, Term o ∧ a = x + 88 + o

/-- From `s` to `t`, with `k` bytes of stack: the terms in the record of the account at `x`, and the length of its data, stand as they
    did, and the calls to come may still not write this account. -/
structure Stay (K W : UInt64 → Prop) (k : Nat) (x : UInt64) (s t : SvmState) : Prop where
  ran : Ran k s t
  terms : ∀ a, Fixed x a → t.mem a = s.mem a
  free : Unwritten K W t x

theorem Term.small {o : UInt64} (h : Term o) : o.toNat < 688 := by unfold Term at h; omega

theorem spot {x o : UInt64} (a : Account x) (l : o.toNat < 688) : (x + 88 + o).toNat = x.toNat + 88 + o.toNat := by
  have h2 := a.2
  have e : (x + 88).toNat = x.toNat + 88 := plus (n := 88) (by simp; omega)
  rw [plus (by omega), e]

section
variable {K W : UInt64 → Prop} {j k : Nat} {x : UInt64} {s t u : SvmState}

theorem Stay.start (h : Unwritten K W s x) : Stay K W 0 x s s := ⟨(Uses.refl s).ran, fun _ _ => rfl, h⟩

/-- Steps that write new stack and bytes of the record that are none of the terms. -/
theorem Stay.step (h : Stay K W k x s t) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (mem : ∀ a : UInt64, t.stackSp.toNat ≤ a.toNat → (∀ o, Own o → a ≠ x + 88 + o) → u.mem a = t.mem a)
    (low : u.stackSp.toNat ≤ t.stackSp.toNat) (room : t.stackSp.toNat ≤ u.stackSp.toNat + j) (e : settingOf u = settingOf t) :
    Stay K W (k + j) x s u := by
  have ax := h.free.account
  have ax1 := ax.1; have ax2 := ax.2
  have l := h.ran.low
  have far (a : UInt64) (z : a.toNat < x.toNat + 88 ∨ x.toNat + 776 ≤ a.toNat) (o : UInt64) (p : Own o) : a ≠ x + 88 + o := by
    intro q
    have := congrArg UInt64.toNat q
    rw [spot ax p.1] at this
    have := p.1
    omega
  have header (y : UInt64) (m : K y) (a : UInt64) (l1 : y.toNat ≤ a.toNat) (l2 : a.toNat < y.toNat + 88) : u.mem a = t.mem a := by
    obtain ⟨room, housed⟩ := h.free.fence
    have ay := h.free.accounts y m
    have ay1 := ay.1
    refine mem a (by omega) (far a ?_)
    rcases (housed.beside x y h.free.mine m).1 with q | q | q
    · subst q; omega
    · omega
    · omega
  refine ⟨⟨fun a l1 l2 => (mem a (by omega) (far a (by omega))).trans (h.ran.mem a l1 l2), by omega, by have := h.ran.room; omega⟩,
    fun z f => ?_, h.free.moved ?_ fun y m a r => header y m a (by have := r.1; omega) (by have := r.2; omega)⟩
  · refine Eq.trans ?_ (h.terms z f)
    rcases f with f | ⟨o, m, rfl⟩
    · exact mem z (by omega) (far z (by omega))
    refine mem _ (by rw [spot ax m.small]; omega) fun o' p q => ?_
    have q := congrArg UInt64.toNat q
    rw [spot ax m.small, spot ax p.1] at q
    have : o = o' := UInt64.toNat_inj.mp (by omega)
    subst this; exact p.2 m
  · obtain ⟨room, housed⟩ := h.free.fence
    refine ⟨room, housed.moved e fun y m => ?_⟩
    have ay := h.free.accounts y m
    have ay2 := ay.2
    have e80 : (y + 80).toNat = y.toNat + 80 := plus (n := 80) (by simp; omega)
    exact read64_same (by omega) fun a l1 l2 => header y m a (by omega) (by omega)

theorem Stay.put (h : Stay K W k x s t) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (p : Put (x + 88) Own t u) : Stay K W k x s u :=
  h.step (j := 0) top (fun a _ f => p.mem a f) (by rw [p.sp]; exact Nat.le_refl _) (by rw [p.sp]; exact Nat.le_refl _) p.setting

theorem Stay.puts {α : Type} {f : SolanaM α} {a : α} (h : Stay K W k x s t) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (e : f t = .ok a u) [i : Puts (x + 88) Own f] : Stay K W k x s u := h.put top (i.put t a u e)

theorem Stay.uses (h : Stay K W k x s t) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (p : Uses j t u) (e : settingOf u = settingOf t) :
    Stay K W (k + j) x s u := h.step top (fun a l _ => p.mem a l) p.low p.room e

theorem within {a : UInt64} (ax : Account x) (f : Fixed x a) : Inside x a := by
  rcases f with f | ⟨o, m, rfl⟩
  · unfold Inside; omega
  · have := m.small
    unfold Inside; rw [spot ax m.small]; omega

/-- Calls that may not write the account. -/
theorem Stay.call (h : Stay K W k x s t) (r : Ran j t u) (q : Holds K W t u) : Stay K W (k + j) x s u :=
  have p := q x h.free
  ⟨h.ran.trans r, fun o m => (p.1.mem _ (within h.free.account m)).trans (h.terms o m), p.2⟩

theorem Stay.guard (h : Stay K W k x s t) (g : Guard K W j t u) : Stay K W (k + j) x s u := by
  obtain ⟨room, housed⟩ := h.free.fence
  have ax := h.free.account
  have same := g.spares room x ax (fun y m => housed.beside y x m h.free.mine) housed h.free.other
  refine ⟨h.ran.trans ⟨g.frame.stack, g.frame.low, g.frame.room⟩, fun o m => (same _ (within ax m)).trans (h.terms o m),
    h.free.moved ⟨room, g.frame.housed (fun _ m => m) housed⟩ fun y m a r => ?_⟩
  exact g.frame.keys y (h.free.accounts y m) (fun z n => housed.beside z y n m) housed a r.1 r.2

theorem Stay.more (h : Stay K W j x s t) (l : j ≤ k) : Stay K W k x s t :=
  ⟨⟨h.ran.mem, h.ran.low, Nat.le_trans h.ran.room (by omega)⟩, h.terms, h.free⟩
end

theorem fewer {s : SvmState} {arr : UInt64} {n m : Nat} (i : Input s arr n) (l : m ≤ n) : Input s arr m :=
  ⟨i.low, by have := i.high; omega, fun j h => i.acc j (by omega), fun a b h1 h2 => i.apart a b (by omega) (by omega)⟩

/-- The terms in the record of the account at `x`, and the length of its data, are in `t` what they were in `s`. -/
def TermsStay (x : UInt64) (s t : SvmState) : Prop := ∀ a, Fixed x a → t.mem a = s.mem a

/-! ### Sell, Buy and Reset -/

variable {big : UInt64 → Nat} {arr data program : UInt64} {u : Unit} {s t : SvmState}

theorem trade_small : ∀ j ∈ tradeWrites, j.toNat < 9 := by
  intro j m
  simp only [tradeWrites, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl <;> decide

theorem sell_keeps (inp : Input s arr 9) (room : 4096 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (spaced : Spaced big s arr 9) (lens : Lengths big s arr 9) (keys : KeyApart s arr 1 tradeWrites)
    (h : sell arr data program s = .ok u t) : TermsStay (s.readU64 (arr + 8 * 1)) s t := by
  have y0 := Stay.start (unwritten_slot inp spaced lens (by decide) trade_small keys)
  have sub {k : Nat} {v : SvmState} (r : Ran k s v) (i : UInt64) (l : i.toNat < 9) : Slots s arr 9 (v.readU64 (arr + 8 * i)) :=
    ⟨i, l, inp.same r i l⟩
  have own {k : Nat} {v : SvmState} (r : Ran k s v) : ∀ j ∈ tradeWrites, At s arr tradeWrites (v.readU64 (arr + 8 * j)) :=
    fun j m => ⟨j, m, inp.same r j (trade_small j m)⟩
  unfold sell at h
  past h
  past h
  past h
  take_step _a x1 e1 at h
  obtain ⟨rfl, q⟩ := load64_ok.mp e1; obtain rfl := q.symm
  take_step _c x2 e2 at h
  obtain ⟨rfl, us, -⟩ := curve_ok e2 (by omega)
  have y1 := y0.uses top us (setting_ok e2)
  only_reads_left h
  rw [fee_bind] at h
  only_reads_left h
  take_step _a x3 e3 at h
  have y2 := y1.puts top e3
  take_step _a x4 e4 at h
  have y3 := y2.puts top e4
  only_reads_left h
  take_step _a x5 e5 at h
  have l3 := y3.ran.low; have r3 := y3.ran.room
  have p5 := (settle_sale (inp.keep y3.ran) (by omega) (by omega) (sub y3.ran) (own y3.ran)).2 _ _ e5
  have y4 := y3.call p5.1 p5.2.1
  take_step _a x6 e6 at h
  have l4 := y4.ran.low; have r4 := y4.ran.room
  have p6 := (part_runs (inp.keep y4.ran) (by omega) (by omega) (sub y4.ran) (own y4.ran)).2 _ _ e6
  have y5 := y4.call p6.1 p6.2.1
  take_step _a x7 e7 at h
  have y6 := y5.puts top e7
  split at h
  · take_step _a x8 e8 at h
    take_step _a x9 e9 at h
    exact (((y6.puts top e8).puts top e9).puts top h).terms
  · exact (y6.puts top h).terms

/-- The write of the reserve by a purchase, with the time of a freeze. -/
theorem buy_record_keeps {K W : UInt64 → Prop} {k : Nat} {x net minted : UInt64} {v w : SvmState} (y : Stay K W k x s v)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (room : 40 ≤ v.stackSp.toNat) (h : buyRecord (x + 88) net minted v = .ok u w) :
    Stay K W (k + 40) x s w := by
  unfold buyRecord at h
  past h
  take_step _a x1 e1 at h
  have i1 v : Puts (x + 88) Own (storeU64 (x + 88) Crv.reserve v) := puts64 (UInt64.add_zero _).symm (by decide)
  have y1 := y.put top ((i1 _).put _ _ _ e1)
  past h
  take_step _a x2 e2 at h
  have i2 v : Puts (x + 88) Own (storeU64 (x + 88) Crv.virtualQuote v) := puts64 (UInt64.add_zero _).symm (by decide)
  have y2 := y1.put top ((i2 _).put _ _ _ e2)
  past h
  take_step _a x3 e3 at h
  have i3 v : Puts (x + 88) Own (storeU64 (x + 88) Crv.virtualShares v) := puts64 (UInt64.add_zero _).symm (by decide)
  have y3 := y2.put top ((i3 _).put _ _ _ e3)
  have sp3 : x3.stackSp = v.stackSp := ((i3 _).put _ _ _ e3).sp.trans (((i2 _).put _ _ _ e2).sp.trans ((i1 _).put _ _ _ e1).sp)
  only_reads_left h
  split at h
  · take_step _a x4 e4 at h
    have i4 v : Puts (x + 88) Own (storeU8 (x + 88) Crv.phase v) := puts8 (UInt64.add_zero _).symm (by decide)
    have y4 := y3.put top ((i4 _).put _ _ _ e4)
    take_step _a x5 e5 at h
    have sp4 : x4.stackSp = v.stackSp := ((i4 _).put _ _ _ e4).sp.trans sp3
    have low := y4.ran.low
    have y5 := y4.uses top (time_ok e5 (by rw [sp4]; exact room) (by omega)).2 (setting_ok e5)
    have i6 v : Puts (x + 88) Own (storeU64 (x + 88) Crv.frozenAt v) := puts64 (UInt64.add_zero _).symm (by decide)
    exact y5.put top ((i6 _).put _ _ _ h)
  · obtain rfl := (pure_ok.mp h).2
    exact y3.more (by omega)

theorem buy_keeps (inp : Input s arr 10) (room : 4096 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (spaced : Spaced big s arr 10) (lens : Lengths big s arr 10) (keys : KeyApart s arr 1 tradeWrites)
    (h : buy arr data program s = .ok u t) : TermsStay (s.readU64 (arr + 8 * 1)) s t := by
  have y0 := Stay.start (unwritten_slot inp spaced lens (by decide) (fun j m => by have := trade_small j m; omega) keys)
  have sub {k : Nat} {v : SvmState} (r : Ran k s v) (i : UInt64) (l : i.toNat < 9) : Slots s arr 10 (v.readU64 (arr + 8 * i)) :=
    ⟨i, by omega, inp.same r i (by omega)⟩
  have own {k : Nat} {v : SvmState} (r : Ran k s v) : ∀ j ∈ tradeWrites, At s arr tradeWrites (v.readU64 (arr + 8 * j)) :=
    fun j m => ⟨j, m, inp.same r j (by have := trade_small j m; omega)⟩
  unfold buy at h
  past h
  take_step _a x1 e1 at h
  obtain ⟨rfl, q⟩ := load64_ok.mp e1; obtain rfl := q.symm
  take_step _c x2 e2 at h
  obtain ⟨rfl, us, -⟩ := curve_ok e2 (by omega)
  have y1 := y0.uses top us (setting_ok e2)
  have l1 := us.low; have r1 := us.room
  only_reads_left h
  take_step _a x3 e3 at h
  have us' := terms_uses e3 (by omega)
  have y2 := y1.uses top us' (setting_ok e3)
  only_reads_left h
  take_step _a x4 e4 at h
  have y3 := y2.puts top e4
  only_reads_left h
  take_step _a x5 e5 at h
  have l3 := y3.ran.low; have r3 := y3.ran.room
  have p5 := (buy_settle (fewer (inp.keep y3.ran) (by decide)) (by omega) (by omega) (sub y3.ran) (own y3.ran)).2 _ _ e5
  have y4 := y3.call p5.1 p5.2.1
  have l4 := y4.ran.low; have r4 := y4.ran.room
  take_step _a x6 e6 at h
  exact ((buy_record_keeps y4 top (by omega) e6).puts top h).terms

theorem reset_keeps (inp : Input s arr 6) (room : 4096 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (spaced : Spaced big s arr 6) (lens : Lengths big s arr 6) (keys : KeyApart s arr 0 resetWrites)
    (h : recoveryReset arr program s = .ok u t) : TermsStay (s.readU64 (arr + 8 * 0)) s t := by
  have small : ∀ j ∈ resetWrites, j.toNat < 6 := by
    intro j m
    simp only [resetWrites, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> decide
  have sub : ∀ y, At s arr resetWrites y → Slots s arr 6 y := by rintro _ ⟨j, m, rfl⟩; exact ⟨j, small j m, rfl⟩
  have y0 := Stay.start (unwritten_slot inp spaced lens (by decide) small keys)
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold recoveryReset at h
  take_step _a x1 e1 at h
  obtain ⟨rfl, q⟩ := load64_ok.mp e1; obtain rfl := q.symm
  past h
  past h
  past h
  past h
  past h
  past h
  past h
  past h
  past h
  take_step _c x2 e2 at h
  obtain ⟨rfl, us, -⟩ := curve_ok e2 (by omega)
  have l1 := us.low; have r1 := us.room
  only_reads_left h
  take_step args x3 al at h
  obtain ⟨e, sp, us'⟩ := alloc_ok al (by decide) (by show 16 ≤ _; omega)
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have a8 : (args + 8).toNat = args.toNat + 8 := plus (n := 8) (by simp; omega)
  have both := us.trans us'
  have high := inp.high; have low := inp.low
  take_step q1 x4 e4 at h
  obtain ⟨rfl, q⟩ := load64_ok.mp e4; obtain rfl := q.symm
  take_step _a x5 e5 at h
  take_step _a x6 e6 at h
  have w5 := stored64 e5 (by rw [UInt64.add_zero]; omega)
  have w6 := stored64 e6 (by omega)
  rw [UInt64.add_zero] at w5
  have uv := (both.wrote w5 (by omega)).wrote w6 (by omega)
  have hv : settingOf x6 = settingOf s := (setting_ok e6).trans ((setting_ok e5).trans ((setting_ok al).trans (setting_ok e2)))
  have y1 := y0.uses top uv hv
  have spv : x6.stackSp.toNat = args.toNat := by rw [w6.sp, w5.sp, sp]
  have quote : x6.readU64 args = s.readU64 (arr + 8 * 4) := by
    rw [w6.r64 (by omega) (by omega), store64_ok.mp e5, UInt64.add_zero, SvmState.readU64_writeU64_same]
    exact inp.same both.ran 4 (by decide)
  have N (i : UInt64) (l : i.toNat < 6) : x6.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := inp.same uv.ran i l
  take_step tk x7 e7 at h
  obtain ⟨rfl, q⟩ := load64_ok.mp e7; obtain rfl := q.symm
  take_step a2 x8 e8 at h
  obtain ⟨rfl, q⟩ := load64_ok.mp e8; obtain rfl := q.symm
  take_step a3 x9 e9 at h
  obtain ⟨rfl, q⟩ := load64_ok.mp e9; obtain rfl := q.symm
  take_step _a x10 e10 at h
  rw [N 2 (by decide), N 3 (by decide)] at e10
  have g := CurvePhase.move_guard (K := Slots s arr 6) (W := At s arr resetWrites) (by omega) (by omega) (by omega) (inp.acc 2 (by decide))
    (quote ▸ inp.acc 4 (by decide)) (inp.acc 3 (by decide)) (inp.acc 0 (by decide)) sub ⟨2, by decide, rfl⟩
    (quote ▸ ⟨4, by decide, rfl⟩) ⟨3, by decide, rfl⟩ ⟨0, by decide, rfl⟩ e10
  exact ((y1.guard g).puts top h).terms

theorem reopen_terms (inp : Input s arr 1) (room : 4096 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (spaced : Spaced big s arr 1) (lens : Lengths big s arr 1) (h : reopen arr program s = .ok u t) :
    TermsStay (s.readU64 (arr + 8 * 0)) s t := by
  have y0 := Stay.start (unwritten_slot (x := 0) (js := []) inp spaced lens (by decide) (by simp) (by intro j m; cases m))
  unfold reopen at h
  take_step _a x1 e1 at h
  obtain ⟨rfl, q⟩ := load64_ok.mp e1; obtain rfl := q.symm
  past h
  take_step _c x2 e2 at h
  obtain ⟨rfl, us, -⟩ := curve_ok e2 (by omega)
  have y := y0.uses top us (setting_ok e2)
  have l := us.low; have r := us.room
  past h
  past h
  take_step _a x3 e3 at h
  have y := y.uses top (time_ok e3 (by omega) (by omega)).2 (setting_ok e3)
  past h
  past h
  generalize s.readU64 (arr + 8 * 0) = x at h y ⊢
  have rest : Puts (x + 88) Own (storeU8 (x + 88) Crv.phase phaseOpen >>= fun _ => storeU8 (x + 88) Crv.reopened 1 >>= fun _ =>
      storeU64 (x + 88) Crv.frozenAt 0) :=
    puts_bind (puts8 (UInt64.add_zero _).symm (by decide)) fun _ => puts_bind (puts8 (UInt64.add_zero _).symm (by decide)) fun _ =>
      puts64 (UInt64.add_zero _).symm (by decide)
  exact (y.put top (rest.put _ _ _ h)).terms

end PerpUpG0004.CurveKeeps
