/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  **The cancellation of a waiting redemption is accepted**, if its owner asks for it and the accounts are what they stand for
  (`Cancellable`, `Returnable`). Of the state afterwards `cancel_accepts` says only that the request's account is `Closed`.
-/
import PerpUpG0004.CancelGoes
import PerpUpG0004.TransferAccepts

set_option autoImplicit false

namespace PerpUpG0004.CancelAccepts

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpSteps
open PerpUpG0004.LpFeesSettled PerpUpG0004.LpRedeemSteps PerpUpG0004.CheckGoes PerpUpG0004.CancelGoes PerpUpG0004.LpCancelled
open PerpUpG0004.TokenTakes PerpUpG0004.TransferAccepts
open PerpUpG0004.LpAccounts (role nameOf)

instance (f a : UInt64) : Keeps (raise f a) := by keeps [raise]
instance (f a : UInt64) : Keeps (lower f a) := by keeps [lower]

/-- `t` is `s` but for new stack and the four counters of the pool at `p`. -/
structure Moved (p : UInt64) (s t : SvmState) : Prop where
  only : Local s t
  low : t.stackSp.toNat ≤ s.stackSp.toNat
  mem : ∀ y : UInt64, s.stackSp.toNat ≤ y.toNat → (y.toNat < p.toNat + 648 ∨ p.toNat + 680 ≤ y.toNat) → t.mem y = s.mem y

section
variable {p : UInt64} {s t u : SvmState} {k : Nat}

theorem Moved.trans (a : Moved p s t) (b : Moved p t u) : Moved p s u :=
  ⟨a.only.trans b.only, Nat.le_trans b.low a.low, fun y l f => (b.mem y (Nat.le_trans a.low l) f).trans (a.mem y l f)⟩

theorem Moved.uses (u : Uses k s t) (l : Local s t) : Moved p s t := ⟨l, u.low, fun y h _ => u.mem y h⟩

/-- Where a field of `n` bytes lies: above the stack in use and beside the counters. -/
def Clear (p : UInt64) (s : SvmState) (a : UInt64) (n : Nat) : Prop :=
  s.stackSp.toNat ≤ a.toNat ∧ a.toNat + n ≤ 2 ^ 64 ∧ (a.toNat + n ≤ p.toNat + 648 ∨ p.toNat + 680 ≤ a.toNat)

theorem Moved.key (m : Moved p s t) {a : UInt64} (c : Clear p s a 32) : readPubkey t a = readPubkey s a := by
  obtain ⟨h1, h2, h3⟩ := c
  exact key_same h2 fun x l r => m.mem x (by omega) (by omega)
theorem Moved.word (m : Moved p s t) {a : UInt64} (c : Clear p s a 8) : t.readU64 a = s.readU64 a := by
  obtain ⟨h1, h2, h3⟩ := c
  exact read64_same h2 fun x l r => m.mem x (by omega) (by omega)
theorem Moved.half (m : Moved p s t) {a : UInt64} (c : Clear p s a 4) : t.readU32 a = s.readU32 a := by
  obtain ⟨h1, h2, h3⟩ := c
  exact readU32_eq_of_memEqRange (s1 := t) (s2 := s) h2 fun x hx => m.mem x (by have := hx.1; omega) (by have h4 := hx.1; have h5 := hx.2; have n4 : (4 : UInt64).toNat = 4 := rfl; omega)
theorem Moved.byte (m : Moved p s t) {a : UInt64} (c : Clear p s a 1) : t.readU8 a = s.readU8 a := by
  obtain ⟨h1, h2, h3⟩ := c
  exact m.mem a h1 (by omega)
theorem Moved.bytes (m : Moved p s t) {a : UInt64} {n : Nat} (c : Clear p s a n) : t.readBytes a n = s.readBytes a n := by
  obtain ⟨h1, h2, h3⟩ := c
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [SvmState.readBytes]
    rw [show t.readU8 a = s.readU8 a from m.mem a h1 (by omega)]
    by_cases z : n = 0
    · subst z; rfl
    have e : (a + 1).toNat = a.toNat + 1 := plus (n := 1) (by simp; omega)
    rw [ih (by omega) (by omega) (by omega)]

/-- An account that is not the pool. -/
def Off (p y : UInt64) : Prop := y.toNat + 1000 ≤ p.toNat ∨ p.toNat + 1000 ≤ y.toNat

theorem clear_head {y o : UInt64} {n : Nat} (l : Account y) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (f : Off p y ∨ y = p) (h : o.toNat + n ≤ 88) :
    Clear p s (y + o) n := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have h1 := l.1; have h2 := l.2
  have e : (y + o).toNat = y.toNat + o.toNat := plus (by omega)
  refine ⟨by omega, by omega, ?_⟩
  rcases f with f | rfl
  · unfold Off at f; omega
  · omega

theorem clear_data {y o : UInt64} {n : Nat} (l : Account y) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (f : Off p y ∧ o.toNat + n ≤ 400 ∨ y = p ∧ o.toNat + n ≤ 560) : Clear p s (y + 88 + o) n := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have h1 := l.1; have h2 := l.2
  have q : (y + 88).toNat = y.toNat + 88 := plus (by simp; omega)
  have e : (y + 88 + o).toNat = y.toNat + 88 + o.toNat := by rw [plus (by omega), q]
  refine ⟨by omega, by omega, ?_⟩
  rcases f with ⟨f, g⟩ | ⟨rfl, g⟩
  · unfold Off at f; omega
  · omega

theorem usable_moved {a : UInt64} {mint owner : Pubkey} (h : Usable s a mint owner) (m : Moved p s t) (l : Account a)
    (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (f : Off p a) : Usable t a mint owner := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have z : readPubkey t (a + 88) = readPubkey s (a + 88) := by
    have := m.key (clear_data (o := 0) l top (.inl ⟨f, by decide⟩))
    rwa [UInt64.add_zero] at this
  exact ⟨(m.key (clear_head l top (.inl f) (by decide))).trans h1, (m.word (clear_head l top (.inl f) (by decide))).trans h2, z.trans h3,
    (m.key (clear_data l top (.inl ⟨f, by decide⟩))).trans h4, (m.byte (clear_data l top (.inl ⟨f, by decide⟩))).trans h5⟩

variable {c : Transfer}

/-- What a transfer needs is still there after the counters have changed. -/
theorem can_moved (can : Can s c) (four : Four s c) (m : Moved c.signer s t) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (f : Off c.signer c.token ∧ Off c.signer c.source ∧ Off c.signer c.mint ∧ Off c.signer c.dest) : Can t c ∧ Four t c := by
  have a1 := four.all c.source (by simp [views]); have a2 := four.all c.mint (by simp [views])
  have a3 := four.all c.dest (by simp [views]); have a4 := four.all c.signer (by simp [views])
  obtain ⟨f0, f1, f2, f3⟩ := f
  have k0 := m.key (clear_head (o := 8) four.token top (.inl f0) (by decide))
  have k1 := m.key (clear_head (o := 8) a1 top (.inl f1) (by decide))
  have k2 := m.key (clear_head (o := 8) a2 top (.inl f2) (by decide))
  have k3 := m.key (clear_head (o := 8) a3 top (.inl f3) (by decide))
  have k4 := m.key (clear_head (o := 8) a4 top (.inr rfl) (by decide))
  have h1 : held t c.source = held s c.source := congrArg UInt64.toNat (m.word (clear_data a1 top (.inl ⟨f1, by decide⟩)))
  have h3 : held t c.dest = held s c.dest := congrArg UInt64.toNat (m.word (clear_data a3 top (.inl ⟨f3, by decide⟩)))
  refine ⟨?_, ?_⟩
  · refine ⟨k0.trans can.token, ?_, (m.half (clear_data a1 top (.inl ⟨f1, by decide⟩))).trans can.plain,
      (m.half (clear_data a1 top (.inl ⟨f1, by decide⟩))).trans can.free, ?_, ?_, (m.half (clear_data a3 top (.inl ⟨f3, by decide⟩))).trans can.plain',
      by rw [h1]; exact can.enough, by rw [h3]; exact can.fits⟩
    · rw [k2, k4]; exact usable_moved can.source m a1 top f1
    · exact ⟨(m.key (clear_head a2 top (.inl f2) (by decide))).trans can.mint.program, (m.word (clear_head a2 top (.inl f2) (by decide))).trans can.mint.size,
        (m.byte (clear_data a2 top (.inl ⟨f2, by decide⟩))).trans can.mint.live, (m.byte (clear_data a2 top (.inl ⟨f2, by decide⟩))).trans can.mint.six⟩
    · rw [k2]; exact can.dest.imp fun _ d => usable_moved d m a3 top f3
  · refine ⟨four.token, four.all, four.gap, ?_, by rw [m.word (clear_head a4 top (.inr rfl) (by decide))]; exact four.small⟩
    have e : (views c).map (accKey t) = (views c).map (accKey s) := by
      simp only [views, List.map_cons, List.map_nil]
      rw [show accKey t c.source = accKey s c.source from k1, show accKey t c.mint = accKey s c.mint from k2,
        show accKey t c.dest = accKey s c.dest from k3, show accKey t c.signer = accKey s c.signer from k4]
    rw [e]; exact four.names

theorem own_moved (own : OwnAddress s p) (m : Moved p s t) (l : Account p) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) : OwnAddress t p := by
  have who : t.callerProgramId = s.callerProgramId := by have := m.only; unfold Local at this; rw [this]
  unfold OwnAddress at *
  rw [m.key (clear_data l top (.inr ⟨rfl, by decide⟩)), m.bytes (clear_data l top (.inr ⟨rfl, by decide⟩)), m.byte (clear_data l top (.inr ⟨rfl, by decide⟩)),
    m.key (clear_head l top (.inr rfl) (by decide)), who]
  exact own
end

/-! ### The steps of the return -/

section
variable {way p x o token amount : UInt64} {s e : SvmState}

/-- The step that books the end of the request is accepted and writes nothing but the pool's four counters. -/
theorem lowered (hp : e.readU64 (way + Way.pool) = p) (hr : e.readU64 (way + Way.request) = x) (ap : Account p) (ax : Account x) (f : Off p x)
    (kind : e.readU8 (x + 88 + Req.kind) = 1) (enough : e.readU64 (x + 88 + Req.amount) ≤ e.readU64 (p + 88 + Pool.pendingRedeemShares)) :
    ∃ t, recordEnd way 0 0 e = .ok () t ∧ Local e t ∧ t.stackSp = e.stackSp ∧
      ∀ y : UInt64, (y.toNat < p.toNat + 648 ∨ p.toNat + 680 ≤ y.toNat) → t.mem y = e.mem y := by
  have h1 := ap.1; have h2 := ap.2; have h3 := ax.1; have h4 := ax.2
  have pd (o : UInt64) (l : o.toNat ≤ 4096) : (p + 88 + o).toNat = p.toNat + 88 + o.toNat := by
    have q : (p + 88).toNat = p.toNat + 88 := plus (by simp; omega)
    rw [plus (by omega), q]
  have xd (o : UInt64) (l : o.toNat ≤ 4096) : (x + 88 + o).toNat = x.toNat + 88 + o.toNat := by
    have q : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
    rw [plus (by omega), q]
  have p1 : (p + 88 + Pool.owedQuote).toNat = p.toNat + 88 + 576 := pd Pool.owedQuote (by decide)
  have p2 : (p + 88 + Pool.owedShares).toNat = p.toNat + 88 + 584 := pd Pool.owedShares (by decide)
  have p3 : (p + 88 + Pool.pendingRedeemShares).toNat = p.toNat + 88 + 568 := pd Pool.pendingRedeemShares (by decide)
  have x1 : (x + 88 + Req.amount).toNat = x.toNat + 88 + 144 := xd Req.amount (by decide)
  have x2 : (x + 88 + Req.kind).toNat = x.toNat + 88 + 9 := xd Req.kind (by decide)
  unfold Off at f
  obtain ⟨s1, e1⟩ : ∃ z, z = e.writeU64 (p + 88 + Pool.owedQuote) (e.readU64 (p + 88 + Pool.owedQuote) + 0) := ⟨_, rfl⟩
  obtain ⟨s2, e2⟩ : ∃ z, z = s1.writeU64 (p + 88 + Pool.owedShares) (s1.readU64 (p + 88 + Pool.owedShares) + 0) := ⟨_, rfl⟩
  have w1 : Wrote (p + 88 + Pool.owedQuote).toNat 8 e s1 := by rw [e1]; exact wrote64 e (by omega)
  have w2 : Wrote (p + 88 + Pool.owedShares).toNat 8 s1 s2 := by rw [e2]; exact wrote64 s1 (by omega)
  have same : s2.readU64 (p + 88 + Pool.pendingRedeemShares) = e.readU64 (p + 88 + Pool.pendingRedeemShares) :=
    (w2.r64 (by omega) (by omega)).trans (w1.r64 (by omega) (by omega))
  have am : s2.readU64 (x + 88 + Req.amount) = e.readU64 (x + 88 + Req.amount) :=
    (w2.r64 (by omega) (by omega)).trans (w1.r64 (by omega) (by omega))
  have kd : s2.readU8 (x + 88 + Req.kind) = 1 := ((w2.mem _ (by omega)).trans (w1.mem _ (by omega))).trans kind
  obtain ⟨t, e3⟩ : ∃ z, z = s2.writeU64 (p + 88 + Pool.pendingRedeemShares) (s2.readU64 (p + 88 + Pool.pendingRedeemShares) - e.readU64 (x + 88 + Req.amount)) :=
    ⟨_, rfl⟩
  have w3 : Wrote (p + 88 + Pool.pendingRedeemShares).toNat 8 s2 t := by rw [e3]; exact wrote64 s2 (by omega)
  have up (f : UInt64) (z z' : SvmState) (h : z' = z.writeU64 f (z.readU64 f + 0)) : raise f 0 z = .ok () z' := by
    unfold raise
    refine bind_ok.mpr ⟨_, z, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), z, require_ok.mpr ⟨?_, rfl⟩, store64_ok.mpr (by rw [UInt64.add_zero f]; exact h)⟩⟩
    simp [heldFits]
  have only : Local e t := by rw [e3, e2, e1]; exact ((word_local _ _ _).trans (word_local _ _ _)).trans (word_local _ _ _)
  refine ⟨t, ?_, only, w3.sp.trans (w2.sp.trans w1.sp), fun y l => (w3.mem y (by omega)).trans ((w2.mem y (by omega)).trans (w1.mem y (by omega)))⟩
  unfold recordEnd
  refine bind_ok.mpr ⟨p, e, load64_ok.mpr ⟨hp.symm, rfl⟩, bind_ok.mpr ⟨x, e, load64_ok.mpr ⟨hr.symm, rfl⟩, ?_⟩⟩
  refine bind_ok.mpr ⟨(), s1, up _ _ _ e1, bind_ok.mpr ⟨(), s2, up _ _ _ e2, ?_⟩⟩
  refine bind_ok.mpr ⟨_, s2, load64_ok.mpr ⟨am.symm, rfl⟩, bind_ok.mpr ⟨_, s2, load8_ok.mpr ⟨kd.symm, rfl⟩, ?_⟩⟩
  rw [ite_eq_right (by decide)]
  refine bind_ok.mpr ⟨(), t, ?_, pure_ok.mpr ⟨rfl, rfl⟩⟩
  unfold lower
  refine bind_ok.mpr ⟨_, s2, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), s2, require_ok.mpr ⟨decide_eq_true ?_, rfl⟩, store64_ok.mpr ?_⟩⟩
  · rw [UInt64.add_zero, show AccountView.dataPtr p = p + 88 from rfl, same]; exact enough
  · rw [UInt64.add_zero]; exact e3

/-- **The payment out of the escrow is accepted**, or there is nothing to send. It writes nothing but new stack and the two
    balances. -/
theorem paid {source mint dest : UInt64} (moved : Moved p s e) (ht : e.readU64 way = token) (hp : e.readU64 (way + Way.pool) = p)
    (wl : e.stackSp.toNat ≤ way.toNat) (wh : way.toNat + 32 ≤ s.stackSp.toNat)
    (can : Can s ⟨token, source, mint, dest, p, amount⟩) (four : Four s ⟨token, source, mint, dest, p, amount⟩)
    (reach : ∀ z, Moved p s z → Reach z ⟨token, source, mint, dest, p, amount⟩) (own : OwnAddress s p) (answers : TokenAnswers s.cpiHandler)
    (f : Off p token ∧ Off p source ∧ Off p mint ∧ Off p dest) (room : 600 < e.stackSp.toNat) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    ∃ t, payAsset way source dest mint amount e = .ok () t ∧
      ∀ y, e.stackSp.toNat ≤ y.toNat → Beyond ⟨token, source, mint, dest, p, amount⟩ y → t.mem y = e.mem y := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have ap := four.all p (by simp [views])
  obtain ⟨args, z0, al⟩ : ∃ a z, stackAlloc 16 e = .ok a z := ⟨_, _, rfl⟩
  obtain ⟨us, sp, ea, m1, m2⟩ := prepared (mint := mint) (amount := amount) al (by omega)
  have l1 : Local z0 ((z0.writeU64 (args + 0) mint).writeU64 (args + 8) amount) := (word_local _ _ _).trans (word_local _ _ _)
  obtain ⟨z, ez⟩ : ∃ z, z = (z0.writeU64 (args + 0) mint).writeU64 (args + 8) amount := ⟨_, rfl⟩
  rw [← ez] at us sp m1 m2 l1
  have mz : Moved p s z := moved.trans (.uses us ((kept al).trans l1))
  have q1 := us.low; have q2 := us.room; have q3 := moved.low
  have o8 : (way + Way.pool).toNat = way.toNat + 8 := plus (n := 8) (by simp; omega)
  have t1 : z.readU64 (way + Way.token) = token := by
    rw [show way + Way.token = way from UInt64.add_zero _]; exact (us.r64 (by omega) (by omega)).trans ht
  have t2 : z.readU64 (way + Way.pool) = p := (us.r64 (by omega) (by omega)).trans hp
  have spn := congrArg UInt64.toNat sp
  have start {t : SvmState} (h : payFromEscrow token source dest p args z = .ok () t) : payAsset way source dest mint amount e = .ok () t := by
    unfold payAsset
    exact bind_ok.mpr ⟨args, z0, al, bind_ok.mpr ⟨(), _, store64_ok.mpr rfl, bind_ok.mpr ⟨(), z, store64_ok.mpr ez, bind_ok.mpr ⟨_, z,
      load64_ok.mpr ⟨t1.symm, rfl⟩, bind_ok.mpr ⟨_, z, load64_ok.mpr ⟨t2.symm, rfl⟩, h⟩⟩⟩⟩⟩
  by_cases c : amount = 0
  · refine ⟨z, start ?_, fun y l _ => us.mem y l⟩
    unfold payFromEscrow
    refine bind_ok.mpr ⟨_, z, load64_ok.mpr ⟨rfl, rfl⟩, ?_⟩
    rw [m2, c]; rfl
  · obtain ⟨can', four'⟩ := can_moved can four mz top f
    have h : TokenAnswers z.cpiHandler := by
      have := mz.only; unfold Local at this; rw [this]; exact answers
    obtain ⟨t, run, far⟩ := transfer_goes m1 m2 can' four' (reach z mz) (own_moved own mz ap top) h (by omega) (by omega) ⟨by omega, by omega⟩
    refine ⟨t, start ?_, fun y l b => (far y (by omega) b).trans (us.mem y l)⟩
    unfold payFromEscrow
    refine bind_ok.mpr ⟨_, z, load64_ok.mpr ⟨rfl, rfl⟩, ?_⟩
    rw [m2, ite_eq_left (bne_iff_ne.mpr c)]
    exact run

theorem clear_goes (a : UInt64) (z : SvmState) (l : a.toNat + 32 < 2 ^ 64) : ∃ t, clearKey a z = .ok () t ∧ Wrote a.toNat 32 z t := by
  have h : clearKey a z = .ok () (((z.writeU64 (a + 0) 0).writeU64 (a + 8) 0).writeU64 (a + 16) 0 |>.writeU64 (a + 24) 0) := rfl
  exact ⟨_, h, (clear_ok h l).1⟩

/-- There is an intermediate state unchanged outside the request's 208 data bytes, with the same stack pointer and call trace, from
    which a successful `giveBack` yields the result of `closeRequest`. -/
theorem cleared (ax : Account x) (t : SvmState) : ∃ z8, Wrote (x.toNat + 88) 208 t z8 ∧
    ∀ z, giveBack x o z8 = .ok () z → closeRequest x o t = .ok () z := by
  have h1 := ax.1; have h2 := ax.2
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have q : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  have xd (o : UInt64) (l : o.toNat ≤ 4096) : (x + 88 + o).toNat = x.toNat + 88 + o.toNat := by rw [plus (by omega), q]
  have d32 : (x + 88 + 32).toNat = x.toNat + 88 + 32 := xd 32 (by decide)
  have d64 : (x + 88 + 64).toNat = x.toNat + 88 + 64 := xd 64 (by decide)
  have d96 : (x + 88 + 96).toNat = x.toNat + 88 + 96 := xd 96 (by decide)
  have d128 : (x + 88 + 128).toNat = x.toNat + 88 + 128 := xd 128 (by decide)
  have d160 : (x + 88 + 160).toNat = x.toNat + 88 + 160 := xd 160 (by decide)
  have d192 : (x + 88 + 192).toNat = x.toNat + 88 + 192 := xd 192 (by decide)
  have d200 : (x + 88 + 200).toNat = x.toNat + 88 + 200 := xd 200 (by decide)
  obtain ⟨z1, r1, w1⟩ := clear_goes (x + 88) t (by omega)
  obtain ⟨z2, r2, w2⟩ := clear_goes (x + 88 + 32) z1 (by omega)
  obtain ⟨z3, r3, w3⟩ := clear_goes (x + 88 + 64) z2 (by omega)
  obtain ⟨z4, r4, w4⟩ := clear_goes (x + 88 + 96) z3 (by omega)
  obtain ⟨z5, r5, w5⟩ := clear_goes (x + 88 + 128) z4 (by omega)
  obtain ⟨z6, r6, w6⟩ := clear_goes (x + 88 + 160) z5 (by omega)
  have w7 := wrote64 z6 (p := x + 88 + 192) (v := 0) (by omega)
  have w8 := wrote64 (z6.writeU64 (x + 88 + 192) 0) (p := x + 88 + 200) (v := 0) (by omega)
  obtain ⟨z8, e8⟩ : ∃ z, z = (z6.writeU64 (x + 88 + 192) 0).writeU64 (x + 88 + 200) 0 := ⟨_, rfl⟩
  rw [← e8] at w8
  refine ⟨z8, (((((w1.wide (by omega) (by omega)).also (w2.wide (by omega) (by omega))).also (w3.wide (by omega) (by omega))).also
      (w4.wide (by omega) (by omega))).also (w5.wide (by omega) (by omega))).also (w6.wide (by omega) (by omega)) |>.also
      (w7.wide (by omega) (by omega)) |>.also (w8.wide (by omega) (by omega)), fun z h => ?_⟩
  unfold closeRequest
  exact bind_ok.mpr ⟨(), z1, r1, bind_ok.mpr ⟨(), z2, r2, bind_ok.mpr ⟨(), z3, r3, bind_ok.mpr ⟨(), z4, r4, bind_ok.mpr ⟨(), z5, r5,
    bind_ok.mpr ⟨(), z6, r6, bind_ok.mpr ⟨(), _, store64_ok.mpr rfl, bind_ok.mpr ⟨(), z8, store64_ok.mpr e8, h⟩⟩⟩⟩⟩⟩⟩⟩

/-- **The closing of a pending request is accepted**, if its lamports fit into the owner's account. -/
theorem closes {t : SvmState} (hr : t.readU64 (way + Way.request) = x) (ho : t.readU64 (way + Way.owner) = o) (ax : Account x) (ao : Account o)
    (d : x.toNat + 1000 ≤ o.toNat ∨ o.toNat + 1000 ≤ x.toNat) (pending : t.readU8 (x + 88 + Req.state) = 0)
    (fits : (t.readU64 (x + 72)).toNat + (t.readU64 (o + 72)).toNat < 2 ^ 64) : ∃ z, closeEnded way t = .ok () z := by
  have h1 := ax.1; have h2 := ax.2; have h3 := ao.1; have h4 := ao.2
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have q : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  have x40 : (x + 40).toNat = x.toNat + 40 := plus (by simp; omega)
  have x72 : (x + 72).toNat = x.toNat + 72 := plus (by simp; omega)
  have x80 : (x + 80).toNat = x.toNat + 80 := plus (by simp; omega)
  have o72 : (o + 72).toNat = o.toNat + 72 := plus (by simp; omega)
  obtain ⟨z8, w8, ended⟩ := cleared (o := o) ax t
  have w9 := wrote64 z8 (p := x + 80) (v := 0) (by omega)
  obtain ⟨z9, e9⟩ : ∃ z, z = z8.writeU64 (x + 80) 0 := ⟨_, rfl⟩
  rw [← e9] at w9
  obtain ⟨z10, r10, w10⟩ := clear_goes (x + 40) z9 (by omega)
  have w : Wrote (x.toNat + 80) 216 t z9 := (w8.wide (by omega) (by omega)).also (w9.wide (by omega) (by omega))
  clear w8 w9
  have same {a : UInt64} (l : a.toNat + 8 ≤ x.toNat ∨ a.toNat = x.toNat + 72 ∨ x.toNat + 1000 ≤ a.toNat ∧ a.toNat < 2 ^ 63) :
      z10.readU64 a = t.readU64 a := (w10.r64 (by omega) (by omega)).trans (w.r64 (by omega) (by omega))
  have l1 := same (a := x + 72) (by omega)
  have l2 := same (a := o + 72) (by omega)
  refine ⟨(z10.writeU64 (x + 72) 0).writeU64 (o + 72) (t.readU64 (o + 72) + t.readU64 (x + 72)), ?_⟩
  unfold closeEnded
  refine bind_ok.mpr ⟨x, t, load64_ok.mpr ⟨hr.symm, rfl⟩, bind_ok.mpr ⟨_, t, load8_ok.mpr ⟨pending.symm, rfl⟩, ?_⟩⟩
  rw [ite_eq_left (by decide)]
  refine bind_ok.mpr ⟨o, t, load64_ok.mpr ⟨ho.symm, rfl⟩, ?_⟩
  refine ended _ ?_
  unfold giveBack
  refine bind_ok.mpr ⟨(), z9, store64_ok.mpr (by rw [UInt64.add_zero]; exact e9), bind_ok.mpr ⟨(), z10, r10, ?_⟩⟩
  refine bind_ok.mpr ⟨_, z10, raw64_ok.mpr ⟨l1.symm, rfl⟩, bind_ok.mpr ⟨_, z10, raw64_ok.mpr ⟨l2.symm, rfl⟩, ?_⟩⟩
  refine bind_ok.mpr ⟨(), z10, require_ok.mpr ⟨decide_eq_true ?_, rfl⟩, bind_ok.mpr ⟨(), _, put64_ok.mpr rfl, put64_ok.mpr rfl⟩⟩
  refine UInt64.le_iff_toNat_le.mpr ?_
  have big : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), big]
  omega
end

/-! ### The whole instruction -/

/-- **What the return of the shares needs**, besides `Cancellable`: the pool counts the request among those that wait, the escrow of
    the pool holds the shares, the owner's share account can take them, and the owner can take the lamports of the request. -/
structure Returnable (s : SvmState) (arr : UInt64) (amount : UInt64) : Prop where
  amount_ : amount = s.readU64 (role s arr 4 + 88 + Req.amount)
  counted : amount ≤ s.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares)
  escrow : Usable s (role s arr 6) (nameOf s arr 8) (nameOf s arr 1)
  plain : s.readU32 (role s arr 6 + 88 + 109) = 0
  free : s.readU32 (role s arr 6 + 88 + 72) = 0
  holds : amount.toNat ≤ held s (role s arr 6)
  mint : IsMint s (role s arr 8)
  dest : Usable s (role s arr 7) (nameOf s arr 8) (nameOf s arr 0)
  plain' : s.readU32 (role s arr 7 + 88 + 109) = 0
  fits : held s (role s arr 7) + amount.toNat < 2 ^ 64
  lamports : (s.readU64 (role s arr 4 + 72)).toNat + (s.readU64 (role s arr 5 + 72)).toNat < 2 ^ 64

/-- No two of the accounts have one address, except that the owner is named twice. -/
def Distinct (s : SvmState) (arr : UInt64) : Prop :=
  ∀ i j : UInt64, i.toNat < 10 → j.toNat < 10 → i ≠ j → nameOf s arr i = nameOf s arr j → i = 0 ∧ j = 5 ∨ i = 5 ∧ j = 0

/-- The transfer that returns the shares. -/
def back (s : SvmState) (arr amount : UInt64) : Transfer := ⟨role s arr 9, role s arr 6, role s arr 8, role s arr 7, role s arr 1, amount⟩

/-- **The cancellation is accepted** and leaves the request's account `Closed`. The Token program answers as the runtime
    model's does, and the accounts may be passed on (`Reach`), which `LoaderCancelled` shows for every transaction. -/
theorem cancel_accepts {s : SvmState} {arr program amount : UInt64} (c : Cancellable s arr program) (r : Returnable s arr amount) (different : Distinct s arr)
    (i : Input s arr 10)
    (room : 4096 ≤ s.stackSp.toNat) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (aligned : s.stackSp.toNat % 8 = 0)
    (ng : s.stackSp.toNat ≤ program.toNat ∧ program.toNat < 2 ^ 63) (own : OwnAddress s (role s arr 1)) (answers : TokenAnswers s.cpiHandler)
    (reach : ∀ z, Moved (role s arr 1) s z → Reach z (back s arr amount)) :
    ∃ t, cancelLpRequest arr program s = .ok () t ∧ Closed t (role s arr 4) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have a (j : UInt64) (l : j.toNat < 10) : Account (role s arr j) := i.acc j l
  have in' (k : UInt64) (l : k.toNat < 10) : Near s (role s arr k) ∧ Near s (role s arr k + 88) := near (i.acc k l) (by omega)
  have off (j k : UInt64) (l : j.toNat < 10) (l' : k.toNat < 10) (n : j ≠ k ∧ ¬ (j = 0 ∧ k = 5 ∨ j = 5 ∧ k = 0)) : Off (role s arr j) (role s arr k) := by
    rcases i.apart j k l l' with e | e
    · exact absurd (different j k l l' n.1 (by unfold nameOf role; rw [e])) n.2
    · have e : (role s arr j).toNat + 10328 ≤ (role s arr k).toNat ∨ (role s arr k).toNat + 10328 ≤ (role s arr j).toNat := e
      unfold Off; omega
  have ne (j k : UInt64) (l : j.toNat < 10) (l' : k.toNat < 10) (n : j ≠ k ∧ ¬ (j = 0 ∧ k = 5 ∨ j = 5 ∧ k = 0)) : nameOf s arr j ≠ nameOf s arr k :=
    fun e => n.2 (different j k l l' n.1 e)
  have can : Can s (back s arr amount) := ⟨c.token, r.escrow, r.plain, r.free, r.mint, ⟨_, r.dest⟩, r.plain', r.holds, r.fits⟩
  have four : Four s (back s arr amount) := by
    refine ⟨a 9 (by decide), ?_, ?_, ?_, ?_⟩
    · simp only [views, back, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨a 6 (by decide), a 8 (by decide), a 7 (by decide), a 1 (by decide)⟩
    · have o1 := off 6 8 (by decide) (by decide) (by decide); have o2 := off 6 7 (by decide) (by decide) (by decide)
      have o3 := off 6 1 (by decide) (by decide) (by decide); have o4 := off 8 7 (by decide) (by decide) (by decide)
      have o5 := off 8 1 (by decide) (by decide) (by decide); have o6 := off 7 1 (by decide) (by decide) (by decide)
      unfold Off at o1 o2 o3 o4 o5 o6
      simp only [views, back, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) n <;> first | exact absurd rfl n | omega
    · simp only [views, back, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
        List.nodup_nil, and_true]
      exact ⟨⟨ne 6 8 (by decide) (by decide) (by decide), ne 6 7 (by decide) (by decide) (by decide), ne 6 1 (by decide) (by decide) (by decide)⟩,
        ⟨ne 8 7 (by decide) (by decide) (by decide), ne 8 1 (by decide) (by decide) (by decide)⟩, ne 7 1 (by decide) (by decide) (by decide)⟩
    · show s.readU64 (role s arr 1 + 80) ≤ _
      rw [c.pool.2.1]; decide
  obtain ⟨way, e, run, ck, le⟩ := cancelling_goes c i room top aligned ng
  have u := ck.uses
  have q1 := u.room; have q2 := u.low; have q3 := ck.low; have q4 := ck.high
  have o1 : (way + Way.pool).toNat = way.toNat + 8 := plus (n := 8) (by simp; omega)
  have o2 : (way + Way.owner).toNat = way.toNat + 16 := plus (n := 16) (by simp; omega)
  have o3 : (way + Way.request).toNat = way.toNat + 24 := plus (n := 24) (by simp; omega)
  have n1 := in' 1 (by decide); have n4 := in' 4 (by decide)
  have a1 := (a 1 (by decide)).1; have a4 := (a 4 (by decide)).1; have a5 := (a 5 (by decide)).1; have a4' := (a 4 (by decide)).2
  have a6 := (a 6 (by decide)).1; have a7 := (a 7 (by decide)).1; have a5' := (a 5 (by decide)).2
  -- the counters
  have kind : e.readU8 (role s arr 4 + 88 + Req.kind) = 1 := (u.byte n4.2 (by decide)).trans c.redemption
  have amt : e.readU64 (role s arr 4 + 88 + Req.amount) = amount := (u.word n4.2 (by decide)).trans r.amount_.symm
  obtain ⟨f, rec', lf, sf, mf⟩ := lowered (way := way) ck.pool_ ck.request_ (a 1 (by decide)) (a 4 (by decide)) (off 1 4 (by decide) (by decide) (by decide)) kind
    (by rw [amt, u.word n1.2 (by decide)]; exact r.counted)
  have mv : Moved (role s arr 1) s f := (Moved.uses u le).trans ⟨lf, by rw [sf]; exact Nat.le_refl _, fun y _ h => mf y h⟩
  have wf {q : UInt64} (g : way.toNat ≤ q.toNat ∧ q.toNat + 8 ≤ way.toNat + 32) : f.readU64 q = e.readU64 q :=
    read64_same (by omega) fun x l l' => mf x (by omega)
  have spf := congrArg UInt64.toNat sf
  -- the transfer
  obtain ⟨t1, pay, far⟩ := paid (way := way) mv ((wf (by omega)).trans ck.token) ((wf (by omega)).trans ck.pool_) (by omega) ck.high can four reach own answers
    ⟨off 1 9 (by decide) (by decide) (by decide), off 1 6 (by decide) (by decide) (by decide), off 1 8 (by decide) (by decide) (by decide),
      off 1 7 (by decide) (by decide) (by decide)⟩ (by omega) top
  have wt {q : UInt64} (g : way.toNat ≤ q.toNat ∧ q.toNat + 8 ≤ way.toNat + 32) : t1.readU64 q = e.readU64 q :=
    (read64_same (by omega) fun x l l' => far x (by omega) (by unfold Beyond; dsimp only; omega)).trans (wf g)
  -- the request and the owner's account are not touched by it
  have b1 := off 1 4 (by decide) (by decide) (by decide); have b2 := off 6 4 (by decide) (by decide) (by decide)
  have b3 := off 7 4 (by decide) (by decide) (by decide); have b4 := off 1 5 (by decide) (by decide) (by decide)
  have b5 := off 6 5 (by decide) (by decide) (by decide); have b6 := off 7 5 (by decide) (by decide) (by decide)
  have b7 := off 4 5 (by decide) (by decide) (by decide)
  unfold Off at b1 b2 b3 b4 b5 b6 b7
  have x72 : (role s arr 4 + 72).toNat = (role s arr 4).toNat + 72 := plus (by simp; omega)
  have o72 : (role s arr 5 + 72).toNat = (role s arr 5).toNat + 72 := plus (by simp; omega)
  have xs : (role s arr 4 + 88 + Req.state).toNat = (role s arr 4).toNat + 88 + 11 := by
    have q : (role s arr 4 + 88).toNat = (role s arr 4).toNat + 88 := plus (by simp; omega)
    have n11 : Req.state.toNat = 11 := rfl
    rw [plus (by omega), q, n11]
  have still (y : UInt64) (g : (role s arr 4).toNat ≤ y.toNat ∧ y.toNat < (role s arr 4).toNat + 200 ∨
      (role s arr 5).toNat ≤ y.toNat ∧ y.toNat < (role s arr 5).toNat + 200) : t1.mem y = s.mem y :=
    (far y (by omega) (by unfold Beyond; dsimp only; omega)).trans (mv.mem y (by omega) (by omega))
  have l4 : t1.readU64 (role s arr 4 + 72) = s.readU64 (role s arr 4 + 72) := read64_same (by omega) fun x l l' => still x (by omega)
  have l5 : t1.readU64 (role s arr 5 + 72) = s.readU64 (role s arr 5 + 72) := read64_same (by omega) fun x l l' => still x (by omega)
  have st : t1.readU8 (role s arr 4 + 88 + Req.state) = 0 := (still _ (by omega)).trans c.pending
  have hr := (wt (q := way + Way.request) (by omega)).trans ck.request_
  have ho := (wt (q := way + Way.owner) (by omega)).trans ck.owner
  obtain ⟨t, close⟩ := closes hr ho (a 4 (by decide)) (a 5 (by decide)) b7.symm st (by rw [l4, l5]; exact r.lamports)
  have shut := (ended_ok close hr ho (a 4 (by decide)) (a 5 (by decide)) (i.apart 4 5 (by decide) (by decide))).request_ st
  refine ⟨t, ?_, fun y h => shut y (h.imp id fun h => ⟨h.1, by omega⟩)⟩
  -- the program's text
  have at_ (j : UInt64) (l : j.toNat < 10) : acc arr j e = .ok (role s arr j) e := acc_ok.mpr ⟨(i.same u.ran j l).symm, rfl⟩
  have nm (j : UInt64) (l : j.toNat < 10) : readPubkey e (role s arr j + 8) = nameOf s arr j := u.name (in' j l).1 (by decide)
  have ue : Usable e (role s arr 7) (nameOf s arr 8) (nameOf s arr 0) :=
    usable_moved r.dest (Moved.uses u le) (a 7 (by decide)) top (off 1 7 (by decide) (by decide) (by decide))
  have good (own : UInt64) (h : readPubkey e own = nameOf s arr 0) : usable (role s arr 7) (role s arr 8) own e = .ok true e :=
    usable_go (by rw [nm 8 (by decide), h]; exact ue)
  have none_ : owedTo way (role s arr 7) (role s arr 8) amount e = .ok 0 e := by
    unfold owedTo
    split
    · exact pure_ok.mpr ⟨rfl, rfl⟩
    · refine bind_ok.mpr ⟨_, e, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨true, e, good _ ?_, pure_ok.mpr ⟨rfl, rfl⟩⟩⟩
      rw [ck.owner]
      exact (nm 5 (by decide)).trans (c.user.trans c.owner.symm)
  rw [cancel_split]
  refine bind_ok.mpr ⟨_, e, run, ?_⟩
  show returnCancelled arr way (role s arr 4 + 88) true e = _
  unfold returnCancelled
  refine bind_ok.mpr ⟨_, e, at_ 7 (by decide), bind_ok.mpr ⟨_, e, at_ 8 (by decide), ?_⟩⟩
  rw [ite_eq_left rfl]
  refine bind_ok.mpr ⟨role s arr 0 + 8, e, bind_ok.mpr ⟨_, e, at_ 0 (by decide), pure_ok.mpr ⟨rfl, rfl⟩⟩, bind_ok.mpr ⟨true, e, good _ (nm 0 (by decide)), ?_⟩⟩
  refine bind_ok.mpr ⟨(), e, require_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, e, at_ 6 (by decide), ?_⟩⟩
  unfold giveAssetBack
  refine bind_ok.mpr ⟨_, e, load64_ok.mpr ⟨ck.request_.symm, rfl⟩, bind_ok.mpr ⟨amount, e, load64_ok.mpr ⟨amt.symm, rfl⟩, bind_ok.mpr ⟨0, e, none_, ?_⟩⟩⟩
  refine bind_ok.mpr ⟨_, e, load8_ok.mpr ⟨kind.symm, rfl⟩, ?_⟩
  rw [ite_eq_right (by decide), UInt64.sub_zero]
  exact bind_ok.mpr ⟨(), f, rec', bind_ok.mpr ⟨(), t1, pay, close⟩⟩

end PerpUpG0004.CancelAccepts
