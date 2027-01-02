/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  **A request to redeem is accepted**, if the accounts are what they stand for and the shares, the room and the lamports are there
  (`Redeemable`, `Fundable`). What it leaves is not said here; `LoaderAsked` has the request as it is written.
-/
import PerpUpG0004.CancelAccepts
import PerpUpG0004.RecordGoes
import PerpUpG0004.RedeemChecks
import PerpUpG0004.UserPays

set_option autoImplicit false

namespace PerpUpG0004.RequestAccepts

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpSteps
open PerpUpG0004.LpFeesSettled PerpUpG0004.CheckGoes PerpUpG0004.CancelGoes PerpUpG0004.CancelAccepts PerpUpG0004.RequestGoes PerpUpG0004.LpAsked
open PerpUpG0004.AddressGoes PerpUpG0004.RedeemChecks PerpUpG0004.TokenTakes PerpUpG0004.TransferAccepts PerpUpG0004.UserPays PerpUpG0004.RecordGoes
open PerpUpG0004.LpAccounts (role nameOf)
open LeanSVM.Verify.SystemCall LeanSVM.Verify.CallAccepted
open LeanSVM.Verify.DslCreateRecord (createFootprint)

instance (q n : UInt64) (bump : UInt8) : Keeps (recordSigner q n bump) := by keeps [recordSigner]

/-- The transfer of the shares into the escrow. -/
def into (s : SvmState) (arr data : UInt64) : Transfer :=
  ⟨role s arr 8, role s arr 5, role s arr 7, role s arr 3, role s arr 0, s.readU64 (data + 1)⟩

/-- **What the request needs besides `Redeemable`**: the pool's count of waiting shares has room, the holder has the shares, the escrow
    can take them, and the new account gets lamports, which the holder pays from a wallet if the address holds fewer than `fund`. -/
structure Fundable (s : SvmState) (arr data : UInt64) : Prop where
  counted : (s.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares)).toNat + (s.readU64 (data + 1)).toNat < 2 ^ 64
  mint : IsMint s (role s arr 7)
  enough : (s.readU64 (data + 1)).toNat ≤ held s (role s arr 5)
  plain : s.readU32 (role s arr 5 + 88 + 109) = 0
  escrow : Usable s (role s arr 3) (nameOf s arr 7) (nameOf s arr 1)
  plain' : s.readU32 (role s arr 3 + 88 + 109) = 0
  wallet : (s.readU64 (role s arr 0 + 80)).toNat ≤ 10485760
  fits : held s (role s arr 3) + (s.readU64 (data + 1)).toNat < 2 ^ 64
  funded : s.readU64 (role s arr 4 + 72) ≠ 0 ∨ s.readU64 (data + 30) ≠ 0
  pays : s.readU64 (role s arr 4 + 72) < s.readU64 (data + 30) → s.readU64 (role s arr 0 + 80) = 0 ∧ readPubkey s (role s arr 0 + 40) = ⟨0, 0, 0, 0⟩ ∧
    (s.readU64 (data + 30)).toNat ≤ (s.readU64 (role s arr 4 + 72)).toNat + (s.readU64 (role s arr 0 + 72)).toNat

/-! ### Accounts that keep their bytes -/

/-- An account keeps its bytes but for its lamports. -/
def KeptAt (s t : SvmState) (a : UInt64) : Prop :=
  ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 400 → (x.toNat < a.toNat + 72 ∨ a.toNat + 80 ≤ x.toNat) → t.mem x = s.mem x

section
variable {s t : SvmState} {a o : UInt64}

theorem KeptAt.key (k : KeptAt s t a) (l : Account a) (h : o.toNat + 32 ≤ 72 ∨ 80 ≤ o.toNat ∧ o.toNat + 32 ≤ 400) :
    readPubkey t (a + o) = readPubkey s (a + o) := by
  have h2 := l.2
  have e : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  exact key_same (by omega) fun x l r => k x (by omega) (by omega) (by omega)
theorem KeptAt.word (k : KeptAt s t a) (l : Account a) (h : o.toNat + 8 ≤ 72 ∨ 80 ≤ o.toNat ∧ o.toNat + 8 ≤ 400) :
    t.readU64 (a + o) = s.readU64 (a + o) := by
  have h2 := l.2
  have e : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  exact read64_same (by omega) fun x l r => k x (by omega) (by omega) (by omega)
theorem KeptAt.half (k : KeptAt s t a) (l : Account a) (h : 80 ≤ o.toNat ∧ o.toNat + 4 ≤ 400) : t.readU32 (a + o) = s.readU32 (a + o) := by
  have h2 := l.2
  have e : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  exact read32_same (by omega) fun x l r => k x (by omega) (by omega) (by omega)
theorem KeptAt.byte (k : KeptAt s t a) (l : Account a) (h : 80 ≤ o.toNat ∧ o.toNat + 1 ≤ 400) : t.readU8 (a + o) = s.readU8 (a + o) := by
  have h2 := l.2
  have e : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  exact k _ (by omega) (by omega) (by omega)

theorem usable_kept {mint owner : Pubkey} (h : Usable s a mint owner) (k : KeptAt s t a) (l : Account a) : Usable t a mint owner := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have k4 := k.key l (o := 88 + Tok.owner) (by decide)
  have k5 := k.byte l (o := 88 + Tok.state) (by decide)
  rw [← UInt64.add_assoc] at k4 k5
  exact ⟨(k.key l (by decide)).trans h1, (k.word l (by decide)).trans h2, (k.key l (by decide)).trans h3, k4.trans h4, k5.trans h5⟩

/-- What a transfer needs is there as long as the accounts keep their bytes. -/
theorem can_kept {c : Transfer} (can : Can s c) (four : Four s c) (k0 : KeptAt s t c.token) (k1 : KeptAt s t c.source) (k2 : KeptAt s t c.mint)
    (k3 : KeptAt s t c.dest) (k4 : KeptAt s t c.signer) : Can t c ∧ Four t c := by
  have a1 := four.all c.source (by simp [views]); have a2 := four.all c.mint (by simp [views])
  have a3 := four.all c.dest (by simp [views]); have a4 := four.all c.signer (by simp [views])
  have n1 := k1.key a1 (o := 8) (by decide); have n2 := k2.key a2 (o := 8) (by decide)
  have n3 := k3.key a3 (o := 8) (by decide); have n4 := k4.key a4 (o := 8) (by decide)
  have b1 := k1.word a1 (o := 88 + 64) (by decide); have b3 := k3.word a3 (o := 88 + 64) (by decide)
  have p1 := k1.half a1 (o := 88 + 109) (by decide); have p2 := k1.half a1 (o := 88 + 72) (by decide)
  have p3 := k3.half a3 (o := 88 + 109) (by decide)
  have m1 := k2.byte a2 (o := 88 + 45) (by decide); have m2 := k2.byte a2 (o := 88 + 44) (by decide)
  rw [← UInt64.add_assoc] at b1 b3 p1 p2 p3 m1 m2
  have h1 : held t c.source = held s c.source := congrArg UInt64.toNat b1
  have h3 : held t c.dest = held s c.dest := congrArg UInt64.toNat b3
  refine ⟨⟨(k0.key four.token (by decide)).trans can.token, ?_, p1.trans can.plain, p2.trans can.free, ?_, ?_, p3.trans can.plain',
    by rw [h1]; exact can.enough, by rw [h3]; exact can.fits⟩, ⟨four.token, four.all, four.gap, ?_, ?_⟩⟩
  · rw [n2, n4]; exact usable_kept can.source k1 a1
  · exact ⟨(k2.key a2 (by decide)).trans can.mint.program, (k2.word a2 (by decide)).trans can.mint.size, m1.trans can.mint.live, m2.trans can.mint.six⟩
  · rw [n2]; exact can.dest.imp fun _ d => usable_kept d k3 a3
  · have e : (views c).map (accKey t) = (views c).map (accKey s) := by
      simp only [views, List.map_cons, List.map_nil]
      rw [show accKey t c.source = accKey s c.source from n1, show accKey t c.mint = accKey s c.mint from n2,
        show accKey t c.dest = accKey s c.dest from n3, show accKey t c.signer = accKey s c.signer from n4]
    rw [e]; exact four.names
  · rw [k4.word a4 (by decide)]; exact four.small
end

/-- What the creation of an account does not write. -/
theorem not_foot {p q x : UInt64} (ap : Account p) (aq : Account q) (h1 : x.toNat < p.toNat + 72 ∨ p.toNat + 80 ≤ x.toNat)
    (h2 : x.toNat < q.toNat + 40 ∨ q.toNat + 88 + 10240 ≤ x.toNat) : ¬ createFootprint p q requestSize x := by
  have p2 := ap.2; have q2 := aq.2
  have e1 : (p + 72).toNat = p.toNat + 72 := plus (by simp; omega)
  have e2 : (q + 72).toNat = q.toNat + 72 := plus (by simp; omega)
  have e3 : (q + 80).toNat = q.toNat + 80 := plus (by simp; omega)
  have e4 : (q + 40).toNat = q.toNat + 40 := plus (by simp; omega)
  have e5 : (q + 88).toNat = q.toNat + 88 := plus (by simp; omega)
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n208 : requestSize.toNat = 208 := rfl
  rintro (h | h | h | h | h)
  · have h : (p + 72).toNat ≤ x.toNat ∧ x.toNat < (p + 72).toNat + (8 : UInt64).toNat := h
    omega
  · have h : (q + 72).toNat ≤ x.toNat ∧ x.toNat < (q + 72).toNat + (8 : UInt64).toNat := h
    omega
  · have h : (q + 80).toNat ≤ x.toNat ∧ x.toNat < (q + 80).toNat + (8 : UInt64).toNat := h
    omega
  · have h : (q + 40).toNat ≤ x.toNat ∧ x.toNat < (q + 40).toNat + 32 := h
    omega
  · have h : (q + 88).toNat ≤ x.toNat ∧ x.toNat < (q + 88).toNat + requestSize.toNat := h
    omega

/-- A counter of the pool is raised, if the sum fits. -/
theorem raise_goes {f n : UInt64} {z : SvmState} (h : (z.readU64 f).toNat + n.toNat < 2 ^ 64) :
    raise f n z = .ok () (z.writeU64 f (z.readU64 f + n)) := by
  unfold raise
  refine bind_ok.mpr ⟨_, z, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), z, require_ok.mpr ⟨decide_eq_true ?_, rfl⟩, store64_ok.mpr ?_⟩⟩
  · rw [UInt64.add_zero]
    refine UInt64.le_iff_toNat_le.mpr ?_
    have big : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), big]
    omega
  · rw [UInt64.add_zero]

section
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ixd : ByteArray} {pid : Pubkey} {B : TxSlotBundle c ms sg ixd pid ms.length}

/-- The transaction gives the instruction these rights over its accounts: the holder signs and may be written, and escrow, request and
    share account may be written. -/
structure Rights (B : TxSlotBundle c ms sg ixd pid ms.length) (s : SvmState) (arr : UInt64) : Prop where
  holder : ∃ i : Fin ms.length, B.slotPtr i.val = role s arr 0 ∧ Granted B i true true
  pool : ∃ i : Fin ms.length, B.slotPtr i.val = role s arr 1 ∧ B.nonDup i = true
  escrow : ∃ i : Fin ms.length, B.slotPtr i.val = role s arr 3 ∧ Granted B i true false
  request : ∃ i : Fin ms.length, B.slotPtr i.val = role s arr 4 ∧ Granted B i true false
  shares : ∃ i : Fin ms.length, B.slotPtr i.val = role s arr 5 ∧ Granted B i true false
  mint : ∃ i : Fin ms.length, B.slotPtr i.val = role s arr 7 ∧ Granted B i false false
  system : ∃ i : Fin ms.length, B.slotPtr i.val = role s arr 9 ∧ B.nonDup i = true

set_option maxRecDepth 4000 in
/-- **A request to redeem is accepted.** Every called program obeys the rule `CpiPolicyNested`, under which the System program and the
    Token program answer as the runtime model's do; the ten accounts are different. `LoaderAsked` has it from the loader on. -/
theorem request_accepts {s : SvmState} {arr data program : UInt64} {bump : UInt8} (r : Redeemable s arr data program bump) (f : Fundable s arr data)
    (different : ∀ i j : UInt64, i.toNat < 10 → j.toNat < 10 → i ≠ j → nameOf s arr i ≠ nameOf s arr j) (i : Input s arr 10)
    (deep : STACK_MEM_LO.toNat + 4096 ≤ s.stackSp.toNat) (aligned : s.stackSp.toNat % 8 = 0)
    (d : ACC_MEM_LO.toNat ≤ data.toNat ∧ data.toNat < 2 ^ 62) (free : data.toNat + 38 ≤ (role s arr 1).toNat ∨ (role s arr 1).toNat + 1000 ≤ data.toNat)
    (ng : ACC_MEM_LO.toNat ≤ program.toNat ∧ program.toNat < 2 ^ 62)
    (beside : ∀ j : UInt64, j.toNat < 10 → program.toNat + 32 ≤ (role s arr j).toNat ∨ (role s arr j).toNat + 10328 ≤ program.toNat)
    (R : Ready B s) (g : Rights B s arr) (who : readPubkey s program = pid) (policy : CpiPolicyNested pid s.cpiHandler)
    (linked : s.linkedCalleeProgs = []) (fresh : s.txDataAllocated = 0) :
    ∃ t, requestRedeem arr data program s = .ok () t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have bottom : STACK_MEM_LO.toNat = 0x200000000 := rfl
  have above_ {z : Nat} (l : 0x400000000 ≤ z) : ACC_MEM_LO.toNat ≤ z := by rw [lo]; exact l
  have top := R.top
  have top' : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have dn : Near s data := ⟨by omega, by omega⟩
  have a (j : UInt64) (l : j.toNat < 10) : Account (role s arr j) := i.acc j l
  have n (j : UInt64) (l : j.toNat < 10) := near (a j l) top'
  have off (j k : UInt64) (l : j.toNat < 10) (l' : k.toNat < 10) (x : j ≠ k) :
      (role s arr j).toNat + 10328 ≤ (role s arr k).toNat ∨ (role s arr k).toNat + 10328 ≤ (role s arr j).toNat := by
    rcases i.apart j k l l' with e | e
    · exact absurd (show nameOf s arr j = nameOf s arr k by unfold nameOf role; rw [e]) (different j k l l' x)
    · exact e
  have o1 (j : UInt64) (l : j.toNat < 10) (x : 1 ≠ j) : Off (role s arr 1) (role s arr j) := by
    have e := off 1 j (by decide) l x; unfold Off; omega
  obtain ⟨i0, e0, G0⟩ := g.holder; obtain ⟨i1, e1, F1⟩ := g.pool; obtain ⟨i3, e3, G3⟩ := g.escrow; obtain ⟨i4, e4, G4⟩ := g.request
  obtain ⟨i5, e5, G5⟩ := g.shares; obtain ⟨i7, e7, G7⟩ := g.mint; obtain ⟨i9, e9, F9⟩ := g.system
  -- up to the first write
  obtain ⟨b, y, head, us, note, bumped, -, loc, under⟩ := head_goes r i (by omega) top aligned dn ⟨by omega, by omega⟩
  clear aligned
  have q1 := us.room; have q2 := us.low
  have m1 : Moved (role s arr 1) s y := .uses us loc
  have shares : y.readU64 (data + 1) = s.readU64 (data + 1) := us.word dn (by decide)
  -- the counter
  have fp : (role s arr 1 + 88 + Pool.pendingRedeemShares).toNat = (role s arr 1).toNat + 656 := by
    have h := (a 1 (by decide)).2
    have q : (role s arr 1 + 88).toNat = (role s arr 1).toNat + 88 := plus (n := 88) (by simp; omega)
    have z : Pool.pendingRedeemShares.toNat = 568 := rfl
    rw [plus (by omega), q, z]
  have a1 := (a 1 (by decide)).1; have a1' := (a 1 (by decide)).2
  have rs := raise_goes (f := role s arr 1 + 88 + Pool.pendingRedeemShares) (n := s.readU64 (data + 1)) (z := y)
    (by rw [us.word (n 1 (by decide)).2 (by decide)]; exact f.counted)
  obtain ⟨y1, ey1⟩ : ∃ z, z = y.writeU64 (role s arr 1 + 88 + Pool.pendingRedeemShares)
    (y.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares) + s.readU64 (data + 1)) := ⟨_, rfl⟩
  have w1 : Wrote (role s arr 1 + 88 + Pool.pendingRedeemShares).toNat 8 y y1 := by rw [ey1]; exact wrote64 y (by omega)
  have l1 : Local y y1 := by rw [ey1]; exact word_local _ _ _
  rw [← ey1] at rs
  clear ey1
  have ry : Ran 0 y y1 := (Uses.refl y).ran.wrote w1 (above_ (by omega))
  have sp1 := congrArg UInt64.toNat w1.sp
  have m2 : Moved (role s arr 1) s y1 := m1.trans ⟨l1, Nat.le_of_eq sp1, fun x _ h => w1.mem x (by omega)⟩
  have note1 := note.ran ry
  have low := note.low; have high := note.high
  have bumped1 : y1.readU64 (b + Ask.bump) = bump.toUInt64 := by
    have ob : (b + Ask.bump).toNat = b.toNat + 112 := plus (n := 112) (by simp; omega)
    exact (w1.r64 (.inl (by omega)) (by omega)).trans bumped
  have rs1 : Ran 592 s y1 := us.ran.trans ry
  have d30 : (data + 30).toNat = data.toNat + 30 := plus (n := 30) (by simp; omega)
  have fund1 : y1.readU64 (data + 30) = s.readU64 (data + 30) := m2.word ⟨by omega, by omega, by omega⟩
  have lam1 : y1.readU64 (role s arr 4 + 72) = s.readU64 (role s arr 4 + 72) := m2.word (clear_head (a 4 (by decide)) top (.inl (o1 4 (by decide) (by decide))) (by decide))
  -- the seeds of the new account
  obtain ⟨q, y2, al⟩ : ∃ q z, stackAlloc recordBlock y1 = .ok q z := ⟨_, _, rfl⟩
  have n232 : recordBlock.toNat = 232 := rfl
  obtain ⟨eq, sp2, u2⟩ := alloc_ok al (by decide) (by rw [n232]; omega)
  rw [n232] at eq u2
  have fit : q.toNat + 232 < 2 ^ 64 := by omega
  have a0 := (a 0 (by decide)).1; have a0' := (a 0 (by decide)).2; have a4 := (a 4 (by decide)).1; have a4' := (a 4 (by decide)).2
  have k0 : (role s arr 0 + 8).toNat = (role s arr 0).toNat + 8 := plus (n := 8) (by simp; omega)
  have k1 : (role s arr 1 + 8).toNat = (role s arr 1).toNat + 8 := plus (n := 8) (by simp; omega)
  have k4 : (role s arr 4 + 8).toNat = (role s arr 4).toNat + 8 := plus (n := 8) (by simp; omega)
  have goes := asked_goes (w := y2) (a := q) (pool := role s arr 1 + 8) (user := role s arr 0 + 8) (nonce := s.readU32 (data + 18))
  have w2 := asked_wrote (w := y2) (a := q) (nonce := s.readU32 (data + 18)) (tag := requestTag) (pool := role s arr 1 + 8) (user := role s arr 0 + 8) fit
  have sign := signer_goes (y := asked y2 q (s.readU32 (data + 18)) requestTag (role s arr 1 + 8) (role s arr 0 + 8)) (a := q) (bump := bump)
  have w3 := fifth_wrote (y := asked y2 q (s.readU32 (data + 18)) requestTag (role s arr 1 + 8) (role s arr 0 + 8)) (bump := bump) fit
  have five := @five_sign y2 q (role s arr 1 + 8) (role s arr 0 + 8) (s.readU32 (data + 18)) requestTag bump (role s arr 4 + 8) (pubkeyToBytes pid)
  obtain ⟨y3, ey3⟩ : ∃ z, z = asked y2 q (s.readU32 (data + 18)) requestTag (role s arr 1 + 8) (role s arr 0 + 8) := ⟨_, rfl⟩
  rw [← ey3] at goes w2 sign w3
  simp only [← ey3] at five
  obtain ⟨y4, ey4⟩ : ∃ z, z = fifth y3 q bump := ⟨_, rfl⟩
  rw [← ey4] at sign w3
  simp only [← ey4] at five
  clear ey3 ey4
  have u3 : Uses 232 y1 y3 := u2.wrote w2 (by omega)
  have u4 : Uses 232 y1 y4 := u3.wrote w3 (by omega)
  have m4 : Moved (role s arr 1) s y4 := m2.trans (.uses u4 (((kept al).trans (kept goes)).trans (kept sign)))
  have sp4 : y4.stackSp = q := w3.sp.trans (w2.sp.trans sp2)
  have sp4' := congrArg UInt64.toNat sp4
  have ask (o : UInt64) (h : o ∈ Ask.fund :: noted) {z : SvmState} {k : Nat} (u : Uses k y1 z) : z.readU64 (b + o) = wants s arr data program o :=
    ((note1.ran u.ran).words o h).2
  have ob : (b + Ask.bump).toNat = b.toNat + 112 := plus (n := 112) (by simp; omega)
  -- the state in which the account is created
  have same4 : SameCaller 0 s y4 := by
    have h := m4.only
    unfold Local at h
    rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, Nat.le_refl _⟩
  have R4 : Ready B y4 := R.next same4 (by omega) fun x hx => by
    have above := CpiCallerFrame.CallerHeaderByte.input_le B.validInput hx.header
    refine m4.mem x (by omega) ?_
    refine Decidable.byContradiction fun h => LeanSVM.Verify.SystemCall.key_not_rest F1 (x := x) ?_ ?_ hx <;> rw [e1] <;> omega
  have nm (j : UInt64) (l : j.toNat < 10) : readPubkey y4 (role s arr j + 8) = nameOf s arr j := by
    by_cases h : 1 = j
    · subst h; exact m4.key (clear_head (a 1 (by decide)) top (.inr rfl) (by decide))
    · exact m4.key (clear_head (a j l) top (.inl (o1 j l h)) (by decide))
  have key_ {x : Fin ms.length} {j : UInt64} (h : B.nonDup x = true) (e : B.slotPtr x.val = role s arr j) : B.key x = nameOf s arr j := by
    have q := (R.slot h).1
    rw [e] at q; exact q.symm
  have sys : B.key i9 = systemProgId := (key_ F9 e9).trans r.system
  have differ : B.key i0 ≠ B.key i4 := by
    rw [key_ G0.full e0, key_ G4.full e4]; exact different 0 4 (by decide) (by decide) (by decide)
  have b0 := beside 0 (by decide); have b4 := beside 4 (by decide)
  have safe : DslCreateRecord.KeySafe (B.slotPtr i0.val) (B.slotPtr i4.val) program := by
    rw [e0, e4]
    refine ⟨ng.1, by omega, fun x hx => ?_⟩
    have hx : program.toNat ≤ x.toNat ∧ x.toNat < program.toNat + (32 : UInt64).toNat := hx
    have n32 : (32 : UInt64).toNat = 32 := rfl
    have n8 : (8 : UInt64).toNat = 8 := rfl
    have p1 : (role s arr 0 + 72).toNat = (role s arr 0).toNat + 72 := plus (n := 72) (by simp; omega)
    have p2 : (role s arr 4 + 72).toNat = (role s arr 4).toNat + 72 := plus (n := 72) (by simp; omega)
    have p3 : (role s arr 4 + 80).toNat = (role s arr 4).toNat + 80 := plus (n := 80) (by simp; omega)
    have p4 : (role s arr 4 + 88).toNat = (role s arr 4).toNat + 88 := plus (n := 88) (by simp; omega)
    have m : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h : (role s arr 0 + 72).toNat ≤ x.toNat ∧ x.toNat < (role s arr 0 + 72).toNat + (8 : UInt64).toNat := h
      omega
    · have h : (role s arr 4 + 72).toNat ≤ x.toNat ∧ x.toNat < (role s arr 4 + 72).toNat + (8 : UInt64).toNat := h
      omega
    · have h : (role s arr 4 + 80).toNat ≤ x.toNat ∧ x.toNat < (role s arr 4 + 80).toNat + (8 : UInt64).toNat := h
      omega
    · have h : (role s arr 4 + 88).toNat ≤ x.toNat ∧ x.toNat < (role s arr 4 + 88).toNat + MAX_PERMITTED_DATA_INCREASE.toNat := h
      omega
  have g04 := off 0 4 (by decide) (by decide) (by decide); have g01 := off 0 1 (by decide) (by decide) (by decide)
  have g14 := off 1 4 (by decide) (by decide) (by decide)
  have h4 {o : UInt64} (l : o.toNat + 8 ≤ 88) : y4.readU64 (role s arr 4 + o) = s.readU64 (role s arr 4 + o) :=
    m4.word (clear_head (a 4 (by decide)) top (.inl (o1 4 (by decide) (by decide))) l)
  have h0 {o : UInt64} (l : o.toNat + 8 ≤ 88) : y4.readU64 (role s arr 0 + o) = s.readU64 (role s arr 0 + o) :=
    m4.word (clear_head (a 0 (by decide)) top (.inl (o1 0 (by decide) (by decide))) l)
  have max : MAX_TX_DATA_ALLOC.toNat = 20971520 := rfl
  have zero : s.txDataAllocated.toNat = 0 := by rw [fresh]; rfl
  have grown := same4.grown
  obtain ⟨t5, made, same5, post⟩ := create_goes (seeds := q + 160) (fund := s.readU64 (data + 30)) (size := requestSize) R4 F9 sys G0 G4 differ safe (by rw [e4]; exact a4') (by omega)
    (by rw [same4.handler]; exact policy) (by rw [e4, h4 (by decide)]; exact r.unused.1)
    (by rw [e4]; exact (m4.key (clear_head (a 4 (by decide)) top (.inl (o1 4 (by decide) (by decide))) (by decide))).trans r.unused.2)
    (by
      rw [e4, e0, h4 (by decide), h0 (by decide), h0 (by decide)]
      intro l
      obtain ⟨p1, p2, p3⟩ := f.pays l
      exact ⟨p1, (m4.key (clear_head (o := 40) (a 0 (by decide)) top (.inl (o1 0 (by decide) (by decide))) (by decide))).trans p2, p3⟩)
    (by decide) (by omega) (by
      rw [e0, e4]
      intro m still
      have calm (x : UInt64) (l : q.toNat ≤ x.toNat) (h1 : x.toNat < (role s arr 0).toNat + 72 ∨ (role s arr 0).toNat + 80 ≤ x.toNat)
          (h2 : x.toNat < (role s arr 4).toNat + 40 ∨ (role s arr 4).toNat + 88 + 10240 ≤ x.toNat) : m x = y4.mem x :=
        still x (by omega) fun h => not_foot (a 0 (by decide)) (a 4 (by decide)) h1 h2 (by
          rcases h with h | h | h | h
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr (.inr h))))
      have key4 : memReadBytes m (role s arr 4 + 8) 32 = pubkeyToBytes (nameOf s arr 4) := by
        obtain ⟨v, ev⟩ : ∃ v : SvmState, v = { y4 with mem := m } := ⟨_, rfl⟩
        have vm : v.mem = m := by rw [ev]
        rw [← vm, memReadBytes_32_eq_pubkeyToBytes v]
        congr 1
        refine Eq.trans (key_same (by omega) fun x l1 l2 => ?_) (nm 4 (by decide))
        rw [vm]; exact calm x (by omega) (by omega) (by omega)
      have u2' (x : UInt64) (l : s.stackSp.toNat ≤ x.toNat) (h : x.toNat < (role s arr 1).toNat + 648 ∨ (role s arr 1).toNat + 680 ≤ x.toNat) :
          y2.mem x = s.mem x := (u2.mem x (by omega)).trans (m2.mem x l h)
      have p1 : readPubkey y2 (role s arr 1 + 8) = nameOf s arr 1 := key_same (by omega) fun x l1 l2 => u2' x (by omega) (by omega)
      have p0 : readPubkey y2 (role s arr 0 + 8) = nameOf s arr 0 := key_same (by omega) fun x l1 l2 => u2' x (by omega) (by omega)
      refine five fit (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (rfl) ?_ fun x h => calm x (by omega) (by omega) (by omega)
      have can := r.canonical
      unfold Canonical at can
      rw [who] at can
      rw [p1, p0, key4]
      exact ⟨can.derived.symm, by have := can.offCurve; rw [can.derived] at this; exact this⟩)
  rw [e0, e9, e4] at made post
  have nearp : Near y4 program := ⟨by omega, by omega⟩
  obtain ⟨_, within⟩ := LpCreated.create_within (system := role s arr 9) (fund := s.readU64 (data + 30)) (size := requestSize) (seeds := q + 160) (s := y4) (by omega) (by omega)
    (a 0 (by decide)) (a 4 (by decide)) nearp
  have r5 := (within.2 _ _ made).1.ran
  clear within
  have low5 := r5.low; have room5 := r5.room
  -- the accounts of the transfer
  have calm (x : UInt64) (l : ACC_MEM_LO.toNat ≤ x.toNat) (h0 : x.toNat < (role s arr 1).toNat + 648 ∨ (role s arr 1).toNat + 680 ≤ x.toNat)
      (h1 : x.toNat < (role s arr 0).toNat + 72 ∨ (role s arr 0).toNat + 80 ≤ x.toNat)
      (h2 : x.toNat < (role s arr 4).toNat + 40 ∨ (role s arr 4).toNat + 88 + 10240 ≤ x.toNat) : t5.mem x = s.mem x :=
    (post.frame x (by rw [hi]; omega) (not_foot (a 0 (by decide)) (a 4 (by decide)) h1 h2)).trans (m4.mem x (by omega) h0)
  have keeps (j : UInt64) (l : j.toNat < 10) (x1 : 1 ≠ j) (x4 : 4 ≠ j) : KeptAt s t5 (role s arr j) := fun x l1 l2 l3 => by
    have g1 := off 1 j (by decide) l x1; have g4 := off 4 j (by decide) l x4
    have aj := (a j l).1
    refine calm x (above_ (by omega)) (by omega) ?_ (by omega)
    by_cases h : 0 = j
    · subst h; exact l3
    · have g0 := off 0 j (by decide) l h
      omega
  have can : Can s (into s arr data) :=
    ⟨r.token, r.shares, f.plain, r.free, f.mint, ⟨_, f.escrow⟩, f.plain', f.enough, f.fits⟩
  have four : Four s (into s arr data) := by
    refine ⟨a 8 (by decide), ?_, ?_, ?_, ?_⟩
    · simp only [views, into, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨a 5 (by decide), a 7 (by decide), a 3 (by decide), a 0 (by decide)⟩
    · have o1 := off 5 7 (by decide) (by decide) (by decide); have o2 := off 5 3 (by decide) (by decide) (by decide)
      have o3 := off 5 0 (by decide) (by decide) (by decide); have o4 := off 7 3 (by decide) (by decide) (by decide)
      have o5 := off 7 0 (by decide) (by decide) (by decide); have o6 := off 3 0 (by decide) (by decide) (by decide)
      simp only [views, into, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) n <;> first | exact absurd rfl n | omega
    · simp only [views, into, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
        List.nodup_nil, and_true]
      exact ⟨⟨different 5 7 (by decide) (by decide) (by decide), different 5 3 (by decide) (by decide) (by decide), different 5 0 (by decide) (by decide) (by decide)⟩,
        ⟨different 7 3 (by decide) (by decide) (by decide), different 7 0 (by decide) (by decide) (by decide)⟩, different 3 0 (by decide) (by decide) (by decide)⟩
    · exact UInt64.le_iff_toNat_le.mpr f.wallet
  obtain ⟨can5, four5⟩ := can_kept can four (keeps 8 (by decide) (by decide) (by decide)) (keeps 5 (by decide) (by decide) (by decide))
    (keeps 7 (by decide) (by decide) (by decide)) (keeps 3 (by decide) (by decide) (by decide)) (keeps 0 (by decide) (by decide) (by decide))
  have R5 : Ready B t5 := R4.next same5 (by omega) fun x hx => by
    have above := CpiCallerFrame.CallerHeaderByte.input_le B.validInput hx.header
    refine post.frame x (by rw [hi]; omega) (not_foot (a 0 (by decide)) (a 4 (by decide)) ?_ ?_)
    · refine Decidable.byContradiction fun h => LeanSVM.Verify.SystemCall.key_not_rest G0.full (x := x) ?_ ?_ hx <;> rw [e0] <;> omega
    · refine Decidable.byContradiction fun h => LeanSVM.Verify.SystemCall.key_not_rest G4.full (x := x) ?_ ?_ hx <;> rw [e4] <;> omega
  have s0 := (R5.slot G0.full).2.1; have s3 := (R5.slot G3.full).2.1; have s5 := (R5.slot G5.full).2.1; have s7 := (R5.slot G7.full).2.1
  have c0 := R5.rights (⟨G0.full, G0.size, nofun, G0.sign⟩ : Granted B i0 false true); have c3 := R5.rights G3; have c5 := R5.rights G5; have c7 := R5.rights G7
  rw [e0] at s0 c0; rw [e3] at s3 c3; rw [e5] at s5 c5; rw [e7] at s7 c7
  have grown5 := same5.grown
  have reach : Reach t5 (into s arr data) := by
    refine ⟨?_, ?_, ⟨c5.2.1 rfl, c3.2.1 rfl⟩, (same5.linked.trans same4.linked).trans linked, R5.baseline, UInt64.le_iff_toNat_le.mpr (by omega),
      by rw [R5.caller]; exact rfl⟩
    · simp only [views, into, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨s5, s7, s3, s0⟩
    · simp only [entries, into, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨c5.1, c7.1, c3.1, c0.1⟩
  obtain ⟨t6, paid, -⟩ := user_pays can5 four5 reach (c0.2.2 (G0.sign rfl))
    (by rw [same5.handler, same4.handler]; exact .of_policy policy) (by omega) (by omega)
  obtain ⟨t, wrote⟩ : ∃ t, writeRequest b t6 = .ok () t := ⟨_, rfl⟩
  -- the program's text
  have rs5 : Ran 1304 s t5 := (rs1.trans u4.ran).trans r5
  have at1 (j : UInt64) (l : j.toNat < 10) : acc arr j y1 = .ok (role s arr j) y1 := acc_ok.mpr ⟨(i.same rs1 j l).symm, rfl⟩
  have at5 (j : UInt64) (l : j.toNat < 10) : acc arr j t5 = .ok (role s arr j) t5 := acc_ok.mpr ⟨(i.same rs5 j l).symm, rfl⟩
  have create : createRequest b y1 = .ok () t5 := by
    unfold createRequest
    refine bind_ok.mpr ⟨q, y2, al, bind_ok.mpr ⟨_, y2, load64_ok.mpr ⟨(ask _ (by simp) u2).symm, rfl⟩, bind_ok.mpr ⟨_, y2, load64_ok.mpr ⟨(ask _ (by simp) u2).symm, rfl⟩, ?_⟩⟩⟩
    refine bind_ok.mpr ⟨_, y2, load64_ok.mpr ⟨(ask _ (by simp) u2).symm, rfl⟩, bind_ok.mpr ⟨_, y2, load64_ok.mpr ⟨(ask _ (by simp) u2).symm, rfl⟩, ?_⟩⟩
    refine bind_ok.mpr ⟨s.readU32 (data + 18), y2, load32_ok.mpr ⟨?_, rfl⟩, bind_ok.mpr ⟨(), y3, goes, ?_⟩⟩
    · refine Eq.trans ?_ (SvmState.readU32_eq_readU64_toUInt32 y2 _).symm
      rw [ask _ (by simp) u2]
      exact (UInt32.toUInt32_toUInt64 _).symm
    have bump3 : y3.readU64 (b + Ask.bump) = bump.toUInt64 := (u3.r64 (by omega) (by omega)).trans bumped1
    refine bind_ok.mpr ⟨_, y3, load64_ok.mpr ⟨bump3.symm, rfl⟩, bind_ok.mpr ⟨q + 160, y4, by rw [UInt8.toUInt8_toUInt64]; exact sign, ?_⟩⟩
    exact bind_ok.mpr ⟨_, y4, load64_ok.mpr ⟨(ask _ (by simp) u4).symm, rfl⟩, bind_ok.mpr ⟨_, y4, load64_ok.mpr ⟨(ask _ (by simp) u4).symm, rfl⟩, made⟩⟩
  refine ⟨t, ?_⟩
  rw [redeem_joined]
  refine bind_ok.mpr ⟨_, y, head, ?_⟩
  dsimp only
  unfold redeemEnd
  refine bind_ok.mpr ⟨_, y, load64_ok.mpr ⟨shares.symm, rfl⟩, bind_ok.mpr ⟨(), y1, rs, bind_ok.mpr ⟨_, y1, at1 4 (by decide), ?_⟩⟩⟩
  refine bind_ok.mpr ⟨_, y1, load64_ok.mpr ⟨fund1.symm, rfl⟩, bind_ok.mpr ⟨(), y1, ?_, bind_ok.mpr ⟨(), t5, create, ?_⟩⟩⟩
  · unfold requireFunded
    refine bind_ok.mpr ⟨_, y1, load64_ok.mpr ⟨lam1.symm, rfl⟩, require_ok.mpr ⟨?_, rfl⟩⟩
    simpa using f.funded
  exact bind_ok.mpr ⟨_, t5, at5 8 (by decide), bind_ok.mpr ⟨_, t5, at5 5 (by decide), bind_ok.mpr ⟨_, t5, at5 7 (by decide), bind_ok.mpr ⟨_, t5, at5 3 (by decide),
    bind_ok.mpr ⟨_, t5, at5 0 (by decide), bind_ok.mpr ⟨(), t6, paid, wrote⟩⟩⟩⟩⟩⟩
end

end PerpUpG0004.RequestAccepts
