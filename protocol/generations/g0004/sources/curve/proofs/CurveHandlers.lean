/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What an instruction of the Curve makes other programs do. Every theorem is about the function that the program calls,
  for every state of the memory and for every behaviour of the called programs.
-/
import PerpUpG0004.Curve.Handover
import PerpUpG0004.CurveRecord
import PerpUpG0003.Orders
import PerpUpG0003.Payment
import PerpUpG0004.CallRules
import LeanSVM.Verify.DslArith

namespace PerpUpG0004.CurveHandlers

open LeanSVM LeanSVM.CPI LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.DslArith PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Curve
open PerpUpG0003.Steps hiding Kept Unwritten
open PerpUpG0004.CallRules
open PerpUpG0004.CallFrame (Slots Lengths housed_slots Spaced)
open PerpUpG0004.CurveRecord (SameBooks SameCounters Remainder issuedOf at_ owed)

/-! ### Steps that change nothing -/

instance (p : UInt64) : Reads (rawLoadU8 p) := ⟨fun _ _ _ h => by simp [rawLoadU8] at h; exact h.2.symm⟩
instance (p : UInt64) : Reads (rawLoadU64 p) := ⟨fun _ _ _ h => (raw64_ok.mp h).2⟩
instance (p o : UInt64) (v : UInt16) : Silent (storeU16 p o v) :=
  { blind := fun _ _ => by simp only [storeU16, rawStoreU16, SvmState.writeU16, SvmState.writeU8, outcome]
    still := fun _ _ _ h => by cases h; rfl
    record := fun _ _ _ h => by cases h; rfl }
instance (a b d : UInt64) : Reads (mulDiv64 a b d) := ⟨fun _ _ _ h => ((mulDiv64_ok_iff ..).mp h).2.2⟩
instance (a b d : UInt64) : Silent (mulDiv64 a b d) :=
  ⟨fun _ _ => by rw [mulDiv64_eval, mulDiv64_eval]; split <;> rfl, fun _ _ _ h => by rw [((mulDiv64_ok_iff ..).mp h).2.2],
    fun _ _ _ h => by rw [((mulDiv64_ok_iff ..).mp h).2.2]⟩
instance (a b d : UInt64) : Silent (mulDiv64Ceil a b d) :=
  ⟨fun _ _ => by rw [mulDiv64Ceil_eval, mulDiv64Ceil_eval]; split <;> rfl, fun _ _ _ h => by
    rw [mulDiv64Ceil_eval] at h; split at h <;> cases h; rfl, fun _ _ _ h => by
    rw [mulDiv64Ceil_eval] at h; split at h <;> cases h; rfl⟩

instance (a i : UInt64) : Reads (Curve.acc a i) := by only_reads [Curve.acc]
instance (a i : UInt64) : Silent (Curve.acc a i) := by silent [Curve.acc]
instance (a i : UInt64) : Reads (keyAt a i) := by only_reads [keyAt]
instance (a i : UInt64) : Silent (keyAt a i) := by silent [keyAt]
instance (p a b c d : UInt64) : Reads (Curve.keyIs p a b c d) := by only_reads [Curve.keyIs]
instance (p a b c d : UInt64) : Silent (Curve.keyIs p a b c d) := by silent [Curve.keyIs]
instance (a : UInt64) : Reads (Curve.requireSigner a) := by only_reads [Curve.requireSigner]
instance (a : UInt64) : Silent (Curve.requireSigner a) := by silent [Curve.requireSigner]
instance (a : UInt64) : Reads (Curve.requireWritable a) := by only_reads [Curve.requireWritable]
instance (a : UInt64) : Silent (Curve.requireWritable a) := by silent [Curve.requireWritable]
instance (a : UInt64) : Reads (Curve.requireToken a) := by only_reads [Curve.requireToken, tokenKey]
instance (a : UInt64) : Silent (Curve.requireToken a) := by silent [Curve.requireToken, tokenKey]
instance (a : UInt64) : Reads (Curve.requireQuote a) := by only_reads [Curve.requireQuote, quoteKey]
instance (a : UInt64) : Silent (Curve.requireQuote a) := by silent [Curve.requireQuote, quoteKey]
instance (a k e : UInt64) : Reads (Curve.requireKey a k e) := by only_reads [Curve.requireKey]
instance (a k e : UInt64) : Silent (Curve.requireKey a k e) := by silent [Curve.requireKey]
instance (a : UInt64) : Reads (Curve.balance a) := by only_reads [Curve.balance]
instance (a : UInt64) : Silent (Curve.balance a) := by silent [Curve.balance]
instance (a : UInt64) : Reads (Curve.supply a) := by only_reads [Curve.supply]
instance (a : UInt64) : Silent (Curve.supply a) := by silent [Curve.supply]
instance (a b : UInt64) : Reads (Curve.add a b) := by only_reads [Curve.add]
instance (a b : UInt64) : Silent (Curve.add a b) := by silent [Curve.add]
instance (a : UInt64) : Reads (isTokenAccount a) := by only_reads [isTokenAccount, tokenKey]
instance (a : UInt64) : Silent (isTokenAccount a) := by silent [isTokenAccount, tokenKey]
instance (a : UInt64) : Reads (burnSource a) := by only_reads [burnSource, systemKey, incineratorKey]
instance (a : UInt64) : Silent (burnSource a) := by silent [burnSource, systemKey, incineratorKey]
instance (a m e : UInt64) : Reads (tokenAccount a m e) := by only_reads [tokenAccount]
instance (a m e : UInt64) : Silent (tokenAccount a m e) := by silent [tokenAccount]
instance (a m e : UInt64) : Reads (plainAccount a m e) := by only_reads [plainAccount]
instance (a m e : UInt64) : Silent (plainAccount a m e) := by silent [plainAccount]
instance (a m c p : UInt64) : Reads (userAccount a m c p) := by only_reads [userAccount, systemKey, incineratorKey]
instance (a m c p : UInt64) : Silent (userAccount a m c p) := by silent [userAccount, systemKey, incineratorKey]
instance (a c : UInt64) : Reads (curveTokens a c) := by only_reads [curveTokens]
instance (a c : UInt64) : Silent (curveTokens a c) := by silent [curveTokens]
instance (a : UInt64) : Reads (tradeAccounts a) := by only_reads [tradeAccounts]
instance (a : UInt64) : Silent (tradeAccounts a) := by silent [tradeAccounts]
instance (s i p l : UInt64) : Silent (Curve.part s i p l) := by silent [Curve.part]
instance (s c : UInt64) : Silent (curveSigner s c) := by silent [curveSigner, Curve.seedKey, Curve.signerFor]
instance (s : UInt64) (t : UInt32) (b : UInt8) : Silent (addressTail s t b) := by silent [addressTail]
instance (a b : UInt64) (i : UInt16) (p t : UInt64) : Silent (indexedDiff a b i p t) := by silent [indexedDiff]
instance (a o s m e : UInt64) : Silent (record a o s m e) := by silent [record]
instance (a p : UInt64) : Silent (curveRecord a p) := by silent [curveRecord]
instance (f a : UInt64) : Silent (count f a) := by silent [count]
instance (f a : UInt64) : Silent (credit f a) := by silent [credit]
instance (c s o f : UInt64) : Silent (sellRecord c s o f) := by silent [sellRecord]
instance (p : UInt64) : Silent (Curve.clearKey p) := by silent [Curve.clearKey]
instance (c : UInt64) : Silent (startCurve c) := by silent [startCurve]
instance (c : UInt64) : Silent (readClock c) := by silent [readClock]
instance : Silent currentTime := by silent [currentTime, readClock]
instance (a b c d : UInt64) : Silent (requireElapsed a b c d) := by silent [requireElapsed]

/-! ### The curve record. Only the stack is written. -/

theorem curve_part {p o i q len : UInt64} {n : Nat} {u : Unit} {s t : SvmState} (h : Curve.part (p + o) i q len s = .ok u t)
    (l : o.toNat + 16 * i.toNat + 16 ≤ n) (w : p.toNat + n < 2 ^ 64) : Wrote p.toNat n s t := by
  have e1 : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have e2 : (16 * i).toNat = 16 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
  have e3 : (p + o + 16 * i).toNat = p.toNat + o.toNat + 16 * i.toNat := by rw [plus (by omega), e1, e2]
  have e : p + o + (16 * i + 8) = p + o + 16 * i + 8 := (UInt64.add_assoc _ _ _).symm
  simp only [Curve.part, bind_ok, store64_ok, e] at h
  generalize p + o + 16 * i = q at h e3
  have e8 : (q + 8).toNat = q.toNat + 8 := plus (by simp; omega)
  obtain ⟨_, _, rfl, rfl⟩ := h
  exact ((wrote64 s (by omega)).join (wrote64 _ (by omega)) (by omega) (by omega)).wide (by omega) (by omega)

theorem wrote16 (s : SvmState) {p : UInt64} {v : UInt16} (w : p.toNat + 2 < 2 ^ 64) : Wrote p.toNat 2 s (s.writeU16 p v) := by
  have e : (p + 1).toNat = p.toNat + 1 := plus (by simp; omega)
  exact ((wrote8 s).wide (Nat.le_refl _) (by omega)).also ((wrote8 _).wide (by omega) (by omega))

/-! The clock of the runtime is no part of memory: the steps before `Reopen` reads it leave it as it is. -/

theorem bytes_clock (bs : List UInt8) : ∀ (s : SvmState) (p : UInt64), (s.writeBytes p bs).unixTimestamp = s.unixTimestamp := by
  induction bs with
  | nil => intro s p; rfl
  | cons b r ih => intro s p; simp only [SvmState.writeBytes]; rw [ih]; rfl

theorem sha_clock {v n o r : UInt64} {s t : SvmState} (h : sysSha256 v n o s = .ok r t) : t.unixTimestamp = s.unixTimestamp := by
  unfold sysSha256 at h
  split at h <;> cases h <;> first | rfl | exact bytes_clock _ _ _

theorem part_clock {v i p l : UInt64} {u : Unit} {s t : SvmState} (h : Curve.part v i p l s = .ok u t) : t.unixTimestamp = s.unixTimestamp := by
  simp only [Curve.part, bind_ok, store64_ok] at h
  obtain ⟨_, _, rfl, rfl⟩ := h
  rfl

theorem alloc_clock {n b : UInt64} {s t : SvmState} (h : stackAlloc n s = .ok b t) : t.unixTimestamp = s.unixTimestamp := by
  unfold stackAlloc rawStackAlloc at h
  cases h; rfl

theorem diff_uses {packed key program target r : UInt64} {index : UInt16} {s t : SvmState} (h : indexedDiff packed key index program target s = .ok r t)
    (room : 168 ≤ s.stackSp.toNat) : Uses 168 s t ∧ t.unixTimestamp = s.unixTimestamp := by
  have st16 {p o : UInt64} {v : UInt16} {u : Unit} {x y : SvmState} : storeU16 p o v x = .ok u y ↔ y = x.writeU16 (p + o) v := by
    simp [storeU16, rawStoreU16, eq_comm]
  steps [indexedDiff, addressTail, st16] at h
  obtain ⟨b, s0, al, _, _, p1, _, _, p2, _, _, p3, _, _, p4, _, _, p5, _, _, p6, _, _, sha, -, h⟩ := h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  have n : (168 : UInt64).toNat = 168 := rfl
  have w : b.toNat + 168 < 2 ^ 64 := by
    have a1 : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toNat_lt
    omega
  have b8 : (b + 8).toNat = b.toNat + 8 := plus (by simp; omega)
  have head : Wrote b.toNat 168 s0 (((((((s0.writeU32 b packed.toUInt32).writeU8 (b + 4) (packed >>> 32).toUInt8).writeU64 (b + 16)
      4930704311030084176).writeU64 (b + 24) 7224165664220082789).writeU32 (b + 32) 1936028260).writeU8 (b + 36) 115).writeU16 (b + 8) index) := by
    have first := in32 (p := b) (o := 0) (v := packed.toUInt32) (n := 168) (s := s0) (by decide) w
    rw [UInt64.add_zero] at first
    exact (((first.also (in8 (o := 4) (by decide) w)).also ((in64 (o := 16) (by decide) w).also (in64 (o := 24) (by decide) w))).also
      ((in32 (o := 32) (by decide) w).also (in8 (o := 36) (by decide) w))).also ((wrote16 _ (by omega)).wide (by omega) (by omega))
  have parts := (((curve_part p1 (by decide) w).also (curve_part p2 (by decide) w)).also ((curve_part p3 (by decide) w).also (curve_part p4 (by decide) w))).also
    ((curve_part p5 (by decide) w).also (curve_part p6 (by decide) w))
  have done := us.wrote ((head.also parts).also (in_sha sha (by decide) w)) (by omega)
  have ac := alloc_clock al
  have clock := (sha_clock sha).trans ((part_clock p6).trans ((part_clock p5).trans ((part_clock p4).trans ((part_clock p3).trans
    ((part_clock p2).trans ((part_clock p1).trans ac))))))
  split at h <;> obtain rfl := reads h <;> exact ⟨done, clock⟩

theorem record_ok {a o size magic err d : UInt64} {s t : SvmState} (h : record a o size magic err s = .ok d t) : d = a + 88 ∧ t = s := by
  unfold record at h
  obtain ⟨_, x1, h1, h⟩ := bind_ok.mp h
  have e1 := reads h1
  subst x1
  obtain ⟨_, x2, h2, h⟩ := bind_ok.mp h
  have e2 := reads h2
  subst x2
  obtain ⟨_, x3, h3, h⟩ := bind_ok.mp h
  have e3 := reads h3
  subst x3
  obtain ⟨_, x4, h4, h⟩ := bind_ok.mp h
  have e4 := reads h4
  subst x4
  obtain ⟨_, x5, h5, h⟩ := bind_ok.mp h
  have e5 := reads h5
  subst x5
  obtain ⟨_, x6, h6, h⟩ := bind_ok.mp h
  have e6 := reads h6
  subst x6
  obtain ⟨rfl, rfl⟩ := pure_ok.mp h
  exact ⟨rfl, rfl⟩

/-- The record of a curve account, read by the program that owns it. -/
theorem curve_ok {a program c : UInt64} {s t : SvmState} (h : curveRecord a program s = .ok c t) (room : 168 ≤ s.stackSp.toNat) :
    c = a + 88 ∧ Uses 168 s t ∧ t.unixTimestamp = s.unixTimestamp := by
  unfold curveRecord at h
  obtain ⟨d, x1, h1, k1⟩ := bind_ok.mp h
  obtain ⟨ed, ex⟩ := record_ok h1
  subst ed
  rw [ex] at k1
  obtain ⟨_, x2, h2, k2⟩ := bind_ok.mp k1
  have ex2 := reads h2
  rw [ex2] at k2
  obtain ⟨_, x3, h3, k3⟩ := bind_ok.mp k2
  have ex3 := reads h3
  rw [ex3] at k3
  obtain ⟨_, x4, h4, k4⟩ := bind_ok.mp k3
  obtain ⟨_, x5, h5, k5⟩ := bind_ok.mp k4
  have ex5 := reads h5
  rw [ex5] at k5
  obtain ⟨ec, et⟩ := pure_ok.mp k5
  rw [et]
  exact ⟨ec, diff_uses h4 room⟩

/-! ### Burning shares -/

theorem rows_three {u : SvmState} {m i : UInt64} {a d e : Seat} (m1 : Entry u m (a.1 + 8) a.2.1 a.2.2) (i1 : u.readU64 (i + 8) = a.1 + 72)
    (m2 : Entry u (m + 16) (d.1 + 8) d.2.1 d.2.2) (i2 : u.readU64 (i + 56 + 8) = d.1 + 72)
    (m3 : Entry u (m + 16 + 16) (e.1 + 8) e.2.1 e.2.2) (i3 : u.readU64 (i + 56 + 56 + 8) = e.1 + 72) : Rows u m i [a, d, e] :=
  ⟨⟨m1, i1⟩, ⟨m2, i2⟩, ⟨m3, i3⟩, trivial⟩

/-- The order to the Token program to burn `amount` shares out of `account`, signed by `authority`. -/
def burns (token account mint authority amount : UInt64) : Order where
  program := token
  accounts := [(account, 1, 0), (mint, 1, 0), (authority, 0, 1)]
  op := 8
  amount := some amount

theorem widen {A C : Nat → Prop} {s t : SvmState} (c : Touched A s t) (h : ∀ x, A x → C x) : Touched C s t :=
  ⟨fun x k => c.mem x (fun a => k (h _ a)), c.sp, c.calls⟩

/-- The three accounts of a burn, as `tokenBurn` lays them out. -/
theorem burn_laid {b account mint authority : UInt64} {v1 v2 v3 v4 v5 v6 : Unit} {s0 s1 s2 s3 s4 s5 s6 : SvmState} (w : b.toNat + 272 < 2 ^ 64)
    (m1 : writeMeta (b + 40) account 1 0 s0 = .ok v1 s1) (m2 : writeMeta (b + 40 + 16) mint 1 0 s1 = .ok v2 s2)
    (m3 : writeMeta (b + 40 + 32) authority 0 1 s2 = .ok v3 s3) (i1 : writeAccountInfo (b + 88) account s3 = .ok v4 s4)
    (i2 : writeAccountInfo (b + 88 + 56) mint s4 = .ok v5 s5) (i3 : writeAccountInfo (b + 88 + 112) authority s5 = .ok v6 s6) :
    Rows s6 (b + 40) (b + 88) [(account, 1, 0), (mint, 1, 0), (authority, 0, 1)] ∧ Touched (fun x => b.toNat + 40 ≤ x ∧ x < b.toNat + 256) s0 s6 := by
  have ad (o : UInt64) (l : o.toNat ≤ 271) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have q16 : b + 40 + 16 = b + 56 := by rw [UInt64.add_assoc]; rfl
  have q32 : b + 40 + 16 + 16 = b + 40 + 32 := by rw [UInt64.add_assoc]; rfl
  have r56 : b + 88 + 56 + 56 = b + 88 + 112 := by rw [UInt64.add_assoc (b + 88)]; rfl
  have e40 : (b + 40).toNat = b.toNat + 40 := ad 40 (by decide)
  have e88 : (b + 88).toNat = b.toNat + 88 := ad 88 (by decide)
  have m16 : (b + 40 + 16).toNat = b.toNat + 56 := by rw [UInt64.add_assoc]; exact ad 56 (by decide)
  have m32 : (b + 40 + 32).toNat = b.toNat + 72 := by rw [UInt64.add_assoc]; exact ad 72 (by decide)
  have i56 : (b + 88 + 56).toNat = b.toNat + 144 := by rw [UInt64.add_assoc]; exact ad 144 (by decide)
  have i112 : (b + 88 + 112).toNat = b.toNat + 200 := by rw [UInt64.add_assoc]; exact ad 200 (by decide)
  have n1 : (b + 88 + 8).toNat = b.toNat + 96 := by rw [UInt64.add_assoc]; exact ad 96 (by decide)
  have n2 : (b + 88 + 56 + 8).toNat = b.toNat + 152 := by rw [UInt64.add_assoc, UInt64.add_assoc]; exact ad 152 (by decide)
  have n3 : (b + 88 + 112 + 8).toNat = b.toNat + 208 := by rw [UInt64.add_assoc, UInt64.add_assoc]; exact ad 208 (by decide)
  obtain ⟨g1, x1⟩ := entry_ok m1 (by omega)
  obtain ⟨g2, x2⟩ := entry_ok m2 (by omega)
  obtain ⟨g3, x3⟩ := entry_ok m3 (by omega)
  obtain ⟨f1, y1⟩ := info_ok i1 (by omega)
  obtain ⟨f2, y2⟩ := info_ok i2 (by omega)
  obtain ⟨f3, y3⟩ := info_ok i3 (by omega)
  have x1 := x1.touched; have x2 := x2.touched; have x3 := x3.touched
  have y1 := y1.touched; have y2 := y2.touched; have y3 := y3.touched
  rw [e40] at x1; rw [m16] at x2; rw [m32] at x3; rw [e88] at y1; rw [i56] at y2; rw [i112] at y3
  have c5 : Touched (fun x => b.toNat + 144 ≤ x ∧ x < b.toNat + 256) s4 s6 := widen (y2.trans y3) fun x h => by omega
  have c4 : Touched (fun x => b.toNat + 88 ≤ x ∧ x < b.toNat + 256) s3 s6 := widen (y1.trans c5) fun x h => by omega
  have c3 : Touched (fun x => b.toNat + 72 ≤ x ∧ x < b.toNat + 256) s2 s6 := widen (x3.trans c4) fun x h => by omega
  have c2 : Touched (fun x => b.toNat + 56 ≤ x ∧ x < b.toNat + 256) s1 s6 := widen (x2.trans c3) fun x h => by omega
  have all : Touched (fun x => b.toNat + 40 ≤ x ∧ x < b.toNat + 256) s0 s6 := widen (x1.trans c2) fun x h => by omega
  refine ⟨rows_three (u := s6) (m := b + 40) (i := b + 88) (a := (account, 1, 0)) (d := (mint, 1, 0)) (e := (authority, 0, 1)) (g1.keep c2 (by omega) (fun x h => by omega))
    (c5.word f1 (by omega) (fun x h => by omega)) (g2.keep c3 (by omega) (fun x h => by omega)) (y3.word f2 (by omega) (fun x h => by omega))
    ?_ ?_, fun x h => all.mem x (by omega), all.sp, all.calls⟩
  · have e3 : Entry s6 (b + 40 + 32) (authority + 8) 0 1 := g3.keep c4 (by rw [m32]; omega) (fun x h => by rw [m32]; omega)
    rw [q32]; exact e3
  · rw [r56]; exact f3

/-- An order that goes out as it stands in the block: stable, and recorded with the state it went out from. -/
theorem sent_stable {K : UInt64 → Prop} {s u : SvmState} {b i d n len seeds q : UInt64} {size : Nat} {o : Order} (us : Uses size s u)
    (e : b.toNat + size = s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (rows : Rows u (b + 40) (b + i) o.accounts)
    (hd : Head u b (o.program + 8) (b + 40) n (b + d) len) (hn : n.toNat = o.accounts.length) (op : u.mem (b + d) = o.op)
    (am : match o.amount with | none => len = 1 | some v => len = 9 ∧ u.readU64 (b + d + 1) = v) (room : i.toNat + 56 * o.accounts.length ≤ size)
    (high : ∀ a ∈ o.accounts, ACC_MEM_LO.toNat ≤ a.1.toNat ∧ a.1.toNat < 2 ^ 62) :
    Runs [Stable K s (Placed o)] (fun t => Ran size s t ∧ Called o size s t)
      (sysInvokeSignedC b (b + i) n seeds q >>= fun rc => SolanaM.require (rc == 0) rc) u := by
  have sent := sent_as (q := q) (seeds := seeds) (c := Stable K s (Placed o)) us e top rows hd hn op am room high
    (fun m _ kept placed => ⟨placed, fun _ _ _ acc a r => kept a (by have := acc.1; have := r.1; omega)⟩)
  have called := sent_called (q := q) (seeds := seeds) us e top rows hd hn op am room high
  exact ⟨sent.1, fun a t r => ⟨(called.2 a t r).1, (called.2 a t r).2.2⟩⟩

/-- The same for the whole block: the accounts, then the data and the head, then the seeds of the signer. -/
theorem ordered_stable {K : UInt64 → Prop} {s s0 s1 s2 u : SvmState} {b i d d1 n seeds q amount program : UInt64} {op : UInt8}
    {size p k : Nat} {l : List Seat} {v : Unit} (us : Uses size s s0) (e : b.toNat + size = s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (f : Filled s0 s1 b i d.toNat l)
    (h : writeInstruction b (program + 8) (b + 40) n (b + d) 9 ((s1.writeU8 (b + d) op).writeU64 (b + d1) amount) = .ok v s2)
    (w : Wrote (b.toNat + p) 144 s2 u) (len : l.length = k)
    (c : d1.toNat = d.toNat + 1 ∧ n.toNat = k ∧ 40 + 16 * k ≤ i.toNat ∧ i.toNat + 56 * k ≤ d.toNat ∧ d.toNat + 9 ≤ p ∧ p + 144 ≤ size)
    (high : ∀ a ∈ l, ACC_MEM_LO.toNat ≤ a.1.toNat ∧ a.1.toNat < 2 ^ 62) :
    Runs [Stable K s (Placed ⟨program, l, op, some amount⟩)]
      (fun t => Ran size s t ∧ Called ⟨program, l, op, some amount⟩ size s t)
      (sysInvokeSignedC b (b + i) n seeds q >>= fun rc => SolanaM.require (rc == 0) rc) u := by
  have sent := ordered_as (seeds := seeds) (q := q) (c' := Stable K s (Placed ⟨program, l, op, some amount⟩)) us e top f h w len c high
    (fun m _ kept placed => ⟨placed, fun _ _ _ acc a r => kept a (by have := acc.1; have := r.1; omega)⟩)
  have called := ordered_called (seeds := seeds) (q := q) us e top f h w len c high
  exact ⟨sent.1, fun a t r => ⟨(called.2 a t r).1, (called.2 a t r).2.2⟩⟩

theorem burn_runs {K : UInt64 → Prop} {token account mint authority amount : UInt64} {s : SvmState} (room : 272 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (a1 : Account account) (a2 : Account mint) (a3 : Account authority) :
    Runs [Stable K s (Placed (burns token account mint authority amount))]
      (fun t => Ran 272 s t ∧ Called (burns token account mint authority amount) 272 s t)
      (tokenBurn token account mint authority amount) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold tokenBurn
  refine .next fun b s0 al => .next fun _ _ d1 => .next fun _ _ d2 => .next fun _ _ m1 => .next fun _ _ m2 => .next fun _ _ m3 => .next fun _ _ i1 => .next fun _ _ i2 => .next fun _ _ i3 => .next fun _ u hd => ?_
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  have n : (272 : UInt64).toNat = 272 := rfl
  have ad (o : UInt64) (l : o.toNat ≤ 272) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have e256 : (b + 256).toNat = b.toNat + 256 := ad 256 (by decide)
  have e257 : (b + 256 + 1).toNat = b.toNat + 257 := by rw [UInt64.add_assoc]; exact ad 257 (by decide)
  obtain rfl := store8_ok.mp d1
  obtain rfl := store64_ok.mp d2
  try simp only [UInt64.add_zero] at m1 m2 m3 i1 i2 i3 hd ⊢
  have w1 := wrote8 s0 (p := b + 256) (v := 8)
  have w2 := wrote64 (s0.writeU8 (b + 256) 8) (p := b + 256 + 1) (v := amount) (by omega)
  have a0 : ((s0.writeU8 (b + 256) 8).writeU64 (b + 256 + 1) amount).readU64 (b + 256 + 1) = amount := SvmState.readU64_writeU64_same ..
  have o0 : ((s0.writeU8 (b + 256) 8).writeU64 (b + 256 + 1) amount).mem (b + 256) = 8 := (w2.mem _ (by omega)).trans (by simp [SvmState.writeU8])
  have t0 := w1.touched.trans w2.touched
  generalize (s0.writeU8 (b + 256) 8).writeU64 (b + 256 + 1) amount = data at *
  obtain ⟨rows, x1⟩ := burn_laid (by omega) m1 m2 m3 i1 i2 i3
  obtain ⟨head, z⟩ := head_ok hd (by omega)
  have z := z.touched
  have t1 := x1.trans z
  have all := t0.trans t1
  have use : Uses 272 s u := ⟨fun x k => (all.mem x (by omega)).trans (us.mem x k), by rw [all.sp]; exact us.low, by rw [all.sp]; exact us.room, all.calls.trans us.calls⟩
  have e88 : (b + 88).toNat = b.toNat + 88 := ad 88 (by decide)
  have e40 : (b + 40).toNat = b.toNat + 40 := ad 40 (by decide)
  have rows' := rows_keep z _ rows (by rw [e40]; simp; omega) (by rw [e88]; simp; omega) (fun x h => by omega) (fun x h => by omega)
  refine sent_stable (o := burns token account mint authority amount) (b := b) (i := 88) (d := 256) (len := 9) (size := 272) use (by omega) top rows' head rfl
    ((t1.mem _ (by omega)).trans o0) ⟨rfl, t1.word a0 (by omega) (fun x h => by omega)⟩ (show (88 : UInt64).toNat + 56 * 3 ≤ 272 by decide) ?_
  intro a m
  simp only [burns, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · exact a1
  · exact a2
  · exact a3

/-! ### A payment out of an escrow of the curve -/

/-- The signer seeds of the curve: they stay inside 128 bytes. -/
theorem signer_wrote {p c v : UInt64} {s t : SvmState} (h : curveSigner p c s = .ok v t) (w : p.toNat + 128 < 2 ^ 64) : Wrote p.toNat 128 s t := by
  steps [curveSigner, seedKey, signerFor] at h
  obtain ⟨_, x1, ⟨_, x2, h1, h2⟩, _, x3, h4, _, x4, h5, -, rfl⟩ := h
  have first := in32 (p := p) (o := 0) (v := curveTag) (n := 128) (s := s) (by decide) w
  rw [UInt64.add_zero] at first
  have a := first.also ((curve_part h1 (by decide) w).also (curve_part h2 (by decide) w))
  have b := a.also (curve_part h4 (by decide) w)
  have c := (b.also (in8 (o := 4) (by decide) w)).also (curve_part h5 (by decide) w)
  exact c.also ((in64 (o := 112) (by decide) w).also (in64 (o := 120) (by decide) w))


/-- The state in which `transferByCurve` calls, and what it calls. -/
theorem curve_ready {b token source mint dest curve amount seeds c : UInt64}
    {v1 v2 v3 v4 v5 v6 v7 v8 v9 : Unit} {s s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 u : SvmState}
    (us : Uses 528 s s0) (sp : s0.stackSp = b) (e : b.toNat + 528 = s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (m1 : writeMeta (b + 40) source 1 0 s0 = .ok v1 s1) (i1 : writeAccountInfo (b + 104) source s1 = .ok v2 s2)
    (m2 : writeMeta (b + 56) mint 0 0 s2 = .ok v3 s3) (i2 : writeAccountInfo (b + 160) mint s3 = .ok v4 s4)
    (m3 : writeMeta (b + 72) dest 1 0 s4 = .ok v5 s5) (i3 : writeAccountInfo (b + 216) dest s5 = .ok v6 s6)
    (m4 : writeMeta (b + 88) curve 0 1 s6 = .ok v7 s7) (i4 : writeAccountInfo (b + 272) curve s7 = .ok v8 s8)
    (hd : writeInstruction b (token + 8) (b + 40) 4 (b + 328) 10 (((s8.writeU8 (b + 328) 12).writeU64 (b + 329) amount).writeU8 (b + 337) 6) = .ok v9 s9)
    (sg : curveSigner (b + 344) c s9 = .ok seeds u)
    (a : Account source ∧ Account mint ∧ Account dest ∧ Account curve) :
    Asks ⟨token, source, mint, dest, curve, amount⟩ u.mem (callOf u b (b + 104) 4 seeds 1) ∧ Uses 528 s u ∧
      Listing (fun y => y ∈ [source, mint, dest, curve]) (callOf u b (b + 104) 4 seeds 1) ∧ ∀ rc t x, sysInvokeSignedC b (b + 104) 4 seeds 1 u = .ok rc t → b.toNat + 528 ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → t.mem x = u.mem x := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have wb : b.toNat + 512 < 2 ^ 64 := by omega
  obtain ⟨l8, w8⟩ := laid_ok (c := ⟨token, source, mint, dest, curve, amount⟩) wb m1 i1 m2 i2 m3 i3 m4 i4
  obtain ⟨hd, dat, w9⟩ := data_ok wb hd
  have b344 : (b + 344).toNat = b.toNat + 344 := plus (by simp; omega)
  have w10 := signer_wrote sg (by omega)
  have t10 := w10.touched
  rw [b344] at t10
  have b0 : (b + 328).toNat = b.toNat + 328 := plus (by simp; omega)
  have b1 : (b + 328 + 1).toNat = b.toNat + 329 := by rw [UInt64.add_assoc]; exact plus (n := 329) (by simp; omega)
  have b9 : (b + 328 + 9).toNat = b.toNat + 337 := by rw [UInt64.add_assoc]; exact plus (n := 337) (by simp; omega)
  have all := (w8.trans w9).trans t10
  obtain ⟨ask, listed, far⟩ := ((l8.keep w9 wb (fun x z => by omega)).keep t10 wb (fun x z => by omega)).send (seeds := seeds)
    (hd.keep t10 (by omega) (fun x z => by omega))
    ⟨(t10.mem _ (by omega)).trans dat.1, t10.word dat.2.1 (by omega) (fun x z => by omega), (t10.mem _ (by omega)).trans dat.2.2⟩
    (by omega) a
  exact ⟨ask, ⟨fun x k => (all.mem x (by omega)).trans (us.mem x k), by rw [all.sp, sp]; omega, by rw [all.sp, sp]; omega, all.calls.trans us.calls⟩,
    listed, fun rc t x h l k => far rc t x h (by omega) k⟩

theorem accounts_in {K : UInt64 → Prop} {a b c d : UInt64} (ha : K a) (hb : K b) (hc : K c) (hd : K d) :
    ∀ y, y ∈ [a, b, c, d] → K y := by
  intro y m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl <;> assumption

/-- **A payment out of an escrow of the curve** is one call: it asks the Token program for the transfer of exactly the
    amount given, between the accounts given, signed by the curve. -/
theorem pay_runs {K W : UInt64 → Prop} {token source dest curve args : UInt64} {s : SvmState}
    (room : 528 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (arg : s.stackSp.toNat ≤ args.toNat ∧ args.toNat + 16 ≤ ACC_MEM_LO.toNat)
    (a1 : Account source) (a2 : Account (s.readU64 args)) (a3 : Account dest) (a4 : Account curve)
    (k1 : K source) (k2 : K (s.readU64 args)) (k3 : K dest) (k4 : K curve)
    (wa : W source) (wb : W dest) :
    Runs [Stable K s (Asks ⟨token, source, s.readU64 args, dest, curve, s.readU64 (args + 8)⟩)]
      (fun t => Ran 528 s t ∧ Holds K W s t ∧ Steady K s t)
      (transferByCurve token source dest curve args) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have args8 : (args + 8).toNat = args.toNat + 8 := plus (by simp; omega)
  unfold transferByCurve
  refine .next fun b s0 al => .next fun mint s1 l1 => .next fun _ _ m1 => .next fun _ _ i1 => .next fun _ _ m2 => .next fun _ _ i2 => .next fun _ _ m3 => .next fun _ _ i3 =>
    .next fun _ _ m4 => .next fun _ s8 i4 => .next fun _ _ d1 => .next fun amount _ l2 => .next fun _ _ d2 => .next fun _ _ d3 => .next fun _ s9 hd => .next fun sg u last => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : (528 : UInt64).toNat = 528 := rfl
  obtain ⟨rfl, rfl⟩ := load64_ok.mp l1
  obtain rfl := store8_ok.mp d1
  obtain ⟨rfl, rfl⟩ := load64_ok.mp l2
  obtain rfl := store64_ok.mp d2
  obtain rfl := store8_ok.mp d3
  rw [UInt64.add_zero, us.r64 (p := args) (by omega) (by omega)] at m2 i2
  have keep : s8.readU64 (args + 8) = s.readU64 (args + 8) := by
    have w : b.toNat + 512 < 2 ^ 64 := by omega
    have k := (laid_ok (c := ⟨token, source, s.readU64 args, dest, curve, 0⟩) w m1 i1 m2 i2 m3 i3 m4 i4).2
    have w1 : (b + 328).toNat = b.toNat + 328 := plus (by simp; omega)
    rw [(wrote8 _).r64 (by omega) (by omega)] at *
    exact (read64_same (by omega) (fun x a c => k.mem x (by omega))).trans (us.r64 (by omega) (by omega))
  have amt : (s8.writeU8 (b + 328) 12).readU64 (args + 8) = s.readU64 (args + 8) := by
    have w1 : (b + 328).toNat = b.toNat + 328 := plus (by simp; omega)
    rw [(wrote8 _).r64 (by omega) (by omega)]; exact keep
  rw [amt] at hd
  obtain ⟨ask, use, listed, far⟩ := curve_ready us sp e top m1 i1 m2 i2 m3 i3 m4 i4 hd last ⟨a1, a2, a3, a4⟩
  have made : Makes [Stable K s (Asks ⟨token, source, s.readU64 args, dest, curve, s.readU64 (args + 8)⟩)]
      (sysInvokeSignedC b (b + 104) 4 sg 1 >>= fun rc => SolanaM.require (rc == 0) rc) u :=
    .call (stable_uses (c := Asks _) ask use top) (fun rc t _ n => ⟨quiet _ _, rc, t, by rw [beq_false_of_ne n]; rfl⟩) fun _ _ _ _ => .quiet (quiet _ _)
  refine ⟨made, fun _ t run => ?_⟩
  obtain ⟨rc, t', call, z0⟩ := bind_ok.mp run
  obtain ⟨z, rfl⟩ := require_ok.mp z0
  obtain ⟨-, sp'⟩ := call_recorded call (eq_of_beq z)
  have same : settingOf u = settingOf s := by
    have h1 := setting_ok al
    have h3 := setting_ok m1
    have h4 := setting_ok i1
    have h5 := setting_ok m2
    have h6 := setting_ok i2
    have h7 := setting_ok m3
    have h8 := setting_ok i3
    have h9 := setting_ok m4
    have h10 := setting_ok i4
    have h11 := setting_ok hd
    have h12 := setting_ok last
    exact h12.trans (h11.trans (h10.trans (h9.trans (h8.trans (h7.trans (h6.trans (h5.trans (h4.trans (h3.trans h1)))))))))
  exact ⟨⟨fun x k l => (far _ _ x call (by omega) l).trans (use.mem x k), by rw [sp']; exact use.low, by rw [sp']; exact use.room⟩,
    holds_call use same top call (listed.mono (accounts_in k1 k2 k3 k4)) (asks_writes ask wa wb),
    steady_call use same top call (listed.mono (accounts_in k1 k2 k3 k4))⟩

theorem next_curve {α : Type} {l : List Calls} {P : SvmState → Prop} {s : SvmState} {arr i : UInt64} {f : UInt64 → SolanaM α}
    (h : Runs l P (f (s.readU64 (arr + 8 * i))) s) : Runs l P (Curve.acc arr i >>= f) s :=
  .next fun _ _ e => by obtain ⟨rfl, rfl⟩ := load64_ok.mp e; exact h

/-! ### The recorded reserve -/

theorem record_at {x o : UInt64} (a : Account x) (l : o.toNat ≤ 512) : (x + 88 + o).toNat = x.toNat + 88 + o.toNat := by
  have h2 := a.2
  have e : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  rw [plus (by omega), e]

/-! ### The record between the calls -/

instance (c : UInt64) : Reads (issued c) := by only_reads [issued]
instance (c : UInt64) : Silent (issued c) := by silent [issued]
instance (p a : UInt64) : Silent (credit p a) := by silent [credit]
instance (p a : UInt64) : Silent (count p a) := by silent [count]
instance (c a : UInt64) : Silent (shareFee c a) := by silent [shareFee]
instance (c : UInt64) : Silent (potLimit c) := by
  unfold potLimit; repeat' (first | infer_instance | refine @silent_bind _ _ _ _ ?_ (fun _ => ?_) | split)
instance (c : UInt64) : Silent (capPot c) := by
  unfold capPot; repeat' (first | infer_instance | refine @silent_bind _ _ _ _ ?_ (fun _ => ?_) | split)
instance (c : UInt64) : Silent (retire c) := by silent [retire]
instance (c a b : UInt64) : Silent (takePart c a b) := by
  unfold takePart; repeat' (first | infer_instance | refine @silent_bind _ _ _ _ ?_ (fun _ => ?_) | split)
instance (c a b : UInt64) : Silent (mintedFor c a b) := by
  unfold mintedFor; repeat' (first | infer_instance | refine @silent_bind _ _ _ _ ?_ (fun _ => ?_) | split)
instance (c a b : UInt64) : Silent (outFor c a b) := by
  unfold outFor; repeat' (first | infer_instance | refine @silent_bind _ _ _ _ ?_ (fun _ => ?_) | split)
instance (c a : UInt64) : Silent (entryOf c a) := by
  unfold entryOf; repeat' (first | infer_instance | refine @silent_bind _ _ _ _ ?_ (fun _ => ?_) | split)
instance (c a : UInt64) : Silent (fillBuffer c a) := by silent [fillBuffer]
instance (c a b : UInt64) : Silent (buyFee c a b) := by
  unfold buyFee; repeat' (first | infer_instance | refine @silent_bind _ _ _ _ ?_ (fun _ => ?_) | split)

instance (c a : UInt64) : Silent (resetRecord c a) := by silent [resetRecord]

/-- An account whose bytes stay has the same record. -/
theorem books_stay {x : UInt64} {s t : SvmState} (a : Account x) (h : Stays x s t) : SameBooks s t x := fun o l _ => by
  have h2 := a.2
  have e := CurveRecord.field_at a l
  exact ⟨read64_same (by omega) fun y l m => h.mem y (by unfold Inside; omega), h.mem _ (by unfold Inside; omega)⟩

/-- New stack leaves the record of the account as it is. -/
theorem books_used {x : UInt64} {k : Nat} {s t : SvmState} (n : Near s (x + 88)) (u : Uses k s t) : SameBooks s t x := fun o l _ =>
  ⟨u.word n (by omega), u.byte n (by omega)⟩

/-- Writes behind the first word of the record of the account at `p` keep all accounts where they are. -/
theorem steady_wrote {K : UInt64 → Prop} {p : UInt64} {b n : Nat} {s t : SvmState} (kp : K p) (a : Account p) (e : settingOf t = settingOf s)
    (w : Wrote b n s t) (lo : p.toNat + 96 ≤ b) (hi : b + n ≤ p.toNat + 10328) : Steady K s t := by
  have h2 := a.2
  have e88 : (p + 88).toNat = p.toNat + 88 := plus (by simp; omega)
  exact steady_data kp e fun y l => w.mem y (by omega)

/-! ### SellV1 -/

/-- One leg of a sale: the amount goes into the block, and the curve pays it from its escrow. -/
theorem leg_runs {K W : UInt64 → Prop} {arr args k amount token escrow curve : UInt64} {x : SvmState} (inp : Input x arr 9) (l : k.toNat < 9)
    (room : 528 ≤ x.stackSp.toNat) (top : x.stackSp.toNat < ACC_MEM_LO.toNat) (arg : x.stackSp.toNat ≤ args.toNat ∧ args.toNat + 16 ≤ ACC_MEM_LO.toNat)
    (below : args.toNat + 16 ≤ arr.toNat) (a1 : Account escrow) (a2 : Account (x.readU64 args)) (a4 : Account curve)
    (g1 : K escrow) (g2 : K (x.readU64 args)) (g3 : K (x.readU64 (arr + 8 * k))) (g4 : K curve)
    (w1 : W escrow) (w2 : W (x.readU64 (arr + 8 * k))) :
    Runs [Stable K x (Asks ⟨token, escrow, x.readU64 args, x.readU64 (arr + 8 * k), curve, amount⟩)]
      (fun t => Ran 528 (x.writeU64 (args + 8) amount) t ∧ t.readU64 args = x.readU64 args ∧ Holds K W x t ∧ Steady K x t)
      (do storeU64 args 8 amount; transferByCurve token escrow (← Curve.acc arr k) curve args) x := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have args8 : (args + 8).toNat = args.toNat + 8 := plus (by simp; omega)
  have h1 := inp.low; have h2 := inp.high
  have ek : (arr + 8 * k).toNat = arr.toNat + 8 * k.toNat := by
    have e1 : (8 * k).toNat = 8 * k.toNat := by rw [UInt64.toNat_mul]; simp; omega
    rw [plus (by omega), e1]
  refine .next fun _ u k1 => .next fun d v k2 => ?_
  obtain rfl := store64_ok.mp k1
  obtain ⟨rfl, rfl⟩ := load64_ok.mp k2
  have w := wrote64 x (p := args + 8) (v := amount) (by omega)
  have m : (x.writeU64 (args + 8) amount).readU64 args = x.readU64 args := w.r64 (by omega) (by omega)
  have q : (x.writeU64 (args + 8) amount).readU64 (arr + 8 * k) = x.readU64 (arr + 8 * k) := w.r64 (by omega) (by omega)
  have v : (x.writeU64 (args + 8) amount).readU64 (args + 8) = amount := SvmState.readU64_writeU64_same ..
  rw [q]
  have h := pay_runs (K := K) (W := W) (token := token) (source := escrow) (dest := x.readU64 (arr + 8 * k)) (curve := curve) (args := args)
    (s := x.writeU64 (args + 8) amount) room top arg a1 (m.symm ▸ a2) (inp.acc k l) a4 g1 (m.symm ▸ g2) g3 g4 w1 w2
  rw [m, v] at h
  have before : Steady K x (x.writeU64 (args + 8) amount) := steady_low rfl fun y hy => w.mem y (by omega)
  refine ⟨Makes.back (l := [_]) h.1 before, fun a t e => ?_⟩
  have r := h.2 a t e
  exact ⟨r.1, (r.1.r64 (p := args) arg.1 (by omega)).trans m, (holds_wrote w rfl (by omega)).trans r.2.1, before.trans r.2.2⟩

/-- The positions of the accounts that the calls of a trade may write: share mint, share account, reserve escrow, quote
    account and fee escrow. -/
def tradeWrites : List UInt64 := [2, 3, 5, 6, 7]

theorem trade_small (j : UInt64) (m : j ∈ tradeWrites) : j.toNat < 9 := by
  simp only [tradeWrites, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl <;> decide

/-- The calls of a sale that settle the shares, on the accounts of the instruction: burn the shares, pay the seller, book
    the fee. -/
def settled (P : UInt64 → UInt64) (shares net fee : UInt64) : List Calls :=
  Placed (burns (P 8) (P 3) (P 2) (P 0) shares) ::
    (payment ⟨P 8, P 5, P 4, P 6, P 1, net⟩ ++ payment ⟨P 8, P 5, P 4, P 7, P 1, fee⟩)

/-- All calls of a sale: the last one pays the seller's part of the pot out of the fee escrow. -/
def sale (P : UInt64 → UInt64) (shares net fee part : UInt64) : List Calls :=
  settled P shares net fee ++ payment ⟨P 8, P 7, P 4, P 6, P 1, part⟩

theorem transfers_runs {K W : UInt64 → Prop} {arr shares net fee : UInt64} {s : SvmState} (inp : Input s arr 9) (room : 1344 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (sub : ∀ i : UInt64, i.toNat < 9 → K (s.readU64 (arr + 8 * i)))
    (own : ∀ j ∈ tradeWrites, W (s.readU64 (arr + 8 * j))) :
    Runs ((settled (fun i => s.readU64 (arr + 8 * i)) shares net fee).map (Stable K s))
      (fun t => Ran 1344 s t ∧ Holds K W s t ∧ Steady K s t)
      (sellTransfers arr shares net fee) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold sellTransfers settled
  simp only [List.map_cons, List.map_append]
  refine .next fun args s0 al => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (by simp; omega)
  have n : (16 : UInt64).toNat = 16 := rfl
  have i0 := inp.keep us.ran
  have P (i : UInt64) (l : i.toNat < 9) : s0.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := inp.same us.ran i l
  refine next_curve <| next_curve <| next_curve <| next_curve <| next_curve <| next_curve ?_
  rw [P 8 (by decide), P 5 (by decide), P 1 (by decide), P 3 (by decide), P 2 (by decide), P 0 (by decide)]
  have burn := burn_runs (K := K) (token := s.readU64 (arr + 8 * 8)) (account := s.readU64 (arr + 8 * 3)) (mint := s.readU64 (arr + 8 * 2))
    (authority := s.readU64 (arr + 8 * 0)) (amount := shares) (s := s0) (by rw [sp]; omega) (by rw [sp]; omega) (inp.acc 3 (by decide)) (inp.acc 2 (by decide)) (inp.acc 0 (by decide))
  have start : Steady K s s0 := steady_uses us (setting_ok al) (by omega)
  refine .part (Makes.back (l := [_]) burn.1 start) fun x u k1 => ?_
  have b1 := burn.2 x u k1
  have r1 := b1.1
  have burners : ∀ a ∈ (burns (s.readU64 (arr + 8 * 8)) (s.readU64 (arr + 8 * 3)) (s.readU64 (arr + 8 * 2)) (s.readU64 (arr + 8 * 0)) shares).accounts,
      K a.1 := by
    intro a m
    simp only [burns, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> exact sub _ (by decide)
  have burned : ∀ a ∈ (burns (s.readU64 (arr + 8 * 8)) (s.readU64 (arr + 8 * 3)) (s.readU64 (arr + 8 * 2)) (s.readU64 (arr + 8 * 0)) shares).accounts,
      a.2.1 ≠ 0 → W a.1 := by
    intro a m w
    simp only [burns, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact own 3 (by decide)
    · exact own 2 (by decide)
    · exact absurd rfl w
  have held1 : Holds K W s u :=
    (holds_uses us (setting_ok al) (by omega)).trans (holds_called b1.2 (burn.1.setting k1) (by rw [sp]; omega) burners burned)
  have steady1 : Steady K s u := start.trans (steady_called b1.2 (burn.1.setting k1) (by rw [sp]; omega) burners)
  have i1 := i0.keep r1
  refine next_curve <| .next fun _ v k2 => ?_
  obtain rfl := store64_ok.mp k2
  have mint : u.readU64 (arr + 8 * 4) = s.readU64 (arr + 8 * 4) := (i0.same r1 4 (by decide)).trans (P 4 (by decide))
  rw [UInt64.add_zero, mint]
  have args0 : args.toNat + 8 < 2 ^ 64 := by omega
  have w := wrote64 u (p := args) (v := s.readU64 (arr + 8 * 4)) args0
  have r1sp := r1.room
  have r1low := r1.low
  generalize hv : u.writeU64 args (s.readU64 (arr + 8 * 4)) = v at w ⊢
  have key : v.readU64 args = s.readU64 (arr + 8 * 4) := by rw [← hv]; exact SvmState.readU64_writeU64_same ..
  have spv : v.stackSp = u.stackSp := by rw [← hv]; rfl
  have r2 : Ran 288 s v := by
    have r := us.ran.trans r1
    exact ⟨fun y lo1 hi => (w.mem y (by omega)).trans (r.mem y lo1 hi), by rw [spv]; exact r.low, by rw [spv]; exact r.room⟩
  have held2 : Holds K W s v := held1.trans (holds_wrote w (by rw [← hv]; rfl) (by have := inp.low; have := inp.high; omega))
  have steady2 : Steady K s v := steady1.trans (steady_low (by rw [← hv]; rfl) fun z hz => w.mem z (by have := inp.low; have := inp.high; omega))
  have part (k amount : UInt64) (l : k.toNat < 9) (wk : W (s.readU64 (arr + 8 * k))) (y : SvmState) (r : Ran 816 s y) (st : Steady K s y) (m : y.readU64 args = s.readU64 (arr + 8 * 4))
      (low : y.stackSp.toNat ≤ args.toNat) :
      Runs ((payment ⟨s.readU64 (arr + 8 * 8), s.readU64 (arr + 8 * 5), s.readU64 (arr + 8 * 4), s.readU64 (arr + 8 * k), s.readU64 (arr + 8 * 1), amount⟩).map (Stable K s))
        (fun t => (∀ z : UInt64, s.stackSp.toNat ≤ z.toNat → z.toNat < ACC_MEM_LO.toNat → t.mem z = y.mem z) ∧
          t.stackSp.toNat ≤ y.stackSp.toNat ∧ y.stackSp.toNat ≤ t.stackSp.toNat + 528 ∧ t.readU64 args = s.readU64 (arr + 8 * 4) ∧
          Holds K W y t ∧ Steady K y t)
        (if amount > 0 then (do storeU64 args 8 amount; transferByCurve (s.readU64 (arr + 8 * 8)) (s.readU64 (arr + 8 * 5)) (← Curve.acc arr k) (s.readU64 (arr + 8 * 1)) args) else pure ()) y := by
    have rl := r.low; have rr := r.room
    by_cases z : amount > 0
    · have nz : amount ≠ 0 := by rintro rfl; exact absurd z (by decide)
      have h := leg_runs (K := K) (W := W) (token := s.readU64 (arr + 8 * 8)) (escrow := s.readU64 (arr + 8 * 5)) (curve := s.readU64 (arr + 8 * 1)) (amount := amount)
        (inp.keep r) l (by omega) (by omega) ⟨low, by omega⟩ (by have := inp.low; omega) (inp.acc 5 (by decide)) (m.symm ▸ inp.acc 4 (by decide)) (inp.acc 1 (by decide))
        (sub 5 (by decide)) (m.symm ▸ sub 4 (by decide)) (by rw [inp.same r k l]; exact sub k l) (sub 1 (by decide))
        (own 5 (by decide)) (by rw [inp.same r k l]; exact wk)
      rw [m, inp.same r k l] at h
      rw [ite_eq_left z]
      have w := wrote64 y (p := args + 8) (v := amount) (by rw [plus (by simp; omega)]; simp; omega)
      have e8 : (args + 8).toNat = args.toNat + 8 := plus (by simp; omega)
      simp only [payment, nz, ↓reduceIte, List.map_cons, List.map_nil]
      refine ⟨Makes.back (l := [_]) h.1 st, fun a t ev => ?_⟩
      obtain ⟨r2, m2, g2, st2⟩ := h.2 a t ev
      have sp : (y.writeU64 (args + 8) amount).stackSp = y.stackSp := w.sp
      have l2 := r2.low; have o2 := r2.room
      rw [sp] at l2 o2
      exact ⟨fun z z1 z2 => (r2.mem z (by rw [sp]; omega) z2).trans (w.mem z (by omega)), l2, o2, m2, g2, st2⟩
    · have nz : amount = 0 := UInt64.le_zero_iff.mp (UInt64.not_lt.mp z)
      rw [ite_eq_right z]
      simp only [payment, nz, ↓reduceIte, List.map_nil]
      exact .done fun _ _ h => by obtain ⟨-, rfl⟩ := pure_ok.mp h; exact ⟨fun _ _ _ => rfl, Nat.le_refl _, by omega, m, Holds.refl _ _ _, Steady.refl _ _⟩
  have join (amount k : UInt64) (g : Unit → SolanaM Unit) :
      (storeU64 args 8 amount >>= fun _ => Curve.acc arr k >>= fun d =>
        transferByCurve (s.readU64 (arr + 8 * 8)) (s.readU64 (arr + 8 * 5)) d (s.readU64 (arr + 8 * 1)) args >>= g)
      = ((storeU64 args 8 amount >>= fun _ => Curve.acc arr k >>= fun d =>
        transferByCurve (s.readU64 (arr + 8 * 8)) (s.readU64 (arr + 8 * 5)) d (s.readU64 (arr + 8 * 1)) args) >>= g) := by
    simp only [bind_next]
  have after (y : SvmState) (r : Ran 816 s y) (st : Steady K s y) (g : Holds K W s y) (m : y.readU64 args = s.readU64 (arr + 8 * 4))
      (low' : y.stackSp.toNat ≤ args.toNat) :
      Runs ((payment ⟨s.readU64 (arr + 8 * 8), s.readU64 (arr + 8 * 5), s.readU64 (arr + 8 * 4), s.readU64 (arr + 8 * 7), s.readU64 (arr + 8 * 1), fee⟩).map (Stable K s))
        (fun t => Ran 1344 s t ∧ Holds K W s t ∧ Steady K s t)
        (if fee > 0 then (do storeU64 args 8 fee; transferByCurve (s.readU64 (arr + 8 * 8)) (s.readU64 (arr + 8 * 5)) (← Curve.acc arr 7) (s.readU64 (arr + 8 * 1)) args) else pure ()) y := by
    have h := part 7 fee (by decide) (own 7 (by decide)) y r st m low'
    refine ⟨h.1, fun a t e => ?_⟩
    obtain ⟨f, l, o, -, g', st'⟩ := h.2 a t e
    have rl := r.low; have rr := r.room
    exact ⟨⟨fun z z1 z2 => (f z z1 z2).trans (r.mem z z1 z2), by omega, by omega⟩, g.trans g', st.trans st'⟩
  have r2' : Ran 816 s v := ⟨r2.mem, r2.low, by have := r2.room; omega⟩
  have low : v.stackSp.toNat ≤ args.toNat := by rw [spv]; have := r1.low; rw [sp] at this; exact this
  by_cases z : net > 0
  · rw [ite_eq_left z, join]
    have h := part 6 net (by decide) (own 6 (by decide)) v r2' steady2 key low
    rw [ite_eq_left z] at h
    refine .part h.1 fun a y e => ?_
    obtain ⟨f, l, o, m, g, st⟩ := h.2 a y e
    have r2l := r2.low; have r2r := r2.room
    have vl : v.stackSp.toNat ≤ args.toNat := low
    refine after y ⟨fun z z1 z2 => (f z z1 z2).trans (r2.mem z z1 z2), by omega, by omega⟩ (steady2.trans st) (held2.trans g) m (by omega)
  · have nz : net = 0 := UInt64.le_zero_iff.mp (UInt64.not_lt.mp z)
    rw [ite_eq_right z]
    simp only [payment, nz, ↓reduceIte, List.map_nil]
    exact after v r2' steady2 held2 key low


/-- What a sale of `shares` out of `supply` takes from the reserve: in a fair launch a two-hundredth of them. -/
def saleOut (kind : UInt8) (shares supply reserve quote virtual : UInt64) : UInt64 :=
  if shares = supply then reserve else
    if kind = kindFair then shares / FAIR_SHARES else UInt64.ofNat (shares.toNat * quote.toNat / (virtual + shares).toNat)

/-- The shares for `net`: two hundred for an atom in a fair launch. -/
def mintedAmount (kind : UInt8) (net shares quote : UInt64) : UInt64 :=
  if kind = kindFair then net * FAIR_SHARES else UInt64.ofNat (net.toNat * shares.toNat / (quote + net).toNat)

theorem out_ok {c shares supply o : UInt64} {s t : SvmState} (h : outFor c shares supply s = .ok o t) :
    o = saleOut (s.readU8 (c + Crv.kind)) shares supply (s.readU64 (c + Crv.reserve)) (s.readU64 (c + Crv.virtualQuote))
      (s.readU64 (c + Crv.virtualShares)) ∧ t = s := by
  unfold outFor at h
  unfold saleOut
  split at h
  · rename_i z
    rw [ite_eq_left (eq_of_beq z)]; exact load64_ok.mp h
  · rename_i z
    rw [ite_eq_right (show shares ≠ supply from fun e => z (by rw [e]; exact beq_self_eq_true _))]
    obtain ⟨k, _, h0, k0⟩ := bind_ok.mp h
    obtain ⟨rfl, q⟩ := load8_ok.mp h0
    obtain rfl := q.symm
    split at k0
    · rename_i f
      obtain ⟨rfl, rfl⟩ := pure_ok.mp k0
      rw [ite_eq_left (eq_of_beq f)]; exact ⟨rfl, rfl⟩
    · rename_i f
      rw [ite_eq_right (show s.readU8 (c + Crv.kind) ≠ kindFair from fun e => f (by rw [e]; exact beq_self_eq_true _))]
      obtain ⟨_, _, h1, k1⟩ := bind_ok.mp k0
      obtain ⟨rfl, rfl⟩ := load64_ok.mp h1
      obtain ⟨_, _, h2, k2⟩ := bind_ok.mp k1
      obtain ⟨rfl, rfl⟩ := load64_ok.mp h2
      obtain ⟨_, _, h3, h4⟩ := bind_ok.mp k2
      unfold Curve.add at h3
      obtain ⟨_, _, h5, h6⟩ := bind_ok.mp h3
      obtain ⟨-, rfl⟩ := require_ok.mp h5
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h6
      obtain ⟨-, hq, rfl⟩ := (mulDiv64_ok_iff ..).mp h4
      exact ⟨by rw [← hq, UInt64.ofNat_toNat], rfl⟩

theorem minted_ok {c net shares m : UInt64} {s t : SvmState} (h : mintedFor c net shares s = .ok m t) :
    m = mintedAmount (s.readU8 (c + Crv.kind)) net shares (s.readU64 (c + Crv.virtualQuote)) ∧ t = s := by
  unfold mintedFor at h
  unfold mintedAmount
  obtain ⟨k, _, h0, k0⟩ := bind_ok.mp h
  obtain ⟨rfl, q⟩ := load8_ok.mp h0
  obtain rfl := q.symm
  split at k0
  · rename_i f
    obtain ⟨rfl, rfl⟩ := pure_ok.mp k0
    rw [ite_eq_left (eq_of_beq f)]; exact ⟨rfl, rfl⟩
  · rename_i f
    rw [ite_eq_right (show s.readU8 (c + Crv.kind) ≠ kindFair from fun e => f (by rw [e]; exact beq_self_eq_true _))]
    obtain ⟨_, _, h1, k1⟩ := bind_ok.mp k0
    obtain ⟨rfl, rfl⟩ := load64_ok.mp h1
    obtain ⟨-, hq, rfl⟩ := (mulDiv64_ok_iff ..).mp k1
    exact ⟨by rw [← hq, UInt64.ofNat_toNat], rfl⟩

/-- The fee out of that: the rounded-up share, and never the whole amount. -/
def saleFee (out bps : UInt64) : UInt64 :=
  if out = 0 then 0 else min (UInt64.ofNat ((out.toNat * bps.toNat + BPS.toNat - 1) / BPS.toNat)) (out - 1)

/-! `sell` computes the fee in a branch that goes on with the rest of the instruction; this is the branch alone. -/

def feeStep (c out : UInt64) : SolanaM UInt64 :=
  if (out == 0) = true then pure 0 else
    loadU64 c Crv.feeBps >>= fun b => mulDiv64Ceil out b BPS >>= fun q => pure (min q (out - 1))

instance (c a : UInt64) : Silent (feeStep c a) := by silent [feeStep]

theorem fee_bind {α : Type} (c out : UInt64) (g : UInt64 → SolanaM α) :
    (if (out == 0) = true then pure 0 >>= g else
      loadU64 c Crv.feeBps >>= fun b => mulDiv64Ceil out b BPS >>= fun q => pure (min q (out - 1)) >>= g)
    = feeStep c out >>= g := by
  unfold feeStep; split <;> simp only [bind_next]

theorem settle_sale {K W : UInt64 → Prop} {arr shares net fee : UInt64} {s : SvmState} (inp : Input s arr 9) (room : 1344 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (sub : ∀ i : UInt64, i.toNat < 9 → K (s.readU64 (arr + 8 * i)))
    (own : ∀ j ∈ tradeWrites, W (s.readU64 (arr + 8 * j))) :
    Runs ((settled (fun i => s.readU64 (arr + 8 * i)) shares net fee).map (Stable K s))
      (fun t => Ran 1344 s t ∧ Holds K W s t ∧ Steady K s t) (sellSettle arr shares net fee) s := by
  unfold sellSettle
  refine next_curve <| next_curve <| next_curve <| .next fun _ t1 h1 => ?_
  obtain rfl := (reads h1).symm
  refine .next fun _ t2 h2 => ?_
  obtain rfl := (reads h2).symm
  refine .next fun _ t3 h3 => ?_
  obtain rfl := (reads h3).symm
  refine .next fun _ t4 h4 => ?_
  obtain rfl := (reads h4).symm
  have h := transfers_runs (K := K) (W := W) (shares := shares) (net := net) (fee := fee) inp room top sub own
  rw [← List.append_nil (List.map _ (settled _ shares net fee))]
  refine .part h.1 fun x u e => .done fun _ w k => ?_
  have same : w = u := by
    obtain ⟨_, _, c, k⟩ := bind_ok.mp k
    obtain rfl := (reads c).symm
    obtain ⟨_, _, c, k⟩ := bind_ok.mp k
    obtain rfl := (reads c).symm
    obtain ⟨_, _, c, k⟩ := bind_ok.mp k
    obtain rfl := (reads c).symm
    obtain ⟨_, _, c, k⟩ := bind_ok.mp k
    obtain rfl := (reads c).symm
    obtain ⟨_, _, c, k⟩ := bind_ok.mp k
    obtain rfl := (reads c).symm
    exact (reads k).symm ▸ rfl
  subst same
  exact h.2 x _ e

/-- The address at `p` is the one spelled out by the four words. -/
def KeyWords (s : SvmState) (p w0 w1 w2 w3 : UInt64) : Prop :=
  s.readU64 (p + 0) = w0 ∧ s.readU64 (p + 8) = w1 ∧ s.readU64 (p + 16) = w2 ∧ s.readU64 (p + 24) = w3

/-- The account at `a` is the classic Token program compiled into this program. -/
def IsTokenProgram (s : SvmState) (a : UInt64) : Prop :=
  KeyWords s (a + 8) TOKEN_PROGRAM_0 TOKEN_PROGRAM_1 TOKEN_PROGRAM_2 TOKEN_PROGRAM_3

/-- The account at `a` is the quote mint compiled into this program. -/
def IsQuoteMint (s : SvmState) (a : UInt64) : Prop := KeyWords s (a + 8) QUOTE_MINT_0 QUOTE_MINT_1 QUOTE_MINT_2 QUOTE_MINT_3

theorem key_words {p w0 w1 w2 w3 : UInt64} {b : Bool} {s t : SvmState} (h : Curve.keyIs p w0 w1 w2 w3 s = .ok b t) :
    t = s ∧ (b = true → KeyWords s p w0 w1 w2 w3) := by
  unfold Curve.keyIs at h
  obtain ⟨_, y1, q1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := load64_ok.mp q1
  obtain ⟨_, y2, q2, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := load64_ok.mp q2
  obtain ⟨_, y3, q3, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := load64_ok.mp q3
  obtain ⟨_, y4, q4, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := load64_ok.mp q4
  obtain ⟨rfl, rfl⟩ := pure_ok.mp h
  refine ⟨rfl, fun good => ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at good
  exact ⟨good.1.1.1, good.1.1.2, good.1.2, good.2⟩

theorem token_required {a : UInt64} {u : Unit} {s t : SvmState} (h : Curve.requireToken a s = .ok u t) : t = s ∧ IsTokenProgram s a := by
  unfold Curve.requireToken tokenKey at h
  obtain ⟨b, x, h1, h2⟩ := bind_ok.mp h
  obtain ⟨rfl, words⟩ := key_words h1
  obtain ⟨good, rfl⟩ := require_ok.mp h2
  exact ⟨rfl, words good⟩

theorem quote_required {a : UInt64} {u : Unit} {s t : SvmState} (h : Curve.requireQuote a s = .ok u t) : t = s ∧ IsQuoteMint s a := by
  unfold Curve.requireQuote quoteKey at h
  obtain ⟨b, x, h1, h2⟩ := bind_ok.mp h
  obtain ⟨rfl, words⟩ := key_words h1
  obtain ⟨good, rfl⟩ := require_ok.mp h2
  exact ⟨rfl, words good⟩

theorem signed_trade {arr : UInt64} {u : Unit} {s t : SvmState} (h : tradeAccounts arr s = .ok u t) :
    t = s ∧ s.readU8 (s.readU64 (arr + 8 * 0) + 1) ≠ 0 ∧ IsQuoteMint s (s.readU64 (arr + 8 * 4)) ∧
      IsTokenProgram s (s.readU64 (arr + 8 * 8)) := by
  have same := reads h
  unfold tradeAccounts at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, q⟩ := load64_ok.mp h1
  obtain rfl := q.symm
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  have signed : s.readU8 (s.readU64 (arr + 8 * 0) + 1) ≠ 0 := by
    unfold Curve.requireSigner at h2
    obtain ⟨b, _, h3, h4⟩ := bind_ok.mp h2
    obtain ⟨hb, -⟩ := signer_ok.mp h3
    have k := (require_ok.mp h4).1
    rw [hb] at k
    simpa using k
  obtain rfl := (reads h2).symm
  iterate 6
    obtain ⟨_, _, a1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, q⟩ := load64_ok.mp a1
    obtain rfl := q.symm
    obtain ⟨_, _, a2, h⟩ := bind_ok.mp h
    obtain rfl := (reads a2).symm
  obtain ⟨_, _, a1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, q⟩ := load64_ok.mp a1
  obtain rfl := q.symm
  obtain ⟨_, _, a2, h⟩ := bind_ok.mp h
  obtain ⟨q, quote⟩ := quote_required a2
  obtain rfl := q.symm
  obtain ⟨_, _, a1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, q⟩ := load64_ok.mp a1
  obtain rfl := q.symm
  exact ⟨same, signed, quote, (token_required h).2⟩

/-! ### What a trade requires of the accounts and charges -/

/-- The share mint, the reserve escrow and the fee escrow of the instruction carry the keys that the curve record at `c`
    stores. -/
def PoolAccounts (s : SvmState) (P : UInt64 → UInt64) (c : UInt64) : Prop :=
  readPubkey s (P 2 + 8) = readPubkey s (c + Crv.shareMint) ∧ readPubkey s (P 5 + 8) = readPubkey s (c + Crv.escrow) ∧
    readPubkey s (P 7 + 8) = readPubkey s (c + Crv.feeEscrow)

/-- The account at `a` is a token account of the mint whose key lies at `mint`, without delegate or close authority, and
    its owner is not the key at `curve`. Who the owner is, is not said beyond that. -/
def PayoutAccount (s : SvmState) (a mint curve : UInt64) : Prop :=
  readPubkey s (a + 88) = readPubkey s mint ∧ s.readU32 (a + 88 + Tok.delegate) = 0 ∧ s.readU32 (a + 88 + Tok.closeAuthority) = 0 ∧
    readPubkey s (a + 88 + Tok.owner) ≠ readPubkey s curve

theorem key_required {a key err : UInt64} {u : Unit} {s t : SvmState} (h : Curve.requireKey a key err s = .ok u t) :
    t = s ∧ readPubkey s (a + 8) = readPubkey s key := by
  unfold Curve.requireKey at h
  obtain ⟨b, x, h1, h2⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := (pubkeyEq_ok_iff ..).mp h1
  obtain ⟨k, rfl⟩ := require_ok.mp h2
  exact ⟨rfl, of_decide_eq_true k⟩

theorem pool_tokens {arr c : UInt64} {u : Unit} {s t : SvmState} (h : curveTokens arr c s = .ok u t) :
    PoolAccounts s (fun i => s.readU64 (arr + 8 * i)) c := by
  unfold curveTokens at h
  obtain ⟨_, _, a1, h1⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := load64_ok.mp a1
  obtain ⟨_, _, k1, h2⟩ := bind_ok.mp h1
  obtain ⟨rfl, e1⟩ := key_required k1
  obtain ⟨_, _, a2, h3⟩ := bind_ok.mp h2
  obtain ⟨rfl, rfl⟩ := load64_ok.mp a2
  obtain ⟨_, _, k2, h4⟩ := bind_ok.mp h3
  obtain ⟨rfl, e2⟩ := key_required k2
  obtain ⟨_, _, a3, k3⟩ := bind_ok.mp h4
  obtain ⟨rfl, rfl⟩ := load64_ok.mp a3
  exact ⟨e1, e2, (key_required k3).2⟩

theorem payout_ok {a mint curve program : UInt64} {u : Unit} {s t : SvmState} (h : userAccount a mint curve program s = .ok u t) :
    PayoutAccount s a mint curve := by
  have differs {p q err : UInt64} {β : Type} {f : Unit → SolanaM β} {y : β} {x z : SvmState}
      (g : (pubkeyEq p q >>= fun b => SolanaM.require (!b) err >>= f) x = .ok y z) : readPubkey x p ≠ readPubkey x q ∧ f () x = .ok y z := by
    obtain ⟨b, x1, g1, g2⟩ := bind_ok.mp g
    obtain ⟨rfl, rfl⟩ := (pubkeyEq_ok_iff ..).mp g1
    obtain ⟨_, x2, g3, g4⟩ := bind_ok.mp g2
    obtain ⟨k, rfl⟩ := require_ok.mp g3
    exact ⟨by simpa using k, g4⟩
  unfold userAccount at h
  obtain ⟨d, x, plain, rest⟩ := bind_ok.mp h
  unfold plainAccount at plain
  obtain ⟨d', x1, token, p1⟩ := bind_ok.mp plain
  obtain ⟨g1, x2, del, p2⟩ := bind_ok.mp p1
  obtain ⟨_, x3, r1, p3⟩ := bind_ok.mp p2
  obtain ⟨g2, x4, close, p4⟩ := bind_ok.mp p3
  obtain ⟨_, x5, r2, p5⟩ := bind_ok.mp p4
  obtain ⟨rfl, rfl⟩ := pure_ok.mp p5
  unfold tokenAccount at token
  obtain ⟨_, y1, q1, t1⟩ := bind_ok.mp token
  obtain rfl := (reads q1).symm
  obtain ⟨_, y2, q2, t2⟩ := bind_ok.mp t1
  obtain rfl := (reads q2).symm
  obtain ⟨b, y3, q3, t3⟩ := bind_ok.mp t2
  obtain ⟨eb, rfl⟩ := (pubkeyEq_ok_iff ..).mp q3
  obtain ⟨_, y4, q4, t4⟩ := bind_ok.mp t3
  obtain ⟨mint_ok, rfl⟩ := require_ok.mp q4
  obtain ⟨_, y5, q5, t5⟩ := bind_ok.mp t4
  obtain rfl := (reads q5).symm
  obtain ⟨_, y6, q6, t6⟩ := bind_ok.mp t5
  obtain rfl := (reads q6).symm
  obtain ⟨rfl, rfl⟩ := pure_ok.mp t6
  obtain ⟨rfl, rfl⟩ := load32_ok.mp del
  obtain ⟨k1, rfl⟩ := require_ok.mp r1
  obtain ⟨rfl, rfl⟩ := load32_ok.mp close
  obtain ⟨k2, rfl⟩ := require_ok.mp r2
  obtain ⟨n1, -⟩ := differs rest
  rw [eb] at mint_ok
  exact ⟨of_decide_eq_true mint_ok, eq_of_beq k1, eq_of_beq k2, n1⟩

/-- The same accounts seen from a state that differs from `s` only below its stack pointer. -/
theorem PoolAccounts.back {k : Nat} {s t : SvmState} {P Q : UInt64 → UInt64} {c : UInt64} (h : PoolAccounts t Q c) (u : Uses k s t)
    (same : Q 2 = P 2 ∧ Q 5 = P 5 ∧ Q 7 = P 7) (n2 : Near s (P 2)) (n5 : Near s (P 5)) (n7 : Near s (P 7)) (nc : Near s c) :
    PoolAccounts s P c := by
  obtain ⟨e2, e5, e7⟩ := same
  obtain ⟨h1, h2, h3⟩ := h
  rw [e2, u.name n2 (by decide), u.name nc (by decide)] at h1
  rw [e5, u.name n5 (by decide), u.name nc (by decide)] at h2
  rw [e7, u.name n7 (by decide), u.name nc (by decide)] at h3
  exact ⟨h1, h2, h3⟩

theorem PayoutAccount.back {k : Nat} {s t : SvmState} {a m c : UInt64} (h : PayoutAccount t a (m + 8) (c + 8)) (u : Uses k s t)
    (na : Near s a) (nm : Near s m) (nc : Near s c) : PayoutAccount s a (m + 8) (c + 8) := by
  have h1 := na.1; have h2 := na.2
  have at' (o : UInt64) (l : o.toNat ≤ 4096) : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  have own : a + 88 + Tok.owner = a + 120 := by rw [UInt64.add_assoc]; rfl
  have del : a + 88 + Tok.delegate = a + 160 := by rw [UInt64.add_assoc]; rfl
  have close : a + 88 + Tok.closeAuthority = a + 217 := by rw [UInt64.add_assoc]; rfl
  have word (o : UInt64) (l : o.toNat ≤ 4096) : t.readU32 (a + o) = s.readU32 (a + o) := by
    have e := at' o l
    exact u.r32 (by omega) (by omega)
  unfold PayoutAccount at h ⊢
  rw [own, del, close] at h ⊢
  rw [u.name na (o := 88) (by decide), u.name na (o := 120) (by decide), u.name nm (o := 8) (by decide), u.name nc (o := 8) (by decide),
    word 160 (by decide), word 217 (by decide)] at h
  exact h

/-- The fee of a sale is at most the rate on the amount rounded up to the next atom, and never above the amount. -/
theorem saleFee_bound (out bps : UInt64) :
    (saleFee out bps).toNat ≤ (out.toNat * bps.toNat + 9999) / 10000 ∧ (saleFee out bps).toNat ≤ out.toNat := by
  unfold saleFee
  split
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · rename_i z
    have pos : 1 ≤ out.toNat := by
      have : out.toNat ≠ 0 := fun h => z (UInt64.toNat_inj.mp h)
      omega
    have less : (out - 1).toNat = out.toNat - 1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr pos)
    have up : (UInt64.ofNat ((out.toNat * bps.toNat + BPS.toNat - 1) / BPS.toNat)).toNat ≤ (out.toNat * bps.toNat + 9999) / 10000 := by
      have e : (out.toNat * bps.toNat + BPS.toNat - 1) / BPS.toNat = (out.toNat * bps.toNat + 9999) / 10000 := by
        have b : BPS.toNat = 10000 := rfl
        rw [b]; congr 1
      rw [e, UInt64.toNat_ofNat']
      exact Nat.mod_le _ _
    unfold min instMinUInt64 minOfLe
    dsimp only
    split
    · rename_i l
      have := UInt64.le_iff_toNat_le.mp l
      omega
    · rename_i l
      have := Nat.lt_of_not_le fun h => l (UInt64.le_iff_toNat_le.mpr h)
      omega

theorem move_runs {K W : UInt64 → Prop} {token source dest curve args : UInt64} {s : SvmState} (room : 528 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (arg : s.stackSp.toNat ≤ args.toNat ∧ args.toNat + 16 ≤ ACC_MEM_LO.toNat) (a1 : Account source) (a2 : Account (s.readU64 args))
    (a3 : Account dest) (a4 : Account curve)
    (k1 : K source) (k2 : K (s.readU64 args)) (k3 : K dest) (k4 : K curve)
    (wa : W source) (wb : W dest) :
    Runs ((payment ⟨token, source, s.readU64 args, dest, curve, s.readU64 (args + 8)⟩).map (Stable K s))
      (fun t => Ran 528 s t ∧ Holds K W s t ∧ Steady K s t)
      (moveExactly token source dest curve args) s := by
  unfold moveExactly
  refine .next fun amount t1 e1 => ?_
  obtain ⟨ea, q⟩ := load64_ok.mp e1
  obtain rfl := q.symm
  subst ea
  refine .next fun _ t2 e2 => ?_
  obtain rfl := (reads e2).symm
  refine next_require fun _ => ?_
  refine .next fun _ t3 e3 => ?_
  obtain rfl := (reads e3).symm
  refine .next fun _ t4 e4 => ?_
  obtain rfl := (reads e4).symm
  dsimp only
  by_cases z : s.readU64 (args + 8) > 0
  · have nz : s.readU64 (args + 8) ≠ 0 := by intro h; rw [h] at z; exact absurd z (by decide)
    rw [ite_eq_left z]
    have h := pay_runs (K := K) (W := W) (token := token) (source := source) (dest := dest) (curve := curve) (args := args) (s := s) room top arg a1 a2 a3 a4 k1 k2 k3 k4 wa wb
    simp only [payment, nz, ↓reduceIte, List.map_cons, List.map_nil]
    rw [← List.append_nil [Stable K s (Asks ⟨token, source, s.readU64 args, dest, curve, s.readU64 (args + 8)⟩)]]
    refine .part h.1 fun x u e => .done fun _ w k => ?_
    have same : w = u := by
      obtain ⟨_, _, c, k⟩ := bind_ok.mp k
      obtain rfl := (reads c).symm
      obtain ⟨_, _, c, k⟩ := bind_ok.mp k
      obtain rfl := (reads c).symm
      obtain ⟨_, _, c, k⟩ := bind_ok.mp k
      obtain rfl := (reads c).symm
      exact (reads k).symm ▸ rfl
    subst same
    exact h.2 x _ e
  · have nz : s.readU64 (args + 8) = 0 := UInt64.le_zero_iff.mp (UInt64.not_lt.mp z)
    rw [ite_eq_right z]
    simp only [payment, nz, ↓reduceIte, List.map_nil]
    refine .done fun _ t k => ?_
    have same : t = s := by
      obtain ⟨_, _, c, k⟩ := bind_ok.mp k
      obtain rfl := (reads c).symm
      obtain ⟨_, _, c, k⟩ := bind_ok.mp k
      obtain rfl := (reads c).symm
      obtain ⟨_, _, c, k⟩ := bind_ok.mp k
      obtain rfl := (reads c).symm
      exact (reads k).symm ▸ rfl
    subst same
    exact ⟨⟨fun _ _ _ => rfl, Nat.le_refl _, Nat.le_add_right _ _⟩, Holds.refl _ _ _, Steady.refl _ _⟩

/-- The seller's part of the pot is one payment out of the fee escrow, and none if it is zero. -/
theorem part_runs {K W : UInt64 → Prop} {arr part : UInt64} {s : SvmState} (inp : Input s arr 9) (room : 544 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (sub : ∀ i : UInt64, i.toNat < 9 → K (s.readU64 (arr + 8 * i)))
    (own : ∀ j ∈ tradeWrites, W (s.readU64 (arr + 8 * j))) :
    Runs ((payment ⟨s.readU64 (arr + 8 * 8), s.readU64 (arr + 8 * 7), s.readU64 (arr + 8 * 4), s.readU64 (arr + 8 * 6), s.readU64 (arr + 8 * 1), part⟩).map (Stable K s))
      (fun t => Ran 544 s t ∧ Holds K W s t ∧ Steady K s t) (payPart arr part) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold payPart
  refine .next fun args s0 al => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (by simp; omega)
  have n : (16 : UInt64).toNat = 16 := rfl
  have args8 : (args + 8).toNat = args.toNat + 8 := plus (by simp; omega)
  have P (i : UInt64) (l : i.toNat < 9) : s0.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := inp.same us.ran i l
  refine next_curve <| .next fun _ t1 e1 => ?_
  obtain rfl := store64_ok.mp e1
  refine .next fun _ t2 e2 => ?_
  obtain rfl := store64_ok.mp e2
  rw [UInt64.add_zero, P 4 (by decide)]
  have hi := inp.low
  have w1 := wrote64 s0 (p := args) (v := s.readU64 (arr + 8 * 4)) (by omega)
  have w2 := wrote64 (s0.writeU64 args (s.readU64 (arr + 8 * 4))) (p := args + 8) (v := part) (by omega)
  have m0 : ((s0.writeU64 args (s.readU64 (arr + 8 * 4))).writeU64 (args + 8) part).readU64 args = s.readU64 (arr + 8 * 4) :=
    (w2.r64 (by omega) (by omega)).trans (SvmState.readU64_writeU64_same ..)
  have m8 : ((s0.writeU64 args (s.readU64 (arr + 8 * 4))).writeU64 (args + 8) part).readU64 (args + 8) = part :=
    SvmState.readU64_writeU64_same ..
  have spv : ((s0.writeU64 args (s.readU64 (arr + 8 * 4))).writeU64 (args + 8) part).stackSp = args := w2.sp.trans (w1.sp.trans sp)
  have handled : settingOf ((s0.writeU64 args (s.readU64 (arr + 8 * 4))).writeU64 (args + 8) part) = settingOf s := (setting_ok al :)
  have stack : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
      ((s0.writeU64 args (s.readU64 (arr + 8 * 4))).writeU64 (args + 8) part).mem x = s.mem x := fun x l =>
    (w2.mem x (by omega)).trans ((w1.mem x (by omega)).trans (us.mem x l))
  generalize (s0.writeU64 args (s.readU64 (arr + 8 * 4))).writeU64 (args + 8) part = v at m0 m8 spv handled stack ⊢
  have high : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → v.mem x = s.mem x := fun x l => stack x (by omega)
  have rv : Ran 16 s v := ⟨fun x l _ => stack x l, by rw [spv]; omega, by rw [spv]; omega⟩
  refine next_curve <| next_curve <| next_curve <| next_curve ?_
  rw [inp.same rv 8 (by decide), inp.same rv 7 (by decide), inp.same rv 6 (by decide), inp.same rv 1 (by decide)]
  have h := move_runs (K := K) (W := W) (token := s.readU64 (arr + 8 * 8)) (source := s.readU64 (arr + 8 * 7)) (dest := s.readU64 (arr + 8 * 6))
    (curve := s.readU64 (arr + 8 * 1)) (args := args) (s := v) (by rw [spv]; omega) (by rw [spv]; omega) (by rw [spv]; omega)
    (inp.acc 7 (by decide)) (m0.symm ▸ inp.acc 4 (by decide)) (inp.acc 6 (by decide)) (inp.acc 1 (by decide))
    (sub 7 (by decide)) (m0.symm ▸ sub 4 (by decide)) (sub 6 (by decide)) (sub 1 (by decide)) (own 7 (by decide)) (own 6 (by decide))
  rw [m0, m8] at h
  refine ⟨Makes.back h.1 (steady_low handled high), fun a t ev => ?_⟩
  obtain ⟨ran, holds, steady⟩ := h.2 a t ev
  exact ⟨rv.trans ran, (holds_low handled high).trans holds, (steady_low handled high).trans steady⟩

/-- `sell_pays` below, with the premise about the accounts as `Fenced`. -/
theorem sell_within {arr data program : UInt64} {s : SvmState} (inp : Input s arr 9) (d : Near s data) (room : 4096 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) :
    let P := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let c := P 1 + 88
    let shares := s.readU64 (data + 1)
    let out := saleOut (s.readU8 (c + Crv.kind)) shares (s.readU64 (P 2 + 88 + Mint.supply)) (s.readU64 (c + Crv.reserve))
      (s.readU64 (c + Crv.virtualQuote)) (s.readU64 (c + Crv.virtualShares))
    let fee := saleFee out (s.readU64 (c + Crv.feeBps))
    let supply := s.readU64 (P 2 + 88 + Mint.supply)
    let part := if CurveRecord.Fair s (P 1) then 0 else
      CurveRecord.partAmount (CurveRecord.potAfter s (P 1) fee) shares supply (issuedOf s (P 1))
    Runs ((sale P shares (out - fee) fee part).map (Stable (Slots s arr 9) s))
      (fun t => s.readU8 (P 0 + 1) ≠ 0 ∧ IsQuoteMint s (P 4) ∧ IsTokenProgram s (P 8) ∧
        ((out - fee).toNat + part.toNat = 0 → s.readU8 (data + 17) = ACCEPT_ZERO) ∧
        (s.readU64 (data + 9)).toNat ≤ (out - fee).toNat + part.toNat ∧ out ≤ s.readU64 (c + Crv.reserve) ∧
        s.readU8 (c + Crv.phase) = phaseOpen ∧ PoolAccounts s P c ∧ PayoutAccount s (P 6) (P 4 + 8) (P 1 + 8) ∧
        fee.toNat ≤ (out.toNat * (s.readU64 (c + Crv.feeBps)).toNat + 9999) / 10000 ∧ (out - fee).toNat + fee.toNat = out.toNat ∧
        (Unwritten (Slots s arr 9) (At s arr tradeWrites) s (P 1) →
          (t.readU64 (c + Crv.reserve)).toNat + out.toNat = (s.readU64 (c + Crv.reserve)).toNat ∧
          (Remainder s (P 1) → supply.toNat ≤ (issuedOf s (P 1)).toNat → CurveRecord.SaleBooks s t (P 1) shares supply fee part)))
      (sell arr data program) s := by
  intro P c shares out fee supply part
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold sell
  refine .next fun _ t0 e0 => ?_
  obtain ⟨q0, signed, quoted, tokened⟩ := signed_trade e0
  obtain rfl := q0.symm
  refine .next fun flags t1 e1 => ?_
  obtain ⟨eflags, q⟩ := load8_ok.mp e1
  obtain rfl := q.symm
  refine .next fun _ t2 e2 => ?_
  obtain rfl := (reads e2).symm
  refine next_curve <| .next fun cv t3 e3 => ?_
  obtain ⟨rfl, us, -⟩ := curve_ok e3 (by omega)
  have acct (i : UInt64) (l : i.toNat < 9) : t3.readU64 (arr + 8 * i) = P i := inp.same us.ran i l
  have nc : Near s c := (near (inp.acc 1 (by decide)) top).2
  have nm : Near s (P 2 + 88) := (near (inp.acc 2 (by decide)) top).2
  have word (o : UInt64) (l : o.toNat ≤ 4096) : t3.readU64 (s.readU64 (arr + 8 * 1) + 88 + o) = s.readU64 (c + o) := us.word nc l
  refine .next fun ph t4 e4 => ?_
  obtain ⟨eph, q⟩ := load8_ok.mp e4
  obtain rfl := q.symm
  refine .next fun _ t5 e5 => ?_
  obtain ⟨isOpen, q⟩ := require_ok.mp e5
  obtain rfl := q.symm
  have opened : s.readU8 (c + Crv.phase) = phaseOpen := by
    rw [← us.byte nc (show Crv.phase.toNat ≤ 4096 by decide), ← show ph = t3.readU8 (c + Crv.phase) from eph]; exact eq_of_beq isOpen
  refine .next fun _ t6 e6 => ?_
  obtain rfl := (reads e6).symm
  have nk (i : UInt64) (l : i.toNat < 9) : Near s (P i) := (near (inp.acc i l) top).1
  have pool : PoolAccounts s P c := (pool_tokens e6).back us ⟨acct 2 (by decide), acct 5 (by decide), acct 7 (by decide)⟩
    (nk 2 (by decide)) (nk 5 (by decide)) (nk 7 (by decide)) nc
  refine .next fun sh t7 e7 => ?_
  obtain ⟨rfl, q⟩ := load64_ok.mp e7
  obtain rfl := q.symm
  refine next_curve <| .next fun sup t8 e8 => ?_
  obtain ⟨rfl, q⟩ := load64_ok.mp e8
  obtain rfl := q.symm
  have esh : t3.readU64 (data + 1) = shares := us.word d (by decide)
  have esup : t3.readU64 (AccountView.dataPtr (t3.readU64 (arr + 8 * 2)) + Mint.supply) = s.readU64 (P 2 + 88 + Mint.supply) := by
    rw [acct 2 (by decide)]; exact us.word nm (by decide)
  rw [esh, esup]
  refine next_require fun some => ?_
  have within : shares.toNat ≤ (s.readU64 (P 2 + 88 + Mint.supply)).toNat := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at some
    exact UInt64.le_iff_toNat_le.mp some.2
  refine next_curve <| .next fun _ t10 e10 => ?_
  obtain rfl := (reads e10).symm
  refine .next fun quote t11 e11 => ?_
  have q11 : quote = t3.readU64 (arr + 8 * 4) + 8 ∧ t11 = t3 := by
    unfold keyAt at e11
    obtain ⟨_, _, h1, h2⟩ := bind_ok.mp e11
    obtain ⟨rfl, rfl⟩ := load64_ok.mp h1
    exact pure_ok.mp h2
  obtain ⟨rfl, q⟩ := q11
  obtain rfl := q.symm
  refine next_curve <| .next fun _ t12 e12 => ?_
  obtain rfl := (reads e12).symm
  have payout : PayoutAccount s (P 6) (P 4 + 8) (P 1 + 8) := by
    have h : PayoutAccount t3 (t3.readU64 (arr + 8 * 6)) (t3.readU64 (arr + 8 * 4) + 8) (P 1 + 8) := payout_ok e12
    rw [acct 6 (by decide), acct 4 (by decide)] at h
    exact h.back us (nk 6 (by decide)) (nk 4 (by decide)) (nk 1 (by decide))
  refine .next fun res t13 e13 => ?_
  obtain ⟨rfl, q⟩ := load64_ok.mp e13
  obtain rfl := q.symm
  rw [word Crv.reserve (by decide)]
  refine .next fun o t14 e14 => ?_
  have ho : o = out ∧ t14 = t3 := by
    obtain ⟨h1, h2⟩ := out_ok e14
    refine ⟨h1.trans ?_, h2⟩
    show saleOut _ _ _ _ _ _ = saleOut _ _ _ _ _ _
    rw [us.byte nc (show Crv.kind.toNat ≤ 4096 by decide), word Crv.reserve (by decide), word Crv.virtualQuote (by decide),
      word Crv.virtualShares (by decide)]
  obtain ⟨eoho, q⟩ := ho
  obtain rfl := q.symm
  subst eoho
  rw [fee_bind]
  refine .next fun f t15 e15 => ?_
  have hf : f = fee ∧ t15 = t3 := by
    show f = saleFee _ _ ∧ _
    unfold saleFee
    unfold feeStep at e15
    split at e15
    · rename_i z
      obtain ⟨rfl, rfl⟩ := pure_ok.mp e15
      rw [ite_eq_left (eq_of_beq z)]; exact ⟨rfl, rfl⟩
    · rename_i z
      obtain ⟨_, _, h1, e15⟩ := bind_ok.mp e15
      obtain ⟨rfl, rfl⟩ := load64_ok.mp h1
      obtain ⟨q, _, h2, h3⟩ := bind_ok.mp e15
      rw [mulDiv64Ceil_eval] at h2
      split at h2 <;> cases h2
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h3
      rw [word Crv.feeBps (by decide), ite_eq_right (show out ≠ 0 from fun h => z (by rw [h]; rfl))]
      exact ⟨rfl, rfl⟩
  obtain ⟨eohf, q⟩ := hf
  obtain rfl := q.symm
  subst eohf
  have a1 : Account (P 1) := inp.acc 1 (by decide)
  have k1 : Slots s arr 9 (P 1) := ⟨1, by decide, rfl⟩
  have e0 : SameBooks s t3 (P 1) := books_used nc us
  refine .next fun lo9 t16 e16 => ?_
  obtain ⟨elo, q⟩ := load64_ok.mp e16
  obtain rfl := q.symm
  rw [us.word d (o := 9) (by decide)] at elo
  subst elo
  refine .next fun _ b1 h1 => .next fun pt b2 h2 => ?_
  obtain ⟨pw, w1⟩ := CurveRecord.fee_words a1 h1
  obtain ⟨fair2, other2⟩ := CurveRecord.part_taken h2
  have kind1 : CurveRecord.Fair b1 (P 1) ↔ CurveRecord.Fair s (P 1) := by
    have big := a1.2
    have e := CurveRecord.field_at a1 (o := Crv.kind) (by decide)
    have n : Crv.kind.toNat = 14 := rfl
    unfold CurveRecord.Fair
    have same : b1.readU8 (P 1 + 88 + Crv.kind) = t3.readU8 (P 1 + 88 + Crv.kind) := w1.mem _ (by omega)
    rw [same, (e0 Crv.kind (by decide) (by decide)).2]
  have w2 : Wrote ((P 1).toNat + 88 + 608) 32 b1 b2 := by
    by_cases f : CurveRecord.Fair b1 (P 1)
    · rw [(fair2 f).2]; exact ⟨fun _ _ => rfl, rfl, rfl⟩
    · rw [(other2 f).2.1]; exact CurveRecord.in_record a1 _ (by decide) (by decide) (by decide)
  have w := w1.also w2
  have hp : pt = part := by
    show pt = if CurveRecord.Fair s (P 1) then 0 else _
    by_cases f : CurveRecord.Fair b1 (P 1)
    · rw [ite_eq_left (kind1.mp f)]; exact (fair2 f).1
    rw [ite_eq_right (fun h => f (kind1.mpr h)), (other2 f).1, pw, (CurveRecord.outside_same a1 w1).2.2.2, e0.issued]
    unfold CurveRecord.potAfter
    rw [(e0 Crv.pot (by decide) (by decide)).1, (e0 Crv.carry (by decide) (by decide)).1]
  subst hp
  refine .next fun total b3 h3 => ?_
  have h3' : total.toNat = (out - fee).toNat + part.toNat ∧ b3 = b2 := by
    steps [Curve.add] at h3
    obtain ⟨g, rfl, rfl⟩ := h3
    exact ⟨CurveRecord.sum_ok g, rfl⟩
  obtain ⟨et, q⟩ := h3'
  obtain rfl := q.symm
  refine next_require fun nonzero => ?_
  have zero : (out - fee).toNat + part.toNat = 0 → s.readU8 (data + 17) = ACCEPT_ZERO := fun z => by
    rw [← eflags]
    have : total = 0 := UInt64.toNat_inj.mp (by rw [et, z]; rfl)
    rw [this] at nonzero
    simpa using nonzero
  refine next_require fun least => ?_
  have least : (s.readU64 (data + 9)).toNat ≤ (out - fee).toNat + part.toNat := by
    rw [← et]; exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true least)
  refine next_require fun enough => ?_
  refine next_curve <| .next fun _ t19 e19 => ?_
  obtain rfl := (reads e19).symm
  refine next_require fun _ => ?_
  have charged := saleFee_bound out (s.readU64 (c + Crv.feeBps))
  have split : (out - fee).toNat + fee.toNat = out.toNat := by
    have below : fee.toNat ≤ out.toNat := charged.2
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr below)]; omega
  have g2 : out ≤ s.readU64 (c + Crv.reserve) := of_decide_eq_true enough
  have low1 : ACC_MEM_LO.toNat ≤ (P 1).toNat := a1.1
  have r2 := us.ran.wrote w (by omega)
  have set2 : settingOf b2 = settingOf t3 := (setting_ok h2).trans (setting_ok h1)
  have before : Steady (Slots s arr 9) s b2 := (steady_uses us (setting_ok e3) top).trans (steady_wrote k1 a1 set2 w (by omega) (by omega))
  have rr := r2.room; have rl := r2.low
  have h := settle_sale (K := Slots s arr 9) (W := At s arr tradeWrites) (shares := shares) (net := out - fee) (fee := fee) (inp.keep r2)
    (by omega) (by omega) (fun i l => ⟨i, l, inp.same r2 i l⟩) (fun j m => ⟨j, m, inp.same r2 j (trade_small j m)⟩)
  have same : settled (fun i => b2.readU64 (arr + 8 * i)) shares (out - fee) fee = settled P shares (out - fee) fee := by
    simp only [settled]
    rw [inp.same r2 0 (by decide), inp.same r2 1 (by decide), inp.same r2 2 (by decide), inp.same r2 3 (by decide), inp.same r2 4 (by decide),
      inp.same r2 5 (by decide), inp.same r2 6 (by decide), inp.same r2 7 (by decide), inp.same r2 8 (by decide)]
  rw [same] at h
  unfold sale
  rw [List.map_append]
  refine .part (Makes.back h.1 before) fun x v e => ?_
  obtain ⟨rv, holds1, steady1⟩ := h.2 x v e
  have r3 := r2.trans rv
  have rr3 := r3.room; have rl3 := r3.low
  have g := part_runs (K := Slots s arr 9) (W := At s arr tradeWrites) (part := part) (inp.keep r3) (by omega) (by omega)
    (fun i l => ⟨i, l, inp.same r3 i l⟩) (fun j m => ⟨j, m, inp.same r3 j (trade_small j m)⟩)
  rw [inp.same r3 1 (by decide), inp.same r3 4 (by decide), inp.same r3 6 (by decide), inp.same r3 7 (by decide), inp.same r3 8 (by decide)] at g
  rw [← List.append_nil (List.map _ (payment _))]
  refine .part (Makes.back g.1 (before.trans steady1)) fun x' y e' => .done fun _ t k => ?_
  obtain ⟨-, holds2, -⟩ := g.2 x' y e'
  refine ⟨signed, quoted, tokened, zero, least, g2, opened, pool, payout, charged.1, split, fun sh => ?_⟩
  have fenced := before.fenced sh.fence
  have moved : Unwritten (Slots s arr 9) (At s arr tradeWrites) b2 (P 1) := sh.moved fenced.1 fun z m => fenced.2 z m (sh.accounts z m)
  have e2 : SameBooks b2 y (P 1) := books_stay a1 ((holds1.trans holds2) (P 1) moved).1
  obtain ⟨_, z, k3, k4⟩ := bind_ok.mp k
  have res : y.readU64 (c + Crv.reserve) = s.readU64 (c + Crv.reserve) :=
    e2.reserve.trans ((CurveRecord.outside_same a1 w).2.2.1.trans e0.reserve)
  refine ⟨?_, fun rem le => CurveRecord.sale_books a1 e0 h1 h2 e2 k3 k4 rem (Nat.le_trans within le)⟩
  have left := CurveRecord.sale_reserve a1 k3 k4 (by
      show out.toNat ≤ (y.readU64 (c + Crv.reserve)).toNat
      rw [res]; exact UInt64.le_iff_toNat_le.mp g2) (fun e => by
      show saleOut _ _ _ _ _ _ = y.readU64 (c + Crv.reserve)
      unfold saleOut
      rw [res, ite_eq_left e])
  change (t.readU64 (c + Crv.reserve)).toNat + out.toNat = (y.readU64 (c + Crv.reserve)).toNat at left
  rw [left, res]

/-! ### Reopen -/

/-- The clock the runtime hands out: the time is the word at offset 32. -/
theorem time_ok {now : UInt64} {s t : SvmState} (h : currentTime s = .ok now t) (room : 40 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : now = s.unixTimestamp ∧ Uses 40 s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  steps [currentTime, readClock] at h
  obtain ⟨b, s0, al, x, ⟨rc, u, call, z, ex⟩, hn, ht⟩ := h
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : (40 : UInt64).toNat = 40 := rfl
  have w : b.toNat + 40 < 2 ^ 64 := by have := s.stackSp.toNat_lt; omega
  have w' := clock_wrote call w
  rw [hn, ht, ex]
  refine ⟨?_, us.wrote w' (by omega)⟩
  have b32 : (b + 32).toNat = b.toNat + 32 := plus (by simp; omega)
  have time : s0.unixTimestamp = s.unixTimestamp := alloc_clock al
  change sysGetClock b s0 = .ok rc u at call
  unfold sysGetClock at call
  split at call
  · cases call; simp at z
  · split at call
    · cases call
    · cases call
      exact (SvmState.readU64_writeU64_same ..).trans time

/-- **Reopening moves no money.** `reopen` calls nobody. It succeeds only for a frozen curve whose waiting time has
    passed by the runtime's clock, opens it, and changes no byte of any account beyond the phase, the mark that it was
    reopened and the time of the freeze: every byte of the record from 240 on, the price account that it names among
    them, stays. -/
theorem reopen_runs {arr program : UInt64} {s : SvmState} (inp : Input s arr 1) (room : 512 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) :
    let c := s.readU64 (arr + 8 * 0) + 88
    Runs [] (fun t => s.readU8 (c + Crv.phase) = phaseFrozen ∧
        (s.readU64 (c + Crv.frozenAt) ^^^ signBit) ≤ (s.unixTimestamp ^^^ signBit) ∧
        REOPEN_DELAY_SECONDS ≤ (s.unixTimestamp ^^^ signBit) - (s.readU64 (c + Crv.frozenAt) ^^^ signBit) ∧
        t.readU8 (c + Crv.phase) = phaseOpen ∧ t.readU64 (c + Crv.reserve) = s.readU64 (c + Crv.reserve) ∧
        ∀ o : UInt64, 240 ≤ o.toNat → o.toNat < 688 → t.readU8 (c + o) = s.readU8 (c + o))
      (reopen arr program) s := by
  intro c
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have nc : Near s c := (near (inp.acc 0 (by decide)) top).2
  have small : c.toNat < 2 ^ 63 := nc.2
  unfold reopen
  refine next_curve <| .next fun _ t1 e1 => ?_
  obtain rfl := (reads e1).symm
  refine .next fun cv t2 e2 => ?_
  obtain ⟨rfl, us, clock⟩ := curve_ok e2 (by omega)
  have eph : t2.readU8 (c + Crv.phase) = s.readU8 (c + Crv.phase) := us.byte nc (by decide)
  have eat : t2.readU64 (c + Crv.frozenAt) = s.readU64 (c + Crv.frozenAt) := us.word nc (by decide)
  refine .next fun ph t3 e3 => ?_
  obtain ⟨rfl, q⟩ := load8_ok.mp e3
  obtain rfl := q.symm
  refine next_require fun frozen => ?_
  have r1 := us.room; have l1 := us.low
  refine .next fun now t4 e4 => ?_
  obtain ⟨rfl, us'⟩ := time_ok e4 (by omega) (by omega)
  have both := us.trans us'
  have eat' : t4.readU64 (c + Crv.frozenAt) = s.readU64 (c + Crv.frozenAt) := both.word nc (by decide)
  refine .next fun at' t5 e5 => ?_
  obtain ⟨rfl, q⟩ := load64_ok.mp e5
  obtain rfl := q.symm
  refine .next fun _ t6 e6 => ?_
  have h6 : t6 = t4 ∧ (t4.readU64 (s.readU64 (arr + 8 * 0) + 88 + Crv.frozenAt) ^^^ signBit) ≤ (t2.unixTimestamp ^^^ signBit) ∧
      REOPEN_DELAY_SECONDS ≤ (t2.unixTimestamp ^^^ signBit) - (t4.readU64 (s.readU64 (arr + 8 * 0) + 88 + Crv.frozenAt) ^^^ signBit) := by
    unfold requireElapsed at e6
    obtain ⟨k, rfl⟩ := require_ok.mp e6
    rw [Bool.and_eq_true] at k
    exact ⟨rfl, of_decide_eq_true k.1, of_decide_eq_true k.2⟩
  obtain ⟨rfl, ordered, waited⟩ := h6
  rw [clock, eat'] at waited ordered
  refine .next fun _ t7 e7 => .next fun _ t8 e8 => .done fun _ t9 e9 => ?_
  obtain rfl := store8_ok.mp e7
  obtain rfl := store8_ok.mp e8
  obtain rfl := store64_ok.mp e9
  have was : s.readU8 (c + Crv.phase) = phaseFrozen := by rw [← eph]; exact eq_of_beq frozen
  have same (v : SvmState) (e : v.readU64 (c + Crv.reserve) = s.readU64 (c + Crv.reserve)) :
      (((v.writeU8 (c + Crv.phase) phaseOpen).writeU8 (c + Crv.reopened) 1).writeU64 (c + Crv.frozenAt) 0).readU64 (c + Crv.reserve)
        = s.readU64 (c + Crv.reserve) := by
    have a0 := inp.acc 0 (by decide)
    exact (CurveRecord.other_word a0 (by decide) (by decide) (by decide)).trans ((CurveRecord.byte_word a0 (by decide) (by decide) (by decide)).trans
      ((CurveRecord.byte_word a0 (by decide) (by decide) (by decide)).trans e))
  refine ⟨was, ordered, waited, ?_, same _ (both.word nc (by decide)), fun o low high => ?_⟩
  case refine_2 =>
    have co : (c + o).toNat = c.toNat + o.toNat := plus (by omega)
    have p8 : Crv.phase.toNat = 8 := rfl
    have p10 : Crv.reopened.toNat = 10 := rfl
    have p232 : Crv.frozenAt.toNat = 232 := rfl
    have c8' : (c + Crv.phase).toNat = c.toNat + 8 := by rw [plus (by omega), p8]
    have c10' : (c + Crv.reopened).toNat = c.toNat + 10 := by rw [plus (by omega), p10]
    have c232' : (c + Crv.frozenAt).toNat = c.toNat + 232 := by rw [plus (by omega), p232]
    refine ((wrote64 _ (by rw [c232']; omega)).mem _ (by rw [co, c232']; omega)).trans
      (((wrote8 _).mem _ (by rw [co, c10']; omega)).trans (((wrote8 _).mem _ (by rw [co, c8']; omega)).trans ?_))
    exact both.byte nc (by omega)
  have at' (o : UInt64) (l : o.toNat ≤ 240) : (c + o).toNat = c.toNat + o.toNat := plus (by omega)
  have c8 : (c + Crv.phase).toNat = c.toNat + 8 := at' 8 (by decide)
  have c10 : (c + Crv.reopened).toNat = c.toNat + 10 := at' 10 (by decide)
  have c232 : (c + Crv.frozenAt).toNat = c.toNat + 232 := at' 232 (by decide)
  have w : c.toNat + 240 < 2 ^ 64 := by omega
  refine ((wrote64 _ (by rw [c232]; omega)).mem _ (by rw [c8, c232]; omega)).trans (((wrote8 _).mem _ (by rw [c8, c10]; omega)).trans ?_)
  simp [SvmState.writeU8, c]

/-- The record of a purchase before its fee is shared: the reserve grows by exactly `net`, and no counter changes. -/
theorem bought_reserve {x net minted : UInt64} {u : Unit} {s t : SvmState} (a : Account x) (room : 40 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (h : buyRecord (x + 88) net minted s = .ok u t) :
    t.readU64 (x + 88 + Crv.reserve) = s.readU64 (x + 88 + Crv.reserve) + net ∧ SameCounters s t x := by
  steps [buyRecord] at h
  have near' : Near s (x + 88) := (near a top).2
  have far (o p : UInt64) (l : o.toNat ≤ 640) (k : p.toNat ≤ 640) (d : o.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ o.toNat) (v : UInt64) (y : SvmState) :
      (y.writeU64 (x + 88 + o) v).readU64 (x + 88 + p) = y.readU64 (x + 88 + p) := CurveRecord.other_word a l k d
  split at h
  · obtain ⟨_, v, e1, h⟩ := bind_ok.mp h
    obtain rfl := store8_ok.mp e1
    obtain ⟨now, w, e2, e3⟩ := bind_ok.mp h
    obtain ⟨-, us⟩ := time_ok e2 (by exact room) (by exact top)
    obtain rfl := store64_ok.mp e3
    have back (o : UInt64) (l : o.toNat ≤ 4096) := us.word (by exact near') l
    have back8 (o : UInt64) (l : o.toNat ≤ 4096) := us.byte (by exact near') l
    refine ⟨?_, ?_⟩
    · simp (discharger := decide) only [CurveRecord.other_word a, back, CurveRecord.byte_word a, SvmState.readU64_writeU64_same]
    · constructor <;> simp (discharger := decide) only [CurveRecord.other_word a, back, back8, CurveRecord.byte_word a, CurveRecord.word_byte a, CurveRecord.byte_byte a]
  · obtain ⟨-, rfl⟩ := pure_ok.mp h
    refine ⟨?_, ?_⟩
    · simp (discharger := decide) only [CurveRecord.other_word a, SvmState.readU64_writeU64_same]
    · constructor <;> simp (discharger := decide) only [CurveRecord.other_word a, CurveRecord.word_byte a]

/-! ### A transfer signed by a signer of the instruction -/

/-- What the library's transfer does once the four accounts are noted, written out because it is private there. -/
def transferBody (tokProg : AccountView) (accs4Ptr : Ptr) (amount : UInt64) (decimals : UInt8) (signersPtr : Ptr) : SolanaM Unit := do
  let source    ← loadU64 accs4Ptr 0
  let mint      ← loadU64 accs4Ptr 8
  let dest      ← loadU64 accs4Ptr 16
  let authority ← loadU64 accs4Ptr 24
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 104
  let data  := buf + 328
  storeU8  data 0 12
  storeU64 data 1 amount
  storeU8  data 9 decimals
  writeMeta metas        source    1 0
  writeMeta (metas + 16) mint      0 0
  writeMeta (metas + 32) dest      1 0
  writeMeta (metas + 48) authority 0 1
  writeAccountInfo infos         source
  writeAccountInfo (infos + 56)  mint
  writeAccountInfo (infos + 112) dest
  writeAccountInfo (infos + 168) authority
  writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10
  let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
  let rc ← sysInvokeSignedC buf infos 4 signersPtr signersLen
  SolanaM.require (rc == 0) rc

/-- The four entries that the library's transfer notes first. -/
theorem quad_entries {b p1 p2 p3 p4 : UInt64} {v1 v2 v3 v4 : Unit} {s0 s1 s2 s3 s4 : SvmState} (w : b.toNat + 344 < 2 ^ 64)
    (m1 : writeMeta (b + 40) p1 1 0 s0 = .ok v1 s1) (m2 : writeMeta (b + 56) p2 0 0 s1 = .ok v2 s2)
    (m3 : writeMeta (b + 72) p3 1 0 s2 = .ok v3 s3) (m4 : writeMeta (b + 88) p4 0 1 s3 = .ok v4 s4) :
    (Entry s4 (b + 40) (p1 + 8) 1 0 ∧ Entry s4 (b + 56) (p2 + 8) 0 0 ∧ Entry s4 (b + 72) (p3 + 8) 1 0 ∧ Entry s4 (b + 88) (p4 + 8) 0 1) ∧
      Touched (fun x => b.toNat + 40 ≤ x ∧ x < b.toNat + 104) s0 s4 := by
  have ad (o : UInt64) (l : o.toNat ≤ 343) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have e40 : (b + 40).toNat = b.toNat + 40 := ad 40 (by decide)
  have e56 : (b + 56).toNat = b.toNat + 56 := ad 56 (by decide)
  have e72 : (b + 72).toNat = b.toNat + 72 := ad 72 (by decide)
  have e88 : (b + 88).toNat = b.toNat + 88 := ad 88 (by decide)
  obtain ⟨g1, x1⟩ := entry_ok m1 (by omega)
  obtain ⟨g2, x2⟩ := entry_ok m2 (by omega)
  obtain ⟨g3, x3⟩ := entry_ok m3 (by omega)
  obtain ⟨g4, x4⟩ := entry_ok m4 (by omega)
  have x1 := x1.touched; have x2 := x2.touched; have x3 := x3.touched; have x4 := x4.touched
  rw [e40] at x1; rw [e56] at x2; rw [e72] at x3; rw [e88] at x4
  have c3 : Touched (fun x => b.toNat + 72 ≤ x ∧ x < b.toNat + 104) s2 s4 := widen (x3.trans x4) fun x h => by omega
  have c2 : Touched (fun x => b.toNat + 56 ≤ x ∧ x < b.toNat + 104) s1 s4 := widen (x2.trans c3) fun x h => by omega
  have all : Touched (fun x => b.toNat + 40 ≤ x ∧ x < b.toNat + 104) s0 s4 := widen (x1.trans c2) fun x h => by omega
  exact ⟨⟨g1.keep c2 (by omega) (fun x h => by omega), g2.keep c3 (by omega) (fun x h => by omega),
    g3.keep x4 (by omega) (fun x h => by omega), g4⟩, all⟩

/-- The four accounts that the library's transfer notes next. -/
theorem quad_infos {b p1 p2 p3 p4 : UInt64} {v1 v2 v3 v4 : Unit} {s0 s1 s2 s3 s4 : SvmState} (w : b.toNat + 344 < 2 ^ 64)
    (i1 : writeAccountInfo (b + 104) p1 s0 = .ok v1 s1) (i2 : writeAccountInfo (b + 160) p2 s1 = .ok v2 s2)
    (i3 : writeAccountInfo (b + 216) p3 s2 = .ok v3 s3) (i4 : writeAccountInfo (b + 272) p4 s3 = .ok v4 s4) :
    (s4.readU64 (b + 104 + 8) = p1 + 72 ∧ s4.readU64 (b + 160 + 8) = p2 + 72 ∧ s4.readU64 (b + 216 + 8) = p3 + 72 ∧ s4.readU64 (b + 272 + 8) = p4 + 72) ∧
      Touched (fun x => b.toNat + 104 ≤ x ∧ x < b.toNat + 328) s0 s4 := by
  have ad (o : UInt64) (l : o.toNat ≤ 343) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have e104 : (b + 104).toNat = b.toNat + 104 := ad 104 (by decide)
  have e160 : (b + 160).toNat = b.toNat + 160 := ad 160 (by decide)
  have e216 : (b + 216).toNat = b.toNat + 216 := ad 216 (by decide)
  have e272 : (b + 272).toNat = b.toNat + 272 := ad 272 (by decide)
  have d1 : (b + 104 + 8).toNat = b.toNat + 112 := by
    rw [UInt64.add_assoc, show (104 : UInt64) + 8 = 112 from rfl]; exact ad 112 (by decide)
  have d2 : (b + 160 + 8).toNat = b.toNat + 168 := by
    rw [UInt64.add_assoc, show (160 : UInt64) + 8 = 168 from rfl]; exact ad 168 (by decide)
  have d3 : (b + 216 + 8).toNat = b.toNat + 224 := by
    rw [UInt64.add_assoc, show (216 : UInt64) + 8 = 224 from rfl]; exact ad 224 (by decide)
  obtain ⟨f1, y1⟩ := info_ok i1 (by omega)
  obtain ⟨f2, y2⟩ := info_ok i2 (by omega)
  obtain ⟨f3, y3⟩ := info_ok i3 (by omega)
  obtain ⟨f4, y4⟩ := info_ok i4 (by omega)
  have y1 := y1.touched; have y2 := y2.touched; have y3 := y3.touched; have y4 := y4.touched
  rw [e104] at y1; rw [e160] at y2; rw [e216] at y3; rw [e272] at y4
  have c3 : Touched (fun x => b.toNat + 216 ≤ x ∧ x < b.toNat + 328) s2 s4 := widen (y3.trans y4) fun x h => by omega
  have c2 : Touched (fun x => b.toNat + 160 ≤ x ∧ x < b.toNat + 328) s1 s4 := widen (y2.trans c3) fun x h => by omega
  have all : Touched (fun x => b.toNat + 104 ≤ x ∧ x < b.toNat + 328) s0 s4 := widen (y1.trans c2) fun x h => by omega
  exact ⟨⟨c2.word f1 (by omega) (fun x h => by omega), c3.word f2 (by omega) (fun x h => by omega),
    y4.word f3 (by omega) (fun x h => by omega), f4⟩, all⟩

/-- The four accounts of a transfer, noted as the library's transfer does it: all entries first, then all accounts. -/
theorem quad_laid {b : UInt64} {c : Transfer} {v1 v2 v3 v4 v5 v6 v7 v8 : Unit} {s0 s1 s2 s3 s4 s5 s6 s7 s8 : SvmState} (w : b.toNat + 344 < 2 ^ 64)
    (m1 : writeMeta (b + 40) c.source 1 0 s0 = .ok v1 s1) (m2 : writeMeta (b + 40 + 16) c.mint 0 0 s1 = .ok v2 s2)
    (m3 : writeMeta (b + 40 + 32) c.dest 1 0 s2 = .ok v3 s3) (m4 : writeMeta (b + 40 + 48) c.signer 0 1 s3 = .ok v4 s4)
    (i1 : writeAccountInfo (b + 104) c.source s4 = .ok v5 s5) (i2 : writeAccountInfo (b + 104 + 56) c.mint s5 = .ok v6 s6)
    (i3 : writeAccountInfo (b + 104 + 112) c.dest s6 = .ok v7 s7) (i4 : writeAccountInfo (b + 104 + 168) c.signer s7 = .ok v8 s8) :
    Laid s8 b c ∧ Touched (fun x => b.toNat + 40 ≤ x ∧ x < b.toNat + 328) s0 s8 := by
  have q16 : b + 40 + 16 = b + 56 := by rw [UInt64.add_assoc, show (40 : UInt64) + 16 = 56 from rfl]
  have q32 : b + 40 + 32 = b + 72 := by rw [UInt64.add_assoc, show (40 : UInt64) + 32 = 72 from rfl]
  have q48 : b + 40 + 48 = b + 88 := by rw [UInt64.add_assoc, show (40 : UInt64) + 48 = 88 from rfl]
  have r56 : b + 104 + 56 = b + 160 := by rw [UInt64.add_assoc, show (104 : UInt64) + 56 = 160 from rfl]
  have r112 : b + 104 + 112 = b + 216 := by rw [UInt64.add_assoc, show (104 : UInt64) + 112 = 216 from rfl]
  have r168 : b + 104 + 168 = b + 272 := by rw [UInt64.add_assoc, show (104 : UInt64) + 168 = 272 from rfl]
  rw [q16] at m2; rw [q32] at m3; rw [q48] at m4; rw [r56] at i2; rw [r112] at i3; rw [r168] at i4
  obtain ⟨⟨g1, g2, g3, g4⟩, x⟩ := quad_entries w m1 m2 m3 m4
  obtain ⟨⟨f1, f2, f3, f4⟩, y⟩ := quad_infos w i1 i2 i3 i4
  have ad (o : UInt64) (l : o.toNat ≤ 343) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have e40 : (b + 40).toNat = b.toNat + 40 := ad 40 (by decide)
  have e56 : (b + 56).toNat = b.toNat + 56 := ad 56 (by decide)
  have e72 : (b + 72).toNat = b.toNat + 72 := ad 72 (by decide)
  have e88 : (b + 88).toNat = b.toNat + 88 := ad 88 (by decide)
  refine ⟨⟨⟨g1.keep y (by omega) (fun x h => by omega), g2.keep y (by omega) (fun x h => by omega), g3.keep y (by omega) (fun x h => by omega),
    g4.keep y (by omega) (fun x h => by omega)⟩, f1, f2, f3, f4⟩, widen (x.trans y) fun x h => by omega⟩

/-- A transfer of the library, signed by one of the accounts of the instruction, is one call. -/
theorem unsigned_runs {K W : UInt64 → Prop} {token source mint dest authority amount : UInt64} {s : SvmState} (room : 376 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (a : Account source ∧ Account mint ∧ Account dest ∧ Account authority)
    (g1 : K source) (g2 : K mint) (g3 : K dest) (g4 : K authority)
    (wa : W source) (wb : W dest) :
    Runs [Stable K s (Asks ⟨token, source, mint, dest, authority, amount⟩)] (fun t => Ran 376 s t ∧ Holds K W s t ∧ Steady K s t)
      (tokenTransferChecked token source mint dest authority amount 6) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold tokenTransferChecked
  refine .next fun p s0 al => .next fun _ s1 k1 => .next fun _ s2 k2 => .next fun _ s3 k3 => .next fun _ s4 k4 => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (by simp; omega)
  have n : (32 : UInt64).toNat = 32 := rfl
  have ap (o : UInt64) (l : o.toNat ≤ 32) : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have p8 : (p + 8).toNat = p.toNat + 8 := ap 8 (by decide)
  have p16 : (p + 16).toNat = p.toNat + 16 := ap 16 (by decide)
  have p24 : (p + 24).toNat = p.toNat + 24 := ap 24 (by decide)
  obtain rfl := store64_ok.mp k1
  obtain rfl := store64_ok.mp k2
  obtain rfl := store64_ok.mp k3
  obtain rfl := store64_ok.mp k4
  rw [UInt64.add_zero]
  have w1 := wrote64 s0 (p := p) (v := source) (by omega)
  have w2 := wrote64 (s0.writeU64 p source) (p := p + 8) (v := mint) (by omega)
  have w3 := wrote64 ((s0.writeU64 p source).writeU64 (p + 8) mint) (p := p + 16) (v := dest) (by omega)
  have w4 := wrote64 (((s0.writeU64 p source).writeU64 (p + 8) mint).writeU64 (p + 16) dest) (p := p + 24) (v := authority) (by omega)
  have r1 : ((((s0.writeU64 p source).writeU64 (p + 8) mint).writeU64 (p + 16) dest).writeU64 (p + 24) authority).readU64 p = source :=
    (w4.r64 (by omega) (by omega)).trans ((w3.r64 (by omega) (by omega)).trans ((w2.r64 (by omega) (by omega)).trans (SvmState.readU64_writeU64_same ..)))
  have r2 : ((((s0.writeU64 p source).writeU64 (p + 8) mint).writeU64 (p + 16) dest).writeU64 (p + 24) authority).readU64 (p + 8) = mint :=
    (w4.r64 (by omega) (by omega)).trans ((w3.r64 (by omega) (by omega)).trans (SvmState.readU64_writeU64_same ..))
  have r3 : ((((s0.writeU64 p source).writeU64 (p + 8) mint).writeU64 (p + 16) dest).writeU64 (p + 24) authority).readU64 (p + 16) = dest :=
    (w4.r64 (by omega) (by omega)).trans (SvmState.readU64_writeU64_same ..)
  have r4 : ((((s0.writeU64 p source).writeU64 (p + 8) mint).writeU64 (p + 16) dest).writeU64 (p + 24) authority).readU64 (p + 24) = authority :=
    SvmState.readU64_writeU64_same ..
  have noted : Uses 32 s ((((s0.writeU64 p source).writeU64 (p + 8) mint).writeU64 (p + 16) dest).writeU64 (p + 24) authority) := by
    have j := ((w1.touched.trans w2.touched).trans w3.touched).trans w4.touched
    exact ⟨fun x k => (j.mem x (by omega)).trans (us.mem x k), by rw [j.sp]; exact us.low, by rw [j.sp]; exact us.room, j.calls.trans us.calls⟩
  have sp4 : ((((s0.writeU64 p source).writeU64 (p + 8) mint).writeU64 (p + 16) dest).writeU64 (p + 24) authority).stackSp = p :=
    w4.sp.trans (w3.sp.trans (w2.sp.trans (w1.sp.trans sp)))
  have handled : settingOf ((((s0.writeU64 p source).writeU64 (p + 8) mint).writeU64 (p + 16) dest).writeU64 (p + 24) authority)
      = settingOf s := by
    exact (setting_ok al :)
  generalize (((s0.writeU64 p source).writeU64 (p + 8) mint).writeU64 (p + 16) dest).writeU64 (p + 24) authority = v at r1 r2 r3 r4 noted sp4 handled ⊢
  change Runs _ _ (transferBody token p amount 6 0) v
  unfold transferBody
  refine .next fun a1 _ l1 => ?_
  obtain ⟨q1, q⟩ := load64_ok.mp l1
  obtain rfl := q.symm
  rw [UInt64.add_zero, r1] at q1
  subst q1
  refine .next fun a2 _ l2 => ?_
  obtain ⟨q2, q⟩ := load64_ok.mp l2
  obtain rfl := q.symm
  rw [r2] at q2
  subst q2
  refine .next fun a3 _ l3 => ?_
  obtain ⟨q3, q⟩ := load64_ok.mp l3
  obtain rfl := q.symm
  rw [r3] at q3
  subst q3
  refine .next fun a4 _ l4 => ?_
  obtain ⟨q4, q⟩ := load64_ok.mp l4
  obtain rfl := q.symm
  rw [r4] at q4
  subst q4
  refine .next fun b t0 al2 => ?_
  obtain ⟨e2, spb, us2⟩ := alloc_ok al2 (by decide) (by rw [sp4]; simp; omega)
  rw [sp4] at e2
  have n2 : (344 : UInt64).toNat = 344 := rfl
  have ad (o : UInt64) (l : o.toNat ≤ 343) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have b328 : (b + 328).toNat = b.toNat + 328 := ad 328 (by decide)
  have q1' : b + 328 + 1 = b + 329 := by rw [UInt64.add_assoc]; rfl
  have q9' : b + 328 + 9 = b + 337 := by rw [UInt64.add_assoc]; rfl
  have b329 : (b + 329).toNat = b.toNat + 329 := ad 329 (by decide)
  have b337 : (b + 337).toNat = b.toNat + 337 := ad 337 (by decide)
  refine .next fun _ t1 d1 => .next fun _ t2 d2 => .next fun _ t3 d3 => ?_
  obtain rfl := store8_ok.mp d1
  obtain rfl := store64_ok.mp d2
  obtain rfl := store8_ok.mp d3
  rw [UInt64.add_zero, q1', q9']
  have z1 := wrote8 t0 (p := b + 328) (v := 12)
  have z2 := wrote64 (t0.writeU8 (b + 328) 12) (p := b + 329) (v := amount) (by omega)
  have z3 := wrote8 ((t0.writeU8 (b + 328) 12).writeU64 (b + 329) amount) (p := b + 337) (v := 6)
  have o0 : (((t0.writeU8 (b + 328) 12).writeU64 (b + 329) amount).writeU8 (b + 337) 6).mem (b + 328) = 12 :=
    (z3.mem _ (by omega)).trans ((z2.mem _ (by omega)).trans (by simp [SvmState.writeU8]))
  have a0 : (((t0.writeU8 (b + 328) 12).writeU64 (b + 329) amount).writeU8 (b + 337) 6).readU64 (b + 329) = amount :=
    (z3.r64 (by omega) (by omega)).trans (SvmState.readU64_writeU64_same ..)
  have c0 : (((t0.writeU8 (b + 328) 12).writeU64 (b + 329) amount).writeU8 (b + 337) 6).mem (b + 337) = 6 := by
    simp [SvmState.writeU8]
  have t00 := (z1.touched.trans z2.touched).trans z3.touched
  have handled2 : settingOf (((t0.writeU8 (b + 328) 12).writeU64 (b + 329) amount).writeU8 (b + 337) 6) = settingOf s :=
    ((setting_ok al2).trans handled :)
  generalize ((t0.writeU8 (b + 328) 12).writeU64 (b + 329) amount).writeU8 (b + 337) 6 = data at o0 a0 c0 t00 handled2 ⊢
  refine .next fun _ _ m1 => .next fun _ _ m2 => .next fun _ _ m3 => .next fun _ _ m4 => .next fun _ _ i1 => .next fun _ _ i2 => .next fun _ _ i3 => .next fun _ _ i4 => .next fun _ u hd => ?_
  obtain ⟨l8, x8⟩ := quad_laid (c := ⟨token, a1, a2, a3, a4, amount⟩) (b := b) (by omega) m1 m2 m3 m4 i1 i2 i3 i4
  obtain ⟨head, z⟩ := head_ok hd (by omega)
  have z := z.touched
  have after := x8.trans z
  have all := t00.trans after
  have use : Uses 376 s u := by
    refine ⟨fun x k => (all.mem x (by omega)).trans ((us2.mem x (by rw [sp4]; omega)).trans (noted.mem x k)), ?_, ?_, ?_⟩
    · rw [all.sp, spb]; omega
    · rw [all.sp, spb]; omega
    · exact all.calls.trans (us2.calls.trans noted.calls)
  have dat : u.readU8 (b + 328) = 12 ∧ u.readU64 (b + 328 + 1) = amount ∧ u.readU8 (b + 328 + 9) = 6 := by
    refine ⟨(after.mem _ (by omega)).trans o0, ?_, ?_⟩
    · rw [q1']; exact after.word a0 (by omega) (fun x h => by omega)
    · rw [q9']; exact (after.mem _ (by omega)).trans c0
  obtain ⟨ask, listed, far⟩ := (l8.keep z (by omega) (fun x h => by omega)).send (seeds := 0) (k := 0) head dat (by omega) a
  refine ⟨.call (stable_uses (c := Asks _) ask use top) (fun rc t _ n => ⟨quiet _ _, rc, t, by rw [beq_false_of_ne n]; rfl⟩) fun _ _ _ _ => .quiet (quiet _ _), ?_⟩
  intro _ t run
  obtain ⟨rc, t', call, z0⟩ := bind_ok.mp run
  obtain ⟨z', rfl⟩ := require_ok.mp z0
  obtain ⟨-, spc⟩ := call_recorded call (eq_of_beq z')
  refine ⟨⟨fun x k l => (far _ _ x call (by omega) l).trans (use.mem x k), by rw [spc]; exact use.low, by rw [spc]; exact use.room⟩, ?_⟩
  have same : settingOf u = settingOf s :=
    (setting_ok hd).trans ((setting_ok i4).trans ((setting_ok i3).trans ((setting_ok i2).trans
        ((setting_ok i1).trans ((setting_ok m4).trans
      ((setting_ok m3).trans ((setting_ok m2).trans ((setting_ok m1).trans handled2))))))))
  exact ⟨holds_call use same top call (listed.mono (accounts_in g1 g2 g3 g4)) (asks_writes ask wa wb),
    steady_call use same top call (listed.mono (accounts_in g1 g2 g3 g4))⟩

/-! ### Minting shares -/

/-- The Token program's order to mint `amount` shares of `mint` into `dest`; the curve signs as `authority`. -/
def mints (token mint dest authority amount : UInt64) : Order where
  program := token
  accounts := [(mint, 1, 0), (dest, 1, 0), (authority, 0, 1)]
  op := 7
  amount := some amount

theorem mint_runs {K : UInt64 → Prop} {token mint dest curve amount : UInt64} {s : SvmState} (room : 456 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (a1 : Account mint) (a2 : Account dest) (a3 : Account curve) :
    Runs [Stable K s (Placed (mints token mint dest curve amount))]
      (fun t => Ran 456 s t ∧ Called (mints token mint dest curve amount) 456 s t)
      (mintByCurve token mint dest curve amount) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold mintByCurve
  refine .next fun b s0 al => .next fun _ s1 m1 => .next fun _ s2 i1 => .next fun _ s3 m2 => .next fun _ s4 i2 => .next fun _ s5 m3 =>
    .next fun _ s6 i3 => .next fun _ s7 d1 => .next fun _ s8 d2 => .next fun _ s9 hd => .next fun sg u k => ?_
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  have n : (456 : UInt64).toNat = 456 := rfl
  have z : b.toNat + 256 < 2 ^ 64 := by omega
  have f0 : Filled s0 s0 b 88 256 [] := Filled.start
  have f1 := f0.add (j := 40) (k := 88) (c := 0) (a' := mint) m1 i1 rfl rfl (by decide) z
  have f2 := f1.add (j := 56) (k := 144) (c := 1) (a' := dest) m2 i2 rfl rfl (by decide) z
  have f3 := f2.add (j := 72) (k := 200) (c := 2) (a' := curve) m3 i3 rfl rfl (by decide) z
  simp only [List.nil_append, List.cons_append] at f3
  obtain rfl := store8_ok.mp d1
  obtain rfl := store64_ok.mp d2
  have e272 : (b + 272).toNat = b.toNat + 272 := plus (n := 272) (by simp; omega)
  have w := signer_wrote k (by omega)
  rw [e272] at w
  exact ordered_stable (program := token) (i := 88) (d := 256) (d1 := 257) (n := 3) (size := 456) (p := 272) (k := 3) (op := 7) (amount := amount)
    (l := [(mint, 1, 0), (dest, 1, 0), (curve, 0, 1)]) us (by omega) top f3 hd (w.wide (Nat.le_refl _) (by omega)) rfl (by decide) (by
    intro a m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact a1
    · exact a2
    · exact a3)

/-! ### BuyV1 -/

instance (a : UInt64) : Reads (registerKey a) := by only_reads [registerKey]
instance (a : UInt64) : Silent (registerKey a) := by silent [registerKey]
instance (a o z m e : UInt64) : Reads (record a o z m e) := ⟨fun _ _ _ h => (record_ok h).2⟩
instance (a e : UInt64) : Silent (configRecord a e) := by silent [configRecord, configDiff, addressTail]
instance (a c d : UInt64) : Silent (buyTerms a c d) := by silent [buyTerms]
instance (a b : UInt64) : Silent (pubkeyCopy a b) := by silent [pubkeyCopy]
instance (a b c d : UInt64) : Silent (buyRelease a b c d) := by silent [buyRelease]
instance (c a b : UInt64) : Silent (buyRecord c a b) := by silent [buyRecord]

theorem config_uses {bump : UInt8} {program target r : UInt64} {s t : SvmState} (h : configDiff bump program target s = .ok r t)
    (room : 136 ≤ s.stackSp.toNat) : Uses 136 s t := by
  steps [configDiff, addressTail] at h
  obtain ⟨b, s0, al, _, _, p1, _, _, p2, _, _, p3, _, _, sha, -, h⟩ := h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  have n : (136 : UInt64).toNat = 136 := rfl
  have w : b.toNat + 136 < 2 ^ 64 := by
    have a1 : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toNat_lt
    omega
  have head : Wrote b.toNat 136 s0 (((((s0.writeU32 b configTag).writeU8 (b + 4) bump).writeU64 (b + 16)
      4930704311030084176).writeU64 (b + 24) 7224165664220082789).writeU32 (b + 32) 1936028260 |>.writeU8 (b + 36) 115) := by
    have first := in32 (p := b) (o := 0) (v := configTag) (n := 136) (s := s0) (by decide) w
    rw [UInt64.add_zero] at first
    exact ((first.also (in8 (o := 4) (by decide) w)).also ((in64 (o := 16) (by decide) w).also (in64 (o := 24) (by decide) w))).also
      ((in32 (o := 32) (by decide) w).also (in8 (o := 36) (by decide) w))
  have parts := ((curve_part p1 (by decide) w).also (curve_part p2 (by decide) w)).also (curve_part p3 (by decide) w)
  have done := us.wrote ((head.also parts).also (in_sha sha (by decide) w)) (by omega)
  split at h <;> obtain rfl := reads h <;> exact done

theorem config_record_uses {config err g : UInt64} {s t : SvmState} (h : configRecord config err s = .ok g t) (room : 136 ≤ s.stackSp.toNat) :
    Uses 136 s t := by
  unfold configRecord at h
  obtain ⟨_, _, c1, h⟩ := bind_ok.mp h
  obtain rfl := (reads c1).symm
  obtain ⟨_, _, c2, h⟩ := bind_ok.mp h
  obtain rfl := (reads c2).symm
  obtain ⟨_, _, c3, h⟩ := bind_ok.mp h
  obtain rfl := (reads c3).symm
  obtain ⟨_, _, c4, h⟩ := bind_ok.mp h
  obtain rfl := (reads c4).symm
  obtain ⟨_, _, c5, h⟩ := bind_ok.mp h
  have use := config_uses c5 room
  obtain ⟨_, _, c6, h⟩ := bind_ok.mp h
  obtain rfl := (reads c6).symm
  obtain ⟨-, rfl⟩ := pure_ok.mp h
  exact use

theorem terms_uses {config c data : UInt64} {u : Unit} {s t : SvmState} (h : buyTerms config c data s = .ok u t) (room : 136 ≤ s.stackSp.toNat) :
    Uses 136 s t := by
  unfold buyTerms at h
  repeat (obtain ⟨_, _, e, h⟩ := bind_ok.mp h; obtain rfl := (reads e).symm)
  obtain ⟨g, v, hc, hp⟩ := bind_ok.mp h
  obtain ⟨-, rfl⟩ := pure_ok.mp hp
  exact config_record_uses hc room

/-- Binding an empty curve to a release writes its release and its version, behind every other field. -/
theorem release_wrote {config shares c data : UInt64} {u : Unit} {s t : SvmState} (h : buyRelease config shares c data s = .ok u t)
    (w : c.toNat + 512 < 2 ^ 64) : Wrote (c.toNat + 376) 128 s t := by
  have at' (o : UInt64) (l : o.toNat ≤ 500) : (c + o).toNat = c.toNat + o.toNat := plus (by omega)
  have e376 : (c + Crv.release).toNat = c.toNat + 376 := at' 376 (by decide)
  have e496 : (c + Crv.headVersion).toNat = c.toNat + 496 := at' 496 (by decide)
  have e8 : (c + Crv.release + 8).toNat = c.toNat + 384 := by
    have n : (8 : UInt64).toNat = 8 := rfl
    rw [plus (by rw [e376, n]; omega), e376, n]
  have e16 : (c + Crv.release + 16).toNat = c.toNat + 392 := by
    have n : (16 : UInt64).toNat = 16 := rfl
    rw [plus (by rw [e376, n]; omega), e376, n]
  have e24 : (c + Crv.release + 24).toNat = c.toNat + 400 := by
    have n : (24 : UInt64).toNat = 24 := rfl
    rw [plus (by rw [e376, n]; omega), e376, n]
  unfold buyRelease at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain rfl := (reads h1).symm
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  obtain rfl := (reads h2).symm
  split at h
  · obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
    obtain rfl := (reads h3).symm
    obtain ⟨_, _, h4, h⟩ := bind_ok.mp h
    obtain rfl := (reads h4).symm
    obtain ⟨_, _, h5, h⟩ := bind_ok.mp h
    obtain rfl := (reads h5).symm
    obtain ⟨_, _, h6, h⟩ := bind_ok.mp h
    obtain rfl := (reads h6).symm
    obtain ⟨_, x, copy, h⟩ := bind_ok.mp h
    have put {p v : UInt64} {o : Unit} {y z : SvmState} : rawStoreU64 p v y = .ok o z ↔ z = y.writeU64 p v := put64_ok
    have get {p v : UInt64} {y z : SvmState} : rawLoadU64 p y = .ok v z ↔ v = y.readU64 p ∧ z = y := raw64_ok
    unfold pubkeyCopy at copy
    obtain ⟨_, _, a1, copy⟩ := bind_ok.mp copy
    obtain ⟨rfl, rfl⟩ := get.mp a1
    obtain ⟨_, _, b1, copy⟩ := bind_ok.mp copy
    obtain rfl := put.mp b1
    obtain ⟨_, _, a2, copy⟩ := bind_ok.mp copy
    obtain ⟨rfl, rfl⟩ := get.mp a2
    obtain ⟨_, _, b2, copy⟩ := bind_ok.mp copy
    obtain rfl := put.mp b2
    obtain ⟨_, _, a3, copy⟩ := bind_ok.mp copy
    obtain ⟨rfl, rfl⟩ := get.mp a3
    obtain ⟨_, _, b3, copy⟩ := bind_ok.mp copy
    obtain rfl := put.mp b3
    obtain ⟨_, _, a4, copy⟩ := bind_ok.mp copy
    obtain ⟨rfl, rfl⟩ := get.mp a4
    have q := put.mp copy
    subst q
    obtain rfl := store64_ok.mp h
    have five (y : SvmState) (p v : UInt64) (l : c.toNat + 376 ≤ p.toNat ∧ p.toNat + 8 ≤ c.toNat + 504) : Wrote (c.toNat + 376) 128 y (y.writeU64 p v) :=
      (wrote64 y (by omega)).wide (by omega) (by omega)
    exact (((five _ _ _ (by omega)).also (five _ _ _ (by omega))).also ((five _ _ _ (by omega)).also (five _ _ _ (by omega)))).also
      (five _ _ _ (show c.toNat + 376 ≤ (c + Crv.headVersion).toNat ∧ (c + Crv.headVersion).toNat + 8 ≤ c.toNat + 504 by omega))
  · obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
    obtain rfl := (reads h3).symm
    obtain rfl := (reads h).symm
    exact ⟨fun _ _ => rfl, rfl, rfl⟩

/-- The calls of a purchase: the price into the curve's escrow and fee and entry together into the fee escrow, both from the buyer's
    quote account with the signature of the buyer, then the shares. -/
def purchase (P : UInt64 → UInt64) (net fee minted : UInt64) : List Calls :=
  [Asks ⟨P 8, P 6, P 4, P 5, P 0, net⟩, Asks ⟨P 8, P 6, P 4, P 7, P 0, fee⟩, Placed (mints (P 8) (P 2) (P 3) (P 1) minted)]

theorem buy_transfers {K W : UInt64 → Prop} {arr net fee minted : UInt64} {s : SvmState} (inp : Input s arr 9) (room : 1208 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (sub : ∀ i : UInt64, i.toNat < 9 → K (s.readU64 (arr + 8 * i)))
    (own : ∀ j ∈ tradeWrites, W (s.readU64 (arr + 8 * j))) :
    Runs ((purchase (fun i => s.readU64 (arr + 8 * i)) net fee minted).map (Stable K s))
      (fun t => Ran 1208 s t ∧ Holds K W s t ∧ Steady K s t)
      (buyTransfers arr net fee minted) s := by
  unfold buyTransfers purchase
  simp only [List.map_cons, List.map_nil]
  refine next_curve <| next_curve <| next_curve <| next_curve <| next_curve ?_
  have one := unsigned_runs (K := K) (W := W) (token := s.readU64 (arr + 8 * 8)) (source := s.readU64 (arr + 8 * 6)) (mint := s.readU64 (arr + 8 * 4))
    (dest := s.readU64 (arr + 8 * 5)) (authority := s.readU64 (arr + 8 * 0)) (amount := net) (s := s) (by omega) top
    ⟨inp.acc 6 (by decide), inp.acc 4 (by decide), inp.acc 5 (by decide), inp.acc 0 (by decide)⟩
    (sub 6 (by decide)) (sub 4 (by decide)) (sub 5 (by decide)) (sub 0 (by decide)) (own 6 (by decide)) (own 5 (by decide))
  refine .part (k := [_]) one.1 fun _ u e => ?_
  have r1 := (one.2 _ u e).1
  have g1 := (one.2 _ u e).2.1
  have s1 := (one.2 _ u e).2.2
  have i1 := inp.keep r1
  refine next_curve ?_
  rw [inp.same r1 7 (by decide)]
  have l1 := r1.low; have o1 := r1.room
  have two := unsigned_runs (K := K) (W := W) (token := s.readU64 (arr + 8 * 8)) (source := s.readU64 (arr + 8 * 6)) (mint := s.readU64 (arr + 8 * 4))
    (dest := s.readU64 (arr + 8 * 7)) (authority := s.readU64 (arr + 8 * 0)) (amount := fee) (s := u) (by omega) (by omega)
    ⟨inp.acc 6 (by decide), inp.acc 4 (by decide), inp.acc 7 (by decide), inp.acc 0 (by decide)⟩
    (sub 6 (by decide)) (sub 4 (by decide)) (sub 7 (by decide)) (sub 0 (by decide)) (own 6 (by decide)) (own 7 (by decide))
  refine .part (k := [_]) (Makes.back (l := [_]) two.1 s1) fun _ v e2 => ?_
  have r2 := (two.2 _ v e2).1
  have g2 := (two.2 _ v e2).2.1
  have s2 := s1.trans (two.2 _ v e2).2.2
  have both := r1.trans r2
  have l2 := r2.low; have o2 := r2.room
  refine next_curve <| next_curve <| next_curve ?_
  rw [inp.same both 2 (by decide), inp.same both 3 (by decide), inp.same both 1 (by decide)]
  have three := mint_runs (K := K) (token := s.readU64 (arr + 8 * 8)) (mint := s.readU64 (arr + 8 * 2)) (dest := s.readU64 (arr + 8 * 3))
    (curve := s.readU64 (arr + 8 * 1)) (amount := minted) (s := v) (by omega) (by omega)
    (inp.acc 2 (by decide)) (inp.acc 3 (by decide)) (inp.acc 1 (by decide))
  refine ⟨Makes.back (l := [_]) three.1 s2, fun a w e3 => ?_⟩
  have made := three.2 a w e3
  have minters : ∀ b ∈ (mints (s.readU64 (arr + 8 * 8)) (s.readU64 (arr + 8 * 2)) (s.readU64 (arr + 8 * 3)) (s.readU64 (arr + 8 * 1)) minted).accounts,
      K b.1 := by
    intro b m
    simp only [mints, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> exact sub _ (by decide)
  have minted : ∀ b ∈ (mints (s.readU64 (arr + 8 * 8)) (s.readU64 (arr + 8 * 2)) (s.readU64 (arr + 8 * 3)) (s.readU64 (arr + 8 * 1)) minted).accounts,
      b.2.1 ≠ 0 → W b.1 := by
    intro b m w
    simp only [mints, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact own 2 (by decide)
    · exact own 3 (by decide)
    · exact absurd rfl w
  exact ⟨both.trans made.1, (g1.trans g2).trans (holds_called made.2 (three.1.setting e3) (by omega) minters minted),
    s2.trans (steady_called made.2 (three.1.setting e3) (by omega) minters)⟩

theorem buy_settle {K W : UInt64 → Prop} {arr net fee minted : UInt64} {s : SvmState} (inp : Input s arr 9) (room : 1208 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (sub : ∀ i : UInt64, i.toNat < 9 → K (s.readU64 (arr + 8 * i)))
    (own : ∀ j ∈ tradeWrites, W (s.readU64 (arr + 8 * j))) :
    Runs ((purchase (fun i => s.readU64 (arr + 8 * i)) net fee minted).map (Stable K s))
      (fun t => Ran 1208 s t ∧ Holds K W s t ∧ Steady K s t)
      (buySettle arr net fee minted) s := by
  unfold buySettle
  refine next_curve <| next_curve <| next_curve <| .next fun _ t1 h1 => ?_
  obtain rfl := (reads h1).symm
  refine .next fun _ t2 h2 => ?_
  obtain rfl := (reads h2).symm
  refine .next fun _ t3 h3 => ?_
  obtain rfl := (reads h3).symm
  refine .next fun _ t4 h4 => ?_
  obtain rfl := (reads h4).symm
  refine .next fun _ t5 h5 => ?_
  obtain rfl := (reads h5).symm
  refine .next fun _ t6 h6 => ?_
  obtain rfl := (reads h6).symm
  have h := buy_transfers (K := K) (W := W) (net := net) (fee := fee) (minted := minted) inp room top sub own
  rw [← List.append_nil (List.map _ (purchase _ net fee minted))]
  refine .part h.1 fun x u e => .done fun _ w k => ?_
  have same : w = u := by
    obtain ⟨_, _, c, k⟩ := bind_ok.mp k
    obtain rfl := (reads c).symm
    obtain ⟨_, _, c, k⟩ := bind_ok.mp k
    obtain rfl := (reads c).symm
    obtain ⟨_, _, c, k⟩ := bind_ok.mp k
    obtain rfl := (reads c).symm
    obtain ⟨_, _, c, k⟩ := bind_ok.mp k
    obtain rfl := (reads c).symm
    obtain ⟨_, _, c, k⟩ := bind_ok.mp k
    obtain rfl := (reads c).symm
    exact (reads k).symm ▸ rfl
  subst same
  exact h.2 x _ e

/-- `buy_pays` below, with the premise about the accounts as `Fenced`. -/
theorem buy_within {arr data program : UInt64} {s : SvmState} (inp : Input s arr 10) (d : Near s data) (room : 2048 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (beside : data.toNat + 35 ≤ (s.readU64 (arr + 8 * 1)).toNat ∨ (s.readU64 (arr + 8 * 1)).toNat + extent ≤ data.toNat) :
    let P := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let c := P 1 + 88
    let bps := s.readU64 (c + Crv.feeBps)
    let net := min (s.readU64 (data + 1)) (s.readU64 (c + Crv.target) - s.readU64 (c + Crv.reserve))
    let minted := mintedAmount (s.readU8 (c + Crv.kind)) net (s.readU64 (c + Crv.virtualShares)) (s.readU64 (c + Crv.virtualQuote))
    let fee := UInt64.ofNat ((net.toNat * bps.toNat + BPS.toNat - 1) / BPS.toNat)
    let entry := CurveRecord.entryAmount s (P 1) minted
    Runs ((purchase P net (fee + entry) minted).map (Stable (Slots s arr 10) s))
      (fun t => s.readU8 (P 0 + 1) ≠ 0 ∧ IsQuoteMint s (P 4) ∧ IsTokenProgram s (P 8) ∧ s.readU8 (c + Crv.phase) = phaseOpen ∧ s.readU64 (data + 17) ≤ minted ∧
        PoolAccounts s P c ∧ fee.toNat = (net.toNat * bps.toNat + 9999) / 10000 ∧
        (issuedOf s (P 1) ≠ 0 → entry.toNat = (at_ s (P 1) Crv.pot * minted.toNat + (issuedOf s (P 1)).toNat - 1) / (issuedOf s (P 1)).toNat) ∧
        (fee + entry).toNat = fee.toNat + entry.toNat ∧ net.toNat + (fee.toNat + entry.toNat) ≤ (s.readU64 (data + 9)).toNat ∧
        (Unwritten (Slots s arr 10) (At s arr tradeWrites) s (P 1) →
          (t.readU64 (c + Crv.reserve)).toNat = (s.readU64 (c + Crv.reserve)).toNat + net.toNat ∧
          (Remainder s (P 1) → CurveRecord.BuyBooks s t (P 1) entry fee)))
      (buy arr data program) s := by
  intro P c bps net minted fee entry
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have nine : Input s arr 9 := ⟨inp.low, by have := inp.high; omega, fun i l => inp.acc i (by omega), fun i j li lj => inp.apart i j (by omega) (by omega)⟩
  unfold buy
  refine .next fun _ t0 e0 => ?_
  obtain ⟨q0, signed, quoted, tokened⟩ := signed_trade e0
  obtain rfl := q0.symm
  refine next_curve <| .next fun cv t3 e3 => ?_
  obtain ⟨rfl, us, -⟩ := curve_ok e3 (by omega)
  have nc : Near s c := (near (inp.acc 1 (by decide)) top).2
  have word (o : UInt64) (l : o.toNat ≤ 4096) : t3.readU64 (s.readU64 (arr + 8 * 1) + 88 + o) = s.readU64 (c + o) := us.word nc l
  refine .next fun res t4 e4 => ?_
  obtain ⟨rfl, q⟩ := load64_ok.mp e4
  obtain rfl := q.symm
  refine .next fun tar t5 e5 => ?_
  obtain ⟨rfl, q⟩ := load64_ok.mp e5
  obtain rfl := q.symm
  rw [word Crv.reserve (by decide), word Crv.target (by decide)]
  refine .next fun ph t6 e6 => ?_
  obtain ⟨rfl, q⟩ := load8_ok.mp e6
  obtain rfl := q.symm
  have eph : t3.readU8 (s.readU64 (arr + 8 * 1) + 88 + Crv.phase) = s.readU8 (c + Crv.phase) := us.byte nc (by decide)
  rw [eph]
  refine next_require fun isOpen => ?_
  have opened : s.readU8 (c + Crv.phase) = phaseOpen := by
    simp only [Bool.and_eq_true, beq_iff_eq] at isOpen; exact isOpen.1
  have filling : s.readU64 (c + Crv.reserve) < s.readU64 (c + Crv.target) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at isOpen; exact isOpen.2
  refine next_curve <| .next fun _ t7 e7 => ?_
  have u7 := terms_uses e7 (by have := us.room; omega)
  have both := us.trans u7
  have i7 := inp.keep both.ran
  have r1 := both.room; have l1 := both.low
  have c7 (o : UInt64) (l : o.toNat ≤ 4096) : t7.readU64 (s.readU64 (arr + 8 * 1) + 88 + o) = s.readU64 (c + o) := both.word nc l
  refine .next fun _ t8 e8 => ?_
  obtain rfl := (reads e8).symm
  have nk (i : UInt64) (l : i.toNat < 10) : Near s (P i) := (near (inp.acc i l) top).1
  have pool : PoolAccounts s P c :=
    (pool_tokens e8).back both ⟨inp.same both.ran 2 (by decide), inp.same both.ran 5 (by decide), inp.same both.ran 7 (by decide)⟩
      (nk 2 (by decide)) (nk 5 (by decide)) (nk 7 (by decide)) nc
  refine next_curve <| next_curve <| .next fun _ t9 e9 => ?_
  have acc1 := inp.acc 1 (by decide)
  have cv : c.toNat = (s.readU64 (arr + 8 * 1)).toNat + 88 := by
    have h1 : (s.readU64 (arr + 8 * 1)).toNat < 2 ^ 62 := acc1.2
    have n : (88 : UInt64).toNat = 88 := rfl
    exact plus (p := s.readU64 (arr + 8 * 1)) (n := 88) (by omega)
  have chigh : ACC_MEM_LO.toNat ≤ c.toNat ∧ c.toNat + 1024 < 2 ^ 64 := by
    have : ACC_MEM_LO.toNat ≤ (s.readU64 (arr + 8 * 1)).toNat := acc1.1
    have : (s.readU64 (arr + 8 * 1)).toNat < 2 ^ 62 := acc1.2
    omega
  have w : Wrote (c.toNat + 376) 128 t7 t9 := release_wrote e9 (by omega)
  have old (o : UInt64) (l : o.toNat + 8 ≤ 376 ∨ 504 ≤ o.toNat ∧ o.toNat ≤ 640) : t9.readU64 (c + o) = s.readU64 (c + o) := by
    have eo : (c + o).toNat = c.toNat + o.toNat := plus (by omega)
    exact (w.r64 (p := c + o) (by omega) (by omega)).trans (c7 o (by omega))
  have low9 : t9.stackSp = t7.stackSp := w.sp
  have r9 : Ran (168 + 136) s t9 := by
    refine ⟨fun y y1 y2 => (w.mem y (by omega)).trans (both.mem y y1), by rw [low9]; exact l1, by rw [low9]; exact r1⟩
  have i9 := inp.keep r9
  refine next_curve <| .next fun _ t10 e10 => ?_
  obtain rfl := (reads e10).symm
  refine next_require fun _ => ?_
  refine next_curve <| .next fun _ t11 e11 => ?_
  obtain rfl := (reads e11).symm
  refine .next fun b t12 e12 => ?_
  obtain ⟨rfl, q⟩ := load64_ok.mp e12
  obtain rfl := q.symm
  have ebps : t9.readU64 (s.readU64 (arr + 8 * 1) + 88 + Crv.feeBps) = bps := old Crv.feeBps (by decide)
  rw [ebps]
  refine .next fun wanted t13 e13 => ?_
  obtain ⟨rfl, q⟩ := load64_ok.mp e13
  obtain rfl := q.symm
  have nd : (data + 1).toNat = data.toNat + 1 := plus (by have := d.2; simp; omega)
  have nd9 : (data + 9).toNat = data.toNat + 9 := plus (by have := d.2; simp; omega)
  have data_kept (o : UInt64) (l : o.toNat ≤ 4096) (small : o.toNat + 8 ≤ 35) : t9.readU64 (data + o) = s.readU64 (data + o) := by
    have dv : (data + o).toNat = data.toNat + o.toNat := plus (by have := d.2; omega)
    have h1 : (s.readU64 (arr + 8 * 1)).toNat < 2 ^ 62 := acc1.2
    have ex : extent = 10328 := rfl
    exact (w.r64 (p := data + o) (by omega) (by have := d.2; omega)).trans (both.word d l)
  have edata1 : t9.readU64 (data + 1) = s.readU64 (data + 1) := data_kept 1 (by decide) (by decide)
  rw [edata1]
  refine next_require fun _ => ?_
  refine .next fun sh t15 e15 => ?_
  obtain ⟨rfl, q⟩ := load64_ok.mp e15
  subst t15
  have eshares : t9.readU64 (s.readU64 (arr + 8 * 1) + 88 + Crv.virtualShares) = s.readU64 (c + Crv.virtualShares) := old Crv.virtualShares (by decide)
  rw [eshares]
  have equote : t9.readU64 (s.readU64 (arr + 8 * 1) + 88 + Crv.virtualQuote) = s.readU64 (c + Crv.virtualQuote) := old Crv.virtualQuote (by decide)
  have ekind : t9.readU8 (s.readU64 (arr + 8 * 1) + 88 + Crv.kind) = s.readU8 (c + Crv.kind) := by
    show t9.readU8 (c + Crv.kind) = _
    have e : (c + Crv.kind).toNat = c.toNat + 14 := plus (n := 14) (by have := chigh.2; simp; omega)
    exact (w.mem (c + Crv.kind) (.inl (by omega))).trans (both.byte nc (by decide))
  refine .next fun m t17 e17 => ?_
  obtain ⟨hm, q⟩ := minted_ok e17
  obtain rfl := q.symm
  have em : m = minted := by
    rw [hm, ekind, equote]
  subst em
  refine .next fun least t18 e18 => ?_
  obtain ⟨rfl, q⟩ := load64_ok.mp e18
  subst t18
  refine next_require fun enough => ?_
  have atLeast : s.readU64 (data + 17) ≤ minted := by
    rw [← data_kept 17 (by decide) (by decide)]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at enough
    exact enough.2
  refine next_curve <| .next fun _ t19 e19 => ?_
  have q19 := reads e19
  subst t19
  refine next_require fun _ => ?_
  refine .next fun f t20 e20 => ?_
  rw [mulDiv64Ceil_eval] at e20
  split at e20 <;> cases e20
  rename_i fits
  have ef : UInt64.ofNat ((net.toNat * bps.toNat + BPS.toNat - 1) / BPS.toNat) = fee := rfl
  rw [ef]
  have exact_ : fee.toNat = (net.toNat * bps.toNat + 9999) / 10000 := by
    have e : (net.toNat * bps.toNat + BPS.toNat - 1) / BPS.toNat = (net.toNat * bps.toNat + 9999) / 10000 := by
      have b : BPS.toNat = 10000 := rfl
      rw [b]; congr 1
    rw [← ef, UInt64.toNat_ofNat', e]
    exact Nat.mod_eq_of_lt (e ▸ fits.2)
  have acc1' : Account (P 1) := acc1
  have same9 : issuedOf t9 (P 1) = issuedOf s (P 1) := by
    unfold issuedOf
    rw [old Crv.target (by decide), old Crv.virtualShares (by decide)]
  refine .next fun en t21 e21 => ?_
  obtain ⟨een, q, up⟩ := CurveRecord.entry_ok e21
  obtain rfl := q.symm
  have een : en = entry := by
    rw [een]
    show _ = CurveRecord.entryAmount s (P 1) minted
    unfold CurveRecord.entryAmount
    rw [same9, old Crv.pot (by decide)]
  subst een
  have ceil : issuedOf s (P 1) ≠ 0 →
      entry.toNat = (at_ s (P 1) Crv.pot * minted.toNat + (issuedOf s (P 1)).toNat - 1) / (issuedOf s (P 1)).toNat := fun nz => by
    have h := up (by rw [same9]; exact nz)
    rw [same9] at h
    unfold at_ at h ⊢
    rwa [old Crv.pot (by decide)] at h
  have sums {a b v : UInt64} {y z : SvmState} (h : Curve.add a b y = .ok v z) : v = a + b ∧ v.toNat = a.toNat + b.toNat ∧ z = y := by
    steps [Curve.add] at h
    obtain ⟨g, rfl, rfl⟩ := h
    exact ⟨rfl, CurveRecord.sum_ok g, rfl⟩
  refine .next fun fees t22 e22 => ?_
  obtain ⟨rfl, feesNat, q⟩ := sums e22
  obtain rfl := q.symm
  refine .next fun cost t23 e23 => ?_
  obtain ⟨-, costNat, q⟩ := sums e23
  change (fee + entry).toNat = fee.toNat + entry.toNat at feesNat
  change cost.toNat = net.toNat + (fee + entry).toNat at costNat
  obtain rfl := q.symm
  refine .next fun most t24 e24 => ?_
  obtain ⟨rfl, q⟩ := load64_ok.mp e24
  obtain rfl := q.symm
  refine next_require fun spent => ?_
  have spent : net.toNat + (fee.toNat + entry.toNat) ≤ (s.readU64 (data + 9)).toNat := by
    have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true spent)
    rw [data_kept 9 (by decide) (by decide)] at this
    omega
  have handled : settingOf t9 = settingOf s := (setting_ok e9).trans ((setting_ok e7).trans (setting_ok e3))
  have beyond (x y a : UInt64) (q : x = y ∨ x.toNat + extent ≤ y.toNat ∨ y.toNat + extent ≤ x.toNat) (lo' : x.toNat + 8 ≤ a.toNat)
      (hi : a.toNat < x.toNat + 96) : a.toNat < y.toNat + 464 ∨ y.toNat + 592 ≤ a.toNat := by
    have z : extent = 10328 := rfl
    rcases q with q | q | q
    · subst q; omega
    · omega
    · omega
  have before_t9_mem : ∀ y, Slots s arr 10 y → Account y → ∀ a, AddressOf y a → t9.mem a = s.mem a := fun y hy acc a r => by
    obtain ⟨i, li, rfl⟩ := hy
    have apart := beyond _ (P 1) a (inp.apart i 1 li (by decide)) r.1 (by have := r.2; omega)
    have c88 : c.toNat = (P 1).toNat + 88 := plus (p := P 1) (n := 88) (by have : (P 1).toNat < 2 ^ 62 := acc1.2; simp; omega)
    have r1' := r.1
    refine (w.mem a (by omega)).trans (both.mem a ?_)
    have : ACC_MEM_LO.toNat ≤ (s.readU64 (arr + 8 * i)).toNat := acc.1
    have := us.low; have := top
    omega
  have before_t9_head : ∀ y, Slots s arr 10 y → Account y → ∀ a : UInt64, y.toNat + 8 ≤ a.toNat → a.toNat < y.toNat + 96 →
      t9.mem a = s.mem a := fun y hy acc a l h => by
    obtain ⟨i, li, rfl⟩ := hy
    have y1 := acc.1
    have apart := beyond _ (P 1) a (inp.apart i 1 li (by decide)) l h
    have c88 : c.toNat = (P 1).toNat + 88 := plus (p := P 1) (n := 88) (by have : (P 1).toNat < 2 ^ 62 := acc1.2; simp; omega)
    refine (w.mem a (by omega)).trans (both.mem a ?_)
    have := us.low; have := top
    omega
  have before_t9 : Steady (Slots s arr 10) s t9 := steady_ran handled before_t9_mem
    (fun y hy acc => by
      have y2 := acc.2
      have e80 : (y + 80).toNat = y.toNat + 80 := plus (by simp; omega)
      exact read64_same (by omega) fun a l h => before_t9_head y hy acc a (by omega) (by omega))
  have h := buy_settle (K := Slots s arr 10) (W := At s arr tradeWrites) (net := net) (fee := fee + entry) (minted := minted) (arr := arr) (s := t9)
    ⟨i9.low, by have := i9.high; omega, fun i l => i9.acc i (by omega), fun i j li lj => i9.apart i j (by omega) (by omega)⟩
    (by have := r9.room; omega) (by have := r9.low; omega)
    (fun i l => ⟨i, by omega, inp.same r9 i (by omega)⟩) (fun j m => ⟨j, m, inp.same r9 j (by have := trade_small j m; omega)⟩)
  have same : purchase (fun i => t9.readU64 (arr + 8 * i)) net (fee + entry) minted = purchase P net (fee + entry) minted := by
    have at' (i : UInt64) (l : i.toNat < 10) : t9.readU64 (arr + 8 * i) = P i := inp.same r9 i l
    simp only [purchase]
    rw [at' 0 (by decide), at' 1 (by decide), at' 2 (by decide), at' 3 (by decide), at' 4 (by decide), at' 5 (by decide), at' 6 (by decide),
      at' 7 (by decide), at' 8 (by decide)]
  rw [same] at h
  rw [← List.append_nil (List.map _ (purchase P net (fee + entry) minted))]
  refine .part (Makes.back h.1 before_t9) fun x v e => .done fun _ w' k => ?_
  refine ⟨signed, quoted, tokened, opened, atLeast, pool, exact_, ceil, feesNat, spent, fun sh => ?_⟩
  have h3 : settingOf t3 = settingOf s := setting_ok e3
  have h7 : settingOf t7 = settingOf s := (setting_ok e7).trans h3
  have h9 : settingOf t9 = settingOf s := (setting_ok e9).trans h7
  have a1 : Account (P 1) := sh.account
  have x2 := a1.2
  have e40 : (P 1 + 40).toNat = (P 1).toNat + 40 := plus (by simp; omega)
  have c88 : c.toNat = (P 1).toNat + 88 := plus (p := P 1) (n := 88) (by simp; omega)
  have c376 : c.toNat + 376 = (P 1).toNat + 464 := by omega
  have moved : Unwritten (Slots s arr 10) (At s arr tradeWrites) t9 (P 1) := sh.moved (before_t9.fenced sh.fence).1 fun y hy z q =>
      (before_t9_mem y hy (sh.accounts y hy) z q)
  have held : Holds (Slots s arr 10) (At s arr tradeWrites) t9 v := (h.2 x v e).2.1
  have kept := (held (P 1) moved).1
  have stay : SameBooks t9 v (P 1) := books_stay a1 kept
  have before : v.readU64 (c + Crv.reserve) = s.readU64 (c + Crv.reserve) := stay.reserve.trans (old Crv.reserve (by decide))
  have stack : 40 ≤ v.stackSp.toNat ∧ v.stackSp.toNat < ACC_MEM_LO.toNat := by
    have after := (h.2 x v e).1
    have l := after.low; have o := after.room
    have := r9.room; have := r9.low
    omega
  obtain ⟨_, z, k1, k2⟩ := bind_ok.mp k
  obtain ⟨more, counted⟩ := bought_reserve a1 stack.1 stack.2 k1
  have added : w'.readU64 (c + Crv.reserve) = v.readU64 (c + Crv.reserve) + net := (CurveRecord.fee_bought_reserve a1 k2).trans more
  have first : SameCounters s t9 (P 1) := by
    refine ⟨old _ (by decide), old _ (by decide), old _ (by decide), old _ (by decide), old _ (by decide), old _ (by decide), ?_⟩
    have o11 : (c + Crv.overtaken).toNat = (P 1).toNat + 88 + 11 := CurveRecord.field_at a1 (by decide)
    exact (w.mem (c + Crv.overtaken) (by omega)).trans (both.byte nc (by decide))
  refine ⟨?_, CurveRecord.buy_books a1 ((first.trans stay.counters).trans counted) k2⟩
  have room_ : net.toNat ≤ (s.readU64 (c + Crv.target)).toNat - (s.readU64 (c + Crv.reserve)).toNat := by
    have le : net ≤ s.readU64 (c + Crv.target) - s.readU64 (c + Crv.reserve) := by
      show min _ _ ≤ _
      unfold min instMinUInt64 minOfLe
      dsimp only
      split
      · assumption
      · exact UInt64.le_refl _
    have := UInt64.le_iff_toNat_le.mp le
    rwa [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt filling)] at this
  have := UInt64.lt_iff_toNat_lt.mp filling
  have big := (s.readU64 (c + Crv.target)).toNat_lt
  rw [added, before, UInt64.toNat_add]
  omega

/-! ### RecoveryResetV1 -/

/-- The positions of the accounts that the payment of a reset may write: both escrows. -/
def resetWrites : List UInt64 := [2, 3]

/-- `reset_pays` below, with the premise about the accounts as `Fenced`. -/
theorem reset_within {arr program : UInt64} {s : SvmState} (inp : Input s arr 6) (room : 1024 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) :
    let P := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let c := P 0 + 88
    Runs ((payment ⟨P 5, P 2, P 4, P 3, P 0, s.readU64 (c + Crv.reserve)⟩).map (Stable (Slots s arr 6) s))
      (fun t => s.readU8 (c + Crv.phase) = phaseOpen ∧ s.readU64 (P 1 + 88 + Mint.supply) = 0 ∧
        readPubkey s (P 1 + 8) = readPubkey s (c + Crv.shareMint) ∧ readPubkey s (P 2 + 8) = readPubkey s (c + Crv.escrow) ∧
        readPubkey s (P 3 + 8) = readPubkey s (c + Crv.feeEscrow) ∧ IsQuoteMint s (P 4) ∧ IsTokenProgram s (P 5) ∧
        t.readU64 (c + Crv.reserve) = 0 ∧ at_ t (P 0) Crv.pot = 0 ∧
        (Unwritten (Slots s arr 6) (At s arr resetWrites) s (P 0) → owed t (P 0) = owed s (P 0) + (s.readU64 (c + Crv.reserve)).toNat ∧
          (s.readU8 (c + Crv.overtaken) = 0 → at_ t (P 0) Crv.buffer = at_ s (P 0) Crv.buffer)))
      (recoveryReset arr program) s := by
  intro P c
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have nc : Near s c := (near (inp.acc 0 (by decide)) top).2
  have nm : Near s (P 1 + 88) := (near (inp.acc 1 (by decide)) top).2
  unfold recoveryReset
  refine next_curve <| .next fun _ t1 e1 => ?_
  obtain rfl := (reads e1).symm
  refine next_curve <| .next fun _ t2 e2 => ?_
  obtain rfl := (reads e2).symm
  refine next_curve <| .next fun _ t3 e3 => ?_
  obtain rfl := (reads e3).symm
  refine next_curve <| .next fun _ t4 e4 => ?_
  obtain ⟨q, quoted⟩ := quote_required e4
  obtain rfl := q.symm
  refine next_curve <| .next fun _ t5 e5 => ?_
  obtain ⟨q, tokened⟩ := token_required e5
  obtain rfl := q.symm
  refine .next fun cv t6 e6 => ?_
  obtain ⟨rfl, us, -⟩ := curve_ok e6 (by omega)
  have acct (i : UInt64) (l : i.toNat < 6) : t6.readU64 (arr + 8 * i) = P i := inp.same us.ran i l
  have eph : t6.readU8 (c + Crv.phase) = s.readU8 (c + Crv.phase) := us.byte nc (by decide)
  have eres : t6.readU64 (c + Crv.reserve) = s.readU64 (c + Crv.reserve) := us.word nc (by decide)
  have esup : t6.readU64 (P 1 + 88 + Mint.supply) = s.readU64 (P 1 + 88 + Mint.supply) := us.word nm (by decide)
  refine .next fun ph t7 e7 => ?_
  obtain ⟨eph', q⟩ := load8_ok.mp e7
  obtain rfl := q.symm
  subst eph'
  refine next_require fun isOpen => ?_
  have named (i : UInt64) (l : i.toNat < 6) (o : UInt64) (lo' : o.toNat ≤ 4096)
      (k : readPubkey t6 (t6.readU64 (arr + 8 * i) + 8) = readPubkey t6 (s.readU64 (arr + 8 * 0) + 88 + o)) :
      readPubkey s (P i + 8) = readPubkey s (c + o) := by
    have ni : Near s (P i) := (near (inp.acc i l) top).1
    rwa [acct i l, us.name ni (by decide), us.name nc lo'] at k
  refine next_curve <| .next fun _ t8 e8 => ?_
  obtain ⟨q, k1⟩ := key_required e8
  obtain rfl := q.symm
  refine next_curve <| .next fun _ t9 e9 => ?_
  obtain ⟨q, k2⟩ := key_required e9
  obtain rfl := q.symm
  refine next_curve <| .next fun _ t10 e10 => ?_
  obtain ⟨q, k3⟩ := key_required e10
  obtain rfl := q.symm
  have mintKey := named 1 (by decide) Crv.shareMint (by decide) k1
  have escrowKey := named 2 (by decide) Crv.escrow (by decide) k2
  have feeKey := named 3 (by decide) Crv.feeEscrow (by decide) k3
  refine next_curve <| .next fun sup t11 e11 => ?_
  obtain ⟨esu, q⟩ := load64_ok.mp e11
  obtain rfl := q.symm
  subst esu
  refine next_require fun none => ?_
  have facts : s.readU8 (c + Crv.phase) = phaseOpen ∧ s.readU64 (P 1 + 88 + Mint.supply) = 0 := by
    refine ⟨eph ▸ eq_of_beq isOpen, ?_⟩
    rw [← esup, ← acct 1 (by decide)]
    exact eq_of_beq none
  refine .next fun res t12 e12 => ?_
  obtain ⟨er, q⟩ := load64_ok.mp e12
  obtain rfl := q.symm
  have hres : res = s.readU64 (c + Crv.reserve) := er.trans eres
  subst hres
  refine .next fun args t13 al => ?_
  have r1 := us.room; have l1 := us.low
  obtain ⟨e, sp, us'⟩ := alloc_ok al (by decide) (by simp; omega)
  have n : (16 : UInt64).toNat = 16 := rfl
  have both := us.trans us'
  have i2 := inp.keep both.ran
  have args8 : (args + 8).toNat = args.toNat + 8 := plus (by simp; omega)
  refine next_curve <| .next fun _ t14 e14 => ?_
  obtain rfl := store64_ok.mp e14
  refine .next fun _ t15 e15 => ?_
  obtain rfl := store64_ok.mp e15
  rw [UInt64.add_zero]
  have mint : t13.readU64 (arr + 8 * 4) = P 4 := inp.same both.ran 4 (by decide)
  rw [mint]
  have hi := inp.low
  have w1 := wrote64 t13 (p := args) (v := P 4) (by omega)
  have w2 := wrote64 (t13.writeU64 args (P 4)) (p := args + 8) (v := s.readU64 (c + Crv.reserve)) (by omega)
  have m0 : ((t13.writeU64 args (P 4)).writeU64 (args + 8) (s.readU64 (c + Crv.reserve))).readU64 args = P 4 :=
    (w2.r64 (by omega) (by omega)).trans (SvmState.readU64_writeU64_same ..)
  have m8 : ((t13.writeU64 args (P 4)).writeU64 (args + 8) (s.readU64 (c + Crv.reserve))).readU64 (args + 8) = s.readU64 (c + Crv.reserve) :=
    SvmState.readU64_writeU64_same ..
  have kept (i : UInt64) (l : i.toNat < 6) : ((t13.writeU64 args (P 4)).writeU64 (args + 8) (s.readU64 (c + Crv.reserve))).readU64 (arr + 8 * i) = P i := by
    have ei : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by
      have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
      have := inp.high
      rw [plus (by omega), e1]
    have := inp.high
    exact (w2.r64 (by omega) (by omega)).trans ((w1.r64 (by omega) (by omega)).trans (inp.same both.ran i l))
  have spv : ((t13.writeU64 args (P 4)).writeU64 (args + 8) (s.readU64 (c + Crv.reserve))).stackSp = args := w2.sp.trans (w1.sp.trans sp)
  have handled0 : settingOf ((t13.writeU64 args (P 4)).writeU64 (args + 8) (s.readU64 (c + Crv.reserve))) = settingOf s :=
    ((setting_ok al).trans (setting_ok e6) :)
  have high0 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ((t13.writeU64 args (P 4)).writeU64 (args + 8) (s.readU64 (c + Crv.reserve))).mem x = s.mem x := fun x l =>
    (w2.mem x (by omega)).trans ((w1.mem x (by omega)).trans (both.mem x (by omega)))
  generalize (t13.writeU64 args (P 4)).writeU64 (args + 8) (s.readU64 (c + Crv.reserve)) = v at m0 m8 kept spv handled0 high0 ⊢
  refine next_curve <| next_curve <| next_curve ?_
  rw [kept 5 (by decide), kept 2 (by decide), kept 3 (by decide)]
  have handledv : settingOf v = settingOf s := handled0
  have high : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → v.mem x = s.mem x := high0
  have h := move_runs (K := Slots s arr 6) (W := At s arr resetWrites) (token := P 5) (source := P 2) (dest := P 3) (curve := P 0) (args := args) (s := v)
    (by rw [spv]; omega) (by rw [spv]; omega) (by rw [spv]; omega) (inp.acc 2 (by decide)) (m0.symm ▸ inp.acc 4 (by decide)) (inp.acc 3 (by decide)) (inp.acc 0 (by decide))
    ⟨2, by decide, rfl⟩ (m0.symm ▸ ⟨4, by decide, rfl⟩) ⟨3, by decide, rfl⟩ ⟨0, by decide, rfl⟩ ⟨2, by decide, rfl⟩ ⟨3, by decide, rfl⟩
  rw [m0, m8] at h
  rw [← List.append_nil (List.map _ (payment _))]
  refine .part (Makes.back h.1 (steady_low handledv high)) fun x u ev => .done fun _ w k => ?_
  have a0 : Account (P 0) := inp.acc 0 (by decide)
  obtain ⟨o, z, r, b⟩ := CurveRecord.reset_recorded a0 k
  refine ⟨facts.1, facts.2, mintKey, escrowKey, feeKey, quoted, tokened, r, z, fun sh => ?_⟩
  have stay := (books_stay a0 (((holds_low handledv high).trans (h.2 x u ev).2.1) (P 0) sh).1).counters
  refine ⟨by rw [o, stay.owed], fun l => (b (by rw [stay.overtaken]; exact l)).trans (congrArg UInt64.toNat stay.buffer)⟩

/-! ### SweepV1 -/

instance (a : UInt64) : Silent (sweepAccounts a) := by silent [sweepAccounts]
instance (a : UInt64) : Reads (sweepAccounts a) := by only_reads [sweepAccounts]
instance (a q : UInt64) : Silent (treasuryAccount a q) := by silent [treasuryAccount]
instance (a c : UInt64) : Silent (escrowLives a c) := by silent [escrowLives]
instance (a c : UInt64) : Reads (escrowLives a c) := by only_reads [escrowLives]
instance (a c p : UInt64) : Silent (planReserve a c p) := by silent [planReserve]
instance (c : UInt64) : Silent (bufferDue c) := by silent [bufferDue]
instance (c : UInt64) : Reads (bufferDue c) := by only_reads [bufferDue]
instance (c : UInt64) : Silent (feesKept c) := by silent [feesKept]
instance (c : UInt64) : Reads (feesKept c) := by only_reads [feesKept]
instance (a c p : UInt64) : Silent (planFees a c p) := by silent [planFees]
instance (c p : UInt64) : Silent (commitSweep c p) := by silent [commitSweep]

/-- The token balance that the account at `a` shows. -/
def held (s : SvmState) (a : UInt64) : UInt64 := s.readU64 (a + 88 + Tok.amount)

/-- What a sweep leaves in the fee escrow: the buffer, the pot of the holders and the part of the pool. -/
def keptFees (s : SvmState) (c : UInt64) : UInt64 := s.readU64 (c + Crv.buffer) + (s.readU64 (c + Crv.pot) + s.readU64 (c + Crv.poolPart))

/-- The account at `a` is a token account whose owner is the treasury. -/
def Treasury (s : SvmState) (a : UInt64) : Prop :=
  s.readU64 (a + 88 + Tok.owner) = TREASURY_OWNER_0 ∧ s.readU64 (a + 88 + Tok.owner + 8) = TREASURY_OWNER_1 ∧
    s.readU64 (a + 88 + Tok.owner + 16) = TREASURY_OWNER_2 ∧ s.readU64 (a + 88 + Tok.owner + 24) = TREASURY_OWNER_3

theorem treasury_ok {a quote : UInt64} {u : Unit} {s t : SvmState} (h : treasuryAccount a quote s = .ok u t) : t = s ∧ Treasury s a := by
  unfold treasuryAccount at h
  obtain ⟨d, x, h1, h2⟩ := bind_ok.mp h
  have e : d = a + 88 ∧ x = s := by
    unfold tokenAccount at h1
    obtain ⟨_, y1, q1, t1⟩ := bind_ok.mp h1
    obtain rfl := (reads q1).symm
    obtain ⟨_, y2, q2, t2⟩ := bind_ok.mp t1
    obtain rfl := (reads q2).symm
    obtain ⟨_, y3, q3, t3⟩ := bind_ok.mp t2
    obtain rfl := (reads q3).symm
    obtain ⟨_, y4, q4, t4⟩ := bind_ok.mp t3
    obtain rfl := (reads q4).symm
    obtain ⟨_, y5, q5, t5⟩ := bind_ok.mp t4
    obtain rfl := (reads q5).symm
    obtain ⟨_, y6, q6, t6⟩ := bind_ok.mp t5
    obtain rfl := (reads q6).symm
    exact pure_ok.mp t6
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨b, y, k1, k2⟩ := bind_ok.mp h2
  obtain ⟨good, rfl⟩ := require_ok.mp k2
  unfold Curve.keyIs at k1
  obtain ⟨_, y1, q1, k1⟩ := bind_ok.mp k1
  obtain ⟨rfl, rfl⟩ := load64_ok.mp q1
  obtain ⟨_, y2, q2, k1⟩ := bind_ok.mp k1
  obtain ⟨rfl, rfl⟩ := load64_ok.mp q2
  obtain ⟨_, y3, q3, k1⟩ := bind_ok.mp k1
  obtain ⟨rfl, rfl⟩ := load64_ok.mp q3
  obtain ⟨_, y4, q4, k1⟩ := bind_ok.mp k1
  obtain ⟨rfl, rfl⟩ := load64_ok.mp q4
  obtain ⟨rfl, rfl⟩ := pure_ok.mp k1
  simp only [Bool.and_eq_true, beq_iff_eq, UInt64.add_zero] at good
  exact ⟨rfl, good.1.1.1, good.1.1.2, good.1.2, good.2⟩

theorem lives_ok {a c : UInt64} {b : Bool} {s t : SvmState} (h : escrowLives a c s = .ok b t) (p : s.readU8 (c + Crv.phase) ≠ phaseGraduated) :
    b = true ∧ t = s := by
  refine ⟨?_, reads h⟩
  unfold escrowLives at h
  obtain ⟨l, x, h1, k1⟩ := bind_ok.mp h
  obtain rfl := (reads h1).symm
  obtain ⟨_, y, h2, k2⟩ := bind_ok.mp k1
  obtain ⟨rfl, rfl⟩ := load8_ok.mp h2
  obtain ⟨_, z, h3, k3⟩ := bind_ok.mp k2
  obtain ⟨good, rfl⟩ := require_ok.mp h3
  obtain ⟨rfl, -⟩ := pure_ok.mp k3
  simp only [Bool.or_eq_true, beq_iff_eq] at good
  exact good.resolve_right p

/-- What `planReserve` writes: the balance above the recorded reserve. -/
theorem plan_reserve {a c plan : UInt64} {u : Unit} {s t : SvmState} (h : planReserve a c plan s = .ok u t) :
    t = s.writeU64 (plan + Plan.reserveOut) (held s a - s.readU64 (c + Crv.reserve)) ∧ s.readU64 (c + Crv.reserve) ≤ held s a := by
  unfold planReserve at h
  obtain ⟨v, x, h1, h⟩ := bind_ok.mp h
  have e : v = held s a ∧ x = s := by
    unfold Curve.balance at h1
    exact load64_ok.mp h1
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨_, y, h2, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := load64_ok.mp h2
  obtain ⟨_, z, h3, h⟩ := bind_ok.mp h
  obtain ⟨enough, rfl⟩ := require_ok.mp h3
  exact ⟨store64_ok.mp h, of_decide_eq_true enough⟩

/-- What `planFees` writes into the block: the amount to pay out of the fee escrow. It writes nowhere else, and it passes
    only if the escrow holds all that the record counts. -/
theorem plan_fees {x a plan : UInt64} {u : Unit} {s t : SvmState} (h : planFees a (x + 88) plan s = .ok u t) (w : plan.toNat + 24 < 2 ^ 64) :
    t.readU64 (plan + Plan.feeOut) = held s a - keptFees s (x + 88) ∧ t.readU64 (plan + Plan.reserveOut) = s.readU64 (plan + Plan.reserveOut) ∧
      Wrote (plan.toNat + 8) 16 s t ∧ (keptFees s (x + 88)).toNat = CurveRecord.kept s x ∧ owed s x ≤ (held s a).toNat := by
  steps [planFees, feesKept, Curve.add, Curve.balance] at h
  obtain ⟨g1, g2, g3, g4, g5, rfl⟩ := h
  have e1 := CurveRecord.sum_ok g1
  have e2 := CurveRecord.sum_ok g2
  have e3 := CurveRecord.sum_ok g3
  have e4 := CurveRecord.sum_ok g4
  have e5 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true g5)
  have n8 : Plan.feeOut.toNat = 8 := rfl
  have n16 : Plan.feeSurplus.toNat = 16 := rfl
  have q0 : (plan + Plan.reserveOut).toNat = plan.toNat := by rw [plus (by simp; omega)]; rfl
  have q8 : (plan + Plan.feeOut).toNat = plan.toNat + 8 := plus (by omega)
  have q16 : (plan + Plan.feeSurplus).toNat = plan.toNat + 16 := plus (by omega)
  refine ⟨?_, ?_, ?_, by unfold keptFees CurveRecord.kept at_; omega, by
    unfold owed CurveRecord.kept at_ held; show _ ≤ (s.readU64 (AccountView.dataPtr a + Tok.amount)).toNat; omega⟩
  · exact ((wrote64 _ (by omega)).r64 (by omega) (by omega)).trans (SvmState.readU64_writeU64_same ..)
  · exact ((wrote64 _ (by omega)).r64 (by omega) (by omega)).trans ((wrote64 _ (by omega)).r64 (by omega) (by omega))
  · exact ((wrote64 _ (by omega)).wide (by omega) (by omega)).also ((wrote64 _ (by omega)).wide (by omega) (by omega))

/-- The positions of the accounts that the payments of a sweep may write: both escrows and the account of the treasury. -/
def sweepWrites : List UInt64 := [1, 2, 4]

/-- **One escrow of a sweep** of a curve that has not graduated: at most one order, to the account at position 4, and the
    escrow stays. -/
theorem sweep_escrow {K W : UInt64 → Prop} {arr source amount : UInt64} {s : SvmState} (inp : Input s arr 7) (room : 1024 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account source) (p : s.readU8 (s.readU64 (arr + 8 * 0) + 88 + Crv.phase) ≠ phaseGraduated)
    (sh : Unwritten K W s (s.readU64 (arr + 8 * 0)))
    (sub : ∀ i : UInt64, i.toNat < 7 → K (s.readU64 (arr + 8 * i))) (k1 : K source) (wa : W source) (wb : W (s.readU64 (arr + 8 * 4))) :
    Runs ((payment ⟨s.readU64 (arr + 8 * 5), source, s.readU64 (arr + 8 * 3), s.readU64 (arr + 8 * 4), s.readU64 (arr + 8 * 0), amount⟩).map (Stable K s))
      (fun t => Ran 1024 s t ∧ Holds K W s t ∧ Steady K s t)
      (sweepEscrow arr (s.readU64 (arr + 8 * 0) + 88) source amount) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold sweepEscrow
  refine .next fun args s0 al => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (by simp; omega)
  have n : (16 : UInt64).toNat = 16 := rfl
  have i0 := inp.keep us.ran
  have args8 : (args + 8).toNat = args.toNat + 8 := plus (by simp; omega)
  have P (i : UInt64) (l : i.toNat < 7) : s0.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := inp.same us.ran i l
  refine next_curve <| next_curve <| next_curve <| .next fun _ t1 e1 => ?_
  obtain rfl := store64_ok.mp e1
  refine .next fun _ t2 e2 => ?_
  obtain rfl := store64_ok.mp e2
  rw [UInt64.add_zero, P 5 (by decide), P 0 (by decide), P 3 (by decide)]
  have hi := inp.low
  have w1 := wrote64 s0 (p := args) (v := s.readU64 (arr + 8 * 3)) (by omega)
  have w2 := wrote64 (s0.writeU64 args (s.readU64 (arr + 8 * 3))) (p := args + 8) (v := amount) (by omega)
  have m0 : ((s0.writeU64 args (s.readU64 (arr + 8 * 3))).writeU64 (args + 8) amount).readU64 args = s.readU64 (arr + 8 * 3) :=
    (w2.r64 (by omega) (by omega)).trans (SvmState.readU64_writeU64_same ..)
  have m8 : ((s0.writeU64 args (s.readU64 (arr + 8 * 3))).writeU64 (args + 8) amount).readU64 (args + 8) = amount :=
    SvmState.readU64_writeU64_same ..
  have kept (i : UInt64) (l : i.toNat < 7) :
      ((s0.writeU64 args (s.readU64 (arr + 8 * 3))).writeU64 (args + 8) amount).readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := by
    have ei : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by
      have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
      have := inp.high
      rw [plus (by omega), e1]
    have := inp.high
    exact (w2.r64 (by omega) (by omega)).trans ((w1.r64 (by omega) (by omega)).trans (P i l))
  have spv : ((s0.writeU64 args (s.readU64 (arr + 8 * 3))).writeU64 (args + 8) amount).stackSp = args := w2.sp.trans (w1.sp.trans sp)
  have handled : settingOf ((s0.writeU64 args (s.readU64 (arr + 8 * 3))).writeU64 (args + 8) amount) = settingOf s :=
      (setting_ok al :)
  have high : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ((s0.writeU64 args (s.readU64 (arr + 8 * 3))).writeU64 (args + 8) amount).mem x = s.mem x := fun x l =>
    (w2.mem x (by omega)).trans ((w1.mem x (by omega)).trans (us.mem x (by omega)))
  have stack : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
      ((s0.writeU64 args (s.readU64 (arr + 8 * 3))).writeU64 (args + 8) amount).mem x = s.mem x := fun x l =>
    (w2.mem x (by omega)).trans ((w1.mem x (by omega)).trans (us.mem x l))
  generalize (s0.writeU64 args (s.readU64 (arr + 8 * 3))).writeU64 (args + 8) amount = v at m0 m8 kept spv handled high stack ⊢
  have before : Holds K W s v := holds_low handled high
  have steady0 : Steady K s v := steady_low handled high
  refine next_curve ?_
  rw [kept 4 (by decide)]
  have h := move_runs (K := K) (W := W) (token := s.readU64 (arr + 8 * 5)) (source := source) (dest := s.readU64 (arr + 8 * 4)) (curve := s.readU64 (arr + 8 * 0))
    (args := args) (s := v) (by rw [spv]; omega) (by rw [spv]; omega) (by rw [spv]; omega) a1 (m0.symm ▸ inp.acc 3 (by decide)) (inp.acc 4 (by decide))
    (inp.acc 0 (by decide))
    k1 (m0.symm ▸ sub 3 (by decide)) (sub 4 (by decide)) (sub 0 (by decide)) wa wb
  rw [m0, m8] at h
  rw [← List.append_nil (List.map _ (payment _))]
  refine .part (Makes.back h.1 steady0) fun x u ev => .next fun ph y1 q1 => .next fun bal y2 q2 => ?_
  obtain ⟨eph, e1⟩ := load8_ok.mp q1
  obtain rfl := e1.symm
  obtain rfl := (reads q2).symm
  obtain ⟨ran, holds, steady⟩ := h.2 x u ev
  have all : Holds K W s u := before.trans holds
  have acc0 := inp.acc 0 (by decide)
  have phase : u.readU8 (s.readU64 (arr + 8 * 0) + 88 + Crv.phase) = s.readU8 (s.readU64 (arr + 8 * 0) + 88 + Crv.phase) := by
    have x2 := acc0.2
    have at8 : (s.readU64 (arr + 8 * 0) + 88 + Crv.phase).toNat = (s.readU64 (arr + 8 * 0)).toNat + 88 + 8 := record_at acc0 (by decide)
    exact (all _ sh).1.mem _ (by unfold Inside; omega)
  have no : ¬ (ph == phaseGraduated && bal == 0) = true := by
    intro z
    rw [Bool.and_eq_true] at z
    exact p (by rw [← phase, ← eph]; exact eq_of_beq z.1)
  rw [ite_eq_right no]
  refine .done fun _ t k => ?_
  obtain rfl := (pure_ok.mp k).2.symm
  have rl := ran.low; have rr := ran.room
  rw [spv] at rl rr
  exact ⟨⟨fun x l h => (ran.mem x (by rw [spv]; omega) h).trans (stack x l), by omega, by omega⟩, all, steady0.trans steady⟩

/-- `sweep_pays` below, with the premise about the accounts as `Fenced`. -/
theorem sweep_within {arr program : UInt64} {s : SvmState} (inp : Input s arr 7) (room : 4096 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (p : s.readU8 (s.readU64 (arr + 8 * 0) + 88 + Crv.phase) ≠ phaseGraduated)
    (sh : Unwritten (Slots s arr 7) (At s arr sweepWrites) s (s.readU64 (arr + 8 * 0))) :
    let P := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let c := P 0 + 88
    Runs ((payment ⟨P 5, P 1, P 3, P 4, P 0, held s (P 1) - s.readU64 (c + Crv.reserve)⟩ ++
        payment ⟨P 5, P 2, P 3, P 4, P 0, held s (P 2) - keptFees s c⟩).map (Stable (Slots s arr 7) s))
      (fun t => IsQuoteMint s (P 3) ∧ IsTokenProgram s (P 5) ∧ Treasury s (P 4) ∧ readPubkey s (P 1 + 8) = readPubkey s (c + Crv.escrow) ∧
        readPubkey s (P 2 + 8) = readPubkey s (c + Crv.feeEscrow) ∧ s.readU64 (c + Crv.reserve) ≤ held s (P 1) ∧
        t.readU64 (c + Crv.reserve) = s.readU64 (c + Crv.reserve) ∧
        (keptFees s c).toNat = CurveRecord.kept s (P 0) ∧ owed s (P 0) ≤ (held s (P 2)).toNat ∧
        at_ t (P 0) Crv.buffer = at_ s (P 0) Crv.buffer ∧ at_ t (P 0) Crv.pot = at_ s (P 0) Crv.pot ∧
        at_ t (P 0) Crv.poolPart = at_ s (P 0) Crv.poolPart ∧ at_ t (P 0) Crv.protocol = 0 ∧ at_ t (P 0) Crv.ownerlessHeld = 0) (sweep arr program) s := by
  intro P c
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a0 := inp.acc 0 (by decide)
  have nc : Near s c := (near a0 top).2
  have c88 : c.toNat = (P 0).toNat + 88 := plus (p := P 0) (n := 88) (by have := a0.2; change (P 0).toNat < 2 ^ 62 at this; simp; omega)
  unfold sweep
  simp only [List.map_append]
  refine .next fun _ t0 e0 => ?_
  have pinned : IsQuoteMint s (P 3) ∧ IsTokenProgram s (P 5) := by
    have h := e0
    unfold sweepAccounts at h
    iterate 5
      obtain ⟨_, _, a1, h⟩ := bind_ok.mp h
      obtain ⟨rfl, q⟩ := load64_ok.mp a1
      obtain rfl := q.symm
      obtain ⟨_, _, a2, h⟩ := bind_ok.mp h
      obtain rfl := (reads a2).symm
    obtain ⟨_, _, a1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, q⟩ := load64_ok.mp a1
    obtain rfl := q.symm
    obtain ⟨_, _, a2, h⟩ := bind_ok.mp h
    obtain ⟨q, quote⟩ := quote_required a2
    obtain rfl := q.symm
    obtain ⟨_, _, a1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, q⟩ := load64_ok.mp a1
    obtain rfl := q.symm
    exact ⟨quote, (token_required h).2⟩
  obtain rfl := (reads e0).symm
  refine next_curve <| .next fun cv t1 e1 => ?_
  obtain ⟨rfl, us, -⟩ := curve_ok e1 (by omega)
  have acct (i : UInt64) (l : i.toNat < 7) : t1.readU64 (arr + 8 * i) = P i := inp.same us.ran i l
  have h1 : settingOf t1 = settingOf s := setting_ok e1
  refine .next fun ph t2 e2 => ?_
  obtain ⟨eph, q⟩ := load8_ok.mp e2
  obtain rfl := q.symm
  refine next_require fun _ => ?_
  refine next_curve <| next_curve <| .next fun _ t3 e3 => ?_
  obtain ⟨q, treasury⟩ := treasury_ok e3
  obtain rfl := q.symm
  rw [acct 4 (by decide)] at treasury
  have treasury' : Treasury s (P 4) := by
    have a4 := inp.acc 4 (by decide)
    have n4 : Near s (P 4) := (near a4 top).1
    have at' (o : UInt64) (l : o.toNat ≤ 4096) : t1.readU64 (P 4 + o) = s.readU64 (P 4 + o) := us.word n4 l
    have o0 : P 4 + 88 + Tok.owner = P 4 + 120 := by rw [UInt64.add_assoc]; rfl
    have o1 : P 4 + 120 + 8 = P 4 + 128 := by rw [UInt64.add_assoc]; rfl
    have o2 : P 4 + 120 + 16 = P 4 + 136 := by rw [UInt64.add_assoc]; rfl
    have o3 : P 4 + 120 + 24 = P 4 + 144 := by rw [UInt64.add_assoc]; rfl
    unfold Treasury at treasury ⊢
    rw [o0, o1, o2, o3] at treasury ⊢
    rw [at' 120 (by decide), at' 128 (by decide), at' 136 (by decide), at' 144 (by decide)] at treasury
    exact treasury
  refine next_curve <| .next fun _ t4 e4 => ?_
  obtain ⟨q, escrowKey⟩ := key_required e4
  obtain rfl := q.symm
  refine next_curve <| .next fun _ t5 e5 => ?_
  obtain ⟨q, feeKey⟩ := key_required e5
  obtain rfl := q.symm
  refine next_curve <| .next fun _ t6 e6 => ?_
  obtain rfl := (reads e6).symm
  have keys : readPubkey s (P 1 + 8) = readPubkey s (c + Crv.escrow) ∧ readPubkey s (P 2 + 8) = readPubkey s (c + Crv.feeEscrow) := by
    have n1 : Near s (P 1) := (near (inp.acc 1 (by decide)) top).1
    have n2 : Near s (P 2) := (near (inp.acc 2 (by decide)) top).1
    rw [acct 1 (by decide), us.name n1 (by decide), us.name nc (by decide)] at escrowKey
    rw [acct 2 (by decide), us.name n2 (by decide), us.name nc (by decide)] at feeKey
    exact ⟨escrowKey, feeKey⟩
  refine next_curve <| next_curve ?_
  rw [acct 1 (by decide), acct 2 (by decide)]
  have p1 : t1.readU8 (c + Crv.phase) ≠ phaseGraduated := by rw [us.byte nc (show Crv.phase.toNat ≤ 4096 by decide)]; exact p
  refine .next fun lives t7 e7 => ?_
  obtain ⟨el, q⟩ := lives_ok e7 p1
  obtain rfl := q.symm
  subst el
  refine .next fun lives t8 e8 => ?_
  obtain ⟨el, q⟩ := lives_ok e8 p1
  obtain rfl := q.symm
  subst el
  refine .next fun plan t9 al => ?_
  have r1 := us.room; have l1 := us.low
  obtain ⟨e, sp, us'⟩ := alloc_ok al (by decide) (by show 24 ≤ t1.stackSp.toNat; omega)
  change plan.toNat + 24 = t1.stackSp.toNat at e
  have both := us.trans us'
  have at4 (o : UInt64) (l : o.toNat ≤ 24) : (plan + o).toNat = plan.toNat + o.toNat := plus (by omega)
  have q0 : (plan + Plan.reserveOut).toNat = plan.toNat := by rw [at4 Plan.reserveOut (by decide)]; rfl
  have q16 : (plan + Plan.feeSurplus).toNat = plan.toNat + 16 := at4 16 (by decide)
  refine .next fun _ u1 k1 => .next fun _ u2 k2 => ?_
  obtain rfl := store64_ok.mp k1
  obtain rfl := store64_ok.mp k2
  have w1 := wrote64 t9 (p := plan + Plan.reserveOut) (v := 0) (by omega)
  have w2 := wrote64 (t9.writeU64 (plan + Plan.reserveOut) 0) (p := plan + Plan.feeSurplus) (v := 0) (by omega)
  have cleared : Uses 200 s ((t9.writeU64 (plan + Plan.reserveOut) 0).writeU64 (plan + Plan.feeSurplus) 0) := by
    refine ⟨fun x l => ?_, ?_, ?_, ?_⟩
    · exact (w2.mem x (by omega)).trans ((w1.mem x (by omega)).trans (both.mem x l))
    · rw [w2.sp, w1.sp]; exact both.low
    · rw [w2.sp, w1.sp]; have := both.room; have : Plan.block.toNat = 24 := rfl; omega
    · exact w2.calls.trans (w1.calls.trans both.calls)
  have sp3 : ((t9.writeU64 (plan + Plan.reserveOut) 0).writeU64 (plan + Plan.feeSurplus) 0).stackSp = plan :=
    w2.sp.trans (w1.sp.trans sp)
  have h3 : settingOf ((t9.writeU64 (plan + Plan.reserveOut) 0).writeU64 (plan + Plan.feeSurplus) 0)
      = settingOf s := ((setting_ok al).trans h1 :)
  generalize (t9.writeU64 (plan + Plan.reserveOut) 0).writeU64 (plan + Plan.feeSurplus) 0 = v
    at cleared sp3 h3 ⊢
  rw [ite_eq_left (rfl : true = true)]
  refine .next fun _ v1 m1 => ?_
  rw [ite_eq_left (rfl : true = true)]
  refine .next fun _ v2 m2 => ?_
  obtain ⟨first, covered⟩ := plan_reserve m1
  have rsv : held v (P 1) - v.readU64 (c + Crv.reserve) = held s (P 1) - s.readU64 (c + Crv.reserve) := by
    have n1 : Near s (P 1) := (near (inp.acc 1 (by decide)) top).1
    have e1 : P 1 + 88 + Tok.amount = P 1 + 152 := by rw [UInt64.add_assoc]; rfl
    unfold held
    rw [e1, cleared.word n1 (show (152 : UInt64).toNat ≤ 4096 by decide), cleared.word nc (show Crv.reserve.toNat ≤ 4096 by decide)]
  rw [rsv] at first
  have enough : s.readU64 (c + Crv.reserve) ≤ held s (P 1) := by
    have n1 : Near s (P 1) := (near (inp.acc 1 (by decide)) top).1
    have e1 : P 1 + 88 + Tok.amount = P 1 + 152 := by rw [UInt64.add_assoc]; rfl
    unfold held at covered ⊢
    rw [e1] at covered ⊢
    rwa [cleared.word n1 (show (152 : UInt64).toNat ≤ 4096 by decide), cleared.word nc (show Crv.reserve.toNat ≤ 4096 by decide)] at covered
  have wf := wrote64 v (p := plan + Plan.reserveOut) (v := held s (P 1) - s.readU64 (c + Crv.reserve)) (by omega)
  rw [← first] at wf
  have out1 : v1.readU64 (plan + Plan.reserveOut) = held s (P 1) - s.readU64 (c + Crv.reserve) := by
    rw [first]; exact SvmState.readU64_writeU64_same ..
  have sp_1 : v1.stackSp = plan := wf.sp.trans sp3
  have up : Uses 200 s v1 := cleared.wrote (wf.wide (a := plan.toNat) (n := 8) (by omega) (by omega)) (by omega)
  have p2 : v1.readU8 (c + Crv.phase) ≠ phaseGraduated := by rw [up.byte nc (show Crv.phase.toNat ≤ 4096 by decide)]; exact p
  obtain ⟨feeOut, reserveOut, wp, keptNat, coveredFees⟩ := plan_fees (x := P 0) m2 (by omega)
  have fees : held v1 (P 2) - keptFees v1 c = held s (P 2) - keptFees s c := by
    have n2 : Near s (P 2) := (near (inp.acc 2 (by decide)) top).1
    have e2 : P 2 + 88 + Tok.amount = P 2 + 152 := by rw [UInt64.add_assoc]; rfl
    unfold held keptFees
    rw [e2, up.word n2 (show (152 : UInt64).toNat ≤ 4096 by decide), up.word nc (show Crv.buffer.toNat ≤ 4096 by decide),
      up.word nc (show Crv.pot.toNat ≤ 4096 by decide), up.word nc (show Crv.poolPart.toNat ≤ 4096 by decide)]
  have sameUp : SameBooks s v1 (P 0) := books_used nc up
  have counted : (keptFees s c).toNat = CurveRecord.kept s (P 0) ∧ owed s (P 0) ≤ (held s (P 2)).toNat := by
    have n2 : Near s (P 2) := (near (inp.acc 2 (by decide)) top).1
    have e2 : P 2 + 88 + Tok.amount = P 2 + 152 := by rw [UInt64.add_assoc]; rfl
    have k := sameUp.counters
    refine ⟨?_, ?_⟩
    · unfold keptFees CurveRecord.kept at_ at *
      rw [k.buffer, k.pot, k.poolPart] at keptNat
      exact keptNat
    · rw [← k.owed]
      unfold held at coveredFees ⊢
      rw [e2] at coveredFees ⊢
      rwa [up.word n2 (show (152 : UInt64).toNat ≤ 4096 by decide)] at coveredFees
  rw [fees] at feeOut
  rw [out1] at reserveOut
  have u2 : Uses 200 s v2 := up.wrote wp (by omega)
  have sp_2 : v2.stackSp = plan := wp.sp.trans sp_1
  have h4 : settingOf v2 = settingOf s := (setting_ok m2).trans ((setting_ok m1).trans h3)
  rw [ite_eq_left (rfl : true = true)]
  refine .next fun amount v3 m3 => ?_
  obtain ⟨am, q⟩ := load64_ok.mp m3
  obtain rfl := q.symm
  rw [reserveOut] at am
  subst am
  have acc2 (y : SvmState) (r : Ran 200 s y) (i : UInt64) (l : i.toNat < 7) : y.readU64 (arr + 8 * i) = P i := inp.same r i l
  have sh2 : Unwritten (Slots s arr 7) (At s arr sweepWrites) v2 (P 0) := (holds_uses u2 h4 top _ sh).2
  have p3 : v2.readU8 (c + Crv.phase) ≠ phaseGraduated := by rw [u2.byte nc (show Crv.phase.toNat ≤ 4096 by decide)]; exact p
  have i2 := inp.keep u2.ran
  have steady2 : Steady (Slots s arr 7) s v2 := steady_uses u2 h4 top
  have one := sweep_escrow (K := Slots s arr 7) (W := At s arr sweepWrites) (arr := arr) (source := P 1) (amount := held s (P 1) - s.readU64 (c + Crv.reserve)) (s := v2) i2
    (by rw [sp_2]; omega) (by rw [sp_2]; omega) (inp.acc 1 (by decide))
    (by rw [acc2 v2 u2.ran 0 (by decide)]; exact p3) (by rw [acc2 v2 u2.ran 0 (by decide)]; exact sh2)
    (fun i l => ⟨i, l, acc2 v2 u2.ran i l⟩) ⟨1, by decide, rfl⟩ ⟨1, by decide, rfl⟩ ⟨4, by decide, acc2 v2 u2.ran 4 (by decide)⟩
  rw [acc2 v2 u2.ran 0 (by decide), acc2 v2 u2.ran 3 (by decide), acc2 v2 u2.ran 4 (by decide), acc2 v2 u2.ran 5 (by decide)] at one
  refine .part (Makes.back one.1 steady2) fun x w1' ev => ?_
  obtain ⟨ran1, holds1, steady1⟩ := one.2 x w1' ev
  rw [ite_eq_left (rfl : true = true)]
  refine .next fun amount w2' m4 => ?_
  obtain ⟨am, q⟩ := load64_ok.mp m4
  obtain rfl := q.symm
  have stillFee : w1'.readU64 (plan + Plan.feeOut) = held s (P 2) - keptFees s c := by
    have q8 : (plan + Plan.feeOut).toNat = plan.toNat + 8 := at4 8 (by decide)
    exact (ran1.r64 (by rw [sp_2]; omega) (by omega)).trans feeOut
  rw [stillFee] at am
  subst am
  have ran : Ran 1224 s w1' := u2.ran.trans ran1
  have all : Holds (Slots s arr 7) (At s arr sweepWrites) s w1' := (holds_uses u2 h4 top).trans holds1
  have sh3 : Unwritten (Slots s arr 7) (At s arr sweepWrites) w1' (P 0) := (all _ sh).2
  have p4 : w1'.readU8 (c + Crv.phase) ≠ phaseGraduated := by
    have x2 : (s.readU64 (arr + 8 * 0)).toNat < 2 ^ 62 := a0.2
    have at8 : (c + Crv.phase).toNat = (s.readU64 (arr + 8 * 0)).toNat + 88 + 8 := record_at a0 (by decide)
    have e : w1'.readU8 (c + Crv.phase) = s.readU8 (c + Crv.phase) := (all _ sh).1.mem _ (by unfold Inside; omega)
    rw [e]; exact p
  have rl := ran.low; have rr := ran.room
  have rl1 := ran1.low
  have i3 := inp.keep ran
  have steady3 : Steady (Slots s arr 7) s w1' := steady2.trans steady1
  have two := sweep_escrow (K := Slots s arr 7) (W := At s arr sweepWrites) (arr := arr) (source := P 2) (amount := held s (P 2) - keptFees s c) (s := w1') i3
    (by have := ran1.room; rw [sp_2] at this; omega) (by rw [sp_2] at rl1; omega) (inp.acc 2 (by decide))
    (by rw [inp.same ran 0 (by decide)]; exact p4) (by rw [inp.same ran 0 (by decide)]; exact sh3)
    (fun i l => ⟨i, l, inp.same ran i l⟩) ⟨2, by decide, rfl⟩ ⟨2, by decide, rfl⟩ ⟨4, by decide, inp.same ran 4 (by decide)⟩
  rw [inp.same ran 0 (by decide), inp.same ran 3 (by decide), inp.same ran 4 (by decide), inp.same ran 5 (by decide)] at two
  rw [← List.append_nil (List.map _ (payment ⟨P 5, P 2, P 3, P 4, P 0, held s (P 2) - keptFees s c⟩))]
  refine .part (Makes.back two.1 steady3) fun x w3' ev2 => .done fun _ t k =>
    ?_
  obtain ⟨-, holds2, -⟩ := two.2 x w3' ev2
  have total : Holds (Slots s arr 7) (At s arr sweepWrites) s w3' := all.trans holds2
  have stay : SameBooks s w3' (P 0) := books_stay a0 (total _ sh).1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := CurveRecord.sweep_recorded a0 k
  have k0 := stay.counters
  exact ⟨pinned.1, pinned.2, treasury', keys.1, keys.2, enough, b6.trans stay.reserve, counted.1, counted.2,
    b1.trans (congrArg UInt64.toNat k0.buffer), b2.trans (congrArg UInt64.toNat k0.pot), b3.trans (congrArg UInt64.toNat k0.poolPart), b4, b5⟩

/-- **A sale.** `sell` orders the burn of the shares named in the instruction with the signature of the seller, the payment of
    the net amount out of the curve's escrow to the quote account given, that of the fee into the fee escrow, and the payment
    of the seller's part of the pot out of the fee escrow to the same quote account, and calls nothing else. What the Token program does with the balances is not part of it. It
    succeeds only if the seller signed, the pool is filling and both payments together reach the minimum of the instruction.
    The share mint and both escrows are the pool's own. The fee is at most the pool's stored rate on the amount, rounded
    up to the next atom, and payment and fee add up to the amount. The quote account is the one the instruction names
    (`PayoutAccount`): the program does not require the seller to own it.

    If the accounts are `Spaced` and have their `Lengths` for the same `room`, two things more hold. At each call every
    account still has the address it had at the start (`Stable`). And if the curve account's key is none of the keys of
    the accounts that the calls may write, a successful run lowers the recorded reserve by exactly the amount, and the counters
    of the fee escrow follow the payments (`SaleBooks`): they grow by the fee and fall by the seller's part. The last statement
    asks that the carry is a remainder and that no more shares exist than the curve issued. -/
theorem sell_pays {arr data program : UInt64} {s : SvmState} (inp : Input s arr 9) (d : Near s data) (room : 4096 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) :
    let P := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let c := P 1 + 88
    let shares := s.readU64 (data + 1)
    let out := saleOut (s.readU8 (c + Crv.kind)) shares (s.readU64 (P 2 + 88 + Mint.supply)) (s.readU64 (c + Crv.reserve))
      (s.readU64 (c + Crv.virtualQuote)) (s.readU64 (c + Crv.virtualShares))
    let fee := saleFee out (s.readU64 (c + Crv.feeBps))
    let supply := s.readU64 (P 2 + 88 + Mint.supply)
    let part := if CurveRecord.Fair s (P 1) then 0 else
      CurveRecord.partAmount (CurveRecord.potAfter s (P 1) fee) shares supply (issuedOf s (P 1))
    Runs ((sale P shares (out - fee) fee part).map (Stable (Slots s arr 9) s))
      (fun t => s.readU8 (P 0 + 1) ≠ 0 ∧ IsQuoteMint s (P 4) ∧ IsTokenProgram s (P 8) ∧
        ((out - fee).toNat + part.toNat = 0 → s.readU8 (data + 17) = ACCEPT_ZERO) ∧
        (s.readU64 (data + 9)).toNat ≤ (out - fee).toNat + part.toNat ∧ out ≤ s.readU64 (c + Crv.reserve) ∧
        s.readU8 (c + Crv.phase) = phaseOpen ∧ PoolAccounts s P c ∧ PayoutAccount s (P 6) (P 4 + 8) (P 1 + 8) ∧
        fee.toNat ≤ (out.toNat * (s.readU64 (c + Crv.feeBps)).toNat + 9999) / 10000 ∧ (out - fee).toNat + fee.toNat = out.toNat ∧
        ∀ room, Spaced room s arr 9 → Lengths room s arr 9 → KeyApart s arr 1 tradeWrites →
          (t.readU64 (c + Crv.reserve)).toNat + out.toNat = (s.readU64 (c + Crv.reserve)).toNat ∧
          (Remainder s (P 1) → supply.toNat ≤ (issuedOf s (P 1)).toNat → CurveRecord.SaleBooks s t (P 1) shares supply fee part))
      (sell arr data program) s := by
  intro P c shares out fee supply part
  have plain := sell_within (program := program) inp d room top
  refine ⟨plain.1, fun a t run => ?_⟩
  obtain ⟨g0, gq, gt, gz, g1, g2, g3, g4, g5, g6, g7, last⟩ := plain.2 a t run
  refine ⟨g0, gq, gt, gz, g1, g2, g3, g4, g5, g6, g7, fun big spaced lens keys => last (unwritten_slot inp spaced lens (by decide)
      trade_small keys)⟩


/-- **A purchase.** `buy` orders the transfer of the price into the curve's escrow and of fee and entry into the fee escrow out of the
    buyer's quote account and the mint of the shares to the account given, and calls nothing else. What the Token program does
    with the balances is not part of it. It succeeds only if the buyer
    signed, the pool is filling and the shares reach the minimum of the instruction. The share mint and both escrows are
    the pool's own, the fee is the pool's stored rate on the price rounded up to the next atom, the entry is the part of the
    pot that belongs to as many shares, rounded up, and price, fee and entry together do not exceed the maximum of the
    instruction.

    If the accounts are `Spaced` and have their `Lengths` for the same `room`, two things more hold. At each call every
    account still has the address it had at the start (`Stable`). And if the curve account's key is none of the keys of
    the accounts that the calls may write, a successful run raises the recorded reserve by exactly the price, and the counters
    of the fee escrow by exactly fee and entry (`BuyBooks`). -/
theorem buy_pays {arr data program : UInt64} {s : SvmState} (inp : Input s arr 10) (d : Near s data) (room : 2048 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (beside : data.toNat + 35 ≤ (s.readU64 (arr + 8 * 1)).toNat ∨ (s.readU64 (arr + 8 * 1)).toNat + extent ≤ data.toNat) :
    let P := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let c := P 1 + 88
    let bps := s.readU64 (c + Crv.feeBps)
    let net := min (s.readU64 (data + 1)) (s.readU64 (c + Crv.target) - s.readU64 (c + Crv.reserve))
    let minted := mintedAmount (s.readU8 (c + Crv.kind)) net (s.readU64 (c + Crv.virtualShares)) (s.readU64 (c + Crv.virtualQuote))
    let fee := UInt64.ofNat ((net.toNat * bps.toNat + BPS.toNat - 1) / BPS.toNat)
    let entry := CurveRecord.entryAmount s (P 1) minted
    Runs ((purchase P net (fee + entry) minted).map (Stable (Slots s arr 10) s))
      (fun t => s.readU8 (P 0 + 1) ≠ 0 ∧ IsQuoteMint s (P 4) ∧ IsTokenProgram s (P 8) ∧ s.readU8 (c + Crv.phase) = phaseOpen ∧ s.readU64 (data + 17) ≤ minted ∧
        PoolAccounts s P c ∧ fee.toNat = (net.toNat * bps.toNat + 9999) / 10000 ∧
        (issuedOf s (P 1) ≠ 0 → entry.toNat = (at_ s (P 1) Crv.pot * minted.toNat + (issuedOf s (P 1)).toNat - 1) / (issuedOf s (P 1)).toNat) ∧
        (fee + entry).toNat = fee.toNat + entry.toNat ∧ net.toNat + (fee.toNat + entry.toNat) ≤ (s.readU64 (data + 9)).toNat ∧
        ∀ room, Spaced room s arr 10 → Lengths room s arr 10 → KeyApart s arr 1 tradeWrites →
          (t.readU64 (c + Crv.reserve)).toNat = (s.readU64 (c + Crv.reserve)).toNat + net.toNat ∧
          (Remainder s (P 1) → CurveRecord.BuyBooks s t (P 1) entry fee))
      (buy arr data program) s := by
  intro P c bps net minted fee entry
  have plain := buy_within (program := program) inp d room top beside
  refine ⟨plain.1, fun a t run => ?_⟩
  obtain ⟨g0, gq, gt, g1, g2, g3, g4, g5, g6, g7, last⟩ := plain.2 a t run
  refine ⟨g0, gq, gt, g1, g2, g3, g4, g5, g6, g7, fun big spaced lens keys =>
    last (unwritten_slot inp spaced lens (by decide) (fun j m => by have := trade_small j m; omega) keys)⟩


/-- **A recovery reset.** It works only on an open pool of which no share exists, and orders at most one payment: the
    remaining reserve from the pool's escrow into the pool's own fee escrow, and nothing if that is zero. If the
    accounts are `Spaced` and have their `Lengths` for the same `room`, every account still has the address it had at the
    start when a call is made (`Stable`), and if the curve account's key is that of neither escrow, the counters of the fee
    escrow grow by exactly that reserve. -/
theorem reset_pays {arr program : UInt64} {s : SvmState} (inp : Input s arr 6) (room : 1024 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) :
    let P := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let c := P 0 + 88
    Runs ((payment ⟨P 5, P 2, P 4, P 3, P 0, s.readU64 (c + Crv.reserve)⟩).map (Stable (Slots s arr 6) s))
      (fun t => s.readU8 (c + Crv.phase) = phaseOpen ∧ s.readU64 (P 1 + 88 + Mint.supply) = 0 ∧
        readPubkey s (P 1 + 8) = readPubkey s (c + Crv.shareMint) ∧ readPubkey s (P 2 + 8) = readPubkey s (c + Crv.escrow) ∧
        readPubkey s (P 3 + 8) = readPubkey s (c + Crv.feeEscrow) ∧ IsQuoteMint s (P 4) ∧ IsTokenProgram s (P 5) ∧
        t.readU64 (c + Crv.reserve) = 0 ∧ at_ t (P 0) Crv.pot = 0 ∧
        ∀ room, Spaced room s arr 6 → Lengths room s arr 6 → KeyApart s arr 0 resetWrites →
          owed t (P 0) = owed s (P 0) + (s.readU64 (c + Crv.reserve)).toNat ∧
          (s.readU8 (c + Crv.overtaken) = 0 → at_ t (P 0) Crv.buffer = at_ s (P 0) Crv.buffer))
      (recoveryReset arr program) s := by
  intro P c
  have plain := reset_within (program := program) inp room top
  refine ⟨plain.1, fun a t run => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, last⟩ := plain.2 a t run
  exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, fun big spaced lens keys =>
    last (unwritten_slot inp spaced lens (by decide) (by simp [resetWrites]) keys)⟩


/-- **A sweep** of a curve that has not graduated, if it succeeds, orders at most two payments, both to an account of the
    treasury: out of the reserve escrow what it holds above the recorded reserve, and out of the fee escrow all but
    buffer, pot and part of the pool. It needs no signature, it leaves the recorded reserve and these three counters as they
    are, and it passes only if the escrow holds all that the record counts. The accounts are
    `Spaced` and have their `Lengths`, and the curve account's key is neither that of an escrow nor that of the account paid:
    the sweep reads the phase again after each payment, and would close an escrow if a call could change it. -/
theorem sweep_pays {arr program : UInt64} {s : SvmState} (inp : Input s arr 7) (room : 4096 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (p : s.readU8 (s.readU64 (arr + 8 * 0) + 88 + Crv.phase) ≠ phaseGraduated)
    {big : UInt64 → Nat} (spaced : Spaced big s arr 7) (lens : Lengths big s arr 7)
    (keys : KeyApart s arr 0 sweepWrites) {u : Unit} {t : SvmState} (run : sweep arr program s = .ok u t) :
    let P := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let c := P 0 + 88
    Makes ((payment ⟨P 5, P 1, P 3, P 4, P 0, held s (P 1) - s.readU64 (c + Crv.reserve)⟩ ++
        payment ⟨P 5, P 2, P 3, P 4, P 0, held s (P 2) - keptFees s c⟩).map (Kept (Slots s arr 7) s)) (sweep arr program) s ∧
      IsQuoteMint s (P 3) ∧ IsTokenProgram s (P 5) ∧ Treasury s (P 4) ∧ readPubkey s (P 1 + 8) = readPubkey s (c + Crv.escrow) ∧
        readPubkey s (P 2 + 8) = readPubkey s (c + Crv.feeEscrow) ∧ s.readU64 (c + Crv.reserve) ≤ held s (P 1) ∧
        t.readU64 (c + Crv.reserve) = s.readU64 (c + Crv.reserve) ∧
        (keptFees s c).toNat = CurveRecord.kept s (P 0) ∧ owed s (P 0) ≤ (held s (P 2)).toNat ∧
        at_ t (P 0) Crv.buffer = at_ s (P 0) Crv.buffer ∧ at_ t (P 0) Crv.pot = at_ s (P 0) Crv.pot ∧
        at_ t (P 0) Crv.poolPart = at_ s (P 0) Crv.poolPart ∧ at_ t (P 0) Crv.protocol = 0 ∧ at_ t (P 0) Crv.ownerlessHeld = 0 := by
  intro P c
  have there := sweep_within (program := program) inp room top p (unwritten_slot inp spaced lens (by decide) (by simp [sweepWrites])
      keys)
  exact ⟨Makes.rebase (fun _ _ _ q => ⟨q.1, q.2 ⟨big, housed_slots inp spaced lens⟩⟩) there.1, there.2 u t run⟩

/-! ### HandoverV1: only a full curve -/

instance (a : UInt64) : Reads (handoverAccounts a) := by only_reads [handoverAccounts]
instance (a : UInt64) : Silent (handoverAccounts a) := by silent [handoverAccounts]

/-- **A handover needs a full curve.** `handover` succeeds only if the recorded reserve equals the target. While a pool
    fills, no successful handover exists, so it orders nothing out of the reserve. -/
theorem handover_full {arr data program : UInt64} {s t : SvmState} {u : Unit} (inp : Input s arr 15) (room : 512 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (h : handover arr data program s = .ok u t) :
    s.readU64 (s.readU64 (arr + 8 * 0) + 88 + Crv.reserve) = s.readU64 (s.readU64 (arr + 8 * 0) + 88 + Crv.target) := by
  have a0 := inp.acc 0 (by decide)
  have nc : Near s (s.readU64 (arr + 8 * 0) + 88) := (near a0 top).2
  unfold handover at h
  obtain ⟨_, x0, e0, h⟩ := bind_ok.mp h
  obtain rfl := (reads e0).symm
  obtain ⟨_, x1, e1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := load64_ok.mp e1
  obtain ⟨cv, x2, e2, h⟩ := bind_ok.mp h
  obtain ⟨rfl, us, -⟩ := curve_ok e2 (by omega)
  obtain ⟨_, x3, e3, h⟩ := bind_ok.mp h
  obtain rfl := (reads e3).symm
  obtain ⟨_, x4, e4, h⟩ := bind_ok.mp h
  obtain rfl := (reads e4).symm
  obtain ⟨_, x5, e5, h⟩ := bind_ok.mp h
  obtain rfl := (reads e5).symm
  obtain ⟨_, x6, e6, h⟩ := bind_ok.mp h
  obtain rfl := (reads e6).symm
  obtain ⟨_, x7, e7, h⟩ := bind_ok.mp h
  obtain rfl := (reads e7).symm
  obtain ⟨_, x8, e8, h⟩ := bind_ok.mp h
  obtain rfl := (reads e8).symm
  obtain ⟨_, x9, e9, -⟩ := bind_ok.mp h
  unfold handoverChecks at e9
  obtain ⟨_, y1, q1, e9⟩ := bind_ok.mp e9
  obtain ⟨rfl, rfl⟩ := load8_ok.mp q1
  obtain ⟨_, y2, q2, e9⟩ := bind_ok.mp e9
  obtain ⟨rfl, rfl⟩ := load64_ok.mp q2
  obtain ⟨_, y3, q3, e9⟩ := bind_ok.mp e9
  obtain ⟨rfl, rfl⟩ := load64_ok.mp q3
  obtain ⟨_, y4, q4, -⟩ := bind_ok.mp e9
  obtain ⟨good, -⟩ := require_ok.mp q4
  simp only [Bool.and_eq_true, beq_iff_eq] at good
  have full := good.2
  rwa [us.word nc (show Crv.reserve.toNat ≤ 4096 by decide), us.word nc (show Crv.target.toNat ≤ 4096 by decide)] at full

end PerpUpG0004.CurveHandlers
