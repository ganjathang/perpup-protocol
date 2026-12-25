/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What an instruction of the Curve makes other programs do. Every theorem is about the function that the program calls,
  for every state of the memory and for every behaviour of the called programs.
-/
import PerpUpG0004.Curve.Handover
import PerpUpG0003.Orders
import PerpUpG0003.Payment
import PerpUpG0004.CallFrame
import LeanSVM.Verify.DslArith

namespace PerpUpG0004.CurveHandlers

open LeanSVM LeanSVM.CPI LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.DslArith PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Curve
open PerpUpG0004.CallFrame (Within within_guarded RunFits Fitting Spaced call_outside call_accepted)

/-! ### Steps that change nothing -/

instance (p : UInt64) : Reads (rawLoadU8 p) := ⟨fun _ _ _ h => by simp [rawLoadU8] at h; exact h.2.symm⟩
instance (p : UInt64) : Reads (rawLoadU64 p) := ⟨fun _ _ _ h => (raw64_ok.mp h).2⟩
instance (p o : UInt64) (v : UInt16) : Silent (storeU16 p o v) :=
  { blind := fun _ _ => by simp only [storeU16, rawStoreU16, SvmState.writeU16, SvmState.writeU8, outcome]
    still := fun _ _ _ h => by cases h; rfl }
instance (a b d : UInt64) : Reads (mulDiv64 a b d) := ⟨fun _ _ _ h => ((mulDiv64_ok_iff ..).mp h).2.2⟩
instance (a b d : UInt64) : Silent (mulDiv64 a b d) :=
  ⟨fun _ _ => by rw [mulDiv64_eval, mulDiv64_eval]; split <;> rfl, fun _ _ _ h => by rw [((mulDiv64_ok_iff ..).mp h).2.2]⟩
instance (a b d : UInt64) : Silent (mulDiv64Ceil a b d) :=
  ⟨fun _ _ => by rw [mulDiv64Ceil_eval, mulDiv64Ceil_eval]; split <;> rfl, fun _ _ _ h => by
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

/-! ### What a call leaves alone

  Nothing is assumed about what a called program writes: a successful call changes bytes only inside the windows that the
  runtime gives it (`CallFrame.call_outside`). What stays is a premise about the size of these windows (`Fenced`) and one
  about the keys of the accounts (`Unwritten`). -/

/-- The record of a pool account at `x`: its address, owner, length and data, everything but the lamports, as far as the
    record of this program reaches. Nothing beyond it, such as the room for growth, is meant. -/
def Record (x a : UInt64) : Prop :=
  x.toNat ≤ a.toNat ∧ a.toNat < x.toNat + 88 + curveSize.toNat ∧ ¬ (x.toNat + 72 ≤ a.toNat ∧ a.toNat < x.toNat + 80)

/-- The bytes of the address of the account at `y`. -/
def AddressOf (y a : UInt64) : Prop := y.toNat + 8 ≤ a.toNat ∧ a.toNat < y.toNat + 40

/-- For some `room`, the accounts of `K` are one and the same or lie beside each other, and the called programs of `s` are
    `Within` it. The second part speaks of every call that could be made; the theorems about whole instructions ask it of
    their run only (`Roomy`). -/
def Fenced (K : UInt64 → Prop) (s : SvmState) : Prop :=
  ∃ room : UInt64 → Nat, (∀ y x, K y → K x → CallFrame.Beside room y x) ∧ Within room s

theorem Fenced.of {K : UInt64 → Prop} {s t : SvmState} (h : Fenced K s) (e : t.cpiHandler = s.cpiHandler) : Fenced K t := by
  obtain ⟨room, beside, within⟩ := h
  exact ⟨room, beside, within.of e⟩

/-- The account at `x` is one of `K`, the calls are `Fenced`, and the key of `x` is none of the keys of the accounts of `W`,
    which are those that the calls may write. The account may well be named by the calls as read only. -/
structure Unwritten (K W : UInt64 → Prop) (s : SvmState) (x : UInt64) : Prop where
  fence : Fenced K s
  mine : K x
  accounts : ∀ y, K y → Account y
  listed : ∀ y, W y → K y
  other : ∀ y, W y → readPubkey s (x + 8) ≠ readPubkey s (y + 8)

theorem Unwritten.account {K W : UInt64 → Prop} {s : SvmState} {x : UInt64} (h : Unwritten K W s x) : Account x := h.accounts x h.mine

/-- No other program changed the record of the account at `x`, and the called programs are the same. -/
structure Stays (x : UInt64) (s t : SvmState) : Prop where
  mem : ∀ a : UInt64, Record x a → t.mem a = s.mem a
  handler : t.cpiHandler = s.cpiHandler

/-- From `s` to `t` every unwritten pool record keeps its bytes. -/
def Holds (K W : UInt64 → Prop) (s t : SvmState) : Prop :=
  ∀ x, Unwritten K W s x → Stays x s t ∧ Unwritten K W t x

theorem Holds.refl (K W : UInt64 → Prop) (s : SvmState) : Holds K W s s := fun _ h => ⟨⟨fun _ _ => rfl, rfl⟩, h⟩

theorem Holds.trans {K W : UInt64 → Prop} {s t u : SvmState} (a : Holds K W s t) (b : Holds K W t u) : Holds K W s u := fun x h =>
  let p := a x h
  let q := b x p.2
  ⟨⟨fun y r => (q.1.mem y r).trans (p.1.mem y r), q.1.handler.trans p.1.handler⟩, q.2⟩

theorem record_size : curveSize.toNat = 576 := rfl

theorem address_same {s t : SvmState} {y : UInt64} (acc : Account y) (same : ∀ a, AddressOf y a → t.mem a = s.mem a) :
    readPubkey t (y + 8) = readPubkey s (y + 8) := by
  have big := acc.2
  have e8 : (y + 8).toNat = y.toNat + 8 := plus (by simp; omega)
  exact key_same (by omega) fun a l r => same a ⟨by omega, by omega⟩

/-- The same called programs, and the same addresses of the accounts. -/
theorem Unwritten.moved {K W : UInt64 → Prop} {s t : SvmState} {x : UInt64} (h : Unwritten K W s x) (e : t.cpiHandler = s.cpiHandler)
    (same : ∀ y, K y → ∀ a, AddressOf y a → t.mem a = s.mem a) : Unwritten K W t x := by
  have key (y : UInt64) (m : K y) := address_same (h.accounts y m) (same y m)
  exact ⟨h.fence.of e, h.mine, h.accounts, h.listed, fun y m => by rw [key x h.mine, key y (h.listed y m)]; exact h.other y m⟩

/-- Steps that leave the accounts as they are. -/
theorem holds_low {K W : UInt64 → Prop} {s t : SvmState} (e : t.cpiHandler = s.cpiHandler)
    (mem : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a) : Holds K W s t := fun x h => by
  have x1 := h.account.1
  exact ⟨⟨fun a ha => mem a (by have := ha.1; omega), e⟩,
    h.moved e fun y m a r => mem a (by have := (h.accounts y m).1; have := r.1; omega)⟩

theorem holds_uses {K W : UInt64 → Prop} {k : Nat} {s t : SvmState} (u : Uses k s t) (e : t.cpiHandler = s.cpiHandler)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : Holds K W s t := holds_low e fun a l => u.mem a (by omega)

theorem holds_wrote {K W : UInt64 → Prop} {a n : Nat} {s t : SvmState} (w : Wrote a n s t) (e : t.cpiHandler = s.cpiHandler)
    (l : a + n ≤ ACC_MEM_LO.toNat) : Holds K W s t := holds_low e fun x h => w.mem x (Or.inr (by omega))

/-- The accounts that the call names as writable are of `W`, each named by the key in its header. -/
def Writes (W : UInt64 → Prop) (m : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  ∀ w ∈ decodeCpiMetas m inv.metasPtr inv.metasLen.toNat, w.isWritable = true → ∃ y, W y ∧ w.pubkeyPtr = y + 8

theorem asks_writes {W : UInt64 → Prop} {c : Transfer} {m : UInt64 → UInt8} {inv : CpiInvocation} (h : Asks c m inv) (w1 : W c.source)
    (w2 : W c.dest) : Writes W m inv := by
  obtain ⟨-, len, -, metas, -⟩ := h
  intro w mine writable
  rw [len, show (4 : UInt64).toNat = 4 from rfl, metas] at mine
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
  rcases mine with rfl | rfl | rfl | rfl
  · exact ⟨_, w1, rfl⟩
  · cases writable
  · exact ⟨_, w2, rfl⟩
  · cases writable

theorem placed_writes {W : UInt64 → Prop} {o : Order} {m : UInt64 → UInt8} {inv : CpiInvocation} (h : Placed o m inv)
    (w : ∀ a ∈ o.accounts, a.2.1 ≠ 0 → W a.1) : Writes W m inv := by
  obtain ⟨-, len, metas, -⟩ := h
  intro v mine writable
  rw [len, metas] at mine
  obtain ⟨a, m1, rfl⟩ := List.mem_map.mp mine
  exact ⟨a.1, w a m1 (by simpa [seen] using writable), rfl⟩

/-- A call keeps the address of every account of `K`. -/
theorem call_address {K : UInt64 → Prop} {ix infos n seeds q rc : UInt64} {u t : SvmState}
    (run : sysInvokeSignedC ix infos n seeds q u = .ok rc t) (listing : Listing K (callOf u ix infos n seeds q)) (fence : Fenced K u)
    {y : UInt64} (m : K y) (acc : Account y) {a : UInt64} (r : AddressOf y a) : t.mem a = u.mem a := by
  obtain ⟨room, beside, within⟩ := fence
  have r1 := r.1; have r2 := r.2
  refine call_outside run (within _ _ (call_accepted run)) (by have := acc.1; omega) listing fun z _ mz _ => ?_
  obtain ⟨aside, ends⟩ := beside z y mz m
  rcases aside with e | c | c
  · exact Or.inl (by rw [e]; omega)
  · exact Or.inr (by have := ends (by omega); omega)
  · exact Or.inl (by omega)

/-- A call made after writing only to new stack, which may write accounts of `W` only. -/
theorem holds_call {ix infos n seeds q rc : UInt64} {K W : UInt64 → Prop} {k : Nat} {s u t : SvmState} (us : Uses k s u) (e : u.cpiHandler = s.cpiHandler)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (run : sysInvokeSignedC ix infos n seeds q u = .ok rc t)
    (listing : Listing K (callOf u ix infos n seeds q)) (writes : Writes W u.mem (callOf u ix infos n seeds q)) : Holds K W s t := by
  refine (holds_uses us e top).trans fun x h => ?_
  have handled : t.cpiHandler = u.cpiHandler := call_handler run
  refine ⟨⟨fun a w => ?_, handled⟩, h.moved handled fun y m a r => call_address run listing h.fence m (h.accounts y m) r⟩
  obtain ⟨room, beside, within⟩ := h.fence
  obtain ⟨w1, w2, -⟩ := w
  rw [record_size] at w2
  refine call_outside run (within _ _ (call_accepted run)) (by have := h.account.1; omega) listing fun z _ mz named => ?_
  obtain ⟨aside, ends⟩ := beside z x mz h.mine
  rcases aside with same | c | c
  · exfalso
    obtain ⟨w, mine, writable, eq⟩ := named
    obtain ⟨y, my, place⟩ := writes w mine writable
    rw [place, same] at eq
    exact h.other y my ((memEq32_iff ..).mp eq)
  · exact Or.inr (Nat.le_trans (ends (by omega)) w1)
  · exact Or.inl (by omega)

/-- What an order that went out says about the unwritten records. -/
theorem holds_called {o : Order} {K W : UInt64 → Prop} {size : Nat} {s t : SvmState} (c : Called o size s t) (e : t.cpiHandler = s.cpiHandler)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (sub : ∀ a ∈ o.accounts, K a.1) (writes : ∀ a ∈ o.accounts, a.2.1 ≠ 0 → W a.1) : Holds K W s t := by
  obtain ⟨u, ix, infos, n, seeds, q, us, placed, listing, run⟩ := c
  refine holds_call us ((call_handler run).symm.trans e) top run (listing.mono fun y m => ?_) (placed_writes placed writes)
  obtain ⟨a, m1, rfl⟩ := List.mem_map.mp m
  exact sub a m1

/-! ### The accounts of an instruction keep their addresses between the calls -/

/-- The accounts in the first `n` slots of the instruction. -/
def Slots (s : SvmState) (arr : UInt64) (n : Nat) (y : UInt64) : Prop := ∃ i : UInt64, i.toNat < n ∧ y = s.readU64 (arr + 8 * i)

/-- The accounts of the instruction at the positions `js`. -/
def At (s : SvmState) (arr : UInt64) (js : List UInt64) (y : UInt64) : Prop := ∃ j ∈ js, y = s.readU64 (arr + 8 * j)

/-- The call `c`, and at the moment it is made every account of `K` still has the address it had in `s`, if the called
    programs are `Fenced`. -/
def Stable (K : UInt64 → Prop) (s : SvmState) (c : Calls) : Calls := fun m i =>
  c m i ∧ (Fenced K s → ∀ y, K y → Account y → ∀ a, AddressOf y a → m a = s.mem a)

/-- Between `s` and `t` no account of `K` changed its address, if the called programs are `Fenced`. -/
def Steady (K : UInt64 → Prop) (s t : SvmState) : Prop :=
  Fenced K s → t.cpiHandler = s.cpiHandler ∧ ∀ y, K y → Account y → ∀ a, AddressOf y a → t.mem a = s.mem a

theorem Steady.refl (K : UInt64 → Prop) (s : SvmState) : Steady K s s := fun _ => ⟨rfl, fun _ _ _ _ _ => rfl⟩

theorem Steady.trans {K : UInt64 → Prop} {s t u : SvmState} (a : Steady K s t) (b : Steady K t u) : Steady K s u := fun k => by
  obtain ⟨h1, m1⟩ := a k
  obtain ⟨h2, m2⟩ := b (k.of h1)
  exact ⟨h2.trans h1, fun y hy acc a r => (m2 y hy acc a r).trans (m1 y hy acc a r)⟩

/-- Steps that leave the accounts as they are. -/
theorem steady_low {K : UInt64 → Prop} {s t : SvmState} (e : t.cpiHandler = s.cpiHandler)
    (mem : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a) : Steady K s t := fun _ =>
  ⟨e, fun _ _ acc a r => mem a (by have := acc.1; have := r.1; omega)⟩

theorem steady_uses {K : UInt64 → Prop} {k : Nat} {s t : SvmState} (u : Uses k s t) (e : t.cpiHandler = s.cpiHandler)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : Steady K s t := steady_low e fun a l => u.mem a (by omega)

theorem steady_ran {K : UInt64 → Prop} {s t : SvmState} (e : t.cpiHandler = s.cpiHandler)
    (keep : ∀ y, K y → Account y → ∀ a, AddressOf y a → t.mem a = s.mem a) : Steady K s t := fun _ => ⟨e, keep⟩

/-- A call made after writing only to new stack is stable, and keeps the addresses. -/
theorem stable_uses {K : UInt64 → Prop} {c : Calls} {k : Nat} {s u : SvmState} {i : CpiInvocation} (h : c u.mem i) (us : Uses k s u)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : Stable K s c u.mem i :=
  ⟨h, fun _ _ _ acc a r => us.mem a (by have := acc.1; have := r.1; omega)⟩

theorem steady_call {K : UInt64 → Prop} {ix infos n seeds q rc : UInt64} {k : Nat} {s u t : SvmState} (us : Uses k s u)
    (e : u.cpiHandler = s.cpiHandler) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (run : sysInvokeSignedC ix infos n seeds q u = .ok rc t)
    (listing : Listing K (callOf u ix infos n seeds q)) : Steady K s t := fun fence =>
  ⟨(call_handler run).trans e, fun _ hy acc a r =>
    (call_address run listing (fence.of e) hy acc r).trans (us.mem a (by have := acc.1; have := r.1; omega))⟩

theorem steady_called {K : UInt64 → Prop} {o : Order} {size : Nat} {s t : SvmState} (c : Called o size s t) (e : t.cpiHandler = s.cpiHandler)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (sub : ∀ a ∈ o.accounts, K a.1) : Steady K s t := by
  obtain ⟨u, ix, infos, n, seeds, q, us, -, listing, run⟩ := c
  refine steady_call us ((call_handler run).symm.trans e) top run (listing.mono fun y m => ?_)
  obtain ⟨a, m1, rfl⟩ := List.mem_map.mp m
  exact sub a m1

/-- A call that was stable seen from a later state is stable seen from the earlier one. -/
theorem Stable.back {K : UInt64 → Prop} {s u : SvmState} {c : Calls} (st : Steady K s u) {m : UInt64 → UInt8} {i : CpiInvocation}
    (h : Stable K u c m i) : Stable K s c m i := by
  refine ⟨h.1, fun kept y hy acc a r => ?_⟩
  obtain ⟨e, same⟩ := st kept
  exact (h.2 (kept.of e) y hy acc a r).trans (same y hy acc a r)

theorem Makes.rebase {α γ : Type} {f g : γ → Calls} (w : ∀ c m i, f c m i → g c m i) {l : List γ} {x : SolanaM α} {s : SvmState}
    (h : Makes (l.map f) x s) : Makes (l.map g) x s := by
  generalize e : l.map f = k at h
  induction h generalizing l with
  | quiet h => cases l with
    | nil => exact .quiet h
    | cons => cases e
  | next q _ ih => exact .next q fun x t r => ih x t r e
  | call a z _ ih =>
    cases l with
    | nil => cases e
    | cons c r =>
      injection e with first rest
      subst first
      exact .call (w _ _ _ a) z fun rc t q n => ih rc t q n rest

/-- The calls of `l`, each seen as stable from an earlier state. -/
theorem Makes.back {α : Type} {K : UInt64 → Prop} {s u : SvmState} {l : List Calls} {f : SolanaM α} {v : SvmState}
    (h : Makes (l.map (Stable K u)) f v) (st : Steady K s u) : Makes (l.map (Stable K s)) f v :=
  Makes.rebase (fun _ _ _ p => Stable.back st p) h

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
  have same : u.cpiHandler = s.cpiHandler := by
    have h1 := handler_ok al
    have h3 := handler_ok m1
    have h4 := handler_ok i1
    have h5 := handler_ok m2
    have h6 := handler_ok i2
    have h7 := handler_ok m3
    have h8 := handler_ok i3
    have h9 := handler_ok m4
    have h10 := handler_ok i4
    have h11 := handler_ok hd
    have h12 := handler_ok last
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

/-- A write of one word elsewhere in the curve record leaves the recorded reserve alone. -/
theorem reserve_word {u : SvmState} {x o v : UInt64} (a : Account x) (l : o.toNat ≤ 512) (d : o.toNat + 8 ≤ 200 ∨ 208 ≤ o.toNat) :
    (u.writeU64 (x + 88 + o) v).readU64 (x + 88 + Crv.reserve) = u.readU64 (x + 88 + Crv.reserve) := by
  have h2 := a.2
  have e := record_at a l
  have r : (x + 88 + Crv.reserve).toNat = x.toNat + 88 + 200 := record_at a (by decide)
  exact (wrote64 u (p := x + 88 + o) (v := v) (by omega)).r64 (by omega) (by omega)

theorem reserve_byte {u : SvmState} {x o : UInt64} {v : UInt8} (a : Account x) (l : o.toNat ≤ 512) (d : o.toNat + 1 ≤ 200 ∨ 208 ≤ o.toNat) :
    (u.writeU8 (x + 88 + o) v).readU64 (x + 88 + Crv.reserve) = u.readU64 (x + 88 + Crv.reserve) := by
  have h2 := a.2
  have e := record_at a l
  have r : (x + 88 + Crv.reserve).toNat = x.toNat + 88 + 200 := record_at a (by decide)
  exact (wrote8 u (p := x + 88 + o) (v := v)).r64 (by omega) (by omega)

/-- A sale takes exactly `out` from the recorded reserve. -/
theorem sold_reserve {x shares out fee : UInt64} {u : Unit} {s t : SvmState} (a : Account x)
    (h : sellRecord (x + 88) shares out fee s = .ok u t) : t.readU64 (x + 88 + Crv.reserve) = s.readU64 (x + 88 + Crv.reserve) - out := by
  steps [sellRecord, Curve.count, Curve.credit, Curve.add] at h
  obtain ⟨_, _, rfl, _, rfl, _, _, _, rfl, rfl⟩ := h
  have r : (x + 88 + Crv.reserve).toNat = x.toNat + 88 + 200 := record_at a (by decide)
  rw [reserve_word (o := Crv.virtualShares) a (by decide) (by decide), reserve_word (o := Crv.virtualQuote) a (by decide) (by decide),
    SvmState.readU64_writeU64_same, reserve_word (o := Crv.feeHeld) a (by decide) (by decide),
    reserve_word (o := Crv.feeAccrued) a (by decide) (by decide)]

/-- A restart of the price path leaves no recorded reserve. -/
theorem started_reserve {x : UInt64} {u : Unit} {s t : SvmState} (a : Account x) (h : startCurve (x + 88) s = .ok u t) :
    t.readU64 (x + 88 + Crv.reserve) = 0 := by
  have e376 (o : UInt64) : x + 88 + Crv.release + o = x + 88 + (376 + o) := UInt64.add_assoc _ _ _
  steps [startCurve, Curve.clearKey] at h
  obtain ⟨_, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, ⟨_, rfl, _, rfl, _, rfl, rfl⟩, rfl⟩ := h
  have r : (x + 88 + Crv.reserve).toNat = x.toNat + 88 + 200 := record_at a (by decide)
  have z : x + 88 + Crv.release = x + 88 + 376 := rfl
  rw [reserve_word (o := Crv.headVersion) a (by decide) (by decide), e376, e376, e376, z,
    reserve_word a (by decide) (by decide), reserve_word a (by decide) (by decide), reserve_word a (by decide) (by decide),
    reserve_word a (by decide) (by decide), reserve_word (o := Crv.frozenAt) a (by decide) (by decide),
    reserve_byte (o := Crv.reopened) a (by decide) (by decide), reserve_byte (o := Crv.phase) a (by decide) (by decide),
    SvmState.readU64_writeU64_same]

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

/-- The calls of a sale, on the accounts of the instruction: burn the shares, pay the seller, book the fee. -/
def sale (P : UInt64 → UInt64) (shares net fee : UInt64) : List Calls :=
  Placed (burns (P 8) (P 3) (P 2) (P 0) shares) ::
    (payment ⟨P 8, P 5, P 4, P 6, P 1, net⟩ ++ payment ⟨P 8, P 5, P 4, P 7, P 1, fee⟩)

theorem transfers_runs {K W : UInt64 → Prop} {arr shares net fee : UInt64} {s : SvmState} (inp : Input s arr 9) (room : 1344 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (sub : ∀ i : UInt64, i.toNat < 9 → K (s.readU64 (arr + 8 * i)))
    (own : ∀ j ∈ tradeWrites, W (s.readU64 (arr + 8 * j))) :
    Runs ((sale (fun i => s.readU64 (arr + 8 * i)) shares net fee).map (Stable K s))
      (fun t => Ran 1344 s t ∧ Holds K W s t ∧ Steady K s t)
      (sellTransfers arr shares net fee) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold sellTransfers sale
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
  have start : Steady K s s0 := steady_uses us (handler_ok al) (by omega)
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
    (holds_uses us (handler_ok al) (by omega)).trans (holds_called b1.2 (burn.1.handler k1) (by rw [sp]; omega) burners burned)
  have steady1 : Steady K s u := start.trans (steady_called b1.2 (burn.1.handler k1) (by rw [sp]; omega) burners)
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


/-- What a sale of `shares` out of `supply` takes from the reserve. -/
def saleOut (shares supply reserve quote virtual : UInt64) : UInt64 :=
  if shares = supply then reserve else UInt64.ofNat (shares.toNat * quote.toNat / (virtual + shares).toNat)

/-- The fee out of that: the rounded-up share, and never the whole amount. -/
def saleFee (out bps : UInt64) : UInt64 :=
  if out = 0 then 0 else min (UInt64.ofNat ((out.toNat * bps.toNat + BPS.toNat - 1) / BPS.toNat)) (out - 1)

/-! `sell` computes the amounts in branches that go on with the rest of the instruction; these are the two branches alone. -/

def outStep (c shares supply reserve : UInt64) : SolanaM UInt64 :=
  if (shares == supply) = true then pure reserve else
    loadU64 c Crv.virtualQuote >>= fun q => loadU64 c Crv.virtualShares >>= fun v => Curve.add v shares >>= fun w => mulDiv64 shares q w

def feeStep (c out : UInt64) : SolanaM UInt64 :=
  if (out == 0) = true then pure 0 else
    loadU64 c Crv.feeBps >>= fun b => mulDiv64Ceil out b BPS >>= fun q => pure (min q (out - 1))

instance (c a b d : UInt64) : Silent (outStep c a b d) := by silent [outStep]
instance (c a : UInt64) : Silent (feeStep c a) := by silent [feeStep]

theorem out_bind {α : Type} (c shares supply reserve : UInt64) (g : UInt64 → SolanaM α) :
    (if (shares == supply) = true then pure reserve >>= g else
      loadU64 c Crv.virtualQuote >>= fun q => loadU64 c Crv.virtualShares >>= fun v => Curve.add v shares >>= fun w => mulDiv64 shares q w >>= g)
    = outStep c shares supply reserve >>= g := by
  unfold outStep; split <;> simp only [bind_next]

theorem fee_bind {α : Type} (c out : UInt64) (g : UInt64 → SolanaM α) :
    (if (out == 0) = true then pure 0 >>= g else
      loadU64 c Crv.feeBps >>= fun b => mulDiv64Ceil out b BPS >>= fun q => pure (min q (out - 1)) >>= g)
    = feeStep c out >>= g := by
  unfold feeStep; split <;> simp only [bind_next]

theorem settle_sale {K W : UInt64 → Prop} {arr shares net fee : UInt64} {s : SvmState} (inp : Input s arr 9) (room : 1344 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (sub : ∀ i : UInt64, i.toNat < 9 → K (s.readU64 (arr + 8 * i)))
    (own : ∀ j ∈ tradeWrites, W (s.readU64 (arr + 8 * j))) :
    Runs ((sale (fun i => s.readU64 (arr + 8 * i)) shares net fee).map (Stable K s))
      (fun t => Holds K W s t ∧ Steady K s t) (sellSettle arr shares net fee) s := by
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
  rw [← List.append_nil (List.map _ (sale _ shares net fee))]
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
  exact (h.2 x _ e).2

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

/-- The fee of a purchase is rounded up to the atom; price and fee together stay within the maximum the buyer named. -/
theorem buy_cost {net spend bps : UInt64} (small : bps.toNat ≤ 10000) (capped : net.toNat ≤ spend.toNat * BPS.toNat / (BPS + bps).toNat) :
    net.toNat + (net.toNat * bps.toNat + 9999) / 10000 ≤ spend.toNat := by
  have b : BPS.toNat = 10000 := rfl
  have sum : (BPS + bps).toNat = 10000 + bps.toNat := by rw [UInt64.toNat_add, b]; omega
  rw [b, sum] at capped
  have h := (Nat.le_div_iff_mul_le (by omega)).mp capped
  rw [Nat.mul_add] at h
  omega

/-- `sell_pays` below, with premises about every call that could be made (`Fenced`). -/
theorem sell_within {arr data program : UInt64} {s : SvmState} (inp : Input s arr 9) (d : Near s data) (room : 2048 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) :
    let P := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let c := P 1 + 88
    let shares := s.readU64 (data + 1)
    let out := saleOut shares (s.readU64 (P 2 + 88 + Mint.supply)) (s.readU64 (c + Crv.reserve)) (s.readU64 (c + Crv.virtualQuote))
      (s.readU64 (c + Crv.virtualShares))
    let fee := saleFee out (s.readU64 (c + Crv.feeBps))
    Runs ((sale P shares (out - fee) fee).map (Stable (Slots s arr 9) s))
      (fun t => s.readU8 (P 0 + 1) ≠ 0 ∧ IsQuoteMint s (P 4) ∧ IsTokenProgram s (P 8) ∧
        (out - fee = 0 → s.readU8 (data + 17) = ACCEPT_ZERO) ∧ s.readU64 (data + 9) ≤ out - fee ∧ out ≤ s.readU64 (c + Crv.reserve) ∧
        s.readU8 (c + Crv.phase) = phaseOpen ∧ PoolAccounts s P c ∧ PayoutAccount s (P 6) (P 4 + 8) (P 1 + 8) ∧
        fee.toNat ≤ (out.toNat * (s.readU64 (c + Crv.feeBps)).toNat + 9999) / 10000 ∧ (out - fee).toNat + fee.toNat = out.toNat ∧
        (Unwritten (Slots s arr 9) (At s arr tradeWrites) s (P 1) →
          (t.readU64 (c + Crv.reserve)).toNat + out.toNat = (s.readU64 (c + Crv.reserve)).toNat))
      (sell arr data program) s := by
  intro P c shares out fee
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
  refine .next fun _ t9 e9 => ?_
  obtain rfl := (reads e9).symm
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
  dsimp only
  rw [out_bind]
  refine .next fun o t14 e14 => ?_
  have ho : o = out ∧ t14 = t3 := by
    show o = saleOut _ _ _ _ _ ∧ _
    unfold saleOut
    unfold outStep at e14
    split at e14
    · rename_i z
      obtain ⟨rfl, rfl⟩ := pure_ok.mp e14
      rw [ite_eq_left (eq_of_beq z)]; exact ⟨rfl, rfl⟩
    · rename_i z
      obtain ⟨_, _, h1, e14⟩ := bind_ok.mp e14
      obtain ⟨rfl, rfl⟩ := load64_ok.mp h1
      obtain ⟨_, _, h2, e14⟩ := bind_ok.mp e14
      obtain ⟨rfl, rfl⟩ := load64_ok.mp h2
      obtain ⟨_, _, h3, h4⟩ := bind_ok.mp e14
      unfold Curve.add at h3
      obtain ⟨_, _, h5, h6⟩ := bind_ok.mp h3
      obtain ⟨-, rfl⟩ := require_ok.mp h5
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h6
      obtain ⟨-, hq, rfl⟩ := (mulDiv64_ok_iff ..).mp h4
      rw [word Crv.virtualQuote (by decide), word Crv.virtualShares (by decide)] at hq
      rw [ite_eq_right (show shares ≠ _ from fun h => z (by rw [h]; exact beq_self_eq_true _))]
      exact ⟨by rw [← hq, UInt64.ofNat_toNat], rfl⟩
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
  refine next_require fun nonzero => ?_
  have zero : out - fee = 0 → s.readU8 (data + 17) = ACCEPT_ZERO := fun z => by
    rw [← eflags]
    rw [z] at nonzero
    simpa using nonzero
  refine .next fun min t17 e17 => ?_
  obtain ⟨rfl, q⟩ := load64_ok.mp e17
  obtain rfl := q.symm
  refine next_require fun least => ?_
  refine next_require fun enough => ?_
  refine next_curve <| .next fun _ t19 e19 => ?_
  obtain rfl := (reads e19).symm
  refine next_require fun _ => ?_
  have charged := saleFee_bound out (s.readU64 (c + Crv.feeBps))
  have split : (out - fee).toNat + fee.toNat = out.toNat := by
    have below : fee.toNat ≤ out.toNat := charged.2
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr below)]; omega
  have facts : s.readU8 (P 0 + 1) ≠ 0 ∧ IsQuoteMint s (P 4) ∧ IsTokenProgram s (P 8) ∧
      (out - fee = 0 → s.readU8 (data + 17) = ACCEPT_ZERO) ∧ s.readU64 (data + 9) ≤ out - fee ∧ out ≤ s.readU64 (c + Crv.reserve) ∧
      s.readU8 (c + Crv.phase) = phaseOpen ∧ PoolAccounts s P c ∧ PayoutAccount s (P 6) (P 4 + 8) (P 1 + 8) ∧
      fee.toNat ≤ (out.toNat * (s.readU64 (c + Crv.feeBps)).toNat + 9999) / 10000 ∧ (out - fee).toNat + fee.toNat = out.toNat :=
    ⟨signed, quoted, tokened, zero, by rw [← us.word d (o := 9) (by decide)]; exact of_decide_eq_true least, of_decide_eq_true enough, opened, pool, payout, charged.1, split⟩
  have before_t3 : Steady (Slots s arr 9) s t3 := steady_uses us (handler_ok e3) top
  have h := settle_sale (K := Slots s arr 9) (W := At s arr tradeWrites) (shares := shares) (net := out - fee) (fee := fee) (inp.keep us.ran)
    (by have := us.room; omega) (by have := us.low; omega)
    (fun i l => ⟨i, l, inp.same us.ran i l⟩) (fun j m => ⟨j, m, inp.same us.ran j (trade_small j m)⟩)
  have same : sale (fun i => t3.readU64 (arr + 8 * i)) shares (out - fee) fee = sale P shares (out - fee) fee := by
    simp only [sale]
    rw [acct 0 (by decide), acct 1 (by decide), acct 2 (by decide), acct 3 (by decide), acct 4 (by decide), acct 5 (by decide), acct 6 (by decide),
      acct 7 (by decide), acct 8 (by decide)]
  rw [same] at h
  rw [← List.append_nil (List.map _ (sale P shares (out - fee) fee))]
  refine .part (Makes.back h.1 before_t3) fun x v e => .done fun _ w k => ?_
  obtain ⟨g0, gq, gt, gz, g1, g2, g3, g4, g5, g6, g7⟩ := facts
  refine ⟨g0, gq, gt, gz, g1, g2, g3, g4, g5, g6, g7, fun sh => ?_⟩
  have h3 : t3.cpiHandler = s.cpiHandler := handler_ok e3
  have held : Holds (Slots s arr 9) (At s arr tradeWrites) s v := by
    exact (holds_uses us h3 top).trans (h.2 x v e).1
  have kept := (held (P 1) sh).1
  have a1 : Account (P 1) := sh.account
  have r : (c + Crv.reserve).toNat = (P 1).toNat + 88 + 200 := record_at a1 (by decide)
  have before : v.readU64 (c + Crv.reserve) = s.readU64 (c + Crv.reserve) :=
    read64_same (by have := a1.2; omega) (fun y l m => kept.mem y (by unfold Record; rw [record_size]; omega))
  obtain ⟨_, v1, k1, k2⟩ := bind_ok.mp k
  have sold : v1.readU64 (c + Crv.reserve) = v.readU64 (c + Crv.reserve) - out := sold_reserve a1 k1
  have less : out.toNat ≤ (s.readU64 (c + Crv.reserve)).toNat := UInt64.le_iff_toNat_le.mp g2
  have left : (v1.readU64 (c + Crv.reserve)).toNat + out.toNat = (s.readU64 (c + Crv.reserve)).toNat := by
    rw [sold, before, UInt64.toNat_sub_of_le _ _ g2]; omega
  split at k2
  · rename_i z
    have all : out = s.readU64 (c + Crv.reserve) := by
      have e : shares = s.readU64 (P 2 + 88 + Mint.supply) := eq_of_beq z
      show saleOut _ _ _ _ _ = _
      unfold saleOut
      rw [ite_eq_left e]
    have zero : w.readU64 (c + Crv.reserve) = 0 := started_reserve a1 k2
    rw [zero, all]
    exact Nat.zero_add _
  · obtain ⟨-, rfl⟩ := pure_ok.mp k2
    exact left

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
    reopened and the time of the freeze. -/
theorem reopen_runs {arr program : UInt64} {s : SvmState} (inp : Input s arr 1) (room : 512 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) :
    let c := s.readU64 (arr + 8 * 0) + 88
    Runs [] (fun t => s.readU8 (c + Crv.phase) = phaseFrozen ∧
        (s.readU64 (c + Crv.frozenAt) ^^^ signBit) ≤ (s.unixTimestamp ^^^ signBit) ∧
        REOPEN_DELAY_SECONDS ≤ (s.unixTimestamp ^^^ signBit) - (s.readU64 (c + Crv.frozenAt) ^^^ signBit) ∧
        t.readU8 (c + Crv.phase) = phaseOpen ∧ t.readU64 (c + Crv.reserve) = s.readU64 (c + Crv.reserve))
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
    exact (reserve_word (o := Crv.frozenAt) a0 (by decide) (by decide)).trans ((reserve_byte (o := Crv.reopened) a0 (by decide) (by decide)).trans
      ((reserve_byte (o := Crv.phase) a0 (by decide) (by decide)).trans e))
  refine ⟨was, ordered, waited, ?_, same _ (both.word nc (by decide))⟩
  have at' (o : UInt64) (l : o.toNat ≤ 240) : (c + o).toNat = c.toNat + o.toNat := plus (by omega)
  have c8 : (c + Crv.phase).toNat = c.toNat + 8 := at' 8 (by decide)
  have c10 : (c + Crv.reopened).toNat = c.toNat + 10 := at' 10 (by decide)
  have c232 : (c + Crv.frozenAt).toNat = c.toNat + 232 := at' 232 (by decide)
  have w : c.toNat + 240 < 2 ^ 64 := by omega
  refine ((wrote64 _ (by rw [c232]; omega)).mem _ (by rw [c8, c232]; omega)).trans (((wrote8 _).mem _ (by rw [c8, c10]; omega)).trans ?_)
  simp [SvmState.writeU8, c]

/-- A purchase adds exactly `net` to the recorded reserve. -/
theorem bought_reserve {x net fee minted : UInt64} {u : Unit} {s t : SvmState} (a : Account x) (room : 40 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (h : buyRecord (x + 88) net fee minted s = .ok u t) :
    t.readU64 (x + 88 + Crv.reserve) = s.readU64 (x + 88 + Crv.reserve) + net := by
  steps [buyRecord, Curve.count, Curve.credit, Curve.add] at h
  obtain ⟨-, h⟩ := h
  have earlier (v : SvmState) (p q : UInt64) :
      ((v.writeU64 (x + 88 + Crv.feeAccrued) p).writeU64 (x + 88 + Crv.feeHeld) q).readU64 (x + 88 + Crv.reserve) = v.readU64 (x + 88 + Crv.reserve) := by
    rw [reserve_word (o := Crv.feeHeld) a (by decide) (by decide), reserve_word (o := Crv.feeAccrued) a (by decide) (by decide)]
  have later (v : SvmState) (p q r : UInt64) :
      (((v.writeU64 (x + 88 + Crv.reserve) p).writeU64 (x + 88 + Crv.virtualQuote) q).writeU64 (x + 88 + Crv.virtualShares) r).readU64
        (x + 88 + Crv.reserve) = p := by
    rw [reserve_word (o := Crv.virtualShares) a (by decide) (by decide), reserve_word (o := Crv.virtualQuote) a (by decide) (by decide),
      SvmState.readU64_writeU64_same]
  split at h
  · obtain ⟨_, v, e1, h⟩ := bind_ok.mp h
    obtain rfl := store8_ok.mp e1
    obtain ⟨now, w, e2, e3⟩ := bind_ok.mp h
    obtain ⟨-, us⟩ := time_ok e2 (by exact room) (by exact top)
    obtain rfl := store64_ok.mp e3
    have near' : Near s (x + 88) := (near a top).2
    rw [reserve_word (o := Crv.frozenAt) a (by decide) (by decide), us.word (by exact near') (show Crv.reserve.toNat ≤ 4096 by decide),
      reserve_byte (o := Crv.phase) a (by decide) (by decide), later, earlier]
  · obtain ⟨-, rfl⟩ := pure_ok.mp h
    rw [later, earlier]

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
  have handled : ((((s0.writeU64 p source).writeU64 (p + 8) mint).writeU64 (p + 16) dest).writeU64 (p + 24) authority).cpiHandler = s.cpiHandler := by
    exact (handler_ok al :)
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
  have handled2 : (((t0.writeU8 (b + 328) 12).writeU64 (b + 329) amount).writeU8 (b + 337) 6).cpiHandler = s.cpiHandler :=
    ((handler_ok al2).trans handled :)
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
  have same : u.cpiHandler = s.cpiHandler :=
    (handler_ok hd).trans ((handler_ok i4).trans ((handler_ok i3).trans ((handler_ok i2).trans ((handler_ok i1).trans ((handler_ok m4).trans
      ((handler_ok m3).trans ((handler_ok m2).trans ((handler_ok m1).trans handled2))))))))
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
instance (c a b d : UInt64) : Silent (buyRecord c a b d) := by silent [buyRecord]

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

/-- The calls of a purchase: the price into the curve's escrow and the fee into the fee escrow, both from the buyer's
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
  exact ⟨both.trans made.1, (g1.trans g2).trans (holds_called made.2 (three.1.handler e3) (by omega) minters minted),
    s2.trans (steady_called made.2 (three.1.handler e3) (by omega) minters)⟩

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

/-- `buy_pays` below, with premises about every call that could be made (`Fenced`). -/
theorem buy_within {arr data program : UInt64} {s : SvmState} (inp : Input s arr 10) (d : Near s data) (room : 2048 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (beside : data.toNat + 37 ≤ (s.readU64 (arr + 8 * 1)).toNat ∨ (s.readU64 (arr + 8 * 1)).toNat + extent ≤ data.toNat) :
    let P := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let c := P 1 + 88
    let bps := s.readU64 (c + Crv.feeBps)
    let net := min (UInt64.ofNat ((s.readU64 (data + 1)).toNat * BPS.toNat / (BPS + bps).toNat))
      (s.readU64 (c + Crv.target) - s.readU64 (c + Crv.reserve))
    let minted := UInt64.ofNat (net.toNat * (s.readU64 (c + Crv.virtualShares)).toNat / (s.readU64 (c + Crv.virtualQuote) + net).toNat)
    let fee := UInt64.ofNat ((net.toNat * bps.toNat + BPS.toNat - 1) / BPS.toNat)
    Runs ((purchase P net fee minted).map (Stable (Slots s arr 10) s))
      (fun t => s.readU8 (P 0 + 1) ≠ 0 ∧ IsQuoteMint s (P 4) ∧ IsTokenProgram s (P 8) ∧ s.readU8 (c + Crv.phase) = phaseOpen ∧ s.readU64 (data + 9) ≤ minted ∧
        PoolAccounts s P c ∧ fee.toNat = (net.toNat * bps.toNat + 9999) / 10000 ∧
        (bps.toNat ≤ 10000 → net.toNat + fee.toNat ≤ (s.readU64 (data + 1)).toNat) ∧
        (Unwritten (Slots s arr 10) (At s arr tradeWrites) s (P 1) →
          (t.readU64 (c + Crv.reserve)).toNat = (s.readU64 (c + Crv.reserve)).toNat + net.toNat))
      (buy arr data program) s := by
  intro P c bps net minted fee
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
  have chigh : ACC_MEM_LO.toNat ≤ c.toNat ∧ c.toNat + 512 < 2 ^ 64 := by
    have : ACC_MEM_LO.toNat ≤ (s.readU64 (arr + 8 * 1)).toNat := acc1.1
    have : (s.readU64 (arr + 8 * 1)).toNat < 2 ^ 62 := acc1.2
    omega
  have w : Wrote (c.toNat + 376) 128 t7 t9 := release_wrote e9 chigh.2
  have old (o : UInt64) (l : o.toNat ≤ 360) : t9.readU64 (c + o) = s.readU64 (c + o) := by
    have eo : (c + o).toNat = c.toNat + o.toNat := plus (by omega)
    exact (w.r64 (p := c + o) (Or.inl (by omega)) (by omega)).trans (c7 o (by omega))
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
  refine .next fun maxi t13 e13 => ?_
  obtain ⟨rfl, q⟩ := load64_ok.mp e13
  obtain rfl := q.symm
  have nd : (data + 1).toNat = data.toNat + 1 := plus (by have := d.2; simp; omega)
  have nd9 : (data + 9).toNat = data.toNat + 9 := plus (by have := d.2; simp; omega)
  have data_kept (o : UInt64) (l : o.toNat ≤ 4096) (small : o.toNat + 8 ≤ 37) : t9.readU64 (data + o) = s.readU64 (data + o) := by
    have dv : (data + o).toNat = data.toNat + o.toNat := plus (by have := d.2; omega)
    have h1 : (s.readU64 (arr + 8 * 1)).toNat < 2 ^ 62 := acc1.2
    have ex : extent = 10328 := rfl
    exact (w.r64 (p := data + o) (by omega) (by have := d.2; omega)).trans (both.word d l)
  have edata1 : t9.readU64 (data + 1) = s.readU64 (data + 1) := data_kept 1 (by decide) (by decide)
  rw [edata1]
  refine .next fun x t14 e14 => ?_
  obtain ⟨-, hx, q⟩ := (mulDiv64_ok_iff ..).mp e14
  subst t14
  have ex : x = UInt64.ofNat ((s.readU64 (data + 1)).toNat * BPS.toNat / (BPS + bps).toNat) := by
    rw [← hx, UInt64.ofNat_toNat]
  subst ex
  have enet : min (UInt64.ofNat ((s.readU64 (data + 1)).toNat * BPS.toNat / (BPS + bps).toNat))
      (s.readU64 (c + Crv.target) - s.readU64 (c + Crv.reserve)) = net := rfl
  rw [enet]
  refine next_require fun _ => ?_
  refine .next fun sh t15 e15 => ?_
  obtain ⟨rfl, q⟩ := load64_ok.mp e15
  subst t15
  have eshares : t9.readU64 (s.readU64 (arr + 8 * 1) + 88 + Crv.virtualShares) = s.readU64 (c + Crv.virtualShares) := old Crv.virtualShares (by decide)
  rw [eshares]
  refine .next fun vq t16 e16 => ?_
  obtain ⟨rfl, q⟩ := load64_ok.mp e16
  subst t16
  have equote : t9.readU64 (s.readU64 (arr + 8 * 1) + 88 + Crv.virtualQuote) = s.readU64 (c + Crv.virtualQuote) := old Crv.virtualQuote (by decide)
  rw [equote]
  refine .next fun m t17 e17 => ?_
  obtain ⟨-, hm, q⟩ := (mulDiv64_ok_iff ..).mp e17
  subst t17
  have em : m = minted := by
    show m = UInt64.ofNat _
    rw [← hm, UInt64.ofNat_toNat]
  subst em
  refine .next fun least t18 e18 => ?_
  obtain ⟨rfl, q⟩ := load64_ok.mp e18
  subst t18
  refine next_require fun enough => ?_
  have edata9 : t9.readU64 (data + 9) = s.readU64 (data + 9) := data_kept 9 (by decide) (by decide)
  have atLeast : s.readU64 (data + 9) ≤ minted := by
    rw [← edata9]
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
  have capped : net.toNat ≤ (s.readU64 (data + 1)).toNat * BPS.toNat / (BPS + bps).toNat := by
    have le : net ≤ UInt64.ofNat ((s.readU64 (data + 1)).toNat * BPS.toNat / (BPS + bps).toNat) := by
      show min _ _ ≤ _
      unfold min instMinUInt64 minOfLe
      dsimp only
      split
      · exact UInt64.le_refl _
      · rename_i l; exact UInt64.le_of_lt (UInt64.not_le.mp l)
    have := UInt64.le_iff_toNat_le.mp le
    rw [UInt64.toNat_ofNat'] at this
    exact Nat.le_trans this (Nat.mod_le _ _)
  have facts : s.readU8 (P 0 + 1) ≠ 0 ∧ IsQuoteMint s (P 4) ∧ IsTokenProgram s (P 8) ∧ s.readU8 (c + Crv.phase) = phaseOpen ∧
      s.readU64 (data + 9) ≤ minted ∧
      PoolAccounts s P c ∧ fee.toNat = (net.toNat * bps.toNat + 9999) / 10000 ∧
      (bps.toNat ≤ 10000 → net.toNat + fee.toNat ≤ (s.readU64 (data + 1)).toNat) :=
    ⟨signed, quoted, tokened, opened, atLeast, pool, exact_, fun small => exact_ ▸ buy_cost small capped⟩
  have handled : t9.cpiHandler = s.cpiHandler := (handler_ok e9).trans ((handler_ok e7).trans (handler_ok e3))
  have beyond (x y a : UInt64) (q : x = y ∨ x.toNat + extent ≤ y.toNat ∨ y.toNat + extent ≤ x.toNat) (lo' : x.toNat + 8 ≤ a.toNat)
      (hi : a.toNat < x.toNat + 40) : a.toNat < y.toNat + 464 ∨ y.toNat + 592 ≤ a.toNat := by
    have z : extent = 10328 := rfl
    rcases q with q | q | q
    · subst q; omega
    · omega
    · omega
  have before_t9_mem : ∀ y, Slots s arr 10 y → Account y → ∀ a, AddressOf y a → t9.mem a = s.mem a := fun y hy acc a r => by
    obtain ⟨i, li, rfl⟩ := hy
    have apart := beyond _ (P 1) a (inp.apart i 1 li (by decide)) r.1 r.2
    have c88 : c.toNat = (P 1).toNat + 88 := plus (p := P 1) (n := 88) (by have : (P 1).toNat < 2 ^ 62 := acc1.2; simp; omega)
    have r1' := r.1
    refine (w.mem a (by omega)).trans (both.mem a ?_)
    have : ACC_MEM_LO.toNat ≤ (s.readU64 (arr + 8 * i)).toNat := acc.1
    have := us.low; have := top
    omega
  have before_t9 : Steady (Slots s arr 10) s t9 := steady_ran handled before_t9_mem
  have h := buy_settle (K := Slots s arr 10) (W := At s arr tradeWrites) (net := net) (fee := fee) (minted := minted) (arr := arr) (s := t9)
    ⟨i9.low, by have := i9.high; omega, fun i l => i9.acc i (by omega), fun i j li lj => i9.apart i j (by omega) (by omega)⟩
    (by have := r9.room; omega) (by have := r9.low; omega)
    (fun i l => ⟨i, by omega, inp.same r9 i (by omega)⟩) (fun j m => ⟨j, m, inp.same r9 j (by have := trade_small j m; omega)⟩)
  have same : purchase (fun i => t9.readU64 (arr + 8 * i)) net fee minted = purchase P net fee minted := by
    have at' (i : UInt64) (l : i.toNat < 10) : t9.readU64 (arr + 8 * i) = P i := inp.same r9 i l
    simp only [purchase]
    rw [at' 0 (by decide), at' 1 (by decide), at' 2 (by decide), at' 3 (by decide), at' 4 (by decide), at' 5 (by decide), at' 6 (by decide),
      at' 7 (by decide), at' 8 (by decide)]
  rw [same] at h
  rw [← List.append_nil (List.map _ (purchase P net fee minted))]
  refine .part (Makes.back h.1 before_t9) fun x v e => .done fun _ w' k => ?_
  obtain ⟨g0, gq, gt, g1, g2, g3, g4, g5⟩ := facts
  refine ⟨g0, gq, gt, g1, g2, g3, g4, g5, fun sh => ?_⟩
  have h3 : t3.cpiHandler = s.cpiHandler := handler_ok e3
  have h7 : t7.cpiHandler = s.cpiHandler := (handler_ok e7).trans h3
  have h9 : t9.cpiHandler = s.cpiHandler := (handler_ok e9).trans h7
  have a1 : Account (P 1) := sh.account
  have x2 := a1.2
  have e40 : (P 1 + 40).toNat = (P 1).toNat + 40 := plus (by simp; omega)
  have c88 : c.toNat = (P 1).toNat + 88 := plus (p := P 1) (n := 88) (by simp; omega)
  have c376 : c.toNat + 376 = (P 1).toNat + 464 := by omega
  have moved : Unwritten (Slots s arr 10) (At s arr tradeWrites) t9 (P 1) := sh.moved h9 fun y hy z q => (before_t9_mem y hy (sh.accounts y hy) z q)
  have held : Holds (Slots s arr 10) (At s arr tradeWrites) t9 v := (h.2 x v e).2.1
  have kept := (held (P 1) moved).1
  have r : (c + Crv.reserve).toNat = (P 1).toNat + 88 + 200 := record_at a1 (by decide)
  have before : v.readU64 (c + Crv.reserve) = s.readU64 (c + Crv.reserve) :=
    (read64_same (by omega) (fun y l m => kept.mem y (by unfold Record; rw [record_size]; omega))).trans (old Crv.reserve (by decide))
  have stack : 40 ≤ v.stackSp.toNat ∧ v.stackSp.toNat < ACC_MEM_LO.toNat := by
    have after := (h.2 x v e).1
    have l := after.low; have o := after.room
    have := r9.room; have := r9.low
    omega
  have added : w'.readU64 (c + Crv.reserve) = v.readU64 (c + Crv.reserve) + net := bought_reserve a1 stack.1 stack.2 k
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

/-- `reset_pays` below, with premises about every call that could be made (`Fenced`). -/
theorem reset_within {arr program : UInt64} {s : SvmState} (inp : Input s arr 6) (room : 1024 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) :
    let P := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let c := P 0 + 88
    Runs ((payment ⟨P 5, P 2, P 4, P 3, P 0, s.readU64 (c + Crv.reserve)⟩).map (Stable (Slots s arr 6) s))
      (fun t => s.readU8 (c + Crv.phase) = phaseOpen ∧ s.readU64 (P 1 + 88 + Mint.supply) = 0 ∧
        readPubkey s (P 1 + 8) = readPubkey s (c + Crv.shareMint) ∧ readPubkey s (P 2 + 8) = readPubkey s (c + Crv.escrow) ∧
        readPubkey s (P 3 + 8) = readPubkey s (c + Crv.feeEscrow) ∧ IsQuoteMint s (P 4) ∧ IsTokenProgram s (P 5) ∧
        t.readU64 (c + Crv.reserve) = 0)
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
  have handled0 : ((t13.writeU64 args (P 4)).writeU64 (args + 8) (s.readU64 (c + Crv.reserve))).cpiHandler = s.cpiHandler :=
    ((handler_ok al).trans (handler_ok e6) :)
  have high0 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ((t13.writeU64 args (P 4)).writeU64 (args + 8) (s.readU64 (c + Crv.reserve))).mem x = s.mem x := fun x l =>
    (w2.mem x (by omega)).trans ((w1.mem x (by omega)).trans (both.mem x (by omega)))
  generalize (t13.writeU64 args (P 4)).writeU64 (args + 8) (s.readU64 (c + Crv.reserve)) = v at m0 m8 kept spv handled0 high0 ⊢
  refine next_curve <| next_curve <| next_curve ?_
  rw [kept 5 (by decide), kept 2 (by decide), kept 3 (by decide)]
  have handledv : v.cpiHandler = s.cpiHandler := handled0
  have high : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → v.mem x = s.mem x := high0
  have h := move_runs (K := Slots s arr 6) (W := fun _ => True) (token := P 5) (source := P 2) (dest := P 3) (curve := P 0) (args := args) (s := v)
    (by rw [spv]; omega) (by rw [spv]; omega) (by rw [spv]; omega) (inp.acc 2 (by decide)) (m0.symm ▸ inp.acc 4 (by decide)) (inp.acc 3 (by decide)) (inp.acc 0 (by decide))
    ⟨2, by decide, rfl⟩ (m0.symm ▸ ⟨4, by decide, rfl⟩) ⟨3, by decide, rfl⟩ ⟨0, by decide, rfl⟩ trivial trivial
  rw [m0, m8] at h
  rw [← List.append_nil (List.map _ (payment _))]
  refine .part (Makes.back h.1 (steady_low handledv high)) fun _ u _ => .done fun _ w k =>
    ⟨facts.1, facts.2, mintKey, escrowKey, feeKey, quoted, tokened, ?_⟩
  obtain ⟨_, v1, _, k⟩ := bind_ok.mp k
  obtain ⟨_, v2, _, k⟩ := bind_ok.mp k
  exact started_reserve (inp.acc 0 (by decide)) k

/-! ### SweepV1 -/

instance (a : UInt64) : Silent (sweepAccounts a) := by silent [sweepAccounts]
instance (a : UInt64) : Reads (sweepAccounts a) := by only_reads [sweepAccounts]
instance (a q : UInt64) : Silent (treasuryAccount a q) := by silent [treasuryAccount]
instance (a c : UInt64) : Silent (escrowLives a c) := by silent [escrowLives]
instance (a c : UInt64) : Reads (escrowLives a c) := by only_reads [escrowLives]
instance (a c p : UInt64) : Silent (planReserve a c p) := by silent [planReserve]
instance (c : UInt64) : Silent (bufferDue c) := by silent [bufferDue]
instance (c : UInt64) : Reads (bufferDue c) := by only_reads [bufferDue]
instance (a c p : UInt64) : Silent (planFees a c p) := by silent [planFees]
instance (c p : UInt64) : Silent (commitSweep c p) := by silent [commitSweep]

/-- The token balance that the account at `a` shows. -/
def held (s : SvmState) (a : UInt64) : UInt64 := s.readU64 (a + 88 + Tok.amount)

/-- The part of the fee escrow that stays in an open curve: the fees up to the contribution to the insurance buffer. -/
def keptFees (s : SvmState) (c : UInt64) : UInt64 := min (s.readU64 (c + Crv.feeHeld)) (s.readU64 (c + Crv.target) * BUFFER_SEED_BPS / BPS)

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

/-- What `planFees` writes into the block: the amount to pay out of the fee escrow. It writes nowhere else. -/
theorem plan_fees {a c plan : UInt64} {u : Unit} {s t : SvmState} (h : planFees a c plan s = .ok u t)
    (p : s.readU8 (c + Crv.phase) ≠ phaseGraduated) (n : Near s c)
    (w : plan.toNat + 32 ≤ c.toNat) :
    t.readU64 (plan + Plan.feeOut) = held s a - keptFees s c ∧ t.readU64 (plan + Plan.reserveOut) = s.readU64 (plan + Plan.reserveOut) ∧
      Wrote (plan.toNat + 8) 24 s t := by
  unfold planFees at h
  obtain ⟨v, x1, h1, k1⟩ := bind_ok.mp h
  have e1 : x1 = s := reads (i := by unfold Curve.balance; infer_instance) h1
  subst x1
  have ev : v = held s a := by
    unfold Curve.balance at h1
    exact (load64_ok.mp h1).1
  subst v
  obtain ⟨feeHeld, x2, h2, k2⟩ := bind_ok.mp k1
  have e2 : x2 = s := reads h2
  subst x2
  have ev2 := (load64_ok.mp h2).1
  subst feeHeld
  obtain ⟨less, x3, h3, k3⟩ := bind_ok.mp k2
  have e3 : x3 = s := reads h3
  subst x3
  obtain ⟨owed, x4, h4, k4⟩ := bind_ok.mp k3
  have e4 : x4 = s := reads (i := by unfold Curve.add; infer_instance) h4
  subst x4
  obtain ⟨_, x5, h5, k5⟩ := bind_ok.mp k4
  have e5 : x5 = s := reads h5
  subst x5
  obtain ⟨due, x6, h6, k6⟩ := bind_ok.mp k5
  have e6 : x6 = s := reads h6
  subst x6
  have ed : due = s.readU64 (c + Crv.target) * BUFFER_SEED_BPS / BPS := by
    unfold bufferDue at h6
    obtain ⟨_, y, q, h6⟩ := bind_ok.mp h6
    obtain ⟨ev, -⟩ := load64_ok.mp q
    subst ev
    exact (pure_ok.mp h6).1
  subst due
  obtain ⟨ph, x7, h7, k7⟩ := bind_ok.mp k6
  have e7 : x7 = s := reads h7
  subst x7
  have eph := (load8_ok.mp h7).1
  subst ph
  have open_ : ¬ (s.readU8 (c + Crv.phase) == phaseGraduated) = true := fun q => p (eq_of_beq q)
  simp only [ite_eq_right open_] at k7
  obtain ⟨_, z1, s1, k8⟩ := bind_ok.mp k7
  obtain rfl := store64_ok.mp s1
  obtain ⟨_, z2, s2, k9⟩ := bind_ok.mp k8
  obtain rfl := store64_ok.mp s2
  obtain rfl := store64_ok.mp k9
  have q (o : UInt64) (l : o.toNat ≤ 32) : (plan + o).toNat = plan.toNat + o.toNat := by
    have h1 := c.toNat_lt
    exact plus (by omega)
  have q8 : (plan + Plan.feeOut).toNat = plan.toNat + 8 := q 8 (by decide)
  have q16 : (plan + Plan.feeSurplus).toNat = plan.toNat + 16 := q 16 (by decide)
  have q24 : (plan + Plan.feeHeld).toNat = plan.toNat + 24 := q 24 (by decide)
  have big : plan.toNat + 40 < 2 ^ 64 := by have := n.2; omega
  have w1 := wrote64 s (p := plan + Plan.feeOut) (v := held s a - keptFees s c) (by omega)
  have w2 := wrote64 (s.writeU64 (plan + Plan.feeOut) (held s a - keptFees s c)) (p := plan + Plan.feeSurplus)
    (v := held s a - owed) (by omega)
  have w3 := wrote64 ((s.writeU64 (plan + Plan.feeOut) (held s a - keptFees s c)).writeU64 (plan + Plan.feeSurplus) (held s a - owed))
    (p := plan + Plan.feeHeld) (v := keptFees s c) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · exact (w3.r64 (by omega) (by omega)).trans ((w2.r64 (by omega) (by omega)).trans (SvmState.readU64_writeU64_same ..))
  · have z : (plan + Plan.reserveOut).toNat = plan.toNat := by rw [q Plan.reserveOut (by decide)]; rfl
    exact (w3.r64 (by omega) (by omega)).trans ((w2.r64 (by omega) (by omega)).trans (w1.r64 (by omega) (by omega)))
  · exact ((w1.wide (a := plan.toNat + 8) (n := 24) (by omega) (by omega)).also (w2.wide (by omega) (by omega))).also
      (w3.wide (by omega) (by omega))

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
  have handled : ((s0.writeU64 args (s.readU64 (arr + 8 * 3))).writeU64 (args + 8) amount).cpiHandler = s.cpiHandler := (handler_ok al :)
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
    exact (all _ sh).1.mem _ (by unfold Record; rw [record_size]; omega)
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

/-- The sweep's bookkeeping does not touch the recorded reserve. -/
theorem committed_reserve {x plan : UInt64} {u : Unit} {s t : SvmState} (a : Account x) (h : commitSweep (x + 88) plan s = .ok u t) :
    t.readU64 (x + 88 + Crv.reserve) = s.readU64 (x + 88 + Crv.reserve) := by
  steps [commitSweep, Curve.count] at h
  obtain rfl := h
  rw [reserve_word (o := Crv.feeHeld) a (by decide) (by decide), reserve_word (o := Crv.ownerlessHeld) a (by decide) (by decide),
    reserve_word (o := Crv.paidFees) a (by decide) (by decide), reserve_word (o := Crv.paidOwnerless) a (by decide) (by decide),
    reserve_word (o := Crv.paidDonations) a (by decide) (by decide)]

/-- `sweep_pays` below, with premises about every call that could be made (`Fenced`). -/
theorem sweep_within {arr program : UInt64} {s : SvmState} (inp : Input s arr 7) (room : 4096 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (p : s.readU8 (s.readU64 (arr + 8 * 0) + 88 + Crv.phase) ≠ phaseGraduated)
    (sh : Unwritten (Slots s arr 7) (At s arr sweepWrites) s (s.readU64 (arr + 8 * 0))) :
    let P := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let c := P 0 + 88
    Runs ((payment ⟨P 5, P 1, P 3, P 4, P 0, held s (P 1) - s.readU64 (c + Crv.reserve)⟩ ++
        payment ⟨P 5, P 2, P 3, P 4, P 0, held s (P 2) - keptFees s c⟩).map (Stable (Slots s arr 7) s))
      (fun t => IsQuoteMint s (P 3) ∧ IsTokenProgram s (P 5) ∧ Treasury s (P 4) ∧ readPubkey s (P 1 + 8) = readPubkey s (c + Crv.escrow) ∧
        readPubkey s (P 2 + 8) = readPubkey s (c + Crv.feeEscrow) ∧ s.readU64 (c + Crv.reserve) ≤ held s (P 1) ∧
        t.readU64 (c + Crv.reserve) = s.readU64 (c + Crv.reserve)) (sweep arr program) s := by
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
  have h1 : t1.cpiHandler = s.cpiHandler := handler_ok e1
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
  obtain ⟨e, sp, us'⟩ := alloc_ok al (by decide) (by show 32 ≤ t1.stackSp.toNat; omega)
  change plan.toNat + 32 = t1.stackSp.toNat at e
  have both := us.trans us'
  have at4 (o : UInt64) (l : o.toNat ≤ 32) : (plan + o).toNat = plan.toNat + o.toNat := plus (by omega)
  have q0 : (plan + Plan.reserveOut).toNat = plan.toNat := by rw [at4 Plan.reserveOut (by decide)]; rfl
  have q16 : (plan + Plan.feeSurplus).toNat = plan.toNat + 16 := at4 16 (by decide)
  have q24 : (plan + Plan.feeHeld).toNat = plan.toNat + 24 := at4 24 (by decide)
  refine .next fun _ u1 k1 => .next fun _ u2 k2 => .next fun _ u3 k3 => ?_
  obtain rfl := store64_ok.mp k1
  obtain rfl := store64_ok.mp k2
  obtain rfl := store64_ok.mp k3
  have w1 := wrote64 t9 (p := plan + Plan.reserveOut) (v := 0) (by omega)
  have w2 := wrote64 (t9.writeU64 (plan + Plan.reserveOut) 0) (p := plan + Plan.feeSurplus) (v := 0) (by omega)
  have w3 := wrote64 ((t9.writeU64 (plan + Plan.reserveOut) 0).writeU64 (plan + Plan.feeSurplus) 0) (p := plan + Plan.feeHeld) (v := 0) (by omega)
  have cleared : Uses 200 s (((t9.writeU64 (plan + Plan.reserveOut) 0).writeU64 (plan + Plan.feeSurplus) 0).writeU64 (plan + Plan.feeHeld) 0) := by
    refine ⟨fun x l => ?_, ?_, ?_, ?_⟩
    · exact (w3.mem x (by omega)).trans ((w2.mem x (by omega)).trans ((w1.mem x (by omega)).trans (both.mem x l)))
    · rw [w3.sp, w2.sp, w1.sp]; exact both.low
    · rw [w3.sp, w2.sp, w1.sp]; have := both.room; have : (32 : UInt64).toNat = 32 := rfl; have : Plan.block.toNat = 32 := rfl; omega
    · exact w3.calls.trans (w2.calls.trans (w1.calls.trans both.calls))
  have sp3 : (((t9.writeU64 (plan + Plan.reserveOut) 0).writeU64 (plan + Plan.feeSurplus) 0).writeU64 (plan + Plan.feeHeld) 0).stackSp = plan :=
    w3.sp.trans (w2.sp.trans (w1.sp.trans sp))
  have h3 : (((t9.writeU64 (plan + Plan.reserveOut) 0).writeU64 (plan + Plan.feeSurplus) 0).writeU64 (plan + Plan.feeHeld) 0).cpiHandler
      = s.cpiHandler := ((handler_ok al).trans h1 :)
  generalize ((t9.writeU64 (plan + Plan.reserveOut) 0).writeU64 (plan + Plan.feeSurplus) 0).writeU64 (plan + Plan.feeHeld) 0 = v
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
  have n1c : Near v1 c := ⟨by have := nc.1; have := up.low; omega, nc.2⟩
  obtain ⟨feeOut, reserveOut, wp⟩ := plan_fees m2 p2 n1c (by
    have : ACC_MEM_LO.toNat ≤ (s.readU64 (arr + 8 * 0)).toNat := a0.1
    have : (s.readU64 (arr + 8 * 0) + 88).toNat = (s.readU64 (arr + 8 * 0)).toNat + 88 := c88
    have := e; have := us.low; have := us.room; have := top
    omega)
  have fees : held v1 (P 2) - keptFees v1 c = held s (P 2) - keptFees s c := by
    have n2 : Near s (P 2) := (near (inp.acc 2 (by decide)) top).1
    have e2 : P 2 + 88 + Tok.amount = P 2 + 152 := by rw [UInt64.add_assoc]; rfl
    unfold held keptFees
    rw [e2, up.word n2 (show (152 : UInt64).toNat ≤ 4096 by decide), up.word nc (show Crv.feeHeld.toNat ≤ 4096 by decide),
      up.word nc (show Crv.target.toNat ≤ 4096 by decide)]
  rw [fees] at feeOut
  rw [out1] at reserveOut
  have u2 : Uses 200 s v2 := up.wrote wp (by omega)
  have sp_2 : v2.stackSp = plan := wp.sp.trans sp_1
  have h4 : v2.cpiHandler = s.cpiHandler := (handler_ok m2).trans ((handler_ok m1).trans h3)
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
    have e : w1'.readU8 (c + Crv.phase) = s.readU8 (c + Crv.phase) := (all _ sh).1.mem _ (by unfold Record; rw [record_size]; omega)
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
    ⟨pinned.1, pinned.2, treasury', keys.1, keys.2, enough, ?_⟩
  obtain ⟨-, holds2, -⟩ := two.2 x w3' ev2
  have total : Holds (Slots s arr 7) (At s arr sweepWrites) s w3' := all.trans holds2
  have r : (c + Crv.reserve).toNat = (s.readU64 (arr + 8 * 0)).toNat + 88 + 200 := record_at a0 (by decide)
  have x2 : (s.readU64 (arr + 8 * 0)).toNat < 2 ^ 62 := a0.2
  have before : w3'.readU64 (c + Crv.reserve) = s.readU64 (c + Crv.reserve) :=
    read64_same (by omega) (fun y l m => (total _ sh).1.mem y (by unfold Record; rw [record_size]; omega))
  exact (committed_reserve a0 k).trans before

/-! ### The instructions, with premises about their own run

  The theorems above assume of every call that could be made that it is `Within` the room of the accounts. Here this is
  asked of the calls of the run only (`RunFits`). -/

theorem quiet_other {α : Type} {f : SolanaM α} {Q : Calls} {u : SvmState} (q : Quiet f (guarded Q u)) : Quiet f u := by
  have back : f u = outcome (fun t => { t with cpiHandler := u.cpiHandler }) (f (guarded Q u)) := q.1 u.cpiHandler
  refine ⟨fun h => ?_, fun a t e => ?_⟩
  · have there : f { u with cpiHandler := h } = outcome (fun t => { t with cpiHandler := h }) (f (guarded Q u)) := q.1 h
    rw [there, back]
    cases f (guarded Q u) <;> rfl
  · rw [e] at back
    cases r : f (guarded Q u) with
    | ok b v =>
      rw [r] at back
      simp only [outcome, SvmStep.ok.injEq] at back
      rw [back.2]
      exact q.2 b v r
    | err b v => rw [r] at back; cases back

/-- If a run begins with a call, succeeds and `RunFits`, the called program accepted that first call and the call fits. -/
theorem call_fits {α : Type} {room : UInt64 → Nat} {ix infos n seeds k : UInt64} {f : UInt64 → SolanaM α} {u v : SvmState} {a : α}
    (fits : RunFits room (sysInvokeSignedC ix infos n seeds k >>= f) u) (run : (sysInvokeSignedC ix infos n seeds k >>= f) u = .ok a v) :
    Fitting room u u.mem (callOf u ix infos n seeds k) := by
  obtain ⟨rc, t, e, -⟩ := bind_ok.mp (fits.run run)
  have yes := call_accepted e
  refine Classical.byContradiction fun q => ?_
  · have no : ((guarded (Fitting room u) u).cpiHandler (guarded (Fitting room u) u).mem
        (callOf (guarded (Fitting room u) u) ix infos n seeds k)).1 = 1 := by
      exact congrArg Prod.fst (ite_eq_right q)
    rw [no] at yes
    cases yes

/-- What follows a successful first step of a run that `RunFits` does so too, if the step makes only calls that fit (`Only`) and
    leaves the called programs as they are. -/
theorem fits_after {α β : Type} {room : UInt64 → Nat} {m : SolanaM β} {f : β → SolanaM α} {u t : SvmState} {x : β}
    (fits : RunFits room (m >>= f) u) (first : Only (Fitting room u) m u) (e : m u = .ok x t) (same : t.cpiHandler = u.cpiHandler) :
    RunFits room (f x) t := by
  have g : m (guarded (Fitting room u) u) = .ok x (guarded (Fitting room u) t) := by
    rw [show m (guarded (Fitting room u) u) = _ from first, e]; rfl
  have whole : (m >>= f) (guarded (Fitting room u) u) = outcome (guarded (Fitting room u)) ((m >>= f) u) := fits
  rw [bind_err g, bind_err e] at whole
  have q : Fitting room t = Fitting room u := by unfold Fitting; rw [same]
  unfold RunFits Only
  rw [q]
  exact whole

/-- A successful run that `RunFits` makes the calls that it makes when the called programs also refuse what does not fit. -/
theorem makes_other {α : Type} {room : UInt64 → Nat} {l : List Calls} {f : SolanaM α} {g : SvmState} (h : Makes l f g) :
    ∀ (u : SvmState), g = guarded (Fitting room u) u → RunFits room f u → ∀ (a : α) (v : SvmState), f u = .ok a v → Makes l f u := by
  induction h with
  | quiet q => intro u e _ _ _ _; subst e; exact .quiet (quiet_other q)
  | next q _ ih =>
    intro u e fits a v run
    subst e
    have qu := quiet_other q
    refine .next qu fun x t e1 => ?_
    have same := qu.handler e1
    have first := qu.only (Fitting room u)
    have there : _ = _ := first
    rw [e1] at there
    have rest : _ = _ := run
    rw [bind_err e1] at rest
    exact ih x _ there t (by unfold Fitting; rw [same]) (fits_after fits first e1 same) a v rest
  | call c z _ ih =>
    intro u e fits a v run
    subst e
    have first := only_call (call_fits fits run)
    refine .call c (fun rc t e1 n => ?_) fun rc t e1 n => ?_
    · have there : _ = _ := first
      rw [e1] at there
      obtain ⟨-, x, w, bad⟩ := z rc _ there n
      have rest : _ = _ := fits.run run
      rw [bind_err there, bad] at rest
      cases rest
    · have there : _ = _ := first
      rw [e1] at there
      have same := call_handler e1
      have rest : _ = _ := run
      rw [bind_err e1] at rest
      exact ih rc _ there n t (by unfold Fitting; rw [same]) (fits_after fits first e1 same) a v rest

/-- `f` succeeds from `s`, and for some `room` the accounts of `K` lie `Beside` each other and the run `RunFits`. -/
def Roomy {α : Type} (K : UInt64 → Prop) (f : SolanaM α) (s : SvmState) : Prop :=
  ∃ room : UInt64 → Nat, (∀ y x, K y → K x → CallFrame.Beside room y x) ∧ RunFits room f s ∧ ∃ a t, f s = .ok a t

/-- The call `c`, and at the moment it is made every account of `K` still has the address it had in `s`. -/
def Kept (K : UInt64 → Prop) (s : SvmState) (c : Calls) : Calls := fun m i =>
  c m i ∧ ∀ y, K y → Account y → ∀ a, AddressOf y a → m a = s.mem a

/-- The call `c`, and if the run of `f` from `s` that makes it is `Roomy`, the call is `Kept`. Of a run that fails only `c` is said; the runtime takes its calls back. -/
def Settled {α : Type} (K : UInt64 → Prop) (f : SolanaM α) (s : SvmState) (c : Calls) : Calls := fun m i =>
  c m i ∧ (Roomy K f s → Kept K s c m i)

theorem makes_settled {α : Type} {K : UInt64 → Prop} {l : List Calls} {f : SolanaM α} {s : SvmState}
    (all : ∀ Q : Calls, Makes (l.map (Stable K (guarded Q s))) f (guarded Q s)) (plain : Makes (l.map (Stable K s)) f s) :
    Makes (l.map (Settled K f s)) f s := by
  by_cases roomy : Roomy K f s
  · obtain ⟨room, beside, fits, a, t, run⟩ := roomy
    have fence : Fenced K (guarded (Fitting room s) s) := ⟨room, beside, within_guarded room s⟩
    exact makes_other (Makes.rebase (fun _ _ _ p => ⟨p.1, fun _ => ⟨p.1, p.2 fence⟩⟩) (all (Fitting room s))) s rfl fits a t run
  · exact Makes.rebase (fun _ _ _ p => ⟨p.1, fun r => absurd r roomy⟩) plain

theorem slots_beside {room : UInt64 → Nat} {s : SvmState} {arr : UInt64} {n : Nat} (h : Spaced room s arr n) :
    ∀ y x, Slots s arr n y → Slots s arr n x → CallFrame.Beside room y x := by
  rintro _ _ ⟨i, li, rfl⟩ ⟨j, lj, rfl⟩
  exact h i j li lj

/-- The key of the account in slot `x` is none of the keys of the accounts in the slots `js`. -/
def KeyApart (s : SvmState) (arr x : UInt64) (js : List UInt64) : Prop :=
  ∀ j ∈ js, readPubkey s (s.readU64 (arr + 8 * x) + 8) ≠ readPubkey s (s.readU64 (arr + 8 * j) + 8)

theorem unwritten_slot {room : UInt64 → Nat} {s : SvmState} {arr x : UInt64} {n : Nat} {js : List UInt64} (inp : Input s arr n)
    (beside : Spaced room s arr n) (l : x.toNat < n) (small : ∀ j ∈ js, j.toNat < n) (keys : KeyApart s arr x js) :
    Unwritten (Slots s arr n) (At s arr js) (guarded (Fitting room s) s) (s.readU64 (arr + 8 * x)) where
  fence := ⟨room, slots_beside beside, within_guarded room s⟩
  mine := ⟨x, l, rfl⟩
  accounts := by rintro _ ⟨i, li, rfl⟩; exact inp.acc i li
  listed := by rintro _ ⟨j, m, rfl⟩; exact ⟨j, small j m, rfl⟩
  other := by rintro _ ⟨j, m, rfl⟩; exact keys j m

theorem input_guard {s : SvmState} {arr : UInt64} {n : Nat} (h : Input s arr n) (Q : Calls) : Input (guarded Q s) arr n :=
  ⟨h.low, h.high, h.acc, h.apart⟩

/-- **A sale.** `sell` orders the burn of the shares named in the instruction with the signature of the seller, the payment of
    the net amount out of the curve's escrow to the quote account given and that of the fee into the fee escrow, and calls
    nothing else. What the Token program does with the balances is not part of it. It
    succeeds only if the seller signed, the pool is filling and the net amount reaches the minimum of the instruction.
    The share mint and both escrows are the pool's own. The fee is at most the pool's stored rate on the amount, rounded
    up to the next atom, and payment and fee add up to the amount. The quote account is the one the instruction names
    (`PayoutAccount`): the program does not require the seller to own it.

    Of a successful run that `RunFits`, with accounts `Spaced` for the same `room`, two things more hold. At each call every
    account still has the address it had at the start (`Settled`). And if the curve account's key is none of the keys of
    the accounts that the calls may write, the recorded reserve falls by exactly the amount. -/
theorem sell_pays {arr data program : UInt64} {s : SvmState} (inp : Input s arr 9) (d : Near s data) (room : 2048 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) :
    let P := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let c := P 1 + 88
    let shares := s.readU64 (data + 1)
    let out := saleOut shares (s.readU64 (P 2 + 88 + Mint.supply)) (s.readU64 (c + Crv.reserve)) (s.readU64 (c + Crv.virtualQuote))
      (s.readU64 (c + Crv.virtualShares))
    let fee := saleFee out (s.readU64 (c + Crv.feeBps))
    Runs ((sale P shares (out - fee) fee).map (Settled (Slots s arr 9) (sell arr data program) s))
      (fun t => s.readU8 (P 0 + 1) ≠ 0 ∧ IsQuoteMint s (P 4) ∧ IsTokenProgram s (P 8) ∧
        (out - fee = 0 → s.readU8 (data + 17) = ACCEPT_ZERO) ∧ s.readU64 (data + 9) ≤ out - fee ∧ out ≤ s.readU64 (c + Crv.reserve) ∧
        s.readU8 (c + Crv.phase) = phaseOpen ∧ PoolAccounts s P c ∧ PayoutAccount s (P 6) (P 4 + 8) (P 1 + 8) ∧
        fee.toNat ≤ (out.toNat * (s.readU64 (c + Crv.feeBps)).toNat + 9999) / 10000 ∧ (out - fee).toNat + fee.toNat = out.toNat ∧
        ∀ room, Spaced room s arr 9 → RunFits room (sell arr data program) s → KeyApart s arr 1 tradeWrites →
          (t.readU64 (c + Crv.reserve)).toNat + out.toNat = (s.readU64 (c + Crv.reserve)).toNat)
      (sell arr data program) s := by
  intro P c shares out fee
  have plain := sell_within (program := program) inp d room top
  refine ⟨makes_settled (fun Q => (sell_within (program := program) (input_guard inp Q) d room top).1) plain.1, fun a t run => ?_⟩
  obtain ⟨g0, gq, gt, gz, g1, g2, g3, g4, g5, g6, g7, -⟩ := plain.2 a t run
  refine ⟨g0, gq, gt, gz, g1, g2, g3, g4, g5, g6, g7, fun big spaced fits keys => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, last⟩ := (sell_within (program := program) (s := guarded (Fitting big s) s) (input_guard inp _) d room top).2 a _ (fits.run run)
  exact last (unwritten_slot inp spaced (by decide) trade_small keys)


/-- **A purchase.** `buy` orders the transfer of the price into the curve's escrow and of the fee into the fee escrow out of the
    buyer's quote account and the mint of the shares to the account given, and calls nothing else. What the Token program does
    with the balances is not part of it. It succeeds only if the buyer
    signed, the pool is filling and the shares reach the minimum of the instruction. The share mint and both escrows are
    the pool's own, the fee is the pool's stored rate on the price rounded up to the next atom, and with a rate of at
    most 100 % price and fee together do not exceed the maximum of the instruction.

    Of a successful run that `RunFits`, with accounts `Spaced` for the same `room`, two things more hold. At each call every
    account still has the address it had at the start (`Settled`). And if the curve account's key is none of the keys of
    the accounts that the calls may write, the recorded reserve grows by exactly the price. -/
theorem buy_pays {arr data program : UInt64} {s : SvmState} (inp : Input s arr 10) (d : Near s data) (room : 2048 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (beside : data.toNat + 37 ≤ (s.readU64 (arr + 8 * 1)).toNat ∨ (s.readU64 (arr + 8 * 1)).toNat + extent ≤ data.toNat) :
    let P := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let c := P 1 + 88
    let bps := s.readU64 (c + Crv.feeBps)
    let net := min (UInt64.ofNat ((s.readU64 (data + 1)).toNat * BPS.toNat / (BPS + bps).toNat))
      (s.readU64 (c + Crv.target) - s.readU64 (c + Crv.reserve))
    let minted := UInt64.ofNat (net.toNat * (s.readU64 (c + Crv.virtualShares)).toNat / (s.readU64 (c + Crv.virtualQuote) + net).toNat)
    let fee := UInt64.ofNat ((net.toNat * bps.toNat + BPS.toNat - 1) / BPS.toNat)
    Runs ((purchase P net fee minted).map (Settled (Slots s arr 10) (buy arr data program) s))
      (fun t => s.readU8 (P 0 + 1) ≠ 0 ∧ IsQuoteMint s (P 4) ∧ IsTokenProgram s (P 8) ∧ s.readU8 (c + Crv.phase) = phaseOpen ∧ s.readU64 (data + 9) ≤ minted ∧
        PoolAccounts s P c ∧ fee.toNat = (net.toNat * bps.toNat + 9999) / 10000 ∧
        (bps.toNat ≤ 10000 → net.toNat + fee.toNat ≤ (s.readU64 (data + 1)).toNat) ∧
        ∀ room, Spaced room s arr 10 → RunFits room (buy arr data program) s → KeyApart s arr 1 tradeWrites →
          (t.readU64 (c + Crv.reserve)).toNat = (s.readU64 (c + Crv.reserve)).toNat + net.toNat)
      (buy arr data program) s := by
  intro P c bps net minted fee
  have plain := buy_within (program := program) inp d room top beside
  refine ⟨makes_settled (fun Q => (buy_within (program := program) (input_guard inp Q) d room top beside).1) plain.1, fun a t run => ?_⟩
  obtain ⟨g0, gq, gt, g1, g2, g3, g4, g5, -⟩ := plain.2 a t run
  refine ⟨g0, gq, gt, g1, g2, g3, g4, g5, fun big spaced fits keys => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, last⟩ := (buy_within (program := program) (s := guarded (Fitting big s) s) (input_guard inp _) d room top beside).2 a _ (fits.run run)
  exact last (unwritten_slot inp spaced (by decide) (fun j m => by have := trade_small j m; omega) keys)


/-- **A recovery reset.** It works only on an open pool of which no share exists, and orders at most one payment: the
    remaining reserve from the pool's escrow into the pool's own fee escrow, and nothing if that is zero. In a
    successful run that `RunFits`, with accounts `Spaced` for the same `room`, every account still has the address it had
    at the start when a call is made (`Settled`). -/
theorem reset_pays {arr program : UInt64} {s : SvmState} (inp : Input s arr 6) (room : 1024 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) :
    let P := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let c := P 0 + 88
    Runs ((payment ⟨P 5, P 2, P 4, P 3, P 0, s.readU64 (c + Crv.reserve)⟩).map (Settled (Slots s arr 6) (recoveryReset arr program) s))
      (fun t => s.readU8 (c + Crv.phase) = phaseOpen ∧ s.readU64 (P 1 + 88 + Mint.supply) = 0 ∧
        readPubkey s (P 1 + 8) = readPubkey s (c + Crv.shareMint) ∧ readPubkey s (P 2 + 8) = readPubkey s (c + Crv.escrow) ∧
        readPubkey s (P 3 + 8) = readPubkey s (c + Crv.feeEscrow) ∧ IsQuoteMint s (P 4) ∧ IsTokenProgram s (P 5) ∧
        t.readU64 (c + Crv.reserve) = 0)
      (recoveryReset arr program) s := by
  intro P c
  have plain := reset_within (program := program) inp room top
  exact ⟨makes_settled (fun Q => (reset_within (program := program) (input_guard inp Q) room top).1) plain.1, plain.2⟩


/-- **A sweep** of a curve that has not graduated, if it succeeds and `RunFits`, orders at most two payments, both to an
    account of the treasury: out of the reserve escrow what it holds above the recorded reserve, and out of the fee escrow
    all but the fees up to the buffer contribution. It needs no signature, and it leaves the recorded reserve as it is. The
    accounts are `Spaced`, and the curve account's key is neither that of an escrow nor that of the account paid: the sweep
    reads the phase again after each payment, and would close an escrow if a call could change it. -/
theorem sweep_pays {arr program : UInt64} {s : SvmState} (inp : Input s arr 7) (room : 4096 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (p : s.readU8 (s.readU64 (arr + 8 * 0) + 88 + Crv.phase) ≠ phaseGraduated)
    {big : UInt64 → Nat} (spaced : Spaced big s arr 7)
    (keys : KeyApart s arr 0 sweepWrites) (fits : RunFits big (sweep arr program) s) {u : Unit} {t : SvmState} (run : sweep arr program s = .ok u t) :
    let P := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let c := P 0 + 88
    Makes ((payment ⟨P 5, P 1, P 3, P 4, P 0, held s (P 1) - s.readU64 (c + Crv.reserve)⟩ ++
        payment ⟨P 5, P 2, P 3, P 4, P 0, held s (P 2) - keptFees s c⟩).map (Kept (Slots s arr 7) s)) (sweep arr program) s ∧
      IsQuoteMint s (P 3) ∧ IsTokenProgram s (P 5) ∧ Treasury s (P 4) ∧ readPubkey s (P 1 + 8) = readPubkey s (c + Crv.escrow) ∧
        readPubkey s (P 2 + 8) = readPubkey s (c + Crv.feeEscrow) ∧ s.readU64 (c + Crv.reserve) ≤ held s (P 1) ∧
        t.readU64 (c + Crv.reserve) = s.readU64 (c + Crv.reserve) := by
  intro P c
  have there := sweep_within (program := program) (s := guarded (Fitting big s) s) (input_guard inp _) room top p
    (unwritten_slot inp spaced (by decide) (by simp [sweepWrites]) keys)
  have fence : Fenced (Slots s arr 7) (guarded (Fitting big s) s) := ⟨big, slots_beside spaced, within_guarded big s⟩
  exact ⟨makes_other (Makes.rebase (g := Kept (Slots s arr 7) s) (fun _ _ _ q => ⟨q.1, q.2 fence⟩) there.1) s rfl fits u t run, there.2 u (guarded (Fitting big s) t) (fits.run run)⟩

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
