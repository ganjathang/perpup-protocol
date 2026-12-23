/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Graduation: where the reserve and the buffer are when a successful `GraduateV1` has opened the market. The statement is
  about the program's own checks before and after its calls to Core, the adapter and the matcher.
-/
import PerpUpG0003.Orders
import PerpUpG0003.LpHandlers
import PerpUpG0003.Wrapper.Graduate

set_option autoImplicit false

namespace PerpUpG0003.LpGraduate

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0003.LpHandlers
  PerpUpG0003.Wrapper

/-! ### The two checks -/

/-- Before the market is opened: the two token accounts that the list `v` holds as the reserve receiver (8) and the fee
    escrow (19) have as balances the reserve and the paid buffer of the curve record at `c`. -/
structure Received (v : SvmState) (arr c : UInt64) : Prop where
  reserve : v.readU64 (v.readU64 (arr + 8 * 8) + 88 + tokenAmount) = v.readU64 (c + Crv.reserve)
  buffer : v.readU64 (v.readU64 (arr + 8 * 19) + 88 + tokenAmount) = v.readU64 (c + Crv.bufferPaid)

/-- After the market is opened. `ctx` is the program's own block, whose word `Ctx.curve` names the curve record. -/
structure Graduated (v : SvmState) (arr ctx : UInt64) : Prop where
  /-- Both source accounts are empty. -/
  reserveEmpty : v.readU64 (v.readU64 (arr + 8 * 8) + 88 + tokenAmount) = 0
  bufferEmpty : v.readU64 (v.readU64 (arr + 8 * 19) + 88 + tokenAmount) = 0
  /-- The capital of the portfolio (15) is the curve's reserve. -/
  capital : v.readU64 (v.readU64 (arr + 8 * 15) + 88 + Pfl.capital) = v.readU64 (v.readU64 (ctx + Ctx.curve) + Crv.reserve)
  /-- The portfolio belongs to account 1, the pool, and is bound to the matcher context (16). -/
  owner : readPubkey v (v.readU64 (arr + 8 * 15) + 88 + Pfl.owner) = readPubkey v (v.readU64 (arr + 8 * 1) + 8)
  matcher : readPubkey v (v.readU64 (arr + 8 * 15) + 88 + Pfl.matcher) = readPubkey v (v.readU64 (arr + 8 * 16) + 8)
  /-- The buffer of the market (12) is the curve's paid buffer, and its reward goes to the address the program derived. -/
  buffer : v.readU64 (v.readU64 (arr + 8 * 12) + 88 + Mkt.buffer) = v.readU64 (v.readU64 (ctx + Ctx.curve) + Crv.bufferPaid)
  reward : readPubkey v (v.readU64 (arr + 8 * 12) + 88 + Mkt.rewardRecipient) = readPubkey v (ctx + Ctx.reward)

theorem balance_ok {a v : UInt64} {s t : SvmState} (h : balance a s = .ok v t) : v = s.readU64 (a + 88 + tokenAmount) ∧ t = s :=
  load64_ok.mp h

/-- What `checkReceived` accepts. -/
theorem received {arr c : UInt64} {u : Unit} {s t : SvmState} (h : checkReceived arr c s = .ok u t) : Received s arr c ∧ t = s := by
  steps [checkReceived, balance, acc_ok] at h
  exact ⟨⟨eq_of_beq h.1, eq_of_beq h.2.1⟩, h.2.2⟩

/-- A comparison of two keys, then the requirement that they are equal. -/
theorem compared {p q e : UInt64} {o : Bool} {u : Unit} {s t v : SvmState} (h1 : pubkeyEq p q s = .ok o t)
    (h2 : SolanaM.require o e t = .ok u v) : readPubkey s p = readPubkey s q ∧ v = s :=
  equal_ok.mp (bind_ok.mpr ⟨o, t, h1, h2⟩)

/-- What `checkDeposited` accepts. -/
theorem deposited {ctx arr : UInt64} {u : Unit} {s t : SvmState} (h : checkDeposited ctx arr s = .ok u t) :
    Graduated s arr ctx ∧ t = s := by
  unfold checkDeposited dataAt keyAt at h
  simp only [bind_assoc, pure_bind] at h
  obtain ⟨c, s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e1⟩ := load64_ok.mp h1
  subst s1
  obtain ⟨m, s2, h2, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e2⟩ := acc_ok.mp h2
  subst s2
  obtain ⟨p, s3, h3, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e3⟩ := acc_ok.mp h3
  subst s3
  obtain ⟨a8, s4, h4, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e4⟩ := acc_ok.mp h4
  subst s4
  obtain ⟨b8, s5, h5, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e5⟩ := balance_ok h5
  subst s5
  obtain ⟨_, s6, h6, h⟩ := bind_ok.mp h
  obtain ⟨q1, e6⟩ := require_ok.mp h6
  subst s6
  obtain ⟨a19, s7, h7, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e7⟩ := acc_ok.mp h7
  subst s7
  obtain ⟨b19, s8, h8, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e8⟩ := balance_ok h8
  subst s8
  obtain ⟨_, s9, h9, h⟩ := bind_ok.mp h
  obtain ⟨q2, e9⟩ := require_ok.mp h9
  subst s9
  obtain ⟨cap, s10, h10, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e10⟩ := load64_ok.mp h10
  subst s10
  obtain ⟨res, s11, h11, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e11⟩ := load64_ok.mp h11
  subst s11
  obtain ⟨_, s12, h12, h⟩ := bind_ok.mp h
  obtain ⟨q3, e12⟩ := require_ok.mp h12
  subst s12
  obtain ⟨k1, s13, h13, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e13⟩ := acc_ok.mp h13
  subst s13
  obtain ⟨o, s14, h14, h⟩ := bind_ok.mp h
  obtain ⟨_, s15, h15, h⟩ := bind_ok.mp h
  obtain ⟨own, e15⟩ := compared h14 h15
  subst s15
  obtain ⟨k16, s16, h16, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e16⟩ := acc_ok.mp h16
  subst s16
  obtain ⟨mt, s17, h17, h⟩ := bind_ok.mp h
  obtain ⟨_, s18, h18, h⟩ := bind_ok.mp h
  obtain ⟨mat, e18⟩ := compared h17 h18
  subst s18
  obtain ⟨buf, s19, h19, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e19⟩ := load64_ok.mp h19
  subst s19
  obtain ⟨paid, s20, h20, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e20⟩ := load64_ok.mp h20
  subst s20
  obtain ⟨_, s21, h21, h⟩ := bind_ok.mp h
  obtain ⟨q6, e21⟩ := require_ok.mp h21
  subst s21
  obtain ⟨rw, s22, h22, h⟩ := bind_ok.mp h
  obtain ⟨rew, e22⟩ := compared h22 h
  exact ⟨⟨eq_of_beq q1, eq_of_beq q2, eq_of_beq q3, own, mat, eq_of_beq q6, rew⟩, e22⟩

/-! ### The address of a pool -/

/-- The bytes a program address is the digest of, for the seeds of a pool: "curv", the mint, the epoch and the bump, then
    the program's id and "ProgramDerivedAddress". -/
def poolMessage (mint epoch : List UInt8) (bump : UInt8) (program : List UInt8) : List UInt8 :=
  [0x63, 0x75, 0x72, 0x76] ++ mint ++ epoch ++ [bump] ++ program ++
    [0x50, 0x72, 0x6f, 0x67, 0x72, 0x61, 0x6d, 0x44, 0x65, 0x72, 0x69, 0x76, 0x65, 0x64, 0x41, 0x64, 0x64, 0x72, 0x65, 0x73,
      0x73]

/-- The key whose 32 bytes are `digest`. -/
def keyOf (digest : List UInt8) : Pubkey := memReadPubkey (fun x => digest.getD x.toNat 0) 0

theorem bytes_split (s : SvmState) : ∀ (m n : Nat) (p : UInt64),
    s.readBytes p (m + n) = s.readBytes p m ++ s.readBytes (p + UInt64.ofNat m) n := by
  intro m
  induction m with
  | zero => intro n p; simp [SvmState.readBytes]
  | succ m ih =>
    intro n p
    have e : p + 1 + UInt64.ofNat m = p + UInt64.ofNat (m + 1) := by
      rw [UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm 1]; rfl
    rw [show m + 1 + n = (m + n) + 1 by omega, SvmState.readBytes, SvmState.readBytes, ih n (p + 1), e, List.cons_append]

theorem tag_bytes (s : SvmState) (a : UInt64) : (s.writeU32 a poolTag).readBytes a 4 = [0x63, 0x75, 0x72, 0x76] := by
  simp only [SvmState.readBytes, SvmState.readU8, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, UInt64.add_assoc,
    UInt64.reduceAdd]
  simp [poolTag]

theorem marker_bytes (s : SvmState) (a : UInt64) :
    ((((s.writeU64 (a + 8) 4930704311030084176).writeU64 (a + 16) 7224165664220082789).writeU32 (a + 24) 1936028260).writeU8
        (a + 28) 115).readBytes (a + 8) 21 =
      [0x50, 0x72, 0x6f, 0x67, 0x72, 0x61, 0x6d, 0x44, 0x65, 0x72, 0x69, 0x76, 0x65, 0x64, 0x41, 0x64, 0x64, 0x72, 0x65, 0x73,
        0x73] := by
  simp only [SvmState.readBytes, SvmState.readU8, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
    UInt64.add_assoc, UInt64.reduceAdd]
  simp [UInt64.add_right_inj]

/-! ### Writes inside the seed block -/

theorem past64 (v : SvmState) (a p q w : UInt64) (lp : p.toNat + 8 ≤ 184) (lq : q.toNat + 8 ≤ 184)
    (apart : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) (fit : a.toNat + 184 < 2 ^ 64) :
    (v.writeU64 (a + p) w).readU64 (a + q) = v.readU64 (a + q) := by
  have ep : (a + p).toNat = a.toNat + p.toNat := plus (by omega)
  have eq : (a + q).toNat = a.toNat + q.toNat := plus (by omega)
  exact (wrote64 v (p := a + p) (v := w) (by omega)).r64 (by omega) (by omega)

theorem past32 (v : SvmState) (a p q : UInt64) (w : UInt32) (lp : p.toNat + 4 ≤ 184) (lq : q.toNat + 8 ≤ 184)
    (apart : p.toNat + 4 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) (fit : a.toNat + 184 < 2 ^ 64) :
    (v.writeU32 (a + p) w).readU64 (a + q) = v.readU64 (a + q) := by
  have ep : (a + p).toNat = a.toNat + p.toNat := plus (by omega)
  have eq : (a + q).toNat = a.toNat + q.toNat := plus (by omega)
  exact (wrote32 v (p := a + p) (v := w) (by omega)).r64 (by omega) (by omega)

theorem past8 (v : SvmState) (a p q : UInt64) (w : UInt8) (lp : p.toNat + 1 ≤ 184) (lq : q.toNat + 8 ≤ 184)
    (apart : p.toNat + 1 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) (fit : a.toNat + 184 < 2 ^ 64) :
    (v.writeU8 (a + p) w).readU64 (a + q) = v.readU64 (a + q) := by
  have ep : (a + p).toNat = a.toNat + p.toNat := plus (by omega)
  have eq : (a + q).toNat = a.toNat + q.toNat := plus (by omega)
  exact (wrote8 v (p := a + p) (v := w)).r64 (by omega) (by omega)

theorem keep64 (v : SvmState) (a p w x : UInt64) (fit : a.toNat + 184 < 2 ^ 64) (lp : p.toNat + 8 ≤ 184)
    (out : x.toNat < a.toNat + p.toNat ∨ a.toNat + p.toNat + 8 ≤ x.toNat) : (v.writeU64 (a + p) w).mem x = v.mem x := by
  have e : (a + p).toNat = a.toNat + p.toNat := plus (by omega)
  exact (wrote64 v (p := a + p) (v := w) (by omega)).mem x (by omega)

theorem keep32 (v : SvmState) (a p x : UInt64) (w : UInt32) (fit : a.toNat + 184 < 2 ^ 64) (lp : p.toNat + 4 ≤ 184)
    (out : x.toNat < a.toNat + p.toNat ∨ a.toNat + p.toNat + 4 ≤ x.toNat) : (v.writeU32 (a + p) w).mem x = v.mem x := by
  have e : (a + p).toNat = a.toNat + p.toNat := plus (by omega)
  exact (wrote32 v (p := a + p) (v := w) (by omega)).mem x (by omega)

theorem keep8 (v : SvmState) (a p x : UInt64) (w : UInt8) (fit : a.toNat + 184 < 2 ^ 64) (lp : p.toNat + 1 ≤ 184)
    (out : x.toNat < a.toNat + p.toNat ∨ a.toNat + p.toNat + 1 ≤ x.toNat) : (v.writeU8 (a + p) w).mem x = v.mem x := by
  have e : (a + p).toNat = a.toNat + p.toNat := plus (by omega)
  exact (wrote8 v (p := a + p) (v := w)).mem x (by omega)

/-! ### The seed block of a pool -/

/-- The block as `checkPool` has written it when it takes the digest. -/
def seeded (w : SvmState) (a : UInt64) (bump : UInt8) (c program : UInt64) : SvmState :=
  (((((((((((((((((w.writeU32 a poolTag).writeU8 (a + 4) bump).writeU64 (a + 32) a).writeU64 (a + 40) 4).writeU64
    (a + 48) (c + Crv.mint)).writeU64 (a + 56) 32).writeU64 (a + 64) (c + Crv.epoch)).writeU64 (a + 72) 2).writeU64 (a + 8)
    4930704311030084176).writeU64 (a + 16) 7224165664220082789).writeU32 (a + 24) 1936028260).writeU8 (a + 28) 115).writeU64
    (a + 80) (a + 4)).writeU64 (a + 88) 1).writeU64 (a + 96) program).writeU64 (a + 104) 32).writeU64 (a + 112) (a + 8)).writeU64
    (a + 120) 21

theorem seeded_outside (w : SvmState) (a : UInt64) (bump : UInt8) (c program x : UInt64) (fit : a.toNat + 184 < 2 ^ 64)
    (out : x.toNat < a.toNat ∨ a.toNat + 184 ≤ x.toNat) : (seeded w a bump c program).mem x = w.mem x := by
  have near (p : UInt64) (n : Nat) (l : p.toNat + n ≤ 184) : x.toNat < a.toNat + p.toNat ∨ a.toNat + p.toNat + n ≤ x.toNat := by omega
  unfold seeded
  rw [keep64 _ a 120 _ x fit (by decide) (near _ 8 (by decide)), keep64 _ a 112 _ x fit (by decide) (near _ 8 (by decide)),
    keep64 _ a 104 _ x fit (by decide) (near _ 8 (by decide)), keep64 _ a 96 _ x fit (by decide) (near _ 8 (by decide)),
    keep64 _ a 88 _ x fit (by decide) (near _ 8 (by decide)), keep64 _ a 80 _ x fit (by decide) (near _ 8 (by decide)),
    keep8 _ a 28 x _ fit (by decide) (near _ 1 (by decide)), keep32 _ a 24 x _ fit (by decide) (near _ 4 (by decide)),
    keep64 _ a 16 _ x fit (by decide) (near _ 8 (by decide)), keep64 _ a 8 _ x fit (by decide) (near _ 8 (by decide)),
    keep64 _ a 72 _ x fit (by decide) (near _ 8 (by decide)), keep64 _ a 64 _ x fit (by decide) (near _ 8 (by decide)),
    keep64 _ a 56 _ x fit (by decide) (near _ 8 (by decide)), keep64 _ a 48 _ x fit (by decide) (near _ 8 (by decide)),
    keep64 _ a 40 _ x fit (by decide) (near _ 8 (by decide)), keep64 _ a 32 _ x fit (by decide) (near _ 8 (by decide)),
    keep8 _ a 4 x _ fit (by decide) (near _ 1 (by decide))]
  exact (wrote32 w (p := a) (by omega)).mem x (by omega)

theorem seeded_slices (w : SvmState) (a : UInt64) (bump : UInt8) (c program : UInt64) (fit : a.toNat + 184 < 2 ^ 64) :
    let z := seeded w a bump c program
    z.readU64 (a + 32) = a ∧ z.readU64 (a + 40) = 4 ∧ z.readU64 (a + 48) = c + Crv.mint ∧ z.readU64 (a + 56) = 32 ∧
      z.readU64 (a + 64) = c + Crv.epoch ∧ z.readU64 (a + 72) = 2 ∧ z.readU64 (a + 80) = a + 4 ∧ z.readU64 (a + 88) = 1 ∧
      z.readU64 (a + 96) = program ∧ z.readU64 (a + 104) = 32 ∧ z.readU64 (a + 112) = a + 8 ∧ z.readU64 (a + 120) = 21 := by
  intro z
  dsimp only [z, seeded]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | exact fit) only [past64, past32, past8, SvmState.readU64_writeU64_same]

theorem seeded_bytes (w : SvmState) (a : UInt64) (bump : UInt8) (c program : UInt64) (fit : a.toNat + 184 < 2 ^ 64) :
    let z := seeded w a bump c program
    z.readBytes a 4 = [0x63, 0x75, 0x72, 0x76] ∧ z.readBytes (a + 4) 1 = [bump] ∧
      z.readBytes (a + 8) 21 = [0x50, 0x72, 0x6f, 0x67, 0x72, 0x61, 0x6d, 0x44, 0x65, 0x72, 0x69, 0x76, 0x65, 0x64, 0x41, 0x64,
        0x64, 0x72, 0x65, 0x73, 0x73] := by
  intro z
  have e4 : (a + 4).toNat = a.toNat + 4 := plus (by simp; omega)
  have e8 : (a + 8).toNat = a.toNat + 8 := plus (by simp; omega)
  have near (x p : UInt64) (n : Nat) (d : x.toNat < a.toNat + p.toNat ∨ a.toNat + p.toNat + n ≤ x.toNat) :
      x.toNat < a.toNat + p.toNat ∨ a.toNat + p.toNat + n ≤ x.toNat := d
  refine ⟨?_, ?_, ?_⟩
  · refine (SvmState.readBytes_eq_of_mem_eq z (w.writeU32 a poolTag) a 4 (by omega) fun x x1 x2 => ?_).trans (tag_bytes w a)
    have low (p : UInt64) (n : Nat) (l : 4 ≤ p.toNat) : x.toNat < a.toNat + p.toNat ∨ a.toNat + p.toNat + n ≤ x.toNat := .inl (by omega)
    dsimp only [z, seeded]
    rw [keep64 _ a 120 _ x fit (by decide) (low _ 8 (by decide)), keep64 _ a 112 _ x fit (by decide) (low _ 8 (by decide)),
      keep64 _ a 104 _ x fit (by decide) (low _ 8 (by decide)), keep64 _ a 96 _ x fit (by decide) (low _ 8 (by decide)),
      keep64 _ a 88 _ x fit (by decide) (low _ 8 (by decide)), keep64 _ a 80 _ x fit (by decide) (low _ 8 (by decide)),
      keep8 _ a 28 x _ fit (by decide) (low _ 1 (by decide)), keep32 _ a 24 x _ fit (by decide) (low _ 4 (by decide)),
      keep64 _ a 16 _ x fit (by decide) (low _ 8 (by decide)), keep64 _ a 8 _ x fit (by decide) (low _ 8 (by decide)),
      keep64 _ a 72 _ x fit (by decide) (low _ 8 (by decide)), keep64 _ a 64 _ x fit (by decide) (low _ 8 (by decide)),
      keep64 _ a 56 _ x fit (by decide) (low _ 8 (by decide)), keep64 _ a 48 _ x fit (by decide) (low _ 8 (by decide)),
      keep64 _ a 40 _ x fit (by decide) (low _ 8 (by decide)), keep64 _ a 32 _ x fit (by decide) (low _ 8 (by decide)),
      keep8 _ a 4 x _ fit (by decide) (low _ 1 (by decide))]
  · refine (SvmState.readBytes_eq_of_mem_eq z ((w.writeU32 a poolTag).writeU8 (a + 4) bump) (a + 4) 1 (by omega)
      fun x x1 x2 => ?_).trans (by simp [SvmState.readBytes, SvmState.readU8, SvmState.writeU8])
    have low (p : UInt64) (n : Nat) (l : 5 ≤ p.toNat) : x.toNat < a.toNat + p.toNat ∨ a.toNat + p.toNat + n ≤ x.toNat := .inl (by omega)
    dsimp only [z, seeded]
    rw [keep64 _ a 120 _ x fit (by decide) (low _ 8 (by decide)), keep64 _ a 112 _ x fit (by decide) (low _ 8 (by decide)),
      keep64 _ a 104 _ x fit (by decide) (low _ 8 (by decide)), keep64 _ a 96 _ x fit (by decide) (low _ 8 (by decide)),
      keep64 _ a 88 _ x fit (by decide) (low _ 8 (by decide)), keep64 _ a 80 _ x fit (by decide) (low _ 8 (by decide)),
      keep8 _ a 28 x _ fit (by decide) (low _ 1 (by decide)), keep32 _ a 24 x _ fit (by decide) (low _ 4 (by decide)),
      keep64 _ a 16 _ x fit (by decide) (low _ 8 (by decide)), keep64 _ a 8 _ x fit (by decide) (low _ 8 (by decide)),
      keep64 _ a 72 _ x fit (by decide) (low _ 8 (by decide)), keep64 _ a 64 _ x fit (by decide) (low _ 8 (by decide)),
      keep64 _ a 56 _ x fit (by decide) (low _ 8 (by decide)), keep64 _ a 48 _ x fit (by decide) (low _ 8 (by decide)),
      keep64 _ a 40 _ x fit (by decide) (low _ 8 (by decide)), keep64 _ a 32 _ x fit (by decide) (low _ 8 (by decide))]
  · dsimp only [z, seeded]
    generalize ((((((((w.writeU32 a poolTag).writeU8 (a + 4) bump).writeU64 (a + 32) a).writeU64 (a + 40) 4).writeU64
      (a + 48) (c + Crv.mint)).writeU64 (a + 56) 32).writeU64 (a + 64) (c + Crv.epoch)).writeU64 (a + 72) 2) = y
    refine (SvmState.readBytes_eq_of_mem_eq _ _ (a + 8) 21 (by omega) fun x x1 x2 => ?_).trans (marker_bytes y a)
    have low (p : UInt64) (n : Nat) (l : 29 ≤ p.toNat) : x.toNat < a.toNat + p.toNat ∨ a.toNat + p.toNat + n ≤ x.toNat := .inl (by omega)
    rw [keep64 _ a 120 _ x fit (by decide) (low _ 8 (by decide)), keep64 _ a 112 _ x fit (by decide) (low _ 8 (by decide)),
      keep64 _ a 104 _ x fit (by decide) (low _ 8 (by decide)), keep64 _ a 96 _ x fit (by decide) (low _ 8 (by decide)),
      keep64 _ a 88 _ x fit (by decide) (low _ 8 (by decide)), keep64 _ a 80 _ x fit (by decide) (low _ 8 (by decide))]

/-! ### The pool check -/

/-- The words `checkPool` reads, where they lie: the block at `ctx` in the stack, and everything it names among the
    accounts. -/
structure Seeded (s : SvmState) (ctx pool : UInt64) : Prop where
  low : s.stackSp.toNat ≤ ctx.toNat
  high : ctx.toNat + 64 ≤ ACC_MEM_LO.toNat
  curve : ACC_MEM_LO.toNat ≤ (s.readU64 (ctx + Ctx.curve)).toNat ∧ (s.readU64 (ctx + Ctx.curve)).toNat + 64 < 2 ^ 63
  data : ACC_MEM_LO.toNat ≤ (s.readU64 (ctx + Ctx.data)).toNat ∧ (s.readU64 (ctx + Ctx.data)).toNat + 64 < 2 ^ 63
  program : ACC_MEM_LO.toNat ≤ (s.readU64 (ctx + Ctx.program)).toNat ∧ (s.readU64 (ctx + Ctx.program)).toNat + 32 < 2 ^ 63
  pool : Account pool

/-- **What `checkPool` accepts**: the key of the account is the digest of the pool's seeds under this program. The bump is
    the one named in the instruction data; that it is the canonical one is the Verifier's check and not stated here. -/
theorem pool_address {ctx pool : UInt64} {u : Unit} {s t : SvmState} (h : checkPool ctx pool s = .ok u t)
    (room : 184 ≤ s.stackSp.toNat) (at' : Seeded s ctx pool) :
    readPubkey s (pool + 8) = keyOf (Sha256.hash (poolMessage (s.readBytes (s.readU64 (ctx + Ctx.curve) + Crv.mint) 32)
      (s.readBytes (s.readU64 (ctx + Ctx.curve) + Crv.epoch) 2) (s.readU8 (s.readU64 (ctx + Ctx.data) + Bump.pool))
      (s.readBytes (s.readU64 (ctx + Ctx.program)) 32))) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toBitVec.isLt
  have l1 := at'.low; have l2 := at'.high
  have c1 := at'.curve; have d1 := at'.data; have p1 := at'.program; have q1 := at'.pool.1; have q2 := at'.pool.2
  steps [checkPool, poolSeeds, seedStart, part, seedsDiff] at h
  obtain ⟨a, w, al, rc, w', ⟨r, w2, sha, r0, cmp⟩, rc0, -⟩ := h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  have n : seedBlock.toNat = 184 := rfl
  have fit : a.toNat + 184 < 2 ^ 64 := by omega
  -- the context block is above the seed block
  have ctxw (o : UInt64) (l : o.toNat ≤ 56) : w.readU64 (ctx + o) = s.readU64 (ctx + o) := by
    have eo : (ctx + o).toNat = ctx.toNat + o.toNat := plus (by omega)
    exact read64_same (by omega) fun x x1 _ => us.mem x (by omega)
  have byte : w.readU8 (s.readU64 (ctx + Ctx.data) + Bump.pool) = s.readU8 (s.readU64 (ctx + Ctx.data) + Bump.pool) := by
    have eo : (s.readU64 (ctx + Ctx.data) + Bump.pool).toNat = (s.readU64 (ctx + Ctx.data)).toNat + 25 := plus (by simp [Bump.pool]; omega)
    exact us.mem _ (by omega)
  -- the program's id is read through the writes of the block
  have past (v : SvmState) (p x o : UInt64) (lp : p.toNat + 8 ≤ 184) (lo' : o.toNat ≤ 56) :
      (v.writeU64 (a + p) x).readU64 (ctx + o) = v.readU64 (ctx + o) := by
    have ep : (a + p).toNat = a.toNat + p.toNat := plus (by omega)
    have eo : (ctx + o).toNat = ctx.toNat + o.toNat := plus (by omega)
    exact (wrote64 v (p := a + p) (v := x) (by omega)).r64 (by omega) (by omega)
  have over32 (v : SvmState) (x : UInt32) (o : UInt64) (lo' : o.toNat ≤ 56) :
      (v.writeU32 a x).readU64 (ctx + o) = v.readU64 (ctx + o) := by
    have eo : (ctx + o).toNat = ctx.toNat + o.toNat := plus (by omega)
    exact (wrote32 v (p := a) (v := x) (by omega)).r64 (by omega) (by omega)
  have over8 (v : SvmState) (x : UInt8) (o : UInt64) (lo' : o.toNat ≤ 56) :
      (v.writeU8 (a + 4) x).readU64 (ctx + o) = v.readU64 (ctx + o) := by
    have ep : (a + 4).toNat = a.toNat + 4 := plus (by simp; omega)
    have eo : (ctx + o).toNat = ctx.toNat + o.toNat := plus (by omega)
    exact (wrote8 v (p := a + 4) (v := x)).r64 (by omega) (by omega)
  simp only [UInt64.reduceMul, UInt64.add_assoc, UInt64.reduceAdd] at sha
  rw [past _ _ _ _ (by decide) (by decide), past _ _ _ _ (by decide) (by decide), past _ _ _ _ (by decide) (by decide),
    past _ _ _ _ (by decide) (by decide), past _ _ _ _ (by decide) (by decide), past _ _ _ _ (by decide) (by decide),
    over8 _ _ _ (by decide), over32 _ _ _ (by decide), ctxw _ (by decide), ctxw _ (by decide), ctxw _ (by decide), byte] at sha
  generalize hb : s.readU8 (s.readU64 (ctx + Ctx.data) + Bump.pool) = bump at sha ⊢
  generalize hc : s.readU64 (ctx + Ctx.curve) = c at sha c1 ⊢
  generalize hd : s.readU64 (ctx + Ctx.program) = id at sha p1 ⊢
  generalize hz : seeded w a bump c id = z
  replace sha : sysSha256 (a + 32) 6 (a + 144) z = .ok r w2 := by rw [← hz]; exact sha
  have slices := seeded_slices w a bump c id fit
  obtain ⟨tag, one, mark⟩ := seeded_bytes w a bump c id fit
  rw [hz] at slices tag one mark
  have out (x : UInt64) (o : x.toNat < a.toNat ∨ a.toNat + 184 ≤ x.toNat) : z.mem x = w.mem x := hz ▸ seeded_outside w a bump c id x fit o
  -- what lies among the accounts is as in `s`
  have acc (p : UInt64) (k : Nat) (hp : ACC_MEM_LO.toNat ≤ p.toNat) (fp : p.toNat + k ≤ 2 ^ 64) : z.readBytes p k = s.readBytes p k :=
    SvmState.readBytes_eq_of_mem_eq z s p k fp fun x x1 _ => (out x (.inr (by omega))).trans (us.mem x (by omega))
  have em : (c + Crv.mint).toNat = c.toNat + 16 := plus (by simp [Crv.mint]; omega)
  have ee : (c + Crv.epoch).toNat = c.toNat + 12 := plus (by simp [Crv.epoch]; omega)
  have msg : z.readSliceVec (a + 32) 6 = poolMessage (s.readBytes (c + Crv.mint) 32) (s.readBytes (c + Crv.epoch) 2) bump
      (s.readBytes id 32) := by
    obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := slices
    simp only [SvmState.readSliceVec, UInt64.add_assoc, UInt64.reduceAdd, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11,
      UInt64.reduceToNat]
    rw [tag, one, mark, acc _ 32 (by omega) (by omega), acc _ 2 (by omega) (by omega), acc id 32 p1.1 (by omega)]
    simp only [poolMessage, List.append_assoc, List.append_nil]
  -- the digest
  have e32 : (a + 32).toNat = a.toNat + 32 := plus (by simp; omega)
  have e144 : (a + 144).toNat = a.toNat + 144 := plus (by simp; omega)
  have spec := (sysSha256_spec (a + 32) 6 (a + 144) z).2
  have ne (x : UInt64) (l : 0 < x.toNat) : x ≠ 0 := fun q => by rw [q] at l; exact absurd l (by decide)
  have aligned : (a + 32).toNat % 8 = 0 := Classical.byContradiction fun bad => by
    rw [(sysSha256_spec (a + 32) 6 (a + 144) z).1 (.inr (.inl ⟨by decide, .inr bad⟩))] at sha
    cases sha
  obtain ⟨s', ok, digest, frame⟩ := spec (ne _ (by omega)) (.inr ⟨ne _ (by omega), aligned⟩) (by decide) (by omega)
  rw [ok] at sha
  obtain ⟨rfl, rfl⟩ : (0 : UInt64) = r ∧ s' = w2 := by simpa using sha
  rw [show (6 : UInt64).toNat = 6 from rfl, msg] at digest
  have same : readPubkey s' (a + 144) = readPubkey s' (pool + 8) := by
    split at cmp
    · rename_i q; exact of_decide_eq_true q
    · obtain ⟨rfl, -⟩ := pure_ok.mp cmp
      exact absurd rc0 (by decide)
  have e8 : (pool + 8).toNat = pool.toNat + 8 := plus (by simp; omega)
  have still : readPubkey s' (pool + 8) = readPubkey s (pool + 8) := by
    refine key_same (by omega) fun x x1 x2 => ?_
    exact (frame x (.inr (by omega))).trans ((out x (.inr (by omega))).trans (us.mem x (by omega)))
  rw [← still, ← same, keyOf, ← digest]
  simp [SvmState.readBytes, SvmState.readU8, memReadPubkey, memReadU64, memReadU32, readPubkey, SvmState.readU64,
    SvmState.readU32, UInt64.add_assoc]

/-! ### The run -/

/-- What `GraduateV1` does up to and including the Curve's handover. It gives the block and the price words it allocated
    and the curve record. -/
def handedOver (arr data program : UInt64) : SolanaM (UInt64 × UInt64 × UInt64) := do
  let ctx ← stackAlloc Ctx.block
  let values ← stackAlloc 48
  storeU64 ctx Ctx.list arr
  storeU64 ctx Ctx.data data
  storeU64 ctx Ctx.program program
  checkFixed arr
  let c ← curveRecord arr
  storeU64 ctx Ctx.curve c
  checkRelease arr c program
  checkAddresses ctx
  checkFundings arr data
  createAccounts ctx
  callHandover ctx arr
  return (ctx, values, c)

/-- The instruction is that, followed by the rest. -/
theorem graduate_split (arr data program : UInt64) :
    graduate arr data program = handedOver arr data program >>= fun (r : UInt64 × UInt64 × UInt64) => (do
      checkReceived arr r.2.2
      readEvidence arr r.2.2 r.2.1
      openMarket r.1 arr r.2.1
      checkDeposited r.1 arr
      closeReceiver r.1 arr
      writePool r.1 arr r.2.1) := by
  unfold graduate handedOver
  simp only [bind_assoc, pure_bind]

/-- The seven orders of `openMarket`, from the state `x` to the state `v`, each given in the state the one before it left.
    The second and the fifth move money: the paid buffer from the fee escrow (19) into the market (12), with operation 24,
    and the reserve from the receiver (8) into the portfolio (15), with operation 6. -/
def Ordered (ctx arr values : UInt64) (x v : SvmState) : Prop :=
  ∃ o1 o2 o3 o4 o5 o6 : SvmState,
    callCreateMarket ctx arr (x.readU64 values) (x.readU64 (values + 16 + Policy.Cap.maxOi)) x = .ok () o1 ∧
      callDeposit ctx (o1.readU64 (arr + 8 * 12)) (o1.readU64 (arr + 8 * 19)) 24
        (o1.readU64 (x.readU64 (ctx + Ctx.curve) + Crv.bufferPaid)) o1 = .ok () o2 ∧
      callInitAdapter ctx arr o2 = .ok () o3 ∧ callInitPortfolio ctx arr o3 = .ok () o4 ∧
      callDeposit ctx (o4.readU64 (arr + 8 * 15)) (o4.readU64 (arr + 8 * 8)) 6
        (o4.readU64 (x.readU64 (ctx + Ctx.curve) + Crv.reserve)) o4 = .ok () o5 ∧
      callInitMatcher ctx arr (o5.readU64 (values + 16 + Policy.Cap.inventory)) (o5.readU64 (values + 16 + Policy.Cap.fill)) o5
        = .ok () o6 ∧
      callBindMatcher ctx arr o6 = .ok () v

theorem opened {ctx arr values : UInt64} {x v : SvmState} {u : Unit} (h : openMarket ctx arr values x = .ok u v) :
    Ordered ctx arr values x v := by
  steps [openMarket, acc_ok] at h
  obtain ⟨_, o1, h1, _, o2, h2, _, o3, h3, _, o4, h4, _, o5, h5, _, o6, h6, h7⟩ := h
  exact ⟨o1, o2, o3, o4, o5, o6, h1, h2, h3, h4, h5, h6, h7⟩

/-! ### Checks that only read -/

/-- A step that leaves the state as it was when it succeeds. -/
def Reads {α : Type} (f : SolanaM α) : Prop := ∀ s a t, f s = .ok a t → t = s

theorem reads_bind {α β : Type} {f : SolanaM α} {g : α → SolanaM β} (hf : Reads f) (hg : ∀ a, Reads (g a)) : Reads (f >>= g) := by
  intro s b t h
  obtain ⟨a, u, h1, h2⟩ := bind_ok.mp h
  have e := hf _ _ _ h1
  subst e
  exact hg _ _ _ _ h2

theorem fixed_reads (arr : UInt64) : Reads (checkFixed arr) := by
  have word (p o : UInt64) : Reads (loadU64 p o) := fun _ _ _ h => (load64_ok.mp h).2
  have sign (a : UInt64) : Reads (AccountView.isSigner a) := fun _ _ _ h => (signer_ok.mp h).2
  have write (a : UInt64) : Reads (AccountView.isWritable a) := fun _ _ _ h => (writable_ok.mp h).2
  have need (c : Bool) (e : UInt64) : Reads (SolanaM.require c e) := fun _ _ _ h => (require_ok.mp h).2
  have give (b : Bool) : Reads (pure b : SolanaM Bool) := fun _ _ _ h => (pure_ok.mp h).2
  have give' (p : UInt64) : Reads (pure p : SolanaM UInt64) := fun _ _ _ h => (pure_ok.mp h).2
  have byte (p : UInt64) : Reads (rawLoadU8 p) := fun _ _ _ h => by
    simp only [rawLoadU8] at h
    cases h
    rfl
  unfold checkFixed Wrapper.requireWritable systemKey keyIs keyAt acc
  repeat' (first
    | refine reads_bind ?_ (fun _ => ?_)
    | exact word _ _
    | exact sign _
    | exact write _
    | exact need _ _
    | exact give _
    | exact give' _
    | exact byte _)

/-- What `curveRecord` returns: the data of account 24. It changes nothing. -/
theorem curve_ok {arr c : UInt64} {s t : SvmState} (h : curveRecord arr s = .ok c t) : c = s.readU64 (arr + 8 * 24) + 88 ∧ t = s := by
  unfold curveRecord keyAt at h
  simp only [bind_assoc, pure_bind] at h
  obtain ⟨a24, s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨e1, r1⟩ := acc_ok.mp h1
  subst s1
  obtain ⟨a23, s2, h2, h⟩ := bind_ok.mp h
  obtain ⟨-, r2⟩ := acc_ok.mp h2
  subst s2
  obtain ⟨o, s3, h3, h⟩ := bind_ok.mp h
  obtain ⟨_, s4, h4, h⟩ := bind_ok.mp h
  obtain ⟨-, r4⟩ := compared h3 h4
  subst s4
  obtain ⟨len, s5, h5, h⟩ := bind_ok.mp h
  obtain ⟨-, r5⟩ := len_ok.mp h5
  subst s5
  obtain ⟨_, s6, h6, h⟩ := bind_ok.mp h
  obtain ⟨-, r6⟩ := require_ok.mp h6
  subst s6
  obtain ⟨mg, s7, h7, h⟩ := bind_ok.mp h
  obtain ⟨-, r7⟩ := load64_ok.mp h7
  subst s7
  obtain ⟨_, s8, h8, h⟩ := bind_ok.mp h
  obtain ⟨-, r8⟩ := require_ok.mp h8
  subst s8
  obtain ⟨a9, s9, h9, h⟩ := bind_ok.mp h
  obtain ⟨-, r9⟩ := acc_ok.mp h9
  subst s9
  obtain ⟨_, s10, h10, h⟩ := bind_ok.mp h
  obtain ⟨-, r10⟩ := key_ok.mp h10
  subst s10
  obtain ⟨ec, et⟩ := pure_ok.mp h
  subst a24
  exact ⟨ec, et⟩

/-- `checkRelease` changes nothing. -/
theorem release_ok {arr c program : UInt64} {u : Unit} {s t : SvmState} (h : checkRelease arr c program s = .ok u t) : t = s := by
  unfold checkRelease at h
  obtain ⟨rel, s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, r1⟩ := acc_ok.mp h1
  subst s1
  obtain ⟨len, s2, h2, h⟩ := bind_ok.mp h
  obtain ⟨-, r2⟩ := len_ok.mp h2
  subst s2
  obtain ⟨_, s3, h3, h⟩ := bind_ok.mp h
  obtain ⟨-, r3⟩ := require_ok.mp h3
  subst s3
  obtain ⟨_, s4, h4, h⟩ := bind_ok.mp h
  obtain ⟨-, r4⟩ := key_ok.mp h4
  subst s4
  obtain ⟨o, s5, h5, h⟩ := bind_ok.mp h
  exact (compared h5 h).2

/-! ### The instruction -/

/-- **A successful graduation.** The payer (account 0) signed and is writable; the instruction asks no other identity of
    whoever sends it. Account 1 has the key of the pool's address. The run goes from `s` to `t` through these states:
    after the Curve's handover (`w`) the two receivers hold exactly the reserve and the buffer of the curve record; the
    price evidence is read (`x`); the market is opened by its seven orders, ending in `v`; at `v` both receivers are
    empty, the portfolio's capital is the reserve, the market's buffer is the buffer and the portfolio belongs to account 1;
    the receivers are closed (`q`) and the pool is written.

    The names of the accounts in a state are those that the program's list holds then. That the calls leave the list and
    the curve record as they were is not proved. -/
theorem graduate_success {arr data program : UInt64} {s t : SvmState} {u : Unit} (i : Input s arr 30)
    (room : 4096 ≤ s.stackSp.toNat) (named : ACC_MEM_LO.toNat ≤ data.toNat ∧ data.toNat + 64 < 2 ^ 63)
    (own : ACC_MEM_LO.toNat ≤ program.toNat ∧ program.toNat + 32 < 2 ^ 63) (h : graduate arr data program s = .ok u t) :
    (s.readU8 (s.readU64 (arr + 8 * 0) + 1) ≠ 0 ∧ s.readU8 (s.readU64 (arr + 8 * 0) + 2) ≠ 0) ∧
      readPubkey s (s.readU64 (arr + 8 * 1) + 8) = keyOf (Sha256.hash (poolMessage
        (s.readBytes (s.readU64 (arr + 8 * 24) + 88 + Crv.mint) 32) (s.readBytes (s.readU64 (arr + 8 * 24) + 88 + Crv.epoch) 2)
        (s.readU8 (data + Bump.pool)) (s.readBytes program 32))) ∧
      ∃ (ctx values c : UInt64) (w x v q : SvmState), handedOver arr data program s = .ok (ctx, values, c) w ∧
        checkReceived arr c w = .ok () w ∧ Received w arr c ∧ readEvidence arr c values w = .ok () x ∧
        openMarket ctx arr values x = .ok () v ∧ Ordered ctx arr values x v ∧ checkDeposited ctx arr v = .ok () v ∧
        Graduated v arr ctx ∧ closeReceiver ctx arr v = .ok () q ∧ writePool ctx arr values q = .ok u t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  rw [graduate_split] at h
  obtain ⟨⟨ctx', values', c'⟩, w, hand, rest⟩ := bind_ok.mp h
  have h := hand
  unfold handedOver at h
  obtain ⟨ctx, s1, a1, h⟩ := bind_ok.mp h
  obtain ⟨e1, sp1, us1⟩ := alloc_ok a1 (by decide) (by change 64 ≤ s.stackSp.toNat; omega)
  obtain ⟨values, s2, a2, h⟩ := bind_ok.mp h
  have n64 : (64 : UInt64).toNat = 64 := rfl
  have n48 : (48 : UInt64).toNat = 48 := rfl
  have e1' : ctx.toNat + 64 = s.stackSp.toNat := e1
  have low1 := us1.low
  have room1 := us1.room
  have n1 : Ctx.block.toNat = 64 := rfl
  obtain ⟨e2, sp2, us2⟩ := alloc_ok a2 (by decide) (by rw [sp1]; omega)
  have below : values.toNat + 48 = ctx.toNat := by rw [← n48, ← sp1]; exact e2
  obtain ⟨_, s3, a3, h⟩ := bind_ok.mp h
  obtain rfl := store64_ok.mp a3
  obtain ⟨_, s4, a4, h⟩ := bind_ok.mp h
  obtain rfl := store64_ok.mp a4
  obtain ⟨_, s5, a5, h⟩ := bind_ok.mp h
  obtain rfl := store64_ok.mp a5
  -- the three words of the block lie below the list, and no account is in the stack
  have keep (x : UInt64) (above : s.stackSp.toNat ≤ x.toNat) :
      (((s2.writeU64 (ctx + Ctx.list) arr).writeU64 (ctx + Ctx.data) data).writeU64 (ctx + Ctx.program) program).mem x = s.mem x := by
    have c8 : (ctx + 8).toNat = ctx.toNat + 8 := plus (by simp; omega)
    have c16 : (ctx + 16).toNat = ctx.toNat + 16 := plus (by simp; omega)
    have c0 : (ctx + Ctx.list).toNat = ctx.toNat := by rw [show ctx + Ctx.list = ctx from UInt64.add_zero ctx]
    have c8' : (ctx + Ctx.data).toNat = ctx.toNat + 8 := c8
    have c16' : (ctx + Ctx.program).toNat = ctx.toNat + 16 := c16
    rw [(wrote64 _ (by omega)).mem x (by omega), (wrote64 _ (by omega)).mem x (by omega), (wrote64 _ (by omega)).mem x (by omega),
      us2.mem x (by rw [sp1]; omega), us1.mem x above]
  generalize hz : ((s2.writeU64 (ctx + Ctx.list) arr).writeU64 (ctx + Ctx.data) data).writeU64 (ctx + Ctx.program) program = z at h keep
  obtain ⟨_, s6, a6, h⟩ := bind_ok.mp h
  have fixed : z.readU8 (z.readU64 (arr + 8 * 0) + 1) ≠ 0 ∧ z.readU8 (z.readU64 (arr + 8 * 0) + 2) ≠ 0 := by
    unfold checkFixed at a6
    obtain ⟨p, t1, b1, a6⟩ := bind_ok.mp a6
    obtain ⟨rfl, f1⟩ := acc_ok.mp b1
    subst t1
    obtain ⟨sg, t2, b2, a6⟩ := bind_ok.mp a6
    obtain ⟨rfl, f2⟩ := signer_ok.mp b2
    subst t2
    obtain ⟨_, t3, b3, a6⟩ := bind_ok.mp a6
    obtain ⟨signed, f3⟩ := require_ok.mp b3
    subst t3
    obtain ⟨p', t4, b4, a6⟩ := bind_ok.mp a6
    obtain ⟨rfl, f4⟩ := acc_ok.mp b4
    subst t4
    obtain ⟨_, t5, b5, -⟩ := bind_ok.mp a6
    unfold Wrapper.requireWritable at b5
    obtain ⟨wr, t6, b6, b5⟩ := bind_ok.mp b5
    obtain ⟨rfl, f6⟩ := writable_ok.mp b6
    subst t6
    obtain ⟨writable, -⟩ := require_ok.mp b5
    exact ⟨by simpa using signed, by simpa using writable⟩
  have sender : s.readU8 (s.readU64 (arr + 8 * 0) + 1) ≠ 0 ∧ s.readU8 (s.readU64 (arr + 8 * 0) + 2) ≠ 0 := by
    have acc0 := i.acc 0 (by decide)
    have big := acc0.2
    have slot : z.readU64 (arr + 8 * 0) = s.readU64 (arr + 8 * 0) := by
      have e : (arr + 8 * 0).toNat = arr.toNat := by rw [show arr + 8 * 0 = arr from UInt64.add_zero arr]
      exact read64_same (by omega) fun x x1 _ => keep x (by omega)
    have byte (o : UInt64) (l : o.toNat ≤ 8) : z.readU8 (s.readU64 (arr + 8 * 0) + o) = s.readU8 (s.readU64 (arr + 8 * 0) + o) := by
      have e : (s.readU64 (arr + 8 * 0) + o).toNat = (s.readU64 (arr + 8 * 0)).toNat + o.toNat := plus (by omega)
      have := acc0.1
      exact keep _ (by omega)
    rw [slot, byte 1 (by decide), byte 2 (by decide)] at fixed
    exact fixed
  refine ⟨sender, ?_⟩
  obtain ⟨c, s7, a7, h⟩ := bind_ok.mp h
  obtain ⟨_, s8, a8, h⟩ := bind_ok.mp h
  obtain ⟨_, s9, a9, h⟩ := bind_ok.mp h
  obtain ⟨_, s10, a10, h⟩ := bind_ok.mp h
  obtain ⟨_, s11, a11, h⟩ := bind_ok.mp h
  obtain ⟨_, s12, a12, h⟩ := bind_ok.mp h
  obtain ⟨_, s13, a13, h⟩ := bind_ok.mp h
  obtain ⟨e, ew⟩ := pure_ok.mp h
  subst ew
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  subst ctx' values' c'
  -- the pool's address is checked before the accounts are created
  have e6 := fixed_reads arr _ _ _ a6
  subst s6
  obtain ⟨ec, e7⟩ := curve_ok a7
  subst s7 c
  have a8' := store64_ok.mp a8
  have e9 := release_ok a9
  subst e9
  have address : readPubkey s (s.readU64 (arr + 8 * 1) + 8) = keyOf (Sha256.hash (poolMessage
      (s.readBytes (s.readU64 (arr + 8 * 24) + 88 + Crv.mint) 32) (s.readBytes (s.readU64 (arr + 8 * 24) + 88 + Crv.epoch) 2)
      (s.readU8 (data + Bump.pool)) (s.readBytes program 32))) := by
    have c8 : (ctx + 8).toNat = ctx.toNat + 8 := plus (by simp; omega)
    have c16 : (ctx + 16).toNat = ctx.toNat + 16 := plus (by simp; omega)
    have c24 : (ctx + 24).toNat = ctx.toNat + 24 := plus (by simp; omega)
    have c0 : ctx + Ctx.list = ctx := UInt64.add_zero ctx
    subst a8'
    have over (x : UInt64) (above : s.stackSp.toNat ≤ x.toNat) : (z.writeU64 (ctx + Ctx.curve) (z.readU64 (arr + 8 * 24) + 88)).mem x = s.mem x := by
      have e : (ctx + Ctx.curve).toNat = ctx.toNat + 24 := c24
      exact ((wrote64 z (by omega)).mem x (by omega)).trans (keep x above)
    have slot (k : UInt64) (l : k.toNat < 30) : (arr + 8 * k).toNat = arr.toNat + 8 * k.toNat := by
      have e8 : (8 * k).toNat = 8 * k.toNat := by rw [UInt64.toNat_mul]; simp; omega
      rw [plus (by omega), e8]
    have at24 : z.readU64 (arr + 8 * 24) = s.readU64 (arr + 8 * 24) := by
      have e := slot 24 (by decide)
      have n : (24 : UInt64).toNat = 24 := rfl
      exact read64_same (by omega) fun x x1 _ => keep x (by omega)
    rw [at24] at a10 over
    unfold checkAddresses at a10
    obtain ⟨list, t1, b1, a10⟩ := bind_ok.mp a10
    obtain ⟨el, et1⟩ := load64_ok.mp b1
    subst et1
    obtain ⟨pool, t2, b2, a10⟩ := bind_ok.mp a10
    obtain ⟨ep, et2⟩ := acc_ok.mp b2
    subst et2
    obtain ⟨_, t3, hp, -⟩ := bind_ok.mp a10
    generalize hy : z.writeU64 (ctx + Ctx.curve) (s.readU64 (arr + 8 * 24) + 88) = y at hp el ep over
    have acc24 := i.acc 24 (by decide)
    have acc1 := i.acc 1 (by decide)
    have big24 := acc24.2
    have low24 := acc24.1
    have cur : y.readU64 (ctx + Ctx.curve) = s.readU64 (arr + 8 * 24) + 88 := by rw [← hy]; exact SvmState.readU64_writeU64_same ..
    have word (o : UInt64) (l : o.toNat + 8 ≤ 24) : y.readU64 (ctx + o) = z.readU64 (ctx + o) := by
      have eo : (ctx + o).toNat = ctx.toNat + o.toNat := plus (by omega)
      have e : (ctx + Ctx.curve).toNat = ctx.toNat + 24 := c24
      rw [← hy]
      exact (wrote64 z (by omega)).r64 (by omega) (by omega)
    have wlist : y.readU64 (ctx + Ctx.list) = arr := by
      rw [word _ (by decide), ← hz]
      have e0 : (ctx + Ctx.list).toNat = ctx.toNat := by rw [c0]
      have e1 : (ctx + Ctx.data).toNat = ctx.toNat + 8 := c8
      have e2 : (ctx + Ctx.program).toNat = ctx.toNat + 16 := c16
      rw [(wrote64 _ (p := ctx + Ctx.program) (by omega)).r64 (by omega) (by omega),
        (wrote64 _ (p := ctx + Ctx.data) (by omega)).r64 (by omega) (by omega)]
      exact SvmState.readU64_writeU64_same ..
    have wdata : y.readU64 (ctx + Ctx.data) = data := by
      rw [word _ (by decide), ← hz]
      have e1 : (ctx + Ctx.data).toNat = ctx.toNat + 8 := c8
      have e2 : (ctx + Ctx.program).toNat = ctx.toNat + 16 := c16
      rw [(wrote64 _ (p := ctx + Ctx.program) (by omega)).r64 (by omega) (by omega)]
      exact SvmState.readU64_writeU64_same ..
    have wprog : y.readU64 (ctx + Ctx.program) = program := by
      rw [word _ (by decide), ← hz]
      exact SvmState.readU64_writeU64_same ..
    have listed : y.readU64 (arr + 8 * 1) = s.readU64 (arr + 8 * 1) := by
      have e := slot 1 (by decide)
      have n : (1 : UInt64).toNat = 1 := rfl
      exact read64_same (by omega) fun x x1 _ => over x (by omega)
    have spy : y.stackSp = values := by rw [← hy, ← hz]; exact sp2
    have pooled : pool = s.readU64 (arr + 8 * 1) := by rw [ep, el, c0] at *; rw [wlist]; exact listed
    have seeded' : Seeded y ctx pool := by
      refine ⟨by rw [spy]; omega, by omega, ?_, ?_, ?_, by rw [pooled]; exact acc1⟩
      · rw [cur]
        have e : (s.readU64 (arr + 8 * 24) + 88).toNat = (s.readU64 (arr + 8 * 24)).toNat + 88 := plus (by simp only [UInt64.reduceToNat]; omega)
        omega
      · rw [wdata]; exact named
      · rw [wprog]; exact own
    have found := pool_address hp (by rw [spy]; omega) seeded'
    rw [cur, wdata, wprog, pooled] at found
    have bytes (p : UInt64) (k : Nat) (hp : ACC_MEM_LO.toNat ≤ p.toNat) (fp : p.toNat + k ≤ 2 ^ 64) : y.readBytes p k = s.readBytes p k :=
      SvmState.readBytes_eq_of_mem_eq y s p k fp fun x x1 _ => over x (by omega)
    have big1 := acc1.2
    have low1' := acc1.1
    have key : readPubkey y (s.readU64 (arr + 8 * 1) + 8) = readPubkey s (s.readU64 (arr + 8 * 1) + 8) := by
      have e : (s.readU64 (arr + 8 * 1) + 8).toNat = (s.readU64 (arr + 8 * 1)).toNat + 8 := plus (by simp only [UInt64.reduceToNat]; omega)
      exact key_same (by omega) fun x x1 _ => over x (by omega)
    have cm : (s.readU64 (arr + 8 * 24) + 88 + Crv.mint).toNat = (s.readU64 (arr + 8 * 24)).toNat + 104 := by
      have e : (s.readU64 (arr + 8 * 24) + 88).toNat = (s.readU64 (arr + 8 * 24)).toNat + 88 := plus (by simp only [UInt64.reduceToNat]; omega)
      rw [plus (by simp only [Crv.mint, UInt64.reduceToNat]; omega), e]; rfl
    have ce : (s.readU64 (arr + 8 * 24) + 88 + Crv.epoch).toNat = (s.readU64 (arr + 8 * 24)).toNat + 100 := by
      have e : (s.readU64 (arr + 8 * 24) + 88).toNat = (s.readU64 (arr + 8 * 24)).toNat + 88 := plus (by simp only [UInt64.reduceToNat]; omega)
      rw [plus (by simp only [Crv.epoch, UInt64.reduceToNat]; omega), e]; rfl
    have cb : (data + Bump.pool).toNat = data.toNat + 25 := plus (by simp only [Bump.pool, UInt64.reduceToNat]; omega)
    have byte : y.readU8 (data + Bump.pool) = s.readU8 (data + Bump.pool) := over _ (by omega)
    rw [bytes _ 32 (by omega) (by omega), bytes _ 2 (by omega) (by omega), bytes program 32 own.1 (by omega), byte, key] at found
    exact found
  refine ⟨address, ?_⟩
  obtain ⟨_, w1, a14, h14⟩ := bind_ok.mp rest
  obtain ⟨got, e14⟩ := received a14
  rw [e14] at a14 h14
  obtain ⟨_, x, a15, h15⟩ := bind_ok.mp h14
  obtain ⟨_, v, a16, h16⟩ := bind_ok.mp h15
  obtain ⟨_, y, a17, h17⟩ := bind_ok.mp h16
  obtain ⟨_, q, a18, a19⟩ := bind_ok.mp h17
  obtain ⟨done, e17⟩ := deposited a17
  rw [e17] at a17 a18
  exact ⟨_, _, _, _, x, v, q, hand, a14, got, a15, a16, opened a16, a17, done, a18, a19⟩

end PerpUpG0003.LpGraduate
