/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A request to deposit or to redeem passes the check of its record: it is this program's, belongs to the pool, and lies at the
  address of the pool, the person and the number in it.
-/
import PerpUpG0004.CheckGoes
import PerpUpG0004.LpRequestSteps

set_option autoImplicit false

namespace PerpUpG0004.RequestGoes

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpSteps
open PerpUpG0004.MarketUse PerpUpG0004.CheckGoes
open PerpUpG0004.AddressSearch (key_bytes)
open PerpUpG0004.LpRequestSteps (IsRequest)

theorem over64 (v : SvmState) (a p q w : UInt64) (lp : p.toNat + 8 ≤ 232) (lq : q.toNat + 8 ≤ 232)
    (apart : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) (fit : a.toNat + 232 < 2 ^ 64) :
    (v.writeU64 (a + p) w).readU64 (a + q) = v.readU64 (a + q) := by
  have ep : (a + p).toNat = a.toNat + p.toNat := plus (by omega)
  have eq : (a + q).toNat = a.toNat + q.toNat := plus (by omega)
  exact (wrote64 v (p := a + p) (v := w) (by omega)).r64 (by omega) (by omega)

theorem over32 (v : SvmState) (a p q : UInt64) (w : UInt32) (lp : p.toNat + 4 ≤ 232) (lq : q.toNat + 8 ≤ 232)
    (apart : p.toNat + 4 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) (fit : a.toNat + 232 < 2 ^ 64) :
    (v.writeU32 (a + p) w).readU64 (a + q) = v.readU64 (a + q) := by
  have ep : (a + p).toNat = a.toNat + p.toNat := plus (by omega)
  have eq : (a + q).toNat = a.toNat + q.toNat := plus (by omega)
  exact (wrote32 v (p := a + p) (v := w) (by omega)).r64 (by omega) (by omega)

theorem over8 (v : SvmState) (a p q : UInt64) (w : UInt8) (lp : p.toNat + 1 ≤ 232) (lq : q.toNat + 8 ≤ 232)
    (apart : p.toNat + 1 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) (fit : a.toNat + 232 < 2 ^ 64) :
    (v.writeU8 (a + p) w).readU64 (a + q) = v.readU64 (a + q) := by
  have ep : (a + p).toNat = a.toNat + p.toNat := plus (by omega)
  have eq : (a + q).toNat = a.toNat + q.toNat := plus (by omega)
  exact (wrote8 v (p := a + p) (v := w)).r64 (by omega) (by omega)

/-- The number, the tag and an empty bump. -/
def begun (w : SvmState) (a : UInt64) (nonce tag : UInt32) : SvmState := ((w.writeU32 (a + 216) nonce).writeU32 a tag).writeU8 (a + 4) 0

/-- The block with its four seeds: tag, pool, person, number. -/
def asked (w : SvmState) (a : UInt64) (nonce tag : UInt32) (pool user : UInt64) : SvmState :=
  ((((((((begun w a nonce tag).writeU64 (a + 32) a).writeU64 (a + 40) 4).writeU64 (a + 48) pool).writeU64 (a + 56) 32).writeU64
    (a + 64) user).writeU64 (a + 72) 32).writeU64 (a + 80) (a + 216)).writeU64 (a + 88) 4

/-- The bump and the runtime's word for such addresses. -/
def marked (y : SvmState) (a : UInt64) (bump : UInt8) : SvmState :=
  ((((y.writeU8 (a + 4) bump).writeU64 (a + 8) 0x446d6172676f7250).writeU64 (a + 16) 0x6441646576697265).writeU32 (a + 24) 0x73657264).writeU8
    (a + 28) 0x73

/-- The rest of what is hashed. -/
def ended (y : SvmState) (a program : UInt64) (bump : UInt8) : SvmState :=
  (((((((marked y a bump).writeU64 (a + 96) (a + 4)).writeU64 (a + 104) 1).writeU64 (a + 112) program).writeU64 (a + 120) 32).writeU64
    (a + 128) (a + 8)).writeU64 (a + 136) 21)

section
variable {w y : SvmState} {a pool user program : UInt64} {nonce tag : UInt32} {bump : UInt8}

theorem begun_wrote (fit : a.toNat + 232 < 2 ^ 64) : Wrote a.toNat 232 w (begun w a nonce tag) :=
  ((in32 (o := 216) (by decide) fit).also ((wrote32 _ (p := a) (v := tag) (by omega)).wide (by omega) (by omega))).also (in8 (o := 4) (by decide) fit)

theorem table_wrote (fit : a.toNat + 232 < 2 ^ 64) : Wrote (a.toNat + 32) 64 (begun w a nonce tag) (asked w a nonce tag pool user) := by
  have h {x v : UInt64} {y : SvmState} (l : 32 ≤ x.toNat) (l' : x.toNat + 8 ≤ 96) : Wrote (a.toNat + 32) 64 y (y.writeU64 (a + x) v) := by
    have : (a + x).toNat = a.toNat + x.toNat := plus (by omega)
    exact (wrote64 y (p := a + x) (v := v) (by omega)).wide (by omega) (by omega)
  exact ((((((h (x := 32) (by decide) (by decide)).also (h (x := 40) (by decide) (by decide))).also (h (x := 48) (by decide) (by decide))).also
    (h (x := 56) (by decide) (by decide))).also (h (x := 64) (by decide) (by decide))).also (h (x := 72) (by decide) (by decide))).also
    (h (x := 80) (by decide) (by decide)) |>.also (h (x := 88) (by decide) (by decide))

theorem marked_wrote (fit : a.toNat + 232 < 2 ^ 64) : Wrote (a.toNat + 4) 25 y (marked y a bump) := by
  have at_ (o : UInt64) (l : o.toNat ≤ 184) : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  have o4 : (a + 4).toNat = a.toNat + 4 := at_ 4 (by decide)
  have o8 : (a + 8).toNat = a.toNat + 8 := at_ 8 (by decide)
  have o16 : (a + 16).toNat = a.toNat + 16 := at_ 16 (by decide)
  have o24 : (a + 24).toNat = a.toNat + 24 := at_ 24 (by decide)
  have o28 : (a + 28).toNat = a.toNat + 28 := at_ 28 (by decide)
  exact ((((wrote8 _).wide (by omega) (by omega)).also ((wrote64 _ (by omega)).wide (by omega) (by omega))).also
    ((wrote64 _ (by omega)).wide (by omega) (by omega))).also ((wrote32 _ (by omega)).wide (by omega) (by omega)) |>.also
    ((wrote8 _).wide (by omega) (by omega))

theorem ended_wrote (fit : a.toNat + 232 < 2 ^ 64) : Wrote (a.toNat + 96) 48 (marked y a bump) (ended y a program bump) := by
  have h {x v : UInt64} {y : SvmState} (l : 96 ≤ x.toNat) (l' : x.toNat + 8 ≤ 144) : Wrote (a.toNat + 96) 48 y (y.writeU64 (a + x) v) := by
    have : (a + x).toNat = a.toNat + x.toNat := plus (by omega)
    exact (wrote64 y (p := a + x) (v := v) (by omega)).wide (by omega) (by omega)
  exact ((((h (x := 96) (by decide) (by decide)).also (h (x := 104) (by decide) (by decide))).also (h (x := 112) (by decide) (by decide))).also
    (h (x := 120) (by decide) (by decide))).also (h (x := 128) (by decide) (by decide)) |>.also (h (x := 136) (by decide) (by decide))

theorem asked_wrote (fit : a.toNat + 232 < 2 ^ 64) : Wrote a.toNat 232 w (asked w a nonce tag pool user) :=
  (begun_wrote fit).also ((table_wrote fit).wide (by omega) (by omega))

theorem all_wrote (fit : a.toNat + 232 < 2 ^ 64) : Wrote a.toNat 232 w (ended (asked w a nonce tag pool user) a program bump) :=
  (asked_wrote fit).also (((marked_wrote fit).wide (by omega) (by omega)).also ((ended_wrote fit).wide (by omega) (by omega)))

/-- The seven slices of the block. -/
theorem slices (fit : a.toNat + 232 < 2 ^ 64) : let z := ended (asked w a nonce tag pool user) a program bump
    z.readU64 (a + 32) = a ∧ z.readU64 (a + 40) = 4 ∧ z.readU64 (a + 48) = pool ∧ z.readU64 (a + 56) = 32 ∧
    z.readU64 (a + 64) = user ∧ z.readU64 (a + 72) = 32 ∧ z.readU64 (a + 80) = a + 216 ∧ z.readU64 (a + 88) = 4 ∧
    z.readU64 (a + 96) = a + 4 ∧ z.readU64 (a + 104) = 1 ∧ z.readU64 (a + 112) = program ∧ z.readU64 (a + 120) = 32 ∧
    z.readU64 (a + 128) = a + 8 ∧ z.readU64 (a + 136) = 21 := by
  intro z
  dsimp only [z, ended, marked, asked]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | exact fit) only [over64, over32, over8, SvmState.readU64_writeU64_same]

/-- What the seven slices name together. -/
theorem request_message (fit : a.toNat + 232 < 2 ^ 64) (np : a.toNat + 232 ≤ pool.toNat ∧ pool.toNat + 32 ≤ 2 ^ 64)
    (nu : a.toNat + 232 ≤ user.toNat ∧ user.toNat + 32 ≤ 2 ^ 64) (ng : a.toNat + 232 ≤ program.toNat ∧ program.toNat + 32 ≤ 2 ^ 64) :
    (ended (asked w a nonce tag pool user) a program bump).readSliceVec (a + 32) 7 =
      seeds tag (readPubkey w pool) (pubkeyToBytes (readPubkey w user) ++ u32ToLeBytes nonce) ++ [bump] ++
        pubkeyToBytes (readPubkey w program) ++ pdaMarkerBytes := by
  have at_ (o : UInt64) (l : o.toNat ≤ 220) : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  have o4 : (a + 4).toNat = a.toNat + 4 := at_ 4 (by decide)
  have o8 : (a + 8).toNat = a.toNat + 8 := at_ 8 (by decide)
  have o216 : (a + 216).toNat = a.toNat + 216 := at_ 216 (by decide)
  have e := ended_wrote (y := asked w a nonce tag pool user) (program := program) (bump := bump) fit
  have m := marked_wrote (y := asked w a nonce tag pool user) (bump := bump) fit
  have t := table_wrote (w := w) (nonce := nonce) (tag := tag) (pool := pool) (user := user) fit
  have b1 : (ended (asked w a nonce tag pool user) a program bump).readBytes a 4 = u32ToLeBytes tag := by
    rw [far_bytes e (by omega) (by omega), far_bytes m (by omega) (by omega), far_bytes t (by omega) (by omega), begun,
      far_bytes (wrote8 _ (p := a + 4)) (by omega) (by omega), SvmState.readBytes_eq_memReadBytes, memReadBytes_4_eq_u32ToLeBytes]
    exact congrArg u32ToLeBytes (readU32_writeU32_same _ a tag)
  have b2 : (ended (asked w a nonce tag pool user) a program bump).readBytes (a + 216) 4 = u32ToLeBytes nonce := by
    rw [far_bytes e (by omega) (by omega), far_bytes m (by omega) (by omega), far_bytes t (by omega) (by omega), begun,
      far_bytes (wrote8 _ (p := a + 4)) (by omega) (by omega), far_bytes (wrote32 _ (p := a) (by omega)) (by omega) (by omega),
      SvmState.readBytes_eq_memReadBytes, memReadBytes_4_eq_u32ToLeBytes]
    exact congrArg u32ToLeBytes (readU32_writeU32_same w (a + 216) nonce)
  have b3 : (ended (asked w a nonce tag pool user) a program bump).readBytes (a + 4) 1 = [bump] := by
    rw [far_bytes e (by omega) (by omega)]
    simp only [marked, SvmState.readBytes, SvmState.readU8, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
      UInt64.add_assoc, UInt64.reduceAdd]
    simp [UInt64.add_right_inj]
  have b4 : (ended (asked w a nonce tag pool user) a program bump).readBytes (a + 8) 21 = pdaMarkerBytes := by
    rw [far_bytes e (by omega) (by omega)]
    exact marker_bytes _ a
  have all := all_wrote (w := w) (nonce := nonce) (tag := tag) (pool := pool) (user := user) (program := program) (bump := bump) fit
  have k1 := far_bytes all (x := pool) (k := 32) np.2 (.inr np.1)
  have k2 := far_bytes all (x := user) (k := 32) nu.2 (.inr nu.1)
  have k3 := far_bytes all (x := program) (k := 32) ng.2 (.inr ng.1)
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ :=
    slices (w := w) (nonce := nonce) (tag := tag) (pool := pool) (user := user) (program := program) (bump := bump) fit
  simp only [SvmState.readSliceVec, UInt64.add_assoc, UInt64.reduceAdd, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13,
    UInt64.reduceToNat]
  rw [b1, b2, b3, b4, k1, k2, k3, key_bytes, key_bytes, key_bytes]
  simp only [seeds, List.append_assoc, List.append_nil]

/-- A request that lies at the address of its seeds is found there. -/
theorem stored_goes {target : UInt64} {err : UInt64} (fit : a.toNat + 232 < 2 ^ 64) (pos : 0 < a.toNat) (aligned : a.toNat % 8 = 0)
    (np : a.toNat + 232 ≤ pool.toNat ∧ pool.toNat + 32 ≤ 2 ^ 64) (nu : a.toNat + 232 ≤ user.toNat ∧ user.toNat + 32 ≤ 2 ^ 64)
    (ng : a.toNat + 232 ≤ program.toNat ∧ program.toNat + 32 ≤ 2 ^ 64) (nt : a.toNat + 232 ≤ target.toNat ∧ target.toNat < 2 ^ 63)
    (own : pdaDerive (seeds tag (readPubkey w pool) (pubkeyToBytes (readPubkey w user) ++ u32ToLeBytes nonce) ++ [w.readU8 (target + 88 + Req.bump)])
      (pubkeyToBytes (readPubkey w program)) = pubkeyToBytes (readPubkey w (target + 8))) :
    ∃ t, requireStored a 4 program target err (asked w a nonce tag pool user) = .ok () t := by
  have ne {x : UInt64} (l : 0 < x.toNat) : x ≠ 0 := fun q => by rw [q] at l; exact absurd l (by decide)
  have e4 : (a + 4).toNat = a.toNat + 4 := plus (by simp; omega)
  have e8 : (a + 8).toNat = a.toNat + 8 := plus (by simp; omega)
  have e32 : (a + 32).toNat = a.toNat + 32 := plus (by simp; omega)
  have e176 : (a + 176).toNat = a.toNat + 176 := plus (by simp; omega)
  have e216 : (a + 216).toNat = a.toNat + 216 := plus (by simp; omega)
  have t8 : (target + 8).toNat = target.toNat + 8 := plus (by simp; omega)
  have t88 : (target + 88).toNat = target.toNat + 88 := plus (by simp; omega)
  have small : Req.bump.toNat ≤ 4096 := by decide
  have tb : (target + 88 + Req.bump).toNat = target.toNat + 88 + Req.bump.toNat := by rw [plus (by omega), t88]
  have bumped : (asked w a nonce tag pool user).readU8 (target + 88 + Req.bump) = w.readU8 (target + 88 + Req.bump) :=
    (asked_wrote fit).mem _ (.inr (by omega))
  generalize w.readU8 (target + 88 + Req.bump) = bump at own bumped
  have msg := request_message (w := w) (nonce := nonce) (tag := tag) (bump := bump) fit np nu ng
  have out := all_wrote (w := w) (nonce := nonce) (tag := tag) (pool := pool) (user := user) (program := program) (bump := bump) fit
  have full : (ended (asked w a nonce tag pool user) a program bump).hasNullSlice (a + 32) (7 : UInt64).toNat = false := by
    obtain ⟨h1, -, h2, -, h3, -, h4, -, h5, -, h6, -, h7, -⟩ :=
      slices (w := w) (nonce := nonce) (tag := tag) (pool := pool) (user := user) (program := program) (bump := bump) fit
    have z {x : UInt64} (l : 0 < x.toNat) : (x == 0) = false := beq_false_of_ne (ne l)
    simp only [show (7 : UInt64).toNat = 7 from rfl, SvmState.hasNullSlice, UInt64.add_assoc, UInt64.reduceAdd, h1, h2, h3, h4, h5, h6, h7,
      z pos, z (by omega : 0 < pool.toNat), z (by omega : 0 < user.toNat), z (by omega : 0 < (a + 4).toNat), z (by omega : 0 < program.toNat),
      z (by omega : 0 < (a + 8).toNat), z (by omega : 0 < (a + 216).toNat), Bool.and_false, Bool.or_false]
  obtain ⟨t, ok, digest, frame⟩ := (sysSha256_spec (a + 32) 7 (a + 176) (ended (asked w a nonce tag pool user) a program bump)).2 (ne (by omega))
    (.inr ⟨ne (by omega), by omega⟩) (by decide) full (by omega)
  refine ⟨t, ?_⟩
  rw [show (7 : UInt64).toNat = 7 from rfl, msg] at digest
  have still : readPubkey t (target + 8) = readPubkey w (target + 8) := key_same (by omega) fun x x1 x2 =>
    (frame x (by omega)).trans (out.mem x (by omega))
  have same : readPubkey t (a + 176) = readPubkey t (target + 8) := by
    refine pubkeyToBytes_injective ?_
    rw [← key_bytes, digest, still, ← own]
    rfl
  unfold requireStored
  refine bind_ok.mpr ⟨bump, _, load8_ok.mpr ⟨bumped.symm, rfl⟩, ?_⟩
  asks [part]
  simp only [UInt64.reduceMul, UInt64.add_assoc, UInt64.reduceAdd]
  exact ⟨0, t, ok, rfl, decide_eq_true same, rfl⟩

theorem asked_goes : requestSeeds a pool user nonce w = .ok () (asked w a nonce requestTag pool user) := by
  asks [requestSeeds, seedStart, part]
  simp only [UInt64.reduceMul, UInt64.add_assoc, UInt64.reduceAdd, UInt64.add_zero]
  simp [asked, begun]
end

/-- **The request passes.** -/
theorem request_goes {s : SvmState} {request pool program : UInt64} (is : IsRequest s request pool program) (l : Account request) (lp : Account pool)
    (time : s.readU64 (request + 88 + Req.requestTime) < 0x8000000000000000) (room : 232 < s.stackSp.toNat)
    (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (aligned : s.stackSp.toNat % 8 = 0)
    (ng : s.stackSp.toNat ≤ program.toNat ∧ program.toNat + 32 ≤ 2 ^ 64)
    (own : pdaDerive (seeds requestTag (readPubkey s (pool + 8)) (pubkeyToBytes (readPubkey s (request + 88 + Req.user)) ++
        u32ToLeBytes (s.readU32 (request + 88 + Req.nonce))) ++ [s.readU8 (request + 88 + Req.bump)])
      (pubkeyToBytes (readPubkey s program)) = pubkeyToBytes (readPubkey s (request + 8))) :
    ∃ t, lpRequest request pool program s = .ok (request + 88) t ∧ Uses 232 s t ∧ t.stackSp.toNat % 8 = 0 := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have l1 := l.1; have l2 := l.2; have p1 := lp.1; have p2 := lp.2
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := is
  obtain ⟨b, s0, al⟩ : ∃ b s0, stackAlloc recordBlock s = .ok b s0 := ⟨_, _, rfl⟩
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (Nat.le_of_lt room)
  have n : recordBlock.toNat = 232 := rfl
  rw [n] at e us
  have rd (o : UInt64) (l : o.toNat ≤ 4096) : (request + 88 + o).toNat = request.toNat + 88 + o.toNat := by
    have q : (request + 88).toNat = request.toNat + 88 := plus (by simp; omega)
    rw [plus (by omega), q]
  have ru := rd Req.user (by decide); have rb := rd Req.bump (by decide)
  have mu : Req.user.toNat ≤ 4096 := by decide
  have mb : Req.bump.toNat ≤ 4096 := by decide
  have rk : (request + 8).toNat = request.toNat + 8 := plus (by simp; omega)
  have pk : (pool + 8).toNat = pool.toNat + 8 := plus (by simp; omega)
  have near : Near s (request + 88) := by
    have q : (request + 88).toNat = request.toNat + 88 := plus (by simp; omega)
    exact ⟨by omega, by omega⟩
  have nonce_ : s0.readU32 (request + 88 + Req.nonce) = s.readU32 (request + 88 + Req.nonce) := by cases al; rfl
  obtain ⟨t, run⟩ := stored_goes (w := s0) (a := b) (nonce := s0.readU32 (request + 88 + Req.nonce)) (tag := requestTag) (pool := pool + 8)
    (user := request + 88 + Req.user) (program := program) (target := request) (err := errRequest) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by
      have k1 : readPubkey s0 (pool + 8) = readPubkey s (pool + 8) := us.key (by omega) (by omega)
      have k2 : readPubkey s0 (request + 8) = readPubkey s (request + 8) := us.key (by omega) (by omega)
      have k3 : readPubkey s0 program = readPubkey s program := us.key (by omega) (by omega)
      have k4 : readPubkey s0 (request + 88 + Req.user) = readPubkey s (request + 88 + Req.user) := us.key (by omega) (by omega)
      have k5 : s0.readU8 (request + 88 + Req.bump) = s.readU8 (request + 88 + Req.bump) := us.mem _ (by omega)
      rw [k1, k2, k3, k4, k5, nonce_]
      exact own)
  have u : Uses 232 s t := (us.wrote (asked_wrote (by omega)) (by omega)).wrote (a := b.toNat) (n := 232) ((stored_wrote run (by decide) (by omega)).wide (Nat.le_refl _) (by omega)) (by omega)
  have v1 := u.byte (o := Req.kind) near (by decide)
  have v2 := u.byte (o := Req.flags) near (by decide)
  have v3 := u.word (o := Req.requestTime) near (by decide)
  have flat : t.stackSp = b := (stored_wrote run (by decide) (by omega)).sp.trans ((asked_wrote (by omega)).sp.trans sp)
  refine ⟨t, ?_, u, by rw [flat]; omega⟩
  unfold lpRequest
  refine bind_ok.mpr ⟨_, _, (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), _, require_ok.mpr ⟨decide_eq_true i1, rfl⟩, ?_⟩⟩
  refine bind_ok.mpr ⟨_, _, len_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), _, require_ok.mpr ⟨beq_iff_eq.mpr i2, rfl⟩, ?_⟩⟩
  refine bind_ok.mpr ⟨_, _, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), _, require_ok.mpr ⟨beq_iff_eq.mpr (by rw [UInt64.add_zero]; exact i3), rfl⟩, ?_⟩⟩
  refine bind_ok.mpr ⟨_, _, (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), _, require_ok.mpr ⟨decide_eq_true i4, rfl⟩, ?_⟩⟩
  refine bind_ok.mpr ⟨_, _, al, bind_ok.mpr ⟨_, _, load32_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), _, asked_goes, bind_ok.mpr ⟨(), _, run, ?_⟩⟩⟩⟩
  refine bind_ok.mpr ⟨_, _, load8_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), _, require_ok.mpr ⟨decide_eq_true (by rw [show AccountView.dataPtr request = request + 88 from rfl, v1]; exact i5), rfl⟩, ?_⟩⟩
  refine bind_ok.mpr ⟨_, _, load8_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, _, load8_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), _, require_ok.mpr ⟨(by
    rw [show AccountView.dataPtr request = request + 88 from rfl, v1, v2]; simpa using i6), rfl⟩, ?_⟩⟩⟩
  exact bind_ok.mpr ⟨_, _, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), _, require_ok.mpr ⟨decide_eq_true (by rw [show AccountView.dataPtr request = request + 88 from rfl, v3]; exact time), rfl⟩,
    pure_ok.mpr ⟨rfl, rfl⟩⟩⟩

end PerpUpG0004.RequestGoes
