/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The address of a new request is found, and the program can sign for it: the search over the four seeds ends at the canonical
  bump, and with that bump as fifth seed the runtime accepts the program's signature.
-/
import LeanSVM.Verify.ConstructiveTokenOpsAuto
import PerpUpG0004.LpAsked
import PerpUpG0004.RequestGoes

set_option autoImplicit false

namespace PerpUpG0004.AddressGoes

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpSteps
open PerpUpG0004.MarketUse PerpUpG0004.CheckGoes PerpUpG0004.RequestGoes PerpUpG0004.LpAsked
open PerpUpG0004.AddressSearch (key_bytes)
open LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.ConstructiveTokenOpsAuto (CanonicalBump tryFindPda_of_canonical)

/-- The four seeds of a request, before whatever follows them in the list. -/
theorem four_ready {u : SvmState} {a pool user : UInt64} {n : Nat} {tail : List UInt8} (p0 : a ≠ 0) (p1 : a + 216 ≠ 0) (np : pool ≠ 0) (nu : user ≠ 0)
    (words : u.readU64 (a + 32) = a ∧ u.readU64 (a + 40) = 4 ∧ u.readU64 (a + 48) = pool ∧ u.readU64 (a + 56) = 32 ∧
      u.readU64 (a + 64) = user ∧ u.readU64 (a + 72) = 32 ∧ u.readU64 (a + 80) = a + 216 ∧ u.readU64 (a + 88) = 4)
    (next : SeedGroupReady u (a + 96) n tail) : SeedGroupReady u (a + 32) (n + 4)
      (u.readBytes a 4 ++ (u.readBytes pool 32 ++ (u.readBytes user 32 ++ (u.readBytes (a + 216) 4 ++ tail)))) := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := words
  have j (x y z : UInt64) (e : x + y = z) : a + x + y = a + z := by rw [UInt64.add_assoc, e]
  have g3 : SeedGroupReady u (a + 80) (n + 1) (u.readBytes (a + 216) 4 ++ tail) := by
    have h := SeedGroupReady.cons (part := ⟨a + 216, 4⟩) s6 (by rw [j 80 8 88 rfl]; exact s7) (show (4 : UInt64) ≤ MAX_PDA_SEED_LEN by decide)
      (fun _ => p1) (by rw [j 80 16 96 rfl]; exact next)
    rwa [← SvmState.readBytes_eq_memReadBytes] at h
  have g2 : SeedGroupReady u (a + 64) (n + 2) (u.readBytes user 32 ++ (u.readBytes (a + 216) 4 ++ tail)) := by
    have h := SeedGroupReady.cons (part := ⟨user, 32⟩) s4 (by rw [j 64 8 72 rfl]; exact s5) (show (32 : UInt64) ≤ MAX_PDA_SEED_LEN by decide)
      (fun _ => nu) (by rw [j 64 16 80 rfl]; exact g3)
    rwa [← SvmState.readBytes_eq_memReadBytes] at h
  have g1 : SeedGroupReady u (a + 48) (n + 3) (u.readBytes pool 32 ++ (u.readBytes user 32 ++ (u.readBytes (a + 216) 4 ++ tail))) := by
    have h := SeedGroupReady.cons (part := ⟨pool, 32⟩) s2 (by rw [j 48 8 56 rfl]; exact s3) (show (32 : UInt64) ≤ MAX_PDA_SEED_LEN by decide)
      (fun _ => np) (by rw [j 48 16 64 rfl]; exact g2)
    rwa [← SvmState.readBytes_eq_memReadBytes] at h
  have h := SeedGroupReady.cons (part := ⟨a, 4⟩) s0 (by rw [j 32 8 40 rfl]; exact s1) (show (4 : UInt64) ≤ MAX_PDA_SEED_LEN by decide)
    (fun _ => p0) (by rw [j 32 16 48 rfl]; exact g1)
  rwa [← SvmState.readBytes_eq_memReadBytes] at h

section
variable {w y : SvmState} {a pool user : UInt64} {nonce tag : UInt32} {bump : UInt8}

/-- The block's four slices. -/
theorem asked_words (fit : a.toNat + 232 < 2 ^ 64) : let u := asked w a nonce tag pool user
    u.readU64 (a + 32) = a ∧ u.readU64 (a + 40) = 4 ∧ u.readU64 (a + 48) = pool ∧ u.readU64 (a + 56) = 32 ∧
      u.readU64 (a + 64) = user ∧ u.readU64 (a + 72) = 32 ∧ u.readU64 (a + 80) = a + 216 ∧ u.readU64 (a + 88) = 4 := by
  intro u
  dsimp only [u, asked]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | exact fit) only [over64, SvmState.readU64_writeU64_same]

/-- The bytes that the four slices name. -/
theorem asked_bytes (fit : a.toNat + 232 < 2 ^ 64) (np : a.toNat + 232 ≤ pool.toNat ∧ pool.toNat + 32 ≤ 2 ^ 64)
    (nu : a.toNat + 232 ≤ user.toNat ∧ user.toNat + 32 ≤ 2 ^ 64) : let u := asked w a nonce tag pool user
    u.readBytes a 4 = u32ToLeBytes tag ∧ u.readBytes pool 32 = pubkeyToBytes (readPubkey w pool) ∧
      u.readBytes user 32 = pubkeyToBytes (readPubkey w user) ∧ u.readBytes (a + 216) 4 = u32ToLeBytes nonce := by
  intro u
  have o4 : (a + 4).toNat = a.toNat + 4 := plus (by simp; omega)
  have o216 : (a + 216).toNat = a.toNat + 216 := plus (by simp; omega)
  have t := table_wrote (w := w) (nonce := nonce) (tag := tag) (pool := pool) (user := user) fit
  have all := asked_wrote (w := w) (nonce := nonce) (tag := tag) (pool := pool) (user := user) fit
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [far_bytes t (by omega) (by omega), begun, far_bytes (wrote8 _ (p := a + 4)) (by omega) (by omega),
      SvmState.readBytes_eq_memReadBytes, memReadBytes_4_eq_u32ToLeBytes]
    exact congrArg u32ToLeBytes (readU32_writeU32_same _ a tag)
  · rw [far_bytes all np.2 (.inr np.1), key_bytes]
  · rw [far_bytes all nu.2 (.inr nu.1), key_bytes]
  · rw [far_bytes t (by omega) (by omega), begun, far_bytes (wrote8 _ (p := a + 4)) (by omega) (by omega),
      far_bytes (wrote32 _ (p := a) (by omega)) (by omega) (by omega), SvmState.readBytes_eq_memReadBytes, memReadBytes_4_eq_u32ToLeBytes]
    exact congrArg u32ToLeBytes (readU32_writeU32_same w (a + 216) nonce)

/-- The bump as fifth seed, and the list of the one signer. -/
def fifth (y : SvmState) (a : UInt64) (bump : UInt8) : SvmState :=
  ((((y.writeU8 (a + 4) bump).writeU64 (a + 96) (a + 4)).writeU64 (a + 104) 1).writeU64 (a + 160) (a + 32)).writeU64 (a + 168) 5

theorem signer_goes : recordSigner a 4 bump y = .ok (a + 160) (fifth y a bump) := by
  asks [recordSigner, part]
  simp only [UInt64.reduceMul, UInt64.add_assoc, UInt64.reduceAdd]
  simp [fifth]

theorem upper_wrote (fit : a.toNat + 232 < 2 ^ 64) : Wrote (a.toNat + 96) 80 (y.writeU8 (a + 4) bump) (fifth y a bump) := by
  have h {x v : UInt64} {y : SvmState} (l : 96 ≤ x.toNat) (l' : x.toNat + 8 ≤ 176) : Wrote (a.toNat + 96) 80 y (y.writeU64 (a + x) v) := by
    have : (a + x).toNat = a.toNat + x.toNat := plus (by omega)
    exact (wrote64 y (p := a + x) (v := v) (by omega)).wide (by omega) (by omega)
  exact ((h (x := 96) (by decide) (by decide)).also (h (x := 104) (by decide) (by decide))).also (h (x := 160) (by decide) (by decide)) |>.also
    (h (x := 168) (by decide) (by decide))

theorem fifth_wrote (fit : a.toNat + 232 < 2 ^ 64) : Wrote (a.toNat + 4) 172 y (fifth y a bump) := by
  have o4 : (a + 4).toNat = a.toNat + 4 := plus (by simp; omega)
  exact ((wrote8 y (p := a + 4) (v := bump)).wide (by omega) (by omega)).also ((upper_wrote fit).wide (by omega) (by omega))

/-- **The program signs for the request**, in every memory that has the block, the keys that the block names, and the request's key. -/
theorem five_sign {target : UInt64} {prog : List UInt8} {m : UInt64 → UInt8} (fit : a.toNat + 232 < 2 ^ 64) (pos : 0 < a.toNat)
    (np : a.toNat + 232 ≤ pool.toNat ∧ pool.toNat + 32 ≤ 2 ^ 64) (nu : a.toNat + 232 ≤ user.toNat ∧ user.toNat + 32 ≤ 2 ^ 64)
    (len : prog.length = 32) (own : let d := pdaDerive (seeds tag (readPubkey w pool) (pubkeyToBytes (readPubkey w user) ++ u32ToLeBytes nonce) ++ [bump]) prog
      d = memReadBytes m target 32 ∧ Ed25519.isOffCurveBytes d = true)
    (same : ∀ x : UInt64, (a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 232 ∨ pool.toNat ≤ x.toNat ∧ x.toNat < pool.toNat + 32 ∨
      user.toNat ≤ x.toNat ∧ x.toNat < user.toNat + 32) → m x = (fifth (asked w a nonce tag pool user) a bump).mem x) :
    cpiSignedBySeeds m prog target (a + 160) 1 = true := by
  have at_ (o : UInt64) (l : o.toNat ≤ 224) : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  have o4 : (a + 4).toNat = a.toNat + 4 := at_ 4 (by decide)
  have o32 : (a + 32).toNat = a.toNat + 32 := at_ 32 (by decide)
  have o160 : (a + 160).toNat = a.toNat + 160 := at_ 160 (by decide)
  have o216 : (a + 216).toNat = a.toNat + 216 := at_ 216 (by decide)
  have ne {x : UInt64} (l : 0 < x.toNat) : x ≠ 0 := fun q => by rw [q] at l; exact absurd l (by decide)
  obtain ⟨u, eu⟩ : ∃ u, u = fifth (asked w a nonce tag pool user) a bump := ⟨_, rfl⟩
  rw [← eu] at same
  have words : u.readU64 (a + 32) = a ∧ u.readU64 (a + 40) = 4 ∧ u.readU64 (a + 48) = pool ∧ u.readU64 (a + 56) = 32 ∧
      u.readU64 (a + 64) = user ∧ u.readU64 (a + 72) = 32 ∧ u.readU64 (a + 80) = a + 216 ∧ u.readU64 (a + 88) = 4 ∧
      u.readU64 (a + 96) = a + 4 ∧ u.readU64 (a + 104) = 1 ∧ u.readU64 (a + 160) = a + 32 ∧ u.readU64 (a + 168) = 5 := by
    rw [eu]
    dsimp only [fifth, asked]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := first | decide | exact fit) only [over64, over8, SvmState.readU64_writeU64_same]
  have out := fifth_wrote (y := asked w a nonce tag pool user) (bump := bump) fit
  have up := upper_wrote (y := asked w a nonce tag pool user) (bump := bump) fit
  obtain ⟨b1, b2, b3, b4⟩ := asked_bytes (w := w) (nonce := nonce) (tag := tag) fit np nu
  have b1 := (far_bytes out (x := a) (k := 4) (by omega) (by omega)).trans b1
  have b2 := (far_bytes out (x := pool) (k := 32) np.2 (by omega)).trans b2
  have b3 := (far_bytes out (x := user) (k := 32) nu.2 (by omega)).trans b3
  have b4 := (far_bytes out (x := a + 216) (k := 4) (by omega) (by omega)).trans b4
  have b5 : (fifth (asked w a nonce tag pool user) a bump).readBytes (a + 4) 1 = [bump] := by
    rw [far_bytes up (by omega) (by omega)]
    simp [SvmState.readBytes, SvmState.readU8, SvmState.writeU8]
  rw [← eu] at b1 b2 b3 b4 b5
  clear eu out up
  -- the same in `m`
  obtain ⟨v, ev⟩ : ∃ v : SvmState, v = { u with mem := m } := ⟨_, rfl⟩
  have vm : v.mem = m := by rw [ev]
  have rd {o : UInt64} (l : o.toNat ≤ 224) : v.readU64 (a + o) = u.readU64 (a + o) := by
    have q := at_ o l
    exact read64_same (by omega) fun x l1 l2 => by rw [vm]; exact same x (.inl (by omega))
  have bs {x : UInt64} {n : Nat} (f : x.toNat + n ≤ 2 ^ 64) (l : a.toNat ≤ x.toNat ∧ x.toNat + n ≤ a.toNat + 232 ∨
      pool.toNat ≤ x.toNat ∧ x.toNat + n ≤ pool.toNat + 32 ∨ user.toNat ≤ x.toNat ∧ x.toNat + n ≤ user.toNat + 32) :
      v.readBytes x n = u.readBytes x n :=
    SvmState.readBytes_eq_of_mem_eq _ _ _ _ f fun z h h' => by rw [vm]; exact same z (by omega)
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := words
  have last : SeedGroupReady v (a + 96) 1 (v.readBytes (a + 4) 1 ++ []) := by
    have h := SeedGroupReady.cons (part := ⟨a + 4, 1⟩) ((rd (by decide)).trans s8)
      (by rw [UInt64.add_assoc]; exact (rd (o := 104) (by decide)).trans s9) (show (1 : UInt64) ≤ MAX_PDA_SEED_LEN by decide)
      (fun _ => ne (by omega : 0 < (a + 4).toNat)) (SeedGroupReady.nil v (a + 96 + 16))
    rwa [← SvmState.readBytes_eq_memReadBytes] at h
  have g := four_ready (pool := pool) (user := user) (ne pos) (ne (by omega)) (ne (by omega)) (ne (by omega))
    ⟨(rd (by decide)).trans s0, (rd (by decide)).trans s1, (rd (by decide)).trans s2, (rd (by decide)).trans s3, (rd (by decide)).trans s4,
      (rd (by decide)).trans s5, (rd (by decide)).trans s6, (rd (by decide)).trans s7⟩ last
  rw [bs (by omega) (.inl (by omega)), bs np.2 (.inr (.inl (by omega))), bs nu.2 (.inr (.inr (by omega))), bs (by omega) (.inl (by omega)),
    bs (by omega) (.inl (by omega)), b1, b2, b3, b4, b5, List.append_nil] at g
  have all : u32ToLeBytes tag ++ (pubkeyToBytes (readPubkey w pool) ++ (pubkeyToBytes (readPubkey w user) ++ (u32ToLeBytes nonce ++ [bump]))) =
      seeds tag (readPubkey w pool) (pubkeyToBytes (readPubkey w user) ++ u32ToLeBytes nonce) ++ [bump] := by simp only [seeds, List.append_assoc]
  rw [all] at g
  unfold SeedGroupReady at g
  rw [vm] at g
  have r1 : memReadU64 m (a + 160) = a + 32 := by rw [← vm]; exact (rd (by decide)).trans s10
  have r2 : memReadU64 m (a + 160 + 8) = 5 := by
    rw [← vm, UInt64.add_assoc]; exact (rd (o := 168) (by decide)).trans s11
  exact cpiSignedBySeeds_of_decoded (ne (by omega)) (by decide) (fun _ => ne (by omega)) len r1 r2 g own.1 own.2
end

/-- The canonical address of a request: that of the highest bump for whose address no key exists. -/
def Canonical (s : SvmState) (pool user program request : UInt64) (nonce : UInt32) (bump : UInt8) : Prop :=
  CanonicalBump (seeds requestTag (readPubkey s (pool + 8)) (pubkeyToBytes (readPubkey s (user + 8)) ++ u32ToLeBytes nonce))
    (pubkeyToBytes (readPubkey s program)) (pubkeyToBytes (readPubkey s (request + 8))) bump

/-- **A new request passes the check of its address**: it lies at its canonical address, and nothing occupies it. -/
theorem new_goes {f : UInt64 → UInt64} {b : UInt64} {s : SvmState} {m : List UInt64} {bump : UInt8} (n : Note f b s m)
    (has : ∀ o ∈ [Ask.request, Ask.pool, Ask.user, Ask.nonce, Ask.program], o ∈ m) (a1 : Account (f Ask.request)) (a2 : Account (f Ask.pool))
    (a3 : Account (f Ask.user)) (own : Near s (f Ask.program))
    (canonical : Canonical s (f Ask.pool) (f Ask.user) (f Ask.program) (f Ask.request) (f Ask.nonce).toUInt32 bump)
    (free : Unused s (f Ask.request)) (room : 232 < s.stackSp.toNat) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (aligned : s.stackSp.toNat % 8 = 0) :
    ∃ t, checkNewRequest b s = .ok () t ∧ t.readU64 (b + Ask.bump) = bump.toUInt64 ∧ t.stackSp.toNat % 8 = 0 := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have h1 := a1.1; have h1' := a1.2; have h2 := a2.1; have h2' := a2.2; have h3 := a3.1; have h3' := a3.2
  have own1 := own.1; have own2 := own.2
  obtain ⟨q, z, al⟩ : ∃ q z, stackAlloc recordBlock s = .ok q z := ⟨_, _, rfl⟩
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (Nat.le_of_lt room)
  have n232 : recordBlock.toNat = 232 := rfl
  rw [n232] at e us
  have ne {x : UInt64} (l : 0 < x.toNat) : x ≠ 0 := fun q => by rw [q] at l; exact absurd l (by decide)
  have kr : (f Ask.request + 8).toNat = (f Ask.request).toNat + 8 := plus (n := 8) (by simp; omega)
  have kp : (f Ask.pool + 8).toNat = (f Ask.pool).toNat + 8 := plus (n := 8) (by simp; omega)
  have ku : (f Ask.user + 8).toNat = (f Ask.user).toNat + 8 := plus (n := 8) (by simp; omega)
  have fit : q.toNat + 232 < 2 ^ 64 := by omega
  have n0 := n.ran us.ran
  have rd (o : UInt64) (i : o ∈ [Ask.request, Ask.pool, Ask.user, Ask.nonce, Ask.program]) : z.readU64 (b + o) = f o := (n0.words o (has o i)).2
  have k1 : readPubkey z (f Ask.pool + 8) = readPubkey s (f Ask.pool + 8) := us.key (by omega) (by omega)
  have k2 : readPubkey z (f Ask.user + 8) = readPubkey s (f Ask.user + 8) := us.key (by omega) (by omega)
  have k3 : readPubkey z (f Ask.program) = readPubkey s (f Ask.program) := us.key (by omega) (by omega)
  have k4 : readPubkey z (f Ask.request + 8) = readPubkey s (f Ask.request + 8) := us.key (by omega) (by omega)
  obtain ⟨y, ey⟩ : ∃ y, y = asked z q (f Ask.nonce).toUInt32 requestTag (f Ask.pool + 8) (f Ask.user + 8) := ⟨_, rfl⟩
  have wy : Wrote q.toNat 232 z y := by rw [ey]; exact asked_wrote fit
  have words := asked_words (w := z) (nonce := (f Ask.nonce).toUInt32) (tag := requestTag) (pool := f Ask.pool + 8) (user := f Ask.user + 8) fit
  have bytes := asked_bytes (w := z) (nonce := (f Ask.nonce).toUInt32) (tag := requestTag) (pool := f Ask.pool + 8) (user := f Ask.user + 8) fit
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have goes := asked_goes (w := z) (a := q) (pool := f Ask.pool + 8) (user := f Ask.user + 8) (nonce := (f Ask.nonce).toUInt32)
  rw [← ey] at words bytes goes
  have e32 : (q + 32).toNat = q.toNat + 32 := plus (by simp; omega)
  have e176 : (q + 176).toNat = q.toNat + 176 := plus (by simp; omega)
  have e216 : (q + 216).toNat = q.toNat + 216 := plus (by simp; omega)
  have e224 : (q + 224).toNat = q.toNat + 224 := plus (by simp; omega)
  have g := four_ready (ne (by omega : 0 < q.toNat)) (ne (by omega)) (ne (by omega)) (ne (by omega)) words (SeedGroupReady.nil y (q + 96))
  obtain ⟨b1, b2, b3, b4⟩ := bytes
  rw [b1, b2, b3, b4, k1, k2, List.append_nil] at g
  have shape : u32ToLeBytes requestTag ++ (pubkeyToBytes (readPubkey s (f Ask.pool + 8)) ++ (pubkeyToBytes (readPubkey s (f Ask.user + 8)) ++
      u32ToLeBytes (f Ask.nonce).toUInt32)) = seeds requestTag (readPubkey s (f Ask.pool + 8))
      (pubkeyToBytes (readPubkey s (f Ask.user + 8)) ++ u32ToLeBytes (f Ask.nonce).toUInt32) := by simp only [seeds]
  rw [shape] at g
  have pb : y.readBytes (f Ask.program) 32 = pubkeyToBytes (readPubkey s (f Ask.program)) := by
    rw [far_bytes wy (by omega) (by omega), key_bytes, k3]
  obtain ⟨t, run, addr, bumped, -, still⟩ := ((sysTryFindProgramAddress_spec (q + 32) 4 (f Ask.program) (q + 176) (q + 224) y).2 _ (ne (by omega))
    (by decide) (.inr ⟨ne (by omega), by omega⟩) g).2 _ bump (by decide) (ne (by omega)) (ne (by omega)) (.inr (by omega))
    (by rw [pb]; exact tryFindPda_of_canonical canonical) (by omega)
  have far (x : UInt64) (l : s.stackSp.toNat ≤ x.toNat) : t.mem x = s.mem x :=
    (still x (.inr (by omega)) (fun h => by rw [h] at l; omega)).trans ((wy.mem x (.inr (by omega))).trans (us.mem x l))
  have back (x : UInt64) (l : s.stackSp.toNat ≤ x.toNat) (w : x.toNat + 32 ≤ 2 ^ 64) : readPubkey t x = readPubkey s x :=
    key_same w fun x' l' _ => far x' (by omega)
  have same : readPubkey t (f Ask.request + 8) = readPubkey t (q + 176) := by
    refine pubkeyToBytes_injective ?_
    rw [← key_bytes t (q + 176), addr, back _ (by omega) (by omega)]
  have low := n.low; have high := n.high
  have word (o : UInt64) (i : o ∈ [Ask.request, Ask.pool, Ask.user, Ask.nonce, Ask.program]) : t.readU64 (b + o) = f o := by
    have l := (n.words o (has o i)).1
    have ob : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
    exact (read64_same (by omega) fun x l1 l2 => far x (by omega)).trans (n.words o (has o i)).2
  have wordy (o : UInt64) (i : o ∈ [Ask.request, Ask.pool, Ask.user, Ask.nonce, Ask.program]) : y.readU64 (b + o) = f o := by
    have l := (n.words o (has o i)).1
    have ob : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
    exact (wy.r64 (.inr (by omega)) (by omega)).trans (rd o i)
  have flat : t.stackSp = q := by
    have h := tryFindProgramAddress_preservesStackSp _ _ _ _ _ _ _ _ run
    exact h.trans (wy.sp.trans sp)
  refine ⟨t.writeU64 (b + Ask.bump) bump.toUInt64, ?_, SvmState.readU64_writeU64_same .., ?_⟩
  · have r80 : (f Ask.request + 80).toNat = (f Ask.request).toNat + 80 := plus (n := 80) (by simp; omega)
    have r40 : (f Ask.request + 40).toNat = (f Ask.request).toNat + 40 := plus (n := 40) (by simp; omega)
    have len : t.readU64 (f Ask.request + 80) = 0 := (read64_same (by omega) fun x l1 l2 => far x (by omega)).trans free.1
    have owner : readPubkey t (f Ask.request + 40) = ⟨0, 0, 0, 0⟩ := (back _ (by omega) (by omega)).trans free.2
    unfold checkNewRequest
    refine bind_ok.mpr ⟨q, z, al, bind_ok.mpr ⟨_, z, load64_ok.mpr ⟨(rd _ (by simp)).symm, rfl⟩, ?_⟩⟩
    refine bind_ok.mpr ⟨_, z, load64_ok.mpr ⟨(rd _ (by simp)).symm, rfl⟩, bind_ok.mpr ⟨_, z, load64_ok.mpr ⟨(rd _ (by simp)).symm, rfl⟩, ?_⟩⟩
    refine bind_ok.mpr ⟨(f Ask.nonce).toUInt32, z, load32_ok.mpr ⟨by rw [SvmState.readU32_eq_readU64_toUInt32, rd _ (by simp)], rfl⟩, ?_⟩
    refine bind_ok.mpr ⟨(), y, goes, bind_ok.mpr ⟨_, y, load64_ok.mpr ⟨(wordy _ (by simp)).symm, rfl⟩, ?_⟩⟩
    refine bind_ok.mpr ⟨bump, t, ?_, ?_⟩
    · unfold canonicalBump
      refine bind_ok.mpr ⟨0, t, run, bind_ok.mpr ⟨(), t, require_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨true, t, ?_, ?_⟩⟩⟩
      · exact (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨(decide_eq_true same).symm, rfl⟩
      · exact bind_ok.mpr ⟨(), t, require_ok.mpr ⟨rfl, rfl⟩, load8_ok.mpr ⟨bumped.symm, rfl⟩⟩
    · refine bind_ok.mpr ⟨true, t, ?_, bind_ok.mpr ⟨(), t, require_ok.mpr ⟨rfl, rfl⟩, store64_ok.mpr rfl⟩⟩
      unfold absent systemKey
      refine bind_ok.mpr ⟨_, t, len_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨true, t, is_ok.mpr ⟨(decide_eq_true owner).symm, rfl⟩, pure_ok.mpr ⟨?_, rfl⟩⟩⟩
      rw [len]; rfl
  · show t.stackSp.toNat % 8 = 0
    rw [flat]; omega

end PerpUpG0004.AddressGoes
