/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Who an instruction of the LP part can pay, and how much. Every theorem is about the function that the program
  calls, for every state of the memory and for every behaviour of the called programs.
-/
import PerpUpG0003.Wrapper.LpCollect
import PerpUpG0003.Wrapper.LpFees
import PerpUpG0003.Payment

namespace PerpUpG0003.LpHandlers

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0003.Wrapper

export PerpUpG0003.Payment (Account Transfer Asks Laid laid_ok data_ok payment next_require next_load8 next_load64 next_same next_fact extent Input near field_high ran_field)

/-! ### Checks that change nothing -/

theorem acc_ok {arr i v : UInt64} {s t : SvmState} : acc arr i s = .ok v t ↔ v = s.readU64 (arr + 8 * i) ∧ t = s := load64_ok

theorem equal_ok {p q e : UInt64} {u : Unit} {s t : SvmState} :
    (do SolanaM.require (← pubkeyEq p q) e : SolanaM Unit) s = .ok u t ↔ readPubkey s p = readPubkey s q ∧ t = s := by
  simp only [bind_ok, pubkeyEq_ok_iff, require_ok]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, h, rfl⟩; exact ⟨of_decide_eq_true h, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, decide_eq_true h, rfl⟩

theorem key_ok {a key e : UInt64} {u : Unit} {s t : SvmState} :
    requireKey a key e s = .ok u t ↔ readPubkey s (a + 8) = readPubkey s key ∧ t = s := equal_ok

theorem signed_ok {a : UInt64} {u : Unit} {s t : SvmState} : requireSigned a s = .ok u t ↔ s.readU8 (a + 1) ≠ 0 ∧ t = s := by
  simp only [requireSigned, bind_ok, signer_ok, require_ok]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, h, rfl⟩; exact ⟨by simpa using h, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, by simpa using h, rfl⟩

theorem writes_ok {a : UInt64} {u : Unit} {s t : SvmState} (h : Wrapper.requireWritable a s = .ok u t) : t = s := by
  simp only [Wrapper.requireWritable, bind_ok, writable_ok, require_ok] at h
  obtain ⟨_, _, ⟨-, rfl⟩, -, rfl⟩ := h; rfl

theorem is_ok {p a b c d : UInt64} {r : Bool} {s t : SvmState} :
    keyIs p a b c d s = .ok r t ↔ r = decide (readPubkey s p = ⟨a, b, c, d⟩) ∧ t = s := by
  have e : (s.readU64 p == a && s.readU64 (p + 8) == b && s.readU64 (p + 16) == c && s.readU64 (p + 24) == d)
      = decide (readPubkey s p = ⟨a, b, c, d⟩) := by
    rw [Bool.eq_iff_iff]; simp [readPubkey, and_assoc]
  simp only [keyIs, bind_ok, load64_ok, pure_ok, UInt64.add_zero]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩; exact ⟨e, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, e.symm, rfl⟩

/-- The Token program and the quote mint that the release was built with. -/
abbrev tokenProgram : Pubkey := ⟨TOKEN_PROGRAM_0, TOKEN_PROGRAM_1, TOKEN_PROGRAM_2, TOKEN_PROGRAM_3⟩
abbrev quoteMint : Pubkey := ⟨QUOTE_MINT_0, QUOTE_MINT_1, QUOTE_MINT_2, QUOTE_MINT_3⟩

theorem token_ok {a : UInt64} {u : Unit} {s t : SvmState} : requireTokenProgram a s = .ok u t ↔ readPubkey s (a + 8) = tokenProgram ∧ t = s := by
  simp only [requireTokenProgram, bind_ok, is_ok, require_ok]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, h, rfl⟩; exact ⟨of_decide_eq_true h, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, decide_eq_true h, rfl⟩
theorem quote_ok {a : UInt64} {u : Unit} {s t : SvmState} : requireQuoteMint a s = .ok u t ↔ readPubkey s (a + 8) = quoteMint ∧ t = s := by
  simp only [requireQuoteMint, bind_ok, is_ok, require_ok]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, h, rfl⟩; exact ⟨of_decide_eq_true h, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, decide_eq_true h, rfl⟩

/-- `a` is a token account of `mint` that `owner` controls and that is not frozen: Token program, 165 bytes, mint, owner, state. -/
def Holds (s : SvmState) (a : UInt64) (mint owner : Pubkey) : Prop :=
  readPubkey s (a + 40) = tokenProgram ∧ s.readU64 (a + 80) = tokenSize ∧ readPubkey s (a + 88) = mint ∧
    readPubkey s (a + 88 + Tok.owner) = owner ∧ s.readU8 (a + 88 + Tok.state) = 1

theorem mint_ok {a mint : UInt64} {r : Bool} {s t : SvmState} (h : holdsMint a mint s = .ok r t) :
    t = s ∧ (r = true → readPubkey s (a + 40) = tokenProgram ∧ s.readU64 (a + 80) = tokenSize ∧ readPubkey s (a + 88) = readPubkey s (mint + 8)) := by
  steps [holdsMint, is_ok] at h
  split at h
  · obtain ⟨rfl, rfl⟩ := pure_ok.mp h; simp
  · rename_i c
    steps [bind_ok] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := pure_ok.mp h; simp
    · rename_i d
      steps [bind_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, fun z => ⟨(by simpa using c : readPubkey _ (AccountView.ownerPtr a) = tokenProgram), by simpa using d, of_decide_eq_true z⟩⟩

theorem init_ok {a : UInt64} {r : Bool} {s t : SvmState} (h : initialised a s = .ok r t) : t = s := by
  steps [initialised] at h; exact h.2

theorem tokens_ok {a mint owner : UInt64} {r : Bool} {s t : SvmState} (h : tokensOf a mint owner s = .ok r t) :
    t = s ∧ (r = true → readPubkey s (a + 40) = tokenProgram ∧ s.readU64 (a + 80) = tokenSize ∧ readPubkey s (a + 88) = readPubkey s (mint + 8) ∧
      readPubkey s (a + 88 + Tok.owner) = readPubkey s owner) := by
  steps [tokensOf] at h
  obtain ⟨b, u, h1, h⟩ := h
  obtain ⟨rfl, k⟩ := mint_ok h1
  split at h
  · obtain ⟨rfl, rfl⟩ := pure_ok.mp h; simp
  · rename_i c
    steps [bind_ok] at h
    obtain ⟨d, v, h2, h⟩ := h
    obtain rfl := init_ok h2
    split at h
    · obtain ⟨rfl, rfl⟩ := pure_ok.mp h; simp
    · steps [bind_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨k1, k2, k3⟩ := k (by simpa using c)
      exact ⟨rfl, fun z => ⟨k1, k2, k3, of_decide_eq_true z⟩⟩

theorem usable_ok {a mint owner : UInt64} {r : Bool} {s t : SvmState} (h : usable a mint owner s = .ok r t) :
    t = s ∧ (r = true → Holds s a (readPubkey s (mint + 8)) (readPubkey s owner)) := by
  steps [usable] at h
  obtain ⟨b, u, h1, h⟩ := h
  obtain ⟨rfl, k⟩ := tokens_ok h1
  split at h
  · obtain ⟨rfl, rfl⟩ := pure_ok.mp h; simp
  · rename_i c
    steps [bind_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨k1, k2, k3, k4⟩ := k (by simpa using c)
    exact ⟨rfl, fun z => ⟨k1, k2, k3, k4, eq_of_beq z⟩⟩

/-! ### Addresses. Only the stack is written. -/

theorem part_wrote {v i p len : UInt64} {u : Unit} {s t : SvmState} (h : part v i p len s = .ok u t) (w : (v + 16 * i).toNat + 16 < 2 ^ 64) :
    Wrote (v + 16 * i).toNat 16 s t := by
  have e : v + (16 * i + 8) = v + 16 * i + 8 := (UInt64.add_assoc _ _ _).symm
  simp only [part, bind_ok, store64_ok, e] at h
  generalize v + 16 * i = q at h w ⊢
  have e8 : (q + 8).toNat = q.toNat + 8 := plus (by simp; omega)
  obtain ⟨_, _, rfl, rfl⟩ := h
  exact (wrote64 s (by omega)).join (wrote64 _ (by omega)) (by omega) (by omega)

/-- What a seed block does to memory: it stays inside its `n` bytes at `p`. -/
theorem part_in {p o i q len : UInt64} {n : Nat} {u : Unit} {s t : SvmState} (h : part (p + o) i q len s = .ok u t)
    (l : o.toNat + 16 * i.toNat + 16 ≤ n) (w : p.toNat + n < 2 ^ 64) : Wrote p.toNat n s t := by
  have e1 : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have e2 : (16 * i).toNat = 16 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
  have e3 : (p + o + 16 * i).toNat = p.toNat + o.toNat + 16 * i.toNat := by rw [plus (by omega), e1, e2]
  exact (part_wrote h (by omega)).wide (by omega) (by omega)

theorem start_wrote {p key : UInt64} {tag : UInt32} {bump : UInt8} {u : Unit} {s t : SvmState} {n : Nat} (h : seedStart p tag bump key s = .ok u t)
    (l : 64 ≤ n) (w : p.toNat + n < 2 ^ 64) : Wrote p.toNat n s t := by
  have w : p.toNat + 64 < 2 ^ 64 := by omega
  steps [seedStart] at h
  obtain ⟨_, _, h1, h2⟩ := h
  have a : Wrote p.toNat 64 s (s.writeU32 p tag) := (wrote32 s (by omega)).wide (Nat.le_refl _) (by omega)
  exact ((a.also (in8 (by decide) w)).also ((part_in h1 (by decide) w).also (part_in h2 (by decide) w))).wide (Nat.le_refl _) (by omega)

/-- The marker, bump, program and hash that an address check adds to the first `n` seeds, `n` up to 5, with the hash at `p + o`. -/
theorem hash_wrote {p n o program rc : UInt64} {m : Nat} {s s1 s2 s3 t : SvmState} {u1 u2 u3 : Unit}
    (h1 : part (p + 32) n (p + 4) 1 ((((s.writeU64 (p + 8) 0x446d6172676f7250).writeU64 (p + 16) 0x6441646576697265).writeU32 (p + 24) 0x73657264).writeU8 (p + 28) 0x73) = .ok u1 s1)
    (h2 : part (p + 32) (n + 1) program 32 s1 = .ok u2 s2) (h3 : part (p + 32) (n + 2) (p + 8) 21 s2 = .ok u3 s3)
    (h4 : sysSha256 (p + 32) (n + 3) (p + o) s3 = .ok rc t) (hn : 32 + 16 * (n.toNat + 2) + 16 ≤ m) (hm : m < 1000) (ho : o.toNat + 32 ≤ m)
    (w : p.toNat + m < 2 ^ 64) : Wrote p.toNat m s t := by
  have n1 : (n + 1).toNat = n.toNat + 1 := plus (by simp; omega)
  have n2 : (n + 2).toNat = n.toNat + 2 := plus (by simp; omega)
  have c1 : (32 : UInt64).toNat = 32 := rfl
  have c2 : (8 : UInt64).toNat = 8 := rfl
  have c3 : (16 : UInt64).toNat = 16 := rfl
  have c4 : (24 : UInt64).toNat = 24 := rfl
  have c5 : (28 : UInt64).toNat = 28 := rfl
  exact ((((in64 (by omega) w).also (in64 (by omega) w)).also (in32 (by omega) w)).also (in8 (by omega) w)).also
    (((part_in h1 (by omega) w).also (part_in h2 (by omega) w)).also ((part_in h3 (by omega) w).also (in_sha h4 ho w)))

theorem diff_wrote {p n program target r : UInt64} {s t : SvmState} (h : seedsDiff p n program target s = .ok r t) (hn : n.toNat ≤ 3)
    (w : p.toNat + 176 < 2 ^ 64) : Wrote p.toNat 176 s t := by
  steps [seedsDiff] at h
  obtain ⟨_, _, h1, _, _, h2, _, _, h3, _, _, h4, -, h5⟩ := h
  have e := hash_wrote (m := 176) h1 h2 h3 h4 (by omega) (by omega) (by decide) w
  split at h5 <;> obtain ⟨-, rfl⟩ := pure_ok.mp h5 <;> exact e

/-- `pool` is a pool of this program: the program owns the account and wrote its mark. -/
def IsPool (s : SvmState) (pool program : UInt64) : Prop :=
  readPubkey s (pool + 40) = readPubkey s program ∧ s.readU64 (pool + 80) = poolSize ∧ s.readU64 (pool + 88) = poolMagic

theorem pool_ok {pool program p : UInt64} {s t : SvmState} (h : lpPool pool program s = .ok p t) (room : 184 ≤ s.stackSp.toNat) :
    p = pool + 88 ∧ Uses 184 s t ∧ IsPool s pool program := by
  steps [lpPool] at h
  obtain ⟨a, b, c, m, _, al, _, _, h1, _, _, h2, _, _, h3, -, rfl, rfl⟩ := h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  have n : seedBlock.toNat = 184 := rfl
  have top := s.stackSp.toBitVec.isLt
  have w : UInt64.toNat m + 176 < 2 ^ 64 := by have : s.stackSp.toNat < 2 ^ 64 := top; omega
  exact ⟨rfl, us.wrote (((start_wrote h1 (by decide) w).also (part_in h2 (by decide) w)).also (diff_wrote h3 (by decide) w)) (by omega),
    of_decide_eq_true a, eq_of_beq b, eq_of_beq c⟩

/-! ### Requests -/

theorem stored_wrote {p n program target e : UInt64} {u : Unit} {s t : SvmState} (h : requireStored p n program target e s = .ok u t) (hn : n.toNat ≤ 5)
    (w : p.toNat + 208 < 2 ^ 64) : Wrote p.toNat 208 s t := by
  steps [requireStored] at h
  obtain ⟨_, _, h1, _, _, h2, _, _, h3, _, _, h4, -, -, rfl⟩ := h
  exact (in8 (by decide) w).also (hash_wrote h1 h2 h3 h4 (by omega) (by omega) (by decide) w)

/-- `request` is a request of this program for `pool`. -/
def IsRequest (s : SvmState) (request pool program : UInt64) : Prop :=
  readPubkey s (request + 40) = readPubkey s program ∧ s.readU64 (request + 80) = requestSize ∧ s.readU64 (request + 88) = requestMagic ∧
    readPubkey s (request + 88 + Req.pool) = readPubkey s (pool + 8)

theorem request_ok {request pool program r : UInt64} {s t : SvmState} (h : lpRequest request pool program s = .ok r t) (room : 232 ≤ s.stackSp.toNat) :
    r = request + 88 ∧ Uses 232 s t ∧ IsRequest s request pool program := by
  steps [lpRequest, requestSeeds] at h
  obtain ⟨a, b, c, d, m, _, al, _, _, ⟨_, _, h1, _, _, h2, h3⟩, _, _, h4, -, -, -, rfl, rfl⟩ := h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  have n : recordBlock.toNat = 232 := rfl
  have w : UInt64.toNat m + 232 < 2 ^ 64 := by have : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toBitVec.isLt; omega
  refine ⟨rfl, us.wrote ((((in32 (by decide) w).also (start_wrote h1 (by decide) w)).also ((part_in h2 (by decide) w).also (part_in h3 (by decide) w))).also
    ((stored_wrote h4 (by decide) (by omega)).wide (Nat.le_refl _) (by omega))) (by omega), of_decide_eq_true a, eq_of_beq b, eq_of_beq c, of_decide_eq_true d⟩

/-! ### Account memory across writes to the stack -/

theorem above_word {s t : SvmState} (h : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a) {x o : UInt64}
    (ax : Account x) (l : o.toNat ≤ 4096) : t.readU64 (x + o) = s.readU64 (x + o) := by
  have x1 := ax.1; have x2 := ax.2
  have e : (x + o).toNat = x.toNat + o.toNat := plus (by omega)
  exact read64_same (by omega) fun a a1 _ => h a (by omega)

theorem above_byte {s t : SvmState} (h : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a) {x o : UInt64}
    (ax : Account x) (l : o.toNat ≤ 4096) : t.readU8 (x + o) = s.readU8 (x + o) := by
  have x1 := ax.1; have x2 := ax.2
  have e : (x + o).toNat = x.toNat + o.toNat := plus (by omega)
  unfold SvmState.readU8
  rw [h _ (by omega)]

theorem above_key {s t : SvmState} (h : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a) {x o : UInt64}
    (ax : Account x) (l : o.toNat ≤ 4096) : readPubkey t (x + o) = readPubkey s (x + o) := by
  have x1 := ax.1; have x2 := ax.2
  have e : (x + o).toNat = x.toNat + o.toNat := plus (by omega)
  exact key_same (by omega) fun a a1 _ => h a (by omega)

theorem above_data {s t : SvmState} (h : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a) {x o : UInt64}
    (ax : Account x) (l : o.toNat ≤ 4096) : t.readU64 (x + 88 + o) = s.readU64 (x + 88 + o) := by
  have x1 := ax.1; have x2 := ax.2
  have d : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  have e : (x + 88 + o).toNat = (x + 88).toNat + o.toNat := plus (by omega)
  exact read64_same (by omega) fun a a1 _ => h a (by omega)

theorem above_record {s t : SvmState} (h : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a) {x o : UInt64}
    (ax : Account x) (l : o.toNat ≤ 4000) : t.readU8 (x + 88 + o) = s.readU8 (x + 88 + o) := by
  have e : (88 + o).toNat = 88 + o.toNat := plus (by change 88 + o.toNat < 2 ^ 64; omega)
  rw [UInt64.add_assoc]
  exact above_byte h ax (by omega)

/-! ### The token owner of a destination at the order that pays it -/

/-- The token owner that the memory `m` shows for the account at `a`. -/
def ownerIn (m : UInt64 → UInt8) (a : UInt64) : Pubkey := memReadPubkey m (a + 88 + Tok.owner)

/-- The transfer `c`, if its amount is not zero, given in a memory in which the token owner of its destination is
    `user`. -/
def paidTo (c : Transfer) (user : Pubkey) : List Calls := if c.amount = 0 then [] else [fun m i => Asks c m i ∧ ownerIn m c.dest = user]

/-- A write of one word outside the owner field of `x` leaves that field as it was. -/
theorem owner_past {s : SvmState} {p w x : UInt64} (h : p.toNat + 8 ≤ x.toNat + 120 ∨ x.toNat + 152 ≤ p.toNat) (fit : p.toNat + 8 < 2 ^ 64)
    (ax : Account x) : readPubkey (s.writeU64 p w) (x + 88 + Tok.owner) = readPubkey s (x + 88 + Tok.owner) := by
  have big := ax.2
  have e120 : (x + 88 + Tok.owner).toNat = x.toNat + 120 := by
    have e88 : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
    rw [plus (by simp [Tok.owner]; omega), e88]; rfl
  exact key_same (by omega) fun y y1 y2 => (wrote64 s (p := p) (v := w) fit).mem y (by omega)

theorem ownerIn_of {m : UInt64 → UInt8} {a : UInt64} {s : SvmState} (h : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → m x = s.mem x)
    (ax : Account a) : ownerIn m a = readPubkey s (a + 88 + Tok.owner) :=
  by
    have k := above_key (s := s) (t := { s with mem := m }) h ax (o := 88 + Tok.owner) (by decide)
    rw [← UInt64.add_assoc] at k
    exact k

theorem ownerIn_unwritten {m : UInt64 → UInt8} {a : UInt64} {s : SvmState} (h : Unwritten s m) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (ax : Account a) : ownerIn m a = readPubkey s (a + 88 + Tok.owner) :=
  ownerIn_of (fun x l => h x (by omega)) ax

/-- ASSUMED ABOUT THE CALLED PROGRAM: **a call of this order changes no token owner of the account at `x`.** Whenever the
    program whose handler `s` has is given an order that satisfies `c`, in a passed call whose account infos stand for that
    account or for accounts apart from it (`Passed`, `Aside`), the 32 bytes of the owner field of `x` are the same
    afterwards. The built-in programs obey it for every order that is not handed `x` (`keepsOwner_builtin`). It is a
    hypothesis of the theorems that use it, never an axiom. -/
def KeepsOwner (s : SvmState) (c : Calls) (x : UInt64) : Prop :=
  ∀ (u t : SvmState) (ix infos n seeds k rc : UInt64), u.cpiHandler = s.cpiHandler → c u.mem (callOf u ix infos n seeds k) →
    Passed u.mem (callOf u ix infos n seeds k) (fun y => Aside y x) → sysInvokeSignedC ix infos n seeds k u = .ok rc t →
    ∀ a : UInt64, x.toNat + 120 ≤ a.toNat → a.toNat < x.toNat + 152 → t.mem a = u.mem a

/-- The calls that are not handed the account at `x`: none of their account infos stands for it. -/
def Unhanded (x : UInt64) : Calls := fun _ inv => ∀ info ∈ inv.infos, info.lamportsPtr ≠ x + 72

/-- A transfer whose four accounts are not the one at `x` is not handed it. -/
theorem asks_unhanded {c : Transfer} {x : UInt64} {m : UInt64 → UInt8} {inv : CpiInvocation} (asks : Asks c m inv)
    (other : ∀ y ∈ [c.source, c.mint, c.dest, c.signer], y ≠ x) : Unhanded x m inv := by
  intro info member e
  obtain ⟨y, inside, q⟩ := asks.2.2.2.2.2.2.2 info member
  exact other y inside (by rw [q] at e; simpa using e)

/-- **The built-in programs change no token owner of an account that a call is not handed.** -/
theorem keepsOwner_builtin {s : SvmState} (h : s.cpiHandler = defaultCpiHandler) {c : Calls} {x : UInt64}
    (x1 : ACC_MEM_LO.toNat ≤ x.toNat) (unhanded : ∀ m inv, c m inv → Unhanded x m inv) : KeepsOwner s c x := by
  intro u t ix infos n seeds k rc handler asked passed run a low high
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  refine call_same run ?_
  rw [handler, h]
  refine passed.builtin (by omega) fun y _ y2 aside i mine e _ => ?_
  have other : y ≠ x := fun same => unhanded _ _ asked i (cpiActiveInfos_mem mine) (by rw [e, same])
  have apart := aside.resolve_left other
  exact ⟨by omega, fun _ => by omega⟩

theorem KeepsOwner.of {s t : SvmState} {c : Calls} {x : UInt64} (h : KeepsOwner s c x) (e : t.cpiHandler = s.cpiHandler) : KeepsOwner t c x :=
  fun u v ix infos n seeds k rc hu => h u v ix infos n seeds k rc (hu.trans e)

theorem KeepsOwner.owner {s u t : SvmState} {c : Calls} {x ix infos n seeds k rc : UInt64} (h : KeepsOwner s c x) (e : u.cpiHandler = s.cpiHandler)
    (a : c u.mem (callOf u ix infos n seeds k)) (run : sysInvokeSignedC ix infos n seeds k u = .ok rc t) (ax : Account x)
    (l : Listing (fun y => Aside y x) (callOf u ix infos n seeds k)) :
    readPubkey t (x + 88 + Tok.owner) = readPubkey u (x + 88 + Tok.owner) := by
  have big := ax.2
  have e120 : (x + 88 + Tok.owner).toNat = x.toNat + 120 := by
    have e88 : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
    rw [plus (by simp [Tok.owner]; omega), e88]; rfl
  exact key_same (by omega) fun y low high => h u t ix infos n seeds k rc e a (passed_run run l fun _ z => z) run y (by omega) (by omega)

/-- What keeps the owner under more calls keeps it under fewer. -/
theorem KeepsOwner.fewer {s : SvmState} {c d : Calls} {x : UInt64} (h : KeepsOwner s c x) (e : ∀ m inv, d m inv → c m inv) : KeepsOwner s d x :=
  fun u t ix infos n seeds k rc hu p => h u t ix infos n seeds k rc hu (e _ _ p)

/-- A transfer writes its source and its destination, and they are named as in `s` if their keys are. -/
theorem asks_names {c : Transfer} {s : SvmState} {m : UInt64 → UInt8} {inv : CpiInvocation} (asks : Asks c m inv)
    (source : c.source.toNat < 2 ^ 62) (dest : c.dest.toNat < 2 ^ 62)
    (same : ∀ p : UInt64, p = c.source ∨ p = c.dest → ∀ y : UInt64, p.toNat + 8 ≤ y.toNat → y.toNat < p.toNat + 40 → m y = s.mem y) :
    NamesInput s m inv := by
  obtain ⟨-, len, -, metas, -⟩ := asks
  intro meta' member writable
  rw [len, show (4 : UInt64).toNat = 4 from rfl, metas] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  have key (p : UInt64) (which : p = c.source ∨ p = c.dest) (l : p.toNat < 2 ^ 62) : memReadPubkey m (p + 8) = readPubkey s (p + 8) := by
    have e : (p + 8).toNat = p.toNat + 8 := plus (by simp; omega)
    exact key_same (s := s) (t := { s with mem := m }) (by omega) fun y low high => same p which y (by omega) (by omega)
  rcases member with rfl | rfl | rfl | rfl
  · exact key _ (.inl rfl) source
  · cases writable
  · exact key _ (.inr rfl) dest
  · cases writable

/-- Names given as in `t` are names as in `s` where the two hold the same keys. -/
theorem asks_renames {c : Transfer} {s t : SvmState} {m : UInt64 → UInt8} {inv : CpiInvocation} (asks : Asks c m inv)
    (source : c.source.toNat < 2 ^ 62) (dest : c.dest.toNat < 2 ^ 62) (names : NamesInput t m inv)
    (same : ∀ p : UInt64, p = c.source ∨ p = c.dest → ∀ y : UInt64, p.toNat + 8 ≤ y.toNat → y.toNat < p.toNat + 40 → t.mem y = s.mem y) :
    NamesInput s m inv := by
  obtain ⟨-, len, -, metas, -⟩ := asks
  intro meta' member writable
  refine (names meta' member writable).trans ?_
  rw [len, show (4 : UInt64).toNat = 4 from rfl, metas] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  have key (p : UInt64) (which : p = c.source ∨ p = c.dest) (l : p.toNat < 2 ^ 62) : readPubkey t (p + 8) = readPubkey s (p + 8) := by
    have e : (p + 8).toNat = p.toNat + 8 := plus (by simp; omega)
    exact key_same (by omega) fun y low high => same p which y (by omega) (by omega)
  rcases member with rfl | rfl | rfl | rfl
  · exact key _ (.inl rfl) source
  · cases writable
  · exact key _ (.inr rfl) dest
  · cases writable

/-- The assumption can be met: it holds of called programs that succeed and change nothing. -/
theorem keepsOwner_of_idle (s : SvmState) (c : Calls) (x : UInt64) (idle : s.cpiHandler = fun m _ => (0, m)) : KeepsOwner s c x :=
  fun _ _ _ _ _ _ _ _ h _ _ run a _ _ => call_same run (by rw [h, idle])

/-- A token account does not overlap an account of another size. -/
theorem holds_apart {s : SvmState} {x y : UInt64} {m o : Pubkey} (h : Holds s x m o) (size : s.readU64 (y + 80) ≠ tokenSize)
    (d : x = y ∨ x.toNat + extent ≤ y.toNat ∨ y.toNat + extent ≤ x.toNat) : x.toNat + extent ≤ y.toNat ∨ y.toNat + extent ≤ x.toNat :=
  d.resolve_left fun e => size (e ▸ h.2.1)

/-! ### Payments out of an escrow -/

/-- The state in which `transferSigned` calls, and what it calls. -/
theorem ready {b token source mint dest pool amount seeds : UInt64} {tag : UInt32} {bump : UInt8} {k1 k2 l1 l2 : UInt64}
    {v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : Unit} {s s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 u : SvmState}
    (us : Uses 512 s s0) (sp : s0.stackSp = b) (e : b.toNat + 512 = s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (m1 : writeMeta (b + 40) source 1 0 s0 = .ok v1 s1) (i1 : writeAccountInfo (b + 104) source s1 = .ok v2 s2)
    (m2 : writeMeta (b + 56) mint 0 0 s2 = .ok v3 s3) (i2 : writeAccountInfo (b + 160) mint s3 = .ok v4 s4)
    (m3 : writeMeta (b + 72) dest 1 0 s4 = .ok v5 s5) (i3 : writeAccountInfo (b + 216) dest s5 = .ok v6 s6)
    (m4 : writeMeta (b + 88) pool 0 1 s6 = .ok v7 s7) (i4 : writeAccountInfo (b + 272) pool s7 = .ok v8 s8)
    (hd : writeInstruction b (token + 8) (b + 40) 4 (b + 328) 10 (((s8.writeU8 (b + 328) 12).writeU64 (b + 329) amount).writeU8 (b + 337) 6) = .ok v9 s9)
    (p1 : seedStart (b + 344) tag bump k1 s9 = .ok v10 s10) (p2 : part (b + 344 + 32) 2 k2 l1 s10 = .ok v11 s11)
    (p3 : part (b + 344 + 32) 3 (b + 344 + 4) l2 s11 = .ok v12 s12)
    (last : u = (s12.writeU64 (b + 344 + 128) (b + 344 + 32)).writeU64 (b + 344 + 136) (3 + 1))
    (a : Account source ∧ Account mint ∧ Account dest ∧ Account pool) :
    Asks ⟨token, source, mint, dest, pool, amount⟩ u.mem (callOf u b (b + 104) 4 seeds 1) ∧ Uses 512 s u ∧
      Listing (fun y => y ∈ [source, mint, dest, pool]) (callOf u b (b + 104) 4 seeds 1) ∧ ∀ rc t x, sysInvokeSignedC b (b + 104) 4 seeds 1 u = .ok rc t → b.toNat + 512 ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → t.mem x = u.mem x := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have wb : b.toNat + 512 < 2 ^ 64 := by omega
  obtain ⟨l8, w8⟩ := laid_ok (c := ⟨token, source, mint, dest, pool, amount⟩) wb m1 i1 m2 i2 m3 i3 m4 i4
  obtain ⟨hd, dat, w9⟩ := data_ok wb hd
  have b344 : (b + 344).toNat = b.toNat + 344 := plus (by simp; omega)
  have k : (b + 344).toNat + 144 < 2 ^ 64 := by omega
  have w10 := (((start_wrote p1 (by decide) k).also (part_in p2 (by decide) k)).also (part_in p3 (by decide) k)).also
    ((in64 (o := 128) (v := b + 344 + 32) (by decide) k).also (in64 (o := 136) (v := 3 + 1) (by decide) k))
  rw [← last] at w10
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

/-- An accepted payment out of an escrow is one call, and it leaves the caller's stack as it was. -/
theorem transfer_ok {token source dest pool args : UInt64} {u : Unit} {s t : SvmState} (h : transferSigned token source dest pool args s = .ok u t)
    (room : 512 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (arg : s.stackSp.toNat ≤ args.toNat ∧ args.toNat + 16 ≤ ACC_MEM_LO.toNat)
    (a1 : Account source) (a2 : Account (s.readU64 args)) (a3 : Account dest) (a4 : Account pool) :
    Ran 512 s t ∧ (∃ inv, t.cpiTrace = s.cpiTrace ++ [inv]) ∧
      ∃ (v : SvmState) (stack seeds : UInt64), Unwritten s v.mem ∧
        Asks ⟨token, source, s.readU64 args, dest, pool, s.readU64 (args + 8)⟩ v.mem (callOf v stack (stack + 104) 4 seeds 1) ∧
        Listing (fun y => y ∈ [source, s.readU64 args, dest, pool]) (callOf v stack (stack + 104) 4 seeds 1) ∧
        sysInvokeSignedC stack (stack + 104) 4 seeds 1 v = .ok 0 t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  steps [transferSigned, signerFor] at h
  obtain ⟨b, s0, al, h⟩ := h
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : (512 : UInt64).toNat = 512 := rfl
  have args8 : (args + 8).toNat = args.toNat + 8 := plus (by simp; omega)
  rw [us.r64 (p := args) (by omega) (by omega), us.r64 (p := args + 8) (by omega) (by omega)] at h
  obtain ⟨_, _, m1, _, _, i1, _, _, m2, _, _, i2, _, _, m3, _, _, i3, _, _, m4, _, s8, i4, _, s9, hd, _, _, p1, _, _, p2, sg, _, ⟨_, _, p3, -, last⟩, rc, _, call, z, rfl⟩ := h
  obtain ⟨ask, use, listed, far⟩ := ready us sp e top m1 i1 m2 i2 m3 i3 m4 i4 hd p1 p2 p3 last ⟨a1, a2, a3, a4⟩ (seeds := sg)
  obtain ⟨tr, sp'⟩ := call_recorded call (eq_of_beq z)
  obtain rfl : rc = 0 := eq_of_beq z
  exact ⟨⟨fun x k l => (far _ _ x call (by omega) l).trans (use.mem x k), by rw [sp']; exact use.low, by rw [sp']; exact use.room⟩,
    ⟨_, tr.trans (congrArg (· ++ _) use.calls)⟩, _, b, sg, use.mem, ask, listed, call⟩

instance (v i p l : UInt64) : Silent (part v i p l) := by silent [part]
instance (s : UInt64) (tag : UInt32) (b : UInt8) (k : UInt64) : Silent (seedStart s tag b k) := by silent [seedStart]
instance (s n : UInt64) : Silent (signerFor s n) := by silent [signerFor]

/-- **A payment out of an escrow.** The function that makes every such payment makes one call: it asks the Token
    program it is given for the transfer of exactly the amount it is given, between the accounts it is given. `c` is anything
    that holds of this order in a memory in which the accounts are those of `s`. -/
theorem transfer_as {token source dest pool args : UInt64} {s : SvmState} {c : Calls}
    (room : 512 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (arg : s.stackSp.toNat ≤ args.toNat ∧ args.toNat + 16 ≤ ACC_MEM_LO.toNat)
    (a1 : Account source) (a2 : Account (s.readU64 args)) (a3 : Account dest) (a4 : Account pool)
    (seen : ∀ m i, Unwritten s m → Asks ⟨token, source, s.readU64 args, dest, pool, s.readU64 (args + 8)⟩ m i → c m i) :
    Makes [c] (transferSigned token source dest pool args) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold transferSigned
  repeat (refine .next (quiet _ _) fun _ _ _ => ?_)
  rename_i b s0 al _ _ l1 _ _ l2 _ _ m1 _ _ i1 _ _ m2 _ _ i2 _ _ m3 _ _ i3 _ _ m4 _ s8 i4 _ _ d1 _ _ d2 _ _ d3 _ s9 hd _ _ l3 _ _ p1 _ _ p2 sg u last
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : (512 : UInt64).toNat = 512 := rfl
  have args8 : (args + 8).toNat = args.toNat + 8 := plus (by simp; omega)
  obtain ⟨rfl, rfl⟩ := load64_ok.mp l1
  obtain ⟨rfl, rfl⟩ := load64_ok.mp l2
  obtain ⟨-, rfl⟩ := load8_ok.mp l3
  obtain rfl := store8_ok.mp d1
  obtain rfl := store64_ok.mp d2
  obtain rfl := store8_ok.mp d3
  steps [signerFor] at last
  obtain ⟨_, _, p3, -, last⟩ := last
  rw [UInt64.add_zero, us.r64 (p := args) (by omega) (by omega)] at m2 i2
  rw [us.r64 (p := args + 8) (by omega) (by omega)] at hd
  obtain ⟨ask, use, -, -⟩ := ready us sp e top m1 i1 m2 i2 m3 i3 m4 i4 hd p1 p2 p3 last ⟨a1, a2, a3, a4⟩ (seeds := sg)
  refine .call (seen _ _ use.mem ask) (fun rc t _ n => ⟨quiet _ _, rc, t, ?_⟩) fun _ _ _ _ => .quiet (quiet _ _)
  rw [beq_false_of_ne n]; rfl

theorem transfer_makes {token source dest pool args : UInt64} {s : SvmState}
    (room : 512 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (arg : s.stackSp.toNat ≤ args.toNat ∧ args.toNat + 16 ≤ ACC_MEM_LO.toNat)
    (a1 : Account source) (a2 : Account (s.readU64 args)) (a3 : Account dest) (a4 : Account pool) :
    Makes [Asks ⟨token, source, s.readU64 args, dest, pool, s.readU64 (args + 8)⟩] (transferSigned token source dest pool args) s :=
  transfer_as room top arg a1 a2 a3 a4 fun _ _ _ p => p

/-! ### Going through a handler -/

instance (arr i : UInt64) : Silent (acc arr i) := by silent [acc]
instance (a k e : UInt64) : Silent (requireKey a k e) := by silent [requireKey]
instance (a : UInt64) : Silent (requireSigned a) := by silent [requireSigned]
instance (a : UInt64) : Silent (Wrapper.requireWritable a) := by silent [Wrapper.requireWritable]
instance (p a b c d : UInt64) : Silent (keyIs p a b c d) := by silent [keyIs]
instance (a : UInt64) : Silent (requireTokenProgram a) := by silent [requireTokenProgram]
instance (a : UInt64) : Silent (requireQuoteMint a) := by silent [requireQuoteMint]
instance (a m : UInt64) : Silent (holdsMint a m) := by silent [holdsMint]
instance (a : UInt64) : Silent (initialised a) := by silent [initialised]
instance (a m o : UInt64) : Silent (tokensOf a m o) := by silent [tokensOf]
instance (a m o : UInt64) : Silent (usable a m o) := by silent [usable]
instance (p n g t : UInt64) : Silent (seedsDiff p n g t) := by silent [seedsDiff]
instance (p n g t e : UInt64) : Silent (requireStored p n g t e) := by silent [requireStored]
instance (a g : UInt64) : Silent (lpPool a g) := by silent [lpPool]
instance (a b c : UInt64) (d : UInt32) : Silent (requestSeeds a b c d) := by silent [requestSeeds]
instance (a p g : UInt64) : Silent (lpRequest a p g) := by silent [lpRequest]
instance (f a : UInt64) : Silent (lower f a) := by silent [lower]
instance (f a : UInt64) : Silent (raise f a) := by silent [raise]
instance (a : UInt64) : Silent (balance a) := by silent [balance]
instance (p : UInt64) : Silent (clearKey p) := by silent [clearKey]
instance (a d : UInt64) : Silent (giveBack a d) := by silent [giveBack]
instance (a d : UInt64) : Silent (closeRequest a d) := by silent [closeRequest]
instance (a d : UInt64) : Silent (closeLot a d) := by silent [closeLot]
instance (a m : UInt64) : Silent (requireDestinationWritable a m) := by silent [requireDestinationWritable]
instance (a m o w : UInt64) : Silent (checkComponent a m o w) := by silent [checkComponent]
theorem dest_ok {a m : UInt64} {u : Unit} {s t : SvmState} (h : requireDestinationWritable a m s = .ok u t) : t = s := by
  unfold requireDestinationWritable at h
  split at h
  · exact writes_ok h
  · exact (pure_ok.mp h).2
instance (a p : UInt64) : Silent (collectAccounts a p) := by silent [collectAccounts]

section
variable {α : Type} {l : List Calls} {P : SvmState → Prop} {s : SvmState}

theorem next_acc {arr i : UInt64} {f : UInt64 → SolanaM α} (h : Runs l P (f (s.readU64 (arr + 8 * i))) s) : Runs l P (acc arr i >>= f) s :=
  .next fun x t e => by obtain ⟨rfl, rfl⟩ := acc_ok.mp e; exact h
theorem next_signed {a : UInt64} {f : Unit → SolanaM α} (h : s.readU8 (a + 1) ≠ 0 → Runs l P (f ()) s) : Runs l P (requireSigned a >>= f) s :=
  .next fun x t e => by obtain ⟨k, rfl⟩ := signed_ok.mp e; exact h k
theorem next_writes {a : UInt64} {f : Unit → SolanaM α} (h : Runs l P (f ()) s) : Runs l P (Wrapper.requireWritable a >>= f) s :=
  .next fun x t e => by obtain rfl := writes_ok e; exact h
theorem next_key {a k e : UInt64} {f : Unit → SolanaM α} (h : readPubkey s (a + 8) = readPubkey s k → Runs l P (f ()) s) : Runs l P (requireKey a k e >>= f) s :=
  .next fun x t e => by obtain ⟨k, rfl⟩ := key_ok.mp e; exact h k
theorem next_token {a : UInt64} {f : Unit → SolanaM α} (h : readPubkey s (a + 8) = tokenProgram → Runs l P (f ()) s) : Runs l P (requireTokenProgram a >>= f) s :=
  .next fun x t e => by obtain ⟨k, rfl⟩ := token_ok.mp e; exact h k
theorem next_quote {a : UInt64} {f : Unit → SolanaM α} (h : readPubkey s (a + 8) = quoteMint → Runs l P (f ()) s) : Runs l P (requireQuoteMint a >>= f) s :=
  .next fun x t e => by obtain ⟨k, rfl⟩ := quote_ok.mp e; exact h k
theorem next_balance {a : UInt64} {f : UInt64 → SolanaM α} (h : Runs l P (f (s.readU64 (a + 88 + tokenAmount))) s) : Runs l P (balance a >>= f) s := next_load64 h
end

theorem Holds.same {k : Nat} {s t : SvmState} {a : UInt64} {m o : Pubkey} (h : Holds t a m o) (u : Uses k s t) (n : Near s a ∧ Near s (a + 88)) : Holds s a m o := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have z := u.name (o := 0) n.2 (by decide)
  rw [UInt64.add_zero] at z
  exact ⟨(u.name n.1 (by decide)).symm.trans h1, (u.word n.1 (by decide)).symm.trans h2, z.symm.trans h3,
    (u.name n.2 (by decide)).symm.trans h4, (u.byte n.2 (by decide)).symm.trans h5⟩

theorem held_back {k : Nat} {s t : SvmState} {a : UInt64} {m o : Pubkey} (h : Holds s a m o) (u : Uses k s t) (n : Near s a ∧ Near s (a + 88)) : Holds t a m o := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have z := u.name (o := 0) n.2 (by decide)
  rw [UInt64.add_zero] at z
  exact ⟨(u.name n.1 (by decide)).trans h1, (u.word n.1 (by decide)).trans h2, z.trans h3, (u.name n.2 (by decide)).trans h4, (u.byte n.2 (by decide)).trans h5⟩

theorem IsRequest.same {k : Nat} {s t : SvmState} {r p g : UInt64} (h : IsRequest t r p g) (u : Uses k s t) (n : Near s r ∧ Near s (r + 88)) (m : Near s p ∧ Near s (p + 88))
    (o : Near s g) : IsRequest s r p g := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have z := u.word (o := 0) n.2 (by decide)
  have y := u.name (o := 0) o (by decide)
  rw [UInt64.add_zero] at z y
  exact ⟨(u.name n.1 (by decide)).symm.trans (h1.trans y), (u.word n.1 (by decide)).symm.trans h2, z.symm.trans h3,
    (u.name n.2 (by decide)).symm.trans (h4.trans (u.name m.1 (by decide)))⟩

/-! ### CollectRequest -/

theorem lower_ok {f a : UInt64} {u : Unit} {s t : SvmState} (h : lower f a s = .ok u t) : a ≤ s.readU64 f ∧ t = s.writeU64 f (s.readU64 f - a) := by
  steps [lower] at h; exact ⟨of_decide_eq_true h.1, h.2⟩

theorem component_ok {dest mint owner owed : UInt64} {u : Unit} {s t : SvmState} (h : checkComponent dest mint owner owed s = .ok u t) :
    t = s ∧ (owed ≠ 0 → Holds s dest (readPubkey s (mint + 8)) (readPubkey s owner)) := by
  unfold checkComponent at h
  split at h
  · obtain ⟨a, rfl⟩ := require_ok.mp h; exact ⟨rfl, fun n => absurd (eq_of_beq a) n⟩
  · split at h
    · rename_i z
      obtain ⟨_, _, a, b⟩ := bind_ok.mp h
      obtain ⟨rfl, -⟩ := mint_ok a
      exact ⟨(require_ok.mp b).2, fun n => absurd (eq_of_beq z) n⟩
    · obtain ⟨_, _, a, b⟩ := bind_ok.mp h
      obtain ⟨rfl, k⟩ := usable_ok a
      obtain ⟨c, rfl⟩ := require_ok.mp b
      exact ⟨rfl, fun _ => k c⟩

/-- A payment prepared on the stack: the two words at `args` name the mint and the amount. -/
theorem prepared {mint amount args : UInt64} {s s0 : SvmState} (al : stackAlloc 16 s = .ok args s0) (room : 16 ≤ s.stackSp.toNat) :
    let t := (s0.writeU64 (args + 0) mint).writeU64 (args + 8) amount
    Uses 16 s t ∧ t.stackSp = args ∧ args.toNat + 16 = s.stackSp.toNat ∧ t.readU64 args = mint ∧ t.readU64 (args + 8) = amount := by
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : (16 : UInt64).toNat = 16 := rfl
  have b : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toBitVec.isLt
  have e8 : (args + 8).toNat = args.toNat + 8 := plus (by simp; omega)
  rw [UInt64.add_zero]
  have w1 := wrote64 s0 (p := args) (v := mint) (by omega)
  have w2 := wrote64 (s0.writeU64 args mint) (p := args + 8) (v := amount) (by omega)
  refine ⟨(us.wrote w1 (by omega)).wrote w2 (by omega), sp, by omega, ?_, SvmState.readU64_writeU64_same ..⟩
  rw [w2.r64 (by omega) (by omega)]; exact SvmState.readU64_writeU64_same ..

theorem escrow_as {token source dest pool args : UInt64} {s : SvmState} {c : Calls}
    (room : 512 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (arg : s.stackSp.toNat ≤ args.toNat ∧ args.toNat + 16 ≤ ACC_MEM_LO.toNat)
    (a1 : Account source) (a2 : Account (s.readU64 args)) (a3 : Account dest) (a4 : Account pool)
    (seen : s.readU64 (args + 8) ≠ 0 → ∀ m i, Unwritten s m → Asks ⟨token, source, s.readU64 args, dest, pool, s.readU64 (args + 8)⟩ m i → c m i) :
    Runs (if s.readU64 (args + 8) = 0 then [] else [c]) (Ran 512 s) (payFromEscrow token source dest pool args) s := by
  unfold payFromEscrow
  refine next_load64 ?_
  by_cases h : s.readU64 (args + 8) = 0
  · simp only [h, ite_true, bne_self_eq_false, Bool.false_eq_true, ite_false]
    exact .done fun u t e => by obtain ⟨-, rfl⟩ := pure_ok.mp e; exact ((Uses.refl _).more (Nat.zero_le _)).ran
  · simp only [h, ite_false, bne_iff_ne, ne_eq, not_false_eq_true, ite_true]
    exact ⟨transfer_as room top arg a1 a2 a3 a4 (seen h), fun u t e => (transfer_ok e room top arg a1 a2 a3 a4).1⟩

theorem escrow_runs {token source dest pool args : UInt64} {s : SvmState}
    (room : 512 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (arg : s.stackSp.toNat ≤ args.toNat ∧ args.toNat + 16 ≤ ACC_MEM_LO.toNat)
    (a1 : Account source) (a2 : Account (s.readU64 args)) (a3 : Account dest) (a4 : Account pool) :
    Runs (payment ⟨token, source, s.readU64 args, dest, pool, s.readU64 (args + 8)⟩) (Ran 512 s) (payFromEscrow token source dest pool args) s :=
  escrow_as room top arg a1 a2 a3 a4 fun _ _ _ _ p => p

theorem component_as {arr escrow dest mint amount : UInt64} {n : Nat} {s : SvmState} {c : Calls} (i : Input s arr n) (n9 : 9 < n) (room : 528 ≤ s.stackSp.toNat)
    (a1 : Account escrow) (a2 : Account mint) (a3 : Account dest)
    (seen : amount ≠ 0 → ∀ m i, Unwritten s m → Asks ⟨s.readU64 (arr + 8 * 9), escrow, mint, dest, s.readU64 (arr + 8 * 1), amount⟩ m i → c m i) :
    Runs (if amount = 0 then [] else [c]) (Ran 528 s) (payComponent arr escrow dest mint amount) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  unfold payComponent
  refine .next fun args s0 al => .next fun _ s1 st1 => .next fun _ t st2 => ?_
  obtain rfl := store64_ok.mp st1
  obtain rfl := store64_ok.mp st2
  obtain ⟨us, sp, e, r1, r2⟩ := prepared (mint := mint) (amount := amount) al (by omega)
  refine next_acc (next_acc ?_)
  rw [i.same us.ran 9 n9, i.same us.ran 1 (by simp; omega)]
  have k := escrow_as (c := c) (token := s.readU64 (arr + 8 * 9)) (source := escrow) (dest := dest) (pool := s.readU64 (arr + 8 * 1)) (args := args)
    (s := (s0.writeU64 (args + 0) mint).writeU64 (args + 8) amount) (by rw [sp]; omega) (by rw [sp]; omega) (by rw [sp]; omega) a1 (by rw [r1]; exact a2) a3 (i.acc 1 (by simp; omega))
    (fun nz m j k p => by
      rw [r2] at nz
      rw [r1, r2] at p
      exact seen nz m j (fun x l => (k x (by rw [sp]; omega)).trans (us.mem x l)) p)
  rw [r2] at k
  exact ⟨k.1, fun u t e => us.ran.trans (k.2 u t e)⟩

theorem component_runs {arr escrow dest mint amount : UInt64} {n : Nat} {s : SvmState} (i : Input s arr n) (n9 : 9 < n) (room : 528 ≤ s.stackSp.toNat)
    (a1 : Account escrow) (a2 : Account mint) (a3 : Account dest) :
    Runs (payment ⟨s.readU64 (arr + 8 * 9), escrow, mint, dest, s.readU64 (arr + 8 * 1), amount⟩) (Ran 528 s) (payComponent arr escrow dest mint amount) s :=
  component_as i n9 room a1 a2 a3 fun _ _ _ _ p => p

/-- A payment of a component leaves the token owner of the account at `x` as it was, if the Token program's transfer
    does. -/
theorem component_keeps {arr escrow dest mint amount x : UInt64} {n : Nat} {u : Unit} {s t : SvmState} (i : Input s arr n) (n9 : 9 < n)
    (room : 528 ≤ s.stackSp.toNat) (a1 : Account escrow) (a2 : Account mint) (a3 : Account dest) (ax : Account x)
    (h : payComponent arr escrow dest mint amount s = .ok u t)
    (beside : ∀ y ∈ [escrow, mint, dest, s.readU64 (arr + 8 * 1)], Aside y x)
    (keeps : amount ≠ 0 →
      KeepsOwner s (OnInput s (Asks ⟨s.readU64 (arr + 8 * 9), escrow, mint, dest, s.readU64 (arr + 8 * 1), amount⟩)) x) :
    readPubkey t (x + 88 + Tok.owner) = readPubkey s (x + 88 + Tok.owner) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  unfold payComponent at h
  obtain ⟨args, s0, al, h⟩ := bind_ok.mp h
  obtain ⟨_, s1, st1, h⟩ := bind_ok.mp h
  obtain ⟨_, s2, st2, h⟩ := bind_ok.mp h
  obtain rfl := store64_ok.mp st1
  obtain rfl := store64_ok.mp st2
  obtain ⟨us, sp, e, r1, r2⟩ := prepared (mint := mint) (amount := amount) al (by omega)
  obtain ⟨_, v1, k1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := acc_ok.mp k1
  obtain ⟨_, v2, k2, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := acc_ok.mp k2
  rw [i.same us.ran 9 n9, i.same us.ran 1 (by simp; omega)] at h
  unfold payFromEscrow at h
  obtain ⟨_, v3, k3, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := load64_ok.mp k3
  rw [r2] at h
  have before : readPubkey ((s0.writeU64 (args + 0) mint).writeU64 (args + 8) amount) (x + 88 + Tok.owner) = readPubkey s (x + 88 + Tok.owner) := by
    have k := above_key (s := s) (t := (s0.writeU64 (args + 0) mint).writeU64 (args + 8) amount) (fun a l => us.mem a (by omega)) ax (o := 88 + Tok.owner) (by decide)
    rw [← UInt64.add_assoc] at k
    exact k
  by_cases z : amount = 0
  · subst z
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at h
    rw [(pure_ok.mp h).2]; exact before
  · rw [ite_eq_left (show (amount != 0) = true by simpa using z)] at h
    obtain ⟨-, -, v, stack, seeds, seen, ask, listed, call⟩ := transfer_ok h (by rw [sp]; omega) (by rw [sp]; omega) (by rw [sp]; omega) a1 (by rw [r1]; exact a2) a3
      (i.acc 1 (by simp; omega))
    rw [r1, r2] at ask
    rw [r1] at listed
    have handler : ((s0.writeU64 (args + 0) mint).writeU64 (args + 8) amount).cpiHandler = s.cpiHandler := by
      have k : s0.cpiHandler = s.cpiHandler := handler_ok al
      exact k
    have hv : v.cpiHandler = s.cpiHandler :=
      (call_handler call).symm.trans ((transfer_makes (by rw [sp]; omega) (by rw [sp]; omega) (by rw [sp]; omega) a1 (by rw [r1]; exact a2) a3
        (i.acc 1 (by simp; omega))).handler h |>.trans handler)
    have names : NamesInput s v.mem (callOf v _ _ _ _ _) := asks_names ask a1.2 a3.2 fun p which y low _ => by
      have high : ACC_MEM_LO.toNat ≤ p.toNat := by
        rcases which with e | e
        · rw [e]; exact a1.1
        · rw [e]; exact a3.1
      exact (seen y (by rw [sp]; omega)).trans (us.mem y (by omega))
    refine ((keeps z).owner hv ⟨ask, names⟩ call ax (listed.mono beside)).trans (Eq.trans ?_ before)
    have k := above_key (s := (s0.writeU64 (args + 0) mint).writeU64 (args + 8) amount) (t := v) (fun a l => seen a (by rw [sp]; omega)) ax (o := 88 + Tok.owner) (by decide)
    rw [← UInt64.add_assoc] at k
    exact k

theorem clear_ok {p : UInt64} {u : Unit} {s t : SvmState} (h : clearKey p s = .ok u t) (w : p.toNat + 32 < 2 ^ 64) : Wrote p.toNat 32 s t := by
  steps [clearKey] at h
  subst h
  have e : p = p + 0 := by simp
  refine (Wrote.also ?_ (in64 (o := 8) (by decide) w)).also ((in64 (o := 16) (by decide) w).also (in64 (o := 24) (by decide) w))
  exact (wrote64 s (by omega)).wide (Nat.le_refl _) (by omega)

/-- An account handed back has no data left, and only its header and the balance of the receiver change. -/
theorem give_ok {a dest : UInt64} {u : Unit} {s t : SvmState} (h : giveBack a dest s = .ok u t) (w1 : Account a) (w2 : Account dest)
    (d : a = dest ∨ a.toNat + extent ≤ dest.toNat ∨ dest.toNat + extent ≤ a.toNat) : t.readU64 (a + 80) = 0 := by
  have l1 := w1.2; have l2 := w2.2
  steps [giveBack, AccountView.lamports, AccountView.setLamports] at h
  obtain ⟨_, m, c, -, rfl⟩ := h
  have o40 : (AccountView.ownerPtr a).toNat = a.toNat + 40 := plus (n := 40) (by simp; omega)
  have o72 : (a + ABI.accLamportsOffset).toNat = a.toNat + 72 := plus (n := 72) (by simp; omega)
  have d72 : (dest + ABI.accLamportsOffset).toNat = dest.toNat + 72 := plus (n := 72) (by simp; omega)
  have o80 : (a + 80).toNat = a.toNat + 80 := plus (by simp; omega)
  have x : extent = 10328 := rfl
  have w1 := wrote64 m (p := a + ABI.accLamportsOffset) (v := 0) (by omega)
  have w2 := wrote64 (m.writeU64 (a + ABI.accLamportsOffset) 0) (p := dest + ABI.accLamportsOffset)
    (v := m.readU64 (dest + ABI.accLamportsOffset) + m.readU64 (a + ABI.accLamportsOffset)) (by omega)
  have far : dest.toNat + 80 ≤ a.toNat + 80 ∨ a.toNat + 88 ≤ dest.toNat + 72 := by
    rcases d with rfl | d | d <;> omega
  rw [w2.r64 (by omega) (by omega), w1.r64 (by omega) (by omega), (clear_ok c (by omega)).r64 (by omega) (by omega)]
  exact SvmState.readU64_writeU64_same ..

theorem accounts_ok {arr p : UInt64} {u : Unit} {s t : SvmState} (h : collectAccounts arr p s = .ok u t) :
    let a := fun i : UInt64 => s.readU64 (arr + 8 * i)
    t = s ∧ readPubkey s (a 3 + 8) = readPubkey s (p + Pool.depositEscrow) ∧ readPubkey s (a 4 + 8) = readPubkey s (p + Pool.shareEscrow) ∧
      readPubkey s (a 7 + 8) = quoteMint ∧ readPubkey s (a 8 + 8) = readPubkey s (p + Pool.shareMint) ∧ readPubkey s (a 9 + 8) = tokenProgram := by
  steps [collectAccounts, acc_ok, key_ok, quote_ok, token_ok] at h
  exact ⟨h.2.2.2.2.2, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem closed_ok {a dest : UInt64} {u : Unit} {s t : SvmState} (h : closeRequest a dest s = .ok u t) (w1 : Account a) (w2 : Account dest)
    (d : a = dest ∨ a.toNat + extent ≤ dest.toNat ∨ dest.toNat + extent ≤ a.toNat) : t.readU64 (a + 80) = 0 := by
  steps [closeRequest] at h
  obtain ⟨_, _, -, _, _, -, _, _, -, _, _, -, _, _, -, _, _, -, g⟩ := h
  exact give_ok g w1 w2 d

/-- What holds when `collectRequest` succeeds: `a i` is the account at position `i`, `s` the state before, `t` after. -/
structure Collected (s t : SvmState) (program : UInt64) (a : UInt64 → UInt64) : Prop where
  /-- The user of the request signed. -/
  signed : s.readU8 (a 0 + 1) ≠ 0 ∧ readPubkey s (a 0 + 8) = readPubkey s (a 2 + 88 + Req.user)
  /-- Pool and request belong to this program and to each other, and the request is executed or returned. -/
  bound : IsPool s (a 1) program ∧ IsRequest s (a 2) (a 1) program ∧ (s.readU8 (a 2 + 88 + Req.state)).toUInt64 = stateCollectible
  /-- The Token program pays, out of the escrows of the pool. -/
  source : readPubkey s (a 9 + 8) = tokenProgram ∧ readPubkey s (a 3 + 8) = readPubkey s (a 1 + 88 + Pool.depositEscrow) ∧
    readPubkey s (a 4 + 8) = readPubkey s (a 1 + 88 + Pool.shareEscrow)
  mints : readPubkey s (a 7 + 8) = quoteMint ∧ readPubkey s (a 8 + 8) = readPubkey s (a 1 + 88 + Pool.shareMint)
  /-- What is owed goes to an account that the user controls. -/
  quoteTo : s.readU64 (a 2 + 88 + Req.owedQuote) ≠ 0 → Holds s (a 5) quoteMint (readPubkey s (a 0 + 8))
  sharesTo : s.readU64 (a 2 + 88 + Req.owedShares) ≠ 0 → Holds s (a 6) (readPubkey s (a 1 + 88 + Pool.shareMint)) (readPubkey s (a 0 + 8))
  /-- The request is gone afterwards: nobody can collect it again. -/
  gone : t.readU64 (a 2 + 80) = 0

/-- **CollectRequest.** It makes at most two calls: the quote owed and the shares owed by the request, each paid in full
    out of the pool's escrow. It succeeds only for the user of the request and only towards accounts of that user.
    At each order the destination's token owner is the user stored in the request. For the share payment, which follows the
    quote payment, on the condition that the Token program's quote transfer changes no token owner of the share
    destination (`KeepsOwner`), in calls that name their writable accounts by the keys of `s` (`OnInput`). -/
theorem collect_request {arr program : UInt64} {s : SvmState} (i : Input s arr 10) (own : Near s program) (room : 2048 ≤ s.stackSp.toNat) :
    let a := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let user := readPubkey s (a 2 + 88 + Req.user)
    let quote : Transfer := ⟨a 9, a 3, a 7, a 5, a 1, s.readU64 (a 2 + 88 + Req.owedQuote)⟩
    let shares : Transfer := ⟨a 9, a 4, a 8, a 6, a 1, s.readU64 (a 2 + 88 + Req.owedShares)⟩
    Runs (paidTo quote user ++ if shares.amount = 0 then [] else
        [fun m i => Asks shares m i ∧ ((quote.amount ≠ 0 → KeepsOwner s (OnInput s (Asks quote)) (a 6)) → ownerIn m (a 6) = user)])
      (fun t => Collected s t program a) (collectRequest arr program) s := by
  intro a user quote shares
  dsimp only [paidTo]
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have in' (k : UInt64) (h : k.toNat < 10) : Account (a k) := i.acc k h
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  unfold collectRequest
  refine next_acc <| next_acc <| next_acc <| next_signed fun c1 => next_writes <| next_writes <| next_writes <| next_acc <| next_writes <| next_acc <|
    next_writes <| next_acc <| next_acc <| next_same dest_ok <| next_acc <| next_acc <| next_same dest_ok ?_
  refine .next fun _ t1 pl => ?_
  obtain ⟨rfl, u1, isPool⟩ := pool_ok pl (by omega)
  refine next_fact accounts_ok fun ⟨e3, e4, e7, e8, e9⟩ => .next fun _ t2 rq => ?_
  obtain ⟨rfl, u2, isReq⟩ := request_ok rq (by have := u1.room; omega)
  have u := u1.trans u2
  refine next_load8 <| next_require fun st => next_key fun ow => next_load64 <| next_load64 <| next_acc <| next_acc <| next_fact component_ok fun k1 =>
    next_acc <| next_acc <| next_fact component_ok fun k2 => .next fun _ t3 l1 => .next fun _ t4 l2 => ?_
  obtain ⟨-, l1⟩ := lower_ok l1
  obtain ⟨-, l2⟩ := lower_ok l2
  have r {k : UInt64} (h : k.toNat < 10) := i.same u.ran k h
  have r1 {k : UInt64} (h : k.toNat < 10) := i.same u1.ran k h
  have n0 := near (in' 0 (by decide)) top; have n1 := near (in' 1 (by decide)) top; have n2 := near (in' 2 (by decide)) top
  simp only [r (k := 5) (by decide), r (k := 6) (by decide), r (k := 7) (by decide), r (k := 8) (by decide)] at k1 k2
  simp only [r1 (k := 3) (by decide), r1 (k := 4) (by decide), r1 (k := 7) (by decide), r1 (k := 8) (by decide), r1 (k := 9) (by decide)] at e3 e4 e7 e8 e9
  have q := u.word (o := Req.owedQuote) n2.2 (by decide)
  have h := u.word (o := Req.owedShares) n2.2 (by decide)
  have r4 : Ran 416 s t4 := by rw [l2, l1]; exact ran_field (ran_field u.ran (in' 1 (by decide)) (by decide)) (in' 1 (by decide)) (by decide)
  have i4 := i.keep r4
  -- who the destinations belong to, in the state `t4` of the first payment
  have who := u.name n0.1 (o := 8) (by decide)
  have signer : readPubkey s (a 0 + 8) = user := who.symm.trans (ow.trans (u.name n2.2 (by decide)))
  have m7 := (u1.name (near (in' 7 (by decide)) top).1 (by decide)).symm.trans e7
  have m8 := (u1.name (near (in' 8 (by decide)) top).1 (by decide)).symm.trans (e8.trans (u1.name n1.2 (by decide)))
  have quoteTo : s.readU64 (a 2 + 88 + Req.owedQuote) ≠ 0 → Holds s (a 5) quoteMint (readPubkey s (a 0 + 8)) := fun n => by
    have k := (k1 (by rw [q]; exact n)).same u (near (in' 5 (by decide)) top)
    rw [u.name (near (in' 7 (by decide)) top).1 (by decide), m7] at k
    exact who ▸ k
  have sharesTo : s.readU64 (a 2 + 88 + Req.owedShares) ≠ 0 → Holds s (a 6) (readPubkey s (a 1 + 88 + Pool.shareMint)) (readPubkey s (a 0 + 8)) := fun n => by
    have k := (k2 (by rw [h]; exact n)).same u (near (in' 6 (by decide)) top)
    rw [u.name (near (in' 8 (by decide)) top).1 (by decide), m8] at k
    exact who ▸ k
  -- neither is the pool, whose counters are written before the payments
  have poolSized : s.readU64 (a 1 + 80) ≠ tokenSize := by rw [isPool.2.1]; decide
  have owner4 (d : UInt64) (ad : Account d) (ap : d.toNat + extent ≤ (a 1).toNat ∨ (a 1).toNat + extent ≤ d.toNat) :
      readPubkey t4 (d + 88 + Tok.owner) = readPubkey s (d + 88 + Tok.owner) := by
    have big := ad.2; have pb := (in' 1 (by decide)).2
    have x : extent = 10328 := rfl
    have e88 : (d + 88).toNat = d.toNat + 88 := plus (by simp; omega)
    have e120 : (d + 88 + Tok.owner).toNat = d.toNat + 120 := by rw [plus (by simp [Tok.owner]; omega), e88]; rfl
    have field (o : UInt64) (l : o.toNat ≤ 1000) : (a 1 + 88 + o).toNat = (a 1).toNat + 88 + o.toNat := by
      have e : (a 1 + 88).toNat = (a 1).toNat + 88 := plus (by simp; omega)
      rw [plus (by omega), e]
    have f1 : (s.readU64 (arr + 8 * 1) + 88 + Pool.owedQuote).toNat = (a 1).toNat + 88 + Pool.owedQuote.toNat := field _ (by decide)
    have f2 : (s.readU64 (arr + 8 * 1) + 88 + Pool.owedShares).toNat = (a 1).toNat + 88 + Pool.owedShares.toNat := field _ (by decide)
    have o1 : Pool.owedQuote.toNat ≤ 1000 := by decide
    have o2 : Pool.owedShares.toNat ≤ 1000 := by decide
    refine key_same (by omega) fun y y1 y2 => ?_
    have keep (v : SvmState) (p w : UInt64) (l : y.toNat < p.toNat ∨ p.toNat + 8 ≤ y.toNat) (fit : p.toNat + 8 < 2 ^ 64) :
        (v.writeU64 p w).mem y = v.mem y := (wrote64 v (p := p) (v := w) fit).mem y l
    have low : y.toNat < ACC_MEM_LO.toNat ∨ ACC_MEM_LO.toNat ≤ y.toNat := by omega
    rw [l2, l1, keep _ _ _ (by omega) (by omega), keep _ _ _ (by omega) (by omega)]
    exact u.mem y (by have := ad.1; omega)
  have h4 : t4.cpiHandler = s.cpiHandler := by
    rw [l2, l1]; exact (handler_ok rq).trans (handler_ok pl)
  have c1' := component_as (escrow := a 3) (dest := a 5) (mint := a 7) (amount := s.readU64 (a 2 + 88 + Req.owedQuote))
    (c := fun m j => Asks quote m j ∧ ownerIn m (a 5) = user) i4 (by decide)
    (by have := r4.room; omega) (in' 3 (by decide)) (in' 7 (by decide)) (in' 5 (by decide))
    (fun nz m j k p => by
      rw [i.same r4 9 (by decide), i.same r4 1 (by decide)] at p
      have holds := quoteTo nz
      refine ⟨p, (ownerIn_unwritten k (by have := r4.low; omega) (in' 5 (by decide))).trans ?_⟩
      rw [owner4 _ (in' 5 (by decide)) (holds_apart holds poolSized (i.apart 5 1 (by decide) (by decide)))]
      exact holds.2.2.2.1.trans signer)
  refine next_acc <| next_acc <| next_acc ?_
  rw [i.same r4 3 (by decide), i.same r4 5 (by decide), i.same r4 7 (by decide), q, h]
  refine .part c1'.1 fun _ t5 e5 => ?_
  have r5 := r4.trans (c1'.2 _ _ e5)
  have c2' := component_as (escrow := a 4) (dest := a 6) (mint := a 8) (amount := s.readU64 (a 2 + 88 + Req.owedShares))
    (c := fun m j => Asks shares m j ∧ ((quote.amount ≠ 0 → KeepsOwner s (OnInput s (Asks quote)) (a 6)) → ownerIn m (a 6) = user))
    (i.keep r5) (by decide)
    (by have := r5.room; omega) (in' 4 (by decide)) (in' 8 (by decide)) (in' 6 (by decide))
    (fun nz m j k p => by
      rw [i.same r5 9 (by decide), i.same r5 1 (by decide)] at p
      refine ⟨p, fun keeps => (ownerIn_unwritten k (by have := r5.low; omega) (in' 6 (by decide))).trans ?_⟩
      have holds := sharesTo nz
      have kept := component_keeps (x := a 6) i4 (by decide) (by have := r4.room; omega) (in' 3 (by decide)) (in' 7 (by decide))
        (in' 5 (by decide)) (in' 6 (by decide)) e5
        (fun y m => by
          have far := i.clear 6 (by decide)
          rw [i.same r4 1 (by decide)] at m
          simp only [List.mem_cons, List.not_mem_nil, or_false] at m
          rcases m with rfl | rfl | rfl | rfl
          · exact far 3 (by decide)
          · exact far 7 (by decide)
          · exact far 5 (by decide)
          · exact far 1 (by decide))
        (fun n => by
          rw [i.same r4 9 (by decide), i.same r4 1 (by decide)]
          have i3 := in' 3 (by decide); have i5 := in' 5 (by decide)
          refine ((keeps n).of h4).fewer fun m j p => ⟨p.1, asks_renames (t := t4) p.1 i3.2 i5.2 p.2 fun d which y low high => ?_⟩
          have keys (k : UInt64) (l : k.toNat < 10) (y : UInt64) (low : (a k).toNat + 8 ≤ y.toNat) (high : y.toNat < (a k).toNat + 40) :
              t4.mem y = s.mem y := by
            have big := (in' k l).2; have pb := (in' 1 (by decide)).2
            have x : extent = 10328 := rfl
            have field (o : UInt64) (l : o.toNat ≤ 1000) : (a 1 + 88 + o).toNat = (a 1).toNat + 88 + o.toNat := by
              have e : (a 1 + 88).toNat = (a 1).toNat + 88 := plus (by simp; omega)
              rw [plus (by omega), e]
            have f1 : (s.readU64 (arr + 8 * 1) + 88 + Pool.owedQuote).toNat = (a 1).toNat + 88 + Pool.owedQuote.toNat := field _ (by decide)
            have f2 : (s.readU64 (arr + 8 * 1) + 88 + Pool.owedShares).toNat = (a 1).toNat + 88 + Pool.owedShares.toNat := field _ (by decide)
            have o1 : Pool.owedQuote.toNat ≤ 1000 := by decide
            have o2 : Pool.owedShares.toNat ≤ 1000 := by decide
            have ap : a k = a 1 ∨ (a k).toNat + extent ≤ (a 1).toNat ∨ (a 1).toNat + extent ≤ (a k).toNat := i.apart k 1 l (by decide)
            have off : y.toNat < (a 1).toNat + 88 ∨ (a 1).toNat + 1200 ≤ y.toNat := by
              rcases ap with e | e | e
              · rw [e] at high; omega
              · omega
              · omega
            have keep (v : SvmState) (p w : UInt64) (l : y.toNat < p.toNat ∨ p.toNat + 8 ≤ y.toNat) (fit : p.toNat + 8 < 2 ^ 64) :
                (v.writeU64 p w).mem y = v.mem y := (wrote64 v (p := p) (v := w) fit).mem y l
            have big1 := (in' k l).1
            rw [l2, l1, keep _ _ _ (by omega) (by omega), keep _ _ _ (by omega) (by omega)]
            exact u.mem y (by omega)
          have both : d = a 3 ∨ d = a 5 := by
            simpa only [i.same r4 3 (by decide), i.same r4 5 (by decide)] using which
          rcases both with e | e
          · rw [e] at low high; exact keys 3 (by decide) y low high
          · rw [e] at low high; exact keys 5 (by decide) y low high)
      rw [kept, owner4 _ (in' 6 (by decide)) (holds_apart holds poolSized (i.apart 6 1 (by decide) (by decide)))]
      exact holds.2.2.2.1.trans signer)
  refine next_acc <| next_acc <| next_acc ?_
  rw [i.same r5 4 (by decide), i.same r5 6 (by decide), i.same r5 8 (by decide), ← List.append_nil (ite (shares.amount = 0) _ _)]
  refine .part c2'.1 fun _ t6 e6 => .done fun _ t e => ?_
  refine ⟨⟨c1, signer⟩, ⟨isPool, isReq.same u1 n2 n1 own, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨m7, m8⟩, quoteTo, sharesTo, ?_⟩
  · rw [← u.byte n2.2 (by decide)]; exact eq_of_beq st
  · exact (u1.name (near (in' 9 (by decide)) top).1 (by decide)).symm.trans e9
  · exact (u1.name (near (in' 3 (by decide)) top).1 (by decide)).symm.trans (e3.trans (u1.name n1.2 (by decide)))
  · exact (u1.name (near (in' 4 (by decide)) top).1 (by decide)).symm.trans (e4.trans (u1.name n1.2 (by decide)))
  · exact closed_ok e (in' 2 (by decide)) (in' 0 (by decide)) (i.apart 2 0 (by decide) (by decide))

/-! ### ClaimFees -/

/-- The owner of the treasury's account, compiled into the program. -/
abbrev treasuryOwner : Pubkey := ⟨Policy.LP_TREASURY_OWNER_0, Policy.LP_TREASURY_OWNER_1, Policy.LP_TREASURY_OWNER_2, Policy.LP_TREASURY_OWNER_3⟩

instance (a q : UInt64) : Silent (requireTreasury a q) := by silent [requireTreasury]

theorem treasury_ok {dest quote : UInt64} {u : Unit} {s t : SvmState} (h : requireTreasury dest quote s = .ok u t) (room : 32 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account dest) (a2 : Account quote) :
    Uses 32 s t ∧ Holds s dest (readPubkey s (quote + 8)) treasuryOwner := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  steps [requireTreasury] at h
  obtain ⟨p, s0, al, r, t', c, rfl, rfl⟩ := h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  have n : (32 : UInt64).toNat = 32 := rfl
  have w : UInt64.toNat p + 32 < 2 ^ 64 := by omega
  have e8 : (p + 8).toNat = UInt64.toNat p + 8 := plus (by simp; omega)
  have e16 : (p + 16).toNat = UInt64.toNat p + 16 := plus (by simp; omega)
  have e24 : (p + 24).toNat = UInt64.toNat p + 24 := plus (by simp; omega)
  unfold treasuryOwner
  generalize Policy.LP_TREASURY_OWNER_0 = o0 at *
  generalize Policy.LP_TREASURY_OWNER_1 = o1 at *
  generalize Policy.LP_TREASURY_OWNER_2 = o2 at *
  generalize Policy.LP_TREASURY_OWNER_3 = o3 at *
  obtain ⟨rfl, k⟩ := usable_ok c
  replace k := k rfl
  have w1 := wrote64 s0 (p := p) (v := o0) (by omega)
  have w2 := wrote64 (s0.writeU64 p o0) (p := p + 8) (v := o1) (by omega)
  have w3 := wrote64 ((s0.writeU64 p o0).writeU64 (p + 8) o1) (p := p + 16) (v := o2) (by omega)
  have w4 := wrote64 (((s0.writeU64 p o0).writeU64 (p + 8) o1).writeU64 (p + 16) o2) (p := p + 24) (v := o3) (by omega)
  have u := (((us.wrote w1 (by omega)).wrote w2 (by omega)).wrote w3 (by omega)).wrote w4 (by omega)
  refine ⟨u, ?_⟩
  have key : readPubkey ((((s0.writeU64 p o0).writeU64 (p + 8) o1).writeU64 (p + 16) o2).writeU64 (p + 24) o3) p = ⟨o0, o1, o2, o3⟩ := by
    simp only [readPubkey, Pubkey.mk.injEq]
    refine ⟨?_, ?_, ?_, SvmState.readU64_writeU64_same ..⟩
    · rw [w4.r64 (by omega) (by omega), w3.r64 (by omega) (by omega), w2.r64 (by omega) (by omega)]; exact SvmState.readU64_writeU64_same ..
    · rw [w4.r64 (by omega) (by omega), w3.r64 (by omega) (by omega)]; exact SvmState.readU64_writeU64_same ..
    · rw [w4.r64 (by omega) (by omega)]; exact SvmState.readU64_writeU64_same ..
  rw [key, u.name (near a2 top).1 (by decide)] at k
  exact k.same u (near a1 top)

theorem claimable_le {held escrow : UInt64} : claimable held escrow ≤ held := by
  show (if held ≤ escrow then held else escrow) ≤ held
  split
  · exact UInt64.le_refl _
  · rename_i h; exact UInt64.le_of_lt (UInt64.not_le.mp h)

/-- What holds when `claimFees` succeeds; `due` is the amount it pays. -/
structure Claimed (s : SvmState) (program : UInt64) (a : UInt64 → UInt64) (due : UInt64) : Prop where
  bound : IsPool s (a 0) program
  /-- The Token program pays, out of the fee escrow of the pool, in the quote mint. -/
  source : readPubkey s (a 4 + 8) = tokenProgram ∧ readPubkey s (a 1 + 8) = readPubkey s (a 0 + 88 + Pool.feeEscrow) ∧ readPubkey s (a 2 + 8) = quoteMint
  /-- The money goes to an account of the treasury named in the program, whoever sends the instruction. -/
  dest : Holds s (a 3) quoteMint treasuryOwner
  /-- No more than the fees booked for the treasury and not yet paid. -/
  within : due ≤ s.readU64 (a 0 + 88 + Pool.treasuryHeld) ∧ due ≠ 0

/-- **ClaimFees.** It makes one call: a transfer out of the fee escrow to the treasury that the program names, of no more
    than the fees booked for the treasury and not yet paid. At the order the destination's token owner is the treasury's. -/
theorem claim_fees {arr program : UInt64} {s : SvmState} (i : Input s arr 5) (room : 2048 ≤ s.stackSp.toNat) :
    let a := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let due := claimable (s.readU64 (a 0 + 88 + Pool.treasuryHeld)) (s.readU64 (a 1 + 88 + tokenAmount))
    Runs [fun m i => Asks ⟨a 4, a 1, a 2, a 3, a 0, due⟩ m i ∧ ownerIn m (a 3) = treasuryOwner]
      (fun _ => Claimed s program a due) (claimFees arr program) s := by
  intro a due
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have in' (k : UInt64) (h : k.toNat < 5) : Account (a k) := i.acc k h
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  unfold claimFees
  refine next_acc <| next_acc <| next_acc <| next_acc <| next_acc <| next_writes <| next_writes <| next_writes <| .next fun _ t1 pl => ?_
  obtain ⟨rfl, u1, isPool⟩ := pool_ok pl (by omega)
  refine next_key fun e1 => next_quote fun e2 => next_token fun e4 => .next fun _ t2 tr => ?_
  have n0 := near (in' 0 (by decide)) top; have n1 := near (in' 1 (by decide)) top
  have n2 := near (in' 2 (by decide)) top; have n3 := near (in' 3 (by decide)) top; have n4 := near (in' 4 (by decide)) top
  obtain ⟨u2, held⟩ := treasury_ok tr (by have := u1.room; omega) (by have := u1.low; omega) (in' 3 (by decide)) (in' 2 (by decide))
  have u := u1.trans u2
  refine next_balance <| next_load64 ?_
  rw [u.word n1.2 (by decide), u.word n0.2 (by decide)]
  refine next_require fun nz => .next fun _ t3 l3 => next_load64 <| .next fun _ t4 l4 => ?_
  obtain ⟨-, l3⟩ := lower_ok l3
  obtain l4 := store64_ok.mp l4
  have r4 : Ran 216 s t4 := by rw [l4, l3]; exact ran_field (ran_field u.ran (in' 0 (by decide)) (by decide)) (in' 0 (by decide)) (by decide)
  refine .next fun args s0 al => .next fun _ s1 st1 => .next fun _ t5 st2 => ?_
  obtain rfl := store64_ok.mp st1
  obtain rfl := store64_ok.mp st2
  have q1 := r4.room; have q2 := r4.low
  obtain ⟨us, sp, e, m1, m2⟩ := prepared (mint := a 2) (amount := due) al (by omega)
  have mine : readPubkey s (a 3 + 88 + Tok.owner) = treasuryOwner := (held.same u1 n3).2.2.2.1
  have poolSizeIs : s.readU64 (a 0 + 80) ≠ tokenSize := by rw [isPool.2.1]; decide
  have apart := holds_apart (y := a 0) (held.same u1 n3) poolSizeIs (i.apart 3 0 (by decide) (by decide))
  have past : readPubkey t4 (a 3 + 88 + Tok.owner) = readPubkey s (a 3 + 88 + Tok.owner) := by
    have big0 := (in' 0 (by decide)).2
    have xe : extent = 10328 := rfl
    have e88 : (a 0 + 88).toNat = (a 0).toNat + 88 := plus (by simp; omega)
    have word (o : UInt64) (l : o.toNat ≤ 1024) : (a 0 + 88 + o).toNat + 8 ≤ (a 3).toNat + 120 ∨ (a 3).toNat + 152 ≤ (a 0 + 88 + o).toNat := by
      have e : (a 0 + 88 + o).toNat = (a 0).toNat + 88 + o.toNat := by rw [plus (by omega), e88]
      change (a 3).toNat + extent ≤ (a 0).toNat ∨ (a 0).toNat + extent ≤ (a 3).toNat at apart
      omega
    have fit (o : UInt64) (l : o.toNat ≤ 1024) : (a 0 + 88 + o).toNat + 8 < 2 ^ 64 := by
      have e : (a 0 + 88 + o).toNat = (a 0).toNat + 88 + o.toNat := by rw [plus (by omega), e88]
      omega
    have first := owner_past (s := t2) (w := t2.readU64 (a 0 + 88 + Pool.treasuryHeld) - due) (word Pool.treasuryHeld (by decide))
      (fit Pool.treasuryHeld (by decide)) (in' 3 (by decide))
    have second := owner_past (s := t3) (w := t3.readU64 (a 0 + 88 + Pool.treasuryPaid) + due) (word Pool.treasuryPaid (by decide))
      (fit Pool.treasuryPaid (by decide)) (in' 3 (by decide))
    rw [l4, second, l3, first]
    exact u.name (o := Tok.owner) n3.2 (by decide)
  have pay := transfer_as (token := a 4) (source := a 1) (dest := a 3) (pool := a 0) (args := args) (s := (s0.writeU64 (args + 0) (a 2)).writeU64 (args + 8) due)
    (c := fun m i => Asks ⟨a 4, a 1, a 2, a 3, a 0, due⟩ m i ∧ ownerIn m (a 3) = treasuryOwner)
    (by rw [sp]; omega) (by rw [sp]; omega) (by rw [sp]; omega) (in' 1 (by decide)) (by rw [m1]; exact in' 2 (by decide)) (in' 3 (by decide)) (in' 0 (by decide))
    fun m inv un ask => by
      rw [m1, m2] at ask
      refine ⟨ask, ?_⟩
      rw [ownerIn_of (s := t4) (fun x l => ?_) (in' 3 (by decide)), past, mine]
      exact (un x (by rw [sp]; omega)).trans (us.mem x (by omega))
  have q := (u1.name n2.1 (by decide)).symm.trans e2
  refine .part (l := []) pay fun _ _ _ => .done fun _ _ _ => ⟨isPool, ⟨(u1.name n4.1 (by decide)).symm.trans e4, ?_, q⟩, ?_, ?_, by simpa using nz⟩
  · exact (u1.name n1.1 (by decide)).symm.trans (e1.trans (u1.name n0.2 (by decide)))
  · have k := held.same u1 n3
    rw [e2] at k; exact k
  · exact claimable_le

end PerpUpG0003.LpHandlers
