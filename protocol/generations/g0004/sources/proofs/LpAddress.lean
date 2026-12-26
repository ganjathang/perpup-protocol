/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The address of the record of a settled epoch. A settlement (`checkEpochEnd`) and a collection (`settledEpoch`) both search
  the canonical program address of the mark of a record, the pool's key and the epoch number, and refuse another account. The
  search is a function, so a pool and an epoch have at most one such address, whichever instruction looks for it.
-/
import PerpUpG0004.LpCohortSettled

set_option autoImplicit false

namespace PerpUpG0004.LpAddress

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpSteps
open PerpUpG0004.LpCollected (role)

/-- `key` is the canonical address, under the program `program`, of the mark of an epoch record, the key of the pool and the
    number of the epoch: the first address that the search finds. -/
def Place (program pool : Pubkey) (epoch : UInt64) (key : Pubkey) : Prop :=
  ∃ bump, tryFindPda (u32ToLeBytes epochEndTag ++ (pubkeyToBytes pool ++ u64ToLeBytes epoch)) (pubkeyToBytes program) =
    some (pubkeyToBytes key, bump)

/-- **A pool and an epoch have at most one such address.** That the search finds one is not said. -/
theorem Place.one {program pool j k : Pubkey} {epoch : UInt64} (a : Place program pool epoch j)
    (b : Place program pool epoch k) : j = k := by
  obtain ⟨x, a⟩ := a
  obtain ⟨y, b⟩ := b
  rw [a] at b
  simp only [Option.some.injEq, Prod.mk.injEq] at b
  exact pubkeyToBytes_injective b.1

theorem key_bytes (s : SvmState) (p : UInt64) : s.readBytes p 32 = pubkeyToBytes (readPubkey s p) :=
  (SvmState.readBytes_eq_memReadBytes ..).trans (memReadBytes_32_eq_pubkeyToBytes s p)

/-- A search that reports success has found the canonical address of the decoded seeds, and written it. -/
theorem search_found {v n g a b : UInt64} {s t : SvmState} (h : sysTryFindProgramAddress v n g a b s = .ok 0 t) :
    ∃ seeds address bump, decodeSignerSeedGroup s.mem v n.toNat = some seeds ∧
      tryFindPda seeds (s.readBytes g 32) = some (address, bump) ∧
      t = (s.writeU8 b bump).writeBytes a address := by
  unfold sysTryFindProgramAddress at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i seeds decoded
  split at h
  · simp only [SvmStep.ok.injEq] at h; exact absurd h.1 (by decide)
  unfold tryFindPdaDecoded at h
  dsimp only at h
  cases f : tryFindPda seeds (s.readBytes g 32) with
  | none => rw [f] at h; simp only [applyPdaResult, SvmStep.ok.injEq] at h; exact absurd h.1 (by decide)
  | some r =>
    rw [f] at h
    obtain ⟨d, y⟩ := r
    unfold applyPdaResult at h
    dsimp only at h
    split at h
    · cases h
    simp only [SvmStep.ok.injEq, true_and] at h
    exact ⟨seeds, d, y, decoded, f, h.symm⟩

/-- The block of seeds as `epochEndSeeds` leaves it: tag, pool key and epoch number, and the three entries that name them. -/
def seedBlock (u : SvmState) (m pool epoch : UInt64) : SvmState :=
  (((((((((u.writeU64 (m + 208) epoch).writeU32 m epochEndTag).writeU8 (m + 4) 0).writeU64 (m + 32) m).writeU64 (m + 40) 4).writeU64
      (m + 48) pool).writeU64 (m + 56) 32).writeU64 (m + 64) (m + 208)).writeU64 (m + 72) 8)

/-- What the block holds. Only the block is written. -/
theorem epoch_seeds (u : SvmState) (m pool epoch : UInt64) (w : m.toNat + 232 < 2 ^ 64) :
    let v := seedBlock u m pool epoch
    Wrote m.toNat 232 u v ∧ v.readU64 (m + 32) = m ∧ v.readU64 (m + 40) = 4 ∧
      v.readU64 (m + 48) = pool ∧ v.readU64 (m + 56) = 32 ∧
      v.readU64 (m + 64) = m + 208 ∧ v.readU64 (m + 72) = 8 ∧ v.readU32 m = epochEndTag ∧ v.readU64 (m + 208) = epoch := by
  intro v
  have at' (o : UInt64) (l : o.toNat ≤ 232) : (m + o).toNat = m.toNat + o.toNat := plus (by omega)
  have o4 : (m + 4).toNat = m.toNat + 4 := at' 4 (by decide)
  have o32 : (m + 32).toNat = m.toNat + 32 := at' 32 (by decide)
  have o40 : (m + 40).toNat = m.toNat + 40 := at' 40 (by decide)
  have o48 : (m + 48).toNat = m.toNat + 48 := at' 48 (by decide)
  have o56 : (m + 56).toNat = m.toNat + 56 := at' 56 (by decide)
  have o64 : (m + 64).toNat = m.toNat + 64 := at' 64 (by decide)
  have o72 : (m + 72).toNat = m.toNat + 72 := at' 72 (by decide)
  have o208 : (m + 208).toNat = m.toNat + 208 := at' 208 (by decide)
  obtain ⟨v1, h1⟩ : ∃ x, x = u.writeU64 (m + 208) epoch := ⟨_, rfl⟩
  have w1 : Wrote (m + 208).toNat 8 u v1 := by rw [h1]; exact wrote64 u (by omega)
  obtain ⟨v2, h2⟩ : ∃ x, x = v1.writeU32 m epochEndTag := ⟨_, rfl⟩
  have w2 : Wrote m.toNat 4 v1 v2 := by rw [h2]; exact wrote32 v1 (by omega)
  obtain ⟨v3, h3⟩ : ∃ x, x = v2.writeU8 (m + 4) 0 := ⟨_, rfl⟩
  have w3 : Wrote (m + 4).toNat 1 v2 v3 := by rw [h3]; exact wrote8 v2
  obtain ⟨v4, h4⟩ : ∃ x, x = v3.writeU64 (m + 32) m := ⟨_, rfl⟩
  have w4 : Wrote (m + 32).toNat 8 v3 v4 := by rw [h4]; exact wrote64 v3 (by omega)
  obtain ⟨v5, h5⟩ : ∃ x, x = v4.writeU64 (m + 40) 4 := ⟨_, rfl⟩
  have w5 : Wrote (m + 40).toNat 8 v4 v5 := by rw [h5]; exact wrote64 v4 (by omega)
  obtain ⟨v6, h6⟩ : ∃ x, x = v5.writeU64 (m + 48) pool := ⟨_, rfl⟩
  have w6 : Wrote (m + 48).toNat 8 v5 v6 := by rw [h6]; exact wrote64 v5 (by omega)
  obtain ⟨v7, h7⟩ : ∃ x, x = v6.writeU64 (m + 56) 32 := ⟨_, rfl⟩
  have w7 : Wrote (m + 56).toNat 8 v6 v7 := by rw [h7]; exact wrote64 v6 (by omega)
  obtain ⟨v8, h8⟩ : ∃ x, x = v7.writeU64 (m + 64) (m + 208) := ⟨_, rfl⟩
  have w8 : Wrote (m + 64).toNat 8 v7 v8 := by rw [h8]; exact wrote64 v7 (by omega)
  obtain ⟨v9, h9⟩ : ∃ x, x = v8.writeU64 (m + 72) 8 := ⟨_, rfl⟩
  have w9 : Wrote (m + 72).toNat 8 v8 v9 := by rw [h9]; exact wrote64 v8 (by omega)
  have value : v = v9 := by simp only [v, seedBlock, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  rw [value]
  have inside {a k : Nat} {x y : SvmState} (w : Wrote a k x y) (lo : m.toNat ≤ a) (hi : a + k ≤ m.toNat + 232) :
      Wrote m.toNat 232 x y :=
    w.wide lo hi
  have keep {a k : Nat} {x y : SvmState} (w : Wrote a k x y) (o : UInt64) (ho : (m + o).toNat = m.toNat + o.toNat)
      (ok : o.toNat ≤ 224)
      (away : m.toNat + o.toNat + 8 ≤ a ∨ a + k ≤ m.toNat + o.toNat) : y.readU64 (m + o) = x.readU64 (m + o) :=
    w.r64 (by omega) (by omega)
  have p1 : v9.readU64 (m + 32) = m := by
    rw [keep w9 32 o32 (by decide) (by simp <;> omega)]
    rw [keep w8 32 o32 (by decide) (by simp <;> omega)]
    rw [keep w7 32 o32 (by decide) (by simp <;> omega)]
    rw [keep w6 32 o32 (by decide) (by simp <;> omega)]
    rw [keep w5 32 o32 (by decide) (by simp <;> omega)]
    rw [h4]; exact SvmState.readU64_writeU64_same ..
  have l1 : v9.readU64 (m + 40) = 4 := by
    rw [keep w9 40 o40 (by decide) (by simp <;> omega)]
    rw [keep w8 40 o40 (by decide) (by simp <;> omega)]
    rw [keep w7 40 o40 (by decide) (by simp <;> omega)]
    rw [keep w6 40 o40 (by decide) (by simp <;> omega)]
    rw [h5]; exact SvmState.readU64_writeU64_same ..
  have p2 : v9.readU64 (m + 48) = pool := by
    rw [keep w9 48 o48 (by decide) (by simp <;> omega)]
    rw [keep w8 48 o48 (by decide) (by simp <;> omega)]
    rw [keep w7 48 o48 (by decide) (by simp <;> omega)]
    rw [h6]; exact SvmState.readU64_writeU64_same ..
  have l2 : v9.readU64 (m + 56) = 32 := by
    rw [keep w9 56 o56 (by decide) (by simp <;> omega)]
    rw [keep w8 56 o56 (by decide) (by simp <;> omega)]
    rw [h7]; exact SvmState.readU64_writeU64_same ..
  have p3 : v9.readU64 (m + 64) = m + 208 := by
    rw [keep w9 64 o64 (by decide) (by simp <;> omega)]
    rw [h8]; exact SvmState.readU64_writeU64_same ..
  have l3 : v9.readU64 (m + 72) = 8 := by
    rw [h9]; exact SvmState.readU64_writeU64_same ..
  have q : v9.readU64 (m + 208) = epoch := by
    rw [keep w9 208 o208 (by decide) (by simp <;> omega)]
    rw [keep w8 208 o208 (by decide) (by simp <;> omega)]
    rw [keep w7 208 o208 (by decide) (by simp <;> omega)]
    rw [keep w6 208 o208 (by decide) (by simp <;> omega)]
    rw [keep w5 208 o208 (by decide) (by simp <;> omega)]
    rw [keep w4 208 o208 (by decide) (by simp <;> omega)]
    rw [keep w3 208 o208 (by decide) (by simp <;> omega)]
    exact (keep w2 208 o208 (by decide) (by simp <;> omega)).trans (by
      have r := SvmState.readU64_writeU64_same u (m + 208) epoch; rw [← h1] at r; exact r)
  have tag : v9.readU32 m = epochEndTag := by
    have first : v9.readU32 m = v2.readU32 m := read32_same (by omega) fun x a b => by
      rw [w9.mem _ (.inl (by omega)), w8.mem _ (.inl (by omega)), w7.mem _ (.inl (by omega)), w6.mem _ (.inl (by omega)),
        w5.mem _ (.inl (by omega)), w4.mem _ (.inl (by omega)), w3.mem _ (.inl (by omega))]
    rw [first, h2]; exact readU32_writeU32_same ..
  refine ⟨?_, p1, l1, p2, l2, p3, l3, tag, q⟩
  exact (inside w1 (by omega) (by omega)).also ((inside w2 (by omega) (by omega)).also ((inside w3 (by omega) (by omega)).also
    ((inside w4 (by omega) (by omega)).also ((inside w5 (by omega) (by omega)).also ((inside w6 (by omega) (by omega)).also
    ((inside w7 (by omega) (by omega)).also ((inside w8 (by omega) (by omega)).also (inside w9 (by omega) (by omega)))))))))

/-- A search over the block that succeeds, for the account whose key is at `target`, makes that key the address. -/
theorem searched {m pool program target epoch : UInt64} {u w : SvmState}
    (search : sysTryFindProgramAddress (m + 32) 3 program (m + 176) (m + 224) (seedBlock u m pool epoch) = .ok 0 w)
    (address : readPubkey w target = readPubkey w (m + 176)) (wide : m.toNat + 232 < 2 ^ 64)
    (np : m.toNat + 232 ≤ pool.toNat ∧ pool.toNat + 32 ≤ 2 ^ 64)
    (ng : m.toNat + 232 ≤ program.toNat ∧ program.toNat + 32 ≤ 2 ^ 64)
    (nt : m.toNat + 232 ≤ target.toNat ∧ target.toNat + 32 ≤ 2 ^ 64) :
    Place (readPubkey u program) (readPubkey u pool) epoch (readPubkey u target) := by
  obtain ⟨written, p1, l1, p2, l2, p3, l3, tag, epoch_word⟩ := epoch_seeds u m pool epoch wide
  generalize seedBlock u m pool epoch = v9 at search written p1 l1 p2 l2 p3 l3 tag epoch_word
  have off (k o : UInt64) (j : UInt64) (q : k + o = j) : m + k + o = m + j := by rw [UInt64.add_assoc, q]
  have found := find_wrote (p := m) (o := 176) (b := 224) (m := 232) search (by decide) (by omega)
  obtain ⟨seeds, found_at, bump, dec, pda, result⟩ := search_found search
  have decoded : seeds = v9.readBytes m 4 ++ (v9.readBytes pool 32 ++ v9.readBytes (m + 208) 8) := by
    have e1 : m + 32 + 8 = m + 40 := off 32 8 40 rfl
    have e2 : m + 32 + 16 = m + 48 := off 32 16 48 rfl
    have e3 : m + 48 + 8 = m + 56 := off 48 8 56 rfl
    have e4 : m + 48 + 16 = m + 64 := off 48 16 64 rfl
    have e5 : m + 64 + 8 = m + 72 := off 64 8 72 rfl
    have word (x : UInt64) : memReadU64 v9.mem x = v9.readU64 x := rfl
    have bytes (x : UInt64) (k : Nat) : memReadBytes v9.mem x k = v9.readBytes x k := (SvmState.readBytes_eq_memReadBytes ..).symm
    have n4 : (4 : UInt64).toNat = 4 := rfl
    have n32 : (32 : UInt64).toNat = 32 := rfl
    have n8 : (8 : UInt64).toNat = 8 := rfl
    have l4 : ¬ (4 : UInt64) > MAX_PDA_SEED_LEN := by decide
    have l32 : ¬ (32 : UInt64) > MAX_PDA_SEED_LEN := by decide
    have l8 : ¬ (8 : UInt64) > MAX_PDA_SEED_LEN := by decide
    rw [show (3 : UInt64).toNat = 3 from rfl] at dec
    simp only [decodeSignerSeedGroup, word, bytes, e1, e2, e3, e4, e5, p1, l1, p2, l2, p3, l3,
      l4, l32, l8, n4, n32, n8, decide_false, Bool.false_or] at dec
    split at dec
    · cases dec
    split at dec
    · cases dec
    rename_i r1
    split at r1
    · cases r1
    split at r1
    · cases r1
    rename_i r2
    split at r2
    · cases r2
    simp only [Option.some.injEq, List.append_nil] at r1 r2 dec
    subst r2 r1 dec
    rfl
  have far {x : UInt64} (n : m.toNat + 232 ≤ x.toNat ∧ x.toNat + 32 ≤ 2 ^ 64) : readPubkey v9 x = readPubkey u x :=
    key_same n.2 fun b l _ => written.mem b (.inr (by omega))
  have tagged : v9.readBytes m 4 = u32ToLeBytes epochEndTag :=
    (SvmState.readBytes_eq_memReadBytes ..).trans ((memReadBytes_4_eq_u32ToLeBytes ..).trans (congrArg u32ToLeBytes tag))
  have numbered : v9.readBytes (m + 208) 8 = u64ToLeBytes epoch :=
    (SvmState.readBytes_eq_memReadBytes ..).trans ((memReadBytes_8_eq_u64ToLeBytes ..).trans (congrArg u64ToLeBytes epoch_word))
  have own : pubkeyToBytes (readPubkey u target) = found_at := by
    have len : found_at.length = 32 := (tryFindPda_some_spec _ _ pda).2.2.2.1
    have o176 : (m + 176).toNat = m.toNat + 176 := plus (by simp; omega)
    have written_at : w.readBytes (m + 176) 32 = found_at := by
      rw [result, ← len]
      exact SvmState.readBytes_writeBytes_same _ _ _ (by omega)
    rw [← written_at, key_bytes, ← address, ← far nt]
    exact congrArg pubkeyToBytes (key_same nt.2 fun b l _ => found.mem b (.inr (by omega))).symm
  refine ⟨bump, ?_⟩
  rw [decoded, tagged, key_bytes, key_bytes, numbered, far np, far ng, ← own] at pda
  exact pda

/-- **The record that a collection accepts stands at the address of its epoch.** -/
theorem end_place {e pool program epoch d : UInt64} {s t : SvmState} (h : settledEpoch e pool program epoch s = .ok d t)
    (room : 232 ≤ s.stackSp.toNat) (ne : Near s e) (np : Near s pool) (ng : Near s program) :
    Place (readPubkey s program) (readPubkey s (pool + 8)) epoch (readPubkey s (e + 8)) := by
  steps [settledEpoch, epochEndSeeds, canonicalBump, seedStart, part, AccountView.keyPtr] at h
  obtain ⟨m, u, al, _, _, ⟨rc, w, search, zero, address, -, rfl⟩, -, -, held, -, rfl⟩ := h
  obtain ⟨z, -, us⟩ := alloc_ok al (by decide) room
  have n : recordBlock.toNat = 232 := rfl
  have off (k o : UInt64) (j : UInt64) (q : k + o = j) : m + k + o = m + j := by rw [UInt64.add_assoc, q]
  rw [off 32 (16 * 0) 32 rfl, off 32 (16 * 0 + 8) 40 rfl, off 32 (16 * 1) 48 rfl, off 32 (16 * 1 + 8) 56 rfl,
    off 32 (16 * 2) 64 rfl, off 32 (16 * 2 + 8) 72 rfl, show ABI.accKeyOffset = 8 from rfl] at search
  have rc0 : rc = 0 := eq_of_beq zero
  subst rc0
  have e1 := ne.1; have e2 := ne.2; have q1 := np.1; have q2 := np.2; have g1 := ng.1; have g2 := ng.2
  have pk : (pool + 8).toNat = pool.toNat + 8 := plus (by simp; omega)
  have ek : (e + 8).toNat = e.toNat + 8 := plus (by simp; omega)
  have r := searched (target := e + 8) search (of_decide_eq_true address) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩
  rwa [us.key (p := program) (by omega) (by omega), us.key (p := pool + 8) (by omega) (by omega),
    us.key (p := e + 8) (by omega) (by omega)] at r

/-- **A settlement writes its record at the address of the epoch** that the pool holds. -/
theorem settlement_place {arr p program : UInt64} {bump : UInt8} {s t : SvmState} {n : Nat}
    (h : checkEpochEnd arr p program s = .ok bump t)
    (i : Input s arr n) (big : 15 < n) (room : 232 ≤ s.stackSp.toNat) (np : Near s p) (ng : Near s program) :
    Place (readPubkey s program) (readPubkey s (s.readU64 (arr + 8 * 1) + 8)) (s.readU64 (p + Pool.lockEpoch))
      (readPubkey s (s.readU64 (arr + 8 * 15) + 8)) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have high_ := i.high; have low_ := i.low
  have c1 : (1 : UInt64).toNat < n := by change 1 < n; omega
  have c15 : (15 : UInt64).toNat < n := big
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have n1 := (near (i.acc 1 c1) top).1
  have n15 := (near (i.acc 15 c15) top).1
  steps [checkEpochEnd, acc_ok, keyAt, epochEndSeeds, canonicalBump, seedStart, part, AccountView.keyPtr] at h
  obtain ⟨m, u, al, _, _, ⟨rc, w, search, zero, address, -, _⟩, -⟩ := h
  obtain ⟨z, -, us⟩ := alloc_ok al (by decide) room
  rw [i.same us.ran 1 c1, us.word np (by decide)] at search
  rw [i.same us.ran 15 c15] at address
  generalize s.readU64 (arr + 8 * 1) = pool at search n1 ⊢
  generalize s.readU64 (arr + 8 * 15) = e at address n15 ⊢
  have n : recordBlock.toNat = 232 := rfl
  have off (k o : UInt64) (j : UInt64) (q : k + o = j) : m + k + o = m + j := by rw [UInt64.add_assoc, q]
  rw [off 32 (16 * 0) 32 rfl, off 32 (16 * 0 + 8) 40 rfl, off 32 (16 * 1) 48 rfl, off 32 (16 * 1 + 8) 56 rfl,
    off 32 (16 * 2) 64 rfl, off 32 (16 * 2 + 8) 72 rfl, show ABI.accKeyOffset = 8 from rfl] at search
  have rc0 : rc = 0 := eq_of_beq zero
  subst rc0
  have e1 := n15.1; have e2 := n15.2; have q1 := n1.1; have q2 := n1.2; have g1 := ng.1; have g2 := ng.2
  have pk : (pool + 8).toNat = pool.toNat + 8 := plus (by simp; omega)
  have ek : (e + 8).toNat = e.toNat + 8 := plus (by simp; omega)
  have r := searched (target := e + 8) search (of_decide_eq_true address) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩
  rwa [us.key (p := program) (by omega) (by omega), us.key (p := pool + 8) (by omega) (by omega),
    us.key (p := e + 8) (by omega) (by omega)] at r

/-- **An accepted collection reads the record of its lot's epoch**: account 3 stands at the address of that epoch. -/
theorem collect_place {arr program : UInt64} {s t : SvmState} {u : Unit} (i : Input s arr 8) (own : Near s program)
    (room : 2048 ≤ s.stackSp.toNat) (run : collectLocked arr program s = .ok u t) :
    Place (readPubkey s program) (readPubkey s (role s arr 1 + 8)) (s.readU64 (role s arr 2 + 88 + Lot.epoch))
      (readPubkey s (role s arr 3 + 8)) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have nr (j : UInt64) (l : j.toNat < 8) := near (s := s) (i.acc j l) top
  steps [collectLocked, acc_ok, signed_ok, key_ok, token_ok] at run
  obtain ⟨-, _, _, w1, _, _, w2, _, _, w3, _, _, w4, _, _, w5, _, a, pl, -, _, b, qm, -, _, c, lt, -, _, d, us,
    -, _, e, en, -⟩ := run
  obtain rfl := (writes_ok w1).symm; obtain rfl := (writes_ok w2).symm; obtain rfl := (writes_ok w3).symm
  obtain rfl := (writes_ok w4).symm
  obtain rfl := (writes_ok w5).symm
  obtain ⟨rfl, u1, -⟩ := pool_ok pl (by omega)
  obtain rfl := (quote_ok.mp qm).2
  obtain ⟨rfl, u2, -⟩ := lot_ok lt (by have := u1.room; omega)
  obtain ⟨rfl, -⟩ := usable_ok us
  have u12 := u1.trans u2
  have q := u12.room; have q' := u12.low
  have low {x : UInt64} (n : Near s x) : Near _ x := ⟨Nat.le_trans q' n.1, n.2⟩
  have r := end_place en (by omega) (by rw [i.same u12.ran 3 (by decide)]; exact low (nr 3 (by decide)).1)
    (low (nr 1 (by decide)).1) (low own)
  have pr := u12.name (o := 0) own (by decide)
  rw [UInt64.add_zero] at pr
  rwa [i.same u12.ran 3 (by decide), pr, u12.name (nr 1 (by decide)).1 (by decide), u12.name (nr 3 (by decide)).1 (by decide),
    u12.word (nr 2 (by decide)).2 (by decide)] at r

/-- **An accepted settlement writes at the address of the epoch that it settles**: account 15 stands there. -/
theorem settled_place {arr data program : UInt64} {s t : SvmState} {room : UInt64 → Nat}
    (h : LpCohortSettled.Accepted room s t arr data program) :
    Place (readPubkey s program) (readPubkey s (role s arr 1 + 8)) (s.readU64 (role s arr 1 + 88 + Pool.lockEpoch))
      (readPubkey s (role s arr 15 + 8)) := by
  have i := h.input
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high; have h3 := h.stack
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have nr (j : UInt64) (l : j.toNat < 17) := near (s := s) (i.acc j l) top
  obtain ⟨g, -, -, ⟨v, z, tr⟩, -⟩ := h.outcome
  obtain ⟨x, st⟩ := tr.reached
  unfold LpCohortSettled.started at st
  obtain ⟨p, e, a, st⟩ := bind_ok.mp st
  obtain ⟨b, f, c, -⟩ := bind_ok.mp st
  obtain ⟨rfl, us, -⟩ := LpCohortCalls.settler_ok a i (by omega)
  have q := us.room
  have r := settlement_place c (i.keep us.ran) (by decide) (by omega) ⟨Nat.le_trans us.low (nr 1 (by decide)).2.1,
    (nr 1 (by decide)).2.2⟩ ⟨Nat.le_trans us.low h.own.1, h.own.2⟩
  have r1 : e.readU64 (arr + 8 * 1) = role s arr 1 := i.same us.ran 1 (by decide)
  have r15 : e.readU64 (arr + 8 * 15) = role s arr 15 := i.same us.ran 15 (by decide)
  have pr := us.name (o := 0) h.own (by decide)
  rw [UInt64.add_zero] at pr
  rwa [r1, r15, pr, us.name (nr 1 (by decide)).1 (by decide), us.name (nr 15 (by decide)).1 (by decide),
    us.word (nr 1 (by decide)).2 (by decide)] at r

end PerpUpG0004.LpAddress
