/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Whom a reserved market serves, and how often. Both answers rest on addresses. `ReserveMarket` derives the pool from the address
  and the epoch of a curve and the market from that pool and a number, and accepts no other account. `Graduate` checks the
  accounts it is given against the same two derivations. So one market belongs to one curve account and one number
  (`serves_own_curve`). `Graduate` also refuses a pool that is there, and a pool stays: a pool starts once (`pool_starts_once`), and
  with it each market of it (`market_starts_once`).

  The Wrapper makes all these checks. Two things are not in its hands. An address is a digest, so that two different lists of seeds
  have no common address is an assumption (`Apart`), stated for the lists of the two runs only. And that an offer and an epoch
  have one curve account is the Curve's check of its own address, not a statement of this file.
-/
import PerpUpG0004.AddressSearch
import PerpUpG0004.LpHistory

set_option autoImplicit false

namespace PerpUpG0004.MarketUse

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.EntryProofs
open PerpUpG0004.AddressSearch (key_bytes search_found)
open PerpUpG0004.LpStored
open PerpUpG0004.LpAccounts (role nameOf)
open PerpUpG0004.CallFrame (stored64)
open PerpUpG0004.GraduationMoney (Blocks Accounts slot graduation_run)

/-! ### Addresses -/

/-- The seeds of an address: a tag, a key, and the bytes `tail`. -/
def seeds (tag : UInt32) (key : Pubkey) (tail : List UInt8) : List UInt8 := u32ToLeBytes tag ++ (pubkeyToBytes key ++ tail)

/-- `key` is the digest of the seeds, some bump and the program. Whether the bump is the canonical one is not said. -/
def At (program : Pubkey) (seeds : List UInt8) (key : Pubkey) : Prop :=
  ∃ bump : UInt8, pubkeyToBytes key = Sha256.hash (seeds ++ [bump] ++ pubkeyToBytes program ++ pdaMarkerBytes)

/-! ### The seed block of `Graduate` -/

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

/-- The block with a tag, a bump, a key and `len` bytes at `num`, as the program lays it. -/
def named (w : SvmState) (a : UInt64) (tag : UInt32) (bump : UInt8) (key num len : UInt64) : SvmState :=
  (((((((w.writeU32 a tag).writeU8 (a + 4) bump).writeU64 (a + 32) a).writeU64 (a + 40) 4).writeU64 (a + 48) key).writeU64
    (a + 56) 32).writeU64 (a + 64) num).writeU64 (a + 72) len

/-- The same with the rest of what is hashed: the bump, the program and the runtime's word for such addresses. -/
def closed (y : SvmState) (a program : UInt64) : SvmState :=
  (((((((((y.writeU64 (a + 8) 0x446d6172676f7250).writeU64 (a + 16) 0x6441646576697265).writeU32 (a + 24) 0x73657264).writeU8
    (a + 28) 0x73).writeU64 (a + 80) (a + 4)).writeU64 (a + 88) 1).writeU64 (a + 96) program).writeU64 (a + 104) 32).writeU64
    (a + 112) (a + 8)).writeU64 (a + 120) 21

theorem named_wrote (w : SvmState) (a : UInt64) (tag : UInt32) (bump : UInt8) (key num len : UInt64)
    (fit : a.toNat + 184 < 2 ^ 64) : Wrote a.toNat 184 w (named w a tag bump key num len) := by
  have first : Wrote a.toNat 184 w (w.writeU32 a tag) := (wrote32 w (p := a) (v := tag) (by omega)).wide (by omega) (by omega)
  exact (((((((first.also (in8 (o := 4) (by decide) fit)).also (in64 (o := 32) (by decide) fit)).also
    (in64 (o := 40) (by decide) fit)).also (in64 (o := 48) (by decide) fit)).also (in64 (o := 56) (by decide) fit)).also
    (in64 (o := 64) (by decide) fit)).also (in64 (o := 72) (by decide) fit))

theorem closed_wrote (y : SvmState) (a program : UInt64) (fit : a.toNat + 184 < 2 ^ 64) :
    Wrote a.toNat 184 y (closed y a program) :=
  (((((((((in64 (o := 8) (by decide) fit).also (in64 (o := 16) (by decide) fit)).also (in32 (o := 24) (by decide) fit)).also
    (in8 (o := 28) (by decide) fit)).also (in64 (o := 80) (by decide) fit)).also (in64 (o := 88) (by decide) fit)).also
    (in64 (o := 96) (by decide) fit)).also (in64 (o := 104) (by decide) fit)).also (in64 (o := 112) (by decide) fit)).also
    (in64 (o := 120) (by decide) fit)

theorem marker_bytes (s : SvmState) (a : UInt64) :
    ((((s.writeU64 (a + 8) 0x446d6172676f7250).writeU64 (a + 16) 0x6441646576697265).writeU32 (a + 24) 0x73657264).writeU8
        (a + 28) 0x73).readBytes (a + 8) 21 = pdaMarkerBytes := by
  simp only [SvmState.readBytes, SvmState.readU8, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
    UInt64.add_assoc, UInt64.reduceAdd]
  simp [UInt64.add_right_inj, pdaMarkerBytes]

/-- Bytes that a write leaves alone. -/
theorem far_bytes {p n k : Nat} {x : UInt64} {s t : SvmState} (w : Wrote p n s t) (l : x.toNat + k ≤ 2 ^ 64)
    (out : x.toNat + k ≤ p ∨ p + n ≤ x.toNat) : t.readBytes x k = s.readBytes x k :=
  SvmState.readBytes_eq_of_mem_eq t s x k l fun y l1 l2 => w.mem y (by omega)

/-- What the ten slices of the block name together. -/
theorem message {w : SvmState} {a key num len program : UInt64} {tag : UInt32} {bump : UInt8} (fit : a.toNat + 184 < 2 ^ 64)
    (nk : a.toNat + 184 ≤ key.toNat ∧ key.toNat + 32 ≤ 2 ^ 64) (nn : a.toNat + 184 ≤ num.toNat ∧ num.toNat + len.toNat ≤ 2 ^ 64)
    (ng : a.toNat + 184 ≤ program.toNat ∧ program.toNat + 32 ≤ 2 ^ 64) :
    (closed (named w a tag bump key num len) a program).readSliceVec (a + 32) 6 =
      seeds tag (readPubkey w key) (w.readBytes num len.toNat) ++ [bump] ++ pubkeyToBytes (readPubkey w program) ++
        pdaMarkerBytes := by
  have at_ (o : UInt64) (l : o.toNat ≤ 184) : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  have o4 : (a + 4).toNat = a.toNat + 4 := at_ 4 (by decide)
  have o8 : (a + 8).toNat = a.toNat + 8 := at_ 8 (by decide)
  have words : let z := closed (named w a tag bump key num len) a program
      z.readU64 (a + 32) = a ∧ z.readU64 (a + 40) = 4 ∧ z.readU64 (a + 48) = key ∧ z.readU64 (a + 56) = 32 ∧
      z.readU64 (a + 64) = num ∧ z.readU64 (a + 72) = len ∧ z.readU64 (a + 80) = a + 4 ∧ z.readU64 (a + 88) = 1 ∧
      z.readU64 (a + 96) = program ∧ z.readU64 (a + 104) = 32 ∧ z.readU64 (a + 112) = a + 8 ∧ z.readU64 (a + 120) = 21 := by
    intro z
    dsimp only [z, closed, named]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := first | decide | exact fit) only [past64, past32, past8, SvmState.readU64_writeU64_same]
  have both := (named_wrote w a tag bump key num len fit).also (closed_wrote (named w a tag bump key num len) a program fit)
  have high {x v : UInt64} {y : SvmState} (l : 32 ≤ x.toNat) (l' : x.toNat + 8 ≤ 184) :
      Wrote (a.toNat + 32) 152 y (y.writeU64 (a + x) v) := by
    have := at_ x (by omega)
    exact (wrote64 y (p := a + x) (v := v) (by omega)).wide (by omega) (by omega)
  -- the bump and the runtime's word lie below the slices
  have upper (y : SvmState) : Wrote (a.toNat + 32) 152 ((((y.writeU64 (a + 8) 0x446d6172676f7250).writeU64 (a + 16)
      0x6441646576697265).writeU32 (a + 24) 0x73657264).writeU8 (a + 28) 0x73) (closed y a program) :=
    ((((high (x := 80) (by decide) (by decide)).also (high (x := 88) (by decide) (by decide))).also
      (high (x := 96) (by decide) (by decide))).also (high (x := 104) (by decide) (by decide))).also
      (high (x := 112) (by decide) (by decide)) |>.also (high (x := 120) (by decide) (by decide))
  have mid (y : SvmState) : Wrote (a.toNat + 8) 24 y ((((y.writeU64 (a + 8) 0x446d6172676f7250).writeU64 (a + 16)
      0x6441646576697265).writeU32 (a + 24) 0x73657264).writeU8 (a + 28) 0x73) := by
    have o16 : (a + 16).toNat = a.toNat + 16 := at_ 16 (by decide)
    have o24 : (a + 24).toNat = a.toNat + 24 := at_ 24 (by decide)
    have o28 : (a + 28).toNat = a.toNat + 28 := at_ 28 (by decide)
    exact ((((wrote64 _ (by omega)).wide (by omega) (by omega)).also ((wrote64 _ (by omega)).wide (by omega) (by omega))).also
      ((wrote32 _ (by omega)).wide (by omega) (by omega))).also ((wrote8 _).wide (by omega) (by omega))
  have six : Wrote (a.toNat + 32) 152 ((w.writeU32 a tag).writeU8 (a + 4) bump) (named w a tag bump key num len) :=
    ((((high (x := 32) (by decide) (by decide)).also (high (x := 40) (by decide) (by decide))).also
      (high (x := 48) (by decide) (by decide))).also (high (x := 56) (by decide) (by decide))).also
      (high (x := 64) (by decide) (by decide)) |>.also (high (x := 72) (by decide) (by decide))
  have t : (closed (named w a tag bump key num len) a program).readBytes a 4 = u32ToLeBytes tag := by
    rw [far_bytes (upper _) (by omega) (by omega), far_bytes (mid _) (by omega) (by omega), far_bytes six (by omega) (by omega),
      far_bytes (wrote8 (w.writeU32 a tag) (p := a + 4) (v := bump)) (by omega) (by omega), SvmState.readBytes_eq_memReadBytes,
      memReadBytes_4_eq_u32ToLeBytes]
    exact congrArg u32ToLeBytes (readU32_writeU32_same w a tag)
  have b : (closed (named w a tag bump key num len) a program).readBytes (a + 4) 1 = [bump] := by
    rw [far_bytes (upper _) (by omega) (by omega), far_bytes (mid _) (by omega) (by omega), far_bytes six (by omega) (by omega)]
    simp [SvmState.readBytes, SvmState.readU8, SvmState.writeU8]
  have m : (closed (named w a tag bump key num len) a program).readBytes (a + 8) 21 = pdaMarkerBytes := by
    rw [far_bytes (upper _) (by omega) (by omega)]
    exact marker_bytes _ a
  have k1 := far_bytes both (x := key) (k := 32) nk.2 (.inr nk.1)
  have k2 := far_bytes both (x := num) (k := len.toNat) nn.2 (.inr nn.1)
  have k3 := far_bytes both (x := program) (k := 32) ng.2 (.inr ng.1)
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := words
  simp only [SvmState.readSliceVec, UInt64.add_assoc, UInt64.reduceAdd, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11,
    UInt64.reduceToNat]
  rw [t, b, m, k1, k2, k3, key_bytes, key_bytes]
  simp only [seeds, List.append_assoc, List.append_nil]

/-- **An address that `seedsDiff` finds equal** is the digest of the seeds in the block. -/
theorem same_address {w t : SvmState} {a key num len program target : UInt64} {tag : UInt32} {bump : UInt8}
    (h : seedsDiff a 3 program target (named w a tag bump key num len) = .ok 0 t) (fit : a.toNat + 184 < 2 ^ 64)
    (nk : a.toNat + 184 ≤ key.toNat ∧ key.toNat + 32 ≤ 2 ^ 64) (nn : a.toNat + 184 ≤ num.toNat ∧ num.toNat + len.toNat ≤ 2 ^ 64)
    (ng : a.toNat + 184 ≤ program.toNat ∧ program.toNat + 32 ≤ 2 ^ 64)
    (nt : a.toNat + 184 ≤ target.toNat ∧ target.toNat + 32 ≤ 2 ^ 64) :
    At (readPubkey w program) (seeds tag (readPubkey w key) (w.readBytes num len.toNat)) (readPubkey w target) := by
  have msg := message (w := w) (tag := tag) (bump := bump) fit nk nn ng
  have out := (named_wrote w a tag bump key num len fit).also (closed_wrote (named w a tag bump key num len) a program fit)
  steps [seedsDiff, part] at h
  obtain ⟨r, w2, sha, r0, cmp⟩ := h
  simp only [UInt64.reduceMul, UInt64.add_assoc, UInt64.reduceAdd] at sha
  change sysSha256 (a + 32) 6 (a + 144) (closed (named w a tag bump key num len) a program) = _ at sha
  generalize closed (named w a tag bump key num len) a program = z at sha msg out
  have e32 : (a + 32).toNat = a.toNat + 32 := plus (by simp; omega)
  have e144 : (a + 144).toNat = a.toNat + 144 := plus (by simp; omega)
  have spec := (sysSha256_spec (a + 32) 6 (a + 144) z)
  have ne (x : UInt64) (l : 0 < x.toNat) : x ≠ 0 := fun q => by rw [q] at l; exact absurd l (by decide)
  have aligned : (a + 32).toNat % 8 = 0 := Classical.byContradiction fun bad => by
    rw [spec.1 (.inr (.inl ⟨by decide, .inr bad⟩))] at sha
    cases sha
  have full : z.hasNullSlice (a + 32) (6 : UInt64).toNat = false := by
    cases q : z.hasNullSlice (a + 32) (6 : UInt64).toNat with
    | false => rfl
    | true => rw [spec.1 (.inr (.inr (.inr q)))] at sha; cases sha
  obtain ⟨s', ok, digest, frame⟩ := spec.2 (ne _ (by omega)) (.inr ⟨ne _ (by omega), aligned⟩) (by decide) full (by omega)
  rw [ok] at sha
  obtain ⟨rfl, rfl⟩ : (0 : UInt64) = r ∧ s' = w2 := by simpa using sha
  rw [show (6 : UInt64).toNat = 6 from rfl, msg] at digest
  have same : readPubkey s' (a + 144) = readPubkey s' target := by
    split at cmp
    · rename_i q; exact of_decide_eq_true q
    · exact absurd (pure_ok.mp cmp).1 (by decide)
  have still : readPubkey s' target = readPubkey w target := key_same nt.2 fun x x1 x2 =>
    (frame x (.inr (by omega))).trans (out.mem x (.inr (by omega)))
  exact ⟨bump, by rw [← still, ← same, ← key_bytes, digest]⟩

/-! ### The search of `ReserveMarket` -/

/-- The block of a search with a tag, a key and `len` bytes at `num`. -/
def sought (w : SvmState) (p : UInt64) (tag : UInt32) (key num len : UInt64) : SvmState :=
  ((((((w.writeU32 p tag).writeU64 (p + 16) p).writeU64 (p + 24) 4).writeU64 (p + 32) key).writeU64 (p + 40) 32).writeU64
    (p + 48) num).writeU64 (p + 56) len

theorem sought_wrote (w : SvmState) (p : UInt64) (tag : UInt32) (key num len : UInt64) (fit : p.toNat + 120 < 2 ^ 64) :
    Wrote p.toNat 120 w (sought w p tag key num len) :=
  ((((((wrote32 w (p := p) (v := tag) (by omega)).wide (by omega) (by omega)).also (in64 (o := 16) (by decide) fit)).also
    (in64 (o := 24) (by decide) fit)).also (in64 (o := 32) (by decide) fit)).also (in64 (o := 40) (by decide) fit)).also
    (in64 (o := 48) (by decide) fit) |>.also (in64 (o := 56) (by decide) fit)

/-- What a group of seeds decodes to is what its slices name. -/
theorem decoded_is {s : SvmState} : ∀ (n : Nat) {v : UInt64} {b : List UInt8}, decodeSignerSeedGroup s.mem v n = some b →
    b = s.readSliceVec v n := by
  intro n
  induction n with
  | zero => intro v b h; simpa [decodeSignerSeedGroup, SvmState.readSliceVec] using h.symm
  | succ n ih =>
    intro v b h
    unfold decodeSignerSeedGroup at h
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    rename_i r q
    simp only [Option.some.injEq] at h
    rw [← h, ih q, SvmState.readSliceVec, SvmState.readBytes_eq_memReadBytes]
    rfl

/-- **An address that a search finds** is the digest of the seeds in its block, and lies at `p + 80` afterwards. -/
theorem found_address {w t : SvmState} {p key num len program : UInt64} {tag : UInt32}
    (h : sysTryFindProgramAddress (p + 16) 3 program (p + 80) (p + 112) (sought w p tag key num len) = .ok 0 t)
    (fit : p.toNat + 184 < 2 ^ 64)
    (nk : p.toNat + 120 ≤ key.toNat ∧ key.toNat + 32 ≤ 2 ^ 64) (nn : p.toNat + 120 ≤ num.toNat ∧ num.toNat + len.toNat ≤ 2 ^ 64)
    (ng : p.toNat + 120 ≤ program.toNat ∧ program.toNat + 32 ≤ 2 ^ 64) :
    At (readPubkey w program) (seeds tag (readPubkey w key) (w.readBytes num len.toNat)) (readPubkey t (p + 80)) := by
  have out := sought_wrote w p tag key num len (by omega)
  have words : let z := sought w p tag key num len
      z.readU64 (p + 16) = p ∧ z.readU64 (p + 24) = 4 ∧ z.readU64 (p + 32) = key ∧ z.readU64 (p + 40) = 32 ∧
      z.readU64 (p + 48) = num ∧ z.readU64 (p + 56) = len := by
    intro z
    dsimp only [z, sought]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := first | decide | exact fit) only [past64, SvmState.readU64_writeU64_same]
  have o16 : (p + 16).toNat = p.toNat + 16 := plus (by simp; omega)
  have tagged : (sought w p tag key num len).readBytes p 4 = u32ToLeBytes tag := by
    have high {x v : UInt64} {y : SvmState} (l : 16 ≤ x.toNat) (l' : x.toNat + 8 ≤ 120) :
        Wrote (p.toNat + 16) 104 y (y.writeU64 (p + x) v) := by
      have e : (p + x).toNat = p.toNat + x.toNat := plus (by omega)
      exact (wrote64 y (p := p + x) (v := v) (by omega)).wide (by omega) (by omega)
    have six : Wrote (p.toNat + 16) 104 (w.writeU32 p tag) (sought w p tag key num len) :=
      ((((high (x := 16) (by decide) (by decide)).also (high (x := 24) (by decide) (by decide))).also
        (high (x := 32) (by decide) (by decide))).also (high (x := 40) (by decide) (by decide))).also
        (high (x := 48) (by decide) (by decide)) |>.also (high (x := 56) (by decide) (by decide))
    rw [far_bytes six (by omega) (by omega), SvmState.readBytes_eq_memReadBytes, memReadBytes_4_eq_u32ToLeBytes]
    exact congrArg u32ToLeBytes (readU32_writeU32_same w p tag)
  have k1 := far_bytes out (x := key) (k := 32) nk.2 (.inr nk.1)
  have k2 := far_bytes out (x := num) (k := len.toNat) nn.2 (.inr nn.1)
  have k3 := far_bytes out (x := program) (k := 32) ng.2 (.inr ng.1)
  obtain ⟨b, found, bump, dec, pda, result⟩ := search_found h
  have msg := decoded_is _ dec
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := words
  simp only [show (3 : UInt64).toNat = 3 from rfl, SvmState.readSliceVec, UInt64.add_assoc, UInt64.reduceAdd, s0, s1, s2, s3,
    s4, s5, UInt64.reduceToNat] at msg
  rw [tagged, k1, k2, key_bytes, List.append_nil] at msg
  obtain ⟨-, -, digest, len32, -⟩ := tryFindPda_some_spec _ _ pda
  have o80 : (p + 80).toNat = p.toNat + 80 := plus (by simp; omega)
  have there : t.readBytes (p + 80) 32 = found := by
    rw [result, ← len32]
    exact SvmState.readBytes_writeBytes_same _ _ _ (by omega)
  refine ⟨bump, ?_⟩
  rw [← key_bytes t, there, digest, msg, k3, key_bytes]
  rfl

theorem number_bytes (s : SvmState) (p : UInt64) : s.readBytes p 8 = u64ToLeBytes (s.readU64 p) :=
  (SvmState.readBytes_eq_memReadBytes ..).trans (memReadBytes_8_eq_u64ToLeBytes ..)

theorem uses_bytes {k n : Nat} {p : UInt64} {s t : SvmState} (a : Uses k s t) (h : s.stackSp.toNat ≤ p.toNat)
    (w : p.toNat + n ≤ 2 ^ 64) : t.readBytes p n = s.readBytes p n :=
  SvmState.readBytes_eq_of_mem_eq t s p n w fun x l _ => a.mem x (by omega)

theorem writes_bytes {A : Nat → Prop} {k n : Nat} {p : UInt64} {s t : SvmState} (a : Writes A k s t) (h : s.stackSp.toNat ≤ p.toNat)
    (off : ∀ x, p.toNat ≤ x → x < p.toNat + n → ¬ A x) (w : p.toNat + n ≤ 2 ^ 64) : t.readBytes p n = s.readBytes p n :=
  SvmState.readBytes_eq_of_mem_eq t s p n w fun x l r => a.mem x (by omega) (off _ l r)

theorem writes_key {A : Nat → Prop} {k : Nat} {p : UInt64} {s t : SvmState} (a : Writes A k s t) (h : s.stackSp.toNat ≤ p.toNat)
    (off : ∀ x, p.toNat ≤ x → x < p.toNat + 32 → ¬ A x) (w : p.toNat + 32 ≤ 2 ^ 64) : readPubkey t p = readPubkey s p :=
  key_same w fun x l r => a.mem x (by omega) (off _ l r)

/-- A search on new stack: the address found is copied to `out`. -/
theorem found_at {s0 s v t : SvmState} {u : Unit} {p key num len program out : UInt64} {tag : UInt32}
    (e : p.toNat + 120 = s0.stackSp.toNat) (us : Uses 120 s0 s)
    (h : sysTryFindProgramAddress (p + 16) 3 program (p + 80) (p + 112) (sought s p tag key num len) = .ok 0 v)
    (c : pubkeyCopy out (p + 80) v = .ok u t) (top : s0.stackSp.toNat < ACC_MEM_LO.toNat)
    (nk : s0.stackSp.toNat ≤ key.toNat ∧ key.toNat + 32 ≤ 2 ^ 64)
    (nn : s0.stackSp.toNat ≤ num.toNat ∧ num.toNat + len.toNat ≤ 2 ^ 64)
    (ng : s0.stackSp.toNat ≤ program.toNat ∧ program.toNat + 32 ≤ 2 ^ 64)
    (no : s0.stackSp.toNat ≤ out.toNat ∧ out.toNat + 32 < 2 ^ 64) :
    At (readPubkey s0 program) (seeds tag (readPubkey s0 key) (s0.readBytes num len.toNat)) (readPubkey t out) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have r := found_address h (by omega) (by omega) (by omega) (by omega)
  rw [us.key ng.1 ng.2, us.key nk.1 nk.2, uses_bytes us nn.1 nn.2] at r
  have o80 : (p + 80).toNat = p.toNat + 80 := plus (by simp; omega)
  obtain ⟨w0, w1, w2, w3, -⟩ := ReservationProofs.copy_words c no.2 (by omega) (.inr (by omega))
  have same : readPubkey t out = readPubkey v (p + 80) := by
    unfold readPubkey; rw [w0, w1, w2, w3]
  rwa [same]

theorem find_numbered_at {tag : UInt32} {key program number out v : UInt64} {s t : SvmState}
    (h : findNumbered tag key program number out s = .ok v t) (room : 120 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (nk : s.stackSp.toNat ≤ key.toNat ∧ key.toNat + 32 ≤ 2 ^ 64)
    (nn : s.stackSp.toNat ≤ number.toNat ∧ number.toNat + 8 ≤ 2 ^ 64)
    (ng : s.stackSp.toNat ≤ program.toNat ∧ program.toNat + 32 ≤ 2 ^ 64)
    (no : s.stackSp.toNat ≤ out.toNat ∧ out.toNat + 32 < 2 ^ 64) :
    At (readPubkey s program) (seeds tag (readPubkey s key) (u64ToLeBytes (s.readU64 number))) (readPubkey t out) := by
  unfold findNumbered at h
  take_step p a al at h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show searchBlock.toNat ≤ _ from room)
  have n120 : searchBlock.toNat = 120 := rfl
  rw [n120] at e us
  steps [part] at h
  obtain ⟨rc, w, f, z, _, x, c, -, rfl⟩ := h
  simp only [UInt64.reduceMul, UInt64.add_assoc, UInt64.reduceAdd] at f
  rw [eq_of_beq z] at f
  have r := found_at (len := 8) e us f c top nk nn ng no
  rwa [show (8 : UInt64).toNat = 8 from rfl, number_bytes] at r

theorem find_pool_at {curve program out : UInt64} {u : Unit} {s t : SvmState} (h : findPool curve program out s = .ok u t)
    (room : 120 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (nk : Near s curve) (nc : Near s (curve + 88))
    (ng : s.stackSp.toNat ≤ program.toNat ∧ program.toNat + 32 ≤ 2 ^ 64)
    (no : s.stackSp.toNat ≤ out.toNat ∧ out.toNat + 32 < 2 ^ 64) :
    At (readPubkey s program) (seeds poolTag (readPubkey s (curve + 8)) (s.readBytes (curve + 88 + Crv.epoch) 2)) (readPubkey t out) := by
  have c1 := nc.1; have c2 := nc.2; have k1 := nk.1; have k2 := nk.2
  have em : (curve + 8).toNat = curve.toNat + 8 := plus (by simp; omega)
  have ee : (curve + 88 + Crv.epoch).toNat = (curve + 88).toNat + Crv.epoch.toNat := plus (by simp [Crv.epoch]; omega)
  have m' : Crv.epoch.toNat ≤ 100 := by decide
  unfold findPool at h
  take_step p a al at h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show searchBlock.toNat ≤ _ from room)
  have n120 : searchBlock.toNat = 120 := rfl
  rw [n120] at e us
  steps [part] at h
  obtain ⟨rc, w, f, z, x⟩ := h
  simp only [UInt64.reduceMul, UInt64.add_assoc p, UInt64.reduceAdd] at f
  rw [eq_of_beq z] at f
  exact found_at (len := 2) (key := curve + 8) (num := curve + 88 + Crv.epoch) e us f x top (by omega)
    (by rw [show (2 : UInt64).toNat = 2 from rfl]; omega) ng no

/-! ### Whom a market serves -/

/-- The epoch of a curve record, as its two bytes. -/
def epochOf (s : SvmState) (curve : UInt64) : List UInt8 := s.readBytes (curve + 88 + Crv.epoch) 2

def curveProgram : Pubkey := ⟨CURVE_PROGRAM_0, CURVE_PROGRAM_1, CURVE_PROGRAM_2, CURVE_PROGRAM_3⟩

/-- An account of the Curve program with the length and the mark of a curve record. -/
structure IsCurve (s : SvmState) (x : UInt64) : Prop where
  owner : readPubkey s (x + 40) = curveProgram
  size : s.readU64 (x + 80) = curveSize
  mark : s.readU64 (x + 88) = curveMagic

/-- `K` is the address, under the program `W`, of market number `number` of the pool `P`, and `P` that of the pool of the
    curve account `C` and the epoch. -/
structure Serves (W C : Pubkey) (epoch : List UInt8) (number : UInt64) (P K : Pubkey) : Prop where
  pool : At W (seeds poolTag C epoch) P
  market : At W (seeds marketTag P (u64ToLeBytes number)) K

/-- What `checkReserveAddresses` writes lies behind the pool and the reward address in the block `keys`. -/
theorem check_addresses_writes {arr program keys : UInt64} {u : Unit} {s t : SvmState}
    (h : checkReserveAddresses arr program keys s = .ok u t) (room : 1000 ≤ s.stackSp.toNat) (above : s.stackSp.toNat ≤ keys.toNat)
    (fit : keys.toNat + 184 ≤ ACC_MEM_LO.toNat) : Writes (Span (keys + Keys.adapter) 120) 360 s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have at_ (o : UInt64) (l : o.toNat ≤ 184) : (keys + o).toNat = keys.toNat + o.toNat := plus (by omega)
  have o64 : (keys + Keys.adapter).toNat = keys.toNat + 64 := at_ 64 (by decide)
  have o96 : (keys + Keys.program).toNat = keys.toNat + 96 := at_ 96 (by decide)
  have o128 : (keys + Keys.bump).toNat = keys.toNat + 128 := at_ 128 (by decide)
  have o144 : (keys + Keys.found).toNat = keys.toNat + 144 := at_ 144 (by decide)
  have wide {j : Nat} {out : UInt64} {x y : SvmState} (b : Writes (Span out 32) j x y)
      (l : keys.toNat + 64 ≤ out.toNat ∧ out.toNat ≤ keys.toNat + 152) : Writes (Span (keys + Keys.adapter) 120) j x y :=
    b.mono fun x z => by have z1 := z.1; have z2 := z.2; exact ⟨by omega, by omega⟩
  unfold checkReserveAddresses at h
  take_step _x v1 q1 at h
  have w1 := wide (find_numbered_writes q1 (by omega) (by omega) (by omega)) (by omega)
  have r1 := w1.room; have l1 := w1.low
  past h
  past h
  take_step _x v2 q2 at h
  have w2 := w1.wrote (CallFrame.stored8 q2) fun x l r => Or.inr ⟨by omega, by omega⟩
  have r2 := w2.room; have l2 := w2.low
  past h
  past h
  take_step _x v3 q3 at h
  have w3 := w2.trans (wide (find_numbered_writes q3 (by omega) (by omega) (by omega)) (by omega))
  have r3 := w3.room; have l3 := w3.low
  take_step _x v4 q4 at h
  have w4 := w3.wrote (store_key_wrote q4 (by omega)) fun x l r => Or.inr ⟨by omega, by omega⟩
  have r4 := w4.room; have l4 := w4.low
  take_step _x v5 q5 at h
  have w5 := w4.trans (wide (find_pair_writes q5 (by omega) (by omega) (by omega)) (by omega))
  past h
  rw [reads h]
  exact w5

/-- The same for a run cut into its parts: the pool is the first address in the block `keys` when the market is created. The block
    lies above the stack in use then. The trading fee is the one in the curve's record at the entry. -/
theorem reserved_run {arr data program keys c ceiling fee buf seeds' : UInt64} {s m n x t : SvmState}
    (run : ReservationProofs.ReserveRun arr data program keys c ceiling fee buf seeds' s m n x t)
    (a : ReservationProofs.Ten s arr) (nd : Near s data) (ng : Near s program) :
    IsCurve s (role s arr 5) ∧ Serves (readPubkey s program) (nameOf s arr 5) (epochOf s (role s arr 5))
      (s.readU64 (data + 1)) (readPubkey m (keys + Keys.pool)) (nameOf s arr 1) ∧
      m.stackSp.toNat ≤ keys.toNat ∧ keys.toNat + 184 = s.stackSp.toNat ∧
      fee = s.readU64 (role s arr 5 + 88 + Crv.tradingFeeBps) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := a.top; have room := a.room
  have d1 := nd.1; have d2 := nd.2; have g1 := ng.1; have g2 := ng.2
  have h := run.prefix_
  clear run
  unfold ReservationProofs.toCreate at h
  take_step k v0 al at h
  obtain ⟨e, sp0, us⟩ := alloc_ok al (by decide) (show Keys.block.toNat ≤ _ by have : Keys.block.toNat = 184 := rfl; omega)
  have n184 : Keys.block.toNat = 184 := rfl
  rw [n184] at e us
  take_step no v q at h
  obtain ⟨number, same⟩ := load64_ok.mp q
  subst same
  take_step _x v1 h1 at h
  past h
  take_step c' v q at h
  have o8' : (role s arr 5 + 8).toNat = (role s arr 5).toNat + 8 := by
    have low5 : (role s arr 5).toNat < 2 ^ 63 := (near (a.input.acc 5 (by decide)) top).1.2
    exact plus (by simp; omega)
  have on (o : UInt64) (l : o.toNat ≤ 184) : (k + o).toNat = k.toNat + o.toNat := plus (by omega)
  have o32 : (k + Keys.reward).toNat = k.toNat + 32 := on 32 (by decide)
  have o128 : (k + Keys.bump).toNat = k.toNat + 128 := on 128 (by decide)
  have o136 : (k + Keys.number).toNat = k.toNat + 136 := on 136 (by decide)
  have o144 : (k + Keys.found).toNat = k.toNat + 144 := on 144 (by decide)
  have o0 : k + Keys.pool = k := UInt64.add_zero k
  have u1 : Uses 184 s v1 := us.wrote (stored64 h1 (by omega)) (by omega)
  have held : v1.readU64 (k + Keys.number) = s.readU64 (data + 1) := by
    rw [store64_ok.mp h1, SvmState.readU64_writeU64_same, number]
    exact us.word nd (by decide)
  have sp1 : v1.stackSp = k := by rw [(stored64 h1 (by omega)).sp, sp0]
  have slot5 : v1.readU64 (arr + 8 * 5) = role s arr 5 := a.input.same u1.ran 5 (by decide)
  have n5 : Near s (role s arr 5) ∧ Near s (role s arr 5 + 88) := near (a.input.acc 5 (by decide)) top
  have n51 := n5.1.1; have n52 := n5.1.2; have n53 := n5.2.1; have n54 := n5.2.2
  obtain ⟨ec, curve, same⟩ : c' = role s arr 5 + 88 ∧ IsCurve s (role s arr 5) ∧ v = v1 := by
    have calm : v = v1 := reads q
    steps [checkReserveCurve, GraduationProofs.acc_ok, LpSteps.is_ok] at q
    obtain ⟨own, len, mark, -, _, _, -, -, ec, -⟩ := q
    rw [slot5] at own len mark ec
    refine ⟨ec, ⟨?_, ?_, ?_⟩, calm⟩
    · exact (u1.name n5.1 (o := 40) (by decide)).symm.trans (of_decide_eq_true own)
    · exact (u1.word n5.1 (o := 80) (by decide)).symm.trans (eq_of_beq len)
    · exact (u1.word n5.1 (o := 88) (by decide)).symm.trans (eq_of_beq mark)
  subst same
  past h
  take_step fee' v q6 at h
  obtain ⟨paid, same⟩ := load64_ok.mp q6
  subst same
  rw [ec, u1.word n5.2 (o := Crv.tradingFeeBps) (by decide)] at paid
  take_step a5 v5 q5 at h
  obtain ⟨e5, same⟩ := GraduationProofs.acc_ok.mp q5
  rw [same] at h
  rw [slot5] at e5
  rw [e5] at h
  clear q5 same e5
  take_step _x v2 h2 at h
  take_step _x v3 h3 at h
  obtain ⟨z, zm⟩ := pure_ok.mp h
  injection z with z1 z2
  injection z2 with _ z2
  injection z2 with _ z2
  rw [← z2] at paid
  clear h z2
  replace z1 := z1.symm; replace zm := zm.symm
  subst z1 zm
  refine ⟨curve, ?_⟩
  subst ec
  unfold derivePool at h2
  take_step _x w1 q1 at h2
  take_step _x w2 q2 at h2
  obtain ⟨-, rfl⟩ := pure_ok.mp h2
  have nk : v.stackSp.toNat = k.toNat := by rw [sp1]
  have first := find_pool_at q1 (by omega) (by omega) ⟨by omega, n52⟩ ⟨by omega, n54⟩ ⟨by omega, by omega⟩ ⟨by rw [o0]; omega, by rw [o0]; omega⟩
  have a1 := find_pool_writes q1 (by omega) (by omega) (by rw [o0]; omega)
  have r1 := a1.room; have l1 := a1.low
  have a2 := find_pair_writes q2 (by omega) (by omega) (by omega)
  have r2 := a2.room; have l2 := a2.low
  have rest := check_addresses_writes h3 (by omega) (by omega) (by omega)
  unfold checkReserveAddresses at h3
  take_step _x w3 q3 at h3
  have second := find_numbered_at q3 (by omega) (by omega) ⟨by rw [o0]; omega, by rw [o0]; omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have a3 := find_numbered_writes q3 (by omega) (by omega) (by omega)
  steps [GraduationProofs.acc_ok, LpSteps.key_ok] at h3
  obtain ⟨same, -⟩ := h3
  -- everything from the stack in use at the entry on is as it was
  have high1 (x : UInt64) (l : s.stackSp.toNat ≤ x.toNat) : w1.mem x = s.mem x :=
    (a1.mem x (by omega) (by rw [o0]; omega)).trans (u1.mem x l)
  have high2 (x : UInt64) (l : s.stackSp.toNat ≤ x.toNat) : v2.mem x = s.mem x :=
    (a2.mem x (by omega) (by omega)).trans (high1 x l)
  have high3 (x : UInt64) (l : s.stackSp.toNat ≤ x.toNat) : w3.mem x = s.mem x :=
    (a3.mem x (by omega) (by omega)).trans (high2 x l)
  have pool : readPubkey v2 (k + Keys.pool) = readPubkey w1 (k + Keys.pool) := by
    rw [o0]; exact writes_key a2 (by omega) (by omega) (by omega)
  have kept : v2.readU64 (k + Keys.number) = s.readU64 (data + 1) := by
    rw [a2.r64 (by omega) (by omega) (by omega), a1.r64 (by omega) (by rw [o0]; omega) (by omega), held]
  have ee : (role s arr 5 + 88 + Crv.epoch).toNat = (role s arr 5 + 88).toNat + Crv.epoch.toNat :=
    plus (by simp [Crv.epoch]; omega)
  have m12 : Crv.epoch.toNat ≤ 100 := by decide
  have o64 : (k + Keys.adapter).toNat = k.toNat + 64 := on 64 (by decide)
  have last : readPubkey v3 (k + Keys.pool) = readPubkey w1 (k + Keys.pool) :=
    (writes_key rest (by rw [o0]; omega) (fun x l r z => by have := z.1; rw [o0] at r; omega) (by rw [o0]; omega)).trans pool
  rw [last]
  refine ⟨⟨?_, ?_⟩, by have := rest.low; omega, e, paid⟩
  · rwa [u1.key (p := program) (by omega) (by omega), u1.key (p := role s arr 5 + 8) (by omega) (by omega),
      uses_bytes u1 (p := role s arr 5 + 88 + Crv.epoch) (by omega) (by omega)] at first
  · have id : readPubkey v2 program = readPubkey s program := key_same (by omega) fun x l _ => high2 x (by omega)
    have at1 := ReservationProofs.ten_slot a (i := 1) (by decide)
    have n1 : Near s (role s arr 1) ∧ Near s (role s arr 1 + 88) := near (a.input.acc 1 (by decide)) top
    have n11 := n1.1.1; have n12 := n1.1.2
    have o8 : (role s arr 1 + 8).toNat = (role s arr 1).toNat + 8 := plus (by simp; omega)
    have slot1 : w3.readU64 (arr + 8 * 1) = role s arr 1 := read64_same (by omega) fun x l _ => high3 x (by omega)
    have name : readPubkey w3 (role s arr 1 + 8) = nameOf s arr 1 := key_same (by omega) fun x l _ => high3 x (by omega)
    rw [slot1, name] at same
    rwa [id, pool, kept, ← same] at second

/-- **What an accepted `reserveMarket` has checked of the market**: account 1 has the address of the market of this number of the
    pool of account 5, a record of the Curve program, and its epoch. -/
theorem reserved_for {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : reserveMarket arr data program s = .ok u t)
    (a : ReservationProofs.Ten s arr) (nd : Near s data) (ng : Near s program) :
    IsCurve s (role s arr 5) ∧ ∃ P, Serves (readPubkey s program) (nameOf s arr 5) (epochOf s (role s arr 5))
      (s.readU64 (data + 1)) P (nameOf s arr 1) := by
  obtain ⟨keys, c, ceiling, fee, buf, seeds', m, n, x, run⟩ := ReservationProofs.reservation_run h
  obtain ⟨curve, serves, -⟩ := reserved_run run a nd ng
  exact ⟨curve, _, serves⟩

/-- The words of the program's block that the address checks read. -/
structure Asks (s : SvmState) (ctx data program c : UInt64) : Prop where
  low : s.stackSp.toNat ≤ ctx.toNat
  high : ctx.toNat + 64 ≤ ACC_MEM_LO.toNat
  data : s.readU64 (ctx + Ctx.data) = data
  program : s.readU64 (ctx + Ctx.program) = program
  curve : s.readU64 (ctx + Ctx.curve) = c

theorem Asks.kept {s t : SvmState} {ctx data program c : UInt64} {k : Nat} (a : Asks s ctx data program c) (u : Uses k s t) :
    Asks t ctx data program c := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have l := a.low; have h := a.high
  have w (o : UInt64) (m : o.toNat ≤ 56) : t.readU64 (ctx + o) = s.readU64 (ctx + o) := by
    have e : (ctx + o).toNat = ctx.toNat + o.toNat := plus (by omega)
    exact u.r64 (by omega) (by omega)
  exact ⟨Nat.le_trans u.low l, h, (w _ (by decide)).trans a.data, (w _ (by decide)).trans a.program,
    (w _ (by decide)).trans a.curve⟩

/-- **What `checkPool` accepts**: the key of the account is the address of the pool of the curve account in position 24
    and the epoch of its record. -/
theorem pool_at {ctx arr data program curve pool : UInt64} {u : Unit} {s t : SvmState} (h : checkPool ctx pool s = .ok u t)
    (k : Asks s ctx data program (curve + 88)) (list : s.readU64 (ctx + Ctx.list) = arr)
    (last : s.readU64 (arr + 8 * 24) = curve) (na : s.stackSp.toNat ≤ (arr + 8 * 24).toNat ∧ (arr + 8 * 24).toNat + 8 ≤ 2 ^ 64) (room : 184 ≤ s.stackSp.toNat) (np : Near s pool) (nk : Near s curve) (nc : Near s (curve + 88)) (ng : Near s program) :
    At (readPubkey s program) (seeds poolTag (readPubkey s (curve + 8)) (s.readBytes (curve + 88 + Crv.epoch) 2))
      (readPubkey s (pool + 8)) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have p1 := np.1; have p2 := np.2; have c1 := nc.1; have c2 := nc.2; have k1 := nk.1; have k2 := nk.2; have g1 := ng.1; have g2 := ng.2
  have em : (curve + 8).toNat = curve.toNat + 8 := plus (by simp; omega)
  have ee : (curve + 88 + Crv.epoch).toNat = (curve + 88).toNat + Crv.epoch.toNat := plus (by simp [Crv.epoch]; omega)
  have m' : Crv.epoch.toNat ≤ 100 := by decide
  have e8 : (pool + 8).toNat = pool.toNat + 8 := plus (by simp; omega)
  have two : (2 : UInt64).toNat = 2 := rfl
  steps [checkPool, poolSeeds, keyAt, GraduationProofs.acc_ok, seedStart, part] at h
  obtain ⟨a, w, al, rc, w', diff, zero, -⟩ := h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  have n : seedBlock.toNat = 184 := rfl
  rw [n] at e us
  have kw := k.kept us
  have l := k.low; have hi := k.high
  have e16 : (ctx + Ctx.program).toNat = ctx.toNat + 16 := plus (show ctx.toNat + 16 < _ by omega)
  have e0 : ctx + Ctx.list = ctx := UInt64.add_zero _
  have listed : w.readU64 ctx = arr := (us.r64 (by omega) (by omega)).trans (by rw [← e0]; exact list)
  have named24 : w.readU64 (arr + 192) = curve := (us.r64 (p := arr + 8 * 24) na.1 na.2).trans last
  simp only [UInt64.reduceMul, UInt64.add_assoc a, UInt64.reduceAdd] at diff
  rw [listed, named24, kw.curve, eq_of_beq zero] at diff
  change seedsDiff a 3 ((named w a poolTag (w.readU8 _) (curve + 8) (curve + 88 + Crv.epoch) 2).readU64 (ctx + Ctx.program)) (pool + 8)
    (named w a poolTag (w.readU8 _) (curve + 8) (curve + 88 + Crv.epoch) 2) = _ at diff
  rw [(named_wrote w a _ _ _ _ _ (by omega)).r64 (.inr (by omega)) (by omega), kw.program] at diff
  have r := same_address diff (by omega) (by omega) (by omega) (by omega) (by omega)
  rwa [us.key (p := program) (by omega) (by omega), us.key (p := curve + 8) (by omega) (by omega),
    uses_bytes us (p := curve + 88 + Crv.epoch) (by omega) (by omega), us.key (p := pool + 8) (by omega) (by omega), two] at r

/-- **What `numberedDiff` finds equal**: the key of the account is the address of this tag and number of the pool in account 1. -/
theorem numbered_at {ctx arr data program c pool target bump : UInt64} {tag : UInt32} {s t : SvmState}
    (h : numberedDiff ctx target tag bump s = .ok 0 t) (k : Asks s ctx data program c) (list : s.readU64 (ctx + Ctx.list) = arr)
    (first : s.readU64 (arr + 8 * 1) = pool) (room : 184 ≤ s.stackSp.toNat) (np : Near s pool)
    (na : s.stackSp.toNat ≤ (arr + 8 * 1).toNat ∧ (arr + 8 * 1).toNat + 8 ≤ 2 ^ 64) (nt : Near s target) (nd : Near s data)
    (ng : Near s program) :
    At (readPubkey s program) (seeds tag (readPubkey s (pool + 8)) (u64ToLeBytes (s.readU64 (data + reservationAt))))
      (readPubkey s (target + 8)) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have p1 := np.1; have p2 := np.2; have t1 := nt.1; have t2 := nt.2; have g1 := ng.1; have g2 := ng.2
  have d1 := nd.1; have d2 := nd.2
  have ep : (pool + 8).toNat = pool.toNat + 8 := plus (by simp; omega)
  have et : (target + 8).toNat = target.toNat + 8 := plus (by simp; omega)
  have ed : (data + reservationAt).toNat = data.toNat + 25 := plus (show data.toNat + 25 < _ by omega)
  have eight : (8 : UInt64).toNat = 8 := rfl
  steps [numberedDiff, numberedSeeds, keyAt, GraduationProofs.acc_ok, seedStart, part] at h
  obtain ⟨a, w, al, diff⟩ := h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  have n : seedBlock.toNat = 184 := rfl
  rw [n] at e us
  have kw := k.kept us
  have l := k.low; have hi := k.high
  have e0 : ctx + Ctx.list = ctx := UInt64.add_zero _
  have e16 : (ctx + Ctx.program).toNat = ctx.toNat + 16 := plus (show ctx.toNat + 16 < _ by omega)
  have listed : w.readU64 ctx = arr := (us.r64 (by omega) (by omega)).trans (by rw [← e0]; exact list)
  have pooled : w.readU64 (arr + 8) = pool := (us.r64 (p := arr + 8 * 1) na.1 na.2).trans first
  simp only [UInt64.reduceMul, UInt64.add_assoc a, UInt64.reduceAdd] at diff
  rw [listed, pooled, kw.data] at diff
  change seedsDiff a 3 ((named w a tag (w.readU8 (data + bump)) (pool + 8) (data + reservationAt) 8).readU64 (ctx + Ctx.program))
    (target + 8) (named w a tag (w.readU8 (data + bump)) (pool + 8) (data + reservationAt) 8) = _ at diff
  rw [(named_wrote w a _ _ _ _ _ (by omega)).r64 (.inr (by omega)) (by omega), kw.program] at diff
  have r := same_address diff (by omega) (by omega) (by omega) (by omega) (by omega)
  rwa [us.key (p := program) (by omega) (by omega), us.key (p := pool + 8) (by omega) (by omega),
    uses_bytes us (p := data + reservationAt) (by omega) (by omega), us.key (p := target + 8) (by omega) (by omega), eight,
    number_bytes] at r

/-- The checks of the addresses in `graduate`, from the state in which they begin. -/
theorem addresses_at {ctx arr data program : UInt64} {u : Unit} {s t : SvmState} (h : checkAddresses ctx s = .ok u t)
    (b : Blocks s ctx arr) (a : Accounts s arr) (k : Asks s ctx data program (role s arr 24 + 88)) (room : 3000 ≤ s.stackSp.toNat)
    (nd : Near s data) (ng : Near s program) :
    Serves (readPubkey s program) (nameOf s arr 24) (epochOf s (role s arr 24))
      (s.readU64 (data + reservationAt)) (nameOf s arr 1) (nameOf s arr 12) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := b.top
  have near_ (i : UInt64) (li : i.toNat < 30) : Near s (role s arr i) := (near (a.input.acc i li) top).1
  unfold checkAddresses at h
  take_step list v0 q at h
  obtain ⟨el, same⟩ := load64_ok.mp q
  have same := same.symm
  subst same
  rw [b.list] at el
  have el := el.symm
  subst el
  take_step a1 v q at h
  obtain ⟨e1, same⟩ := GraduationProofs.acc_ok.mp q
  have same := same.symm
  subst same
  take_step _x v1 h1 at h
  have at24 := slot a.input 24 (by decide)
  have pool := pool_at h1 k b.list rfl ⟨at24.1, by have := at24.2; omega⟩ (by omega) (by rw [e1]; exact near_ 1 (by decide))
    (near_ 24 (by decide)) (near (a.input.acc 24 (by decide)) top).2 ng
  obtain ⟨u1, -⟩ := pool_uses h1 (by omega) top
  have r1 := u1.room; have l1 := u1.low
  take_step a8 v q at h
  obtain ⟨-, same⟩ := GraduationProofs.acc_ok.mp q
  have same := same.symm
  subst same
  take_step _x v2 h2 at h
  obtain ⟨u2, -⟩ := owned_uses h2 (by omega)
  have us := u1.trans u2
  have r2 := us.room; have l2 := us.low
  take_step a12 v q at h
  obtain ⟨e12, same⟩ := GraduationProofs.acc_ok.mp q
  have same := same.symm
  subst same
  take_step d v3 h3 at h
  take_step _x v4 zero at h
  clear h
  obtain rfl := eq_of_beq (require_ok.mp zero).1
  have low {x : UInt64} (n : Near s x) : Near v2 x := ⟨Nat.le_trans l2 n.1, n.2⟩
  have at1 := slot a.input 1 (by decide)
  have k2 := k.kept us
  have e0 : (ctx + Ctx.list).toNat = ctx.toNat := by rw [show ctx + Ctx.list = ctx from UInt64.add_zero _]
  have bl := b.low; have bh := b.high
  have listed : v2.readU64 (ctx + Ctx.list) = arr := (us.r64 (by omega) (by omega)).trans b.list
  have first : v2.readU64 (arr + 8 * 1) = role s arr 1 := us.r64 at1.1 (by omega)
  have at12 := slot a.input 12 (by decide)
  have twelve : a12 = role s arr 12 := e12.trans (us.r64 at12.1 (by omega))
  subst twelve
  have market := numbered_at h3 k2 listed first (by omega) (low (near_ 1 (by decide))) ⟨by omega, by omega⟩
    (low (near_ 12 (by decide))) (low nd) (low ng)
  have pr := us.name (o := 0) ng (by decide)
  rw [UInt64.add_zero] at pr
  rw [pr, us.name (near_ 1 (by decide)) (by decide), us.word nd (by decide), us.name (near_ 12 (by decide)) (by decide)] at market
  exact ⟨by rw [e1] at pool; exact pool, market⟩

/-- **What an accepted `graduate` has checked of the pool and the market**: account 1 has the address of the pool of account 24,
    a record of the Curve program, and its epoch, and account 12 that of the market of that pool with the number in the
    data. -/
theorem graduated_for {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : graduate arr data program s = .ok u t)
    (e : Laid s arr) (nd : Near s data) (ng : Near s program) :
    IsCurve s (role s arr 24) ∧ Serves (readPubkey s program) (nameOf s arr 24) (epochOf s (role s arr 24))
      (s.readU64 (data + reservationAt)) (nameOf s arr 1) (nameOf s arr 12) := by
  obtain ⟨ctx, values, clock, c, a, run⟩ := graduation_run h
  have h := run.before
  clear run
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := e.top; have room := e.room
  rw [handover_split] at h
  take_step r m first at h
  clear h
  unfold toChecked at first
  have n64 : Ctx.block.toNat = 64 := rfl
  have n56 : Val.block.toNat = 56 := rfl
  have n40 : (40 : UInt64).toNat = 40 := rfl
  take_step ctx' v1 al1 at first
  take_step values' v2 al2 at first
  take_step clock' v3 al3 at first
  obtain ⟨p1, sp1, u1⟩ := alloc_ok al1 (by decide) (by omega)
  have z1 : v1.stackSp.toNat = ctx'.toNat := by rw [sp1]
  obtain ⟨p2, sp2, u2⟩ := alloc_ok al2 (by decide) (by omega)
  have z2 : v2.stackSp.toNat = values'.toNat := by rw [sp2]
  obtain ⟨p3, sp3, u3⟩ := alloc_ok al3 (by decide) (by omega)
  rw [z1] at p2
  rw [z2] at p3
  rw [n64] at p1 u1; rw [n56] at p2 u2; rw [n40] at p3 u3
  take_step rc v4 ck at first
  have clocked := clock_wrote ck (by omega)
  past first
  take_step _x v5 d1 at first
  take_step _x v6 d2 at first
  take_step _x v7 d3 at first
  have o0 : (ctx' + Ctx.list).toNat = ctx'.toNat := by rw [show ctx' + Ctx.list = ctx' from UInt64.add_zero _]
  have o8 : (ctx' + Ctx.data).toNat = ctx'.toNat + 8 := plus (show ctx'.toNat + 8 < _ by omega)
  have o16 : (ctx' + Ctx.program).toNat = ctx'.toNat + 16 := plus (show ctx'.toNat + 16 < _ by omega)
  have o24 : (ctx' + Ctx.curve).toNat = ctx'.toNat + 24 := plus (show ctx'.toNat + 24 < _ by omega)
  have w1 := stored64 d1 (by omega)
  have w2 := stored64 d2 (by omega)
  have w3 := stored64 d3 (by omega)
  have us : Uses 160 s v7 := (((((u1.trans u2).trans u3).wrote clocked (by omega)).wrote w1 (by omega)).wrote w2 (by omega)).wrote
    w3 (by omega)
  take_step _x v8 fixed at first
  obtain rfl := reads fixed
  take_step c' v9 cr at first
  obtain ⟨⟨ec, size, mark⟩, same⟩ := curve_record_ok cr
  subst same
  take_step _x v10 d4 at first
  past first
  take_step _x v11 ad at first
  clear first
  have i := e.accounts.input
  have near_ (j : UInt64) (lj : j.toNat < 30) : Near s (role s arr j) ∧ Near s (role s arr j + 88) := near (i.acc j lj) top
  have w4 := stored64 d4 (by omega)
  have u9 : Uses 160 s v10 := us.wrote w4 (by omega)
  have name23 : nameOf s arr 23 = curveProgram := by
    steps [checkFixed, GraduationProofs.acc_ok, keyAt, signer_ok, LpSteps.is_ok] at fixed
    obtain ⟨-, _, _, w, _, _, key, -, -, -, -, -, -, -, -, last, -⟩ := fixed
    obtain rfl := (LpSteps.writes_ok w).symm
    obtain rfl := (reads key).symm
    exact LpFounded.key_back i us top (by decide) last
  have slot24 : v9.readU64 (arr + 8 * 24) = role s arr 24 := i.same us.ran 24 (by decide)
  have slot23 : v9.readU64 (arr + 8 * 23) = role s arr 23 := i.same us.ran 23 (by decide)
  rw [slot24] at ec size mark
  have n24 := near_ 24 (by decide)
  steps [Wrapper.curveRecord, GraduationProofs.acc_ok, keyAt] at cr
  obtain ⟨own, -⟩ := cr
  rw [slot24, slot23] at own
  have own := (us.name n24.1 (o := 40) (by decide)).symm.trans ((of_decide_eq_true own).trans
    ((us.name (near_ 23 (by decide)).1 (o := 8) (by decide)).trans name23))
  refine ⟨⟨own, (us.word n24.1 (by decide)).symm.trans size, (us.word n24.1 (by decide)).symm.trans mark⟩, ?_⟩
  subst ec
  have sp9 : v10.stackSp.toNat = clock'.toNat := by rw [w4.sp, w3.sp, w2.sp, w1.sp, clocked.sp, sp3]
  have r9 := u9.room; have l9 := u9.low
  have low {x : UInt64} (n : Near s x) : Near v10 x := ⟨Nat.le_trans l9 n.1, n.2⟩
  have il := i.low; have ih := i.high
  have blocks : Blocks v10 ctx' arr := ⟨by omega, by omega, by omega, by
    rw [w4.r64 (by omega) (by omega), w3.r64 (by omega) (by omega), w2.r64 (by omega) (by omega), store64_ok.mp d1,
      SvmState.readU64_writeU64_same]⟩
  have asks : Asks v10 ctx' data program (role s arr 24 + 88) :=
    { low := by omega
      high := by omega
      data := by rw [w4.r64 (by omega) (by omega), w3.r64 (by omega) (by omega), store64_ok.mp d2, SvmState.readU64_writeU64_same]
      program := by rw [w4.r64 (by omega) (by omega), store64_ok.mp d3, SvmState.readU64_writeU64_same]
      curve := by rw [store64_ok.mp d4, SvmState.readU64_writeU64_same] }
  have r := addresses_at ad blocks ⟨i.keep u9.ran, fun x y lx ly q => e.accounts.distinct x y lx ly (by
    rwa [i.same u9.ran x lx, i.same u9.ran y ly] at q)⟩ (by
    rw [show role v10 arr 24 = role s arr 24 from i.same u9.ran 24 (by decide)]; exact asks) (by omega) (low nd) (low ng)
  have nm (j : UInt64) (lj : j.toNat < 30) : nameOf v10 arr j = nameOf s arr j := by
    unfold nameOf role
    rw [i.same u9.ran j lj]
    exact u9.name (near_ j lj).1 (by decide)
  have pr := u9.name (o := 0) ng (by decide)
  rw [UInt64.add_zero] at pr
  have n1 := n24.2.1; have n2 := n24.2.2
  have m12 : Crv.epoch.toNat ≤ 100 := by decide
  have ee : (role s arr 24 + 88 + Crv.epoch).toNat = (role s arr 24 + 88).toNat + Crv.epoch.toNat :=
    plus (by omega)
  rwa [pr, nm 24 (by decide), show epochOf v10 (role v10 arr 24) = epochOf s (role s arr 24) by
      rw [show role v10 arr 24 = role s arr 24 from i.same u9.ran 24 (by decide)]
      exact uses_bytes u9 (by omega) (by omega), u9.word nd (by decide), nm 1 (by decide),
    nm 12 (by decide)] at r

/-- The two lists of seeds have no address in common under the program `W`, unless they are the same list. For two lists that
    differ this is an assumption: the addresses are digests, and two different messages with one digest are not excluded by
    proof. -/
def Apart (W : Pubkey) (x y : List UInt8) : Prop := ∀ k, At W x k → At W y k → x = y

theorem key_length (k : Pubkey) : (pubkeyToBytes k).length = 32 := rfl

theorem seeds_same {tag : UInt32} {k j : Pubkey} {x y : List UInt8} (h : seeds tag k x = seeds tag j y) : k = j ∧ x = y := by
  have r := List.append_inj (List.append_cancel_left h) ((key_length k).trans (key_length j).symm)
  exact ⟨pubkeyToBytes_injective r.1, r.2⟩

theorem number_same {n m : UInt64} (h : u64ToLeBytes n = u64ToLeBytes m) : n = m := by
  have q : pubkeyToBytes ⟨n, 0, 0, 0⟩ = pubkeyToBytes ⟨m, 0, 0, 0⟩ := by simp only [pubkeyToBytes, h]
  exact congrArg Pubkey.w0 (pubkeyToBytes_injective q)

/-- One market address, one pool and number, and one curve and epoch. -/
theorem Serves.same {W c c' P P' K : Pubkey} {e e' : List UInt8} {n n' : UInt64} (a : Serves W c e n P K)
    (b : Serves W c' e' n' P' K) (market : Apart W (seeds marketTag P (u64ToLeBytes n)) (seeds marketTag P' (u64ToLeBytes n')))
    (pool : Apart W (seeds poolTag c e) (seeds poolTag c' e')) : P = P' ∧ n = n' ∧ c = c' ∧ e = e' := by
  obtain ⟨rfl, q⟩ := seeds_same (market K a.market b.market)
  obtain ⟨rfl, rfl⟩ := seeds_same (pool P a.pool b.pool)
  exact ⟨rfl, number_same q, rfl, rfl⟩

/-- **A reserved market serves only its own curve.** If an accepted `reserveMarket` made the market and an accepted
    `graduate` starts it, then both were given the same curve account, with the same epoch in its record, and the same number. The two runs
    are of one program, and the lists of seeds have no common address unless they are the same (`Apart`). -/
theorem serves_own_curve {arr data program arr' data' program' : UInt64} {u u' : Unit} {s t s' t' : SvmState}
    (reserved : reserveMarket arr data program s = .ok u t) (a : ReservationProofs.Ten s arr) (nd : Near s data)
    (ng : Near s program) (started : graduate arr' data' program' s' = .ok u' t') (e : Laid s' arr') (nd' : Near s' data')
    (ng' : Near s' program') (one : readPubkey s' program' = readPubkey s program) (market : nameOf s' arr' 12 = nameOf s arr 1)
    (pools : Apart (readPubkey s program) (seeds poolTag (nameOf s arr 5) (epochOf s (role s arr 5)))
      (seeds poolTag (nameOf s' arr' 24) (epochOf s' (role s' arr' 24))))
    (markets : ∀ P, At (readPubkey s program) (seeds poolTag (nameOf s arr 5) (epochOf s (role s arr 5))) P →
      Apart (readPubkey s program) (seeds marketTag P (u64ToLeBytes (s.readU64 (data + 1))))
        (seeds marketTag (nameOf s' arr' 1) (u64ToLeBytes (s'.readU64 (data' + reservationAt))))) :
    nameOf s' arr' 24 = nameOf s arr 5 ∧ epochOf s' (role s' arr' 24) = epochOf s (role s arr 5) ∧
      s'.readU64 (data' + reservationAt) = s.readU64 (data + 1) ∧ IsCurve s (role s arr 5) ∧ IsCurve s' (role s' arr' 24) := by
  obtain ⟨curve, P, x⟩ := reserved_for reserved a nd ng
  obtain ⟨curve', y⟩ := graduated_for started e nd' ng'
  rw [one, market] at y
  obtain ⟨-, n, c, e⟩ := x.same y (markets P x.pool) pools
  exact ⟨c.symm, e.symm, n.symm, curve, curve'⟩

/-! ### How often -/

section
open PerpUpG0004.LpHistory
variable {W P E : Pubkey} {A B : Bank} {arr data program : UInt64} {u : Unit} {s t : SvmState}

/-- **A pool starts once.** After any history of a pool, no accepted `graduate` that begins with the accounts as they are stored
    creates it again: account 1 of such a run is another one. -/
theorem pool_starts_once (ne : W ≠ LpSteps.tokenProgram) (far : Distinct P E) (start : Fresh W P E A) (past : History W P E A B)
    (h : graduate arr data program s = .ok u t) (e : Laid s arr) (loaded : Loaded B s arr 30) : nameOf s arr 1 ≠ P := by
  intro q
  have f := (fresh_stays ne far start past).1
  obtain ⟨ctx, values, clock, c, a, run⟩ := graduation_run h
  have before := run.before
  rw [handover_split] at before
  obtain ⟨⟨ctx, values, clock, c⟩, m, first, -⟩ := bind_ok.mp before
  have none_ : s.readU64 (role s arr 1 + 80) = 0 := (checked_layout e first).unborn 1 (by decide)
  have size : s.readU64 (role s arr 1 + 80) = poolSize := by
    have r := f.pool.size
    rw [← q, ← loaded 1 (by decide)] at r
    exact r
  rw [none_] at size
  exact absurd size (by decide)

/-- **A market starts once.** An accepted `graduate` made the pool `P` and started its market. After any history of that pool, no
    accepted `graduate` of the same program that begins with the accounts as they are stored starts that market again, also if it
    was closed and reserved anew: account 12 of such a run is another one. The seeds of the two markets have no common address
    unless they are the same (`Apart`). -/
theorem market_starts_once {arr' data' program' : UInt64} {u' : Unit} {s' t' : SvmState}
    (made : graduate arr' data' program' s' = .ok u' t') (e' : Laid s' arr') (nd' : Near s' data') (ng' : Near s' program')
    (own : readPubkey s' program' = W) (pool : nameOf s' arr' 1 = P) (ne : W ≠ LpSteps.tokenProgram) (far : Distinct P E)
    (start : Fresh W P E A) (past : History W P E A B) (h : graduate arr data program s = .ok u t) (e : Laid s arr)
    (nd : Near s data) (ng : Near s program) (id : readPubkey s program = W) (loaded : Loaded B s arr 30)
    (markets : Apart W (seeds marketTag P (u64ToLeBytes (s'.readU64 (data' + reservationAt))))
      (seeds marketTag (nameOf s arr 1) (u64ToLeBytes (s.readU64 (data + reservationAt))))) :
    nameOf s arr 12 ≠ nameOf s' arr' 12 := by
  intro q
  have x := (graduated_for made e' nd' ng').2.market
  have y := (graduated_for h e nd ng).2.market
  rw [own, pool] at x
  rw [id, q] at y
  exact pool_starts_once ne far start past h e loaded (seeds_same (markets _ x y)).1.symm
end

end PerpUpG0004.MarketUse
