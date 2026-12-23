/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The record of a settled epoch: where `SettleLocked` writes it, that no other handler takes it for something else, and
  that an epoch with a record is not settled again.
-/
import PerpUpG0003.LpSettleLocked
import PerpUpG0003.LpDrawn

namespace PerpUpG0003.LpProvenance

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0003.LpHandlers
  PerpUpG0003.LpLots PerpUpG0003.LpReturn PerpUpG0003.LpRunning PerpUpG0003.LpRequests PerpUpG0003.Wrapper

/-- **The address of a settlement record.** When `checkEpochEnd`, the check that precedes every settlement, passes, the
    account at position 15 stands at the canonical program address, under `program`, of the mark of an epoch record, the
    key of the account at position 1 and the lock epoch that the pool holds. -/
theorem settlement_address {arr program : UInt64} {bump : UInt8} {s t : SvmState} {n : Nat} (i : Input s arr n) (big : 15 < n)
    (h : checkEpochEnd arr (s.readU64 (arr + 8 * 1) + 88) program s = .ok bump t) (room : 232 ≤ s.stackSp.toNat)
    (ng : Near s program) :
    ∃ b, tryFindPda (bytes32 epochEndTag ++ s.readBytes (s.readU64 (arr + 8 * 1) + 8) 32 ++
          s.readBytes (s.readU64 (arr + 8 * 1) + 88 + Pool.lockEpoch) 8) (s.readBytes program 32)
        = some (s.readBytes (s.readU64 (arr + 8 * 15) + 8) 32, b) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have high_ := i.high; have low_ := i.low
  have c1 : (1 : UInt64).toNat < n := by change 1 < n; omega
  have c15 : (15 : UInt64).toNat < n := big
  have sptop : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have acc1 : Account (s.readU64 (arr + 8 * 1)) := i.acc 1 c1
  have acc15 : Account (s.readU64 (arr + 8 * 15)) := i.acc 15 c15
  have np : Near s (s.readU64 (arr + 8 * 1)) := (near acc1 sptop).1
  have ne : Near s (s.readU64 (arr + 8 * 15)) := (near acc15 sptop).1
  steps [checkEpochEnd, acc_ok, keyAt, epochEndSeeds, canonicalBump, seedStart, part, AccountView.keyPtr] at h
  obtain ⟨m, u, al, _, _, ⟨rc, w, search, zero, address, -, _⟩, -⟩ := h
  obtain ⟨z, -, us⟩ := alloc_ok al (by decide) room
  have slot1 : u.readU64 (arr + 8 * 1) = s.readU64 (arr + 8 * 1) := i.same us.ran 1 c1
  have slot15 : u.readU64 (arr + 8 * 15) = s.readU64 (arr + 8 * 15) := i.same us.ran 15 c15
  rw [slot1] at search
  rw [slot15] at address
  generalize s.readU64 (arr + 8 * 1) = pool at search np acc1 ⊢
  generalize s.readU64 (arr + 8 * 15) = e at address ne acc15 ⊢
  have field : u.readU64 (pool + 88 + Pool.lockEpoch) = s.readU64 (pool + 88 + Pool.lockEpoch) :=
    us.word (near acc1 sptop).2 (by decide)
  rw [field] at search
  generalize ep : s.readU64 (pool + 88 + Pool.lockEpoch) = epoch at search
  have n : recordBlock.toNat = 232 := rfl
  have top : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toBitVec.isLt
  have at' (o : UInt64) (l : o.toNat ≤ 232) : (m + o).toNat = m.toNat + o.toNat := plus (by omega)
  have off (k o : UInt64) (j : UInt64) (q : k + o = j) : m + k + o = m + j := by rw [UInt64.add_assoc, q]
  rw [off 32 (16 * 0) 32 rfl, off 32 (16 * 0 + 8) 40 rfl, off 32 (16 * 1) 48 rfl, off 32 (16 * 1 + 8) 56 rfl,
    off 32 (16 * 2) 64 rfl, off 32 (16 * 2 + 8) 72 rfl, show ABI.accKeyOffset = 8 from rfl] at search
  have o4 := at' 4 (by decide); have o32 := at' 32 (by decide); have o40 := at' 40 (by decide); have o48 := at' 48 (by decide)
  have o56 := at' 56 (by decide); have o64 := at' 64 (by decide); have o72 := at' 72 (by decide)
  have o208 := at' 208 (by decide); have o176 := at' 176 (by decide); have o224 := at' 224 (by decide)
  have c4 : (4 : UInt64).toNat = 4 := rfl
  have c32 : (32 : UInt64).toNat = 32 := rfl
  have c40 : (40 : UInt64).toNat = 40 := rfl
  have c48 : (48 : UInt64).toNat = 48 := rfl
  have c56 : (56 : UInt64).toNat = 56 := rfl
  have c64 : (64 : UInt64).toNat = 64 := rfl
  have c72 : (72 : UInt64).toNat = 72 := rfl
  have c208 : (208 : UInt64).toNat = 208 := rfl
  have c176 : (176 : UInt64).toNat = 176 := rfl
  have c224 : (224 : UInt64).toNat = 224 := rfl
  obtain ⟨written, p1, l1, p2, l2, p3, l3, tag, epoch_word⟩ := epoch_seeds u m (pool + 8) epoch (by omega)
  generalize (((((((((u.writeU64 (m + 208) epoch).writeU32 m epochEndTag).writeU8 (m + 4) 0).writeU64 (m + 32) m).writeU64 (m + 40) 4).writeU64
    (m + 48) (pool + 8)).writeU64 (m + 56) 32).writeU64 (m + 64) (m + 208)).writeU64 (m + 72) 8) = v9
    at search written p1 l1 p2 l2 p3 l3 tag epoch_word
  have rc0 : rc = 0 := eq_of_beq zero
  subst rc0
  have found := find_wrote (p := m) (o := 176) (b := 224) (m := 232) search (by decide) (by omega)
  have same (x : UInt64) (l : s.stackSp.toNat ≤ x.toNat) : v9.mem x = s.mem x :=
    (written.mem x (.inr (by omega))).trans (us.mem x l)
  have same' (x : UInt64) (l : s.stackSp.toNat ≤ x.toNat) {w : SvmState} (f : Wrote m.toNat 232 v9 w) : w.mem x = s.mem x :=
    (f.mem x (.inr (by omega))).trans (same x l)
  have above (k : Nat) (x : UInt64) (l : s.stackSp.toNat ≤ x.toNat) (hx : x.toNat + k < 2 ^ 64) (i : Nat) (hi : i < k) :
      s.stackSp.toNat ≤ (x + UInt64.ofNat i).toNat := by
    have : (x + UInt64.ofNat i).toNat = x.toNat + i := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have e1 := ne.1; have e2 := ne.2; have q1 := np.1; have q2 := np.2; have g1 := ng.1; have g2 := ng.2
  have pk : (pool + 8).toNat = pool.toNat + 8 := plus (by omega)
  have ek : (e + 8).toNat = e.toNat + 8 := plus (by omega)
  have ed : (e + 88).toNat = e.toNat + 88 := plus (show e.toNat + 88 < 2 ^ 64 by omega)
  have ee : (e + 88 + End.epoch).toNat = e.toNat + 88 + End.epoch.toNat := by
    have : End.epoch.toNat ≤ 64 := by decide
    rw [plus (by omega), ed]
  obtain ⟨seeds, found_at, bump, dec, pda, result⟩ := search_found search
  have decoded : seeds = v9.readBytes m 4 ++ (v9.readBytes (pool + 8) 32 ++ v9.readBytes (m + 208) 8) := by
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
    simp only [decodeSignerSeedGroup, word, bytes, e1, e2, e3, e4, e5, p1, l1, p2, l2, p3, l3, l4, l32, l8, n4, n32, n8, decide_false, Bool.false_or] at dec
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
  have key : v9.readBytes (pool + 8) 32 = s.readBytes (pool + 8) 32 :=
    bytes_congr 32 _ _ fun i l => same _ (above 32 _ (by omega) (by omega) i l)
  have prog : v9.readBytes program 32 = s.readBytes program 32 :=
    bytes_congr 32 _ _ fun i l => same _ (above 32 _ g1 (by omega) i l)
  have pl1 := acc1.1; have pl2 := acc1.2
  have c88 : (pool + 88).toNat = pool.toNat + 88 := plus (by simp; omega)
  have el : (pool + 88 + Pool.lockEpoch).toNat = pool.toNat + 600 := by
    rw [plus (by rw [c88]; change _ + 512 < _; omega), c88]; rfl
  have epoch_bytes : v9.readBytes (m + 208) 8 = s.readBytes (pool + 88 + Pool.lockEpoch) 8 := by
    rw [bytes_of_word (t := s) (q := pool + 88 + Pool.lockEpoch) (epoch_word.trans ep.symm)]
  have own : s.readBytes (e + 8) 32 = found_at := by
    have len : found_at.length = 32 := (tryFindPda_some_spec _ _ pda).2.2.2.1
    have written_at : w.readBytes (m + 176) 32 = found_at := by
      rw [result, ← len]
      exact SvmState.readBytes_writeBytes_same _ _ _ (by omega)
    rw [← written_at, ← bytes_of_key (of_decide_eq_true address)]
    exact (bytes_congr 32 _ _ fun i l => same' _ (above 32 _ (by omega) (by omega) i l) found).symm
  refine ⟨bump, ?_⟩
  rw [← tag, ← key, ← epoch_bytes, ← prog, own, List.append_assoc, ← decoded]
  exact pda

/-- **One record per pool and epoch.** A record that stands at its address (`AtEpochAddress`, which `collectLocked`
    requires of the record it accepts) and names the same pool, program and epoch number as the settlement that passed in
    `s`, is the account at position 15 of that settlement: the address is a function of the three. -/
theorem same_address {s v : SvmState} {e pool program pool' program' e15 : UInt64}
    (written_ : ∃ b, tryFindPda (bytes32 epochEndTag ++ s.readBytes (pool + 8) 32 ++ s.readBytes (pool + 88 + Pool.lockEpoch) 8)
      (s.readBytes program 32) = some (s.readBytes (e15 + 8) 32, b))
    (accepted : AtEpochAddress v e pool' program') (samePool : v.readBytes (pool' + 8) 32 = s.readBytes (pool + 8) 32)
    (sameProgram : v.readBytes program' 32 = s.readBytes program 32)
    (sameEpoch : v.readU64 (e + 88 + End.epoch) = s.readU64 (pool + 88 + Pool.lockEpoch)) :
    v.readBytes (e + 8) 32 = s.readBytes (e15 + 8) 32 := by
  obtain ⟨b, w⟩ := written_
  obtain ⟨b', a⟩ := accepted
  rw [samePool, sameProgram, bytes_of_word sameEpoch, w] at a
  exact (Prod.mk.inj (Option.some.inj a)).1.symm

/-- **The record is nothing else to the program.** An account with the size of an epoch record is not accepted as a pool,
    as a request, as a lot that records shares or as a reserved lot. Only those are ever closed. -/
theorem record_is_no_other {e program : UInt64} {s : SvmState} (size : s.readU64 (e + 80) = epochEndSize)
    (room : 232 ≤ s.stackSp.toNat) :
    (∀ p t, lpPool e program s ≠ .ok p t) ∧ (∀ pool r t, lpRequest e pool program s ≠ .ok r t) ∧
      (∀ pool holder d t, recordedLot e pool holder program s ≠ .ok d t) ∧
      (∀ pool r u t, reservedLot e pool r program s ≠ .ok u t) := by
  refine ⟨fun p t h => ?_, fun pool r t h => ?_, fun pool holder d t h => ?_, fun pool r u t h => ?_⟩
  · have z := (pool_ok h (by omega)).2.2.2.1
    rw [size] at z
    exact absurd z (by decide)
  · have z := (request_ok h room).2.2.2.1
    rw [size] at z
    exact absurd z (by decide)
  · have z := (lot_ok h room).2.2.2.1
    rw [size] at z
    exact absurd z (by decide)
  · have z := (reserved_is h).1
    rw [size] at z
    exact absurd z (by decide)

/-- **An epoch with a record is not settled again.** While the account at position 15 holds data, `settleLocked` cannot
    succeed, whatever the pool's counters and lock epoch say. Position 15 is the only account it writes a record into,
    and it has to be the record address of the current epoch (`settlement_address`). -/
theorem resettle_refused {arr data program : UInt64} {s : SvmState} (i : Input s arr 17) (room : 4096 ≤ s.stackSp.toNat)
    (written_ : s.readU64 (s.readU64 (arr + 8 * 15) + 80) ≠ 0) : ∀ u t, settleLocked arr data program s ≠ .ok u t := by
  intro u t h
  unfold settleLocked at h
  obtain ⟨p, s1, e1, h⟩ := bind_ok.mp h
  obtain ⟨bump, s2, e2, -⟩ := bind_ok.mp h
  obtain ⟨-, us1, -⟩ := settler_ok e1 i room
  have in1 : Input s1 arr 17 := ⟨by have := us1.low; have := i.low; omega, i.high, fun j l => by
      rw [i.same us1.ran j (by omega)]; exact i.acc j l, fun j k lj lk => by
      rw [i.same us1.ran j (by omega), i.same us1.ran k (by omega)]; exact i.apart j k lj lk⟩
  obtain ⟨-, len, -⟩ := epoch_free e2 in1 (by decide) (by have := us1.room; omega)
  rw [i.same us1.ran 15 (by decide)] at len
  have a15 : Account (s.readU64 (arr + 8 * 15)) := i.acc 15 (by decide)
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h2 := i.high; have l := i.low
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have n := (near a15 top).1
  have e80 : (s.readU64 (arr + 8 * 15) + 80).toNat = (s.readU64 (arr + 8 * 15)).toNat + 80 := plus (by
    have := a15.2; change _ + 80 < _; omega)
  have n1 := n.1; have n2 := n.2
  exact written_ ((us1.r64 (by omega) (by omega)).symm.trans len)

end PerpUpG0003.LpProvenance
