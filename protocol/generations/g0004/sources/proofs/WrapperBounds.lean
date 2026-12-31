/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Refusals of the Wrapper that no transaction is known to reach: what an accepted run has shown at each of them.
-/
import PerpUpG0004.LpTerminal
import PerpUpG0004.LpReserve
import PerpUpG0004.CurvePlace

set_option autoImplicit false

namespace PerpUpG0004.WrapperBounds

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Wrapper PerpUpG0004.LpSteps PerpUpG0004.LpReserve
open PerpUpG0004.LpFeeCalls (acct)

/-- **The balance of a closed record fits.** What the record holds and what the receiving account holds is together a 64-bit
    number, so the balance that `giveBack` writes is their sum. Both are read behind the two writes to the record's header. -/
theorem back_fits {a dest : UInt64} {u : Unit} {s t : SvmState} (h : giveBack a dest s = .ok u t) :
    ∃ v : SvmState, (v.readU64 (a + 72)).toNat + (v.readU64 (dest + 72)).toNat < 2 ^ 64 ∧
      t = (v.writeU64 (a + 72) 0).writeU64 (dest + 72) (v.readU64 (dest + 72) + v.readU64 (a + 72)) := by
  steps [giveBack, AccountView.lamports, AccountView.setLamports] at h
  obtain ⟨_, v, _, fits, rfl⟩ := h
  refine ⟨v, ?_, rfl⟩
  have l := UInt64.le_iff_toNat_le.mp (of_decide_eq_true fits)
  change (v.readU64 (a + 72)).toNat ≤ _ at l
  have top := (v.readU64 (dest + 72)).toNat_lt
  have e : (0xffffffffffffffff - v.readU64 (dest + 72)).toNat = 2 ^ 64 - 1 - (v.readU64 (dest + 72)).toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by show _ ≤ 2 ^ 64 - 1; omega))
  have l : (v.readU64 (a + 72)).toNat ≤ (0xffffffffffffffff - v.readU64 (dest + 72)).toNat := l
  omega

/-- A place that is in use is taken only if none was before it, and only for this market. -/
theorem taken {leg key index found x : UInt64} {s t : SvmState} (h : seePlace leg key index found s = .ok x t)
    (used : s.readU8 (leg + Leg.active) ≠ 0) :
    found = legCount ∧ x = index ∧ readPubkey s (leg + Leg.market) = readPubkey s key := by
  unfold seePlace at h
  obtain ⟨_, _, o, h⟩ := bind_ok.mp h
  obtain ⟨e, z⟩ := load8_ok.mp o
  rw [z, e] at h
  split at h
  · rename_i no; exact absurd (eq_of_beq no) used
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨e1, z1⟩ := (pubkeyEq_ok_iff ..).mp h1
  rw [z1] at h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  obtain ⟨c2, z2⟩ := require_ok.mp h2
  rw [z2] at h
  obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
  rw [e1, decide_eq_true_eq] at c2
  exact ⟨eq_of_beq (require_ok.mp h3).1, (pure_ok.mp h).1, c2⟩

theorem past {leg key index found x v : UInt64} {s t : SvmState} (n : v ≠ legCount) (h : seePlace leg key index found s = .ok x t)
    (e : found = v) : x = v := by
  rcases place_seen h with same | ⟨-, used⟩
  · exact same.trans e
  · exact absurd (e.symm.trans (taken h used).1) n

/-- **The pool's portfolio has at most one position.** If `poolPlace` accepts, every one of the eight places that is in use is the
    place that it returns, and is in the pool's market. -/
theorem one_place {block place : UInt64} {s t : SvmState} (h : poolPlace block s = .ok place t) (i : UInt64) (l : i.toNat < 8)
    (used : s.readU8 (legOf (acct s block Blk.portfolio) i + Leg.active) ≠ 0) :
    i = place ∧ readPubkey s (legOf (acct s block Blk.portfolio) i + Leg.market) = readPubkey s (acct s block Blk.market + 8) := by
  unfold poolPlace at h
  obtain ⟨_, _, o, h⟩ := bind_ok.mp h
  obtain ⟨z, e⟩ := LpRuns.acc_ok o
  rw [z, e] at h
  obtain ⟨_, _, o, h⟩ := bind_ok.mp h
  obtain ⟨z, e⟩ := LpRuns.acc_ok o
  rw [z, e] at h
  have zero : legOf (acct s block Blk.portfolio) 0 = AccountView.dataPtr (acct s block Blk.portfolio) + Pfl.legs := by
    unfold legOf; rw [UInt64.zero_mul, UInt64.add_zero]; rfl
  obtain ⟨_, _, h0, h⟩ := bind_ok.mp h; rw [reads h0] at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h; rw [reads h1] at h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h; rw [reads h2] at h
  obtain ⟨_, _, h3, h⟩ := bind_ok.mp h; rw [reads h3] at h
  obtain ⟨_, _, h4, h⟩ := bind_ok.mp h; rw [reads h4] at h
  obtain ⟨_, _, h5, h⟩ := bind_ok.mp h; rw [reads h5] at h
  obtain ⟨_, _, h6, h7⟩ := bind_ok.mp h
  rw [reads h6] at h7
  have which : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    simp only [← UInt64.toNat_inj]
    show i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨ i.toNat = 4 ∨ i.toNat = 5 ∨ i.toNat = 6 ∨ i.toNat = 7
    omega
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [zero] at used ⊢
    obtain ⟨-, x, k⟩ := taken h0 used
    have n : (0 : UInt64) ≠ legCount := by decide
    exact ⟨(past n h7 (past n h6 (past n h5 (past n h4 (past n h3 (past n h2 (past n h1 x))))))).symm, k⟩
  · obtain ⟨-, x, k⟩ := taken h1 used
    have n : (1 : UInt64) ≠ legCount := by decide
    exact ⟨(past n h7 (past n h6 (past n h5 (past n h4 (past n h3 (past n h2 x)))))).symm, k⟩
  · obtain ⟨-, x, k⟩ := taken h2 used
    have n : (2 : UInt64) ≠ legCount := by decide
    exact ⟨(past n h7 (past n h6 (past n h5 (past n h4 (past n h3 x))))).symm, k⟩
  · obtain ⟨-, x, k⟩ := taken h3 used
    have n : (3 : UInt64) ≠ legCount := by decide
    exact ⟨(past n h7 (past n h6 (past n h5 (past n h4 x)))).symm, k⟩
  · obtain ⟨-, x, k⟩ := taken h4 used
    have n : (4 : UInt64) ≠ legCount := by decide
    exact ⟨(past n h7 (past n h6 (past n h5 x))).symm, k⟩
  · obtain ⟨-, x, k⟩ := taken h5 used
    have n : (5 : UInt64) ≠ legCount := by decide
    exact ⟨(past n h7 (past n h6 x)).symm, k⟩
  · obtain ⟨-, x, k⟩ := taken h6 used
    exact ⟨(past (v := 6) (by decide) h7 x).symm, k⟩
  · obtain ⟨-, x, k⟩ := taken h7 used
    exact ⟨x.symm, k⟩

/-- **A new request stands at the canonical address** of the seeds in the block: the search succeeded, and the account has the key
    that it found. `w` is the state behind the search. -/
theorem canonical_ok {p n program target err : UInt64} {b : UInt8} {s t : SvmState} (h : canonicalBump p n program target err s = .ok b t) :
    ∃ seeds address bump w, decodeSignerSeedGroup s.mem (p + 32) n.toNat = some seeds ∧
      tryFindPda seeds (s.readBytes program 32) = some (address, bump) ∧
      w = (s.writeU8 (p + 224) bump).writeBytes (p + 176) address ∧ readPubkey w (target + 8) = readPubkey w (p + 176) := by
  unfold canonicalBump at h
  obtain ⟨rc, w, h1, h⟩ := bind_ok.mp h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  obtain ⟨c2, z2⟩ := require_ok.mp h2
  rw [z2] at h
  obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
  obtain ⟨e3, z3⟩ := (pubkeyEq_ok_iff ..).mp h3
  rw [z3] at h
  obtain ⟨_, _, h4, h⟩ := bind_ok.mp h
  have c4 := (require_ok.mp h4).1
  rw [e3, decide_eq_true_eq] at c4
  rw [eq_of_beq c2] at h1
  obtain ⟨seeds, address, bump, d, f, e⟩ := AddressSearch.search_found h1
  exact ⟨seeds, address, bump, w, d, f, e, c4⟩

/-- **The address that a reservation looks up is one that the search found**, from the seeds in its own block. -/
theorem pair_found {tag : UInt32} {key program out v : UInt64} {s t : SvmState} (h : findPair tag key program out s = .ok v t) :
    ∃ (p : UInt64) (x : SvmState) (seeds : List UInt8) (address : List UInt8) (bump : UInt8),
      decodeSignerSeedGroup x.mem (p + 16) 2 = some seeds ∧ tryFindPda seeds (x.readBytes program 32) = some (address, bump) := by
  unfold findPair at h
  obtain ⟨p, _, _, h⟩ := bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := bind_ok.mp h
  obtain ⟨_, x, _, h⟩ := bind_ok.mp h
  obtain ⟨rc, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨_, _, h2, _⟩ := bind_ok.mp h
  rw [eq_of_beq (require_ok.mp h2).1] at h1
  obtain ⟨seeds, address, bump, d, f, -⟩ := AddressSearch.search_found h1
  exact ⟨p, x, seeds, address, bump, d, f⟩

end PerpUpG0004.WrapperBounds
