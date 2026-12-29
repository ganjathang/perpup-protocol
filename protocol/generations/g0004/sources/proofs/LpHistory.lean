/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The history of a pool: any number of steps, in any order, each an accepted run of a proved instruction, or something that
  other programs do. After any of them the pool is still the same pool: its account belongs to the Wrapper and has the length and
  the mark of a pool, the keys that it records are those from the beginning, the three words that nothing uses are zero, and its
  release escrow is a token account of the pool with at least the balance that it had. No instruction of the Wrapper writes
  that escrow (`passing_quiet`, `founding_kept`, `passing_beside`); only what other programs do can change its balance.

  What the runtime guarantees is written into the steps, one field each, with its source. That no instruction writes the release
  escrow is derived from the keys and authorities that the programs check (`LpKeys`), from the escrow's own authority (`Till`), and
  from the premise that neither the pool nor its escrow signs (`Mute`). For three accounts of `Graduate` it is assumed
  (`Founding.apart`).

  The steps are `SettleFees`, `ClaimFees`, `CollectLpRequest`, `CancelLpRequest`, `RedeemResolved`, `RecoverOrphan`,
  `RequestDeposit`, `RequestRedeem` and `ExecuteLpRequest`, on this pool and on another, `Graduate`, which creates another pool,
  `ReserveMarket`, which creates a market for any curve, `Identity`, which has no account, and `AssertPortfolio`, which only
  reads. An instruction on another pool leaves both accounts alone if the other pool's record names neither (`Elsewhere`).

  Nothing is said here of the money of the pool: what an execution pays and what stays owed is the subject of the statements about
  each instruction, and no statement adds up over several of them.

  The history of a pool begins behind its own `Graduate`, with the state that the Verifier accepts (`Graduated`, `Fresh`). That
  `Graduate` is no step of it: a `Graduate` in the history finds the pool there and creates another one.
-/
import PerpUpG0004.LpHistoryQuiet

set_option autoImplicit false

namespace PerpUpG0004.LpHistory

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps (tokenProgram)
open PerpUpG0004.LpAccounts (role nameOf held)
open PerpUpG0004.LpStored
open PerpUpG0004.CallRules (KeyApart)

/-! ### The beginning -/

/-- A new pool: the three words that nothing uses are zero, and its release escrow has Token ownership and length and the pool as
    authority (`Till`). -/
structure Fresh (W P E : Pubkey) (B : Bank) : Prop where
  pool : PoolOf W E (B P)
  zero : ∀ o ∈ reserved, (B P).word o = 0
  till : Till P (B E)

/-- What the Verifier has accepted of a new pool, by the four checks of its graduation that say something of its record and its
    release escrow. `a`, `b`, `c` and `d` are the states in which they ran, one after the other in one instruction; each shows the
    pool, account 2, or the release escrow, account 12, as it is stored. -/
structure Graduated (W P E : Pubkey) (B : Bank) (a b c d : SvmState) (arr data wrapper mint authority errors : UInt64) : Prop where
  record : ∃ t, Verifier.poolRecord (role a arr 2) wrapper a = .ok (role a arr 2 + 88) t
  id : readPubkey a wrapper = W
  shown : image a (role a arr 2) = B P
  keys : ∃ u t, Verifier.checkPoolKeys arr (role b arr 2 + 88) data b = .ok u t
  names : image b (role b arr 2) = B P ∧ nameOf b arr 12 = E
  /-- The release escrow, account 12, is none of the other accounts of the pool: market, portfolio, deposit escrow, share escrow and
      fee escrow. The Verifier refuses a list in which an account is repeated (`collect`), before these checks. -/
  apart : KeyApart b arr 12 [5, 6, 10, 11, 13]
  /-- Nor is it the share mint that the Curve names. The Verifier does not compare the two. The Curve creates the mint, and the
      release escrow is an address of the Wrapper. -/
  shares : readPubkey b (data + Verifier.Dat.shareMint) ≠ E
  zeros : ∃ u t, Verifier.checkPoolZeros (role c arr 2 + 88) c = .ok u t
  still : image c (role c arr 2) = B P
  escrow : ∃ u t, Verifier.checkEscrow (role d arr 12) mint authority errors d = .ok u t
  till : image d (role d arr 12) = B E
  /-- The authority that the check asks for is the key of the pool. -/
  owner : readPubkey d authority = P

/-- **A graduated pool is a fresh one.** -/
theorem graduated_fresh {W P E : Pubkey} {B : Bank} {a b c d : SvmState} {arr data wrapper mint authority errors : UInt64}
    (h : Graduated W P E B a b c d arr data wrapper mint authority errors) : Fresh W P E B := by
  obtain ⟨_, r⟩ := h.record
  obtain ⟨_, _, k⟩ := h.keys
  obtain ⟨_, _, z⟩ := h.zeros
  obtain ⟨_, _, e⟩ := h.escrow
  obtain ⟨-, own, size, mark⟩ := LpStart.record_ok r
  obtain ⟨z1, z2, z3⟩ := LpStart.zeros_ok z
  obtain ⟨e1, e2, e3, -⟩ := LpStart.escrow_ok e
  obtain ⟨k0, k1, k2, k3, k4, k5, k6⟩ := LpStart.keys_ok k
  have at_ {x : SvmState} (i : image x (role x arr 2) = B P) : x.readU64 (role x arr 2 + 80) = poolSize := by
    have q := (congrArg Stored.size (i.trans h.shown.symm)).trans size
    exact q
  have name : (B P).name Pool.releaseEscrow = E := by
    rw [← h.names.1, image_name (at_ h.names.1) (by decide) (by decide)]
    exact k0.trans h.names.2
  have others : ∀ o ∈ recorded, (B P).name o ≠ E := fun o m => by
    have low := recorded_low m
    have z : poolSize.toNat = 640 := rfl
    rw [← h.names.1, image_name (at_ h.names.1) (by omega) (by omega)]
    have a (i : UInt64) (m : i ∈ [(5 : UInt64), 6, 10, 11, 13]) : nameOf b arr i ≠ E := fun q =>
      h.apart i m (h.names.2.trans q.symm)
    simp only [recorded, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [k1]; exact h.shares
    · rw [k2]; exact a 5 (by simp)
    · rw [k3]; exact a 6 (by simp)
    · rw [k4]; exact a 13 (by simp)
    · rw [k5]; exact a 10 (by simp)
    · rw [k6]; exact a 11 (by simp)
  have word {o : UInt64} (l : o.toNat + 8 ≤ 640) : (B P).word o = c.readU64 (role c arr 2 + 88 + o) := by
    rw [← h.still]; exact image_word (at_ h.still) l (by omega)
  refine ⟨⟨?_, ?_, ?_, name, others⟩, fun o m => ?_, ?_⟩
  · rw [← h.shown]; exact own.trans h.id
  · rw [← h.shown]; exact size
  · rw [← h.shown]; exact (image_mark size (by decide)).trans mark
  · simp only [reserved, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact (word (by decide)).trans z1
    · exact (word (by decide)).trans z2
    · exact (word (by decide)).trans z3
  · rw [← h.till]; exact ⟨e1, e2, (image_name e2 (by decide) (by decide)).trans (e3.trans h.owner)⟩

/-! ### After any history -/

section
variable {W P E : Pubkey} {A B : Bank}

/-- **The pool stays the pool.** From any beginning in which `P` is a pool with the release escrow `E`, any history leaves it one, with
    the same recorded keys and the same three reserved words, and the balance of the escrow does not fall. -/
theorem history_quiet (ne : W ≠ tokenProgram) (far : Distinct P E) (pool : PoolOf W E (A P)) (till : Till P (A E))
    (h : History W P E A B) : Quiet W P E A B := by
  induction h with
  | refl => exact .same pool till rfl rfl
  | step _ x ih => exact ih.trans (step_quiet ne far ih.pool ih.till x)

/-- **A new pool stays as the Verifier has accepted it**: after any history its reserved words are still zero, and its record names the
    same accounts as at the beginning. -/
theorem fresh_stays (ne : W ≠ tokenProgram) (far : Distinct P E) (start : Fresh W P E A) (h : History W P E A B) :
    Fresh W P E B ∧ ∀ o ∈ recorded, (B P).name o = (A P).name o := by
  have q := history_quiet ne far start.pool start.till h
  exact ⟨⟨q.pool, fun o m => (q.words o m).trans (start.zero o m), q.till⟩, q.names⟩
end

end PerpUpG0004.LpHistory
