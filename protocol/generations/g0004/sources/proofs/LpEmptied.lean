/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A pool without a share stays without one: in the transition model of the pool accounting, by every step and by every
  run. The model's limits are those LpModel.lean states. MintProofs.lean is about the program.
-/
import PerpUpG0004.LpModel

set_option autoImplicit false

namespace PerpUpG0004.LpEmptied

open PerpUpG0004.LpModel

theorem nothing_minted_at (amount minOut equity profit counted : Nat) : mintedAt amount minOut 0 equity profit counted = 0 := by
  refine Classical.byContradiction fun h => ?_
  obtain ⟨-, e⟩ := mintedAt_some h
  rw [e] at h
  exact absurd (minted_bounds h).1 (Nat.lt_irrefl 0)

/-- A request that is executed against a pool without a share gives its asset back or burns nothing. -/
theorem empty_redemption {s : State} (h : Inv s) {r : Request} (mem : r ∈ s.requests) (pend : r.pending = true)
    (redeem : r.deposit = false) (zero : s.total = 0) (quoteOk sharesOk : Bool) :
    (executeRedemption (LpModel.settleFees s) r quoteOk sharesOk).total = 0 := by
  have p := (part_le h mem pend).2
  simp only [redeem, Bool.false_eq_true, ite_false] at p
  have a := h.shareEscrow
  have b := h.supply
  unfold State.total at zero ⊢
  unfold executeRedemption
  split
  · simp only [giveBack, redeem, Bool.false_eq_true, ite_false, finish, LpModel.settleFees]; omega
  · simp only [finish, LpModel.settleFees]; omega

/-- **No step creates a share in a pool that counts none.** -/
theorem empty_stays_empty {s t : State} (h : Inv s) (zero : s.total = 0) (a : Action) (e : step s a = some t) : t.total = 0 := by
  have given : ∀ (u : State) (r : Request) (ok : Bool), u.total = 0 → (giveBack u r ok).total = 0 := by
    intro u r ok z
    unfold giveBack
    split <;> simpa [finish, State.total] using z
  have fees : (LpModel.settleFees s).total = 0 := zero
  cases a with
  | market free margin initial profit fees buffer => simp only [step] at e; split at e <;> cases e; exact zero
  | windDown => simp only [step] at e; split at e <;> cases e; exact zero
  | resolve => simp only [step] at e; split at e <;> cases e; exact zero
  | sweep c fees => simp only [step] at e; split at e <;> cases e; exact zero
  | donate d m l f => simp only [step] at e; split at e <;> cases e; exact zero
  | request r => simp only [step] at e; split at e <;> cases e; exact zero
  | execute id evidence age quoteOk sharesOk =>
    simp only [step] at e
    split at e
    · cases e
    · rename_i r found
      split at e
      · cases e
      · rename_i pending
        have mem := (find_some found).1
        have pend : r.pending = true := by simpa using pending
        split at e
        · split at e
          · cases e
          · split at e
            · cases e
              have none : mintedFor (LpModel.settleFees s) r = 0 := by
                unfold mintedFor; rw [fees]; exact nothing_minted_at ..
              simp only [executeDeposit, none, ite_true]
              exact given _ _ _ fees
            · rename_i redeem
              cases e
              exact empty_redemption h mem pend (by simpa using redeem) zero _ _
        · cases e; exact given _ _ _ zero
  | cancel id qualifies interrupted owner armed age ok =>
    simp only [step] at e
    split at e
    · cases e
    · split at e <;> cases e
      exact given _ _ _ zero
  | collectRequest id caller =>
    simp only [step] at e
    split at e
    · cases e
    · split at e <;> cases e
      exact zero
  | settleLocked o =>
    have cohort : ∀ u : State, settleCohort (LpModel.settleFees s) = some u → u.total = 0 := by
      intro u c
      unfold settleCohort at c
      split at c <;> cases c
      unfold State.total at zero ⊢
      simp only [LpModel.settleFees]; omega
    simp only [step] at e
    split at e
    · cases e
    · split at e
      · cases e
      · exact cohort _ e
    · split at e
      · exact cohort _ e
      · cases e
  | collectLocked holder index =>
    simp only [step] at e
    split at e
    · cases e
    · split at e <;> cases e
      exact zero
  | settleFees => simp only [step] at e; cases e; exact fees
  | claimFees => simp only [step] at e; split at e <;> cases e; exact zero
  | redeemResolved n =>
    simp only [step] at e; split at e <;> cases e
    unfold State.total at zero ⊢
    simp only [LpModel.settleFees]; omega
  | recoverOrphan =>
    simp only [step] at e
    split at e
    · split at e <;> cases e
      exact zero
    · cases e
  | outsideBurn n =>
    simp only [step] at e; split at e <;> cases e
    unfold State.total at zero ⊢
    simp only; omega
  | outsideDeposit n => simp only [step] at e; cases e; exact zero

theorem empty_runs_empty {s t : State} (h : Inv s) (zero : s.total = 0) (l : List Action) (e : run s l = some t) : t.total = 0 := by
  induction l generalizing s with
  | nil => cases e; exact zero
  | cons a rest ih =>
    obtain ⟨u, h1, h2⟩ := run_cons e
    exact ih (step_inv h a h1) (empty_stays_empty h zero a h1) h2

end PerpUpG0004.LpEmptied
