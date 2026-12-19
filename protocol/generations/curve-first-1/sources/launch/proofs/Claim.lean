/-
  SPDX-License-Identifier: Apache-2.0
  Claim (opcode 7): pro-rata redemption of the curve's vault receipt.

  `claimBurn` (level (M)) is the number of Vault shares a claim of `amount` LP shares redeems. `handleClaim_burn`
  (level (S), about `handleClaim` of Launch.lean under lean-svm 3a065765 source semantics) proves that every
  successful claim passed its dust guard on `claimBurn` of the values it read in the entry state, and that the
  amount, flag and pending-request guards held; it does not identify the burn passed to the Vault or the final
  receipt. Claim sequence results (`claimStep`, `claimAll`) concern a model that assumes exact receipt and
  LP-supply decrements; no handler-to-model transition equation is proved. What the Vault pays is not modelled.
-/
import PerpUpCurveFirst.LaunchProofs.Common

set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000

namespace PerpUpCurveFirst.LaunchProofs.Claim

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel PerpUpCurveFirst.Launch PerpUpCurveFirst.LaunchTerms

/-- Vault shares redeemed for `amount` of `supply` LP shares when the curve's receipt holds `held` Vault shares:
    everything left for the last outstanding shares, else `floor(amount * held / supply)`. -/
def claimBurn (amount supply held : Nat) : Nat := if amount = supply then held else amount * held / supply

/-- **Rounding against the claimant.** A claim that is not the last never redeems more than its exact pro-rata
    share `amount * held / supply`. -/
theorem claimBurn_le_exact {amount supply held : Nat} (h : amount ≠ supply) :
    claimBurn amount supply held * supply ≤ amount * held := by
  unfold claimBurn; simp only [h, ↓reduceIte]; exact Nat.div_mul_le_self _ _

/-- **Last-claimant sweep.** The last outstanding shares redeem the whole remaining receipt. -/
theorem claimBurn_last (supply held : Nat) : claimBurn supply supply held = held := by simp [claimBurn]

/-- **Remaining holders never lose to rounding.** After a valid claim (`amount ≤ supply`) the receipt per
    remaining LP share is at least what it was: `held * (supply - amount) ≤ (held - burn) * supply`. -/
theorem claim_ratio_monotone {amount supply held : Nat} (ha : amount ≤ supply) :
    held * (supply - amount) ≤ (held - claimBurn amount supply held) * supply := by
  by_cases h : amount = supply
  · subst h; simp
  · have hb := claimBurn_le_exact (held := held) h
    have e1 : held * (supply - amount) = held * supply - held * amount := Nat.mul_sub _ _ _
    have e2 : (held - claimBurn amount supply held) * supply =
        held * supply - claimBurn amount supply held * supply := Nat.sub_mul _ _ _
    have e3 : amount * held = held * amount := Nat.mul_comm _ _
    omega

/-- One claim in the model (modelling assumption, not a hypothesis of any source theorem): the receipt falls by
    exactly the shares burned and the LP supply by exactly `amount`. State: `(supply, held)`. -/
def claimStep (st : Nat × Nat) (amount : Nat) : Nat × Nat := (st.1 - amount, st.2 - claimBurn amount st.1 st.2)

/-- Claims in sequence; an invalid amount (`0` or above the supply) is refused and skipped. Returns the final
    state and the total Vault shares redeemed. -/
def claimAll : Nat × Nat → List Nat → (Nat × Nat) × Nat
  | st, [] => (st, 0)
  | st, a :: xs =>
    if 0 < a ∧ a ≤ st.1 then
      let r := claimAll (claimStep st a) xs
      (r.1, claimBurn a st.1 st.2 + r.2)
    else claimAll st xs

theorem claimBurn_le_held {amount supply held : Nat} (ha : amount ≤ supply) :
    claimBurn amount supply held ≤ held := by
  unfold claimBurn
  split
  · exact Nat.le_refl _
  · rename_i h
    have hs : 0 < supply := by omega
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ ha)

/-- **Claims never exceed the receipt (model).** In the `claimStep` model, any sequence of claims redeems in total
    at most the receipt's Vault shares, and redeemed plus remaining equals the starting receipt (with
    `claimBurn_last`, the claim that takes the last LP shares empties it). -/
theorem claimAll_covered (xs : List Nat) : ∀ st : Nat × Nat,
    (claimAll st xs).2 + (claimAll st xs).1.2 = st.2 ∧ (claimAll st xs).2 ≤ st.2 := by
  induction xs with
  | nil => intro st; simp [claimAll]
  | cons a xs ih =>
    intro st
    unfold claimAll
    split
    · rename_i hv
      have hb := claimBurn_le_held (held := st.2) hv.2
      obtain ⟨e, -⟩ := ih (claimStep st a)
      have h2 : (claimStep st a).2 = st.2 - claimBurn a st.1 st.2 := rfl
      rw [h2] at e
      exact ⟨by simp only []; omega, by simp only []; omega⟩
    · exact ih st

/-- **Claim, handler level (S).** A successful `handleClaim` (slots: 0 holder, 2 share mint, 7 receipt; data
    `[7, shares, minimumQuote, flags]`) had `0 < amount ≤ supply`, flags at most 1, found no pending withdrawal
    on the curve receipt, and passed the dust rule on exactly `claimBurn amount supply held` (`held` = the
    receipt's Vault shares): `claimBurn > 0` or flag bit 0 set. The burn the program computes and passes to the
    Vault is this value (the guard is evaluated on it); every value is read in the entry state. Assumptions:
    `StackOk`; the instruction data and the receipt's pending field lie in the input region. -/
theorem handleClaim_burn {arr data program : Ptr} {n : UInt64} {s t : SvmState} (hS : StackOk s)
    (hd : InInput data 18)
    (hp : InInput (s.readU64 (arr + 56) + (ABI.accDataOffset + RECEIPT_PENDING)) 8)
    (run : (launch% handleClaim) arr n data program s = .ok () t) :
    let amount := (s.readU64 (data + 1)).toNat
    let supply := (s.readU64 (s.readU64 (arr + 16) + (ABI.accDataOffset + 36))).toNat
    let held := (s.readU64 (s.readU64 (arr + 56) + (ABI.accDataOffset + RECEIPT_SHARES))).toNat
    let flags := s.readU8 (data + 17)
    0 < amount ∧ amount ≤ supply ∧ flags ≤ CLAIM_FLAG_ACCEPT_ZERO ∧
    (0 < claimBurn amount supply held ∨ flags = CLAIM_FLAG_ACCEPT_ZERO) ∧
    s.readU64 (s.readU64 (arr + 56) + (ABI.accDataOffset + RECEIPT_PENDING)) = 0 := by
  have room : MathSpecs.StackRoom s 8 := ⟨by have := hS.1; omega, hS.2⟩
  have hf : InInput (data + 17) 1 := by simpa using hd.sub 17 1 (by decide) (by decide)
  launch_unfold handleClaim at run
  launch_flatten at run
  obtain ⟨-, c, hc, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hamt, run⟩ := run
  simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
    UInt64.toNat_zero] at hamt
  rcases run with ⟨hlast, hfl, hdust, hpend, -⟩ | ⟨hlast, burn, s1, hb, hfl, hdust, hpend, -⟩
  · simp only [beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, gt_iff_lt, UInt64.lt_iff_toNat_lt,
      UInt64.toNat_zero] at hlast hfl hdust hpend
    have hl : (s.readU64 (data + 1)).toNat = (s.readU64 (s.readU64 (arr + 16) + (ABI.accDataOffset + 36))).toNat :=
      by rw [hlast]
    refine ⟨hamt.1, hamt.2, hfl, ?_, hpend⟩
    simp only [claimBurn, hl, ↓reduceIte]; exact hdust
  · obtain ⟨hbv, -, hag, -⟩ := mulDiv64_run room hb
    rw [hag.readU8 hf] at hfl hdust
    rw [hag.readU64 hp] at hpend
    simp only [beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, gt_iff_lt, UInt64.lt_iff_toNat_lt,
      UInt64.toNat_zero] at hlast hfl hdust hpend
    have hl : (s.readU64 (data + 1)).toNat ≠ (s.readU64 (s.readU64 (arr + 16) + (ABI.accDataOffset + 36))).toNat :=
      fun h => hlast (UInt64.toNat_inj.mp h)
    refine ⟨hamt.1, hamt.2, hfl, ?_, hpend⟩
    simp only [claimBurn, hl, ↓reduceIte]
    rw [← hbv]; exact hdust

instance marketClosed_pure (m : Ptr) : PureOp ((launch% marketClosed) m) :=
  ⟨by launch_unfold_goal marketClosed; exact PureOp.pureM⟩

/-- **Claim settlement (S, rounds four and five).** Slot 15's key matches the stored market; from an existential
    computation state, `marketClosed` succeeds, and either reports closed or a successful `cpiSettleFees` execution
    exists. Actual execution ordering, settlement effects, redemption pricing and closed-implies-no-crank are not
    stated. Assumptions: `StackOk`, and the account array lies at or above the stack pointer. -/
theorem handleClaim_settlement {arr data program : Ptr} {n : UInt64} {s t : SvmState}
    (hS : StackOk s) (harr : s.stackSp.toNat ≤ arr.toNat ∧ arr.toNat + 224 < 2 ^ 64)
    (run : (launch% handleClaim) arr n data program s = .ok () t) :
    readPubkey s (AccountView.keyPtr (s.readU64 (arr + 120))) =
      readPubkey s (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_MARKET) ∧
    ∃ s1 closed, (s1 = s ∨ ∃ burn, Math.mulDiv64 (s.readU64 (data + 1))
        (s.readU64 (s.readU64 (arr + 56) + (ABI.accDataOffset + RECEIPT_SHARES)))
        (s.readU64 (s.readU64 (arr + 16) + (ABI.accDataOffset + 36))) s = .ok burn s1) ∧
      (launch% marketClosed) (s.readU64 (arr + 120)) s1 = .ok closed s1 ∧
      (closed = true ∨
        ∃ u, (launch% cpiSettleFees) arr (AccountView.dataPtr (s.readU64 (arr + 8))) s1 = .ok () u) := by
  launch_unfold handleClaim at run
  launch_flatten at run
  obtain ⟨-, c, hc, -, _, -, _, hmk, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, -, run⟩ := run
  obtain ⟨-, rfl, -, -⟩ := loadCurve_spec hc
  have hkey := hmk
  launch_unfold sameKey at hkey
  launch_flatten at hkey
  refine ⟨by simpa using hkey, ?_⟩
  rcases run with ⟨-, -, -, -, closed, hcl, hr⟩ | ⟨-, burn, s1, hb, -, -, -, closed, hcl, hr⟩
  · refine ⟨s, closed, Or.inl rfl, hcl, ?_⟩
    rcases hr with ⟨-, _, u, hs, -⟩ | ⟨hn, -⟩
    · exact Or.inr ⟨u, hs⟩
    · exact Or.inl (by simpa using hn)
  · have hm : s1.readU64 (arr + 120) = s.readU64 (arr + 120) := by
      obtain ⟨-, -, -, hfr⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ (by have := hS.1; omega) hb
      have e : (arr + 120).toNat = arr.toNat + 120 := by
        rw [u64_add_toNat_noWrap (by simp; omega)]; simp
      exact readU64_eq_of_memEqRange (by omega) fun x hx => hfr x (Or.inr (by
        unfold inSpan at hx; rw [UInt64.le_iff_toNat_le]; omega))
    rw [hm] at hcl
    refine ⟨s1, closed, Or.inr ⟨burn, hb⟩, hcl, ?_⟩
    rcases hr with ⟨-, _, u, hs, -⟩ | ⟨hn, -⟩
    · exact Or.inr ⟨u, hs⟩
    · exact Or.inl (by simpa using hn)

end PerpUpCurveFirst.LaunchProofs.Claim
