-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import Percolator.Core.Audit.TradeWords
import MatcherProps

/-!
# With the market's ceiling as its own, the matcher has room for every close

In Core's words: what two portfolios hold on one side of a market is at most what the market counts there
(`same_side_within`). So where the market is within its ceiling and the pool's `maxOi` is that ceiling, a close is never
refused for its quantity, and one that adds to the pool is quoted whole (`close_has_room`). Core asks its ceiling only of
what both sides open, and a close opens nothing (`close_opens_nothing`).

That a market is within its ceiling is a condition here: Core asks it of every trade that opens
(`Percolator.Core.Audit.TradeText.Fill.Fits`), and that nothing else raises a side is not stated for every instruction.
-/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText (legsIn position Fill)

namespace PerpUpG0004.Matcher.Proofs
open Policy

/-- The contracts of a position, if it is on this side. -/
def onThis (side : UInt8) (m : Rec.Market) (l : Rec.Leg) : Nat := if l.side = side then contracts l m else 0

theorem this_bounds (side : UInt8) (m : Rec.Market) (S U : Nat)
    (is : ∀ l : Rec.Leg, l.side = side → (sideContracts l m).toNat = S ∧ (sideUnits l m).toNat = U) (l : Rec.Leg) :
    onThis side m l * U ≤ units side l * S ∧ onThis side m l ≤ units side l := by
  unfold onThis units
  split
  · next here =>
    obtain ⟨s, u⟩ := is l here
    unfold contracts
    split
    · next le =>
      have le := UInt64.le_iff_toNat_le.mp le
      rw [s, u] at le
      exact ⟨Nat.mul_le_mul_left _ le, Nat.le_refl _⟩
    · next gt =>
      have gt := mt UInt64.le_iff_toNat_le.mpr gt
      rw [s, u] at gt
      rw [s, u]
      refine ⟨Nat.div_mul_le_self _ _, Nat.div_le_of_le_mul ?_⟩
      rw [Nat.mul_comm U]
      exact Nat.mul_le_mul_left _ (by omega)
  · exact ⟨by omega, Nat.le_refl _⟩

theorem this_sum (side : UInt8) (m : Rec.Market) (S U : Nat)
    (is : ∀ l : Rec.Leg, l.side = side → (sideContracts l m).toNat = S ∧ (sideUnits l m).toNat = U) (ls : List Rec.Leg) :
    (ls.map (onThis side m)).sum * U ≤ (ls.map (units side)).sum * S ∧
      (ls.map (onThis side m)).sum ≤ (ls.map (units side)).sum := by
  induction ls with
  | nil => exact ⟨by simp, Nat.le_refl _⟩
  | cons l rest ih =>
    have one := this_bounds side m S U is l
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    omega

theorem position_split (m : Rec.Market) (ls : List Rec.Leg) :
    (ls.map fun l => if l.side = SIDE_LONG then (contracts l m : Int)
      else if l.side = SIDE_SHORT then -(contracts l m : Int) else 0).sum =
        ((ls.map (onThis SIDE_LONG m)).sum : Int) - ((ls.map (onThis SIDE_SHORT m)).sum : Int) := by
  induction ls with
  | nil => rfl
  | cons l rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have apart : SIDE_LONG ≠ SIDE_SHORT := by decide
    unfold onThis
    by_cases long : l.side = SIDE_LONG
    · have no : ¬ l.side = SIDE_SHORT := fun h => apart (long.symm.trans h)
      rw [ite_eq_left long, ite_eq_left long, ite_eq_right no]
      omega
    · rw [ite_eq_right long, ite_eq_right long]
      split <;> omega

theorem two_fit {A B a b S U : Nat} (one : A * U ≤ a * S ∧ A ≤ a) (two : B * U ≤ b * S ∧ B ≤ b) (sum : a + b ≤ U) :
    A + B ≤ S := by
  rcases Nat.eq_zero_or_pos U with zero | some_
  · omega
  · have whole : (A + B) * U ≤ S * U := by
      have := Nat.mul_le_mul_right S sum
      have e1 : (A + B) * U = A * U + B * U := Nat.add_mul _ _ _
      have e2 : (a + b) * S = a * S + b * S := Nat.add_mul _ _ _
      have e3 : U * S = S * U := Nat.mul_comm _ _
      omega
    exact Nat.le_of_mul_le_mul_right whole some_

/-- **Two portfolios on one side hold together at most what the market counts there**, also on a side that a liquidation
has cut. -/
theorem same_side_within {c : Chain} {pid dex k p t : Pubkey} (sane : Sane c pid dex) (one : PortfolioOf c pid dex p)
    (two : PortfolioOf c pid dex t) (apart : p ≠ t) (market : MarketOf c pid dex k) :
    (0 ≤ position c p k → 0 ≤ position c t k →
      position c p k + position c t k ≤ ((marketAt c k).oiLong.toNat : Int)) ∧
    (position c p k ≤ 0 → position c t k ≤ 0 →
      -(position c p k) + -(position c t k) ≤ ((marketAt c k).oiShort.toNat : Int)) := by
  have held := sane.1 [p, t] (by simp [apart]) (by simp [one, two]) k market
  dsimp only at held
  obtain ⟨long, short, _⟩ := held
  unfold heldIn at long short
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at long short
  have isLong : ∀ l : Rec.Leg, l.side = SIDE_LONG → (sideContracts l (marketAt c k)).toNat = (marketAt c k).oiLong.toNat ∧
      (sideUnits l (marketAt c k)).toNat = (marketAt c k).rawBasisLong.toNat := by
    intro l h
    unfold sideContracts sideUnits
    rw [h]
    exact ⟨rfl, rfl⟩
  have isShort : ∀ l : Rec.Leg, l.side = SIDE_SHORT → (sideContracts l (marketAt c k)).toNat = (marketAt c k).oiShort.toNat ∧
      (sideUnits l (marketAt c k)).toNat = (marketAt c k).rawBasisShort.toNat := by
    intro l h
    unfold sideContracts sideUnits
    rw [h]
    exact ⟨rfl, rfl⟩
  have L := two_fit (this_sum _ _ _ _ isLong (legsIn c p k)) (this_sum _ _ _ _ isLong (legsIn c t k)) long
  have S := two_fit (this_sum _ _ _ _ isShort (legsIn c p k)) (this_sum _ _ _ _ isShort (legsIn c t k)) short
  have ep : position c p k = _ := position_split (marketAt c k) (legsIn c p k)
  have et : position c t k = _ := position_split (marketAt c k) (legsIn c t k)
  rw [ep, et]
  constructor <;> intros <;> omega

/-- The row describes the pool's position as Core sends it: its contracts and its side. -/
structure RowOfPool (a : Ask) (held : Int) : Prop where
  contracts : a.makerContracts.toNat = held.natAbs
  long : a.makerSide = 1 ↔ 0 < held
  short : a.makerSide = 2 ↔ held < 0

/-- **No close is refused for its quantity.** The pool `p` and the trader `t` hold positions in a market that is within
its ceiling, and the pool's `maxOi` is that ceiling. The trader closes: buys at most what it is short, or sells at most
what it is long. Then the matcher never answers that nothing is left, and where the close adds to the pool it is quoted
whole if it is quoted. Its price can still be old, not checked, or not fit. -/
theorem close_has_room (s : Pool) (a : Ask) (f : SettingsFit s) (v : Valid a) {c : Chain} {pid dex k p t : Pubkey}
    (sane : Sane c pid dex) (pool : PortfolioOf c pid dex p) (trader : PortfolioOf c pid dex t) (apart : p ≠ t)
    (market : MarketOf c pid dex k) (same : s.maxOi = (marketAt c k).maxOi)
    (within : (marketAt c k).oiLong ≤ (marketAt c k).maxOi ∧ (marketAt c k).oiShort ≤ (marketAt c k).maxOi)
    (row : RowOfPool a (position c p k))
    (closes : if a.takerBuys ≠ 0 then (a.qty.toNat : Int) ≤ -(position c t k) else (a.qty.toNat : Int) ≤ position c t k) :
    (quote s a).eval ≠ .error PErr.oiLimitExceeded ∧
      (¬ Reduces a → ∀ r, (quote s a).eval = .ok r → r.qty = a.qty) := by
  by_cases red : Reduces a
  · refine ⟨fun refused => ?_, fun adds => absurd red adds⟩
    have some_ := red.1
    rcases quote_refuses_only_age_check_room_or_price s a f v _ refused with
      ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, empty⟩ | ⟨e, _⟩ | ⟨e, _⟩
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · unfold roomN at empty
      rw [ite_eq_left red] at empty
      exact some_ empty
    · exact absurd e (by decide)
    · exact absurd e (by decide)
  · obtain ⟨longs, shorts⟩ := same_side_within sane pool trader apart market
    have most := UInt64.le_iff_toNat_le.mp within.1
    have least := UInt64.le_iff_toNat_le.mp within.2
    have held := row.contracts
    have fits : a.makerContracts.toNat + a.qty.toNat ≤ s.maxOi.toNat := by
      rw [same]
      by_cases buys : a.takerBuys ≠ 0
      · rw [ite_eq_left buys] at closes
        have side : position c p k ≤ 0 := by
          refine Int.not_lt.mp fun up => red ⟨by omega, .inl ⟨row.long.mpr up, buys⟩⟩
        have := shorts side (by omega)
        omega
      · rw [ite_eq_right buys] at closes
        have side : 0 ≤ position c p k := by
          refine Int.not_lt.mp fun down => red ⟨by omega, .inr ⟨row.short.mpr down, Decidable.not_not.mp buys⟩⟩
        have := longs side (by omega)
        omega
    obtain ⟨whole, notFull⟩ := fitting_is_quoted_whole s a f v red fits
    exact ⟨notFull, fun _ => whole⟩

/-- **A close opens nothing in Core**: where one of the two traders holds the whole quantity on the other side, both open
0 contracts, so the market's ceiling and the program's limits, which `Fits` asks of what both open, are not asked. -/
theorem close_opens_nothing (f : Fill) (c : Chain)
    (closes : (f.qty : Int) ≤ position c f.seller f.market ∨ (f.qty : Int) ≤ -(position c f.buyer f.market)) :
    f.bothOpen c = 0 := by
  unfold Fill.bothOpen Fill.handedOver Fill.bothClose
  omega

end PerpUpG0004.Matcher.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "PerpUpG0004.Matcher.Proofs."
