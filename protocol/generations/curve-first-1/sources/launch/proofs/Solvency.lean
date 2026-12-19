/-
  SPDX-License-Identifier: Apache-2.0
  Solvency of the curve.

  The handlers do not factor through a pure state-transition function; their effect on the curve is stated by
  `Sell.handleSell_spec` and `BuyLink.buyCore_spec`. This file defines the pure transitions `sellStep` and
  `buyStep` (level (M)) and proves the link equations `sell_link` and `buy_link`: every successful `handleSell`
  and `buyCore` run moves the curve's tracked values (reserve, virtual quote, virtual shares, share supply,
  escrow balance) exactly as `sellStep` and `buyStep` do. The model invariant covers buyStep, sellStep, supply
  reduction and escrow donation before graduation; conditional source preservation covers buyCore and
  handleSell (`inv_after_*`). It is not a whole-program invariant: Graduate (which moves the escrow into the
  Vault and leaves the reserve field) and Claim are outside it, as are Open (`opened` is not linked to
  handleOpen), external burns and donations (no source refinement).

  `buy_link` assumes `TokenNoWrap`: escrow balance plus spend and supply plus shares minted stay below 2^64
  (true for any SPL token, whose balances are bounded by its u64 mint supply; the program itself compares these
  sums in wrapping arithmetic). Outside effects modelled: a holder burning shares directly with the Token program
  (`externalBurn`) and a transfer into the escrow (`donate`).
-/
import PerpUpCurveFirst.LaunchProofs.Sell
import PerpUpCurveFirst.LaunchProofs.BuyLink

namespace PerpUpCurveFirst.LaunchProofs.Solvency

open LeanSVM LeanSVM.Verify PerpUpCurveFirst.Launch PerpUpCurveFirst.LaunchTerms
open PerpUpCurveFirst.LaunchProofs.Arith

/-- Tracked curve values. -/
structure Curve where
  reserve : Nat
  vq : Nat
  vs : Nat
  supply : Nat
  escrow : Nat
deriving DecidableEq

/-- Virtual quote and virtual shares at Open (LaunchTerms `VIRTUAL_QUOTE`, `VIRTUAL_SHARES`; see `Arith.terms_values`). -/
local notation "VQ0" => (9500000000 : Nat)
local notation "VS0" => (2000000000000 : Nat)

/-- **Solvency invariant.** The virtual quote is the opening virtual quote plus the reserve; the pool satisfies
    `VQ0 * (vs + supply) ≤ vq * vs` (constant product never falls below its opening level for the outstanding
    supply); the escrow balance covers the reserve; the virtual shares stay positive. -/
def Inv (c : Curve) : Prop :=
  c.vq = VQ0 + c.reserve ∧ VQ0 * (c.vs + c.supply) ≤ c.vq * c.vs ∧ c.reserve ≤ c.escrow ∧ 0 < c.vs

/-- The curve right after Open: empty reserve, opening virtual pool, a fresh mint and a fresh escrow. -/
def opened : Curve := ⟨0, VQ0, VS0, 0, 0⟩

theorem inv_opened : Inv opened := by unfold Inv opened; decide

/-- A purchase as `buyCore` applies it. -/
def buyStep (c : Curve) (amount : Nat) : Curve :=
  let sp := buySpend amount c.reserve
  let o := buyOutput sp c.vq c.vs
  ⟨c.reserve + sp, c.vq + sp, c.vs - o, c.supply + o, c.escrow + sp⟩

/-- A sale as `handleSell` applies it. -/
def sellStep (c : Curve) (amount : Nat) : Curve :=
  let out := sellOutput amount c.supply c.reserve c.vq c.vs
  ⟨c.reserve - out, c.vq - out, c.vs + amount, c.supply - amount, c.escrow - out⟩

/-- A holder burns `k` shares with the Token program, outside the Launch. -/
def externalBurn (c : Curve) (k : Nat) : Curve := { c with supply := c.supply - k }

/-- Someone transfers `k` quote atoms into the escrow. -/
def donate (c : Curve) (k : Nat) : Curve := { c with escrow := c.escrow + k }

/-- **Every sale quote is covered.** Under the invariant, for every `0 < amount ≤ supply` the gross sale output
    is at most the reserve and at most the virtual quote: the program's `badAccounting` guard
    (`output ≤ reserve ∧ output ≤ vq`) never refuses a valid sale, and what any single holder is owed is
    within the reserve. -/
theorem sellOutput_covered {c : Curve} (h : Inv c) {amount : Nat} (ha : amount ≤ c.supply) :
    sellOutput amount c.supply c.reserve c.vq c.vs ≤ c.reserve ∧
    sellOutput amount c.supply c.reserve c.vq c.vs ≤ c.vq := by
  obtain ⟨hvq, hk, -, hvs⟩ := h
  have hR : sellOutput amount c.supply c.reserve c.vq c.vs ≤ c.reserve := by
    unfold sellOutput
    split
    · exact Nat.le_refl _
    · apply Nat.div_le_of_le_mul
      -- amount * vq ≤ reserve * (vs + amount)
      have e1 : c.vq * c.vs = VQ0 * c.vs + c.reserve * c.vs := by rw [hvq, Nat.add_mul]
      have e2 : amount * c.vq = amount * VQ0 + amount * c.reserve := by rw [hvq, Nat.mul_add]
      have e3 : (c.vs + amount) * c.reserve = c.vs * c.reserve + amount * c.reserve := Nat.add_mul _ _ _
      have e4 : VQ0 * (c.vs + c.supply) = VQ0 * c.vs + VQ0 * c.supply := Nat.mul_add _ _ _
      rw [Nat.mul_comm c.reserve c.vs] at e1
      have : amount * VQ0 ≤ c.supply * VQ0 := Nat.mul_le_mul_right _ ha
      omega
  exact ⟨hR, by omega⟩

/-- **Buy preserves the invariant** (for every purchase the program accepts: positive spend, `0 < output < vs`). -/
theorem inv_buy {c : Curve} (h : Inv c) {amount : Nat}
    (hvs : buyOutput (buySpend amount c.reserve) c.vq c.vs < c.vs) : Inv (buyStep c amount) := by
  obtain ⟨hvq, hk, he, hpos⟩ := h
  have hex := buyOutput_le_exact (buySpend amount c.reserve) c.vq c.vs
  simp only [buyStep, Inv]
  generalize buySpend amount c.reserve = sp at *
  generalize buyOutput sp c.vq c.vs = o at *
  have e1 : (c.vq + sp) * (c.vs - o) = (c.vq + sp) * c.vs - (c.vq + sp) * o := Nat.mul_sub _ _ _
  have e2 : (c.vq + sp) * c.vs = c.vq * c.vs + sp * c.vs := Nat.add_mul _ _ _
  have e3 : o * (c.vq + sp) = (c.vq + sp) * o := Nat.mul_comm _ _
  have e4 : c.vs - o + (c.supply + o) = c.vs + c.supply := by omega
  rw [e4, e1, e2]
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- **Sell preserves the invariant** (for every sale the program accepts: `0 < amount ≤ supply`). -/
theorem inv_sell {c : Curve} (h : Inv c) {amount : Nat} (ha : amount ≤ c.supply) :
    Inv (sellStep c amount) := by
  have hcov := sellOutput_covered h ha
  obtain ⟨hvq, hk, he, hpos⟩ := h
  by_cases hl : amount = c.supply
  · have hout : sellOutput amount c.supply c.reserve c.vq c.vs = c.reserve := by
      unfold sellOutput; simp [hl]
    simp only [sellStep, Inv, hout]
    have : c.vq - c.reserve = 9500000000 := by omega
    rw [this, hl]
    refine ⟨by omega, by omega, by omega, by omega⟩
  · have hex := sellOutput_le_exact amount c.supply c.reserve c.vq c.vs hl
    simp only [sellStep, Inv]
    generalize sellOutput amount c.supply c.reserve c.vq c.vs = out at *
    have e1 : (c.vq - out) * (c.vs + amount) = c.vq * (c.vs + amount) - out * (c.vs + amount) :=
      Nat.sub_mul _ _ _
    have e2 : c.vq * (c.vs + amount) = c.vq * c.vs + c.vq * amount := Nat.mul_add _ _ _
    have e3 : amount * c.vq = c.vq * amount := Nat.mul_comm _ _
    have e4 : c.vs + amount + (c.supply - amount) = c.vs + c.supply := by omega
    rw [e4, e1, e2]
    refine ⟨by omega, by omega, by omega, by omega⟩

theorem inv_externalBurn {c : Curve} (h : Inv c) (k : Nat) : Inv (externalBurn c k) := by
  obtain ⟨hvq, hk, he, hpos⟩ := h
  refine ⟨hvq, Nat.le_trans (Nat.mul_le_mul_left _ (by simp [externalBurn])) hk, he, hpos⟩

theorem inv_donate {c : Curve} (h : Inv c) (k : Nat) : Inv (donate c k) := by
  obtain ⟨hvq, hk, he, hpos⟩ := h
  exact ⟨hvq, hk, Nat.le_trans he (Nat.le_add_right _ _), hpos⟩

/-- Sequential sales: each amount in the list is sold in turn when it is a valid sale (`0 < a ≤ supply`) and
    skipped otherwise (the program refuses it). Returns the final curve and the total gross quote paid out. -/
def sellAll : Curve → List Nat → Curve × Nat
  | c, [] => (c, 0)
  | c, a :: xs =>
    if 0 < a ∧ a ≤ c.supply then
      let r := sellAll (sellStep c a) xs
      (r.1, sellOutput a c.supply c.reserve c.vq c.vs + r.2)
    else sellAll c xs

/-- **Total owed never exceeds the reserve.** Under the invariant, any sequence of sales pays out at most the
    reserve in total, and exactly the reserve drawn down: total paid plus remaining reserve equals the reserve
    at the start; the invariant holds at the end. -/
theorem sellAll_covered (xs : List Nat) : ∀ c : Curve, Inv c →
    (sellAll c xs).2 + (sellAll c xs).1.reserve = c.reserve ∧ (sellAll c xs).2 ≤ c.reserve ∧
    Inv (sellAll c xs).1 := by
  induction xs with
  | nil => intro c h; exact ⟨by simp [sellAll], by simp [sellAll], by simpa [sellAll] using h⟩
  | cons a xs ih =>
    intro c h
    unfold sellAll
    split
    · rename_i hv
      have hcov := (sellOutput_covered h hv.2).1
      obtain ⟨e, -, hi⟩ := ih (sellStep c a) (inv_sell h hv.2)
      have hr : (sellStep c a).reserve = c.reserve - sellOutput a c.supply c.reserve c.vq c.vs := rfl
      exact ⟨by simp only []; omega, by simp only []; omega, hi⟩
    · exact ih c h

/-- When the whole supply is sold (the last sale takes the last-holder branch), the reserve is fully paid out. -/
theorem sell_last_empties (c : Curve) :
    (sellStep c c.supply).reserve = 0 ∧ (sellStep c c.supply).supply = 0 := by
  unfold sellStep sellOutput; simp

/-! ### Link to the handlers -/

/-- The tracked values of a state, read at the curve data `c`, the share mint's supply field `m` and the escrow's
    amount field `e`. -/
def proj (s : SvmState) (c m e : Ptr) : Curve :=
  ⟨(s.readU64 (c + OFF_RESERVE)).toNat, (s.readU64 (c + OFF_VQUOTE)).toNat, (s.readU64 (c + OFF_VSHARES)).toNat,
    (s.readU64 m).toNat, (s.readU64 e).toNat⟩

/-- **Sell link.** A successful `handleSell` (with `Sell.handleSell_spec`'s hypotheses) moves the tracked values
    exactly by `sellStep`, for an amount `0 < amount ≤ supply`. -/
theorem sell_link {arr data program : Ptr} {s t : SvmState} (hS : StackOk s) (hL : Sell.Layout s arr data)
    (run : (launch% handleSell) arr data program s = .ok () t) :
    let v := Sell.view s arr data
    let c := AccountView.dataPtr v.curve
    let m := v.mint + (ABI.accDataOffset + 36)
    let e := v.escrow + (ABI.accDataOffset + 64)
    0 < v.amount.toNat ∧ v.amount.toNat ≤ (proj s c m e).supply ∧
    proj t c m e = sellStep (proj s c m e) v.amount.toNat := by
  have o := Sell.handleSell_spec hS hL run
  simp only [Sell.Outcome] at o
  obtain ⟨-, -, h0, h1, -, -, -, -, -, -, -, hR, hVQ, hVS, hE, hM⟩ := o
  refine ⟨h0, h1, ?_⟩
  simp only [proj, sellStep, Sell.view, Curve.mk.injEq] at *
  exact ⟨hR, hVQ, hVS, hM, hE⟩

/-- Escrow and supply sums of a purchase stay below 2^64 (named assumption about the Token program, see header). -/
def TokenNoWrap (s : SvmState) (arr data : Ptr) (o : UInt64) : Prop :=
  let v := BuyLink.view s arr data
  v.escrowBal.toNat + buySpend v.amount.toNat v.reserve.toNat < 2 ^ 64 ∧ v.supply.toNat + o.toNat < 2 ^ 64

/-- **Buy link.** A successful `buyCore` moves the tracked values exactly by `buyStep`, and its output stays
    below the virtual shares (so `inv_buy` applies). -/
theorem buy_link {arr data program dest : Ptr} {s t : SvmState} {o : UInt64} (hS : StackOk s)
    (hL : BuyLink.Layout s arr data) (hw : TokenNoWrap s arr data o)
    (run : (launch% buyCore) arr data program dest s = .ok o t) :
    let v := BuyLink.view s arr data
    let c := AccountView.dataPtr v.curve
    let m := v.mint + (ABI.accDataOffset + 36)
    let e := v.escrow + (ABI.accDataOffset + 64)
    buyOutput (buySpend v.amount.toNat (proj s c m e).reserve) (proj s c m e).vq (proj s c m e).vs <
      (proj s c m e).vs ∧
    proj t c m e = buyStep (proj s c m e) v.amount.toNat := by
  have oc := BuyLink.buyCore_spec hS hL run
  simp only [BuyLink.Outcome, TokenNoWrap] at oc hw
  obtain ⟨-, -, -, -, -, hlt, -, -, -, -, ho, hR, hVQ, hVS, hE, hM⟩ := oc
  refine ⟨hlt, ?_⟩
  simp only [proj, buyStep, BuyLink.view, Curve.mk.injEq] at *
  have hsp : buySpend (s.readU64 (data + 1)).toNat
      (s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_RESERVE)).toNat < 2 ^ 64 := by omega
  refine ⟨hR, hVQ, hVS, ?_, ?_⟩
  · rw [hM, UInt64.toNat_add, Nat.mod_eq_of_lt hw.2, ho]
  · rw [hE, UInt64.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]; simp; omega

/-- **Solvency across a Sell (S).** If the tracked values satisfied the invariant before a successful
    `handleSell`, they satisfy it after. -/
theorem inv_after_handleSell {arr data program : Ptr} {s t : SvmState} (hS : StackOk s)
    (hL : Sell.Layout s arr data) (run : (launch% handleSell) arr data program s = .ok () t)
    (hI : Inv (proj s (AccountView.dataPtr (Sell.view s arr data).curve)
      ((Sell.view s arr data).mint + (ABI.accDataOffset + 36))
      ((Sell.view s arr data).escrow + (ABI.accDataOffset + 64)))) :
    Inv (proj t (AccountView.dataPtr (Sell.view s arr data).curve)
      ((Sell.view s arr data).mint + (ABI.accDataOffset + 36))
      ((Sell.view s arr data).escrow + (ABI.accDataOffset + 64))) := by
  obtain ⟨-, h1, h2⟩ := sell_link hS hL run
  rw [h2]; exact inv_sell hI h1

/-- **Solvency across a purchase (S).** Same for `buyCore`, under `TokenNoWrap`. -/
theorem inv_after_buyCore {arr data program dest : Ptr} {s t : SvmState} {o : UInt64} (hS : StackOk s)
    (hL : BuyLink.Layout s arr data) (hw : TokenNoWrap s arr data o)
    (run : (launch% buyCore) arr data program dest s = .ok o t)
    (hI : Inv (proj s (AccountView.dataPtr (BuyLink.view s arr data).curve)
      ((BuyLink.view s arr data).mint + (ABI.accDataOffset + 36))
      ((BuyLink.view s arr data).escrow + (ABI.accDataOffset + 64)))) :
    Inv (proj t (AccountView.dataPtr (BuyLink.view s arr data).curve)
      ((BuyLink.view s arr data).mint + (ABI.accDataOffset + 36))
      ((BuyLink.view s arr data).escrow + (ABI.accDataOffset + 64))) := by
  obtain ⟨h1, h2⟩ := buy_link hS hL hw run
  rw [h2]; exact inv_buy hI h1

end PerpUpCurveFirst.LaunchProofs.Solvency
