/-
  SPDX-License-Identifier: Apache-2.0
  Curve arithmetic of the curve-first-1 Launch, as natural-number functions.

  Level (M) by itself: the definitions below are written here, not taken from Launch.lean. `Sell.lean` and
  `BuyLink.lean` relate tracked fields and guards of a successful `handleSell` / `buyCore` to these definitions
  (output, reserve and virtual-pool updates, and the guard expressions); fee delivery and seller or buyer credits
  are not specified there. Only through those source theorems do the results here say something about the
  program, and only about those fields and guards.

  Constants are the generated rule values of LaunchTerms (`terms_values` checks them against the module the
  program is compiled from).
-/
import PerpUpCurveFirst.LaunchProofs.Common

namespace PerpUpCurveFirst.LaunchProofs.Arith

open PerpUpCurveFirst.Launch PerpUpCurveFirst.LaunchTerms

/-- The rule values the arithmetic below assumes are exactly the ones the program is compiled with. -/
theorem terms_values :
    BPS.toNat = 10000 ∧ CURVE_FEE_BPS.toNat = 95 ∧ TARGET_NET.toNat = 500000000 ∧
    VIRTUAL_QUOTE.toNat = 9500000000 ∧ VIRTUAL_SHARES.toNat = 2000000000000 ∧
    REOPEN_DELAY_SECONDS.toNat = 600 := by decide

/-! ### Buy -/

/-- Budget after the fee: `floor(amount * 10000 / 10095)`. -/
def buyBudget (amount : Nat) : Nat := amount * 10000 / 10095
/-- Net quote added to the reserve: the budget, capped at the amount still missing to the target. -/
def buySpend (amount reserve : Nat) : Nat := min (buyBudget amount) (500000000 - reserve)
/-- Shares minted: `floor(spend * vShares / (vQuote + spend))`. -/
def buyOutput (spend vq vs : Nat) : Nat := spend * vs / (vq + spend)
/-- Buy fee: `ceil(spend * 95 / 10000)`. -/
def buyFee (spend : Nat) : Nat := (spend * 95 + 9999) / 10000

/-- **Buy fee rounding.** The fee is the ceiling of 95 bps of the net spend: never below the exact fee and less
    than one atom above it; positive spend pays at least one fee atom. -/
theorem buyFee_ceil (spend : Nat) :
    spend * 95 ≤ buyFee spend * 10000 ∧ buyFee spend * 10000 < spend * 95 + 10000 ∧
    (0 < spend → 1 ≤ buyFee spend) := by
  unfold buyFee; omega

/-- **Buyer rounding.** The buyer never receives more shares than the exact rational amount
    `spend * vs / (vq + spend)`. -/
theorem buyOutput_le_exact (spend vq vs : Nat) : buyOutput spend vq vs * (vq + spend) ≤ spend * vs :=
  Nat.div_mul_le_self _ _

/-- **The amount covers spend and fee.** For every amount, `spend + fee ≤ amount`: the program's `badAmount`
    guard after the fee (`spend + fee ≤ amount`) can never refuse a purchase. -/
theorem buy_spend_fee_le (amount reserve : Nat) :
    buySpend amount reserve + buyFee (buySpend amount reserve) ≤ amount := by
  unfold buySpend buyBudget buyFee
  have := Nat.min_le_left (amount * 10000 / 10095) (500000000 - reserve)
  omega

/-- The spend never overshoots the target. -/
theorem buy_reserve_le_target (amount reserve : Nat) (h : reserve < 500000000) :
    reserve + buySpend amount reserve ≤ 500000000 := by
  unfold buySpend; have := Nat.min_le_right (buyBudget amount) (500000000 - reserve); omega

/-! ### Sell -/

/-- Quote released for `amount` shares: the whole reserve for the last outstanding share
    (`amount = supply`), else `floor(amount * vq / (vs + amount))`. -/
def sellOutput (amount supply reserve vq vs : Nat) : Nat :=
  if amount = supply then reserve else amount * vq / (vs + amount)
/-- Nominal sale fee `ceil(output * 95 / 10000)`. -/
def sellNominalFee (output : Nat) : Nat := (output * 95 + 9999) / 10000
/-- Sale fee: the nominal fee capped at `output - 1`, zero for a zero output. -/
def sellFee (output : Nat) : Nat := if 0 < output then min (sellNominalFee output) (output - 1) else 0
/-- Net payout to the seller. -/
def sellNet (output : Nat) : Nat := output - sellFee output

/-- **Seller rounding.** On the formula branch the seller's gross output never exceeds the exact rational amount
    `amount * vq / (vs + amount)`, and the net payout never exceeds the gross output. -/
theorem sellOutput_le_exact (amount supply reserve vq vs : Nat) (h : amount ≠ supply) :
    sellOutput amount supply reserve vq vs * (vs + amount) ≤ amount * vq := by
  unfold sellOutput; simp only [h, ↓reduceIte]; exact Nat.div_mul_le_self _ _

theorem sellNet_le (output : Nat) : sellNet output ≤ output := by unfold sellNet; omega

/-- **Sale fee rounding.** For an output of at least two atoms the fee is exactly the ceiling of 95 bps; for any
    positive output the seller nets at least one atom; a zero output pays and nets zero. -/
theorem sellFee_spec (output : Nat) :
    (2 ≤ output → sellFee output = sellNominalFee output) ∧
    (0 < output → 1 ≤ sellNet output) ∧ (output = 0 → sellNet output = 0) ∧
    output * 95 ≤ sellNominalFee output * 10000 ∧ sellNominalFee output * 10000 < output * 95 + 10000 := by
  unfold sellNet sellFee sellNominalFee
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, by omega, by omega⟩
  · simp only [show 0 < output by omega, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte]; omega
  · subst h; simp

/-- **Dust.** The net payout is zero exactly when the gross output is zero. -/
theorem sellNet_eq_zero_iff (output : Nat) : sellNet output = 0 ↔ output = 0 := by
  have := (sellFee_spec output).2.1
  have := (sellFee_spec output).2.2.1
  constructor
  · intro h; rcases Nat.eq_zero_or_pos output with h0 | h0; exact h0; have := ‹0 < output → 1 ≤ sellNet output› h0; omega
  · exact (sellFee_spec output).2.2.1

/-! ### Round trip -/

/-- **No round-trip profit when other shares are outstanding.** From any curve state with `supply > 0`, a buy of
    `amount` (spend `sp`, output `o`, guard `o < vs`) followed immediately by a sale of exactly `o` shares pays the
    seller a net amount of at most `sp`, hence strictly less than `amount` (the buy fee is at least one atom). -/
theorem roundTrip_noProfit (amount reserve vq vs supply sp o : Nat) (hsup : 0 < supply)
    (hspd : sp = buySpend amount reserve) (hod : o = buyOutput sp vq vs) (hsp : 0 < sp) (hvs : o < vs) :
    sellNet (sellOutput o (supply + o) (reserve + sp) (vq + sp) (vs - o)) ≤ sp ∧
    sellNet (sellOutput o (supply + o) (reserve + sp) (vq + sp) (vs - o)) < amount := by

  have hne : o ≠ supply + o := by omega
  have hex := buyOutput_le_exact sp vq vs
  rw [← hod] at hex
  have hvs' : vs - o + o = vs := by omega
  have hle : sellOutput o (supply + o) (reserve + sp) (vq + sp) (vs - o) ≤ sp := by
    unfold sellOutput; simp only [hne, ↓reduceIte]; rw [hvs']
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm vs sp]; exact hex
  have hfee := (buyFee_ceil sp).2.2 hsp
  have hpay := buy_spend_fee_le amount reserve
  rw [← hspd] at hpay
  have := sellNet_le (sellOutput o (supply + o) (reserve + sp) (vq + sp) (vs - o))
  exact ⟨by omega, by omega⟩

/-- **Round-trip bound, every case.** A buy followed immediately by a sale of exactly the shares received nets at
    most the spend plus the reserve orphaned at supply 0 (`reserve` when `supply = 0`, else nothing), hence
    strictly less than `amount` plus that orphaned reserve. -/
theorem roundTrip_bound (amount reserve vq vs supply sp o : Nat)
    (hspd : sp = buySpend amount reserve) (hod : o = buyOutput sp vq vs) (hsp : 0 < sp) (hvs : o < vs) :
    let orphaned := if supply = 0 then reserve else 0
    sellNet (sellOutput o (supply + o) (reserve + sp) (vq + sp) (vs - o)) ≤ sp + orphaned ∧
    sellNet (sellOutput o (supply + o) (reserve + sp) (vq + sp) (vs - o)) < amount + orphaned := by
  intro orphaned
  have hfee := (buyFee_ceil sp).2.2 hsp
  have hpay := buy_spend_fee_le amount reserve
  rw [← hspd] at hpay
  by_cases hs : supply = 0
  · have ho : orphaned = reserve := by simp [orphaned, hs]
    have hout : sellOutput o (supply + o) (reserve + sp) (vq + sp) (vs - o) = reserve + sp := by
      simp [sellOutput, hs]
    have := sellNet_le (reserve + sp)
    rw [ho, hout]; omega
  · have ho : orphaned = 0 := by simp [orphaned, hs]
    have := roundTrip_noProfit amount reserve vq vs supply sp o (by omega) hspd hod hsp hvs
    rw [ho]; omega

/-- A sufficient condition for strict round-trip loss: another share outstanding before the buy (`0 < supply`) or
    nothing orphaned (`reserve = 0`). It is not necessary: some states with `supply = 0` and a positive reserve
    also lose. All quantities are model values; no composed two-run source theorem exists. -/
theorem roundTrip_noProfit_of_cases (amount reserve vq vs supply sp o : Nat)
    (hspd : sp = buySpend amount reserve) (hod : o = buyOutput sp vq vs) (hsp : 0 < sp) (hvs : o < vs)
    (hpre : 0 < supply ∨ reserve = 0) :
    sellNet (sellOutput o (supply + o) (reserve + sp) (vq + sp) (vs - o)) < amount := by
  have h := (roundTrip_bound amount reserve vq vs supply sp o hspd hod hsp hvs).2
  rcases hpre with h1 | h1
  · simpa [show supply ≠ 0 by omega] using h
  · by_cases hs : supply = 0 <;> simp_all

/-- **Boundary case of the round trip (documented, kept by decision).** If every outstanding share was
    burned outside the Launch (an SPL Token `Burn` by its holder) while the reserve is positive, the next buyer
    holds the whole supply; selling it takes the last-holder branch and returns the whole reserve, which includes
    quote the burned holders left behind. Concrete instance: reserve 10,000,000 atoms (10 USDC) with supply 0, a
    buy of 1,010,000 atoms, then a sale of the 210,386,909 shares received nets 10,895,990 atoms. -/
theorem roundTrip_profit_counterexample :
    let reserve := 10000000
    let vq := 9500000000 + reserve
    let vs := 2000000000000
    let amount := 1010000
    let sp := buySpend amount reserve
    let o := buyOutput sp vq vs
    sp = 1000495 ∧ 0 < o ∧ o < vs ∧
    sellNet (sellOutput o (0 + o) (reserve + sp) (vq + sp) (vs - o)) = 10895990 ∧
    amount < sellNet (sellOutput o (0 + o) (reserve + sp) (vq + sp) (vs - o)) := by
  decide

end PerpUpCurveFirst.LaunchProofs.Arith
