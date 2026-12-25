/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  LP arithmetic of the Wrapper. The program computes with these definitions and `proofs/LpModel.lean` proves its theorems about them.
  A = ordinary supply, L = locked shares, T = A + L, E = equity, R = pending profit, Q = available
  quote. Outlined functions keep at most five arguments (lean-svm calling convention).
-/
import LeanSVM.Math
import PerpUpG0004.Policy
import PerpUpG0004.Wrapper.LpLayout

open LeanSVM

namespace PerpUpG0004.Wrapper

/-! ### Wide products and quotients -/

/-- High word of the exact 64-by-64-bit product. Each partial product fits in one word. -/
@[inline] def productHigh (a b : UInt64) : UInt64 :=
  let mask : UInt64 := 0xffffffff
  let p0 := (a &&& mask) * (b &&& mask)
  let p1 := (a &&& mask) * (b >>> 32)
  let p2 := (a >>> 32) * (b &&& mask)
  let middle := (p0 >>> 32) + (p1 &&& mask) + (p2 &&& mask)
  (a >>> 32) * (b >>> 32) + (p1 >>> 32) + (p2 >>> 32) + (middle >>> 32)

/-- `floor(a x b / d)`. The caller knows that `d > 0` and that the quotient fits 64 bits. -/
@[noinline] def quotient (a b d : UInt64) : UInt64 :=
  let high := productHigh a b
  if high == 0 then a * b / d else Math.div128 high (a * b) d

/-- `ceil(a x b / d)`, under the same condition for the rounded-up value. -/
@[noinline] def quotientUp (a b d : UInt64) : UInt64 :=
  let q := quotient a b d
  if q * d == a * b then q else q + 1

@[inline] def wideLe (aHigh aLow bHigh bLow : UInt64) : Bool :=
  aHigh < bHigh || (aHigh == bHigh && aLow <= bLow)

/-! ### Pool values -/

/-- `Q`: the quote a payout may take, with a multiple of the initial margin kept back. -/
@[inline] def availableQuote (capital equity margin : UInt64) : UInt64 :=
  if margin > equity / Policy.LP_RESERVE_MULT then 0 else min capital (equity - Policy.LP_RESERVE_MULT * margin)

/-! ### Deposit -/

/-- The policy's limit as a divisor: 5 % is one twentieth. -/
abbrev PROFIT_SHARE_DEN : UInt64 := Policy.BPS / Policy.LP_DEPOSIT_PENDING_BPS

/-- Shares minted for a deposit, or 0 when the whole amount goes back. `base` is `E + R`. -/
@[noinline] def mintedShares (amount minOut total base residual : UInt64) : UInt64 :=
  if total == 0 || base == 0 then 0
  else if residual > base / PROFIT_SHARE_DEN then 0
  else if productHigh amount total >= base then 0
  else
    let minted := quotient amount total base
    if minted < minOut || minted > 0xffffffffffffffff - total then 0 else minted

/-- The same from the pool values: a joiner pays for equity `E`, pending profit `R` and the market's
    buffer `B`, and the limit is on `R` alone. A sum that does not fit 64 bits sends everything back. -/
@[noinline] def depositShares (amount minOut total equity profit buffer : UInt64) : UInt64 :=
  let owed := equity + profit
  if owed < equity then 0
  else
    let base := owed + buffer
    if base < owed then 0 else mintedShares amount minOut total base profit

/-- What the minted shares cost; the rest of the amount goes back. -/
@[inline] def depositCost (minted base total : UInt64) : UInt64 := quotientUp minted base total

/-! ### Redemption -/

/-- Whether `den x trial` is at most the three-word numerator. `terms` holds the denominator (low,
    high) and the numerator (low, middle, high). -/
@[inline] def productFits (terms : Ptr) (trial : UInt64) : SolanaM Bool := do
  let denLow ← loadU64 terms 0
  let denHigh ← loadU64 terms 8
  let numLow ← loadU64 terms 16
  let numMiddle ← loadU64 terms 24
  let numHigh ← loadU64 terms 32
  let carry := productHigh denLow trial
  let middle := denHigh * trial + carry
  let high := productHigh denHigh trial + (if middle < carry then 1 else 0)
  return high < numHigh || (high == numHigh && wideLe middle (denLow * trial) numMiddle numLow)

theorem search_up {low high : UInt64} (h : low < high) :
    high.toNat - (high - (high - low) / 2).toNat < high.toNat - low.toNat := by
  have hl : low.toNat < high.toNat := h
  have hg : (high - low).toNat = high.toNat - low.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h)
  have hd : ((high - low) / 2).toNat = (high.toNat - low.toNat) / 2 := by rw [UInt64.toNat_div, hg]; rfl
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hd]
  omega

theorem search_down {low high : UInt64} (h : low < high) :
    (high - (high - low) / 2 - 1).toNat - low.toNat < high.toNat - low.toNat := by
  have hl : low.toNat < high.toNat := h
  have hg : (high - low).toNat = high.toNat - low.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h)
  have hd : ((high - low) / 2).toNat = (high.toNat - low.toNat) / 2 := by rw [UInt64.toNat_div, hg]; rfl
  have ht : (high - (high - low) / 2).toNat = high.toNat - (high.toNat - low.toNat) / 2 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hd]
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [ht]; change 1 ≤ _; omega)), ht]
  change _ - 1 - _ < _
  omega

/-- The largest value in `low..high` that fits, when `low` fits. At most 64 trials. -/
def searchQuotient (terms : Ptr) (low high : UInt64) : SolanaM UInt64 := do
  if h : low < high then
    if ← productFits terms (high - (high - low) / 2) then
      searchQuotient terms (high - (high - low) / 2) high
    else searchQuotient terms low (high - (high - low) / 2 - 1)
  else return low
termination_by high.toNat - low.toNat
decreasing_by
  · exact search_up h
  · exact search_down h

/-- `min(shares, floor(shares x Q x T / (A x E)))`, and `shares` for a pool without equity. -/
@[noinline] def payableShares (shares ordinary total equity available : UInt64) : SolanaM UInt64 := do
  let terms ← stackAlloc 40
  if equity == 0 then return shares
  let denLow := ordinary * equity
  let denHigh := productHigh ordinary equity
  let ratioLow := available * total
  let ratioHigh := productHigh available total
  if wideLe denHigh denLow ratioHigh ratioLow then return shares
  if denHigh == 0 then return quotient shares ratioLow denLow
  let carry := productHigh shares ratioLow
  let middle := shares * ratioHigh + carry
  storeU64 terms 0 denLow
  storeU64 terms 8 denHigh
  storeU64 terms 16 (shares * ratioLow)
  storeU64 terms 24 middle
  storeU64 terms 32 (productHigh shares ratioHigh + (if middle < carry then 1 else 0))
  searchQuotient terms 0 shares

/-- The part of a pool amount that belongs to `shares` of `total`: payment and forfeited profit of a
    redemption, payment and pending profit of the locked cohort, terminal redemption. -/
@[inline] def shareOf (shares amount total : UInt64) : UInt64 := quotient shares amount total

/-- What a redemption of `paid` shares gives up of the pool's unpaid gain: the rounded payment with
    everything collected, less the rounded cash payment. The buffer's share is no part of it. A sum
    above 64 bits counts as the largest one. -/
@[inline] def forfeitOf (paid equity profit total : UInt64) : UInt64 :=
  let owed := equity + profit
  shareOf paid (if owed < equity then 0xffffffffffffffff else owed) total - shareOf paid equity total

/-- Whether all shares go back unchanged. -/
@[inline] def redemptionReturns (pay lock forfeit minOut maxForfeit flags : UInt64) : Bool :=
  pay < minOut || (pay == 0 && flags &&& 1 == 0) || forfeit > maxForfeit
    || (lock != 0 && flags &&& 4 != 0)

/-! ### Locked cohort -/

/-- A lot lies inside its cohort. False would be broken accounting. -/
@[inline] def lotInside (start shares total : UInt64) : Bool :=
  shares <= total && start <= total - shares

/-- `floor(quote x (start + shares) / total) - floor(quote x start / total)`. -/
@[noinline] def lotPayment (start shares total quote : UInt64) : UInt64 :=
  quotient quote (start + shares) total - quotient quote start total

/-! ### Fees: four fifths to the liquidity providers, with a carry in ten-thousandths -/

/-- The split is exact because the policy's share is a whole number of fifths. -/
abbrev LP_FEE_DEN : UInt64 := 5
abbrev LP_FEE_NUM : UInt64 := Policy.LP_FEE_SHARE_BPS * LP_FEE_DEN / Policy.BPS

@[inline] def feeTail (income carry : UInt64) : UInt64 := income % LP_FEE_DEN * Policy.LP_FEE_SHARE_BPS + carry
@[inline] def lpFee (income carry : UInt64) : UInt64 := income / LP_FEE_DEN * LP_FEE_NUM + feeTail income carry / 10000
@[inline] def nextCarry (income carry : UInt64) : UInt64 := feeTail income carry % 10000
@[inline] def treasuryFee (income carry : UInt64) : UInt64 := income - lpFee income carry

/-- Whether a counter that holds `held`, such as `treasuryHeld`, can take the amount (1448 otherwise). -/
@[inline] def heldFits (held amount : UInt64) : Bool := amount <= 0xffffffffffffffff - held

/-- What `ClaimFees` pays (1456 for zero). -/
@[inline] def claimable (held escrow : UInt64) : UInt64 := min held escrow

end PerpUpG0004.Wrapper
