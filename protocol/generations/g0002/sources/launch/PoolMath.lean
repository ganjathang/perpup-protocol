/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Generation 2 Launch pool arithmetic.
-/
import LeanSVM

open LeanSVM LeanSVM.Math

namespace PerpUpG0002.Launch

/-- High word of the exact 64-by-64-bit product. Each partial product fits in one word. -/
@[inline] def productHigh (a b : UInt64) : UInt64 :=
  let mask : UInt64 := 0xffffffff
  let aLow := a &&& mask
  let bLow := b &&& mask
  let aHigh := a >>> 32
  let bHigh := b >>> 32
  let p0 := aLow * bLow
  let p1 := aLow * bHigh
  let p2 := aHigh * bLow
  let middle := (p0 >>> 32) + (p1 &&& mask) + (p2 &&& mask)
  aHigh * bHigh + (p1 >>> 32) + (p2 >>> 32) + (middle >>> 32)

@[inline] private def wideLe (aHigh aLow bHigh bLow : UInt64) : Bool :=
  aHigh < bHigh || (aHigh == bHigh && aLow <= bLow)

/-- Compare `den * trial` to the fixed, three-word numerator. -/
@[inline] private def productFits (terms : Ptr) (trial : UInt64) : SolanaM Bool := do
  let denLow ← loadU64 terms 0
  let denHigh ← loadU64 terms 8
  let numLow ← loadU64 terms 16
  let numMiddle ← loadU64 terms 24
  let numHigh ← loadU64 terms 32
  let low := denLow * trial
  let carry := productHigh denLow trial
  let middle := denHigh * trial + carry
  let high := productHigh denHigh trial + (if middle < carry then 1 else 0)
  return high < numHigh || (high == numHigh && wideLe middle low numMiddle numLow)

/-- Upper midpoint binary search for `floor(num / den)`. At most 64 trials. -/
private def searchQuotient (terms : Ptr) (low high fuel : UInt64) : SolanaM UInt64 := do
  if h : fuel = 0 then return low
  else if low >= high then return low
  else
    let gap := high - low
    let trial := low + gap / 2 + gap % 2
    if ← productFits terms trial then searchQuotient terms trial high (fuel - 1)
    else searchQuotient terms low (trial - 1) (fuel - 1)
termination_by fuel.toNat
decreasing_by all_goals
  have hpos : 0 < fuel.toNat := by
    have hne : fuel.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (fuel - 1).toNat < fuel.toNat
  rw [UInt64.toNat_sub_of_le, show (1 : UInt64).toNat = 1 from rfl]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by change 1 ≤ fuel.toNat; omega)

/-- `min(capital, equity - 5 * initialMargin)`, guarding both overflow and underflow. -/
@[inline] def availableQuote (capital equity initialMargin : UInt64) : UInt64 :=
  if initialMargin > equity / 5 then 0 else min capital (equity - 5 * initialMargin)

/-- Exact `min(shares, floor(shares * available * total / (ordinary * equity)))` with E = 0 -> shares. -/
@[noinline] def redeemShares (shares ordinary total equity available : UInt64) : SolanaM UInt64 := do
  let terms ← stackAlloc 40
  if equity == 0 then return shares
  let denLow := ordinary * equity
  let denHigh := productHigh ordinary equity
  let ratioLow := available * total
  let ratioHigh := productHigh available total
  if wideLe denHigh denLow ratioHigh ratioLow then return shares
  if denHigh == 0 then
    return ← mulDiv64 shares ratioLow denLow
  let carry := productHigh shares ratioLow
  let middle := shares * ratioHigh + carry
  let high := productHigh shares ratioHigh + (if middle < carry then 1 else 0)
  storeU64 terms 0 denLow
  storeU64 terms 8 denHigh
  storeU64 terms 16 (shares * ratioLow)
  storeU64 terms 24 middle
  storeU64 terms 32 high
  searchQuotient terms 0 shares 64

/-- Pro-rata lot payout `floor(quote * (start + shares) / total) - floor(quote * start / total)`. -/
@[noinline] def lotPayment (start shares total quote : UInt64) : SolanaM UInt64 := do
  let stop ← checkedAdd64 start shares
  SolanaM.require (stop <= total) 904
  let high ← mulDiv64 quote stop total
  let low ← mulDiv64 quote start total
  checkedSub64 high low

/-- Exact 80% / 20% fee split with bps carry units even at full UInt64 width. -/
@[inline] def feeSplit (accrued carry : UInt64) : UInt64 × UInt64 :=
  let tail := (accrued % 5) * 8000 + carry
  ((accrued / 5) * 4 + tail / 10000, tail % 10000)

end PerpUpG0002.Launch
