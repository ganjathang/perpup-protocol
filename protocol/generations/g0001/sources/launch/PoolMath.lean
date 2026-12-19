/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors
-/
import LeanSVM

open LeanSVM LeanSVM.Math

namespace PerpUpGen1.Launch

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

/-- Compare den * trial to the fixed, three-word numerator. -/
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

/-- The upper midpoint always advances the lower endpoint on success. Bounds avoid overflow
    even when the initial upper endpoint is UInt64.max. At most 64 trials. -/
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

/-- SPEC 10.1. The guard bounds both operations on the subtraction path. -/
@[inline] def availableQuote (capital equity initialMargin : UInt64) : UInt64 :=
  if initialMargin > equity / 5 then 0 else min capital (equity - 5 * initialMargin)

/-- SPEC 10.4 in terms of shares that leave rather than shares locked.
    For positive E and A, (E-Q)*T - L*E = A*E - Q*T. Consequently
    shares - ceil(shares * (A*E-Q*T)/(A*E)) = floor(shares * Q*T/(A*E)).
    We cap at shares when Q*T covers the denominator and keep the E=0 rule. -/
@[noinline] def redeemShares (shares ordinary total equity available : UInt64) : SolanaM UInt64 := do
  if equity == 0 then return shares
  let denLow := ordinary * equity
  let denHigh := productHigh ordinary equity
  let ratioLow := available * total
  let ratioHigh := productHigh available total
  if wideLe denHigh denLow ratioHigh ratioLow then return shares
  if denHigh == 0 then
    -- The ratio is smaller than the denominator, so its high word is zero too.
    return ← mulDiv64 shares ratioLow denLow
  let terms ← stackAlloc 40
  let carry := productHigh shares ratioLow
  let middle := shares * ratioHigh + carry
  let high := productHigh shares ratioHigh + (if middle < carry then 1 else 0)
  storeU64 terms 0 denLow
  storeU64 terms 8 denHigh
  storeU64 terms 16 (shares * ratioLow)
  storeU64 terms 24 middle
  storeU64 terms 32 high
  searchQuotient terms 0 shares 64

/-- SPEC 10.5, with checked addition and bounds in the same order as CollectLocked. -/
@[noinline] def lotPayment (start shares total quote : UInt64) : SolanaM UInt64 := do
  let stop ← checkedAdd64 start shares
  SolanaM.require (stop <= total) 904
  let high ← mulDiv64 quote stop total
  let low ← mulDiv64 quote start total
  checkedSub64 high low

/-- SPEC 9.2 with exact arithmetic even at full-width accrued amounts.
    Reducing 8,000/10,000 to 4/5 only after splitting accrued into fifths
    keeps both terms below 2^64 and retains the original bps carry units. -/
@[inline] def feeSplit (accrued carry : UInt64) : UInt64 × UInt64 :=
  let tail := (accrued % 5) * 8000 + carry
  ((accrued / 5) * 4 + tail / 10000, tail % 10000)

end PerpUpGen1.Launch
