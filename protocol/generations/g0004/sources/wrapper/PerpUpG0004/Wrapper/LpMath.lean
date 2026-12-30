/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  LP arithmetic of the Wrapper. The program computes with these definitions and `proofs/LpModel.lean` proves its theorems about them.
  T = share supply, E = equity, R = pending profit, Q = the quote a redemption may take. Outlined functions keep at most five arguments (lean-svm calling convention).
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

/-- `a - b`, or 0 where `b` is larger. -/
@[inline] def less (a b : UInt64) : UInt64 := if a <= b then 0 else a - b

/-- `ceil(a x b / d)` for a `d > 0`, and the largest word where that does not fit 64 bits: a reserve does not shrink
    by an overflow. -/
@[noinline] def scaledUp (a b d : UInt64) : UInt64 :=
  if productHigh a b >= d then 0xffffffffffffffff
  else
    let q := quotient a b d
    if q * d == a * b || q == 0xffffffffffffffff then q else q + 1

/-- What stays in the pool for a position of this value, rounded up, and at most the largest word. -/
@[inline] def reserveFor (value : UInt64) : UInt64 := scaledUp value Policy.LP_RESERVE_POSITION_BPS Policy.BPS

/-- What stays in the pool while the market has an open position: the larger of `LP_RESERVE_OPEN_BPS` of the value of
    `side`, the larger open side, and `LP_RESERVE_CEILING_BPS` of the value of `ceiling`, the market's ceiling per side,
    both at `mark`, and at least `LP_RESERVE_LEAST`. -/
@[noinline] def openReserve (side ceiling mark : UInt64) : UInt64 :=
  let used := scaledUp (scaledUp side mark Policy.POS_SCALE) Policy.LP_RESERVE_OPEN_BPS Policy.BPS
  let room := scaledUp (scaledUp ceiling mark Policy.POS_SCALE) Policy.LP_RESERVE_CEILING_BPS Policy.BPS
  let held := if used < room then room else used
  if held < Policy.LP_RESERVE_LEAST then Policy.LP_RESERVE_LEAST else held

/-- `Q = max(0, min(free capital, E - reserve))`. Free capital is what Core lets the pool withdraw: its
    capital, as long as capital and locked margin together still cover `margin`. -/
@[noinline] def availableQuote (capital equity margin reserve : UInt64) : UInt64 :=
  let free := if margin > equity then 0 else min capital (equity - margin)
  if reserve > equity then 0 else min free (equity - reserve)

/-! ### Deposit -/

/-- Shares minted for a deposit, or 0 when the whole amount goes back. `base` is `E + R + B`. -/
@[noinline] def mintedShares (amount minOut total base : UInt64) : UInt64 :=
  if total == 0 || base == 0 then 0
  else if productHigh amount total >= base then 0
  else
    let minted := quotient amount total base
    if minted < minOut || minted > 0xffffffffffffffff - total then 0 else minted

/-- The same from the pool values: a joiner pays for equity `E`, pending profit `R` and the market's
    buffer `B`. A sum that does not fit 64 bits sends everything back. -/
@[noinline] def depositShares (amount minOut total equity profit buffer : UInt64) : UInt64 :=
  let owed := equity + profit
  if owed < equity then 0
  else
    let base := owed + buffer
    if base < owed then 0 else mintedShares amount minOut total base

/-- The same where the pool gains `rise` from the mark to the look: a joiner pays for that too, like for the buffer. -/
@[inline] def joinShares (amount minOut total equity profit buffer rise : UInt64) : UInt64 :=
  if buffer + rise < buffer then 0 else depositShares amount minOut total equity profit (buffer + rise)

/-- What the minted shares cost; the rest of the amount goes back. -/
@[inline] def depositCost (minted base total : UInt64) : UInt64 := quotientUp minted base total

/-! ### Redemption -/

/-- `min(shares, floor(Q x T / E))`, and `shares` for a pool without equity. `Q <= E`, so the quotient fits. With
    something open the reserve keeps shares in only while the pool has equity. -/
@[noinline] def burnedShares (shares total equity available : UInt64) : UInt64 :=
  if equity == 0 then shares else min shares (quotient available total equity)

/-- The part of a pool amount that belongs to `shares` of `total`: payment and forfeited profit of a
    redemption, terminal redemption. -/
@[inline] def shareOf (shares amount total : UInt64) : UInt64 := quotient shares amount total

/-- What stays in the pool of a payment of `gross`, rounded up. Nothing when the last share ends: nobody
    would hold it. -/
@[inline] def exitFee (gross burned total : UInt64) : UInt64 :=
  if burned == total then 0 else quotientUp gross Policy.LP_EXIT_FEE_BPS Policy.BPS

/-- What a redemption of `burned` shares gives up of the pool's unpaid gain: the rounded payment with
    everything collected, less the rounded cash payment. The buffer's share is no part of it. A sum
    above 64 bits counts as the largest one. -/
@[inline] def forfeitOf (burned equity profit total : UInt64) : UInt64 :=
  let owed := equity + profit
  shareOf burned (if owed < equity then 0xffffffffffffffff else owed) total - shareOf burned equity total

/-- Whether all shares go back unchanged. `minOut` and `maxForfeit` were signed for all `shares`; a part
    is held to the same rate: `pay x shares >= minOut x burned`, with exact 128-bit products. -/
@[inline] def redemptionReturns (shares burned pay forfeit minOut maxForfeit flags : UInt64) : Bool :=
  burned == 0
    || !(wideLe (productHigh minOut burned) (minOut * burned) (productHigh pay shares) (pay * shares))
    || (pay == 0 && flags &&& 1 == 0)
    || !(wideLe (productHigh forfeit shares) (forfeit * shares) (productHigh maxForfeit burned) (maxForfeit * burned))

/-! ### What a deposit costs who leaves at once -/

/-- What `minted` shares, bought for `cost`, give up if they are redeemed at once: `cost` less the payment for
    them out of the equity that the pool then has, `equity + cost` less the `drop` to the look, at `total + minted`
    shares, exit fee included. It values equity and not what is free: scarcity delays a payment and takes nothing
    from it. A sum above 64 bits counts as the largest one, which makes the figure larger. -/
@[noinline] def exitLoss (minted cost total equity drop : UInt64) : UInt64 :=
  let after := total + minted
  let worth := equity + cost
  let gross := quotient minted (less (if worth < equity then 0xffffffffffffffff else worth) drop) after
  cost - gross + exitFee gross minted after

/-- Whether `move` is at most the exit fee's part of `worth`: `move x 10,000 <= worth x LP_EXIT_FEE_BPS`, exactly. -/
@[inline] def withinExitFee (move worth : UInt64) : Bool :=
  wideLe (productHigh move Policy.BPS) (move * Policy.BPS) (productHigh worth Policy.LP_EXIT_FEE_BPS) (worth * Policy.LP_EXIT_FEE_BPS)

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
