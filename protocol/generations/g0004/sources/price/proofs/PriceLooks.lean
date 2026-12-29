-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import PerpUpG0004.PriceHistory

/-!
# A look of the program, and how it moves `M`

`refresh_looks` and `refreshHop_looks` turn an accepted `Refresh` or `RefreshHop` of a reached chain into `LookCall`: the
state before it, which is sound, the look, and the state after it. The statements about sampling, publication, `M` and
the gap are about any `LookCall`.
-/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)

namespace PerpUpG0004.PriceLooks
open PerpUpG0004.Price PerpUpG0004.PriceRuns PerpUpG0004.PriceStep PerpUpG0004.PriceSources PerpUpG0004.PriceBound
open PerpUpG0004.PriceCap PerpUpG0004.PriceHistory

/-- The state in the price account before and after a call. -/
def before {op : UInt8} {n : Nat} (d : Attempt entry op (n + 1)) : State := stateOf (dataOf d 0)
def after {op : UInt8} {n : Nat} (d : Attempt entry op (n + 1)) : State := stateOf (newData d 0)

/-- An accepted look in a chain that the program reached: it saw `x`, and `r` is what it wrote. -/
structure LookCall {op : UInt8} {n : Nat} (d : Attempt entry op (n + 1)) (x : Looked) (r : Price.Step)
    (most low high : UInt64) : Prop where
  size : (dataOf d 0).size = 304
  sound : Sound d.c.slot (before d)
  looks : Looks (before d) x d.c.slot d.c.unixTimestamp r most low high
  wrote : newData d 0 = applyWordsBytes (dataOf d 0) (stepWrites r).words

theorem refresh_looks {dep : Deployment} (d : Attempt entry 2 6) (reached : Reached entry dep d.c)
    (ours : d.pid = dep.progId) (ok : d.ok) : ∃ p x r most low high,
      Refreshed d p x r most low high ∧ LookCall d x r most low high := by
  obtain ⟨p, x, r, most, low, high, h⟩ := refresh_did d ok
  have sound := sound_of_reached reached ours h.changes h.marker (by rw [h.kind]; decide)
  exact ⟨p, x, r, most, low, high, h, h.changes.size, sound, h.step, refresh_new h⟩

theorem refreshHop_looks {dep : Deployment} (d : Attempt entry 3 10) (reached : Reached entry dep d.c)
    (ours : d.pid = dep.progId) (ok : d.ok) : ∃ p q x r most low high,
      HopRefreshed d p q x r most low high ∧ LookCall d x r most low high := by
  obtain ⟨p, q, x, r, most, low, high, h⟩ := refreshHop_did d ok
  have sound := sound_of_reached reached ours h.changes h.marker (by rw [h.kind]; decide)
  exact ⟨p, q, x, r, most, low, high, h, h.changes.size, sound, h.step, refreshHop_new h⟩

variable {op : UInt8} {n : Nat} {d : Attempt entry op (n + 1)} {x : Looked} {r : Price.Step} {most low high : UInt64}

theorem LookCall.state_after (h : LookCall d x r most low high) : after d =
    ⟨r.state, r.mark, r.pending, r.pendingSlot, r.pendingTime, (before d).timing, (before d).counts, (before d).unitWord,
      r.price, r.conf, r.publishTime, r.postedSlot, r.obsSlot, r.signedSlot, r.gap, r.span, r.calm, r.settled⟩ := by
  unfold after
  rw [h.wrote]
  exact state_after_look _ h.size r

theorem LookCall.sound_after (h : LookCall d x r most low high) : Sound d.c.slot (after d) := by
  unfold after
  rw [h.wrote]
  exact sound_after_look h.size h.sound h.looks

/-- **`M` moves by at most the cap.** Whatever the pools hold, one look changes `M` by at most `capBps` ten-thousandths of
itself, rounded down, up or down. `M` stays in the range of prices, 0.01 to 1,000,000 USDC, and so does a published price. -/
theorem mark_capped (h : LookCall d x r most low high) :
    (after d).mark.toNat ≤ (before d).mark.toNat +
        (before d).mark.toNat * (top16 (before d).timing).toNat / 10000 ∧
      (before d).mark.toNat ≤ (after d).mark.toNat +
        (before d).mark.toNat * (top16 (before d).timing).toNat / 10000 ∧
      10000 ≤ (after d).mark.toNat ∧ (after d).mark.toNat ≤ 1000000000000 ∧
      ((after d).price = 0 ∨ 10000 ≤ (after d).price.toNat ∧ (after d).price.toNat ≤ 1000000000000) := by
  have within := mark_within h.looks h.sound.mark h.sound.params
  have sound := h.sound_after
  have range := (fits_iff _).mp sound.mark
  have price := sound.price.imp id (fits_iff _).mp
  rw [h.state_after] at range price ⊢
  exact ⟨within.1, within.2, range.1, range.2, price⟩

/-- The cap itself is at most a tenth of `M`: `Init` accepts no larger `capBps` than 1000. -/
theorem cap_at_most_a_tenth (h : LookCall d x r most low high) : (top16 (before d).timing).toNat ≤ 1000 :=
  (fit_of h.sound.params).cap.2

/-- `M` moves only with a sample, and then toward the sample's value: never past it, and all the way unless the cap stops
it. That value is `M` itself, this look or the pending look. -/
theorem mark_toward (h : LookCall d x r most low high) :
    (sampleAt (before d) d.c.slot d.c.unixTimestamp = 0 → (after d).mark = (before d).mark) ∧
    (sampleAt (before d) d.c.slot d.c.unixTimestamp ≠ 0 →
      Toward (before d).mark.toNat (valueOf (before d) x.spot).toNat
        ((before d).mark.toNat * (top16 (before d).timing).toNat / 10000) (after d).mark.toNat) ∧
    (valueOf (before d) x.spot = (before d).mark ∨ valueOf (before d) x.spot = x.spot ∨
      valueOf (before d) x.spot = (before d).pending) := by
  obtain ⟨most_is, stays, moves⟩ := mark_moves h.looks h.sound.mark h.sound.params
  rw [h.state_after, ← most_is]
  exact ⟨stays, moves, closer_among _ _ _⟩

end PerpUpG0004.PriceLooks
