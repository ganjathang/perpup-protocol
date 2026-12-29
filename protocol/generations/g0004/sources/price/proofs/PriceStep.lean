-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import LeanSVM.Verify.DslArith
import PerpUpG0004.PriceRuns

/-!
# The calculation of a look, taken apart

`step` is the calculation of `Refresh` and `RefreshHop`. Here are the names for its parts, and `stepped`: what every
result of it consists of.
-/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith

namespace PerpUpG0004.PriceStep
open PerpUpG0004.Price

/-- Whether the account was seeded before the look, and its run of samples. -/
def seededIn (s : State) : UInt64 := (s.state >>> 24) &&& 0xFF
def runIn (s : State) : UInt64 := s.state >>> 32

/-- 1 if the run ended: more than `gapSlots` since the pending look. -/
def staleAt (s : State) (slot : UInt64) : UInt64 := lapsed slot s.pendingSlot (third16 s.timing)

/-- 1 if this look takes a sample. -/
def sampleAt (s : State) (slot time : UInt64) : UInt64 :=
  pick (staleAt s slot != 0) 0 (rested slot time s.pendingSlot s.pendingTime (low16 s.timing) (second16 s.timing))

/-- The value of the sample: of the pending value and the look the one closer to `M`. -/
def valueOf (s : State) (spot : UInt64) : UInt64 := closer s.pending spot s.mark

/-- The run after the look, where the cap allows a movement by `most`. -/
def runAfter (s : State) (spot slot time most : UInt64) : UInt64 :=
  pick (staleAt s slot != 0) 0 (pick (sampleAt s slot time != 0)
    (nextRun (runIn s) (seededIn s) (clamp (valueOf s spot) s.mark most) (valueOf s spot)) (runIn s))

/-- Whether the account is seeded after the look. -/
def seededAfter (s : State) (spot slot time most : UInt64) : UInt64 :=
  nowSeeded (seededIn s) (sampleAt s slot time) (runAfter s spot slot time most) (second16 s.counts)

/-- 1 if the look publishes. -/
def publishesAt (s : State) (spot slot time most : UInt64) : UInt64 :=
  publishes (sampleAt s slot time) (seededAfter s spot slot time most) (runAfter s spot slot time most)
    (low16 s.counts)

/-- What a look `x` at `slot` and `time` made of the state `s`, apart from the flag "settled". -/
structure Looks (s : State) (x : Looked) (slot time : UInt64) (r : Step) (most low high : UInt64) : Prop where
  fits : priceFits x.spot = true
  most_is : (Scalar.mulDiv s.mark (top16 s.timing) BPS).eval = .ok most
  low_is : (Scalar.mulDiv r.mark (third16 s.counts) BPS).eval = .ok low
  high_is : (Scalar.mulDiv r.mark (top16 s.counts) BPS).eval = .ok high
  state : r.state = (s.state &&& (0xFF : UInt64)) ||| (((s.state >>> 8) &&& 0xFF) <<< 8) ||| (((s.state >>> 16) &&& 0xFF) <<< 16)
    ||| (seededAfter s x.spot slot time most <<< 24) ||| (runAfter s x.spot slot time most <<< 32)
  mark : r.mark = pick (sampleAt s slot time != 0) (clamp (valueOf s x.spot) s.mark most) s.mark
  pending : r.pending = pick ((staleAt s slot ||| sampleAt s slot time) != 0) x.spot
    (nearest s.pending x.spot s.mark)
  pendingSlot : r.pendingSlot = pick ((staleAt s slot ||| sampleAt s slot time) != 0) slot s.pendingSlot
  pendingTime : r.pendingTime = pick ((staleAt s slot ||| sampleAt s slot time) != 0) time s.pendingTime
  price : r.price = pick (publishesAt s x.spot slot time most != 0) r.mark s.price
  conf : r.conf = pick (publishesAt s x.spot slot time most != 0) (confidence (distance x.spot r.mark) low high) s.conf
  publishTime : r.publishTime = pick (publishesAt s x.spot slot time most != 0) time s.publishTime
  postedSlot : r.postedSlot = pick (publishesAt s x.spot slot time most != 0) slot s.postedSlot
  obsSlot : r.obsSlot = pick (publishesAt s x.spot slot time most != 0) slot s.obsSlot
  signedSlot : r.signedSlot = pick (publishesAt s x.spot slot time most != 0) slot s.signedSlot
  gap : r.gap = pick (staleAt s slot != 0) (distance x.spot s.mark)
    (pick (sampleAt s slot time != 0) (distance (valueOf s x.spot) r.mark) s.gap)
  span : r.span = nextSpan (runAfter s x.spot slot time most) s.span (slot - s.pendingSlot) (sampleAt s slot time)
  reserve : r.reserve = x.reserve
  hopReserve : r.hopReserve = x.hopReserve
  burnedBps : r.burnedBps = x.burnedBps
  look : r.look = lookWord x.spot r.mark slot
  lookPrice : r.lookPrice = x.spot

theorem stepped {s : State} {x : Looked} {slot time : UInt64} {r : Step}
    (h : (step s x slot time).eval = .ok r) : ∃ most low high, Looks s x slot time r most low high := by
  unfold step at h
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure] at h
  obtain ⟨_, fits, most, most_is, low, low_is, high, high_is, _, _, rfl⟩ := h
  exact ⟨most, low, high, fits, most_is, low_is, high_is, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### What the reads of a look say -/

/-- The words of a pool's price account, as they stand in its data. -/
def stateOf (data : ByteArray) : State where
  state := byteArrayReadU64 data 8
  mark := byteArrayReadU64 data 16
  pending := byteArrayReadU64 data 24
  pendingSlot := byteArrayReadU64 data 32
  pendingTime := byteArrayReadU64 data 101
  timing := byteArrayReadU64 data 109
  counts := byteArrayReadU64 data 117
  unitWord := byteArrayReadU64 data 232
  price := byteArrayReadU64 data 73
  conf := byteArrayReadU64 data 81
  publishTime := byteArrayReadU64 data 93
  postedSlot := byteArrayReadU64 data 125
  obsSlot := byteArrayReadU64 data 200
  signedSlot := byteArrayReadU64 data 208
  gap := byteArrayReadU64 data 240
  span := byteArrayReadU64 data 248
  calm := byteArrayReadU64 data 280
  settled := byteArrayReadU64 data 296

theorem readState_ok {n l : Nat} {x : Inputs (Fin n.succ)} {s : State}
    (h : (readState (n := n) (l := l)).eval x = .ok s) : s = stateOf (x.acct 0).data := by
  unfold readState at h
  query_ok [stateOf] at h
  exact h.symm

theorem kindIs_ok {n l : Nat} {x : Inputs (Fin n.succ)} {kind : UInt8} {u : Unit}
    (h : (kindIs (n := n) (l := l) kind).eval x = .ok u) :
    x.ix.size % 2 ^ 64 = 1 ∧ byteArrayRead (x.acct 0).data 8 = kind := by
  unfold kindIs at h
  query_ok [] at h
  exact ⟨by simpa using congrArg UInt64.toNat h.1, h.2⟩

end PerpUpG0004.PriceStep
