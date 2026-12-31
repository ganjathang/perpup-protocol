-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import MatcherCurve

/-!
# The rule as a whole

`quote_cases` says what `Policy.quote` answers for every pool that `Init` accepts and every row with a mark, a band
and a quantity: one of four refusals, or a price and a quantity. No number that Core can send overflows.
-/
set_option autoImplicit false

namespace PerpUpG0004.Matcher.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator PerpUpG0004.Matcher PerpUpG0004.Matcher.Policy

/-! ### The numbers of a row -/

/-- The fill reduces what the pool holds: it holds contracts, and the taker is on that side. -/
def Reduces (a : Ask) : Prop :=
  a.makerContracts.toNat ≠ 0 ∧
    ((a.makerSide = 1 ∧ a.takerBuys ≠ 0) ∨ (a.makerSide = 2 ∧ a.takerBuys = 0))

instance (a : Ask) : Decidable (Reduces a) := inferInstanceAs (Decidable (_ ∧ _))

/-- The recorded distance leaves room for the sum with the half-spread. It counts only for a fill that adds, and what
`CheckMark` records from a price of the price program is far smaller (`recorded_gap_small`). -/
def GapFits (a : Ask) : Prop := Reduces a ∨ a.gapBps.toNat < 2 ^ 63

/-- What the rule needs of a row. Core sends nothing else. -/
structure Valid (a : Ask) : Prop where
  mark0 : 0 < a.mark.toNat
  mark : a.mark.toNat ≤ 1000000000000
  band : a.bandBps.toNat ≤ 10000
  qty : 0 < a.qty.toNat
  gap : GapFits a

/-- What a fill needs before anything is calculated: it reduces the pool, or its price is not old and `CheckMark` accepted
its mark in this slot. -/
def Allowed (a : Ask) : Prop := Reduces a ∨ (a.oldPrice = 0 ∧ a.checked ≠ 0)

/-- A fill that reduces the pool waits for a look of its slot: its price is not old, it has no such look, and the last
recorded one is recent. -/
def Waits (a : Ask) : Prop := Reduces a ∧ a.oldPrice = 0 ∧ a.lookNow = 0 ∧ a.lookRecent ≠ 0

instance (a : Ask) : Decidable (Waits a) := inferInstanceAs (Decidable (_ ∧ _))

/-- How far a look of this slot lies from the mark on the taker's side of it. -/
def awayN (mark look buys now : UInt64) : Nat :=
  if now = 0 then 0 else if buys ≠ 0 then look.toNat - mark.toNat
  else if look = 0 then 0 else mark.toNat - look.toNat

/-- How far the worst for the taker of the mark, the follower and the look of this slot lies from the mark, in ticks. A
recorded number above `MAX_PRICE` counts as none. -/
def farN (a : Ask) : Nat :=
  max (awayN a.mark (recorded a.follower) a.takerBuys 1) (awayN a.mark (recorded a.lookPrice) a.takerBuys a.lookNow)

/-- The same in basis points of the mark, rounded up. -/
def farBpsN (a : Ask) : Nat := Spec.ceil (farN a * 10000) a.mark.toNat

/-- The half-spread of a fill that adds: the setting, what a Pyth price adds and the distance to the worst recorded price,
in basis points. -/
def wideN (p : Pool) (a : Ask) : Nat := p.halfSpread.toNat + a.gapBps.toNat + farBpsN a

/-- How far the look of the window that lies against the taker is from the mark, in ticks: for a buy the highest, for a
sale the lowest. -/
def windowFarN (a : Ask) : Nat :=
  awayN a.mark (recorded (if a.takerBuys ≠ 0 then a.high else a.low)) a.takerBuys 1

/-- The half-spread of a fill that adds with that look counted too, in basis points. -/
def widerN (p : Pool) (a : Ask) : Nat :=
  p.halfSpread.toNat + a.gapBps.toNat + Spec.ceil (max (farN a) (windowFarN a) * 10000) a.mark.toNat

def capN (p : Pool) (a : Ask) : Nat :=
  min (min p.money.toNat p.depth.toNat * 1000000 / (15 * a.mark.toNat)) 10000000000000

/-- Where the price line gets steeper. -/
def kneeN (p : Pool) (a : Ask) : Nat := min (capN p a) p.maxOi.toNat

theorem knee_le (p : Pool) (a : Ask) : kneeN p a ≤ 10000000000000 := by
  unfold kneeN capN; omega

/-- The program's limit is `maxOi`, whatever the pool's money and the mark have become, and its knee is this one. -/
theorem reach_ok (p : Pool) (a : Ask) {cap : UInt64} (h : cap.toNat = capN p a) :
    (reach cap p.maxOi).limit = p.maxOi ∧ (reach cap p.maxOi).knee.toNat = kneeN p a := by
  refine ⟨rfl, ?_⟩
  unfold reach kneeN
  dsimp only
  rw [Math.select64_eq, ← h]
  simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le]
  split <;> omega

def roomN (p : Pool) (a : Ask) : Nat :=
  if Reduces a then a.makerContracts.toNat else p.maxOi.toNat - a.makerContracts.toNat

def sizeN (p : Pool) (a : Ask) : Nat := min a.qty.toNat (roomN p a)

/-- The most that the mark can be moved against the taker and stay a price. -/
def priceRoomN (a : Ask) : Nat :=
  if a.takerBuys ≠ 0 then 1000000000000 - a.mark.toNat else a.mark.toNat - 1

/-- The most that the price may differ from the mark, in ticks: Core's band, and for a fill that reduces the pool, no
price outside `1 .. MAX_PRICE`. -/
def ticksN (a : Ask) : Nat :=
  if Reduces a then min (a.mark.toNat * a.bandBps.toNat / 10000) (priceRoomN a)
  else a.mark.toNat * a.bandBps.toNat / 10000

/-- The same in whole basis points of the mark. -/
def ceilingN (a : Ask) : Nat := ticksN a * 10000 / a.mark.toNat

/-- The distance for the row's own look. -/
def againstN (a : Ask) : Nat := awayN a.mark a.lookPrice a.takerBuys a.lookNow

/-- The half-spread of a fill that reduces the pool, in ticks. -/
def baseN (p : Pool) (a : Ask) : Nat := Spec.ceil (a.mark.toNat * min p.halfSpread.toNat (ceilingN a)) 10000

/-- The half-spread that the price line of a fill that adds starts from: with the window up to the ceiling, where the whole
band is a price; else without it. -/
def lineN (p : Pool) (a : Ask) : Nat :=
  if ticksN a ≤ priceRoomN a then min (widerN p a) (ceilingN a) else wideN p a

/-- The distance of the fill from the mark, in ticks. -/
def distanceN (p : Pool) (a : Ask) : Nat :=
  if a.oldPrice ≠ 0 then 0
  else if Reduces a then min (ticksN a) (baseN p a + againstN a)
  else Spec.delta a.mark.toNat (kneeN p a) p.baseCapacity.toNat (lineN p a) p.skew.toNat p.slope.toNat (ceilingN a)
    a.makerContracts.toNat (sizeN p a)

/-- A fill that the rule refuses for its price: it adds to the pool, and the widened half-spread or the line's
distance does not fit. -/
def CutOff (p : Pool) (a : Ask) : Prop :=
  ¬ Reduces a ∧ (ceilingN a < wideN p a ∨ priceRoomN a < distanceN p a)

instance (p : Pool) (a : Ask) : Decidable (CutOff p a) := inferInstanceAs (Decidable (_ ∧ _))

theorem ticks_le_band (a : Ask) : ticksN a ≤ a.mark.toNat * a.bandBps.toNat / 10000 := by
  unfold ticksN
  split
  · exact Nat.min_le_left _ _
  · exact Nat.le_refl _

/-- A fill that reduces the pool is never quoted outside `1 .. MAX_PRICE`. -/
theorem ticks_le_room (a : Ask) (red : Reduces a) : ticksN a ≤ priceRoomN a := by
  unfold ticksN
  rw [ite_eq_left red]
  exact Nat.min_le_right _ _

theorem ceiling_le (a : Ask) (v : Valid a) :
    ceilingN a ≤ 10000 ∧ Spec.ceil (a.mark.toNat * ceilingN a) 10000 ≤ ticksN a := by
  have m0 := v.mark0
  have inBand : ticksN a ≤ a.mark.toNat := by
    refine Nat.le_trans (ticks_le_band a) ?_
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm 10000]; exact Nat.mul_le_mul_left _ v.band)
  refine ⟨?_, ?_⟩
  · unfold ceilingN
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm a.mark.toNat, Nat.mul_comm 10000]; exact Nat.mul_le_mul_right _ inBand)
  · rw [Spec.ceil_le_iff (by decide)]
    unfold ceilingN
    exact Nat.mul_div_le _ _

theorem distance_le (p : Pool) (a : Ask) (v : Valid a) (room : 0 < roomN p a) :
    distanceN p a ≤ ticksN a := by
  have ⟨_, ticks⟩ := ceiling_le a v
  unfold distanceN
  split
  · exact Nat.zero_le _
  split
  · exact Nat.min_le_left _ _
  · have q : 0 < sizeN p a := by
      unfold sizeN
      have := v.qty
      omega
    exact Nat.le_trans (Spec.delta_bounds _ _ _ _ _ _ _ _ _ q).2 ticks

/-- What is quoted is a price: the distance fits below `MAX_PRICE` and above 0. -/
theorem distance_room (p : Pool) (a : Ask) (v : Valid a) (room : 0 < roomN p a)
    (fits : ¬ CutOff p a) : distanceN p a ≤ priceRoomN a := by
  by_cases r : Reduces a
  · exact Nat.le_trans (distance_le p a v room) (ticks_le_room a r)
  · exact Nat.le_of_not_lt fun far => fits ⟨r, .inr far⟩

/-! ### The steps -/

theorem require_ok {α : Type} {b : Bool} {e : UInt64} {f : Unit → Scalar α} (h : b = true) :
    (Scalar.require b e >>= f).eval = (f ()).eval := by
  subst h; rfl

theorem require_err {α : Type} {b : Bool} {e : UInt64} {f : Unit → Scalar α} (h : b = false) :
    (Scalar.require b e >>= f).eval = .error e := by
  subst h; rfl

/-- Apart from `capacity_ok`, as `omega` leaves a term there on which the second kernel runs out of stack. -/
theorem under_max {q r : Nat} (whole : q < 10000000) (rest : r < 1000000) : q * 1000000 + r ≤ 10000000000000 := by
  omega

theorem capacity_ok (p : Pool) (a : Ask) (v : Valid a) :
    ∃ cap, (capacity p.money p.depth a.mark).eval = .ok cap ∧ cap.toNat = capN p a := by
  have m := v.mark
  have m0 := v.mark0
  have fifteen : (INVENTORY_DEN : UInt64).toNat = 15 := by decide
  have maxOi : (MAX_OI / POS_SCALE : UInt64).toNat = 10000000 := by decide
  have scale : (POS_SCALE : UInt64).toNat = 1000000 := by decide
  have top : (MAX_OI : UInt64).toNat = 10000000000000 := by decide
  have per : (INVENTORY_DEN * a.mark).toNat = 15 * a.mark.toNat := by
    rw [mul_nat (by rw [fifteen]; omega), fifteen]
  generalize fundsDef : Math.select64 (p.money ≤ p.depth) p.money p.depth = funds
  have fundsVal : funds.toNat = min p.money.toNat p.depth.toNat := by
    rw [← fundsDef, Math.select64_eq]
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le]
    split <;> omega
  have quot : (funds / (INVENTORY_DEN * a.mark)).toNat = funds.toNat / (15 * a.mark.toNat) := by
    rw [UInt64.toNat_div, per]
  -- `funds * 10^6 / per` reaches `MAX_OI` exactly when `funds / per` reaches `MAX_OI / 10^6`
  have large : funds.toNat * 1000000 / (15 * a.mark.toNat) = funds.toNat / (15 * a.mark.toNat) * 1000000
      + funds.toNat % (15 * a.mark.toNat) * 1000000 / (15 * a.mark.toNat) := by
    have d0 : 0 < 15 * a.mark.toNat := by omega
    have split : funds.toNat * 1000000 = funds.toNat % (15 * a.mark.toNat) * 1000000
        + (15 * a.mark.toNat) * (funds.toNat / (15 * a.mark.toNat) * 1000000) := by
      have h := Nat.div_add_mod funds.toNat (15 * a.mark.toNat)
      generalize funds.toNat / (15 * a.mark.toNat) = q at h ⊢
      generalize funds.toNat % (15 * a.mark.toNat) = r at h ⊢
      rw [← h]
      grind
    rw [split, Nat.add_mul_div_left _ _ d0]
    exact Nat.add_comm _ _
  have low : funds.toNat % (15 * a.mark.toNat) * 1000000 / (15 * a.mark.toNat) < 1000000 := by
    have d0 : 0 < 15 * a.mark.toNat := by omega
    refine Nat.div_lt_of_lt_mul ?_
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ d0) (by decide)
  unfold capacity
  dsimp only
  rw [fundsDef, Scalar.eval_ite]
  unfold capN
  rw [← fundsVal]
  by_cases big : 10000000 ≤ funds.toNat / (15 * a.mark.toNat)
  · rw [ite_eq_left (decide_eq_true (UInt64.le_iff_toNat_le.mpr (by rw [maxOi, quot]; exact big)))]
    exact ⟨_, rfl, by
      have := Nat.mul_le_mul_right 1000000 big
      rw [top, large]
      exact (Nat.min_eq_right (Nat.le_trans this (Nat.le_add_right _ _))).symm⟩
  · rw [ite_eq_right (fun h => big (by
      have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true h)
      rw [maxOi, quot] at this
      exact this))]
    have fits : funds.toNat * (POS_SCALE : UInt64).toNat / (INVENTORY_DEN * a.mark).toNat < 2 ^ 64 := by
      have : funds.toNat / (15 * a.mark.toNat) < 10000000 := by omega
      rw [scale, per, large]; omega
    obtain ⟨q, run, val⟩ := mulDiv_ok funds POS_SCALE (INVENTORY_DEN * a.mark) (by rw [per]; omega) fits
    rw [scale, per] at val
    refine ⟨q, run, ?_⟩
    rw [val, large]
    exact (Nat.min_eq_left (under_max (Nat.lt_of_not_le big) low)).symm

theorem priceRoom_val (a : Ask) (v : Valid a) : (priceRoom a.mark a.takerBuys).toNat = priceRoomN a := by
  have m := v.mark
  have m0 := v.mark0
  have price : (MAX_PRICE : UInt64).toNat = 1000000000000 := by decide
  have one : (1 : UInt64).toNat = 1 := by decide
  unfold priceRoom priceRoomN
  rw [Math.select64_eq]
  by_cases buys : a.takerBuys = 0
  · rw [ite_eq_right (by simp [buys]), ite_eq_right (by simp [buys]), sub_nat (by rw [one]; omega), one]
  · rw [ite_eq_left (by simp [buys]), ite_eq_left buys, sub_nat (by rw [price]; omega), price]

theorem reduces_iff (a : Ask) : reduces a = true ↔ Reduces a := by
  have zero : a.makerContracts.toNat ≠ 0 ↔ a.makerContracts ≠ 0 :=
    not_congr ⟨fun h => UInt64.toNat_inj.mp (by simpa using h), fun h => by rw [h]; rfl⟩
  have long : SIDE_LONG.toUInt64 = 1 := by decide
  have short : SIDE_SHORT.toUInt64 = 2 := by decide
  unfold reduces Reduces
  rw [zero, long, short]
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]

theorem ticks_ok (a : Ask) (v : Valid a) :
    ∃ t, (ceilingTicks a.mark a.bandBps a.takerBuys !reduces a).eval = .ok t ∧ t.toNat = ticksN a := by
  have m := v.mark
  have bps : (BPS_DEN : UInt64).toNat = 10000 := by decide
  have prod : a.mark.toNat * a.bandBps.toNat ≤ 1000000000000 * 10000 := Nat.mul_le_mul m v.band
  obtain ⟨inBand, run, val⟩ := mulDiv_ok a.mark a.bandBps BPS_DEN (by rw [bps]; decide) (by rw [bps]; omega)
  rw [bps] at val
  unfold ceilingTicks
  rw [bind_ok run]
  refine ⟨_, rfl, ?_⟩
  rw [Math.select64_eq]
  unfold ticksN
  by_cases r : Reduces a
  · rw [(reduces_iff a).mpr r, ite_eq_right (by decide), ite_eq_left r, Math.select64_eq, ← priceRoom_val a v, ← val]
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le]
    split <;> omega
  · rw [Bool.eq_false_iff.mpr (mt (reduces_iff a).mp r), ite_eq_left (by decide), ite_eq_right r, val]

theorem away_val (mark look buys now : UInt64) :
    (Math.select64 (now != 0) (against mark look buys) 0).toNat = awayN mark look buys now := by
  have zero : (0 : UInt64).toNat = 0 := by decide
  unfold awayN against
  simp only [Math.select64_eq, bne_iff_ne, beq_iff_eq, decide_eq_true_eq, ne_eq]
  by_cases n : now = 0
  · simp [n]
  by_cases b : buys = 0
  · by_cases z : look = 0
    · simp [n, b, z]
    by_cases l : look < mark
    · have := UInt64.lt_iff_toNat_lt.mp l
      simp [n, b, z, l]
      exact sub_nat (by omega)
    · have := mt UInt64.lt_iff_toNat_lt.mpr l
      simp [n, b, z, l]
      omega
  · by_cases l : mark < look
    · have := UInt64.lt_iff_toNat_lt.mp l
      simp [n, b, l]
      exact sub_nat (by omega)
    · have := mt UInt64.lt_iff_toNat_lt.mpr l
      simp [n, b, l]
      omega

theorem reducing_ok (mark flat ticks buys look now : UInt64) (m : mark.toNat ≤ 1000000000000) (f : flat.toNat ≤ 10000)
    (t : ticks.toNat ≤ 1000000000000) (fits : Spec.ceil (mark.toNat * flat.toNat) 10000 ≤ ticks.toNat) :
    ∃ d, (reducing mark flat ticks buys look now).eval = .ok d ∧
      d.toNat = min ticks.toNat (Spec.ceil (mark.toNat * flat.toNat) 10000 + awayN mark look buys now) := by
  obtain ⟨base, run, val⟩ := ticksUp_ok mark flat m f
  unfold reducing
  rw [bind_ok run]
  refine ⟨_, rfl, ?_⟩
  have away := away_val mark look buys now
  generalize Math.select64 (now != 0) (against mark look buys) 0 = w at away ⊢
  have cut : (Math.select64 (w <= ticks) w ticks).toNat = min w.toNat ticks.toNat := by
    rw [Math.select64_eq]
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le]
    split <;> omega
  generalize Math.select64 (w <= ticks) w ticks = c at cut ⊢
  have sum : (base + c).toNat = base.toNat + c.toNat := add_nat (by omega)
  rw [Math.select64_eq]
  simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le]
  split <;> omega

theorem recorded_le (price : UInt64) : (recorded price).toNat ≤ 1000000000000 := by
  have top : (MAX_PRICE : UInt64).toNat = 1000000000000 := by decide
  have zero : (0 : UInt64).toNat = 0 := by decide
  unfold recorded
  rw [Math.select64_eq]
  simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, top]
  split <;> omega

theorem against_val (mark look buys : UInt64) : (against mark look buys).toNat = awayN mark look buys 1 := by
  have := away_val mark look buys 1
  rwa [Math.select64_eq, ite_eq_left (by decide)] at this

theorem worst_val (mark follower look buys now : UInt64) : (worst mark follower look buys now).toNat =
    max (awayN mark (recorded follower) buys 1) (awayN mark (recorded look) buys now) := by
  have f := against_val mark (recorded follower) buys
  have l := away_val mark (recorded look) buys now
  unfold worst
  dsimp only
  generalize against mark (recorded follower) buys = x at f ⊢
  generalize Math.select64 (now != 0) (against mark (recorded look) buys) 0 = y at l ⊢
  rw [Math.select64_eq]
  simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le]
  split <;> omega

theorem awayN_le (mark look buys now : UInt64) (m : mark.toNat ≤ 1000000000000) (l : look.toNat ≤ 1000000000000) :
    awayN mark look buys now ≤ 1000000000000 := by
  unfold awayN
  repeat' split
  all_goals omega

theorem far_le (a : Ask) (m : a.mark.toNat ≤ 1000000000000) : farN a ≤ 1000000000000 :=
  Nat.max_le.mpr ⟨awayN_le _ _ _ _ m (recorded_le _), awayN_le _ _ _ _ m (recorded_le _)⟩

theorem farBps_le (a : Ask) (v : Valid a) : farBpsN a ≤ 10000000000000000 := by
  have := far_le a v.mark
  have m0 := v.mark0
  unfold farBpsN
  rw [Spec.ceil_le_iff m0]
  exact Nat.le_trans (Nat.mul_le_mul_right 10000 this) (Nat.le_mul_of_pos_right _ m0)

/-- The half-spread of the program for a distance `far` in ticks, without a wrap. -/
theorem spread_val (p : Pool) (a : Ask) (v : Valid a) (half : p.halfSpread.toNat ≤ 10000) (g : a.gapBps.toNat < 2 ^ 63)
    (away : UInt64) (far : Nat) (val : away.toNat = far) (small : far ≤ 1000000000000) :
    (additionSpread p.halfSpread a.gapBps a.mark away).toNat =
      p.halfSpread.toNat + a.gapBps.toNat + Spec.ceil (far * 10000) a.mark.toNat := by
  have m := v.mark
  have m0 := v.mark0
  have bpsLe : Spec.ceil (far * 10000) a.mark.toNat ≤ 10000000000000000 := by
    rw [Spec.ceil_le_iff m0]
    exact Nat.le_trans (Nat.mul_le_mul_right 10000 small) (Nat.le_mul_of_pos_right _ m0)
  have bps : (BPS_DEN : UInt64).toNat = 10000 := by decide
  have one : (1 : UInt64).toNat = 1 := by decide
  have prod : (away * BPS_DEN).toNat = far * 10000 := by
    rw [mul_nat (by rw [val, bps]; omega), val, bps]
  have less : (a.mark - 1).toNat = a.mark.toNat - 1 := by rw [sub_nat (by rw [one]; omega), one]
  have top : (away * BPS_DEN + (a.mark - 1)).toNat = far * 10000 + (a.mark.toNat - 1) := by
    rw [add_nat (by rw [prod, less]; omega), prod, less]
  have part : ((away * BPS_DEN + (a.mark - 1)) / a.mark).toNat = Spec.ceil (far * 10000) a.mark.toNat := by
    rw [UInt64.toNat_div, top]
    unfold Spec.ceil
    congr 1
    omega
  unfold additionSpread
  have sum : (p.halfSpread + a.gapBps).toNat = p.halfSpread.toNat + a.gapBps.toNat := add_nat (by omega)
  rw [add_nat (by rw [sum, part]; omega), sum, part]

/-- The half-spread of the program is `wideN`, without a wrap. -/
theorem wide_val (p : Pool) (a : Ask) (v : Valid a) (half : p.halfSpread.toNat ≤ 10000) (g : a.gapBps.toNat < 2 ^ 63) :
    (additionSpread p.halfSpread a.gapBps a.mark
      (worst a.mark a.follower a.lookPrice a.takerBuys a.lookNow)).toNat = wideN p a :=
  spread_val p a v half g _ _ (worst_val ..) (far_le a v.mark)

/-- The same with the look of the window. -/
theorem wider_val (p : Pool) (a : Ask) (v : Valid a) (half : p.halfSpread.toNat ≤ 10000) (g : a.gapBps.toNat < 2 ^ 63)
    (far seen : UInt64) (f : far.toNat = farN a) (s : seen.toNat = windowFarN a) :
    (additionSpread p.halfSpread a.gapBps a.mark (Math.select64 (seen <= far) far seen)).toNat = widerN p a := by
  have m0 := v.mark0
  have m := v.mark
  have most : (Math.select64 (seen <= far) far seen).toNat = max (farN a) (windowFarN a) := by
    rw [Math.select64_eq]
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le]
    split <;> omega
  have small : max (farN a) (windowFarN a) ≤ 1000000000000 :=
    Nat.max_le.mpr ⟨far_le a m, awayN_le _ _ _ _ m (recorded_le _)⟩
  generalize Math.select64 (seen <= far) far seen = x at most ⊢
  exact spread_val p a v half g x _ most small

theorem window_far (a : Ask) :
    (against a.mark (recorded (Math.select64 (a.takerBuys != 0) a.high a.low)) a.takerBuys).toNat = windowFarN a := by
  have pick : Math.select64 (a.takerBuys != 0) a.high a.low = if a.takerBuys ≠ 0 then a.high else a.low := by
    rw [Math.select64_eq]
    simp only [bne_iff_ne]
  rw [pick, against_val]
  rfl

theorem wider_ge (p : Pool) (a : Ask) : wideN p a ≤ widerN p a := by
  unfold wideN widerN farBpsN
  exact Nat.add_le_add_left (Spec.ceil_mono (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))) _

theorem widerBps_le (p : Pool) (a : Ask) (v : Valid a) (half : p.halfSpread.toNat ≤ 10000) (g : a.gapBps.toNat < 2 ^ 63) :
    widerN p a < 2 ^ 63 + 2 ^ 62 := by
  have m0 := v.mark0
  have small : max (farN a) (windowFarN a) ≤ 1000000000000 :=
    Nat.max_le.mpr ⟨far_le a v.mark, awayN_le _ _ _ _ v.mark (recorded_le _)⟩
  have : Spec.ceil (max (farN a) (windowFarN a) * 10000) a.mark.toNat ≤ 10000000000000000 := by
    rw [Spec.ceil_le_iff m0]
    exact Nat.le_trans (Nat.mul_le_mul_right 10000 small) (Nat.le_mul_of_pos_right _ m0)
  unfold widerN
  omega

/-- The half-spread that the price line starts from is never narrower than the one of the three recorded prices, where
that one is within the ceiling. -/
theorem line_ge (p : Pool) (a : Ask) (within : wideN p a ≤ ceilingN a) : wideN p a ≤ lineN p a := by
  unfold lineN
  split
  · exact Nat.le_min.mpr ⟨wider_ge p a, within⟩
  · exact Nat.le_refl _

/-! ### What the rule answers -/

theorem quote_cases (p : Pool) (a : Ask) (f : SettingsFit p) (v : Valid a) :
    (¬ Reduces a ∧ a.oldPrice ≠ 0 ∧ (quote p a).eval = .error PErr.oracleStale) ∨
    (¬ Reduces a ∧ a.oldPrice = 0 ∧ a.checked = 0 ∧ (quote p a).eval = .error errMarkNotChecked) ∨
    (Waits a ∧ (quote p a).eval = .error errLookNeeded) ∨
    (Allowed a ∧ ¬ Waits a ∧ roomN p a = 0 ∧ (quote p a).eval = .error PErr.oiLimitExceeded) ∨
    (Allowed a ∧ ¬ Waits a ∧ 0 < roomN p a ∧ CutOff p a ∧
      (quote p a).eval = .error PErr.execPriceClamp) ∨
    (Allowed a ∧ ¬ Waits a ∧ 0 < roomN p a ∧ ¬ CutOff p a ∧ ∃ r, (quote p a).eval = .ok r ∧
      r.qty.toNat = sizeN p a ∧
      r.price.toNat = if a.takerBuys ≠ 0 then a.mark.toNat + distanceN p a
        else a.mark.toNat - distanceN p a) := by
  have m := v.mark
  have m0 := v.mark0
  have price : (MAX_PRICE : UInt64).toNat = 1000000000000 := by decide
  have bps : (BPS_DEN : UInt64).toNat = 10000 := by decide
  have zero : (0 : UInt64).toNat = 0 := by decide
  have valid : (decide (0 < a.mark) && decide (a.mark ≤ MAX_PRICE) && decide (a.bandBps ≤ BPS_DEN)
      && decide (0 < a.qty)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, price, bps, zero]
    exact ⟨⟨⟨m0, m⟩, v.band⟩, v.qty⟩
  unfold quote
  rw [require_ok valid]
  dsimp only
  by_cases stale : ¬ Reduces a ∧ a.oldPrice ≠ 0
  · refine .inl ⟨stale.1, stale.2, require_err ?_⟩
    have : reduces a = false := Bool.eq_false_iff.mpr fun h => stale.1 ((reduces_iff a).mp h)
    simp [this, stale.2]
  have young : Reduces a ∨ a.oldPrice = 0 := by
    by_cases r : Reduces a
    · exact .inl r
    · exact .inr (Decidable.byContradiction fun old => stale ⟨r, old⟩)
  refine .inr ?_
  have allowed : (reduces a || a.oldPrice == 0) = true := by
    rcases young with r | old
    · simp [(reduces_iff a).mpr r]
    · simp [old]
  rw [require_ok allowed]
  by_cases unchecked : ¬ Reduces a ∧ a.checked = 0
  · refine .inl ⟨unchecked.1, young.resolve_left unchecked.1, unchecked.2, require_err ?_⟩
    have : reduces a = false := Bool.eq_false_iff.mpr fun h => unchecked.1 ((reduces_iff a).mp h)
    simp [this, unchecked.2]
  have may : Allowed a := by
    by_cases r : Reduces a
    · exact .inl r
    · exact .inr ⟨young.resolve_left r, fun no => unchecked ⟨r, no⟩⟩
  refine .inr ?_
  have seen : (reduces a || a.checked != 0) = true := by
    rcases may with r | ⟨_, c⟩
    · simp [(reduces_iff a).mpr r]
    · simp [c]
  rw [require_ok seen]
  by_cases waits : Waits a
  · refine .inl ⟨waits, require_err ?_⟩
    simp [(reduces_iff a).mpr waits.1, waits.2.1, waits.2.2.1, waits.2.2.2]
  refine .inr ?_
  have looked : (!reduces a || a.oldPrice != 0 || a.lookNow != 0 || a.lookRecent == 0) = true := by
    by_cases r : Reduces a
    · by_cases old : a.oldPrice = 0
      · by_cases now : a.lookNow = 0
        · have : a.lookRecent = 0 := Decidable.byContradiction fun h => waits ⟨r, old, now, h⟩
          simp [this]
        · simp [now]
      · simp [old]
    · have : reduces a = false := Bool.eq_false_iff.mpr (mt (reduces_iff a).mp r)
      simp [this]
  rw [require_ok looked]
  have half := f.half
  generalize farDef : worst a.mark a.follower a.lookPrice a.takerBuys a.lookNow = far
  generalize wideDef : additionSpread p.halfSpread a.gapBps a.mark far = wide
  have wideVal : ¬ Reduces a → wide.toNat = wideN p a := fun r => by
    rw [← wideDef, ← farDef]
    exact wide_val p a v half (v.gap.resolve_left r)
  generalize seenDef : against a.mark (recorded (Math.select64 (a.takerBuys != 0) a.high a.low)) a.takerBuys = seen
  generalize widerDef : additionSpread p.halfSpread a.gapBps a.mark (Math.select64 (seen <= far) far seen) = wider
  have widerVal : ¬ Reduces a → wider.toNat = widerN p a := fun r => by
    rw [← widerDef]
    exact wider_val p a v half (v.gap.resolve_left r) far seen (by rw [← farDef]; exact worst_val ..)
      (by rw [← seenDef]; exact window_far a)
  obtain ⟨cap, runCap, valCap⟩ := capacity_ok p a v
  rw [bind_ok runCap]
  -- the numbers of the program
  obtain ⟨limitVal, kneeVal⟩ := reach_ok p a valCap
  generalize reach cap p.maxOi = to at limitVal kneeVal
  have limitLe : to.limit.toNat ≤ 10000000000000 := by
    rw [limitVal]; exact f.maxOi
  generalize roomDef : Math.select64 (reduces a) a.makerContracts
    (Math.select64 (a.makerContracts ≤ to.limit) (to.limit - a.makerContracts) 0) = room
  have roomVal : room.toNat = roomN p a := by
    rw [← roomDef]
    unfold roomN
    rw [← limitVal]
    by_cases r : Reduces a
    · rw [Math.select64_eq, ite_eq_left ((reduces_iff a).mpr r), ite_eq_left r]
    · rw [Math.select64_eq, ite_eq_right (mt (reduces_iff a).mp r), ite_eq_right r, Math.select64_eq]
      simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le]
      split
      · rw [sub_nat (by omega)]
      · rw [zero]; omega
  by_cases empty : roomN p a = 0
  · refine .inl ⟨may, waits, empty, require_err ?_⟩
    simp only [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, zero, roomVal]
    omega
  have some : 0 < roomN p a := Nat.pos_of_ne_zero empty
  refine .inr ?_
  have roomPos : decide (0 < room) = true := by
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, zero, roomVal]
    exact some
  rw [require_ok roomPos]
  generalize sizeDef : Math.select64 (a.qty ≤ room) a.qty room = size
  have sizeVal : size.toNat = sizeN p a := by
    rw [← sizeDef, Math.select64_eq]
    unfold sizeN
    rw [← roomVal]
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le]
    split <;> omega
  obtain ⟨ticks, runTicks, valTicks⟩ := ticks_ok a v
  have ⟨ceilingLe, _⟩ := ceiling_le a v
  have ticksLe : ticks.toNat ≤ a.mark.toNat := by
    rw [valTicks]
    refine Nat.le_trans (ticks_le_band a) ?_
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm 10000]; exact Nat.mul_le_mul_left _ v.band)
  have cfits : ticks.toNat * (BPS_DEN : UInt64).toNat / a.mark.toNat < 2 ^ 64 := by
    have : ticks.toNat * 10000 / a.mark.toNat ≤ 10000 :=
      Nat.div_le_of_le_mul (by rw [Nat.mul_comm a.mark.toNat, Nat.mul_comm 10000]; exact Nat.mul_le_mul_right _ ticksLe)
    rw [bps]; omega
  obtain ⟨ceiling, runC, valC⟩ := mulDiv_ok ticks BPS_DEN a.mark m0 cfits
  have valCeiling : ceiling.toNat = ceilingN a := by rw [valC, bps, valTicks]; rfl
  rw [bind_ok runTicks, bind_ok runC]
  generalize flatDef : Math.select64 (p.halfSpread ≤ ceiling) p.halfSpread ceiling = flat
  have flatVal : flat.toNat = min p.halfSpread.toNat (ceilingN a) := by
    rw [← flatDef, Math.select64_eq, ← valCeiling]
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le]
    split <;> omega
  generalize lineDef : Math.select64 (ticks <= priceRoom a.mark a.takerBuys)
    (Math.select64 (wider <= ceiling) wider ceiling) wide = line
  have lineVal : ¬ Reduces a → line.toNat = lineN p a := fun r => by
    rw [← lineDef]
    unfold lineN
    have cut : (Math.select64 (wider <= ceiling) wider ceiling).toNat = min (widerN p a) (ceilingN a) := by
      rw [Math.select64_eq, ← widerVal r, ← valCeiling]
      simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le]
      split <;> omega
    generalize Math.select64 (wider <= ceiling) wider ceiling = c at cut ⊢
    rw [Math.select64_eq]
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, valTicks, priceRoom_val a v]
    split
    · exact cut
    · exact wideVal r
  have lineSmall : ¬ Reduces a → line.toNat < 2 ^ 63 + 2 ^ 62 := fun r => by
    have g := v.gap.resolve_left r
    have most := widerBps_le p a v half g
    have least := wider_ge p a
    rw [lineVal r]
    unfold lineN
    split <;> omega
  -- the distance from the mark
  have gap : ∃ d, (Scalar.ite (a.oldPrice != 0) (Scalar.pure 0)
      (Scalar.ite (reduces a) (reducing a.mark flat ticks a.takerBuys a.lookPrice a.lookNow)
        (curve a.mark to.knee p.baseCapacity line p.skew p.slope ceiling a.makerContracts size))).eval = .ok d ∧
        d.toNat = distanceN p a := by
    unfold distanceN
    rw [Scalar.eval_ite]
    by_cases old : a.oldPrice = 0
    · rw [ite_eq_right (by simp [old]), ite_eq_right (by simp [old]), Scalar.eval_ite]
      by_cases r : Reduces a
      · rw [ite_eq_left ((reduces_iff a).mpr r), ite_eq_left r]
        have under : Spec.ceil (a.mark.toNat * flat.toNat) 10000 ≤ ticks.toNat := by
          rw [valTicks, flatVal]
          exact Nat.le_trans (Spec.ceil_mono (Nat.mul_le_mul_left _ (Nat.min_le_right _ _))) (ceiling_le a v).2
        obtain ⟨t, run, val⟩ := reducing_ok a.mark flat ticks a.takerBuys a.lookPrice a.lookNow m
          (by rw [flatVal]; omega) (by omega) under
        exact ⟨t, run, by rw [val, flatVal, valTicks]; rfl⟩
      · rw [ite_eq_right (mt (reduces_iff a).mp r), ite_eq_right r]
        have q0 : 0 < size.toNat := by
          rw [sizeVal]; unfold sizeN; have := v.qty; omega
        have inside : a.makerContracts.toNat + size.toNat ≤ 10000000000000 := by
          have le : size.toNat ≤ roomN p a := by rw [sizeVal]; exact Nat.min_le_right _ _
          have e : roomN p a = to.limit.toNat - a.makerContracts.toNat := by
            unfold roomN; rw [ite_eq_right r, limitVal]
          omega
        have skewLe : p.skew.toNat ≤ 10000 := Nat.le_trans f.skew f.slope
        have sum : line.toNat + p.skew.toNat < 2 ^ 64 := by
          have := lineSmall r
          omega
        obtain ⟨d, run, val⟩ := curve_ok a.mark to.knee p.baseCapacity line p.skew p.slope ceiling a.makerContracts
          size m (by rw [kneeVal]; exact knee_le p a) f.base sum skewLe f.slope (by rw [valCeiling]; exact ceilingLe) q0 inside
        exact ⟨d, run, by rw [val, kneeVal, valCeiling, sizeVal, lineVal r]⟩
    · rw [ite_eq_left (by simpa using old), ite_eq_left (show a.oldPrice ≠ 0 from old)]
      exact ⟨0, rfl, zero⟩
  obtain ⟨d, runD, valD⟩ := gap
  rw [bind_ok runD]
  have gate : (reduces a || (decide (wide ≤ ceiling)
      && decide (d ≤ priceRoom a.mark a.takerBuys))) = true ↔ ¬ CutOff p a := by
    rw [Bool.or_eq_true, reduces_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, valCeiling, valD, priceRoom_val a v]
    unfold CutOff
    by_cases r : Reduces a
    · simp [r]
    · rw [wideVal r]; simp [r]
  by_cases cut : CutOff p a
  · exact .inl ⟨may, waits, some, cut, require_err (Bool.eq_false_iff.mpr fun h => gate.mp h cut)⟩
  refine .inr ⟨may, waits, some, cut, ?_⟩
  rw [require_ok (gate.mpr cut)]
  refine ⟨_, rfl, sizeVal, ?_⟩
  have roomSide : d.toNat ≤ if a.takerBuys ≠ 0 then 1000000000000 - a.mark.toNat else a.mark.toNat - 1 := by
    rw [valD]; exact distance_room p a v some cut
  show (Math.select64 (a.takerBuys != 0) (a.mark + d) (a.mark - d)).toNat = _
  rw [Math.select64_eq, ← valD]
  by_cases buys : a.takerBuys = 0
  · rw [ite_eq_right (by simp [buys]), ite_eq_right (by simp [buys])]
    rw [ite_eq_right (by simp [buys])] at roomSide
    rw [sub_nat (by omega)]
  · rw [ite_eq_left (by simp [buys]), ite_eq_left buys]
    rw [ite_eq_left buys] at roomSide
    rw [add_nat (by omega)]

/-- **For a fill that reduces the pool the check is no input**: two rows that agree in everything but the check get the
same answer or error. -/
theorem quote_reducing (p : Pool) (a b : Ask) (red : Reduces b) (buys : a.takerBuys = b.takerBuys)
    (old : a.oldPrice = b.oldPrice) (side : a.makerSide = b.makerSide) (qty : a.qty = b.qty) (mark : a.mark = b.mark)
    (band : a.bandBps = b.bandBps) (held : a.makerContracts = b.makerContracts) (look : a.lookPrice = b.lookPrice)
    (now : a.lookNow = b.lookNow) (recent : a.lookRecent = b.lookRecent) : (quote p a).eval = (quote p b).eval := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := b
  dsimp only at buys old side qty mark band held look now recent
  subst buys old side qty mark band held look now recent
  have rb := (reduces_iff _).mpr red
  have ra : reduces ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ = true := rb
  unfold quote
  dsimp only
  rw [ra, rb]
  simp only [Scalar.eval_bind, Scalar.eval_ite, Bool.true_or, ite_true]

/-- **A fill that adds reads the price of the look and whether it is of this slot, not how old another is**: two rows that
agree in everything but that last word get the same answer or error. -/
theorem quote_adding (p : Pool) (a b : Ask) (adds : ¬ Reduces b) (buys : a.takerBuys = b.takerBuys)
    (old : a.oldPrice = b.oldPrice) (side : a.makerSide = b.makerSide) (qty : a.qty = b.qty) (mark : a.mark = b.mark)
    (band : a.bandBps = b.bandBps) (held : a.makerContracts = b.makerContracts) (checked : a.checked = b.checked)
    (gap : a.gapBps = b.gapBps) (follower : a.follower = b.follower) (look : a.lookPrice = b.lookPrice)
    (now : a.lookNow = b.lookNow) (high : a.high = b.high) (low : a.low = b.low) : (quote p a).eval = (quote p b).eval := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := b
  dsimp only at buys old side qty mark band held checked gap follower look now high low
  subst buys old side qty mark band held checked gap follower look now high low
  have rb := Bool.eq_false_iff.mpr (mt (reduces_iff _).mp adds)
  have ra : reduces ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ = false := rb
  unfold quote
  dsimp only
  rw [ra, rb]
  simp only [Scalar.eval_bind, Scalar.eval_ite, Bool.not_false, Bool.true_or, Bool.false_or, Bool.false_eq_true, ite_false]

end PerpUpG0004.Matcher.Proofs
