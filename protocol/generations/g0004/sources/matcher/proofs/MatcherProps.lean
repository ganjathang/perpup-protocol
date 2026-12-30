-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import LeanSVM.Verify.Hygiene
import MatcherHandler

/-!
# What the matcher promises

About the rule `Policy.quote` for every pool that `Init` accepts, one quote at a time, and about single accepted
calls of the program's entry point. `SettingsFit` of the stored settings is what `Init` checks (`init_accepted`);
`settings_stay` shows that an accepted quote leaves them as they were.

A quote is an offer. Nothing here says that Core can execute it: Core refuses a fill when the pool cannot fund the
margin of what it takes over. Nothing here is about a history of trades, about fees or about what the pool can lose.
-/
set_option autoImplicit false

namespace PerpUpG0004.Matcher.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Declared PerpUpG0004.Matcher
  PerpUpG0004.Matcher.Policy
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)

/-! ### The rule -/

/-- The rule returns an error for one of five reasons only: an old price, a fill that adds without a check of its mark in
its slot, nothing left to quote, an adding fill whose price does not fit (`CutOff`), or a reducing fill that waits for a
look (`Waits`), never for a number that does not fit. Single steps of the program may wrap on the way; `quote_cases` says that the result is exact. -/
theorem quote_refuses_only_age_check_room_or_price (p : Pool) (a : Ask) (f : SettingsFit p) (v : Valid a)
    (e : UInt64) (refused : (quote p a).eval = .error e) :
    (e = PErr.oracleStale ∧ ¬ Reduces a ∧ a.oldPrice ≠ 0) ∨ (e = errMarkNotChecked ∧ ¬ Reduces a ∧ a.checked = 0) ∨
      (e = PErr.oiLimitExceeded ∧ roomN p a = 0) ∨ (e = PErr.execPriceClamp ∧ CutOff p a) ∨
      (e = errLookNeeded ∧ Waits a) := by
  rcases quote_cases p a f v with ⟨no, old, h⟩ | ⟨no, _, un, h⟩ | ⟨waits, h⟩ | ⟨_, _, empty, h⟩ | ⟨_, _, _, cut, h⟩ |
    ⟨_, _, _, _, r, h, _⟩
  · exact .inl ⟨(Except.error.inj (h.symm.trans refused)).symm, no, old⟩
  · exact .inr (.inl ⟨(Except.error.inj (h.symm.trans refused)).symm, no, un⟩)
  · exact .inr (.inr (.inr (.inr ⟨(Except.error.inj (h.symm.trans refused)).symm, waits⟩)))
  · exact .inr (.inr (.inl ⟨(Except.error.inj (h.symm.trans refused)).symm, empty⟩))
  · exact .inr (.inr (.inr (.inl ⟨(Except.error.inj (h.symm.trans refused)).symm, cut⟩)))
  · rw [h] at refused; cases refused

/-- **The last refusal**: a fill that adds to the pool, at a checked price that is not old and with something left to take,
is refused for its price exactly when the widened half-spread or the line's distance does not fit. -/
theorem cut_off_refused (p : Pool) (a : Ask) (f : SettingsFit p) (v : Valid a)
    (young : a.oldPrice = 0) (seen : a.checked ≠ 0) (room : 0 < roomN p a) (cut : CutOff p a) :
    (quote p a).eval = .error PErr.execPriceClamp := by
  rcases quote_cases p a f v with ⟨_, old, _⟩ | ⟨_, _, un, _⟩ | ⟨waits, _⟩ | ⟨_, _, empty, _⟩ | ⟨_, _, _, _, h⟩ |
    ⟨_, _, _, no, _⟩
  · exact absurd young old
  · exact absurd un seen
  · exact absurd waits.1 cut.1
  · omega
  · exact h
  · exact absurd cut no

/-- The parts of an answer. -/
theorem quote_answer (p : Pool) (a : Ask) (f : SettingsFit p) (v : Valid a) (r : Answer)
    (ok : (quote p a).eval = .ok r) :
    Allowed a ∧ 0 < roomN p a ∧ ¬ CutOff p a ∧ r.qty.toNat = sizeN p a ∧
      r.price.toNat = (if a.takerBuys ≠ 0 then a.mark.toNat + distanceN p a
        else a.mark.toNat - distanceN p a) := by
  rcases quote_cases p a f v with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
    ⟨may, _, room, fits, s, h, q, pr⟩
  · rw [h] at ok; cases ok
  · rw [h] at ok; cases ok
  · rw [h] at ok; cases ok
  · rw [h] at ok; cases ok
  · rw [h] at ok; cases ok
  · cases Except.ok.inj (h.symm.trans ok)
    exact ⟨may, room, fits, q, pr⟩

/-- What is quoted does not wait for a look. -/
theorem quoted_not_waiting (p : Pool) (a : Ask) (f : SettingsFit p) (v : Valid a) (r : Answer)
    (ok : (quote p a).eval = .ok r) : ¬ Waits a := by
  rcases quote_cases p a f v with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
    ⟨_, no, _⟩
  · rw [h] at ok; cases ok
  · rw [h] at ok; cases ok
  · rw [h] at ok; cases ok
  · rw [h] at ok; cases ok
  · rw [h] at ok; cases ok
  · exact no

/-- A quote is only given for a row that Core can send. -/
theorem quote_valid (p : Pool) (a : Ask) (r : Answer) (g : GapFits a) (ok : (quote p a).eval = .ok r) :
    Valid a := by
  unfold quote at ok
  obtain ⟨_, checked, _⟩ := Scalar.eval_ok_bind.mp ok
  have h := Scalar.eval_ok_require.mp checked
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2, g⟩

/-- **A quoted fill that adds to the pool has a checked price**: the price is not old, and `CheckMark` accepted this mark in
this slot (`askOf`). -/
theorem adding_is_checked (p : Pool) (a : Ask) (r : Answer) (adds : ¬ Reduces a) (ok : (quote p a).eval = .ok r) :
    a.oldPrice = 0 ∧ a.checked ≠ 0 := by
  have no : reduces a = false := Bool.eq_false_iff.mpr (mt (reduces_iff a).mp adds)
  unfold quote at ok
  obtain ⟨_, _, ok⟩ := Scalar.eval_ok_bind.mp ok
  dsimp only at ok
  obtain ⟨_, young, ok⟩ := Scalar.eval_ok_bind.mp ok
  obtain ⟨_, seen, _⟩ := Scalar.eval_ok_bind.mp ok
  have young := Scalar.eval_ok_require.mp young
  have seen := Scalar.eval_ok_require.mp seen
  rw [no, Bool.false_or] at young seen
  exact ⟨by simpa using young, by simpa using seen⟩

theorem quoted_mark (p : Pool) (a : Ask) (r : Answer) (ok : (quote p a).eval = .ok r) : a.mark ≠ 0 := by
  unfold quote at ok
  obtain ⟨_, checked, _⟩ := Scalar.eval_ok_bind.mp ok
  have h := Scalar.eval_ok_require.mp checked
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact fun z => absurd h.1.1.1 (by rw [z]; decide)

/-- **A good answer in form**: a price in Core's range, and a quantity that is not 0 and not more than asked. -/
theorem quote_good (p : Pool) (a : Ask) (f : SettingsFit p) (g : GapFits a) (r : Answer)
    (ok : (quote p a).eval = .ok r) :
    0 < r.price.toNat ∧ r.price.toNat ≤ 1000000000000 ∧ 0 < r.qty.toNat ∧ r.qty.toNat ≤ a.qty.toNat := by
  have v := quote_valid p a r g ok
  obtain ⟨_, room, fits, q, pr⟩ := quote_answer p a f v r ok
  have far := distance_room p a v room fits
  unfold priceRoomN at far
  have m := v.mark
  have m0 := v.mark0
  have size : 0 < sizeN p a ∧ sizeN p a ≤ a.qty.toNat := by
    unfold sizeN; have := v.qty; omega
  rw [q, pr]
  refine ⟨?_, ?_, size.1, size.2⟩ <;> split <;> rename_i buys
  · omega
  · rw [ite_eq_right buys] at far; omega
  · rw [ite_eq_left buys] at far; omega
  · omega

/-- **The mark or the pool's side of it, inside Core's band**: a quoted buy is never under the mark and a quoted sell
never over it, and no quoted price is further from it than `mark * bandBps / 10000`. At an old price it is the mark. -/
theorem mark_or_better (p : Pool) (a : Ask) (f : SettingsFit p) (g : GapFits a) (r : Answer)
    (ok : (quote p a).eval = .ok r) :
    (a.takerBuys ≠ 0 → a.mark.toNat ≤ r.price.toNat) ∧ (a.takerBuys = 0 → r.price.toNat ≤ a.mark.toNat) ∧
      (r.price.toNat - a.mark.toNat) + (a.mark.toNat - r.price.toNat) ≤ a.mark.toNat * a.bandBps.toNat / 10000 ∧
      (a.oldPrice ≠ 0 → r.price = a.mark) := by
  have v := quote_valid p a r g ok
  obtain ⟨_, room, _, _, pr⟩ := quote_answer p a f v r ok
  have far := distance_le p a v room
  have band := ticks_le_band a
  refine ⟨fun buys => ?_, fun sells => ?_, ?_, fun old => ?_⟩
  · rw [pr, ite_eq_left buys]; omega
  · rw [pr, ite_eq_right (fun h : a.takerBuys ≠ 0 => h sells)]; omega
  · rw [pr]; split <;> omega
  · have zero : distanceN p a = 0 := by unfold distanceN; rw [ite_eq_left old]
    apply UInt64.toNat_inj.mp
    rw [pr, zero]
    split <;> omega

/-- **The size of one quote**: a fill that reduces the pool is not larger than what the pool holds. Any other fill,
whoever asks, ends at `maxOi` or before, whatever the pool's money and the mark have become. This bounds what one quote
offers from the position in the request, not the pool's position over time. -/
theorem quote_size_bound (p : Pool) (a : Ask) (f : SettingsFit p) (g : GapFits a) (r : Answer)
    (ok : (quote p a).eval = .ok r) :
    (Reduces a → r.qty.toNat ≤ a.makerContracts.toNat) ∧
      (¬ Reduces a → a.makerContracts.toNat + r.qty.toNat ≤ p.maxOi.toNat) := by
  have v := quote_valid p a r g ok
  obtain ⟨_, room, _, q, _⟩ := quote_answer p a f v r ok
  have within : r.qty.toNat ≤ roomN p a := by rw [q]; exact Nat.min_le_right _ _
  unfold roomN at within room
  refine ⟨fun red => ?_, fun adds => ?_⟩
  · rwa [ite_eq_left red] at within
  · rw [ite_eq_right adds] at within room
    omega

/-- **What fits under the ceiling is never refused or cut for its size**: where the pool's position and the asked quantity
are together at most `maxOi`, a fill that adds is quoted whole or refused for something else: its price is old, not
checked or does not fit. `MatcherRoom.lean` says that every close is such a fill. -/
theorem fitting_is_quoted_whole (p : Pool) (a : Ask) (f : SettingsFit p) (v : Valid a) (adds : ¬ Reduces a)
    (fits : a.makerContracts.toNat + a.qty.toNat ≤ p.maxOi.toNat) :
    (∀ r, (quote p a).eval = .ok r → r.qty = a.qty) ∧ (quote p a).eval ≠ .error PErr.oiLimitExceeded := by
  have some := v.qty
  have room : roomN p a = p.maxOi.toNat - a.makerContracts.toNat := by unfold roomN; rw [ite_eq_right adds]
  refine ⟨fun r ok => ?_, fun refused => ?_⟩
  · obtain ⟨_, _, _, q, _⟩ := quote_answer p a f v r ok
    apply UInt64.toNat_inj.mp
    rw [q]; unfold sizeN; omega
  · rcases quote_refuses_only_age_check_room_or_price p a f v _ refused with
      ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, empty⟩ | ⟨e, _⟩ | ⟨e, _⟩
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · omega
    · exact absurd e (by decide)
    · exact absurd e (by decide)

/-- **A fill that reduces the pool is quoted unless it waits for a look**: at any price age, without a check of the mark,
at any capacity and any `maxOi`, for the asked quantity up to what the pool holds, at most the half-spread from the mark
(rounded up to a tick) and, with a look of its slot, what that look lies on the taker's side. That it is quoted does not
say that Core executes it. -/
theorem reduce_always_quoted (p : Pool) (a : Ask) (f : SettingsFit p) (v : Valid a) (red : Reduces a)
    (now : ¬ Waits a) :
    ∃ r, (quote p a).eval = .ok r ∧ r.qty.toNat = min a.qty.toNat a.makerContracts.toNat ∧
      (r.price.toNat - a.mark.toNat) + (a.mark.toNat - r.price.toNat)
        ≤ Spec.ceil (a.mark.toNat * p.halfSpread.toNat) 10000 + againstN a := by
  have room : roomN p a = a.makerContracts.toNat := by unfold roomN; rw [ite_eq_left red]
  have held := red.1
  rcases quote_cases p a f v with ⟨no, _, _⟩ | ⟨no, _⟩ | ⟨waits, _⟩ | ⟨_, _, empty, _⟩ | ⟨_, _, _, cut, _⟩ |
    ⟨_, _, some, _, r, h, q, pr⟩
  · exact absurd red no
  · exact absurd red no
  · exact absurd waits now
  · omega
  · exact absurd red cut.1
  refine ⟨r, h, by rw [q]; unfold sizeN; rw [room], ?_⟩
  have far : distanceN p a ≤ Spec.ceil (a.mark.toNat * p.halfSpread.toNat) 10000 + againstN a := by
    unfold distanceN
    split
    · exact Nat.zero_le _
    exact Nat.le_trans (Nat.min_le_right _ _)
      (Nat.add_le_add_right (Spec.ceil_mono (Nat.mul_le_mul_left _ (Nat.min_le_left _ _))) _)
  have := distance_le p a v some
  have side := ticks_le_room a red
  unfold priceRoomN at side
  have m0 := v.mark0
  rw [pr]
  split <;> rename_i buys
  · omega
  · rw [ite_eq_right buys] at side; omega

/-- **The worse of the mark and the look**: a quoted fill that reduces the pool at a price that is not old lies as far from
the mark as the half-spread and, with a look of its slot, that look on the taker's side, and nowhere further than Core's
band. -/
theorem reducing_worse_of (p : Pool) (a : Ask) (f : SettingsFit p) (v : Valid a) (r : Answer) (red : Reduces a)
    (young : a.oldPrice = 0) (ok : (quote p a).eval = .ok r) :
    r.price.toNat = (if a.takerBuys ≠ 0 then a.mark.toNat + min (ticksN a) (baseN p a + againstN a)
      else a.mark.toNat - min (ticksN a) (baseN p a + againstN a)) := by
  obtain ⟨_, _, _, _, pr⟩ := quote_answer p a f v r ok
  have is : distanceN p a = min (ticksN a) (baseN p a + againstN a) := by
    unfold distanceN
    rw [ite_eq_right (fun h : a.oldPrice ≠ 0 => h young), ite_eq_left red]
  rw [pr, is]

/-- **A reducing fill without the look that it needs is refused**: at a price that is not old, without a look of its slot,
while the last recorded look is recent. -/
theorem unlooked_refused (p : Pool) (a : Ask) (f : SettingsFit p) (v : Valid a) (waits : Waits a) :
    (quote p a).eval = .error errLookNeeded := by
  rcases quote_cases p a f v with ⟨no, _, _⟩ | ⟨no, _⟩ | ⟨_, h⟩ | ⟨_, no, _⟩ | ⟨_, no, _⟩ | ⟨_, no, _⟩
  · exact absurd waits.1 no
  · exact absurd waits.1 no
  · exact h
  · exact absurd waits no
  · exact absurd waits no
  · exact absurd waits no

/-- **Without a recent look the mark is the price**: a fill that reduces the pool, where no look is recorded or the last
one is older, is quoted at most the half-spread from the mark. -/
theorem silent_pays_mark (p : Pool) (a : Ask) (f : SettingsFit p) (v : Valid a) (red : Reduces a)
    (none_ : a.lookNow = 0) (old : a.lookRecent = 0) :
    ∃ r, (quote p a).eval = .ok r ∧ r.qty.toNat = min a.qty.toNat a.makerContracts.toNat ∧
      (r.price.toNat - a.mark.toNat) + (a.mark.toNat - r.price.toNat)
        ≤ Spec.ceil (a.mark.toNat * p.halfSpread.toNat) 10000 := by
  have none : againstN a = 0 := by unfold againstN awayN; rw [ite_eq_left none_]
  have := reduce_always_quoted p a f v red (fun w => w.2.2.2 old)
  rwa [none, Nat.add_zero] at this

/-- **A fill that adds to the pool carries at least the half-spread and the recorded distance**, rounded up to a tick,
against the taker, whatever the mark and whoever asks. -/
theorem adding_carries_half_spread (p : Pool) (a : Ask) (f : SettingsFit p) (g : GapFits a) (r : Answer)
    (adds : ¬ Reduces a) (ok : (quote p a).eval = .ok r) :
    Spec.ceil (a.mark.toNat * (p.halfSpread.toNat + a.gapBps.toNat)) 10000
      ≤ (if a.takerBuys ≠ 0 then r.price.toNat - a.mark.toNat else a.mark.toNat - r.price.toNat) := by
  have v := quote_valid p a r g ok
  obtain ⟨may, room, fits, q, pr⟩ := quote_answer p a f v r ok
  have old : a.oldPrice = 0 := (may.resolve_left adds).1
  have half : wideN p a ≤ ceilingN a :=
    Nat.le_of_not_lt fun short => fits ⟨adds, .inl short⟩
  have size : 0 < sizeN p a := by unfold sizeN; have := v.qty; omega
  have least : Spec.ceil (a.mark.toNat * wideN p a) 10000 ≤ distanceN p a := by
    unfold distanceN
    rw [ite_eq_right (not_not_intro old), ite_eq_right adds]
    have := (Spec.delta_bounds a.mark.toNat (kneeN p a) p.baseCapacity.toNat (wideN p a) p.skew.toNat
      p.slope.toNat (ceilingN a) a.makerContracts.toNat _ size).1
    rwa [Nat.min_eq_left half] at this
  change Spec.ceil (a.mark.toNat * wideN p a) 10000 ≤ _
  have far := distance_room p a v room fits
  unfold priceRoomN at far
  have m0 := v.mark0
  rw [pr]
  split <;> rename_i buys
  · omega
  · rw [ite_eq_right buys] at far; omega

/-- **The recorded distance only widens the price.** Take one row with two recorded distances. Where the larger one is
quoted, the smaller one is quoted too, for the same quantity, and not further from the mark: for the taker the price is
the same or better. For a fill that reduces the pool both are the same. -/
theorem gap_only_widens (p : Pool) (a b : Ask) (f : SettingsFit p) (g : GapFits a) (row : b = { a with gapBps := b.gapBps })
    (less : b.gapBps.toNat ≤ a.gapBps.toNat) (r : Answer) (ok : (quote p a).eval = .ok r) :
    ∃ s, (quote p b).eval = .ok s ∧ s.qty = r.qty ∧
      (a.takerBuys ≠ 0 → s.price.toNat ≤ r.price.toNat) ∧ (a.takerBuys = 0 → r.price.toNat ≤ s.price.toNat) := by
  have va := quote_valid p a r g ok
  obtain ⟨may, room, fits, q, pr⟩ := quote_answer p a f va r ok
  generalize b.gapBps = gap at row less
  subst row
  have vb : Valid { a with gapBps := gap } :=
    ⟨va.mark0, va.mark, va.band, va.qty, g.imp id fun h => Nat.lt_of_le_of_lt less h⟩
  have near : distanceN p { a with gapBps := gap } ≤ distanceN p a := by
    unfold distanceN
    show (if a.oldPrice ≠ 0 then _ else if Reduces a then _ else _) ≤ _
    split
    · exact Nat.le_refl _
    split
    · exact Nat.le_refl _
    · refine Spec.delta_mono _ _ _ _ _ ?_
      show p.halfSpread.toNat + gap.toNat ≤ p.halfSpread.toNat + a.gapBps.toNat
      omega
  have still : ¬ Waits a := quoted_not_waiting p a f va r ok
  have uncut : ¬ CutOff p { a with gapBps := gap } := fun cut => fits ⟨cut.1, by
    rcases cut.2 with h | h
    · refine .inl (Nat.lt_of_lt_of_le h ?_)
      show p.halfSpread.toNat + gap.toNat ≤ p.halfSpread.toNat + a.gapBps.toNat
      omega
    · exact .inr (Nat.lt_of_lt_of_le h near)⟩
  have may' : Allowed { a with gapBps := gap } := may
  have room' : 0 < roomN p { a with gapBps := gap } := room
  rcases quote_cases p _ f vb with ⟨no, old, _⟩ | ⟨no, _, un, _⟩ | ⟨waits, _⟩ | ⟨_, _, empty, _⟩ | ⟨_, _, _, cut, _⟩ |
    ⟨_, _, _, _, s, h, qs, ps⟩
  · exact absurd (may'.resolve_left no).1 old
  · exact absurd un (may'.resolve_left no).2
  · exact absurd (show Waits a from waits) still
  · omega
  · exact absurd cut uncut
  refine ⟨s, h, UInt64.toNat_inj.mp (qs.trans q.symm), fun buys => ?_, fun sells => ?_⟩
  · rw [ps, pr, ite_eq_left buys, ite_eq_left buys]
    exact Nat.add_le_add_left near _
  · have no : ¬ a.takerBuys ≠ 0 := fun h => h sells
    rw [ps, pr, ite_eq_right no, ite_eq_right no]
    exact Nat.sub_le_sub_left near _

/-- Two rows of one side of the book at one price, one band and one recorded distance. -/
def SameOffer (a b : Ask) : Prop :=
  a.takerBuys = b.takerBuys ∧ a.mark = b.mark ∧ a.bandBps = b.bandBps ∧ a.oldPrice = b.oldPrice ∧ a.gapBps = b.gapBps

/-- **Splitting**: the one fill of both is dearer than two fills that add to the pool by less than one price tick per
contract, where the three quotes are taken at the same mark and capacity. The two can also cost more than the one, as
each is rounded up on its own. In trades the capacity moves with the pool's money between two fills, and this says
nothing about that. `distanceN` is the distance of the answered price from the
mark (`quote_answer`). -/
theorem split_saves_under_a_tick (p : Pool) (whole first second : Ask)
    (young : whole.oldPrice = 0) (adds : ¬ Reduces whole ∧ ¬ Reduces first ∧ ¬ Reduces second)
    (e1 : SameOffer first whole) (e2 : SameOffer second whole) (held : first.makerContracts = whole.makerContracts)
    (q1 : 0 < first.qty.toNat) (q2 : 0 < second.qty.toNat)
    (both : whole.qty.toNat = first.qty.toNat + second.qty.toNat)
    (next : second.makerContracts.toNat = whole.makerContracts.toNat + first.qty.toNat)
    (fits : whole.qty.toNat ≤ roomN p whole) :
    distanceN p whole * whole.qty.toNat <
      distanceN p first * first.qty.toNat + distanceN p second * second.qty.toNat + whole.qty.toNat := by
  obtain ⟨_, m1, b1, old1, g1⟩ := e1
  obtain ⟨_, m2, b2, old2, g2⟩ := e2
  have o1 : first.oldPrice = 0 := old1.trans young
  have o2 : second.oldPrice = 0 := old2.trans young
  have c1 : first.makerContracts = whole.makerContracts := held
  have knee : ∀ a : Ask, a.mark = whole.mark → kneeN p a = kneeN p whole := by
    intro a same; unfold kneeN capN; rw [same]
  have knee1 := knee first m1
  have knee2 := knee second m2
  have wide1 : wideN p first = wideN p whole := by unfold wideN; rw [g1]
  have wide2 : wideN p second = wideN p whole := by unfold wideN; rw [g2]
  have ceil1 : ceilingN first = ceilingN whole := by
    unfold ceilingN ticksN; rw [m1, b1, ite_eq_right adds.1, ite_eq_right adds.2.1]
  have ceil2 : ceilingN second = ceilingN whole := by
    unfold ceilingN ticksN; rw [m2, b2, ite_eq_right adds.1, ite_eq_right adds.2.2]
  have room : roomN p whole = p.maxOi.toNat - whole.makerContracts.toNat := by
    unfold roomN; rw [ite_eq_right adds.1]
  have size : sizeN p whole = whole.qty.toNat := by unfold sizeN; omega
  have size1 : sizeN p first = first.qty.toNat := by
    unfold sizeN roomN; rw [ite_eq_right adds.2.1, c1]; omega
  have size2 : sizeN p second = second.qty.toNat := by
    unfold sizeN roomN; rw [ite_eq_right adds.2.2, next]; omega
  have d : ∀ a : Ask, a.oldPrice = 0 → ¬ Reduces a → distanceN p a =
      Spec.delta a.mark.toNat (kneeN p a) p.baseCapacity.toNat (wideN p a) p.skew.toNat p.slope.toNat (ceilingN a)
        a.makerContracts.toNat (sizeN p a) := by
    intro a old no
    unfold distanceN
    rw [ite_eq_right (fun h : a.oldPrice ≠ 0 => h old), ite_eq_right no]
  rw [d whole young adds.1, d first o1 adds.2.1, d second o2 adds.2.2, size, size1, size2, m1, m2, knee1, knee2, wide1, wide2,
    ceil1, ceil2, c1, next, both]
  exact Spec.delta_split _ _ _ _ _ _ _ _ _ _ q1 q2

/-! ### Accepted calls -/

/-- **An accepted call answers in the form Core reads.** For settings that `Init` accepts, what an accepted quote leaves
in the context passes `MatcherRequest.GoodAnswer` for the request's one row, under the request's number. That is about
the form and the ranges of the answer, not about whether Core accepts the trade. -/
theorem quote_good_answer (d : Attempt PerpUpG0004.Matcher.entry 2 3) (ok : d.ok)
    (f : SettingsFit (settingsOf (d.c.acctOrEmpty (d.key 0)).data))
    (gap : GapFits (askOf d.ix (d.c.acctOrEmpty (d.key 0)).data d.c.slot))
    (context : byteArrayReadU32 (d.c.acctOrEmpty (d.key 0)).data 0 = Context.marker) :
    MatcherRequest.GoodAnswer (d.account 0 (R := ByteArray) id).new.data (byteArrayReadU64 d.ix 8) 1
      (MatcherRequest.row d.ix) := by
  obtain ⟨a, quoted, data, _, _, _, size⟩ := quote_accepted d ok
  have f' : SettingsFit (poolOf (d.c.acctOrEmpty (d.key 0)).data (d.c.acctOrEmpty (d.key 1)).data) :=
    ⟨f.half, f.skew, f.slope0, f.slope, f.maxOi, f.base0, f.base⟩
  have good := quote_good _ _ f' gap a quoted
  have fit : 232 ≤ (d.c.acctOrEmpty (d.key 0)).data.size := by omega
  have marker := Context.set_marker (d.c.acctOrEmpty (d.key 0)).data
    [.header 0, .seq (byteArrayReadU64 d.ix 8), .price a.price, .qty a.qty] fit context
  have fields := Context.readBytes_set (d.c.acctOrEmpty (d.key 0)).data
    [.header 0, .seq (byteArrayReadU64 d.ix 8), .price a.price, .qty a.qty] fit
  rw [← data] at marker fields
  simp only [List.foldl_cons, List.foldl_nil, Context.Put.apply] at fields
  have length : (d.account 0 (R := ByteArray) id).new.data.size = 232 := by
    rw [data, LeanSVM.Verify.DslLifecycle.applyWordsBytes_size, size]
  have status := congrArg Context.status fields
  have number := congrArg Context.seq fields
  have price := congrArg Context.price fields
  have qty := congrArg Context.qty fields
  refine ⟨by rw [length]; decide, marker, status, number, fun j one => ?_⟩
  cases show j = 0 by omega
  have asked : (MatcherRequest.row d.ix 0).qty = (askOf d.ix (d.c.acctOrEmpty (d.key 0)).data d.c.slot).qty := rfl
  have p : byteArrayReadU64 (d.account 0 (R := ByteArray) id).new.data (MatcherAnswerAt.price 0) = a.price := price
  have q : byteArrayReadU64 (d.account 0 (R := ByteArray) id).new.data (MatcherAnswerAt.qty 0) = a.qty := qty
  dsimp only
  rw [p, q, asked]
  have max : (MAX_PRICE : UInt64).toNat = 1000000000000 := by decide
  have zero : (0 : UInt64).toNat = 0 := by decide
  exact ⟨UInt64.lt_iff_toNat_lt.mpr (by rw [zero]; exact good.1),
    UInt64.le_iff_toNat_le.mpr (by rw [max]; exact good.2.1),
    UInt64.lt_iff_toNat_lt.mpr (by rw [zero]; exact good.2.2.1),
    UInt64.le_iff_toNat_le.mpr good.2.2.2⟩

theorem ask_row (ix context : ByteArray) (slot : UInt64) : (askOf ix context slot).mark = (rowOf ix).mark ∧
    (askOf ix context slot).oldPrice = (rowOf ix).oldPrice ∧
    (askOf ix context slot).checked = (checkOf context slot (rowOf ix).mark).1 := ⟨rfl, rfl, rfl⟩

theorem check_one (context : ByteArray) (slot mark : UInt64) (h : (checkOf context slot mark).1 ≠ 0) :
    (Context.readBytes context).checkSlot = slot ∧ (Context.readBytes context).checkMark = mark ∧
      (checkOf context slot mark).1 = 1 := by
  unfold checkOf at h ⊢
  dsimp only at h ⊢
  generalize (Context.readBytes context).checkSlot = s at h ⊢
  generalize (Context.readBytes context).checkMark = m at h ⊢
  by_cases both : s = slot ∧ m = mark
  · exact ⟨both.1, both.2, ite_eq_left both⟩
  · exact absurd (ite_eq_right both) h

/-- **An accepted quote that adds to the pool stands on a check of its own slot and mark**: the context names the slot of
the clock and the row's mark as the ones that a `CheckMark` accepted. `check_vouched`
says what that call had seen. For a fill that reduces the pool nothing of this is asked
(`reducing_needs_no_check`). -/
theorem accepted_adding_is_checked (d : Attempt PerpUpG0004.Matcher.entry 2 3) (ok : d.ok)
    (adds : ¬ Reduces (rowOf d.ix)) :
    (Context.readBytes (d.c.acctOrEmpty (d.key 0)).data).checkSlot = d.c.slot ∧
      (Context.readBytes (d.c.acctOrEmpty (d.key 0)).data).checkMark = (rowOf d.ix).mark ∧
      (rowOf d.ix).mark ≠ 0 ∧ (rowOf d.ix).oldPrice = 0 := by
  obtain ⟨a, quoted, _⟩ := quote_accepted d ok
  have ⟨old, seen⟩ := adding_is_checked _ (askOf d.ix (d.c.acctOrEmpty (d.key 0)).data d.c.slot) a
    (mt (reduces_row _ _ _).mp adds) quoted
  have marked := quoted_mark _ _ a quoted
  obtain ⟨m, o, c⟩ := ask_row d.ix (d.c.acctOrEmpty (d.key 0)).data d.c.slot
  rw [m] at marked
  rw [o] at old
  rw [c] at seen
  have ⟨slot, mark, _⟩ := check_one _ _ _ seen
  exact ⟨slot, mark, marked, old⟩

/-- **Two accepted quotes agree**, whoever sent them and whatever else their transactions hold: with the same row, the same
settings, the same money of the pool, for a fill that adds the same recorded distance and for one that reduces the same
look, the context shows the same price and quantity. What is refused, and with which error, is
`answer_depends_only_on_row_money_settings_check` and `caller_is_no_input`. -/
theorem accepted_quotes_agree (d e : Attempt PerpUpG0004.Matcher.entry 2 3) (okd : d.ok) (oke : e.ok)
    (row : rowOf d.ix = rowOf e.ix)
    (gap : Reduces (rowOf d.ix) ∨ (Context.readBytes (d.c.acctOrEmpty (d.key 0)).data).checkGap =
      (Context.readBytes (e.c.acctOrEmpty (e.key 0)).data).checkGap)
    (look : Reduces (rowOf d.ix) → lookOf (d.c.acctOrEmpty (d.key 0)).data d.c.slot =
      lookOf (e.c.acctOrEmpty (e.key 0)).data e.c.slot)
    (settings : settingsOf (d.c.acctOrEmpty (d.key 0)).data = settingsOf (e.c.acctOrEmpty (e.key 0)).data)
    (money : moneyOf (d.c.acctOrEmpty (d.key 1)).data = moneyOf (e.c.acctOrEmpty (e.key 1)).data) :
    (Context.readBytes (d.account 0 (R := ByteArray) id).new.data).price =
        (Context.readBytes (e.account 0 (R := ByteArray) id).new.data).price ∧
      (Context.readBytes (d.account 0 (R := ByteArray) id).new.data).qty =
        (Context.readBytes (e.account 0 (R := ByteArray) id).new.data).qty := by
  obtain ⟨a, quoted, data, _, _, _, size⟩ := quote_accepted d okd
  obtain ⟨a', quoted', data', _, _, _, size'⟩ := quote_accepted e oke
  have same : a = a' := by
    unfold poolOf at quoted quoted'
    rw [settings, money] at quoted
    refine Except.ok.inj (quoted.symm.trans (Eq.trans ?_ quoted'))
    by_cases red : Reduces (rowOf d.ix)
    · rw [reducing_needs_no_check _ _ _ (e.c.acctOrEmpty (e.key 0)).data _ e.c.slot red (look red)]
      unfold askOf
      rw [row]
    · have one : ∀ (x : Attempt PerpUpG0004.Matcher.entry 2 3) (ok : x.ok) (_ : ¬ Reduces (rowOf x.ix)),
          (checkOf (x.c.acctOrEmpty (x.key 0)).data x.c.slot (rowOf x.ix).mark).1 = 1 := by
        intro x ok adds
        obtain ⟨b, quoted, _⟩ := quote_accepted x ok
        exact (check_one _ _ _ (adding_is_checked _ (askOf x.ix (x.c.acctOrEmpty (x.key 0)).data x.c.slot) b
          (mt (reduces_row _ _ _).mp adds) quoted).2).2.2
      exact quote_adding _ _ _ (mt (reduces_row _ _ _).mp (row ▸ red))
        (by show (rowOf d.ix).takerBuys = (rowOf e.ix).takerBuys; rw [row])
        (by show (rowOf d.ix).oldPrice = (rowOf e.ix).oldPrice; rw [row])
        (by show (rowOf d.ix).makerSide = (rowOf e.ix).makerSide; rw [row])
        (by show (rowOf d.ix).qty = (rowOf e.ix).qty; rw [row])
        (by show (rowOf d.ix).mark = (rowOf e.ix).mark; rw [row])
        (by show (rowOf d.ix).bandBps = (rowOf e.ix).bandBps; rw [row])
        (by show (rowOf d.ix).makerContracts = (rowOf e.ix).makerContracts; rw [row])
        ((one d okd red).trans (one e oke (row ▸ red)).symm) (gap.resolve_left red)
  subst same
  have fields := Context.readBytes_set (d.c.acctOrEmpty (d.key 0)).data
    [.header 0, .seq (byteArrayReadU64 d.ix 8), .price a.price, .qty a.qty] (Nat.le_of_eq size.symm)
  have fields' := Context.readBytes_set (e.c.acctOrEmpty (e.key 0)).data
    [.header 0, .seq (byteArrayReadU64 e.ix 8), .price a.price, .qty a.qty] (Nat.le_of_eq size'.symm)
  rw [← data] at fields
  rw [← data'] at fields'
  rw [fields, fields']
  exact ⟨rfl, rfl⟩

/-- **An accepted quote leaves the settings, the check and the look as they were.** -/
theorem settings_stay (d : Attempt PerpUpG0004.Matcher.entry 2 3) (ok : d.ok) :
    settingsOf (d.account 0 (R := ByteArray) id).new.data = settingsOf (d.c.acctOrEmpty (d.key 0)).data ∧
      (Context.readBytes (d.account 0 (R := ByteArray) id).new.data).portfolio =
        (Context.readBytes (d.c.acctOrEmpty (d.key 0)).data).portfolio ∧
      (Context.readBytes (d.account 0 (R := ByteArray) id).new.data).marketId =
        (Context.readBytes (d.c.acctOrEmpty (d.key 0)).data).marketId ∧
      (Context.readBytes (d.account 0 (R := ByteArray) id).new.data).adapter =
        (Context.readBytes (d.c.acctOrEmpty (d.key 0)).data).adapter ∧
      (∀ slot mark, checkOf (d.account 0 (R := ByteArray) id).new.data slot mark =
        checkOf (d.c.acctOrEmpty (d.key 0)).data slot mark) ∧
      (∀ slot, lookOf (d.account 0 (R := ByteArray) id).new.data slot =
        lookOf (d.c.acctOrEmpty (d.key 0)).data slot) := by
  obtain ⟨a, quoted, data, _, _, _, size⟩ := quote_accepted d ok
  have fields := Context.readBytes_set (d.c.acctOrEmpty (d.key 0)).data
    [.header 0, .seq (byteArrayReadU64 d.ix 8), .price a.price, .qty a.qty] (by
      show 232 ≤ _
      omega)
  rw [← data] at fields
  simp only [List.foldl_cons, List.foldl_nil, Context.Put.apply] at fields
  unfold settingsOf checkOf lookOf
  rw [fields]
  exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- **Whoever sends a quote**, with or without Core, an accepted call changes only the data of the context and calls no
program. -/
theorem direct_call_writes_only_context (d : Attempt PerpUpG0004.Matcher.entry 2 3) (ok : d.ok) :
    (d.account 0 (R := ByteArray) id).OnlyDataChanges ∧ d.OnlyChanges [d.key 0] ∧ d.calls = [] := by
  obtain ⟨_, _, _, data, only, silent, _⟩ := quote_accepted d ok
  exact ⟨data, only, silent⟩

end PerpUpG0004.Matcher.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "PerpUpG0004.Matcher.Proofs."
