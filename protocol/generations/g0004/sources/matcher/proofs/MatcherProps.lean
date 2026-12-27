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

/-- The rule returns an error for one of three reasons only, an old price, nothing left to quote, or an adding fill whose
price does not fit (`CutOff`), never for a number that does not fit. Single steps of the program may wrap on the way;
`quote_cases` says that the result is exact. -/
theorem quote_refuses_only_age_room_or_price (p : Pool) (a : Ask) (f : SettingsFit p) (v : Valid a)
    (e : UInt64) (refused : (quote p a).eval = .error e) :
    e = PErr.oracleStale ∨ e = PErr.oiLimitExceeded ∨ (e = PErr.execPriceClamp ∧ CutOff p a) := by
  rcases quote_cases p a f v with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, cut, h⟩ | ⟨_, _, _, r, h, _⟩
  · exact .inl (Except.error.inj (h.symm.trans refused)).symm
  · exact .inr (.inl (Except.error.inj (h.symm.trans refused)).symm)
  · exact .inr (.inr ⟨(Except.error.inj (h.symm.trans refused)).symm, cut⟩)
  · rw [h] at refused; cases refused

/-- **The third refusal**: a fill that adds to the pool, with a price that is not old and something left to take, is
refused for its price exactly when the half-spread or the line's distance does not fit. -/
theorem cut_off_refused (p : Pool) (a : Ask) (f : SettingsFit p) (v : Valid a)
    (young : a.oldPrice = 0) (room : 0 < roomN p a) (cut : CutOff p a) :
    (quote p a).eval = .error PErr.execPriceClamp := by
  rcases quote_cases p a f v with ⟨_, old, _⟩ | ⟨_, empty, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, no, _⟩
  · exact absurd young old
  · omega
  · exact h
  · exact absurd cut no

/-- The parts of an answer. -/
theorem quote_answer (p : Pool) (a : Ask) (f : SettingsFit p) (v : Valid a) (r : Answer)
    (ok : (quote p a).eval = .ok r) :
    (Reduces a ∨ a.oldPrice = 0) ∧ 0 < roomN p a ∧ ¬ CutOff p a ∧ r.qty.toNat = sizeN p a ∧
      r.price.toNat = (if a.takerBuys ≠ 0 then a.mark.toNat + distanceN p a
        else a.mark.toNat - distanceN p a) := by
  rcases quote_cases p a f v with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨young, room, fits, s, h, q, pr⟩
  · rw [h] at ok; cases ok
  · rw [h] at ok; cases ok
  · rw [h] at ok; cases ok
  · cases Except.ok.inj (h.symm.trans ok)
    exact ⟨young, room, fits, q, pr⟩

/-- A quote is only given for a row that Core can send. -/
theorem quote_valid (p : Pool) (a : Ask) (r : Answer) (ok : (quote p a).eval = .ok r) :
    Valid a := by
  unfold quote at ok
  obtain ⟨_, checked, _⟩ := Scalar.eval_ok_bind.mp ok
  have h := Scalar.eval_ok_require.mp checked
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- **A good answer in form**: a price in Core's range, and a quantity that is not 0 and not more than asked. -/
theorem quote_good (p : Pool) (a : Ask) (f : SettingsFit p) (r : Answer)
    (ok : (quote p a).eval = .ok r) :
    0 < r.price.toNat ∧ r.price.toNat ≤ 1000000000000 ∧ 0 < r.qty.toNat ∧ r.qty.toNat ≤ a.qty.toNat := by
  have v := quote_valid p a r ok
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
theorem mark_or_better (p : Pool) (a : Ask) (f : SettingsFit p) (r : Answer)
    (ok : (quote p a).eval = .ok r) :
    (a.takerBuys ≠ 0 → a.mark.toNat ≤ r.price.toNat) ∧ (a.takerBuys = 0 → r.price.toNat ≤ a.mark.toNat) ∧
      (r.price.toNat - a.mark.toNat) + (a.mark.toNat - r.price.toNat) ≤ a.mark.toNat * a.bandBps.toNat / 10000 ∧
      (a.oldPrice ≠ 0 → r.price = a.mark) := by
  have v := quote_valid p a r ok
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
whoever asks, ends at `limitN` or before, which is within the capacity and `maxOi`. This bounds what one quote offers from
the position in the request, not the pool's position over time. -/
theorem quote_size_bound (p : Pool) (a : Ask) (f : SettingsFit p) (r : Answer) (ok : (quote p a).eval = .ok r) :
    (Reduces a → r.qty.toNat ≤ a.makerContracts.toNat) ∧
      (¬ Reduces a → a.makerContracts.toNat + r.qty.toNat ≤ limitN p a) ∧
      limitN p a ≤ p.maxOi.toNat ∧ limitN p a ≤ capN p a := by
  have v := quote_valid p a r ok
  obtain ⟨_, room, _, q, _⟩ := quote_answer p a f v r ok
  have within : r.qty.toNat ≤ roomN p a := by rw [q]; exact Nat.min_le_right _ _
  unfold roomN at within room
  refine ⟨fun red => ?_, fun adds => ?_, limit_le_maxOi p a, limit_le_capacity p a⟩
  · rwa [ite_eq_left red] at within
  · rw [ite_eq_right adds] at within room
    omega

/-- A position of up to `times` capacities is `times` fifteenths of the money as notional. -/
theorem notional_of_capacities (p : Pool) (a : Ask) {times held : Nat} (within : held ≤ times * capN p a) :
    held * a.mark.toNat * 15 ≤ times * min p.money.toNat p.depth.toNat * 1000000 := by
  have capacity : capN p a * (15 * a.mark.toNat) ≤ min p.money.toNat p.depth.toNat * 1000000 := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) (Nat.div_mul_le_self _ _)
  have step := Nat.mul_le_mul_right (15 * a.mark.toNat) within
  rw [Nat.mul_assoc held, Nat.mul_comm a.mark.toNat 15]
  refine Nat.le_trans step ?_
  rw [Nat.mul_assoc times, Nat.mul_assoc times]
  exact Nat.mul_le_mul_left times capacity

/-- **The notional one quote can leave the pool with**: a fill that adds to the pool is quoted only up to a position
whose notional at the quoted mark is a fifteenth of the pool's money or of the depth risk, whichever is less, at any
mark. It is a bound for each quote and not an invariant: a position that exists grows with the price, and money can
leave the pool. -/
theorem added_notional_bound (p : Pool) (a : Ask) (f : SettingsFit p) (r : Answer)
    (ok : (quote p a).eval = .ok r) (adds : ¬ Reduces a) :
    (a.makerContracts.toNat + r.qty.toNat) * a.mark.toNat * 15 ≤ min p.money.toNat p.depth.toNat * 1000000 := by
  have ⟨_, bound, _, inside⟩ := quote_size_bound p a f r ok
  have := notional_of_capacities p a (times := 1) (held := a.makerContracts.toNat + r.qty.toNat)
    (by rw [Nat.one_mul]; exact Nat.le_trans (bound adds) inside)
  rwa [Nat.one_mul] at this

/-- **A fill that reduces the pool is always quoted**: at any price age, at any capacity and any `maxOi`, for the asked
quantity up to what the pool holds, at most the half-spread from the mark (rounded up to a tick). That it is quoted
does not say that Core executes it. -/
theorem reduce_always_quoted (p : Pool) (a : Ask) (f : SettingsFit p) (v : Valid a) (red : Reduces a) :
    ∃ r, (quote p a).eval = .ok r ∧ r.qty.toNat = min a.qty.toNat a.makerContracts.toNat ∧
      (r.price.toNat - a.mark.toNat) + (a.mark.toNat - r.price.toNat)
        ≤ Spec.ceil (a.mark.toNat * p.halfSpread.toNat) 10000 := by
  have room : roomN p a = a.makerContracts.toNat := by unfold roomN; rw [ite_eq_left red]
  have held := red.1
  rcases quote_cases p a f v with ⟨no, _, _⟩ | ⟨_, empty, _⟩ | ⟨_, _, cut, _⟩ | ⟨_, some, _, r, h, q, pr⟩
  · exact absurd red no
  · omega
  · exact absurd red cut.1
  refine ⟨r, h, by rw [q]; unfold sizeN; rw [room], ?_⟩
  have far : distanceN p a ≤ Spec.ceil (a.mark.toNat * p.halfSpread.toNat) 10000 := by
    unfold distanceN
    split
    · exact Nat.zero_le _
    exact Spec.ceil_mono (Nat.mul_le_mul_left _ (Nat.min_le_left _ _))
  have := distance_le p a v some
  have side := ticks_le_room a red
  unfold priceRoomN at side
  have m0 := v.mark0
  rw [pr]
  split <;> rename_i buys
  · omega
  · rw [ite_eq_right buys] at side; omega

/-- **A fill that adds to the pool carries at least the half-spread**, rounded up to a tick, against the taker, whatever
the mark and whoever asks. -/
theorem adding_carries_half_spread (p : Pool) (a : Ask) (f : SettingsFit p) (r : Answer) (adds : ¬ Reduces a)
    (ok : (quote p a).eval = .ok r) :
    Spec.ceil (a.mark.toNat * p.halfSpread.toNat) 10000
      ≤ (if a.takerBuys ≠ 0 then r.price.toNat - a.mark.toNat else a.mark.toNat - r.price.toNat) := by
  have v := quote_valid p a r ok
  obtain ⟨young, room, fits, q, pr⟩ := quote_answer p a f v r ok
  have old : a.oldPrice = 0 := young.resolve_left adds
  have half : p.halfSpread.toNat ≤ ceilingN a :=
    Nat.le_of_not_lt fun short => fits ⟨adds, .inl short⟩
  have size : 0 < sizeN p a := by unfold sizeN; have := v.qty; omega
  have least : Spec.ceil (a.mark.toNat * p.halfSpread.toNat) 10000 ≤ distanceN p a := by
    unfold distanceN
    rw [ite_eq_right (not_not_intro old), ite_eq_right adds]
    have := (Spec.delta_bounds a.mark.toNat (kneeN p a) p.baseCapacity.toNat p.halfSpread.toNat p.skew.toNat
      p.slope.toNat (ceilingN a) a.makerContracts.toNat _ size).1
    rwa [Nat.min_eq_left half] at this
  have far := distance_room p a v room fits
  unfold priceRoomN at far
  have m0 := v.mark0
  rw [pr]
  split <;> rename_i buys
  · omega
  · rw [ite_eq_right buys] at far; omega

/-- Two rows of one side of the book at one price and one band. -/
def SameOffer (a b : Ask) : Prop :=
  a.takerBuys = b.takerBuys ∧ a.mark = b.mark ∧ a.bandBps = b.bandBps ∧ a.oldPrice = b.oldPrice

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
  obtain ⟨_, m1, b1, old1⟩ := e1
  obtain ⟨_, m2, b2, old2⟩ := e2
  have o1 : first.oldPrice = 0 := old1.trans young
  have o2 : second.oldPrice = 0 := old2.trans young
  have c1 : first.makerContracts = whole.makerContracts := held
  have reach : ∀ a : Ask, a.mark = whole.mark → limitN p a = limitN p whole ∧ kneeN p a = kneeN p whole := by
    intro a same; unfold limitN kneeN capN; rw [same]; exact ⟨rfl, rfl⟩
  have ⟨limit1, knee1⟩ := reach first m1
  have ⟨limit2, knee2⟩ := reach second m2
  have ceil1 : ceilingN first = ceilingN whole := by
    unfold ceilingN ticksN; rw [m1, b1, ite_eq_right adds.1, ite_eq_right adds.2.1]
  have ceil2 : ceilingN second = ceilingN whole := by
    unfold ceilingN ticksN; rw [m2, b2, ite_eq_right adds.1, ite_eq_right adds.2.2]
  have room : roomN p whole = limitN p whole - whole.makerContracts.toNat := by
    unfold roomN; rw [ite_eq_right adds.1]
  have size : sizeN p whole = whole.qty.toNat := by unfold sizeN; omega
  have size1 : sizeN p first = first.qty.toNat := by
    unfold sizeN roomN; rw [ite_eq_right adds.2.1, limit1, c1]; omega
  have size2 : sizeN p second = second.qty.toNat := by
    unfold sizeN roomN; rw [ite_eq_right adds.2.2, limit2, next]; omega
  have d : ∀ a : Ask, a.oldPrice = 0 → ¬ Reduces a → distanceN p a =
      Spec.delta a.mark.toNat (kneeN p a) p.baseCapacity.toNat p.halfSpread.toNat p.skew.toNat p.slope.toNat (ceilingN a)
        a.makerContracts.toNat (sizeN p a) := by
    intro a old no
    unfold distanceN
    rw [ite_eq_right (fun h : a.oldPrice ≠ 0 => h old), ite_eq_right no]
  rw [d whole young adds.1, d first o1 adds.2.1, d second o2 adds.2.2, size, size1, size2, m1, m2, knee1, knee2, ceil1,
    ceil2, c1, next, both]
  exact Spec.delta_split _ _ _ _ _ _ _ _ _ _ q1 q2

/-! ### Accepted calls -/

/-- **An accepted call answers in the form Core reads.** For settings that `Init` accepts, what an accepted quote leaves
in the context passes `MatcherRequest.GoodAnswer` for the request's one row, under the request's number. That is about
the form and the ranges of the answer, not about whether Core accepts the trade. -/
theorem quote_good_answer (d : Attempt PerpUpG0004.Matcher.entry 2 3) (ok : d.ok)
    (f : SettingsFit (settingsOf (d.c.acctOrEmpty (d.key 0)).data))
    (context : byteArrayReadU32 (d.c.acctOrEmpty (d.key 0)).data 0 = Context.marker) :
    MatcherRequest.GoodAnswer (d.account 0 (R := ByteArray) id).new.data (byteArrayReadU64 d.ix 8) 1
      (MatcherRequest.row d.ix) := by
  obtain ⟨a, quoted, data, _, _, _, size⟩ := quote_accepted d ok
  have f' : SettingsFit (poolOf (d.c.acctOrEmpty (d.key 0)).data (d.c.acctOrEmpty (d.key 1)).data) :=
    ⟨f.half, f.skew, f.slope0, f.slope, f.maxOi, f.base0, f.base⟩
  have good := quote_good _ _ f' a quoted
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
  have asked : (MatcherRequest.row d.ix 0).qty = (askOf d.ix).qty := rfl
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

/-- **Two accepted quotes agree**, whoever sent them and whatever else their transactions hold: with the same row, the same
settings and the same money of the pool, the context shows the same price and quantity. What is refused, and with which
error, is `answer_depends_only_on_row_money_settings` and `caller_is_no_input`. -/
theorem accepted_quotes_agree (d e : Attempt PerpUpG0004.Matcher.entry 2 3) (okd : d.ok) (oke : e.ok)
    (row : askOf d.ix = askOf e.ix)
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
    rw [row, settings, money] at quoted
    exact Except.ok.inj (quoted.symm.trans quoted')
  subst same
  have fields := Context.readBytes_set (d.c.acctOrEmpty (d.key 0)).data
    [.header 0, .seq (byteArrayReadU64 d.ix 8), .price a.price, .qty a.qty] (Nat.le_of_eq size.symm)
  have fields' := Context.readBytes_set (e.c.acctOrEmpty (e.key 0)).data
    [.header 0, .seq (byteArrayReadU64 e.ix 8), .price a.price, .qty a.qty] (Nat.le_of_eq size'.symm)
  rw [← data] at fields
  rw [← data'] at fields'
  rw [fields, fields']
  exact ⟨rfl, rfl⟩

/-- **An accepted quote leaves the settings as they were.** -/
theorem settings_stay (d : Attempt PerpUpG0004.Matcher.entry 2 3) (ok : d.ok) :
    settingsOf (d.account 0 (R := ByteArray) id).new.data = settingsOf (d.c.acctOrEmpty (d.key 0)).data ∧
      (Context.readBytes (d.account 0 (R := ByteArray) id).new.data).portfolio =
        (Context.readBytes (d.c.acctOrEmpty (d.key 0)).data).portfolio ∧
      (Context.readBytes (d.account 0 (R := ByteArray) id).new.data).marketId =
        (Context.readBytes (d.c.acctOrEmpty (d.key 0)).data).marketId := by
  obtain ⟨a, quoted, data, _, _, _, size⟩ := quote_accepted d ok
  have fields := Context.readBytes_set (d.c.acctOrEmpty (d.key 0)).data
    [.header 0, .seq (byteArrayReadU64 d.ix 8), .price a.price, .qty a.qty] (by
      show 232 ≤ _
      omega)
  rw [← data] at fields
  simp only [List.foldl_cons, List.foldl_nil, Context.Put.apply] at fields
  unfold settingsOf
  rw [fields]
  exact ⟨rfl, rfl, rfl⟩

/-- **Whoever sends a quote**, with or without Core, an accepted call changes only the data of the context and calls no
program. -/
theorem direct_call_writes_only_context (d : Attempt PerpUpG0004.Matcher.entry 2 3) (ok : d.ok) :
    (d.account 0 (R := ByteArray) id).OnlyDataChanges ∧ d.OnlyChanges [d.key 0] ∧ d.calls = [] := by
  obtain ⟨_, _, _, data, only, silent, _⟩ := quote_accepted d ok
  exact ⟨data, only, silent⟩

end PerpUpG0004.Matcher.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "PerpUpG0004.Matcher.Proofs."
