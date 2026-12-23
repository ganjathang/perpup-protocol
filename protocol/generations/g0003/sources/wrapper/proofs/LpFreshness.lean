/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Can an old price be used against me in an LP execution? What the Wrapper's own handlers require of the
  price account and the mint reference before an execution prices a deposit or a redemption, at the slot
  and time of that transaction, on the accounts as the instruction found them.

  The Wrapper checks age and arming. It does not check the confidence: that bound is `Aggregate`'s
  (feed/proofs/FeedHandlers.lean).
-/
import PerpUpG0003.LpRunning
import PerpUpG0003.Timeless

namespace PerpUpG0003.LpFreshness

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Wrapper PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0003.LpHandlers
open PerpUpG0003.LpRunning (execution_ok)
open PerpUpG0003.LpReturn (filled reserved_ok)

/-- The round in the price account whose data is at `e` is the one of the reference at `f`, it is recent
    by its time and by its signed slot at slot `slot` and time `now`, and the movement limit is not armed. -/
structure Usable (s : SvmState) (e f slot now : UInt64) : Prop where
  digest : s.readU64 (e + Price.digest) = s.readU64 (f + Ref.digest) ∧
    s.readU64 (e + 8 + Price.digest) = s.readU64 (f + 8 + Ref.digest) ∧
    s.readU64 (e + 16 + Price.digest) = s.readU64 (f + 16 + Ref.digest)
  round : s.readU64 (e + Price.publishTime) = s.readU64 (f + Ref.time)
  time : if isLater (s.readU64 (e + Price.publishTime)) now then s.readU64 (e + Price.publishTime) - now ≤ 30
    else now - s.readU64 (e + Price.publishTime) ≤ 60
  slot : s.readU64 (e + Price.signedSlot) ≤ slot ∧ slot - s.readU64 (e + Price.signedSlot) ≤ 286
  notArmed : limitArmed (s.readU8 (f + Ref.armed)).toUInt64 (s.readU64 (f + Ref.armedAt)) now = false

/-- Takes the next step of the accepted run `h`, a load. -/
macro "ld " h:ident : tactic => `(tactic|
  (have next := bind_ok.mp $h:ident
   clear $h:ident
   obtain ⟨_, _, one, $h:ident⟩ := next
   simp only [load64_ok, load8_ok] at one
   obtain ⟨value, state⟩ := one
   rw [state, value] at $h:ident
   clear value state))

theorem evidenceUsable_true {price mintRef clock : UInt64} {s t : SvmState} (h : evidenceUsable price mintRef clock s = .ok true t) :
    t = s ∧ Usable s (price + 88) (mintRef + 88) (s.readU64 (clock + 0)) (s.readU64 (clock + 32)) := by
  unfold evidenceUsable at h
  ld h; ld h
  split at h
  · exact absurd (pure_ok.mp h).1 (by decide)
  next d0 =>
  ld h; ld h
  split at h
  · exact absurd (pure_ok.mp h).1 (by decide)
  next d1 =>
  ld h; ld h
  split at h
  · exact absurd (pure_ok.mp h).1 (by decide)
  next d2 =>
  ld h; ld h
  split at h
  · exact absurd (pure_ok.mp h).1 (by decide)
  next same =>
  ld h
  split at h
  · exact absurd (pure_ok.mp h).1 (by decide)
  next young =>
  ld h; ld h
  split at h
  · exact absurd (pure_ok.mp h).1 (by decide)
  next signed =>
  unfold limitIsArmed at h
  obtain ⟨armed, x, lim, h⟩ := bind_ok.mp h
  obtain ⟨_, _, one, lim⟩ := bind_ok.mp lim
  obtain ⟨rfl, rfl⟩ := load8_ok.mp one
  ld lim; ld lim
  obtain ⟨rfl, rfl⟩ := pure_ok.mp lim
  obtain ⟨value, rfl⟩ := pure_ok.mp h
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at d0 d1 d2 same
  have add0 (x : UInt64) : x + 0 = x := UInt64.add_zero x
  refine ⟨rfl, ?_⟩
  change Usable _ (AccountView.dataPtr price) (AccountView.dataPtr mintRef) _ _
  refine ⟨⟨?_, ?_, ?_⟩, same, ?_, ?_, ?_⟩
  · exact d0
  · exact d1
  · exact d2
  · rw [Bool.not_eq_true, Bool.not_eq_false'] at young
    unfold timeUsable at young
    split at young
    · next later => rw [ite_eq_left later]; exact of_decide_eq_true young
    · next earlier => rw [ite_eq_right earlier]; exact of_decide_eq_true young
  · rw [Bool.not_eq_true, Bool.not_eq_false'] at signed
    unfold slotUsable at signed
    rw [Bool.and_eq_true] at signed
    exact ⟨of_decide_eq_true signed.1, of_decide_eq_true signed.2⟩
  · revert value
    cases limitArmed _ _ _ <;> simp

/-- The valuation check of an execution (`status` 0, a price needed): the price account and the reference
    of the block are usable at the slot and time in the clock buffer. -/
theorem checkValuation_usable {block clock : UInt64} {u : Unit} {s t : SvmState}
    (h : checkValuation block clock 0 true s = .ok u t) :
    Usable s (s.readU64 (block + 8 * Blk.price) + 88) (s.readU64 (block + 8 * Blk.mintRef) + 88)
      (s.readU64 (clock + 0)) (s.readU64 (clock + 32)) := by
  unfold checkValuation at h
  obtain ⟨market, x1, a1, h⟩ := bind_ok.mp h
  have := reads a1; subst x1
  obtain ⟨portfolio, x2, a2, h⟩ := bind_ok.mp h
  have := reads a2; subst x2
  obtain ⟨price, x3, a3, h⟩ := bind_ok.mp h
  unfold acc at a3
  obtain ⟨rfl, ex⟩ := load64_ok.mp a3; subst x3
  obtain ⟨positioned, x4, a4, h⟩ := bind_ok.mp h
  have := reads a4; subst x4
  rw [ite_eq_left (show ((0 : UInt64) == 0 && (true || positioned != 0)) = true by simp)] at h
  obtain ⟨mintRef, x5, a5, h⟩ := bind_ok.mp h
  unfold acc at a5
  obtain ⟨rfl, ex⟩ := load64_ok.mp a5; subst x5
  obtain ⟨usable, x6, ev, h⟩ := bind_ok.mp h
  obtain ⟨_, x7, need, -⟩ := bind_ok.mp h
  obtain ⟨yes, -⟩ := require_ok.mp need
  subst yes
  exact (evidenceUsable_true ev).2

/-- **An execution that prices has a usable price.** `executePriced` succeeds only when the price account
    (account 5) shows the round of the mint reference (account 13), recent at the slot and time in the clock
    buffer, with the movement limit not armed. -/
theorem executePriced_usable {arr way r clock : UInt64} {u : Unit} {s t : SvmState}
    (h : executePriced arr way r clock s = .ok u t) :
    Usable s (s.readU64 (arr + 8 + 8 * Blk.price) + 88) (s.readU64 (arr + 8 + 8 * Blk.mintRef) + 88)
      (s.readU64 (clock + 0)) (s.readU64 (clock + 32)) := by
  unfold executePriced at h
  obtain ⟨v, x1, al, h⟩ := bind_ok.mp h
  have same : x1.mem = s.mem := by
    simp only [stackAlloc, rawStackAlloc, SvmStep.ok.injEq] at al
    rw [← al.2]
  obtain ⟨e, x2, data, h⟩ := bind_ok.mp h
  have := reads data; subst x2
  ld h
  ld h; ld h; ld h; ld h
  obtain ⟨_, x3, need, h⟩ := bind_ok.mp h
  obtain ⟨-, ex⟩ := require_ok.mp need; subst x3
  obtain ⟨_, x4, check, -⟩ := bind_ok.mp h
  have u := checkValuation_usable check
  have r64 (p : UInt64) : x1.readU64 p = s.readU64 p := by simp only [SvmState.readU64, SvmState.readU32, same]
  have r8 (p : UInt64) : x1.readU8 p = s.readU8 p := by simp only [SvmState.readU8, same]
  obtain ⟨d, rd, tm, sl, na⟩ := u
  simp only [r64, r8] at d rd tm sl na
  exact ⟨d, rd, tm, sl, na⟩

/-- `readClock` leaves the slot and time of the transaction in the buffer and nothing else. -/
theorem readClock_ok {out : UInt64} {u : Unit} {s t : SvmState} (h : readClock out s = .ok u t) (w : out.toNat + 40 < 2 ^ 64) :
    t.readU64 (out + 0) = s.slot ∧ t.readU64 (out + 32) = s.unixTimestamp ∧ Wrote out.toNat 40 s t := by
  unfold readClock at h
  obtain ⟨rc, x1, sys, h⟩ := bind_ok.mp h
  obtain ⟨_, x2, need, h⟩ := bind_ok.mp h
  obtain ⟨zero, ex⟩ := require_ok.mp need; subst x2
  ld h
  obtain ⟨-, ex⟩ := require_ok.mp h; subst t
  have z : rc = 0 := beq_iff_eq.mp zero
  refine ⟨?_, ?_, clock_wrote sys w⟩
  all_goals
    unfold sysGetClock at sys
    split at sys
    · cases sys; exact absurd z (by decide)
    split at sys
    · cases sys
    cases sys
    have at' (o : UInt64) (l : o.toNat + 8 ≤ 40) : (out + o).toNat = out.toNat + o.toNat := plus (by omega)
    have a0 := at' 0 (by decide); have a8 := at' 8 (by decide); have a16 := at' 16 (by decide)
    have a24 := at' 24 (by decide); have a32 := at' 32 (by decide)
    have n0 : (0 : UInt64).toNat = 0 := rfl
    have n8 : (8 : UInt64).toNat = 8 := rfl
    have n16 : (16 : UInt64).toNat = 16 := rfl
    have n24 : (24 : UInt64).toNat = 24 := rfl
    have n32 : (32 : UInt64).toNat = 32 := rfl
    have e : out + 0 = out := UInt64.add_zero out
    have skip (m : SvmState) (q p v : UInt64) (hq : q.toNat + 8 < 2 ^ 64) (hp : p.toNat + 8 ≤ 2 ^ 64)
        (d : q.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ q.toNat) : (m.writeU64 q v).readU64 p = m.readU64 p :=
      (wrote64 (p := q) (v := v) m hq).r64 (by omega) hp
  · rw [e]
    rw [skip _ (out + 32) out _ (by omega) (by omega) (by omega), skip _ (out + 24) out _ (by omega) (by omega) (by omega),
      skip _ (out + 16) out _ (by omega) (by omega) (by omega), skip _ (out + 8) out _ (by omega) (by omega) (by omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  · exact SvmState.readU64_writeU64_same _ _ _

/-- When the pricing question is answered with yes, the clock buffer holds the slot and time of the state
    that asked, and nothing else changed. -/
theorem prices_read {arr r clock : UInt64} {s s1 : SvmState} (first : pricesRequest arr r clock s = .ok true s1)
    (w : clock.toNat + 40 < 2 ^ 64) :
    s1.readU64 (clock + 0) = s.slot ∧ s1.readU64 (clock + 32) = s.unixTimestamp ∧ Wrote clock.toNat 40 s s1 := by
  unfold pricesRequest at first
  obtain ⟨market, x1, a1, first⟩ := bind_ok.mp first
  have := reads a1; subst x1
  obtain ⟨known, x2, km, first⟩ := bind_ok.mp first
  have := reads km; subst x2
  split at first
  · exact absurd (pure_ok.mp first).1 (by decide)
  obtain ⟨_, x3, rc, first⟩ := bind_ok.mp first
  obtain ⟨slot, time, wrote⟩ := readClock_ok rc w
  ld first; ld first
  obtain ⟨-, ex⟩ := pure_ok.mp first; subst s1
  exact ⟨slot, time, wrote⟩

/-- Usability does not depend on anything written to new stack: it carries back to an earlier state. -/
theorem Usable.back {s t : SvmState} {k : Nat} {pa fa slot now : UInt64} (u : Uses k s t) (np : Near s (pa + 88))
    (nf : Near s (fa + 88)) (use : Usable t (pa + 88) (fa + 88) slot now) : Usable s (pa + 88) (fa + 88) slot now := by
  obtain ⟨⟨d0, d1, d2⟩, rd, tm, sl, na⟩ := use
  have p (o : UInt64) (l : o.toNat ≤ 4096) := u.word np l
  have f (o : UInt64) (l : o.toNat ≤ 4096) := u.word nf l
  have two (x y z : UInt64) : x + y + z = x + (y + z) := UInt64.add_assoc x y z
  simp only [two (pa + 88) 8, two (fa + 88) 8, two (pa + 88) 16, two (fa + 88) 16] at d0 d1 d2
  rw [p Price.digest (by decide), f Ref.digest (by decide)] at d0
  rw [p (8 + Price.digest) (by decide), f (8 + Ref.digest) (by decide)] at d1
  rw [p (16 + Price.digest) (by decide), f (16 + Ref.digest) (by decide)] at d2
  rw [p Price.publishTime (by decide), f Ref.time (by decide)] at rd
  rw [p Price.publishTime (by decide)] at tm
  rw [p Price.signedSlot (by decide)] at sl
  rw [u.byte nf (show Ref.armed.toNat ≤ 4096 by decide), f Ref.armedAt (by decide)] at na
  refine ⟨⟨d0, ?_, ?_⟩, rd, tm, sl, na⟩
  · simp only [two (pa + 88) 8, two (fa + 88) 8]
    exact d1
  · simp only [two (pa + 88) 16, two (fa + 88) 16]
    exact d2

instance (a i : UInt64) : Timeless (acc a i) := by timeless [acc]
instance (a : UInt64) : Timeless (requireSigned a) := by timeless [requireSigned, AccountView.isSigner]
instance (a p c : UInt64) : Timeless (checkExecution a p c) := by
  timeless [checkExecution, requireSigned, Wrapper.requireWritable, blockWritable, lpPool, blockBindings, marketBindings,
    paymentBindings, requireKey, acc, AccountView.isSigner, AccountView.isWritable, AccountView.dataLen, seedStart, part, seedsDiff]
instance (a b c : UInt64) : Timeless (lpRequest a b c) := by
  timeless [lpRequest, requestSeeds, seedStart, part, requireStored, AccountView.dataLen]
instance (a b c d : UInt64) : Timeless (reservedLot a b c d) := by
  timeless [reservedLot, lotSeeds, seedStart, part, requireStored, requireKey, AccountView.dataLen]

/-- **A deposit or a redemption is priced only at a current price.** A successful `ExecuteLpRequest` is the
    question whether the request is priced, asked in a state that differs from the instruction's start by new
    stack only and shows the same slot and time, followed by the priced execution or by the return of the
    asset. When it prices, the price account (account 5) and the mint reference (account 13), as the
    instruction found them, were usable at the slot and time of the transaction. -/
theorem executeLpRequest_current {arr program count : UInt64} {u : Unit} {s t : SvmState}
    (h : executeLpRequest arr program count s = .ok u t) (i : Input s arr 21) (room : 4096 ≤ s.stackSp.toNat) :
    ∃ (way clock : UInt64) (priced : Bool) (before after : SvmState),
      before.slot = s.slot ∧ before.unixTimestamp = s.unixTimestamp ∧ Uses 1400 s before ∧
      pricesRequest arr (s.readU64 (arr + 8 * 14) + 88) clock before = .ok priced after ∧
      (if priced then executePriced arr way (s.readU64 (arr + 8 * 14) + 88) clock after
        else returnAsset arr way (s.readU64 (arr + 8 * 14) + 88) after) = .ok u t ∧
      (priced = true → Usable s (s.readU64 (arr + 8 * 5) + 88) (s.readU64 (arr + 8 * 13) + 88) s.slot s.unixTimestamp) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  -- everything after the clock buffer is taken
  have finish (way : UInt64) (y : SvmState) (k : Nat) (us : Uses k s y) (kb : k ≤ 920) (sl : y.slot = s.slot)
      (tm : y.unixTimestamp = s.unixTimestamp)
      (h : (do priceOrReturn arr way (s.readU64 (arr + 8 * 14) + 88) (← stackAlloc 40)) y = .ok u t) :
      ∃ (way clock : UInt64) (priced : Bool) (before after : SvmState),
        before.slot = s.slot ∧ before.unixTimestamp = s.unixTimestamp ∧ Uses 1400 s before ∧
        pricesRequest arr (s.readU64 (arr + 8 * 14) + 88) clock before = .ok priced after ∧
        (if priced then executePriced arr way (s.readU64 (arr + 8 * 14) + 88) clock after
          else returnAsset arr way (s.readU64 (arr + 8 * 14) + 88) after) = .ok u t ∧
        (priced = true → Usable s (s.readU64 (arr + 8 * 5) + 88) (s.readU64 (arr + 8 * 13) + 88) s.slot s.unixTimestamp) := by
    have q := us.room; have q' := us.low
    obtain ⟨clock, z, al, h⟩ := bind_ok.mp h
    obtain ⟨ce, csp, cu⟩ := alloc_ok al (by decide) (by change 40 ≤ y.stackSp.toNat; omega)
    have ct := timeless_ok al
    have n40 : (40 : UInt64).toNat = 40 := rfl
    have fit : clock.toNat + 40 < 2 ^ 64 := by omega
    have uz := us.trans cu
    unfold priceOrReturn at h
    obtain ⟨priced, after, first, h⟩ := bind_ok.mp h
    have run : (if priced then executePriced arr way (s.readU64 (arr + 8 * 14) + 88) clock after
        else returnAsset arr way (s.readU64 (arr + 8 * 14) + 88) after) = .ok u t := by
      cases priced <;> exact h
    refine ⟨way, clock, priced, z, after, ct.1.trans sl, ct.2.trans tm, uz.more (by change k + 40 ≤ 1400; omega), first, run, ?_⟩
    intro yes
    subst yes
    obtain ⟨slot, time, wrote⟩ := prices_read first fit
    have use := executePriced_usable (ite_eq_left (show true = true from rfl) ▸ run)
    rw [slot, time, ct.1, ct.2, sl, tm] at use
    have ua := uz.wrote wrote (by omega)
    have a8 (j : UInt64) (l : j.toNat < 21) : after.readU64 (arr + 8 * j) = s.readU64 (arr + 8 * j) := i.same ua.ran j l
    have e5 : arr + 8 + 8 * Blk.price = arr + 8 * 5 := by
      rw [UInt64.add_assoc]
      rfl
    have e13 : arr + 8 + 8 * Blk.mintRef = arr + 8 * 13 := by
      rw [UInt64.add_assoc]
      rfl
    rw [e5, e13, a8 5 (by decide), a8 13 (by decide)] at use
    exact use.back ua (near (i.acc 5 (by decide)) top).2 (near (i.acc 13 (by decide)) top).2
  unfold executeLpRequest at h
  obtain ⟨_, t1, k1, h⟩ := bind_ok.mp h
  obtain ⟨u1, -⟩ := execution_ok k1 i (by omega)
  have s1 := timeless_ok k1
  have q1 := u1.room; have q1' := u1.low
  obtain ⟨pool, x, d, h⟩ := bind_ok.mp h
  obtain ⟨p1, p2⟩ := acc_ok.mp d
  rw [p2, show pool = s.readU64 (arr + 8 * 1) from p1.trans (i.same u1.ran 1 (by decide))] at h
  clear p1 p2 d
  obtain ⟨request, x, d, h⟩ := bind_ok.mp h
  obtain ⟨p1, p2⟩ := acc_ok.mp d
  rw [p2, show request = s.readU64 (arr + 8 * 14) from p1.trans (i.same u1.ran 14 (by decide))] at h
  clear p1 p2 d
  obtain ⟨r, t2, k2, h⟩ := bind_ok.mp h
  obtain ⟨er, u2, -⟩ := request_ok k2 (by omega)
  rw [er] at h
  clear er
  have s2 := timeless_ok k2
  have u12 := u1.trans u2
  have q := u12.room; have q' := u12.low
  have sl2 : t2.slot = s.slot := s2.1.trans s1.1
  have tm2 : t2.unixTimestamp = s.unixTimestamp := s2.2.trans s1.2
  obtain ⟨state, x, d, h⟩ := bind_ok.mp h
  rw [(load8_ok.mp d).2] at h; clear d
  obtain ⟨_, x, d, h⟩ := bind_ok.mp h
  rw [(require_ok.mp d).2] at h; clear d
  obtain ⟨lotted, x, d, h⟩ := bind_ok.mp h
  have ex : x = t2 := reads d
  rw [ex] at h; clear d ex
  obtain ⟨_, x, d, h⟩ := bind_ok.mp h
  rw [(require_ok.mp d).2] at h; clear d
  -- the three accounts fixed in the request: reads only
  iterate 3
    obtain ⟨_, x, d, h⟩ := bind_ok.mp h
    rw [(acc_ok.mp d).2] at h; clear d
    obtain ⟨_, x, d, h⟩ := bind_ok.mp h
    rw [(key_ok.mp d).2] at h; clear d
  obtain ⟨way, x, al, h⟩ := bind_ok.mp h
  have alt := timeless_ok al
  obtain ⟨low, sp, w1, w2, w3, w4, w5, -⟩ := filled (a := 0) (b := 0) (c := 0) (d := 0) (e := 0) al (by omega)
  obtain ⟨we, wsp, wu⟩ := alloc_ok al (by decide) (by change 40 ≤ t2.stackSp.toNat; omega)
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have nb : Way.block.toNat = 40 := rfl
  have u3 := u12.trans wu
  have way40 : way.toNat + 40 = t2.stackSp.toNat := by omega
  have sp3 : x.stackSp.toNat = way.toNat := by rw [wsp]
  have sl3 : x.slot = s.slot := alt.1.trans sl2
  have tm3 : x.unixTimestamp = s.unixTimestamp := alt.2.trans tm2
  have keep {k : Nat} {y z : SvmState} {o v : UInt64} (us : Uses k s y) (sl : y.slot = s.slot) (tm : y.unixTimestamp = s.unixTimestamp)
      (lo' : o.toNat ≤ 32) (d : storeU64 way o v y = .ok () z) :
      Uses k s z ∧ z.slot = s.slot ∧ z.unixTimestamp = s.unixTimestamp := by
    have eo : (way + o).toNat = way.toNat + o.toNat := plus (by omega)
    have tz := timeless_ok d
    have ez := store64_ok.mp d
    refine ⟨?_, tz.1.trans sl, tz.2.trans tm⟩
    rw [ez]
    exact us.wrote (wrote64 y (by omega)) (by omega)
  -- five words of the record of accounts, each read and then stored
  have stored : ∀ (y : SvmState), Uses (368 + 232 + 40) s y → y.slot = s.slot → y.unixTimestamp = s.unixTimestamp →
      ∀ (o v : UInt64) (z : SvmState), o.toNat ≤ 32 → storeU64 way o v y = .ok () z →
        Uses (368 + 232 + 40) s z ∧ z.slot = s.slot ∧ z.unixTimestamp = s.unixTimestamp :=
    fun y a b c o v z l d => keep a b c l d
  have rd {y z : SvmState} {j v : UInt64} (d : acc arr j y = .ok v z) : z = y := (acc_ok.mp d).2
  obtain ⟨_, y, d, h⟩ := bind_ok.mp h
  rw [rd d] at h; clear d
  obtain ⟨_, x1, d, h⟩ := bind_ok.mp h
  obtain ⟨a1, b1, c1⟩ := stored _ u3 sl3 tm3 _ _ _ (by decide) d; clear d
  obtain ⟨_, x2, d, h⟩ := bind_ok.mp h
  obtain ⟨a2, b2, c2⟩ := stored _ a1 b1 c1 _ _ _ (by decide) d; clear d
  obtain ⟨_, y, d, h⟩ := bind_ok.mp h
  rw [rd d] at h; clear d
  obtain ⟨_, x3, d, h⟩ := bind_ok.mp h
  obtain ⟨a3, b3, c3⟩ := stored _ a2 b2 c2 _ _ _ (by decide) d; clear d
  obtain ⟨_, x4, d, h⟩ := bind_ok.mp h
  obtain ⟨a4, b4, c4⟩ := stored _ a3 b3 c3 _ _ _ (by decide) d; clear d
  obtain ⟨_, y, d, h⟩ := bind_ok.mp h
  rw [rd d] at h; clear d
  obtain ⟨_, x5, d, h⟩ := bind_ok.mp h
  obtain ⟨a5, b5, c5⟩ := stored _ a4 b4 c4 _ _ _ (by decide) d; clear d
  cases lotted
  · rw [ite_eq_right (by decide)] at h
    exact finish way x5 _ a5 (by decide) b5 c5 h
  · rw [ite_eq_left rfl] at h
    obtain ⟨_, y, d, h⟩ := bind_ok.mp h
    rw [rd d] at h; clear d
    obtain ⟨_, x6, d, h⟩ := bind_ok.mp h
    have q5 := a5.room; have q5' := a5.low
    have lu := reserved_ok d (by omega)
    have lt := timeless_ok d
    exact finish way x6 _ (a5.trans lu) (by decide) (lt.1.trans b5) (lt.2.trans c5) h

/-! ### The theorem is not empty

Its assumptions about the accounts can be met: all 21 accounts may be the one at the start of account memory. -/

theorem input_satisfiable : ∃ (s : SvmState) (arr : UInt64), Input s arr 21 ∧ 4096 ≤ s.stackSp.toNat := by
  let s : SvmState := { mem := fun a => if a.toNat % 8 = 4 then 4 else 0, stackSp := 0x2000 }
  have word (a : UInt64) (al : a.toNat % 8 = 0) (hi : a.toNat + 8 < 2 ^ 64) : s.readU64 a = ACC_MEM_LO := by
    have byte (k : UInt64) (l : k.toNat < 8) : s.mem (a + k) = if k.toNat = 4 then 4 else 0 := by
      have e : (a + k).toNat % 8 = k.toNat := by
        rw [plus (by omega)]; omega
      show (if (a + k).toNat % 8 = 4 then (4 : UInt8) else 0) = _
      rw [e]
    have b0 : s.mem a = 0 := by
      have := byte 0 (by decide)
      rwa [UInt64.add_zero] at this
    simp only [SvmState.readU64, SvmState.readU32, UInt64.add_assoc, UInt64.reduceAdd, b0, byte 1 (by decide), byte 2 (by decide),
      byte 3 (by decide), byte 4 (by decide), byte 5 (by decide), byte 6 (by decide), byte 7 (by decide)]
    decide
  have pointer (i : UInt64) (l : i.toNat < 21) : s.readU64 (0x3000 + 8 * i) = ACC_MEM_LO := by
    have m : (8 * i).toNat = 8 * i.toNat := by
      rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl]
      omega
    have c : (0x3000 : UInt64).toNat = 12288 := rfl
    have e : (0x3000 + 8 * i : UInt64).toNat = 12288 + 8 * i.toNat := by rw [plus (by omega), m, c]
    exact word _ (by omega) (by omega)
  refine ⟨s, 0x3000, ⟨by decide, by decide, fun i l => ?_, fun i j li lj => Or.inl ?_⟩, by decide⟩
  · rw [pointer i l]
    exact ⟨Nat.le_refl _, by decide⟩
  · rw [pointer i li, pointer j lj]

/-- And the price conditions are not automatic: a price published 61 s ago is not usable. -/
theorem usable_refuses_old {s : SvmState} {e f slot now : UInt64} (early : isLater (s.readU64 (e + Price.publishTime)) now = false)
    (old : 60 < now - s.readU64 (e + Price.publishTime)) : ¬ Usable s e f slot now := fun u => by
  have t := u.time
  rw [ite_eq_right (by rw [early]; decide)] at t
  exact absurd (UInt64.lt_of_lt_of_le old t) (UInt64.lt_irrefl _)

end PerpUpG0003.LpFreshness
