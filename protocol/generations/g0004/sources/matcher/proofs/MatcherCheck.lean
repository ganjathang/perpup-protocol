-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import LeanSVM.Verify.HistoryStays
import Percolator.Oracle.Records
import MatcherProps

/-!
# What `CheckMark` writes

`check_records` reads an accepted `CheckMark` as a whole: which accounts it takes, what it asks of them and the three words
that it writes. `check_vouched` carries this over every history of the program: a context with a checked mark got it from
an accepted `CheckMark` that found this mark in the market of the context. `adding_quote_vouched` puts both together with
a quote.
-/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.HandlerContract Percolator Percolator.Declared
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.Handler (getClockNow)

namespace PerpUpG0004.Matcher.Proofs
open Policy

/-! ### The row, the reads and the write -/

theorem check_row : ((3 : UInt8), CheckedDispatch.exactly 5
    (Handler.entryTimed (fun now => checkHandler now.unixTime) getClockNow PErr.aliasedAccounts)) ∈ rows := by
  rw [← show checkEntry = _ from funext fun _ => DslEvent.verifiedBody_eq _ _]
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

theorem check_safe (time : UInt64) : (checkHandler time).toUpdateN.Safe :=
  (checkHandler time).safe (tSpecs := fun _ => Context.accountOf contextSize { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => Context.set_fits _ _ (Nat.le_refl _))

theorem check_bounded (time : UInt64) : (checkHandler time).toUpdateN.Bounded := by
  refine (checkHandler time).bounded (show ∀ p ∈ (checkHandler 0).specs, p.2.WellFormed by decide) (fun x _ sat _ => ?_)
  have most (i : Fin 5) (spec : AccountSpec (Fin 5)) (size : UInt64) (listed : (i, spec) ∈ (checkHandler time).specs)
      (is : spec.minSize = size) (some_ : 0 < size) : ∀ (o : UInt64) (w : Nat), o.toNat + w ≤ size.toNat → Fits x i o w := by
    intro o w le
    have := UInt64.le_iff_toNat_le.mp ((sat _ listed).minSize (is ▸ some_))
    rw [is] at this
    show AccountRegion.fits _ _ _
    unfold AccountRegion.fits
    dsimp only at this ⊢
    omega
  have h0 := most 0 _ 232 (List.Mem.head _) rfl (by decide)
  have h1 := most 1 _ 904 (List.Mem.tail _ (List.Mem.head _)) rfl (by decide)
  have h2 := most 2 _ 456 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) rfl (by decide)
  have h3 := most 3 _ 464 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl (by decide)
  have h4 := most 4 _ 304 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) rfl
    (by decide)
  have size0 : UInt64.ofNat (x.acct 0).data.size = 232 := (sat _ (List.Mem.head _)).exactSize 232 rfl
  unfold checkHandler
  dsimp only
  repeat' first
    | exact trivial
    | exact h0 _ _ (by decide)
    | exact h1 _ _ (by decide)
    | exact h2 _ _ (by decide)
    | exact h3 _ _ (by decide)
    | exact h4 _ _ (by decide)
    | exact ⟨trivial, trivial⟩
    | exact ⟨trivial, h0 _ _ (by decide)⟩
    | exact ⟨trivial, h3 _ _ (by decide)⟩
    | exact ⟨h2 _ _ (by decide), h1 _ _ (by decide)⟩
    | exact Context.fits_q.marketId size0 (by decide)
    | exact Context.fits_q.halfSpread size0 (by decide)
    | exact Context.fits_q.lookSlot size0 (by decide)
    | exact Context.fits_q.high size0 (by decide)
    | exact Context.fits_q.low size0 (by decide)
    | exact Context.fits_q.priorHigh size0 (by decide)
    | exact Context.fits_q.priorLow size0 (by decide)
    | refine bind_bounded _ _ x ?_ (fun _ _ => ?_)

/-! ### What the program computes -/

/-- The conditions for a check, in the program's words. `Checked` says them in the words of the accounts. -/
def Good (c : Checking) (slot time : UInt64) : Prop :=
  (c.lastSlot = slot ∧ c.basePrice = c.mark ∧ c.mark ≠ 0) ∧ (c.kind = 2 ∨ c.look >>> 16 = slot) ∧
    (c.settled = 1 ∨ c.kind ≠ 2 ∧ WARM_SAMPLES ≤ c.run) ∧
    (time - c.baseTime ≤ (if c.kind = 2 then PYTH_MARK_MAX_AGE_SECONDS else MARK_MAX_AGE_SECONDS) ∨
      0 - (time - c.baseTime) ≤ 30)

instance (c : Checking) (slot time : UInt64) : Decidable (Good c slot time) := by unfold Good; infer_instance

theorem four_bits (p q r s : Prop) [Decidable p] [Decidable q] [Decidable r] [Decidable s] :
    (((if p then 1 else 0) &&& (if q then 1 else 0) &&& (if r then 1 else 0) &&& (if s then 1 else 0) : UInt64) != 0) =
      decide (p ∧ q ∧ r ∧ s) := by
  by_cases p <;> by_cases q <;> by_cases r <;> by_cases s <;> simp [*]

/-- What a Pyth price adds to the half-spread: what is missing from the least one. 0 for a pool price. -/
def gapOf (kind halfSpread : UInt64) : UInt64 :=
  if kind = 2 then
    if halfSpread ≤ PYTH_ADDING_HALF_SPREAD_BPS then PYTH_ADDING_HALF_SPREAD_BPS - halfSpread else 0
  else 0

theorem gap_small (kind halfSpread : UInt64) : (gapOf kind halfSpread).toNat ≤ 50 := by
  unfold gapOf
  repeat' split
  · next le =>
    have : (PYTH_ADDING_HALF_SPREAD_BPS : UInt64).toNat = 50 := by decide
    rw [UInt64.toNat_sub_of_le _ _ le]; omega
  all_goals decide

theorem check_computed (time : UInt64) (c : Checking) (slot : UInt64) (r : Recorded)
    (h : ((checkHandler time).compute c slot).eval = .ok r) :
    r = ⟨if Good c slot time then slot else 0, if Good c slot time then c.mark else 0, gapOf c.kind c.halfSpread,
      if c.kind = 2 then 0 else c.spot, if c.kind = 2 then 0 else c.look >>> 16, if c.kind = 2 then 0 else c.follower,
      if c.kind = 2 then 0 else (keep c.window c.lookSlot (c.look >>> 16) c.spot).high,
      if c.kind = 2 then 0 else (keep c.window c.lookSlot (c.look >>> 16) c.spot).low,
      if c.kind = 2 then 0 else (keep c.window c.lookSlot (c.look >>> 16) c.spot).priorHigh,
      if c.kind = 2 then 0 else (keep c.window c.lookSlot (c.look >>> 16) c.spot).priorLow⟩ := by
  unfold checkHandler at h
  dsimp only at h
  have h := (Scalar.eval_ok_pure.mp h).symm
  rw [h]
  have ok : ((Math.select64 (c.lastSlot == slot && c.basePrice == c.mark && c.mark != 0) 1 0 &&&
      Math.select64 (c.kind == 2) 1 (Math.select64 ((c.look >>> 16) == slot) 1 0) &&&
      Math.select64 (c.settled == 1) 1 (Math.select64 (c.kind == 2) 0 (Math.select64 (WARM_SAMPLES <= c.run) 1 0)) &&&
      Math.select64 (time - c.baseTime <=
        Math.select64 (c.kind == 2) PYTH_MARK_MAX_AGE_SECONDS MARK_MAX_AGE_SECONDS) 1
        (Math.select64 (0 - (time - c.baseTime) <= 30) 1 0)) != 0) = decide (Good c slot time) := by
    unfold Good
    rw [← four_bits]
    congr 1
    simp only [Math.select64_eq, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, and_assoc]
    congr 1
    · congr 1
      · congr 1
        by_cases a : c.kind = 2
        · simp [a]
        · by_cases b : c.look >>> 16 = slot <;> simp [a, b]
      · by_cases a : c.settled = 1
        · simp [a]
        by_cases b : c.kind = 2
        · simp [a, b]
        · by_cases e : WARM_SAMPLES ≤ c.run <;> simp [a, b, e]
    · generalize (if c.kind = 2 then PYTH_MARK_MAX_AGE_SECONDS else MARK_MAX_AGE_SECONDS) = most
      by_cases a : time - c.baseTime ≤ most
      · simp [a]
      · rw [ite_eq_right a]; simp only [a, false_or]
  rw [ok]
  simp only [Math.select64_eq, decide_eq_true_eq, beq_iff_eq, gapOf]

/-! ### In the words of the accounts -/

section
variable (d : Attempt PerpUpG0004.Matcher.entry 3 5)

def ctxOf : Context := Context.readBytes (d.c.acctOrEmpty (d.key 0)).data
/-- The market, the Adapter's state and the price account of the call. -/
def marketOf : Rec.Market := Rec.Market.readBytes (d.c.acctOrEmpty (d.key 2)).data
def adapterOf : Oracle.Rec.Adapter := Oracle.Rec.Adapter.readBytes (d.c.acctOrEmpty (d.key 3)).data
def priceWord (off : UInt64) : UInt64 := byteArrayReadU64 (d.c.acctOrEmpty (d.key 4)).data off.toNat
/-- The price account belongs to a Pyth price. -/
def isPyth : Prop := byteArrayRead (d.c.acctOrEmpty (d.key 4)).data Price.kind.toNat = 2
instance : Decidable (isPyth d) := by unfold isPyth; infer_instance

/-- **The accounts are the pool's**: the portfolio, the market number and the Adapter are those of the context, the market
is one of the portfolio's program and DEX, and the Adapter's state names this market and this price account. -/
structure Bound : Prop where
  portfolio : d.key 1 = (ctxOf d).portfolio
  program : (d.c.acctOrEmpty (d.key 2)).owner = (d.c.acctOrEmpty (d.key 1)).owner
  market : byteArrayReadU64 (d.c.acctOrEmpty (d.key 2)).data 0 &&& 0xFFFFFFFF = marketMarker
  dex : (marketOf d).dex = (Rec.Portfolio.readBytes (d.c.acctOrEmpty (d.key 1)).data).dex
  number : (marketOf d).marketId = (ctxOf d).marketId
  adapter : d.key 3 = (ctxOf d).adapter
  adapterMarket : d.key 2 = (adapterOf d).market
  price : d.key 4 = (adapterOf d).feedAccount
  priceOwner : (d.c.acctOrEmpty (d.key 4)).owner = (adapterOf d).feedOwner

/-- **The market's mark is one to add at**: it was taken in this slot, it is the Adapter's price, a pool's price account
was looked at in this slot, the price source is settled or warm, and the price is young or at most 30 seconds ahead. -/
structure Checked : Prop where
  slot : (marketOf d).lastOracleSlot = d.c.slot
  mark : (marketOf d).markPrice ≠ 0
  price : (adapterOf d).basePrice = (marketOf d).markPrice
  look : isPyth d ∨ priceWord d Price.look >>> 16 = d.c.slot
  settled : priceWord d Price.settled = 1 ∨ ¬ isPyth d ∧ WARM_SAMPLES ≤ priceWord d Price.run &&& 0xFFFFFFFF
  young : d.c.unixTimestamp - (adapterOf d).baseTime ≤
      (if isPyth d then PYTH_MARK_MAX_AGE_SECONDS else MARK_MAX_AGE_SECONDS) ∨
    0 - (d.c.unixTimestamp - (adapterOf d).baseTime) ≤ 30
end

theorem kind_two (b : UInt8) : b.toUInt64 = 2 ↔ b = 2 := by
  constructor
  · intro h
    have := congrArg UInt64.toNat h
    rw [UInt8.toNat_toUInt64] at this
    exact UInt8.toNat_inj.mp this
  · rintro rfl; rfl

/-- What the program read, from the accounts. -/
def seenBy (d : Attempt PerpUpG0004.Matcher.entry 3 5) : Checking :=
  ⟨(marketOf d).markPrice, (marketOf d).lastOracleSlot, (adapterOf d).basePrice, (adapterOf d).baseTime,
    (byteArrayRead (d.c.acctOrEmpty (d.key 4)).data Price.kind.toNat).toUInt64, priceWord d Price.run &&& 0xFFFFFFFF,
    priceWord d Price.mark, priceWord d Price.look, priceWord d Price.settled, (ctxOf d).halfSpread,
    priceWord d Price.spot, (ctxOf d).lookSlot, ⟨(ctxOf d).high, (ctxOf d).low, (ctxOf d).priorHigh, (ctxOf d).priorLow⟩⟩

/-- The window that a `CheckMark` leaves: the context's, moved on by the price account's last look. -/
def keptBy (d : Attempt PerpUpG0004.Matcher.entry 3 5) : Window :=
  keep ⟨(ctxOf d).high, (ctxOf d).low, (ctxOf d).priorHigh, (ctxOf d).priorLow⟩ (ctxOf d).lookSlot
    (priceWord d Price.look >>> 16) (priceWord d Price.spot)

theorem good_iff (d : Attempt PerpUpG0004.Matcher.entry 3 5) :
    Good (seenBy d) d.c.slot d.c.unixTimestamp ↔ Checked d := by
  have k : (seenBy d).kind = 2 ↔ isPyth d := kind_two _
  unfold Good
  simp only [ne_eq, k]
  exact ⟨fun ⟨⟨a, b, c⟩, e, f, g⟩ => ⟨a, c, b, e, f, g⟩, fun h => ⟨⟨h.slot, h.price, h.mark⟩, h.look, h.settled, h.young⟩⟩

/-- **What an accepted `CheckMark` writes.** Its accounts are the pool's (`Bound`). It writes the slot of the clock and the
mark of that market where the mark is `Checked`, and 0 and 0 where it is not, and in either case what a Pyth price adds to
the half-spread, the price and the slot of the price account's last look, its follower `M` and the window moved on by that
look (all 0 for a Pyth price); everything else in the context stays, so do all
other accounts, and it calls no program. -/
theorem check_records (d : Attempt PerpUpG0004.Matcher.entry 3 5) (ok : d.ok) :
    Bound d ∧ (∃ gap, gap = gapOf (seenBy d).kind (ctxOf d).halfSpread ∧ gap.toNat ≤ 50 ∧
      ((Checked d ∧ Context.readBytes (d.account 0 (R := ByteArray) id).new.data =
          { ctxOf d with
              checkSlot := d.c.slot, checkMark := (marketOf d).markPrice, checkGap := gap,
              lookPrice := if isPyth d then 0 else priceWord d Price.spot,
              lookSlot := if isPyth d then 0 else priceWord d Price.look >>> 16,
              follower := if isPyth d then 0 else priceWord d Price.mark,
              high := if isPyth d then 0 else (keptBy d).high, low := if isPyth d then 0 else (keptBy d).low,
              priorHigh := if isPyth d then 0 else (keptBy d).priorHigh,
              priorLow := if isPyth d then 0 else (keptBy d).priorLow }) ∨
        (¬ Checked d ∧ Context.readBytes (d.account 0 (R := ByteArray) id).new.data =
          { ctxOf d with
              checkSlot := 0, checkMark := 0, checkGap := gap,
              lookPrice := if isPyth d then 0 else priceWord d Price.spot,
              lookSlot := if isPyth d then 0 else priceWord d Price.look >>> 16,
              follower := if isPyth d then 0 else priceWord d Price.mark,
              high := if isPyth d then 0 else (keptBy d).high, low := if isPyth d then 0 else (keptBy d).low,
              priorHigh := if isPyth d then 0 else (keptBy d).priorHigh,
              priorLow := if isPyth d then 0 else (keptBy d).priorLow }))) ∧
      (d.account 0 (R := ByteArray) id).OnlyDataChanges ∧ d.OnlyChanges [d.key 0] ∧ d.calls = [] := by
  obtain ⟨count, ran⟩ := ran_timed d _ table check_row ok (by decide) unique
  obtain ⟨_, _, specs, v, new, read, computed⟩ :=
    met_of_ran d (fun _ => checkHandler d.c.unixTimestamp) (check_safe _) (check_bounded _) count ran (by decide)
  obtain ⟨_, v', new', _, -, read', computed', -, silent, wrote⟩ :=
    Handler.ran_quiet (fun _ => checkHandler d.c.unixTimestamp) (check_safe _) (check_bounded _) (fun _ _ _ _ => rfl)
      d.fits ran (by decide)
  obtain rfl : v' = v := Except.ok.inj (read'.symm.trans read)
  obtain rfl : new' = new := Except.ok.inj (computed'.symm.trans computed)
  have record : (d.c.acctOrEmpty (d.key 0)).lamports ≠ 0 ∧ (d.c.acctOrEmpty (d.key 0)).data.size = 232 := by
    have sat := specs _ (List.Mem.head _)
    have held := (d.sat_record 0 (Context.accountOf contextSize { writable := true }) rfl rfl rfl rfl
      (UInt64.le_refl _)).mp sat
    exact ⟨held.2.2.1, held.2.2.2.2.1⟩
  have listed : (d.key 0, ((checkHandler d.c.unixTimestamp).fields 0 v' d.c.slot new').words) ∈
      List.ofFn fun i : Fin 1 => (d.key ((checkHandler d.c.unixTimestamp).targets i),
        ((checkHandler d.c.unixTimestamp).fields i v' d.c.slot new').words) := List.mem_ofFn.mpr ⟨0, rfl⟩
  have data := d.newData ok wrote listed List.not_mem_nil record.1 (R := ByteArray) id
  have only := d.onlyData ok wrote listed List.not_mem_nil record.1 (R := ByteArray) id
  have others : d.OnlyChanges [d.key 0] := by
    refine d.onlyChanges wrote (fun p member => ?_) (fun _ m => nomatch m)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact List.mem_singleton.mpr rfl
  have bytes : (d.account 0 (R := ByteArray) id).new.data = applyWordsBytes (d.c.acctOrEmpty (d.key 0)).data
      (Context.set [.checkSlot new'.slot, .checkMark new'.mark, .checkGap new'.gap, .lookPrice new'.lookPrice,
        .lookSlot new'.lookSlot, .follower new'.follower, .high new'.high, .low new'.low, .priorHigh new'.priorHigh,
        .priorLow new'.priorLow]).words :=
    (congrArg ChainAcct.data data).trans (afterWrites_data _ _)
  have fields := Context.readBytes_set (d.c.acctOrEmpty (d.key 0)).data
    [.checkSlot new'.slot, .checkMark new'.mark, .checkGap new'.gap, .lookPrice new'.lookPrice,
      .lookSlot new'.lookSlot, .follower new'.follower, .high new'.high, .low new'.low,
      .priorHigh new'.priorHigh, .priorLow new'.priorLow] (Nat.le_of_eq record.2.symm)
  rw [← bytes] at fields
  simp only [List.foldl_cons, List.foldl_nil, Context.Put.apply] at fields
  unfold checkHandler at read
  dsimp only at read
  query_ok [Query.arg, Context.q.lookSlot, Context.q.high, Context.q.low, Context.q.priorHigh, Context.q.priorLow] at read
  obtain ⟨_, portfolio, program, marker, dex, n, named, number, adapter, adapterMarket, price, owner, half, halved, seen⟩ := read
  obtain rfl := Except.ok.inj named
  obtain rfl := Except.ok.inj halved
  have seen : v' = seenBy d := seen.symm
  subst seen
  have is := check_computed _ _ _ _ computed
  have gapIs : new'.gap = gapOf (seenBy d).kind (ctxOf d).halfSpread := by rw [is]; rfl
  refine ⟨⟨portfolio, program, marker, dex, number, adapter, adapterMarket, price, owner⟩,
    ⟨new'.gap, gapIs, gapIs ▸ gap_small _ _, ?_⟩, only, others, silent⟩
  · rw [fields]
    by_cases good : Checked d
    · refine .inl ⟨good, ?_⟩
      have yes := (good_iff d).mpr good
      have pyth : (seenBy d).kind = 2 ↔ isPyth d := kind_two _
      rw [is, ite_eq_left yes, ite_eq_left yes]
      simp only [pyth]
      try rfl
    · refine .inr ⟨good, ?_⟩
      have no := mt (good_iff d).mp good
      have pyth : (seenBy d).kind = 2 ↔ isPyth d := kind_two _
      rw [is, ite_eq_right no, ite_eq_right no]
      simp only [pyth]
      try rfl

/-! ### The window -/

theorem keep_high (w : Window) (was slot price : UInt64) : (recorded price).toNat ≤ (keep w was slot price).high.toNat := by
  unfold keep higher
  simp only [Math.select64_eq, decide_eq_true_eq]
  split
  · split
    · exact Nat.le_refl _
    · next h => have := mt UInt64.le_iff_toNat_le.mpr h; omega
  · exact Nat.le_refl _

theorem keep_low (w : Window) (was slot price : UInt64) (some_ : recorded price ≠ 0) :
    (keep w was slot price).low ≠ 0 ∧ (keep w was slot price).low.toNat ≤ (recorded price).toNat := by
  have zero : (0 : UInt64).toNat = 0 := by decide
  unfold keep lower
  generalize recorded price = p at some_ ⊢
  simp only [Math.select64_eq, decide_eq_true_eq, beq_iff_eq]
  split
  · by_cases z : w.low = 0
    · simp [z, some_]
    by_cases l : w.low ≤ p
    · simp [z, l, UInt64.le_iff_toNat_le.mp l]
    · simp [z, some_, l]
  · exact ⟨some_, Nat.le_refl _⟩

/-- **A look counts in its own bucket and the next one**: after a `keep` of it, the highest that counts is at least its
price and the lowest at most. -/
theorem kept_counts (w : Window) (was slot price now : UInt64) (look : slot ≠ 0)
    (near : now >>> WINDOW_SHIFT = slot >>> WINDOW_SHIFT ∨ now >>> WINDOW_SHIFT = (slot >>> WINDOW_SHIFT) + 1)
    (some_ : recorded price ≠ 0) :
    (recorded price).toNat ≤ (counted (keep w was slot price) slot now).1.toNat ∧
      (counted (keep w was slot price) slot now).2 ≠ 0 ∧
      (counted (keep w was slot price) slot now).2.toNat ≤ (recorded price).toNat := by
  have high := keep_high w was slot price
  obtain ⟨some', low⟩ := keep_low w was slot price some_
  generalize keep w was slot price = k at high some' low
  have zero : (0 : UInt64).toNat = 0 := by decide
  unfold counted
  by_cases here : slot >>> WINDOW_SHIFT = now >>> WINDOW_SHIFT
  · have cond : (slot != 0 && slot >>> WINDOW_SHIFT == now >>> WINDOW_SHIFT) = true := by simp [look, here]
    simp only [Math.select64_eq, cond, ite_true]
    unfold higher lower
    simp only [Math.select64_eq, decide_eq_true_eq, beq_iff_eq, UInt64.le_iff_toNat_le]
    refine ⟨?_, ?_⟩
    · split <;> omega
    · rw [ite_eq_right some']
      split
      · exact ⟨some', low⟩
      · next none =>
        split
        · exact ⟨some', low⟩
        · exact ⟨none, by omega⟩
  · have next : (slot >>> WINDOW_SHIFT) + 1 = now >>> WINDOW_SHIFT := by
      rcases near with h | h
      · exact absurd h.symm here
      · exact h.symm
    have cond : (slot != 0 && slot >>> WINDOW_SHIFT == now >>> WINDOW_SHIFT) = false := by simp [here]
    have cond' : (slot != 0 && (slot >>> WINDOW_SHIFT) + 1 == now >>> WINDOW_SHIFT) = true := by simp [look, next]
    simp only [Math.select64_eq, cond, cond', Bool.false_eq_true, ite_false, ite_true]
    exact ⟨high, some', low⟩

/-- **A silent window counts for nothing**: in a bucket that is neither that of the last recorded look nor the next one, or
without a recorded look. -/
theorem silent_window (w : Window) (was now : UInt64)
    (far : was = 0 ∨ now >>> WINDOW_SHIFT ≠ was >>> WINDOW_SHIFT ∧ now >>> WINDOW_SHIFT ≠ (was >>> WINDOW_SHIFT) + 1) :
    counted w was now = (0, 0) := by
  have one : (was != 0 && was >>> WINDOW_SHIFT == now >>> WINDOW_SHIFT) = false := by
    rcases far with h | h
    · simp [h]
    · simp [Ne.symm h.1]
  have two : (was != 0 && (was >>> WINDOW_SHIFT) + 1 == now >>> WINDOW_SHIFT) = false := by
    rcases far with h | h
    · simp [h]
    · simp [Ne.symm h.2]
  unfold counted
  simp only [Math.select64_eq, one, two, Bool.false_eq_true, ite_false]

/-! ### The window over successive checks -/

/-- A look as a check records it: its slot and its price. -/
abbrev Look := UInt64 × UInt64

/-- The window and the last look's slot that a new context holds after checks that found these looks, one after the other. -/
def after (looks : List Look) : Window × UInt64 :=
  looks.foldl (fun s l => (keep s.1 s.2 l.1 l.2, l.1)) (⟨0, 0, 0, 0⟩, 0)

/-- The bucket of 32 slots that a slot lies in. -/
def bucketOf (slot : UInt64) : Nat := slot.toNat / 32

/-- The recorded prices of the looks whose bucket is one of `near`. -/
def priced (looks : List Look) (near : Nat → Bool) : List UInt64 :=
  (looks.filter fun l => near (bucketOf l.1)).map fun l => recorded l.2

/-- The highest of recorded prices, and the lowest of those that are one; 0 for none. -/
def highest (prices : List UInt64) : UInt64 := prices.foldl higher 0
def lowest (prices : List UInt64) : UInt64 := prices.foldl lower 0

theorem higher_val (a b : UInt64) : (higher a b).toNat = max a.toNat b.toNat := by
  unfold higher
  simp only [Math.select64_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le]
  split <;> omega

theorem lower_val (a b : UInt64) :
    (lower a b).toNat = if a.toNat = 0 then b.toNat else if b.toNat = 0 then a.toNat else min a.toNat b.toNat := by
  have zero (x : UInt64) : x = 0 ↔ x.toNat = 0 := ⟨fun h => by rw [h]; rfl, fun h => UInt64.toNat_inj.mp (by rw [h]; rfl)⟩
  unfold lower
  simp only [Math.select64_eq, decide_eq_true_eq, beq_iff_eq, UInt64.le_iff_toNat_le, zero]
  split
  · rfl
  split
  · rfl
  split <;> omega

theorem higher_swap (a b c : UInt64) : higher (higher a b) c = higher (higher a c) b :=
  UInt64.toNat_inj.mp (by simp only [higher_val]; omega)

theorem higher_assoc (a b c : UInt64) : higher (higher a b) c = higher a (higher b c) :=
  UInt64.toNat_inj.mp (by simp only [higher_val]; omega)

theorem lower_swap (a b c : UInt64) : lower (lower a b) c = lower (lower a c) b := by
  refine UInt64.toNat_inj.mp ?_
  simp only [lower_val]
  repeat' split
  all_goals omega

theorem lower_assoc (a b c : UInt64) : lower (lower a b) c = lower a (lower b c) := by
  refine UInt64.toNat_inj.mp ?_
  simp only [lower_val]
  repeat' split
  all_goals omega

/-- **`highest` is the highest**: no price is above it, and it is one of them or none. -/
theorem highest_spec (prices : List UInt64) :
    (∀ x ∈ prices, x.toNat ≤ (highest prices).toNat) ∧ (highest prices = 0 ∨ highest prices ∈ prices) := by
  have go (l : List UInt64) : ∀ a : UInt64, a.toNat ≤ (l.foldl higher a).toNat ∧
      (∀ x ∈ l, x.toNat ≤ (l.foldl higher a).toNat) ∧ (l.foldl higher a = a ∨ l.foldl higher a ∈ l) := by
    induction l with
    | nil => intro a; exact ⟨Nat.le_refl _, fun _ h => (nomatch h), .inl rfl⟩
    | cons y l ih =>
      intro a
      obtain ⟨low, all, from_⟩ := ih (higher a y)
      have both := higher_val a y
      simp only [List.foldl_cons]
      refine ⟨by omega, fun x m => ?_, ?_⟩
      · rcases List.mem_cons.mp m with rfl | m
        · omega
        · exact all x m
      · rcases from_ with h | h
        · by_cases c : a ≤ y
          · have : higher a y = y := by
              unfold higher; rw [Math.select64_eq]; simp only [decide_eq_true_eq]; rw [ite_eq_left c]
            exact .inr (by rw [h, this]; exact List.mem_cons_self ..)
          · have : higher a y = a := by
              unfold higher; rw [Math.select64_eq]; simp only [decide_eq_true_eq]; rw [ite_eq_right c]
            exact .inl (by rw [h, this])
        · exact .inr (List.mem_cons_of_mem _ h)
  exact ⟨(go prices 0).2.1, (go prices 0).2.2⟩

/-- **`lowest` is the lowest**: with a price among them it is one and no price lies under it, and it is one of them or
none. -/
theorem lowest_spec (prices : List UInt64) :
    (∀ x ∈ prices, x ≠ 0 → lowest prices ≠ 0 ∧ (lowest prices).toNat ≤ x.toNat) ∧
      (lowest prices = 0 ∨ lowest prices ∈ prices) := by
  have zero (x : UInt64) : x = 0 ↔ x.toNat = 0 := ⟨fun h => by rw [h]; rfl, fun h => UInt64.toNat_inj.mp (by rw [h]; rfl)⟩
  have keeps (l : List UInt64) : ∀ a : UInt64, a ≠ 0 → l.foldl lower a ≠ 0 ∧ (l.foldl lower a).toNat ≤ a.toNat := by
    induction l with
    | nil => intro a h; exact ⟨h, Nat.le_refl _⟩
    | cons y l ih =>
      intro a h
      have a0 := mt (zero a).mpr h
      have step : lower a y ≠ 0 ∧ (lower a y).toNat ≤ a.toNat := by
        rw [ne_eq, zero, lower_val]
        repeat' split
        all_goals omega
      obtain ⟨n, le⟩ := ih _ step.1
      exact ⟨n, Nat.le_trans le step.2⟩
  have go (l : List UInt64) : ∀ a : UInt64,
      (∀ x ∈ l, x ≠ 0 → l.foldl lower a ≠ 0 ∧ (l.foldl lower a).toNat ≤ x.toNat) ∧
      (l.foldl lower a = a ∨ l.foldl lower a ∈ l) := by
    induction l with
    | nil => intro a; exact ⟨fun _ h => (nomatch h), .inl rfl⟩
    | cons y l ih =>
      intro a
      obtain ⟨all, from_⟩ := ih (lower a y)
      simp only [List.foldl_cons]
      refine ⟨fun x m n => ?_, ?_⟩
      · rcases List.mem_cons.mp m with rfl | m
        · have x0 := mt (zero x).mpr n
          have step : lower a x ≠ 0 ∧ (lower a x).toNat ≤ x.toNat := by
            rw [ne_eq, zero, lower_val]
            repeat' split
            all_goals omega
          obtain ⟨n', le⟩ := keeps l _ step.1
          exact ⟨n', Nat.le_trans le step.2⟩
        · exact all x m n
      · rcases from_ with h | h
        · have either : lower a y = a ∨ lower a y = y := by
            unfold lower
            simp only [Math.select64_eq]
            repeat' split
            all_goals first | exact .inl rfl | exact .inr rfl
          rcases either with e | e
          · exact .inl (by rw [h, e])
          · exact .inr (by rw [h, e]; exact List.mem_cons_self ..)
        · exact .inr (List.mem_cons_of_mem _ h)
  exact ⟨(go prices 0).1, (go prices 0).2⟩

theorem priced_snoc (looks : List Look) (l : Look) (near : Nat → Bool) :
    priced (looks ++ [l]) near = priced looks near ++ if near (bucketOf l.1) then [recorded l.2] else [] := by
  unfold priced
  rw [List.filter_append, List.map_append]
  by_cases h : near (bucketOf l.1) <;> simp [h]

theorem priced_congr (looks : List Look) (near other : Nat → Bool)
    (same : ∀ l ∈ looks, near (bucketOf l.1) = other (bucketOf l.1)) : priced looks near = priced looks other := by
  unfold priced
  rw [List.filter_congr same]

theorem priced_none (looks : List Look) (near : Nat → Bool) (none_ : ∀ l ∈ looks, near (bucketOf l.1) = false) :
    priced looks near = [] := by
  unfold priced
  rw [List.filter_eq_nil_iff.mpr fun l m => by simp [none_ l m]]
  rfl

/-- The extremes over two sets of buckets that share none are those of the two taken together. -/
theorem extreme_union (op : UInt64 → UInt64 → UInt64) (swap : ∀ a b c, op (op a b) c = op (op a c) b)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (zero : op 0 0 = 0) (looks : List Look) (one two : Nat → Bool)
    (apart : ∀ b, one b = true → two b = false) :
    (priced looks fun b => one b || two b).foldl op 0 =
      op ((priced looks one).foldl op 0) ((priced looks two).foldl op 0) := by
  have go (ls : List Look) : ∀ a b : UInt64, (priced ls fun b => one b || two b).foldl op (op a b) =
      op ((priced ls one).foldl op a) ((priced ls two).foldl op b) := by
    induction ls with
    | nil => intro a b; rfl
    | cons l ls ih =>
      intro a b
      unfold priced at ih ⊢
      by_cases first : one (bucketOf l.1) = true
      · have second := apart _ first
        simp only [List.filter_cons, first, second, Bool.or_false, ite_true, Bool.false_eq_true, ite_false,
          List.map_cons, List.foldl_cons]
        rw [swap]
        exact ih (op a (recorded l.2)) b
      · rw [Bool.not_eq_true] at first
        by_cases second : two (bucketOf l.1) = true
        · simp only [List.filter_cons, first, second, Bool.or_true, ite_true, Bool.false_eq_true, ite_false,
            List.map_cons, List.foldl_cons]
          rw [assoc]
          exact ih a (op b (recorded l.2))
        · rw [Bool.not_eq_true] at second
          simp only [List.filter_cons, first, second, Bool.or_false, Bool.false_eq_true, ite_false]
          exact ih a b
  have := go looks 0 0
  rwa [zero] at this

theorem bucket_val (slot : UInt64) : (slot >>> WINDOW_SHIFT).toNat = bucketOf slot := by
  have five : (WINDOW_SHIFT : UInt64).toNat % 64 = 5 := by decide
  rw [UInt64.toNat_shiftRight, five, Nat.shiftRight_eq_div_pow]
  rfl

theorem bucket_same (a b : UInt64) : (a >>> WINDOW_SHIFT == b >>> WINDOW_SHIFT) = decide (bucketOf a = bucketOf b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, bucket_val, bucket_val]

theorem bucket_next (a b : UInt64) :
    ((a >>> WINDOW_SHIFT) + 1 == b >>> WINDOW_SHIFT) = decide (bucketOf a + 1 = bucketOf b) := by
  have most : bucketOf a < 2 ^ 59 := by
    have := a.toNat_lt
    unfold bucketOf
    omega
  have one : (1 : UInt64).toNat = 1 := by decide
  have sum : ((a >>> WINDOW_SHIFT) + 1).toNat = bucketOf a + 1 := by
    rw [UInt64.toNat_add, bucket_val, one, Nat.mod_eq_of_lt (by omega)]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, sum, bucket_val]

/-- What a window holds after the looks `seen`, the last of them of the slot `s.2`. -/
structure Holding (seen : List Look) (s : Window × UInt64) : Prop where
  earlier : ∀ l ∈ seen, l.1.toNat ≤ s.2.toNat
  fresh : s.2 = 0 → seen = []
  last : s.2 = 0 ∨ ∃ l ∈ seen, l.1 = s.2
  high : s.1.high = highest (priced seen fun b => decide (b = bucketOf s.2))
  low : s.1.low = lowest (priced seen fun b => decide (b = bucketOf s.2))
  priorHigh : s.1.priorHigh = highest (priced seen fun b => decide (b + 1 = bucketOf s.2))
  priorLow : s.1.priorLow = lowest (priced seen fun b => decide (b + 1 = bucketOf s.2))

theorem holding_step (seen : List Look) (s : Window × UInt64) (h : Holding seen s) (l : Look) (named : l.1 ≠ 0)
    (later : s.2.toNat ≤ l.1.toNat) : Holding (seen ++ [l]) (keep s.1 s.2 l.1 l.2, l.1) := by
  have zeroHigh (p : UInt64) : higher 0 p = p :=
    UInt64.toNat_inj.mp (by rw [higher_val]; exact Nat.zero_max _)
  have zeroLow (p : UInt64) : lower 0 p = p := by
    refine UInt64.toNat_inj.mp ?_
    rw [lower_val]
    exact ite_eq_left rfl
  have order : bucketOf s.2 ≤ bucketOf l.1 := Nat.div_le_div_right later
  have under : ∀ x ∈ seen, bucketOf x.1 ≤ bucketOf s.2 := fun x m => Nat.div_le_div_right (h.earlier x m)
  have earlier : ∀ x ∈ seen ++ [l], x.1.toNat ≤ l.1.toNat := fun x m => by
    rcases List.mem_append.mp m with m | m
    · exact Nat.le_trans (h.earlier x m) later
    · rw [List.mem_singleton.mp m]; exact Nat.le_refl _
  have fresh : l.1 = 0 → seen ++ [l] = [] := fun z => absurd z named
  have last : l.1 = 0 ∨ ∃ x ∈ seen ++ [l], x.1 = l.1 :=
    .inr ⟨l, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
  have self : decide (bucketOf l.1 = bucketOf l.1) = true := decide_eq_true rfl
  have never : decide (bucketOf l.1 + 1 = bucketOf l.1) = false := decide_eq_false (by omega)
  have keeps : keep s.1 s.2 l.1 l.2 =
      if s.2 ≠ 0 ∧ bucketOf s.2 = bucketOf l.1 then
        ⟨higher s.1.high (recorded l.2), lower s.1.low (recorded l.2), s.1.priorHigh, s.1.priorLow⟩
      else if s.2 ≠ 0 ∧ bucketOf s.2 + 1 = bucketOf l.1 then ⟨recorded l.2, recorded l.2, s.1.high, s.1.low⟩
      else ⟨recorded l.2, recorded l.2, 0, 0⟩ := by
    unfold keep
    simp only [Math.select64_eq, bucket_same, bucket_next, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    by_cases same : s.2 ≠ 0 ∧ bucketOf s.2 = bucketOf l.1
    · simp only [ite_eq_left same]
    · simp only [ite_eq_right same]
      by_cases next : s.2 ≠ 0 ∧ bucketOf s.2 + 1 = bucketOf l.1
      · simp only [ite_eq_left next]
      · simp only [ite_eq_right next]
  rw [keeps]
  by_cases same : s.2 ≠ 0 ∧ bucketOf s.2 = bucketOf l.1
  · rw [ite_eq_left same]
    obtain ⟨_, eq⟩ := same
    have here : priced (seen ++ [l]) (fun b => decide (b = bucketOf l.1))
        = priced seen (fun b => decide (b = bucketOf s.2)) ++ [recorded l.2] := by
      rw [priced_snoc, ite_eq_left self, eq]
    have before : priced (seen ++ [l]) (fun b => decide (b + 1 = bucketOf l.1))
        = priced seen (fun b => decide (b + 1 = bucketOf s.2)) := by
      rw [priced_snoc, ite_eq_right (by rw [never]; decide), List.append_nil, eq]
    refine ⟨earlier, fresh, last, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · rw [here, h.high]; unfold highest; rw [List.foldl_append]; rfl
    · rw [here, h.low]; unfold lowest; rw [List.foldl_append]; rfl
    · rw [before, h.priorHigh]
    · rw [before, h.priorLow]
  rw [ite_eq_right same]
  -- no earlier look is of the bucket of this one
  have new : bucketOf s.2 ≠ bucketOf l.1 → ∀ x ∈ seen, decide (bucketOf x.1 = bucketOf l.1) = false :=
    fun other x m => decide_eq_false (by have := under x m; omega)
  have alone : (s.2 ≠ 0 → bucketOf s.2 ≠ bucketOf l.1) →
      priced (seen ++ [l]) (fun b => decide (b = bucketOf l.1)) = [recorded l.2] := fun other => by
    have none_ : priced seen (fun b => decide (b = bucketOf l.1)) = [] := by
      by_cases z : s.2 = 0
      · rw [h.fresh z]; rfl
      · exact priced_none _ _ (new (other z))
    rw [priced_snoc, ite_eq_left self, none_]
    rfl
  have old : priced (seen ++ [l]) (fun b => decide (b + 1 = bucketOf l.1))
      = priced seen (fun b => decide (b + 1 = bucketOf l.1)) := by
    rw [priced_snoc, ite_eq_right (by rw [never]; decide), List.append_nil]
  by_cases next : s.2 ≠ 0 ∧ bucketOf s.2 + 1 = bucketOf l.1
  · rw [ite_eq_left next]
    have one := alone fun _ => by omega
    have two : priced seen (fun b => decide (b + 1 = bucketOf l.1)) = priced seen (fun b => decide (b = bucketOf s.2)) :=
      priced_congr _ _ _ fun x _ => by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; omega
    refine ⟨earlier, fresh, last, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · rw [one]; exact (zeroHigh _).symm
    · rw [one]; exact (zeroLow _).symm
    · rw [old, two, h.high]
    · rw [old, two, h.low]
  · rw [ite_eq_right next]
    have one := alone fun z e => same ⟨z, e⟩
    have two : priced seen (fun b => decide (b + 1 = bucketOf l.1)) = [] := by
      by_cases z : s.2 = 0
      · rw [h.fresh z]; rfl
      refine priced_none _ _ fun x m => decide_eq_false ?_
      have := under x m
      have : bucketOf s.2 ≠ bucketOf l.1 := fun e => same ⟨z, e⟩
      have : bucketOf s.2 + 1 ≠ bucketOf l.1 := fun e => next ⟨z, e⟩
      omega
    refine ⟨earlier, fresh, last, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · rw [one]; exact (zeroHigh _).symm
    · rw [one]; exact (zeroLow _).symm
    · rw [old, two]; rfl
    · rw [old, two]; rfl

/-- **After any successive checks** the window holds the highest and lowest recorded price of the looks of the last one's
bucket and of the bucket before it. The looks have a slot and come in its order. -/
theorem holding_after (looks : List Look) (named : ∀ l ∈ looks, l.1 ≠ 0)
    (order : looks.Pairwise fun a b => a.1.toNat ≤ b.1.toNat) : Holding looks (after looks) := by
  have go (rest : List Look) : ∀ (seen : List Look) (s : Window × UInt64), Holding seen s → (∀ l ∈ rest, l.1 ≠ 0) →
      (rest.Pairwise fun a b => a.1.toNat ≤ b.1.toNat) → (∀ l ∈ rest, s.2.toNat ≤ l.1.toNat) →
      Holding (seen ++ rest) (rest.foldl (fun s l => (keep s.1 s.2 l.1 l.2, l.1)) s) := by
    induction rest with
    | nil => intro seen s h _ _ _; rw [List.append_nil]; exact h
    | cons l rest ih =>
      intro seen s h named order later
      have step := holding_step seen s h l (named l (List.mem_cons_self ..)) (later l (List.mem_cons_self ..))
      obtain ⟨first, order⟩ := List.pairwise_cons.mp order
      have := ih (seen ++ [l]) _ step (fun x m => named x (List.mem_cons_of_mem _ m)) order first
      rwa [List.append_assoc] at this
  have start : Holding [] (⟨0, 0, 0, 0⟩, 0) :=
    ⟨fun _ m => (nomatch m), fun _ => rfl, .inl rfl, rfl, rfl, rfl, rfl⟩
  exact go looks [] _ start named order fun _ _ => Nat.zero_le _

/-- What counts of a window that holds the looks: their highest and lowest recorded price in the present bucket and the one
before it. -/
theorem counted_held (looks : List Look) (s : Window × UInt64) (h : Holding looks s) (now : UInt64)
    (past : ∀ l ∈ looks, l.1.toNat ≤ now.toNat) :
    counted s.1 s.2 now =
      (highest (priced looks fun b => decide (b = bucketOf now) || decide (b + 1 = bucketOf now)),
        lowest (priced looks fun b => decide (b = bucketOf now) || decide (b + 1 = bucketOf now))) := by
  unfold counted
  simp only [Math.select64_eq, bucket_same, bucket_next, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  by_cases z : s.2 = 0
  · have empty := h.fresh z
    have w1 : s.1.high = 0 := by rw [h.high, empty]; rfl
    have w2 : s.1.low = 0 := by rw [h.low, empty]; rfl
    rw [empty]
    simp only [z, ne_eq, not_true_eq_false, false_and, ite_false]
    rfl
  have under : ∀ x ∈ looks, bucketOf x.1 ≤ bucketOf s.2 := fun x m => Nat.div_le_div_right (h.earlier x m)
  have at_ : bucketOf s.2 ≤ bucketOf now := by
    obtain ⟨x, m, e⟩ := h.last.resolve_left z
    exact e ▸ Nat.div_le_div_right (past x m)
  by_cases here : bucketOf s.2 = bucketOf now
  · simp only [ne_eq, z, not_false_eq_true, true_and, ← here]
    have apart : ∀ b, decide (b = bucketOf s.2) = true → decide (b + 1 = bucketOf s.2) = false := fun b e => by
      rw [decide_eq_true_eq] at e
      exact decide_eq_false (by omega)
    have zeros : higher 0 0 = 0 ∧ lower 0 0 = 0 := by decide
    refine Prod.ext ?_ ?_ <;> dsimp only
    · rw [h.high, h.priorHigh]
      exact (extreme_union higher higher_swap higher_assoc zeros.1 looks _ _ apart).symm
    · rw [h.low, h.priorLow]
      exact (extreme_union lower lower_swap lower_assoc zeros.2 looks _ _ apart).symm
  by_cases next : bucketOf s.2 + 1 = bucketOf now
  · simp only [ne_eq, z, not_false_eq_true, true_and, ite_eq_right here, ite_eq_left next]
    have one : priced looks (fun b => decide (b = bucketOf now) || decide (b + 1 = bucketOf now))
        = priced looks (fun b => decide (b = bucketOf s.2)) := priced_congr _ _ _ fun x m => by
      have := under x m
      rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
      omega
    rw [one, h.high, h.low]
  · simp only [ne_eq, z, not_false_eq_true, true_and, ite_eq_right here, ite_eq_right next]
    have gone : priced looks (fun b => decide (b = bucketOf now) || decide (b + 1 = bucketOf now)) = [] :=
      priced_none _ _ fun x m => by
        have := under x m
        rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        omega
    rw [gone]
    rfl

/-- **What counts after any successive checks** are exactly the highest and lowest recorded price of the looks of the
present bucket and of the one before it: every older one is gone. -/
theorem counted_after (looks : List Look) (named : ∀ l ∈ looks, l.1 ≠ 0)
    (order : looks.Pairwise fun a b => a.1.toNat ≤ b.1.toNat) (now : UInt64)
    (past : ∀ l ∈ looks, l.1.toNat ≤ now.toNat) :
    counted (after looks).1 (after looks).2 now =
      (highest (priced looks fun b => decide (b = bucketOf now) || decide (b + 1 = bucketOf now)),
        lowest (priced looks fun b => decide (b = bucketOf now) || decide (b + 1 = bucketOf now))) :=
  counted_held looks _ (holding_after looks named order) now past

/-! ### Over a history -/

/-- The check in `context` comes from a `CheckMark` of this history: it was accepted for this context, its accounts were
the pool's, it found the mark `Checked` in the slot that the context names, and `c` is a later chain of the same history. -/
def Vouched (dep : Deployment) (c : Chain) (k : Pubkey) (context : Context) : Prop :=
  ∃ d : Attempt PerpUpG0004.Matcher.entry 3 5, d.ok ∧ Reached PerpUpG0004.Matcher.entry dep d.c ∧ d.pid = dep.progId ∧
    d.key 0 = k ∧ Bound d ∧ Checked d ∧ context.checkSlot = d.c.slot ∧ context.checkMark = (marketOf d).markPrice ∧
    context.portfolio = (ctxOf d).portfolio ∧ context.marketId = (ctxOf d).marketId ∧
    context.adapter = (ctxOf d).adapter ∧ ∃ between, HistoryPath (EntryStep dep) d.committed between c

theorem path_then {dep : Deployment} {a b c : Chain} {es fs : List TxEntry} (first : HistoryPath (EntryStep dep) a es b)
    (path : HistoryPath (EntryStep dep) b fs c) : HistoryPath (EntryStep dep) a (es ++ fs) c := by
  induction first with
  | nil => exact path
  | entry step _ ih => exact .entry step (ih path)
  | reap _ ih => exact .reap (ih path)
  | time slot accts _ ih => exact .time slot accts (ih path)

theorem Vouched.later {dep : Deployment} {c c' : Chain} {k : Pubkey} {x : Context} (h : Vouched dep c k x)
    {es : List TxEntry} (path : HistoryPath (EntryStep dep) c es c') : Vouched dep c' k x := by
  obtain ⟨d, ok, reached, ours, key, bound, good, slot, mark, p, m, a, between, before⟩ := h
  exact ⟨d, ok, reached, ours, key, bound, good, slot, mark, p, m, a, _, path_then before path⟩

/-- What holds of a context at any time: no mark is checked, or a `CheckMark` vouches for it. -/
def Holds (dep : Deployment) (c : Chain) (k : Pubkey) (data : ByteArray) : Prop :=
  (Context.readBytes data).checkMark = 0 ∨ Vouched dep c k (Context.readBytes data)

theorem Holds.later {dep : Deployment} {c c' : Chain} {k : Pubkey} {data : ByteArray} (h : Holds dep c k data)
    {es : List TxEntry} (path : HistoryPath (EntryStep dep) c es c') : Holds dep c' k data :=
  h.imp id fun v => v.later path

theorem zero_word {a : ByteArray} (zero : ∀ i, i < a.size → byteArrayRead a i = 0) (j : Nat) :
    byteArrayReadU64 a j = 0 := by
  have one (j : Nat) : byteArrayRead a j = 0 := by
    by_cases h : j < a.size
    · exact zero j h
    · unfold byteArrayRead
      rw [dite_eq_right h]
  have four (j : Nat) : byteArrayReadU32 a j = 0 := by
    unfold byteArrayReadU32
    rw [one, one, one, one]
    decide
  unfold byteArrayReadU64
  rw [four, four]
  decide

/-- The account that a call changed, right after it. -/
theorem changed_committed {op : UInt8} {n : Nat} (d : Attempt PerpUpG0004.Matcher.entry op (n + 1)) (ok : d.ok)
    (only : (d.account 0 (R := ByteArray) id).OnlyDataChanges) :
    d.committed.acctOrEmpty (d.key 0) = { d.c.acctOrEmpty (d.key 0) with
      data := (d.account 0 (R := ByteArray) id).new.data } := by
  obtain ⟨live, same, _⟩ := only
  change d.after.acctOrEmpty (d.key 0) = _ at same
  refine (committed_after d ok (d.key 0) ?_).symm.trans same
  rw [same]
  exact live

theorem known_call {dep : Deployment} (is : dep.entrypoint = PerpUpG0004.Matcher.entry) {c c' : Chain}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {calls : List CpiCall}
    (step : EntryStep dep c (.ours ms sg ix calls) c') : 0 < ix.size ∧
      (byteArrayRead ix 0 = 0 ∧ ms.length = 1 ∨ byteArrayRead ix 0 = 2 ∧ ms.length = 3 ∨
        byteArrayRead ix 0 = 3 ∧ ms.length = 5) := by
  obtain ⟨bounds, some_, run, row, ran⟩ := step.row (is.trans table) unique
  refine ⟨some_, ?_⟩
  simp only [rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at row
  rcases row with ⟨op, rfl⟩ | ⟨op, rfl⟩ | ⟨op, rfl⟩
  · exact .inl ⟨op, (RanCalling.exactly bounds ran (by decide)).1⟩
  · exact .inr (.inl ⟨op, (RanCalling.exactly bounds ran (by decide)).1⟩)
  · exact .inr (.inr ⟨op, (RanCalling.exactly bounds ran (by decide)).1⟩)

/-- Every accepted call leaves each account's owner, and what `Holds` of its data. -/
theorem step_holds {dep : Deployment} (is : dep.entrypoint = PerpUpG0004.Matcher.entry) {c c' : Chain}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {calls : List CpiCall}
    (reached : Reached PerpUpG0004.Matcher.entry dep c) (step : EntryStep dep c (.ours ms sg ix calls) c') (k : Pubkey) :
    (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (Holds dep c k (c.acctOrEmpty k).data → Holds dep c' k (c'.acctOrEmpty k).data) := by
  have path : HistoryPath (EntryStep dep) c [_] c' := .entry step (.nil _)
  obtain ⟨some_, which⟩ := known_call is step
  have stays {op : UInt8} {n : Nat} (d : Attempt PerpUpG0004.Matcher.entry op (n + 1)) (at_ : d.c = c)
      (to : d.committed = c') (others : d.OnlyChanges [d.key 0]) (away : k ≠ d.key 0) :
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
        (Holds dep c k (c.acctOrEmpty k).data → Holds dep c' k (c'.acctOrEmpty k).data) := by
    have kept := others k fun member => away (List.mem_singleton.mp member)
    rw [at_, to] at kept
    rw [kept]
    exact ⟨rfl, fun h => h.later path⟩
  rcases which with ⟨op, count⟩ | ⟨op, count⟩ | ⟨op, count⟩
  · have call := Attempt.ofStepAt step ⟨some_, op⟩ (Nat.le_of_eq count.symm)
    rw [is] at call
    obtain ⟨d, at_, -, -, -, -, ok, to, -⟩ := call
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, none, _, _, _, _, _, _, _, _, only, others⟩ := init_accepted d ok
    by_cases here : k = d.key 0
    · have now := changed_committed d ok only
      rw [to, at_, ← here] at now
      rw [now]
      exact ⟨rfl, fun _ => .inl none⟩
    · exact stays d at_ to others here
  · have call := Attempt.ofStepAt step ⟨some_, op⟩ (Nat.le_of_eq count.symm)
    rw [is] at call
    obtain ⟨d, at_, -, -, -, -, ok, to, -⟩ := call
    obtain ⟨a, _, data, only, others, _, size⟩ := quote_accepted d ok
    by_cases here : k = d.key 0
    · have now := changed_committed d ok only
      have fields := Context.readBytes_set (d.c.acctOrEmpty (d.key 0)).data
        [.header 0, .seq (byteArrayReadU64 d.ix 8), .price a.price, .qty a.qty] (Nat.le_of_eq size.symm)
      rw [← data] at fields
      simp only [List.foldl_cons, List.foldl_nil, Context.Put.apply] at fields
      rw [to, at_, ← here] at now
      rw [at_, ← here] at fields
      rw [now]
      refine ⟨rfl, fun h => ?_⟩
      have h := h.later path
      unfold Holds at h ⊢
      dsimp only
      rw [fields]
      exact h
    · exact stays d at_ to others here
  · have call := Attempt.ofStepAt step ⟨some_, op⟩ (Nat.le_of_eq count.symm)
    rw [is] at call
    obtain ⟨d, at_, ours, -, -, -, ok, to, -⟩ := call
    obtain ⟨bound, ⟨gap, _, _, wrote⟩, only, others, _⟩ := check_records d ok
    by_cases here : k = d.key 0
    · have now := changed_committed d ok only
      rw [to, at_, ← here] at now
      rw [now]
      refine ⟨rfl, fun _ => ?_⟩
      unfold Holds
      dsimp only
      rcases wrote with ⟨good, new⟩ | ⟨_, new⟩
      · rw [new]
        exact .inr ⟨d, ok, by rw [at_]; exact reached, ours, here.symm, bound, good, rfl, rfl, rfl, rfl, rfl, [],
          by rw [to]; exact .nil _⟩
      · rw [new]
        exact .inl rfl
    · exact stays d at_ to others here

/-- **A checked mark comes from a `CheckMark`**: in every chain that a history of the program leads to, a context that names
a mark got it from an accepted `CheckMark` of this history, for this pool, that found it `Checked` in the slot that the
context names. The history starts before the program owned an account, and may hold any instructions of any programs. -/
theorem check_vouched (dep : Deployment) (c : Chain) (reached : Reached PerpUpG0004.Matcher.entry dep c) (k : Pubkey)
    (own : (c.acctOrEmpty k).owner = dep.progId) (some_ : (Context.readBytes (c.acctOrEmpty k).data).checkMark ≠ 0) :
    Vouched dep c k (Context.readBytes (c.acctOrEmpty k).data) := by
  suffices all : ∀ k, (c.acctOrEmpty k).owner = dep.progId → Holds dep c k (c.acctOrEmpty k).data from
    (all k own).resolve_left some_
  clear own some_ k
  obtain ⟨is, notSystem, c₀, history, fresh, path⟩ := reached
  have start : ∀ k, (c₀.acctOrEmpty k).owner = dep.progId → Holds dep c₀ k (c₀.acctOrEmpty k).data :=
    fun k own => absurd own (fresh.unowned k)
  have at_ : Reached PerpUpG0004.Matcher.entry dep c₀ := ⟨is, notSystem, c₀, [], fresh, .nil _⟩
  clear fresh
  suffices carry : ∀ {b}, Reached PerpUpG0004.Matcher.entry dep b → HistoryPath (EntryStep dep) b history c →
      (∀ k, (b.acctOrEmpty k).owner = dep.progId → Holds dep b k (b.acctOrEmpty k).data) →
      ∀ k, (c.acctOrEmpty k).owner = dep.progId → Holds dep c k (c.acctOrEmpty k).data from carry at_ path start
  clear path start at_
  intro b at_ path
  induction path with
  | nil => exact id
  | @entry b b' _ e _ step _ ih =>
    intro before
    refine ih (at_.later (.entry step (.nil _))) ?_
    cases step with
    | ours policy signed bounds unlinked run recorded =>
      intro k own
      obtain ⟨same, holds⟩ := step_holds is at_ (.ours policy signed bounds unlinked run recorded) k
      exact holds (before k (same ▸ own))
    | @other _ p notOurs rules rest =>
      intro k own
      have one : HistoryPath (EntryStep dep) b [_] b' := .entry (.other notOurs rules rest) (.nil _)
      cases get : b'.accts k with
      | none =>
        simp only [Chain.acctOrEmpty, get] at own
        exact absurd own.symm notSystem
      | some a' =>
        simp only [Chain.acctOrEmpty, get] at own ⊢
        have new (h : b.accts k = none ∨ ∃ a, b.accts k = some a ∧ a.owner ≠ dep.progId) : Holds dep b' k a'.data :=
          .inl (zero_word (rules.assignZeroInit dep.progId k a' (fun same => notOurs same.symm) h get own) 40)
        cases had : b.accts k with
        | none => exact new (.inl had)
        | some a =>
          by_cases mine : a.owner = dep.progId
          · obtain ⟨lam, _, now⟩ := rules.ownerRule k a had (fun same => notOurs (same.symm.trans mine))
            rw [now] at get
            obtain rfl := Option.some.inj get
            have old := before k (by simp only [Chain.acctOrEmpty, had]; exact mine)
            simp only [Chain.acctOrEmpty, had] at old
            exact old.later one
          · exact new (.inr ⟨a, had, mine⟩)
  | @reap b _ _ _ ih =>
    intro before
    refine ih (at_.later (.reap (.nil _))) fun k own => ?_
    cases get : (reapZeroLamportAccounts b).accts k with
    | none =>
      simp only [Chain.acctOrEmpty, get] at own
      exact absurd own.symm notSystem
    | some a =>
      have old := (reapZeroLamportAccounts_accts_some.mp get).1
      have was := before k
      simp only [Chain.acctOrEmpty, get] at own ⊢
      simp only [Chain.acctOrEmpty, old] at was
      exact (was own).later (.reap (.nil _))
  | @time b b' _ _ slot accts _ ih =>
    intro before
    refine ih (at_.later (.time slot accts (.nil _))) fun k own => ?_
    have same : b'.acctOrEmpty k = b.acctOrEmpty k := by simp only [Chain.acctOrEmpty, accts]
    rw [same] at own ⊢
    exact (before k own).later (.time slot accts (.nil _))

/-- **An accepted quote that adds to the pool stands on the market's own checked price of the same slot.** There is an
earlier `CheckMark` of the same history and the same slot, for this context, that read the market of the context's number
in the DEX of its portfolio: the row's mark is that market's mark, taken in this slot from the Adapter's price, which was
young and came from a price account that was looked at in this slot and is settled or warm. -/
theorem adding_quote_vouched (dep : Deployment) (q : Attempt PerpUpG0004.Matcher.entry 2 3) (ok : q.ok)
    (ours : q.pid = dep.progId) (reached : Reached PerpUpG0004.Matcher.entry dep q.c) (adds : ¬ Reduces (rowOf q.ix)) :
    ∃ d : Attempt PerpUpG0004.Matcher.entry 3 5, d.ok ∧ d.key 0 = q.key 0 ∧ d.c.slot = q.c.slot ∧ Bound d ∧ Checked d ∧
      (marketOf d).markPrice = (rowOf q.ix).mark ∧
      (marketOf d).marketId = (Context.readBytes (q.c.acctOrEmpty (q.key 0)).data).marketId ∧
      ∃ between, HistoryPath (EntryStep dep) d.committed between q.c := by
  obtain ⟨slot, mark, some_, _⟩ := accepted_adding_is_checked q ok adds
  have own : (q.c.acctOrEmpty (q.key 0)).owner = dep.progId := by
    have met := q.met (fun _ => quoteHandler) table quote_row quote_safe quote_bounded ok (by decide) unique
    obtain ⟨_, _, specs, _⟩ := met
    have held := (q.sat_record 0 contextSpec rfl rfl rfl rfl (UInt64.le_refl _)).mp (specs _ (List.Mem.head _))
    exact held.2.2.2.1.trans ours
  obtain ⟨d, okd, _, _, key, bound, good, at_, is, _, number, _, path⟩ :=
    check_vouched dep q.c reached (q.key 0) own (by rw [mark]; exact some_)
  exact ⟨d, okd, key, at_.symm.trans slot, bound, good, is.symm.trans mark, bound.number.trans number.symm, path⟩

end PerpUpG0004.Matcher.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "PerpUpG0004.Matcher.Proofs."
