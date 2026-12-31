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

/-- The recorded distance, where `away` is the distance of the follower: for a Pyth price what is missing from the least
half-spread, else the last look's distance and `away`. -/
def gapOf (c : Checking) (away : UInt64) : UInt64 :=
  if c.kind = 2 then
    if c.halfSpread ≤ PYTH_ADDING_HALF_SPREAD_BPS then PYTH_ADDING_HALF_SPREAD_BPS - c.halfSpread else 0
  else (c.look &&& 0xFFFF) + away

theorem check_computed (time : UInt64) (c : Checking) (slot : UInt64) (r : Recorded)
    (h : ((checkHandler time).compute c slot).eval = .ok r) :
    ∃ away, (distanceBps c.mark c.follower).eval = .ok away ∧
      r = ⟨if Good c slot time then slot else 0, if Good c slot time then c.mark else 0, gapOf c away,
        if c.kind = 2 then 0 else c.spot, if c.kind = 2 then 0 else c.look >>> 16⟩ := by
  unfold checkHandler at h
  dsimp only at h
  obtain ⟨away, far, h⟩ := Scalar.eval_ok_bind.mp h
  refine ⟨away, far, ?_⟩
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

theorem distance_small (mark follower away : UInt64) (h : (distanceBps mark follower).eval = .ok away)
    (m : mark.toNat ≤ MAX_PRICE.toNat) (f : follower.toNat ≤ MAX_PRICE.toNat) : away.toNat ≤ 10 ^ 16 + 1 := by
  unfold distanceBps at h
  dsimp only at h
  obtain ⟨whole, div, h⟩ := Scalar.eval_ok_bind.mp h
  have h := (Scalar.eval_ok_pure.mp h).symm
  have max : (MAX_PRICE : UInt64).toNat = 10 ^ 12 := by decide
  rw [max] at m f
  generalize dDef : Math.select64 (decide (mark ≤ follower)) (follower - mark) (mark - follower) = d at div h
  have near : d.toNat ≤ 10 ^ 12 := by
    rw [← dDef, Math.select64_eq]
    split
    · next le => rw [UInt64.toNat_sub_of_le _ _ (of_decide_eq_true le)]; omega
    · next no =>
      have : ¬ mark.toNat ≤ follower.toNat := fun le => no (decide_eq_true (UInt64.le_iff_toNat_le.mpr le))
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega
  generalize Math.select64 (mark == 0) 1 mark = den at div
  change (if den ≠ 0 ∧ d.toNat * BPS_DEN.toNat / den.toNat < 2 ^ 64 then _ else _) = _ at div
  split at div
  · next fits =>
    have is := Except.ok.inj div
    have bps : (BPS_DEN : UInt64).toNat = 10000 := by decide
    have w : whole.toNat ≤ 10 ^ 16 := by
      rw [← is, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits.2]
      refine Nat.le_trans (Nat.div_le_self _ _) ?_
      rw [bps]; omega
    have one : (Math.select64 (d == 0) 0 1).toNat ≤ 1 := by rw [Math.select64_eq]; split <;> decide
    rw [h, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · cases div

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
    priceWord d Price.spot⟩

theorem good_iff (d : Attempt PerpUpG0004.Matcher.entry 3 5) :
    Good (seenBy d) d.c.slot d.c.unixTimestamp ↔ Checked d := by
  have k : (seenBy d).kind = 2 ↔ isPyth d := kind_two _
  unfold Good
  simp only [ne_eq, k]
  exact ⟨fun ⟨⟨a, b, c⟩, e, f, g⟩ => ⟨a, c, b, e, f, g⟩, fun h => ⟨⟨h.slot, h.price, h.mark⟩, h.look, h.settled, h.young⟩⟩

/-- **What an accepted `CheckMark` writes.** Its accounts are the pool's (`Bound`). It writes the slot of the clock and the
mark of that market where the mark is `Checked`, and 0 and 0 where it is not, the distance, and in either case the price
and the slot of the price account's last look (0 and 0 for a Pyth price); everything else in the context stays, so do all
other accounts, and it calls no program. -/
theorem check_records (d : Attempt PerpUpG0004.Matcher.entry 3 5) (ok : d.ok) :
    Bound d ∧ (∃ gap, ((marketOf d).markPrice.toNat ≤ MAX_PRICE.toNat → (priceWord d Price.mark).toNat ≤ MAX_PRICE.toNat →
        gap.toNat < 2 ^ 63) ∧
      ((Checked d ∧ Context.readBytes (d.account 0 (R := ByteArray) id).new.data =
          { ctxOf d with
              checkSlot := d.c.slot, checkMark := (marketOf d).markPrice, checkGap := gap,
              lookPrice := if isPyth d then 0 else priceWord d Price.spot,
              lookSlot := if isPyth d then 0 else priceWord d Price.look >>> 16 }) ∨
        (¬ Checked d ∧ Context.readBytes (d.account 0 (R := ByteArray) id).new.data =
          { ctxOf d with
              checkSlot := 0, checkMark := 0, checkGap := gap,
              lookPrice := if isPyth d then 0 else priceWord d Price.spot,
              lookSlot := if isPyth d then 0 else priceWord d Price.look >>> 16 }))) ∧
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
        .lookSlot new'.lookSlot]).words :=
    (congrArg ChainAcct.data data).trans (afterWrites_data _ _)
  have fields := Context.readBytes_set (d.c.acctOrEmpty (d.key 0)).data
    [.checkSlot new'.slot, .checkMark new'.mark, .checkGap new'.gap, .lookPrice new'.lookPrice,
      .lookSlot new'.lookSlot] (Nat.le_of_eq record.2.symm)
  rw [← bytes] at fields
  simp only [List.foldl_cons, List.foldl_nil, Context.Put.apply] at fields
  unfold checkHandler at read
  dsimp only at read
  query_ok [Query.arg] at read
  obtain ⟨_, portfolio, program, marker, dex, n, named, number, adapter, adapterMarket, price, owner, half, halved, seen⟩ := read
  obtain rfl := Except.ok.inj named
  obtain rfl := Except.ok.inj halved
  have seen : v' = seenBy d := seen.symm
  subst seen
  obtain ⟨away, far, is⟩ := check_computed _ _ _ _ computed
  refine ⟨⟨portfolio, program, marker, dex, number, adapter, adapterMarket, price, owner⟩,
    ⟨new'.gap, fun m f => ?_, ?_⟩, only, others, silent⟩
  · have small := distance_small _ _ _ far m f
    rw [is]
    unfold gapOf
    dsimp only
    split
    · split
      · next le =>
        have : (PYTH_ADDING_HALF_SPREAD_BPS : UInt64).toNat = 50 := by decide
        rw [UInt64.toNat_sub_of_le _ _ le]; omega
      · decide
    · have low : ((seenBy d).look &&& (0xFFFF : UInt64)).toNat ≤ 65535 := by
        rw [UInt64.toNat_and]; exact Nat.and_le_right
      rw [UInt64.toNat_add]
      have := Nat.mod_le (((seenBy d).look &&& (0xFFFF : UInt64)).toNat + away.toNat) (2 ^ 64)
      omega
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
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, none, _, _, _, only, others⟩ := init_accepted d ok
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
    obtain ⟨bound, ⟨gap, _, wrote⟩, only, others, _⟩ := check_records d ok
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
