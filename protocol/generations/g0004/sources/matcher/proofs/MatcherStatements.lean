-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import MatcherCheck
import MatcherHandler
import MatcherLooks
import MatcherProps
import MatcherRoom

/-!
The matcher's main statements, written out in full; see `Statements.lean`.
-/
set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.Matcher.Statements

section
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Declared PerpUpG0004.Matcher
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open PerpUpG0004.Matcher PerpUpG0004.Matcher.Policy PerpUpG0004.Matcher.Proofs
/-- The pool's quote is never better for the taker than the mark, and stays within the band. Nothing here bounds what the pool
    can lose on a position. -/
theorem quote_at_mark_or_worse_for_taker (p : Pool) (a : Ask) (f : SettingsFit p) (g : GapFits a) (r : Answer)
    (ok : (quote p a).eval = .ok r) :
    (a.takerBuys ≠ 0 → a.mark.toNat ≤ r.price.toNat) ∧ (a.takerBuys = 0 → r.price.toNat ≤ a.mark.toNat) ∧
      (r.price.toNat - a.mark.toNat) + (a.mark.toNat - r.price.toNat) ≤ a.mark.toNat * a.bandBps.toNat / 10000 ∧
      (a.oldPrice ≠ 0 → r.price = a.mark) :=
  PerpUpG0004.Matcher.Proofs.mark_or_better p a f g r ok
end

section
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText (legsIn position Fill)
open PerpUpG0004.Matcher PerpUpG0004.Matcher.Policy PerpUpG0004.Matcher.Proofs
/-- A close is not refused for lack of room. If it is quoted and does not shrink the pool's position, it gets its whole size. -/
theorem close_is_not_refused_for_room (s : Pool) (a : Ask) (f : SettingsFit s) (v : Valid a) {c : Chain} {pid dex k p t : Pubkey}
    (sane : Sane c pid dex) (pool : PortfolioOf c pid dex p) (trader : PortfolioOf c pid dex t) (apart : p ≠ t)
    (market : MarketOf c pid dex k) (same : s.maxOi = (marketAt c k).maxOi)
    (within : (marketAt c k).oiLong ≤ (marketAt c k).maxOi ∧ (marketAt c k).oiShort ≤ (marketAt c k).maxOi)
    (row : RowOfPool a (position c p k))
    (closes : if a.takerBuys ≠ 0 then (a.qty.toNat : Int) ≤ -(position c t k) else (a.qty.toNat : Int) ≤ position c t k) :
    (quote s a).eval ≠ .error PErr.oiLimitExceeded ∧
      (¬ Reduces a → ∀ r, (quote s a).eval = .ok r → r.qty = a.qty) :=
  PerpUpG0004.Matcher.Proofs.close_has_room s a f v sane pool trader apart market same within row closes
end

section
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Declared PerpUpG0004.Matcher
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open PerpUpG0004.Matcher PerpUpG0004.Matcher.Policy PerpUpG0004.Matcher.Proofs
/-- A trade that shrinks the pool's position always gets a quote, except while a look is awaited: at most the half-spread, rounded up
    to a tick, and the distance of a look of its slot away from the mark. At an old price it is exactly the mark. -/
theorem shrinking_trade_is_quoted (p : Pool) (a : Ask) (f : SettingsFit p) (v : Valid a) (red : Reduces a)
    (now : ¬ Waits a) :
    ∃ r, (quote p a).eval = .ok r ∧ r.qty.toNat = min a.qty.toNat a.makerContracts.toNat ∧
      (r.price.toNat - a.mark.toNat) + (a.mark.toNat - r.price.toNat)
        ≤ Spec.ceil (a.mark.toNat * p.halfSpread.toNat) 10000 + againstN a ∧ (a.oldPrice ≠ 0 → r.price = a.mark) :=
  PerpUpG0004.Matcher.Proofs.reduce_always_quoted p a f v red now
end

section
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Declared PerpUpG0004.Matcher
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open PerpUpG0004.Matcher PerpUpG0004.Matcher.Policy PerpUpG0004.Matcher.Proofs
/-- While a look is awaited, the quote is refused. -/
theorem awaited_look_refuses (p : Pool) (a : Ask) (f : SettingsFit p) (v : Valid a) (waits : Waits a) :
    (quote p a).eval = .error errLookNeeded :=
  PerpUpG0004.Matcher.Proofs.unlooked_refused p a f v waits
end

section
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Declared PerpUpG0004.Matcher
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open PerpUpG0004.Matcher PerpUpG0004.Matcher.Policy PerpUpG0004.Matcher.Proofs
/-- Without a look, now or recently, such a trade is quoted at most the half-spread away from the mark, rounded up to a tick, and at an
    old price exactly at the mark. -/
theorem no_look_pays_mark (p : Pool) (a : Ask) (f : SettingsFit p) (v : Valid a) (red : Reduces a)
    (none_ : a.lookNow = 0) (old : a.lookRecent = 0) :
    ∃ r, (quote p a).eval = .ok r ∧ r.qty.toNat = min a.qty.toNat a.makerContracts.toNat ∧
      (r.price.toNat - a.mark.toNat) + (a.mark.toNat - r.price.toNat)
        ≤ Spec.ceil (a.mark.toNat * p.halfSpread.toNat) 10000 ∧ (a.oldPrice ≠ 0 → r.price = a.mark) :=
  PerpUpG0004.Matcher.Proofs.silent_pays_mark p a f v red none_ old
end

section
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.HandlerContract Percolator Percolator.Declared
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open LeanSVM.Verify.DslPubkeyQuery
open PerpUpG0004.Matcher PerpUpG0004.Matcher.Policy PerpUpG0004.Matcher.Proofs
/-- Two calls that differ only in who calls get the same decision. -/
theorem caller_does_not_matter (x y : Inputs (Fin 3)) (slot : UInt64) (request : x.ix = y.ix) (program : x.pid = y.pid)
    (context : x.acct 0 = y.acct 0) (writable : x.writable 0 = y.writable 0) (portfolio : x.key 1 = y.key 1)
    (maker : x.acct 1 = y.acct 1) : quoteHandler.decision x slot = quoteHandler.decision y slot :=
  PerpUpG0004.Matcher.Proofs.caller_is_no_input x y slot request program context writable portfolio maker
end

section
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Declared PerpUpG0004.Matcher
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open PerpUpG0004.Matcher PerpUpG0004.Matcher.Policy PerpUpG0004.Matcher.Proofs
/-- Two accepted quotes of the same request in the same state have the same price and size. -/
theorem same_request_same_quote (d e : Attempt PerpUpG0004.Matcher.entry 2 3) (okd : d.ok) (oke : e.ok)
    (row : rowOf d.ix = rowOf e.ix)
    (gap : Reduces (rowOf d.ix) ∨ ((Context.readBytes (d.c.acctOrEmpty (d.key 0)).data).checkGap =
      (Context.readBytes (e.c.acctOrEmpty (e.key 0)).data).checkGap ∧
      (Context.readBytes (d.c.acctOrEmpty (d.key 0)).data).follower =
      (Context.readBytes (e.c.acctOrEmpty (e.key 0)).data).follower))
    (look : lookOf (d.c.acctOrEmpty (d.key 0)).data d.c.slot = lookOf (e.c.acctOrEmpty (e.key 0)).data e.c.slot)
    (settings : settingsOf (d.c.acctOrEmpty (d.key 0)).data = settingsOf (e.c.acctOrEmpty (e.key 0)).data)
    (money : moneyOf (d.c.acctOrEmpty (d.key 1)).data = moneyOf (e.c.acctOrEmpty (e.key 1)).data) :
    (Context.readBytes (d.account 0 (R := ByteArray) id).new.data).price =
        (Context.readBytes (e.account 0 (R := ByteArray) id).new.data).price ∧
      (Context.readBytes (d.account 0 (R := ByteArray) id).new.data).qty =
        (Context.readBytes (e.account 0 (R := ByteArray) id).new.data).qty :=
  PerpUpG0004.Matcher.Proofs.accepted_quotes_agree d e okd oke row gap look settings money
end

section
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Declared PerpUpG0004.Matcher
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open PerpUpG0004.Matcher PerpUpG0004.Matcher.Policy PerpUpG0004.Matcher.Proofs
/-- A valid request is refused for one of five reasons only. -/
theorem five_reasons_to_refuse (p : Pool) (a : Ask) (f : SettingsFit p) (v : Valid a)
    (e : UInt64) (refused : (quote p a).eval = .error e) :
    (e = PErr.oracleStale ∧ ¬ Reduces a ∧ a.oldPrice ≠ 0) ∨ (e = errMarkNotChecked ∧ ¬ Reduces a ∧ a.checked = 0) ∨
      (e = PErr.oiLimitExceeded ∧ roomN p a = 0) ∨ (e = PErr.execPriceClamp ∧ CutOff p a) ∨
      (e = errLookNeeded ∧ Waits a) :=
  PerpUpG0004.Matcher.Proofs.quote_refuses_only_age_check_room_or_price p a f v e refused
end

section
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract Percolator Percolator.Declared
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open Percolator.Oracles.Audit.AdapterHistory (IsAdapter adapterAt settings)
open Percolator.Oracles.Audit.AdapterRecord (withSide)
open PerpUpG0004.Matcher PerpUpG0004.Matcher.Policy PerpUpG0004.Matcher.Proofs
variable {m p o : Deployment}
/-- After any history a pool has the account, the market, the Adapter and the pricing settings that the data of its `Init`
    named. -/
theorem pool_keeps_first_settings {c₀ c : Chain} {k : Pubkey} {es : List TxEntry}
    {ds : List (Attempt PerpUpG0004.Matcher.entry 3 5)} (checks : Checks m p o c₀ k es c ds) :
    ∃ d : Attempt PerpUpG0004.Matcher.entry 0 1, Called m p o d ∧ d.key 0 = k ∧ entryOf d ∈ es ∧
      Named d.ix (Context.readBytes (c.acctOrEmpty k).data) :=
  PerpUpG0004.Matcher.Proofs.settings_from_init checks
end

section
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Declared PerpUpG0004.Matcher
  PerpUpG0004.Matcher.Policy
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open PerpUpG0004.Matcher.Proofs
/-- A trade that adds to the pool's position pays at least the half-spread beyond the least favourable of the mark, the recorded
    price that follows the exchange and the look. -/
theorem opening_pays_worst_recorded_price (p : Pool) (a : Ask) (f : SettingsFit p) (g : GapFits a) (r : Answer)
    (adds : ¬ Reduces a) (ok : (quote p a).eval = .ok r) :
    Spec.ceil (a.mark.toNat * (p.halfSpread.toNat + a.gapBps.toNat)) 10000 + farN a
      ≤ (if a.takerBuys ≠ 0 then r.price.toNat - a.mark.toNat else a.mark.toNat - r.price.toNat) :=
  PerpUpG0004.Matcher.Proofs.adding_worst_of p a f g r adds ok
end

section
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Declared PerpUpG0004.Matcher
  PerpUpG0004.Matcher.Policy
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open PerpUpG0004.Matcher.Proofs
/-- Recorded highs and lows never make such a trade cheaper for the taker. -/
theorem recorded_window_never_helps (p : Pool) (a b : Ask) (f : SettingsFit p) (v : Valid a)
    (row : b = { a with high := 0, low := 0 }) :
    (∀ e, (quote p a).eval = .error e ↔ (quote p b).eval = .error e) ∧
      (∀ r s, (quote p a).eval = .ok r → (quote p b).eval = .ok s → r.qty = s.qty ∧
        (a.takerBuys ≠ 0 → s.price.toNat ≤ r.price.toNat) ∧ (a.takerBuys = 0 → r.price.toNat ≤ s.price.toNat)) :=
  PerpUpG0004.Matcher.Proofs.window_only_widens p a b f v row
end

section
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.HandlerContract Percolator Percolator.Declared
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.Handler (getClockNow)
open PerpUpG0004.Matcher PerpUpG0004.Matcher.Policy PerpUpG0004.Matcher.Proofs
/-- Such a trade is quoted only after a check in the same slot, at the same mark. -/
theorem opening_needs_check_in_slot (dep : Deployment) (q : Attempt PerpUpG0004.Matcher.entry 2 3) (ok : q.ok)
    (ours : q.pid = dep.progId) (reached : Reached PerpUpG0004.Matcher.entry dep q.c) (adds : ¬ Reduces (rowOf q.ix)) :
    ∃ d : Attempt PerpUpG0004.Matcher.entry 3 5, d.ok ∧ d.key 0 = q.key 0 ∧ d.c.slot = q.c.slot ∧ Bound d ∧ Checked d ∧
      (marketOf d).markPrice = (rowOf q.ix).mark ∧
      (marketOf d).marketId = (Context.readBytes (q.c.acctOrEmpty (q.key 0)).data).marketId ∧
      ∃ between, HistoryPath (EntryStep dep) d.committed between q.c :=
  PerpUpG0004.Matcher.Proofs.adding_quote_vouched dep q ok ours reached adds
end

section
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract Percolator Percolator.Declared
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open Percolator.Oracles.Audit.AdapterHistory (IsAdapter adapterAt settings)
open Percolator.Oracles.Audit.AdapterRecord (withSide)
open PerpUpG0004.Matcher PerpUpG0004.Matcher.Policy PerpUpG0004.Matcher.Proofs
variable {m p o : Deployment}
/-- After any history, what counts are exactly the highest and lowest prices that the checks of the present 32 slots and of the
    32 before them recorded. -/
theorem window_holds_recorded_extremes (price : p.entrypoint = PerpUpG0004.Price.entry)
    (adapter : o.entrypoint = Oracle.Adapter.dispatch)
    (notSystem : p.progId ≠ systemProgId) {c₀ : Chain} (fresh : StartsNew p.progId c₀) {k : Pubkey} {c : Chain}
    {es : List TxEntry} {ds : List (Attempt PerpUpG0004.Matcher.entry 3 5)} (checks : Checks m p o c₀ k es c ds)
    (soon : c.slot.toNat < 2 ^ 48) (feeds : ∀ d, ds.head? = some d → Feeds p o d) (now : UInt64)
    (since : c.slot.toNat ≤ now.toNat) :
    counted (windowOf (c.acctOrEmpty k).data) (Context.readBytes (c.acctOrEmpty k).data).lookSlot now =
      (highest (priced (looksOf ds) fun b => decide (b = bucketOf now) || decide (b + 1 = bucketOf now)),
        lowest (priced (looksOf ds) fun b => decide (b = bucketOf now) || decide (b + 1 = bucketOf now))) :=
  PerpUpG0004.Matcher.Proofs.checks_counted price adapter notSystem fresh checks soon feeds now since
end

end PerpUpG0004.Matcher.Statements
