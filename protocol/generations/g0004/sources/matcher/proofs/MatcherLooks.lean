-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import MatcherListed
import Percolator.Oracles.Proofs.AdapterHistory
import PerpUpG0004.PriceLookOrder

/-!
# The window over the looks of a history

`counted_after` is about any looks that come in the order of their slots. Here this order is proved: the checks of a pool
read one price account, since the pool's Adapter never changes its feed, and the look that this account names never goes back
(`PriceLookOrder.look_slot_ordered`). So in any history of the three programs, whatever else runs in it, what counts of a
pool's window are the highest and lowest recorded price of the looks that its checks found.
-/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract Percolator Percolator.Declared
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open Percolator.Oracles.Audit.AdapterHistory (IsAdapter adapterAt settings)
open Percolator.Oracles.Audit.AdapterRecord (withSide)

namespace PerpUpG0004.Matcher.Proofs
open Policy

/-! ### One history of three programs -/

/-- One instruction of a history in which the Matcher `m`, the price program `p` and the Adapter `o` are deployed: it is a
step for each of them, its own call for the one that it calls and another program's for the others. -/
def Shared (m p o : Deployment) (c : Chain) (e : TxEntry) (c' : Chain) : Prop :=
  EntryStep m c e c' ∧ (∃ f, EntryStep p c f c') ∧ ∃ g, EntryStep o c g c'

theorem seen_by {R S : Chain → TxEntry → Chain → Prop} (each : ∀ c e c', R c e c' → ∃ f, S c f c') {c c' : Chain}
    {es : List TxEntry} (path : HistoryPath R c es c') : ∃ fs, HistoryPath S c fs c' := by
  induction path with
  | nil c => exact ⟨[], .nil c⟩
  | entry step _ ih =>
    obtain ⟨f, one⟩ := each _ _ _ step
    obtain ⟨fs, rest⟩ := ih
    exact ⟨f :: fs, .entry one rest⟩
  | reap _ ih =>
    obtain ⟨fs, rest⟩ := ih
    exact ⟨fs, .reap rest⟩
  | time slot accts _ ih =>
    obtain ⟨fs, rest⟩ := ih
    exact ⟨fs, .time slot accts rest⟩

section
variable {m p o : Deployment}

theorem of_price {c c' : Chain} {es : List TxEntry} (path : HistoryPath (Shared m p o) c es c') :
    ∃ fs, HistoryPath (EntryStep p) c fs c' := seen_by (fun _ _ _ step => step.2.1) path

theorem of_adapter {c c' : Chain} {es : List TxEntry} (path : HistoryPath (Shared m p o) c es c') :
    ∃ fs, HistoryPath (EntryStep o) c fs c' := seen_by (fun _ _ _ step => step.2.2) path

theorem slot_mono {c c' : Chain} {es : List TxEntry} (path : HistoryPath (Shared m p o) c es c') :
    c.slot.toNat ≤ c'.slot.toNat := by
  induction path with
  | nil => exact Nat.le_refl _
  | entry step _ ih =>
    cases step.1 with
    | ours => exact ih
    | other _ rules _ => exact Nat.le_trans rules.slotMono ih
  | reap _ ih => exact ih
  | time slot _ _ ih => exact Nat.le_trans slot ih

/-! ### The checks of a context -/

/-- The entry that a call leaves in the history: its accounts, signers, data and calls. -/
def entryOf {op : UInt8} {n : Nat} (d : Attempt PerpUpG0004.Matcher.entry op n) : TxEntry := .ours d.metas d.sg d.ix d.calls

/-- An accepted call of the Matcher in such a history. -/
structure Called (m p o : Deployment) {op : UInt8} {n : Nat} (d : Attempt PerpUpG0004.Matcher.entry op n) : Prop where
  pid : d.pid = m.progId
  step : Shared m p o d.c (entryOf d) d.committed
  ok : d.ok

/-- `Checks m p o c₀ k es c ds`: `es` are the instructions that ran from `c₀` to `c`, in order, and `ds` are the accepted
`CheckMark`s of the context `k` among them since its `Init`, in order. Every step of the history is one of these:

* `opened`: `Init` opened `k`, and the list starts.
* `checked`: a `CheckMark` of `k`, and it is added.
* `elsewhere`, `other`, `reap`, `time`: a quote or a call for another context, an instruction of another program, the end of a
  transaction, time. Nothing is added. -/
inductive Checks (m p o : Deployment) (c₀ : Chain) (k : Pubkey) :
    List TxEntry → Chain → List (Attempt PerpUpG0004.Matcher.entry 3 5) → Prop
  | opened {es : List TxEntry} (d : Attempt PerpUpG0004.Matcher.entry 0 1) : HistoryPath (Shared m p o) c₀ es d.c →
      Called m p o d → d.key 0 = k → Checks m p o c₀ k (es ++ [entryOf d]) d.committed []
  | checked {es : List TxEntry} {ds : List (Attempt PerpUpG0004.Matcher.entry 3 5)}
      (d : Attempt PerpUpG0004.Matcher.entry 3 5) : Checks m p o c₀ k es d.c ds → Called m p o d → d.key 0 = k →
      Checks m p o c₀ k (es ++ [entryOf d]) d.committed (ds ++ [d])
  | elsewhere {op : UInt8} {n : Nat} {es : List TxEntry} {ds : List (Attempt PerpUpG0004.Matcher.entry 3 5)}
      (d : Attempt PerpUpG0004.Matcher.entry op (n + 1)) : Checks m p o c₀ k es d.c ds → Called m p o d →
      op = 0 ∧ n = 0 ∨ op = 2 ∧ n = 2 ∨ op = 3 ∧ n = 4 → op = 2 ∨ d.key 0 ≠ k →
      Checks m p o c₀ k (es ++ [entryOf d]) d.committed ds
  | other {c c' : Chain} {q : Pubkey} {es : List TxEntry} {ds : List (Attempt PerpUpG0004.Matcher.entry 3 5)} :
      Checks m p o c₀ k es c ds → Shared m p o c (.other q) c' → Checks m p o c₀ k (es ++ [.other q]) c' ds
  | reap {c : Chain} {es : List TxEntry} {ds : List (Attempt PerpUpG0004.Matcher.entry 3 5)} :
      Checks m p o c₀ k es c ds → Checks m p o c₀ k es (reapZeroLamportAccounts c) ds
  | time {c c' : Chain} {es : List TxEntry} {ds : List (Attempt PerpUpG0004.Matcher.entry 3 5)} :
      Checks m p o c₀ k es c ds → c.slot.toNat ≤ c'.slot.toNat → c'.accts = c.accts → Checks m p o c₀ k es c' ds

theorem Checks.path {c₀ c : Chain} {k : Pubkey} {es : List TxEntry} {ds : List (Attempt PerpUpG0004.Matcher.entry 3 5)}
    (checks : Checks m p o c₀ k es c ds) : HistoryPath (Shared m p o) c₀ es c := by
  induction checks with
  | opened d path call _ => exact path.append (.entry call.step (.nil _))
  | checked d _ call _ ih => exact ih.append (.entry call.step (.nil _))
  | elsewhere d _ call _ _ ih => exact ih.append (.entry call.step (.nil _))
  | other _ step ih => exact ih.append (.entry step (.nil _))
  | reap _ ih => simpa only [List.append_nil] using ih.append (.reap (.nil _))
  | time _ slot accts ih => simpa only [List.append_nil] using ih.append (.time slot accts (.nil _))

/-- The look that a check found: its slot and price; the slot is 0 for a Pyth price and for an account without a look. -/
def lookAt (d : Attempt PerpUpG0004.Matcher.entry 3 5) : Look :=
  (if isPyth d then 0 else priceWord d Price.look >>> 16, priceWord d Price.spot)

/-- The looks with a slot that these checks found. -/
def looksOf (ds : List (Attempt PerpUpG0004.Matcher.entry 3 5)) : List Look := (ds.map lookAt).filter fun l => l.1 != 0

/-- The pool's Adapter account is one of the Adapter program, and its feed belongs to the price program. -/
def Feeds (p o : Deployment) (d : Attempt PerpUpG0004.Matcher.entry 3 5) : Prop :=
  IsAdapter d.c o.progId (d.key 3) ∧ (adapterOf d).feedOwner = p.progId

/-! ### What holds after them -/

def windowIn (x : Context) : Window := ⟨x.high, x.low, x.priorHigh, x.priorLow⟩

/-- The window and the slot of the last look hold the looks. Without a look with a slot the window does not matter. -/
def Held (looks : List Look) (x : Context) : Prop :=
  x.lookSlot = 0 ∧ looks = [] ∨ x.lookSlot ≠ 0 ∧ Holding looks (windowIn x, x.lookSlot)

/-- At the last check, in the chain `b`, the Adapter named a price account, and this account's last look is the one that the
context names. Every check read this account. -/
structure Follows (m p o : Deployment) (c₀ : Chain) (ds : List (Attempt PerpUpG0004.Matcher.entry 3 5)) (x : Context)
    (c b : Chain) : Prop where
  before : ∃ es, HistoryPath (Shared m p o) c₀ es b
  since : ∃ es, HistoryPath (Shared m p o) b es c
  adapter : IsAdapter b o.progId x.adapter
  feedOwner : (adapterAt b x.adapter).feedOwner = p.progId
  owner : (b.acctOrEmpty (adapterAt b x.adapter).feedAccount).owner = p.progId
  look : PriceLookOrder.lookSlotOf (b.acctOrEmpty (adapterAt b x.adapter).feedAccount).data = x.lookSlot
  one : ∀ d ∈ ds, d.key 4 = (adapterAt b x.adapter).feedAccount

structure Standing (m p o : Deployment) (c₀ : Chain) (k : Pubkey) (c : Chain)
    (ds : List (Attempt PerpUpG0004.Matcher.entry 3 5)) : Prop where
  own : (c.acctOrEmpty k).owner = m.progId
  live : (c.acctOrEmpty k).lamports ≠ 0
  held : Held (looksOf ds) (Context.readBytes (c.acctOrEmpty k).data)
  last : ds = [] ∧ (Context.readBytes (c.acctOrEmpty k).data).lookSlot = 0 ∨
    ∃ b, Follows m p o c₀ ds (Context.readBytes (c.acctOrEmpty k).data) c b
  most : ∀ d ∈ ds, (lookAt d).1.toNat ≤ (Context.readBytes (c.acctOrEmpty k).data).lookSlot.toNat
  order : ds.Pairwise fun d e => (lookAt d).1.toNat ≤ (lookAt e).1.toNat
  past : (Context.readBytes (c.acctOrEmpty k).data).lookSlot.toNat ≤ c.slot.toNat

/-- It outlasts a step that leaves the look, the window and the Adapter of the context. -/
theorem Standing.later {c₀ c c' : Chain} {k : Pubkey} {ds : List (Attempt PerpUpG0004.Matcher.entry 3 5)}
    (h : Standing m p o c₀ k c ds) {es : List TxEntry} (path : HistoryPath (Shared m p o) c es c')
    (own : (c'.acctOrEmpty k).owner = m.progId) (live : (c'.acctOrEmpty k).lamports ≠ 0)
    (look : (Context.readBytes (c'.acctOrEmpty k).data).lookSlot = (Context.readBytes (c.acctOrEmpty k).data).lookSlot)
    (window : windowIn (Context.readBytes (c'.acctOrEmpty k).data) = windowIn (Context.readBytes (c.acctOrEmpty k).data))
    (adapter : (Context.readBytes (c'.acctOrEmpty k).data).adapter = (Context.readBytes (c.acctOrEmpty k).data).adapter) :
    Standing m p o c₀ k c' ds := by
  refine ⟨own, live, ?_, ?_, ?_, h.order, ?_⟩
  · unfold Held
    rw [look, window]
    exact h.held
  · rw [look]
    refine h.last.imp id fun ⟨b, f⟩ => ⟨b, ?_⟩
    obtain ⟨between, since⟩ := f.since
    exact ⟨f.before, ⟨_, since.append path⟩, by rw [adapter]; exact f.adapter, by rw [adapter]; exact f.feedOwner,
      by rw [adapter]; exact f.owner, by rw [adapter, look]; exact f.look, by rw [adapter]; exact f.one⟩
  · rw [look]
    exact h.most
  · rw [look]
    exact Nat.le_trans h.past (slot_mono path)

theorem Standing.same {c₀ c c' : Chain} {k : Pubkey} {ds : List (Attempt PerpUpG0004.Matcher.entry 3 5)}
    (h : Standing m p o c₀ k c ds) {es : List TxEntry} (path : HistoryPath (Shared m p o) c es c')
    (same : c'.acctOrEmpty k = c.acctOrEmpty k) : Standing m p o c₀ k c' ds :=
  h.later path (by rw [same]; exact h.own) (by rw [same]; exact h.live) (by rw [same]) (by rw [same]) (by rw [same])

/-- A first look moves on an empty window as it moves on any window without a look. -/
theorem keep_first (w : Window) (slot price : UInt64) : keep w 0 slot price = keep ⟨0, 0, 0, 0⟩ 0 slot price := by
  unfold keep
  simp only [Math.select64_eq, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ite_false]

theorem holding_none : Holding [] (⟨0, 0, 0, 0⟩, 0) :=
  ⟨fun _ m => (nomatch m), fun _ => rfl, .inl rfl, rfl, rfl, rfl, rfl⟩

theorem held_step {looks : List Look} {x y : Context} (h : Held looks x) (l : Look) (later : x.lookSlot.toNat ≤ l.1.toNat)
    (slot : y.lookSlot = l.1) (window : l.1 ≠ 0 → windowIn y = keep (windowIn x) x.lookSlot l.1 l.2) :
    Held (looks ++ [l].filter fun l => l.1 != 0) y := by
  by_cases none_ : l.1 = 0
  · have was : x.lookSlot = 0 := UInt64.toNat_inj.mp (by
      rw [none_] at later
      exact Nat.le_zero.mp later)
    refine .inl ⟨slot.trans none_, ?_⟩
    rw [(h.resolve_right fun some_ => some_.1 was).2]
    simp [none_]
  · refine .inr ⟨by rw [slot]; exact none_, ?_⟩
    have added : [l].filter (fun l => l.1 != 0) = [l] := by simp [none_]
    rw [added, slot, window none_]
    rcases h with ⟨was, empty⟩ | ⟨_, h⟩
    · rw [was, empty, keep_first]
      exact holding_step [] _ holding_none l none_ (Nat.zero_le _)
    · exact holding_step looks _ h l none_ later

theorem looks_snoc (ds : List (Attempt PerpUpG0004.Matcher.entry 3 5)) (d : Attempt PerpUpG0004.Matcher.entry 3 5) :
    looksOf (ds ++ [d]) = looksOf ds ++ [lookAt d].filter fun l => l.1 != 0 := by
  unfold looksOf
  rw [List.map_append, List.filter_append]
  rfl

/-- What a check leaves in the context, as far as the looks go. -/
theorem check_leaves (d : Attempt PerpUpG0004.Matcher.entry 3 5) (ok : d.ok) :
    (d.committed.acctOrEmpty (d.key 0)).owner = (d.c.acctOrEmpty (d.key 0)).owner ∧
      (d.committed.acctOrEmpty (d.key 0)).lamports ≠ 0 ∧
      (Context.readBytes (d.committed.acctOrEmpty (d.key 0)).data).lookSlot = (lookAt d).1 ∧
      ((lookAt d).1 ≠ 0 → windowIn (Context.readBytes (d.committed.acctOrEmpty (d.key 0)).data) =
        keep (windowIn (ctxOf d)) (ctxOf d).lookSlot (lookAt d).1 (lookAt d).2) ∧
      (Context.readBytes (d.committed.acctOrEmpty (d.key 0)).data).adapter = (ctxOf d).adapter := by
  obtain ⟨-, ⟨gap, -, -, wrote⟩, only, -, -⟩ := check_records d ok
  rw [changed_committed d ok only]
  dsimp only
  refine ⟨rfl, only.1, ?_⟩
  by_cases pyth : isPyth d
  · have none_ : (lookAt d).1 = 0 := by
      unfold lookAt
      exact ite_eq_left pyth
    rw [none_]
    rcases wrote with ⟨_, new⟩ | ⟨_, new⟩
    all_goals
      rw [new]
      exact ⟨ite_eq_left pyth, fun some_ => absurd rfl some_, rfl⟩
  · have slot : (lookAt d).1 = priceWord d Price.look >>> 16 := by
      unfold lookAt
      exact ite_eq_right pyth
    rw [slot]
    rcases wrote with ⟨_, new⟩ | ⟨_, new⟩
    all_goals
      rw [new]
      refine ⟨ite_eq_right pyth, fun _ => ?_, rfl⟩
      unfold windowIn
      simp only [ite_eq_right pyth]
      rfl

/-- What a quote leaves in the context, as far as the looks go. -/
theorem quote_leaves (d : Attempt PerpUpG0004.Matcher.entry 2 3) (ok : d.ok) :
    (d.committed.acctOrEmpty (d.key 0)).owner = (d.c.acctOrEmpty (d.key 0)).owner ∧
      (d.committed.acctOrEmpty (d.key 0)).lamports ≠ 0 ∧
      (Context.readBytes (d.committed.acctOrEmpty (d.key 0)).data).lookSlot =
        (Context.readBytes (d.c.acctOrEmpty (d.key 0)).data).lookSlot ∧
      windowIn (Context.readBytes (d.committed.acctOrEmpty (d.key 0)).data) =
        windowIn (Context.readBytes (d.c.acctOrEmpty (d.key 0)).data) ∧
      (Context.readBytes (d.committed.acctOrEmpty (d.key 0)).data).adapter =
        (Context.readBytes (d.c.acctOrEmpty (d.key 0)).data).adapter := by
  obtain ⟨a, _, data, only, _, _, size⟩ := quote_accepted d ok
  have fields := Context.readBytes_set (d.c.acctOrEmpty (d.key 0)).data
    [.header 0, .seq (byteArrayReadU64 d.ix 8), .price a.price, .qty a.qty] (Nat.le_of_eq size.symm)
  rw [← data] at fields
  simp only [List.foldl_cons, List.foldl_nil, Context.Put.apply] at fields
  rw [changed_committed d ok only]
  dsimp only
  rw [fields]
  exact ⟨rfl, only.1, rfl, rfl, rfl⟩

/-- The settings of an Adapter hold its feed. -/
theorem feed_of {a b : Oracle.Rec.Adapter} (same : settings a = settings b) :
    a.feedAccount = b.feedAccount ∧ a.feedOwner = b.feedOwner :=
  ⟨show (settings a).feedAccount = (settings b).feedAccount by rw [same],
    show (settings a).feedOwner = (settings b).feedOwner by rw [same]⟩

theorem look_is (d : Attempt PerpUpG0004.Matcher.entry 3 5) :
    PriceLookOrder.lookSlotOf (d.c.acctOrEmpty (d.key 4)).data = (lookAt d).1 := rfl

/-- **What stands after the checks of a history.** -/
theorem checks_stand (price : p.entrypoint = PerpUpG0004.Price.entry) (adapter : o.entrypoint = Oracle.Adapter.dispatch)
    (notSystem : p.progId ≠ systemProgId) {c₀ : Chain} (fresh : StartsNew p.progId c₀) {k : Pubkey} {c : Chain}
    {es : List TxEntry} {ds : List (Attempt PerpUpG0004.Matcher.entry 3 5)} (checks : Checks m p o c₀ k es c ds)
    (soon : c.slot.toNat < 2 ^ 48) (feeds : ∀ d, ds.head? = some d → Feeds p o d) : Standing m p o c₀ k c ds := by
  induction checks with
  | opened d path call key =>
    subst key
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, slot, _, _, _, _, _, only, _⟩ := init_accepted d call.ok
    have now := changed_committed d call.ok only
    have own : (d.c.acctOrEmpty (d.key 0)).owner = d.pid := by
      obtain ⟨_, _, specs, -⟩ := d.met (fun _ => initHandler) table init_row init_safe init_bounded call.ok (by decide) unique
      exact ((d.sat_record 0 freshSpec rfl rfl rfl rfl (UInt64.le_refl _)).mp (specs _ (List.Mem.head _))).2.2.2.1
    have zero : (Context.readBytes (d.committed.acctOrEmpty (d.key 0)).data).lookSlot = 0 := by
      rw [now]
      exact slot
    refine ⟨by rw [now]; exact own.trans call.pid, by rw [now]; exact only.1, .inl ⟨zero, rfl⟩, .inl ⟨rfl, zero⟩,
      fun _ m => (nomatch m), .nil, ?_⟩
    rw [zero]
    exact Nat.zero_le _
  | @checked es ds d before_ call key ih =>
    subst key
    have to : HistoryPath (Shared m p o) d.c [entryOf d] d.committed := .entry call.step (.nil _)
    have soon' := Nat.lt_of_le_of_lt (slot_mono to) soon
    have first : ∀ e, ds.head? = some e → Feeds p o e := fun e is => feeds e (by
      rw [List.head?_append, is]
      rfl)
    have h := ih soon' first
    obtain ⟨bound, -⟩ := check_records d call.ok
    obtain ⟨own, live, slot, window, kept⟩ := check_leaves d call.ok
    have path := before_.path
    have reached (b : Chain) (at_ : ∃ es, HistoryPath (Shared m p o) c₀ es b) : Reached PerpUpG0004.Price.entry p b := by
      obtain ⟨_, path⟩ := at_
      obtain ⟨fs, path⟩ := of_price path
      exact ⟨price, notSystem, c₀, fs, fresh, path⟩
    -- the Adapter is one, its feed is the price program's, the last look is not later than this one, and the feed is the same
    have now : IsAdapter d.c o.progId (d.key 3) ∧ (adapterOf d).feedOwner = p.progId ∧
        (ctxOf d).lookSlot.toNat ≤ (lookAt d).1.toNat ∧ ∀ e ∈ ds, e.key 4 = (adapterOf d).feedAccount := by
      rcases h.last with ⟨empty, zero⟩ | ⟨b, f⟩
      · subst empty
        obtain ⟨is, owner⟩ := feeds d rfl
        refine ⟨is, owner, ?_, fun _ m => (nomatch m)⟩
        unfold ctxOf
        rw [zero]
        exact Nat.zero_le _
      · obtain ⟨between, since⟩ := f.since
        obtain ⟨_, adapters⟩ := of_adapter since
        obtain ⟨_, prices⟩ := of_price since
        obtain ⟨is, same⟩ := Percolator.Oracles.Proofs.AdapterHistory.settingsStay o b d.c _ _ adapter adapters f.adapter
        obtain ⟨account, owner⟩ := feed_of same
        have at_ : d.key 3 = (Context.readBytes (d.c.acctOrEmpty (d.key 0)).data).adapter := bound.adapter
        have state : adapterOf d = adapterAt d.c (Context.readBytes (d.c.acctOrEmpty (d.key 0)).data).adapter := by
          unfold adapterOf adapterAt
          rw [at_]
        have feedOwner : (adapterOf d).feedOwner = p.progId := by
          rw [state, owner]
          exact f.feedOwner
        have feed : d.key 4 = (adapterAt b (Context.readBytes (d.c.acctOrEmpty (d.key 0)).data).adapter).feedAccount := by
          rw [bound.price, state, account]
        refine ⟨by rw [at_]; exact is, feedOwner, ?_, fun e m => ?_⟩
        · have ofPrice := bound.priceOwner.trans feedOwner
          rw [feed] at ofPrice
          have ordered := PriceLookOrder.look_slot_ordered p (reached b f.before) prices soon'
            (PricePublish.some_of_owned notSystem f.owner) f.owner (PricePublish.some_of_owned notSystem ofPrice) ofPrice
          rw [f.look, ← feed, look_is] at ordered
          exact UInt64.le_iff_toNat_le.mp ordered
        · rw [state, account]
          exact f.one e m
    obtain ⟨is, feedOwner, later, one⟩ := now
    have state : adapterAt d.c (Context.readBytes (d.committed.acctOrEmpty (d.key 0)).data).adapter = adapterOf d := by
      unfold adapterOf adapterAt
      rw [kept, bound.adapter]
    have ofPrice : (d.c.acctOrEmpty (d.key 4)).owner = p.progId := bound.priceOwner.trans feedOwner
    have past := PriceLookOrder.look_slot_past p d.c (reached d.c ⟨_, path⟩) soon' _ _
      (PricePublish.some_of_owned notSystem ofPrice) ofPrice
    rw [look_is] at past
    refine ⟨own.trans h.own, live, ?_, .inr ⟨d.c, ⟨_, path⟩, ⟨_, to⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [looks_snoc]
      exact held_step h.held (lookAt d) later slot window
    · rw [kept, ← bound.adapter]
      exact is
    · rw [state]
      exact feedOwner
    · rw [state, ← bound.price]
      exact ofPrice
    · rw [state, ← bound.price, slot]
      exact look_is d
    · rw [state]
      intro e m
      rcases List.mem_append.mp m with m | m
      · exact one e m
      · rw [List.mem_singleton.mp m]
        exact bound.price
    · rw [slot]
      intro e m
      rcases List.mem_append.mp m with m | m
      · exact Nat.le_trans (h.most e m) later
      · rw [List.mem_singleton.mp m]
        exact Nat.le_refl _
    · refine List.pairwise_append.mpr ⟨h.order, List.pairwise_singleton _ _, fun e m f n => ?_⟩
      rw [List.mem_singleton.mp n]
      exact Nat.le_trans (h.most e m) later
    · rw [slot]
      exact Nat.le_trans (UInt64.le_iff_toNat_le.mp past) (slot_mono to)
  | @elsewhere op n es ds d _ call which away ih =>
    have to : HistoryPath (Shared m p o) d.c [entryOf d] d.committed := .entry call.step (.nil _)
    have h := ih (Nat.lt_of_le_of_lt (slot_mono to) soon) feeds
    by_cases here : d.key 0 = k
    · obtain rfl := away.resolve_right (not_not_intro here)
      obtain rfl : n = 2 := by
        rcases which with ⟨no, _⟩ | ⟨_, is⟩ | ⟨no, _⟩
        · exact absurd no (by decide)
        · exact is
        · exact absurd no (by decide)
      subst here
      obtain ⟨own, live, look, window, kept⟩ := quote_leaves d call.ok
      exact h.later to (own.trans h.own) live look window kept
    · refine h.same to ?_
      have others : d.OnlyChanges [d.key 0] := by
        rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, others⟩ := init_accepted d call.ok
          exact others
        · obtain ⟨_, _, _, _, others, _⟩ := quote_accepted d call.ok
          exact others
        · obtain ⟨_, _, _, others, _⟩ := check_records d call.ok
          exact others
      exact others k fun member => here (List.mem_singleton.mp member).symm
  | @other c c' q es ds _ step ih =>
    have to : HistoryPath (Shared m p o) c [.other q] c' := .entry step (.nil _)
    have h := ih (Nat.lt_of_le_of_lt (slot_mono to) soon) feeds
    cases step.1 with
    | other notOurs rules _ =>
      have there := PricePublish.some_of_live h.live
      obtain ⟨lam, more, get⟩ := rules.ownerRule k _ there fun same => notOurs (same.symm.trans h.own)
      have now : c'.acctOrEmpty k = { c.acctOrEmpty k with lamports := lam } := by
        simp only [Chain.acctOrEmpty, get]
      refine h.later to (by rw [now]; exact h.own) (by
        rw [now]
        intro none_
        refine h.live (UInt64.toNat_inj.mp ?_)
        change lam = 0 at none_
        rw [none_] at more
        exact Nat.le_zero.mp more) (by rw [now]) (by rw [now]) (by rw [now])
  | @reap c es ds _ ih =>
    have h := ih soon feeds
    exact h.same (.reap (.nil _)) (Percolator.Oracles.Proofs.AdapterHistory.reaped h.live)
  | @time c c' es ds _ slot accts ih =>
    have h := ih (Nat.lt_of_le_of_lt slot soon) feeds
    exact h.same (.time slot accts (.nil _)) (by simp only [Chain.acctOrEmpty, accts])

/-- **The looks of a pool's checks come in order.** All checks of a context read one price account, and the slot of the look
that each found is that of the one before or a later one. So after a look with a slot none is without. -/
theorem looks_ordered (price : p.entrypoint = PerpUpG0004.Price.entry) (adapter : o.entrypoint = Oracle.Adapter.dispatch)
    (notSystem : p.progId ≠ systemProgId) {c₀ : Chain} (fresh : StartsNew p.progId c₀) {k : Pubkey} {c : Chain}
    {es : List TxEntry} {ds : List (Attempt PerpUpG0004.Matcher.entry 3 5)} (checks : Checks m p o c₀ k es c ds)
    (soon : c.slot.toNat < 2 ^ 48) (feeds : ∀ d, ds.head? = some d → Feeds p o d) :
    (∀ d ∈ ds, ∀ e ∈ ds, d.key 4 = e.key 4) ∧ ds.Pairwise fun d e => (lookAt d).1.toNat ≤ (lookAt e).1.toNat := by
  have h := checks_stand price adapter notSystem fresh checks soon feeds
  refine ⟨?_, h.order⟩
  rcases h.last with ⟨empty, _⟩ | ⟨b, f⟩
  · subst empty
    exact fun _ m => (nomatch m)
  · exact fun d m e n => (f.one d m).trans (f.one e n).symm

/-- **What counts of a pool's window after any history.** Take any instructions of any programs since the price program was
deployed, and the checks `ds` of the context `k` among them. At any slot `now` from there on, what counts are exactly the
highest and the lowest recorded price of the looks that these checks found in the bucket of `now` and in the one before.

Assumed: at the first check the context's Adapter account is one of the Adapter program and its feed is one of the price
program. That the looks have a slot and come in its order is not assumed: it follows. The slots are below 2^48. -/
theorem checks_counted (price : p.entrypoint = PerpUpG0004.Price.entry) (adapter : o.entrypoint = Oracle.Adapter.dispatch)
    (notSystem : p.progId ≠ systemProgId) {c₀ : Chain} (fresh : StartsNew p.progId c₀) {k : Pubkey} {c : Chain}
    {es : List TxEntry} {ds : List (Attempt PerpUpG0004.Matcher.entry 3 5)} (checks : Checks m p o c₀ k es c ds)
    (soon : c.slot.toNat < 2 ^ 48) (feeds : ∀ d, ds.head? = some d → Feeds p o d) (now : UInt64)
    (since : c.slot.toNat ≤ now.toNat) :
    counted (windowOf (c.acctOrEmpty k).data) (Context.readBytes (c.acctOrEmpty k).data).lookSlot now =
      (highest (priced (looksOf ds) fun b => decide (b = bucketOf now) || decide (b + 1 = bucketOf now)),
        lowest (priced (looksOf ds) fun b => decide (b = bucketOf now) || decide (b + 1 = bucketOf now))) := by
  have h := checks_stand price adapter notSystem fresh checks soon feeds
  rcases h.held with ⟨zero, empty⟩ | ⟨_, held⟩
  · rw [silent_window _ _ _ (.inl zero), empty]
    rfl
  · exact counted_held _ _ held now fun l m => Nat.le_trans (held.earlier l m) (Nat.le_trans h.past since)

/-! ### Every context has its checks -/

/-- A context of the program: there, of the program, and opened. -/
structure Opened (m : Deployment) (c : Chain) (k : Pubkey) : Prop where
  own : (c.acctOrEmpty k).owner = m.progId
  marker : byteArrayReadU32 (c.acctOrEmpty k).data 0 = Context.marker

theorem zero_mark {a : ByteArray} (zero : ∀ i, i < a.size → byteArrayRead a i = 0) : byteArrayReadU32 a 0 ≠ Context.marker := by
  have one (j : Nat) : byteArrayRead a j = 0 := by
    by_cases h : j < a.size
    · exact zero j h
    · unfold byteArrayRead
      rw [dite_eq_right h]
  unfold byteArrayReadU32
  rw [one, one, one, one]
  decide

/-- One instruction of the Matcher more. -/
theorem checks_ours (is : m.entrypoint = PerpUpG0004.Matcher.entry) {c₀ c c' : Chain} {es : List TxEntry}
    (path : HistoryPath (Shared m p o) c₀ es c) {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {calls : List CpiCall} (step : Shared m p o c (.ours ms sg ix calls) c') {k : Pubkey}
    (before_ : Opened m c k → ∃ ds, Checks m p o c₀ k es c ds) (there : Opened m c' k) :
    ∃ ds, Checks m p o c₀ k (es ++ [.ours ms sg ix calls]) c' ds := by
  obtain ⟨some_, which⟩ := known_call is step.1
  have away {op : UInt8} {n : Nat} (d : Attempt PerpUpG0004.Matcher.entry op (n + 1)) (at_ : d.c = c) (to : d.committed = c')
      (others : d.OnlyChanges [d.key 0]) (ne : d.key 0 ≠ k) : ∃ ds, Checks m p o c₀ k es c ds := by
    have kept := others k fun member => ne (List.mem_singleton.mp member).symm
    rw [at_, to] at kept
    exact before_ ⟨kept ▸ there.own, kept ▸ there.marker⟩
  rcases which with ⟨op, count⟩ | ⟨op, count⟩ | ⟨op, count⟩
  · have call := Attempt.ofStepAt step.1 ⟨some_, op⟩ (Nat.le_of_eq count.symm)
    rw [is] at call
    obtain ⟨d, rfl, pid, rfl, rfl, rfl, ok, rfl, rfl⟩ := call
    by_cases here : d.key 0 = k
    · exact ⟨_, .opened d path ⟨pid, step, ok⟩ here⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, others⟩ := init_accepted d ok
      obtain ⟨ds, checks⟩ := away d rfl rfl others here
      exact ⟨ds, .elsewhere d checks ⟨pid, step, ok⟩ (.inl ⟨rfl, rfl⟩) (.inr here)⟩
  · have call := Attempt.ofStepAt step.1 ⟨some_, op⟩ (Nat.le_of_eq count.symm)
    rw [is] at call
    obtain ⟨d, rfl, pid, rfl, rfl, rfl, ok, rfl, rfl⟩ := call
    obtain ⟨_, _, _, _, others, _⟩ := quote_accepted d ok
    have old : ∃ ds, Checks m p o c₀ k es d.c ds := by
      by_cases here : d.key 0 = k
      · obtain ⟨own, _, marker⟩ := quote_context d ok
        exact before_ ⟨here ▸ own.trans pid, here ▸ marker⟩
      · exact away d rfl rfl others here
    obtain ⟨ds, checks⟩ := old
    exact ⟨ds, .elsewhere d checks ⟨pid, step, ok⟩ (.inr (.inl ⟨rfl, rfl⟩)) (.inl rfl)⟩
  · have call := Attempt.ofStepAt step.1 ⟨some_, op⟩ (Nat.le_of_eq count.symm)
    rw [is] at call
    obtain ⟨d, rfl, pid, rfl, rfl, rfl, ok, rfl, rfl⟩ := call
    by_cases here : d.key 0 = k
    · obtain ⟨own, _, marker⟩ := check_context d ok
      obtain ⟨ds, checks⟩ := before_ ⟨here ▸ own.trans pid, here ▸ marker⟩
      exact ⟨_, .checked d checks ⟨pid, step, ok⟩ here⟩
    · obtain ⟨_, _, _, others, _⟩ := check_records d ok
      obtain ⟨ds, checks⟩ := away d rfl rfl others here
      exact ⟨ds, .elsewhere d checks ⟨pid, step, ok⟩ (.inr (.inr ⟨rfl, rfl⟩)) (.inr here)⟩

/-- **Every context has its checks.** Whatever instructions `es` led to `c`, a context there was opened by one of them, and
`Checks` lists the `CheckMark`s of it since. -/
theorem has_checks (is : m.entrypoint = PerpUpG0004.Matcher.entry) (notSystem : m.progId ≠ systemProgId) {c₀ c : Chain}
    (fresh : StartsNew m.progId c₀) {es : List TxEntry} (path : HistoryPath (Shared m p o) c₀ es c) (k : Pubkey)
    (there : Opened m c k) : ∃ ds, Checks m p o c₀ k es c ds := by
  suffices carry : ∀ {b : Chain} {pre es : List TxEntry}, HistoryPath (Shared m p o) c₀ pre b →
      HistoryPath (Shared m p o) b es c → (Opened m b k → ∃ ds, Checks m p o c₀ k pre b ds) →
      ∃ ds, Checks m p o c₀ k (pre ++ es) c ds from
    carry (pre := []) (.nil _) path fun none_ => absurd none_.own (fresh.unowned k)
  clear path
  intro b pre es first path
  induction path generalizing pre with
  | nil =>
    intro known
    rw [List.append_nil]
    exact known there
  | @entry b b' _ e es step _ ih =>
    intro known
    have next : Opened m b' k → ∃ ds, Checks m p o c₀ k (pre ++ [e]) b' ds := by
      intro there
      cases e with
      | ours ms sg ix calls => exact checks_ours is first step known there
      | other q =>
        cases step.1 with
        | other notOurs rules _ =>
          have get := PricePublish.some_of_owned notSystem there.own
          have old : ∃ old, b.accts k = some old ∧ old.owner = m.progId := by
            refine Decidable.byContradiction fun none_ => ?_
            refine zero_mark (rules.assignZeroInit m.progId k _ (fun same => notOurs same.symm) ?_ get there.own) there.marker
            cases had : b.accts k with
            | none => exact .inl rfl
            | some old => exact .inr ⟨old, rfl, fun own => none_ ⟨old, had, own⟩⟩
          obtain ⟨old, had, own⟩ := old
          obtain ⟨lam, _, now⟩ := rules.ownerRule k old had fun same => notOurs (same.symm.trans own)
          have marker := there.marker
          simp only [Chain.acctOrEmpty, now] at marker
          obtain ⟨ds, checks⟩ := known ⟨by simp only [Chain.acctOrEmpty, had]; exact own,
            by simp only [Chain.acctOrEmpty, had]; exact marker⟩
          exact ⟨ds, .other checks step⟩
    have done := ih there (first.append (.entry step (.nil _))) next
    rw [List.append_assoc] at done
    exact done
  | @reap b _ _ _ ih =>
    intro known
    have next := first.append (.reap (.nil _))
    rw [List.append_nil] at next
    refine ih there next fun there => ?_
    have old := (reapZeroLamportAccounts_accts_some.mp (PricePublish.some_of_owned notSystem there.own)).1
    have same : b.acctOrEmpty k = (reapZeroLamportAccounts b).acctOrEmpty k := by
      rw [Chain.acctOrEmpty, old]
    obtain ⟨ds, checks⟩ := known ⟨by rw [same]; exact there.own, by rw [same]; exact there.marker⟩
    exact ⟨ds, .reap checks⟩
  | @time b b' _ _ slot accts _ ih =>
    intro known
    have next := first.append (.time slot accts (.nil _))
    rw [List.append_nil] at next
    refine ih there next fun there => ?_
    have same : b'.acctOrEmpty k = b.acctOrEmpty k := by simp only [Chain.acctOrEmpty, accts]
    obtain ⟨ds, checks⟩ := known ⟨by rw [← same]; exact there.own, by rw [← same]; exact there.marker⟩
    exact ⟨ds, .time checks slot accts⟩

/-! ### The settings since `Init` -/

/-- The context `x` has the settings that the data `ix` of an `Init` name. -/
structure Named (ix : ByteArray) (x : Context) : Prop where
  portfolio : x.portfolio = byteArrayReadPubkey ix 8
  marketId : x.marketId = byteArrayReadU64 ix 40
  depth : x.depth = byteArrayReadU64 ix 48
  halfSpread : x.halfSpread = byteArrayReadU64 ix 56
  skew : x.skew = byteArrayReadU64 ix 64
  slope : x.slope = byteArrayReadU64 ix 72
  maxOi : x.maxOi = byteArrayReadU64 ix 80
  baseCapacity : x.baseCapacity = byteArrayReadU64 ix 88
  adapter : x.adapter = byteArrayReadPubkey ix 96

theorem check_names (d : Attempt PerpUpG0004.Matcher.entry 3 5) (ok : d.ok) {ix : ByteArray} (h : Named ix (ctxOf d)) :
    Named ix (Context.readBytes (d.committed.acctOrEmpty (d.key 0)).data) := by
  obtain ⟨-, ⟨_, -, -, wrote⟩, only, -, -⟩ := check_records d ok
  rw [changed_committed d ok only]
  dsimp only
  rcases wrote with ⟨_, new⟩ | ⟨_, new⟩ <;>
    (rw [new]; exact ⟨h.portfolio, h.marketId, h.depth, h.halfSpread, h.skew, h.slope, h.maxOi, h.baseCapacity, h.adapter⟩)

theorem quote_names (d : Attempt PerpUpG0004.Matcher.entry 2 3) (ok : d.ok) {ix : ByteArray}
    (h : Named ix (Context.readBytes (d.c.acctOrEmpty (d.key 0)).data)) :
    Named ix (Context.readBytes (d.committed.acctOrEmpty (d.key 0)).data) := by
  obtain ⟨a, _, data, only, _, _, size⟩ := quote_accepted d ok
  have fields := Context.readBytes_set (d.c.acctOrEmpty (d.key 0)).data
    [.header 0, .seq (byteArrayReadU64 d.ix 8), .price a.price, .qty a.qty] (Nat.le_of_eq size.symm)
  rw [← data] at fields
  simp only [List.foldl_cons, List.foldl_nil, Context.Put.apply] at fields
  rw [changed_committed d ok only]
  dsimp only
  rw [fields]
  exact ⟨h.portfolio, h.marketId, h.depth, h.halfSpread, h.skew, h.slope, h.maxOi, h.baseCapacity, h.adapter⟩

/-- **A pool's settings stay as its `Init` named them**, after any history: whatever instructions of whatever programs ran, one
accepted `Init` among them opened the context `k`, and pool account, market, Adapter and the six numbers of the rule are those in
its data. With `has_checks` this is so for every context of the program. -/
theorem settings_from_init {c₀ c : Chain} {k : Pubkey} {es : List TxEntry}
    {ds : List (Attempt PerpUpG0004.Matcher.entry 3 5)} (checks : Checks m p o c₀ k es c ds) :
    ∃ d : Attempt PerpUpG0004.Matcher.entry 0 1, Called m p o d ∧ d.key 0 = k ∧ entryOf d ∈ es ∧
      Named d.ix (Context.readBytes (c.acctOrEmpty k).data) := by
  suffices all : (c.acctOrEmpty k).owner = m.progId ∧ (c.acctOrEmpty k).lamports ≠ 0 ∧
      ∃ d : Attempt PerpUpG0004.Matcher.entry 0 1, Called m p o d ∧ d.key 0 = k ∧ entryOf d ∈ es ∧
        Named d.ix (Context.readBytes (c.acctOrEmpty k).data) from all.2.2
  induction checks with
  | opened d path call key =>
    subst key
    obtain ⟨_, _, _, _, portfolio, marketId, _, depth, halfSpread, skew, slope, maxOi, baseCapacity, adapter,
      _, _, _, _, _, _, _, _, _, _, only, _⟩ := init_accepted d call.ok
    have now := changed_committed d call.ok only
    have own : (d.c.acctOrEmpty (d.key 0)).owner = d.pid := by
      obtain ⟨_, _, specs, -⟩ := d.met (fun _ => initHandler) table init_row init_safe init_bounded call.ok (by decide) unique
      exact ((d.sat_record 0 freshSpec rfl rfl rfl rfl (UInt64.le_refl _)).mp (specs _ (List.Mem.head _))).2.2.2.1
    refine ⟨by rw [now]; exact own.trans call.pid, by rw [now]; exact only.1, d, call, rfl,
      List.mem_append_right _ (List.Mem.head _), ?_⟩
    rw [now]
    exact ⟨portfolio, marketId, depth, halfSpread, skew, slope, maxOi, baseCapacity, adapter⟩
  | @checked es ds d _ call key ih =>
    subst key
    obtain ⟨own, _, i, opened, at_, member, named⟩ := ih
    obtain ⟨own', live, -⟩ := check_leaves d call.ok
    exact ⟨own'.trans own, live, i, opened, at_, List.mem_append_left _ member, check_names d call.ok named⟩
  | @elsewhere op n es ds d _ call which away ih =>
    obtain ⟨own, live, i, opened, at_, member, named⟩ := ih
    by_cases here : d.key 0 = k
    · obtain rfl := away.resolve_right (not_not_intro here)
      obtain rfl : n = 2 := by
        rcases which with ⟨no, _⟩ | ⟨_, is⟩ | ⟨no, _⟩
        · exact absurd no (by decide)
        · exact is
        · exact absurd no (by decide)
      subst here
      obtain ⟨own', live', -⟩ := quote_leaves d call.ok
      exact ⟨own'.trans own, live', i, opened, at_, List.mem_append_left _ member, quote_names d call.ok named⟩
    · have others : d.OnlyChanges [d.key 0] := by
        rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, others⟩ := init_accepted d call.ok
          exact others
        · obtain ⟨_, _, _, _, others, _⟩ := quote_accepted d call.ok
          exact others
        · obtain ⟨_, _, _, others, _⟩ := check_records d call.ok
          exact others
      rw [others k fun member => here (List.mem_singleton.mp member).symm]
      exact ⟨own, live, i, opened, at_, List.mem_append_left _ member, named⟩
  | @other c c' q es ds _ step ih =>
    obtain ⟨own, live, i, opened, at_, member, named⟩ := ih
    cases step.1 with
    | other notOurs rules _ =>
      obtain ⟨lam, more, get⟩ := rules.ownerRule k _ (PricePublish.some_of_live live) fun same => notOurs (same.symm.trans own)
      have now : c'.acctOrEmpty k = { c.acctOrEmpty k with lamports := lam } := by
        simp only [Chain.acctOrEmpty, get]
      rw [now]
      refine ⟨own, fun none_ => live (UInt64.toNat_inj.mp ?_), i, opened, at_, List.mem_append_left _ member, named⟩
      change lam = 0 at none_
      rw [none_] at more
      exact Nat.le_zero.mp more
  | reap _ ih =>
    rw [Percolator.Oracles.Proofs.AdapterHistory.reaped ih.2.1]
    exact ih
  | @time c c' _ _ _ _ accts ih =>
    rw [show c'.acctOrEmpty k = c.acctOrEmpty k by simp only [Chain.acctOrEmpty, accts]]
    exact ih

end
end PerpUpG0004.Matcher.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "PerpUpG0004.Matcher.Proofs."
