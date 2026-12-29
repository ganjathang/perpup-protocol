-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import LeanSVM.Verify.ExampleHistory
import PerpUpG0004.PriceSamples

/-!
# When a price is published

`publication`: which look publishes, what it writes, and that every other look leaves the published fields alone.
`published_means`: what the seeding and the run that it asks for say about the looks that the account has had.
-/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)

namespace PerpUpG0004.PricePublish
open PerpUpG0004.Price PerpUpG0004.PriceRuns PerpUpG0004.PriceStep PerpUpG0004.PriceSources PerpUpG0004.PriceFields
open PerpUpG0004.PriceInit PerpUpG0004.PriceBound PerpUpG0004.PriceCap PerpUpG0004.PriceWord PerpUpG0004.PriceHistory
open PerpUpG0004.PriceLooks PerpUpG0004.PriceSamples

/-- The published fields: price, confidence, publish time and the three slots. -/
def Published (s : State) (price conf time slot : UInt64) : Prop :=
  s.price = price ∧ s.conf = conf ∧ s.publishTime = time ∧ s.postedSlot = slot ∧ s.obsSlot = slot ∧ s.signedSlot = slot

section
variable {op : UInt8} {n : Nat} {d : Attempt entry op (n + 1)} {x : Looked} {r : Price.Step} {most low high : UInt64}

theorem LookCall.seeded_after (h : LookCall d x r most low high) :
    seededIn (after d) = seededAfter (before d) x.spot d.c.slot d.c.unixTimestamp most ∧
      runIn (after d) = runAfter (before d) x.spot d.c.slot d.c.unixTimestamp most := by
  rw [h.state_after]
  exact ⟨(word_after h.looks).1, (word_after h.looks).2.1⟩

/-- **Publication.** A look publishes if and only if it is a sample, the account is seeded after it, and the run after it
has at least `nMin` samples. Then the price is the new `M`, the publish time and the slots are the clock's, and the
confidence is that of `confidence_is`. Any other look leaves all six fields as they were. -/
theorem publication (h : LookCall d x r most low high) :
    (Rested (before d) d.c.slot d.c.unixTimestamp ∧ seededIn (after d) = 1 ∧
        low16 (before d).counts ≤ runIn (after d) →
      Published (after d) (after d).mark (confidence (distance x.spot (after d).mark) low high) d.c.unixTimestamp
        d.c.slot) ∧
    (¬ (Rested (before d) d.c.slot d.c.unixTimestamp ∧ seededIn (after d) = 1 ∧
        low16 (before d).counts ≤ runIn (after d)) →
      Published (after d) (before d).price (before d).conf (before d).publishTime (before d).postedSlot) := by
  have looks := h.looks
  obtain ⟨seeded, run⟩ := LookCall.seeded_after h
  have bit := h.sound_after.seeded
  have sample := sample_iff (time := d.c.unixTimestamp) h.sound.past
  have iff := publishes_iff (sampleAt (before d) d.c.slot d.c.unixTimestamp)
    (seededAfter (before d) x.spot d.c.slot d.c.unixTimestamp most)
    (runAfter (before d) x.spot d.c.slot d.c.unixTimestamp most) (low16 (before d).counts)
  rw [← seeded, ← run, sample] at iff
  have at_ : publishesAt (before d) x.spot d.c.slot d.c.unixTimestamp most =
      publishes (sampleAt (before d) d.c.slot d.c.unixTimestamp) (seededIn (after d)) (runIn (after d))
        (low16 (before d).counts) := by
    rw [seeded, run]
    rfl
  constructor
  · rintro ⟨rest, one, enough⟩
    have yes := iff.mpr ⟨rest, by rw [one]; decide, enough⟩
    rw [← at_] at yes
    rw [h.state_after]
    exact ⟨looks.price.trans (by rw [yes]; rfl), looks.conf.trans (by rw [yes]; rfl),
      looks.publishTime.trans (by rw [yes]; rfl), looks.postedSlot.trans (by rw [yes]; rfl),
      looks.obsSlot.trans (by rw [yes]; rfl), looks.signedSlot.trans (by rw [yes]; rfl)⟩
  · intro not_
    have no : (publishesAt (before d) x.spot d.c.slot d.c.unixTimestamp most != 0) = false := by
      rw [at_]
      refine Bool.eq_false_iff.mpr fun yes => not_ ?_
      obtain ⟨rest, some_, enough⟩ := iff.mp yes
      exact ⟨rest, bit.resolve_left some_, enough⟩
    rw [h.state_after]
    exact ⟨looks.price.trans (by rw [no]; rfl), looks.conf.trans (by rw [no]; rfl),
      looks.publishTime.trans (by rw [no]; rfl), looks.postedSlot.trans (by rw [no]; rfl),
      (looks.obsSlot.trans (by rw [no]; rfl)).trans h.sound.posted.2.1,
      (looks.signedSlot.trans (by rw [no]; rfl)).trans h.sound.posted.2.2⟩

end

/-! ### What the seeding and the run say about the looks before -/

/-- The kinds of a look: after a silence, one that waits, a sample that the cap cut, a sample that it did not cut. -/
inductive Kind
  | silence | waits | cut | clean

def kindOf (s : State) (spot slot time most : UInt64) : Kind :=
  if staleAt s slot ≠ 0 then .silence
  else if sampleAt s slot time = 0 then .waits
  else if clamp (valueOf s spot) s.mark most = valueOf s spot then .clean else .cut

/-- The samples since the last silence, from the kinds of all looks, the latest first. -/
def samples : List Kind → Nat
  | [] => 0
  | .silence :: _ => 0
  | .waits :: rest => samples rest
  | .cut :: rest => samples rest + 1
  | .clean :: rest => samples rest + 1

/-- The samples in a row that the cap did not cut, since the last silence or cut. -/
def cleans : List Kind → Nat
  | [] => 0
  | .silence :: _ => 0
  | .waits :: rest => cleans rest
  | .cut :: _ => 0
  | .clean :: rest => cleans rest + 1

/-- What the words of the state say about the looks. -/
structure Counted (s : State) (kinds : List Kind) : Prop where
  params : paramsFit ⟨s.timing, s.counts⟩ = true
  run : (runIn s).toNat ≤ samples kinds
  seeding : seededIn s = 0 → (runIn s).toNat ≤ cleans kinds
  seeded : seededIn s ≠ 0 → ∃ later earlier, kinds = later ++ earlier ∧ (second16 s.counts).toNat ≤ cleans earlier

theorem next_le (run : UInt64) (seeded moved v : UInt64) :
    (nextRun run seeded moved v).toNat ≤ run.toNat + 1 := by
  unfold nextRun
  split
  · exact Nat.zero_le _
  · split
    · next h =>
      have := UInt64.le_iff_toNat_le.mp h
      omega
    · rw [UInt64.toNat_add]
      exact Nat.mod_le _ _

theorem nowSeeded_from {seeded sample run nInit : UInt64} (h : nowSeeded seeded sample run nInit ≠ 0) :
    seeded ≠ 0 ∨ nInit ≤ run := by
  unfold nowSeeded at h
  split at h
  · next yes => exact .inl (bne_iff_ne.mp yes)
  · split at h
    · next yes =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at yes
      exact .inr yes.2
    · exact absurd rfl h

/-- A look adds at most one sample to the run, and none to an unseeded run that the cap cut or a silence ended. -/
theorem run_counts {s : State} {kinds : List Kind} (spot slot time most : UInt64)
    (run : (runIn s).toNat ≤ samples kinds) (seeding : seededIn s = 0 → (runIn s).toNat ≤ cleans kinds) :
    (runAfter s spot slot time most).toNat ≤ samples (kindOf s spot slot time most :: kinds) ∧
      (seededIn s = 0 → (runAfter s spot slot time most).toNat ≤ cleans (kindOf s spot slot time most :: kinds)) := by
  unfold runAfter kindOf
  by_cases stale : staleAt s slot = 0
  · rw [ite_eq_right (not_not_intro stale), show (staleAt s slot != 0) = false by rw [stale]; rfl]
    by_cases sample : sampleAt s slot time = 0
    · rw [ite_eq_left sample, show (sampleAt s slot time != 0) = false by rw [sample]; rfl]
      exact ⟨run, seeding⟩
    · rw [ite_eq_right sample, show (sampleAt s slot time != 0) = true from bne_iff_ne.mpr sample]
      have next := next_le (runIn s) (seededIn s) (clamp (valueOf s spot) s.mark most) (valueOf s spot)
      change (nextRun _ _ _ _).toNat ≤ _ ∧ (_ → (nextRun _ _ _ _).toNat ≤ _)
      split
      · exact ⟨Nat.le_trans next (Nat.succ_le_succ run),
          fun none => Nat.le_trans next (Nat.succ_le_succ (seeding none))⟩
      · next cut =>
        refine ⟨Nat.le_trans next (Nat.succ_le_succ run), fun none => ?_⟩
        unfold nextRun
        rw [none, show ((0 : UInt64) == 0 && clamp (valueOf s spot) s.mark most != valueOf s spot) = true from
          bne_iff_ne.mpr cut]
        exact Nat.zero_le _
  · rw [ite_eq_left stale, show (staleAt s slot != 0) = true from bne_iff_ne.mpr stale]
    exact ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩

theorem counted_look {s after : State} {spot slot time most : UInt64} {kinds : List Kind} (h : Counted s kinds)
    (seeded_is : seededIn after = seededAfter s spot slot time most)
    (run_is : runIn after = runAfter s spot slot time most) (timing : after.timing = s.timing)
    (counts : after.counts = s.counts) : Counted after (kindOf s spot slot time most :: kinds) := by
  obtain ⟨run, seeding⟩ := run_counts spot slot time most h.run h.seeding
  refine ⟨by rw [timing, counts]; exact h.params, by rw [run_is]; exact run, fun none => ?_, fun some_ => ?_⟩
  · rw [run_is]
    rw [seeded_is] at none
    refine seeding (Decidable.byContradiction fun before => ?_)
    rw [seeded_stays _ _ _ _ before] at none
    exact absurd none (by decide)
  · rw [counts]
    by_cases before : seededIn s = 0
    · rw [seeded_is] at some_
      have enough := (nowSeeded_from some_).resolve_left (not_not_intro before)
      exact ⟨[], _, rfl, Nat.le_trans (UInt64.le_iff_toNat_le.mp enough) (seeding before)⟩
    · obtain ⟨later, earlier, is, enough⟩ := h.seeded before
      exact ⟨_ :: later, earlier, by rw [is]; rfl, enough⟩

/-! ### The looks of a history -/

/-- The entry that a call leaves in the history: its accounts, signers, data and calls. -/
def entryOf {op : UInt8} {n : Nat} (d : Attempt entry op n) : TxEntry := .ours d.metas d.sg d.ix d.calls

/-- `Past dep c₀ k es c kinds`: `es` are the instructions that ran from `c₀` to `c`, in order, and `kinds` are the looks
at the price account `k` among them since its `Init`, the latest first. Every step of the history is one of these:

* `opened`: `Init` or `InitHop` opened `k`, and the list starts.
* `looked`: a `Refresh` or `RefreshHop` of `k`, and its kind is added.
* `elsewhere`, `other`, `reap`, `time`: a call of this program for another price account, an instruction of another
  program, the end of a transaction, time. Nothing is added. -/
inductive Past (dep : Deployment) (c₀ : Chain) (k : Pubkey) : List TxEntry → Chain → List Kind → Prop
  | opened {op : UInt8} {n : Nat} {es : List TxEntry} (d : Attempt entry op (n + 1)) : op = 0 ∧ n = 6 ∨ op = 1 ∧ n = 10 →
      HistoryPath (EntryStep dep) c₀ es d.c → Stepped dep d → d.ok → d.key 0 = k →
      Past dep c₀ k (es ++ [entryOf d]) d.committed []
  | looked {op : UInt8} {n : Nat} {es : List TxEntry} {kinds : List Kind} (d : Attempt entry op (n + 1)) {x : Looked}
      {r : Price.Step} {most low high : UInt64} : Past dep c₀ k es d.c kinds → op = 2 ∧ n = 5 ∨ op = 3 ∧ n = 9 →
      Stepped dep d → d.ok → d.key 0 = k → LookCall d x r most low high →
      Past dep c₀ k (es ++ [entryOf d]) d.committed
        (kindOf (before d) x.spot d.c.slot d.c.unixTimestamp most :: kinds)
  | elsewhere {op : UInt8} {n : Nat} {es : List TxEntry} {kinds : List Kind} (d : Attempt entry op (n + 1)) :
      Past dep c₀ k es d.c kinds → op ≤ 5 → n = others op → Stepped dep d → d.ok → d.key 0 ≠ k →
      Past dep c₀ k (es ++ [entryOf d]) d.committed kinds
  | other {c c' : Chain} {p : Pubkey} {es : List TxEntry} {kinds : List Kind} : Past dep c₀ k es c kinds →
      EntryStep dep c (.other p) c' → Past dep c₀ k (es ++ [.other p]) c' kinds
  | reap {c : Chain} {es : List TxEntry} {kinds : List Kind} : Past dep c₀ k es c kinds →
      Past dep c₀ k es (reapZeroLamportAccounts c) kinds
  | time {c c' : Chain} {es : List TxEntry} {kinds : List Kind} : Past dep c₀ k es c kinds →
      c.slot.toNat ≤ c'.slot.toNat → c'.accts = c.accts → Past dep c₀ k es c' kinds

/-- The price account of a pool: there, of the program, opened and not of a Pyth source. -/
structure PoolAccount (dep : Deployment) (c : Chain) (k : Pubkey) (a : ChainAcct) : Prop where
  get : c.accts k = some a
  own : a.owner = dep.progId
  opened : Opened a.data
  pool : byteArrayRead a.data 8 ≠ 2

theorem some_of_live {c : Chain} {k : Pubkey} (live : (c.acctOrEmpty k).lamports ≠ 0) :
    c.accts k = some (c.acctOrEmpty k) := by
  cases found : c.accts k with
  | none => exact absurd (by simp only [Chain.acctOrEmpty, found]) live
  | some a => simp only [Chain.acctOrEmpty, found]

theorem some_of_owned {dep : Deployment} (notSystem : dep.progId ≠ systemProgId) {c : Chain} {k : Pubkey}
    (own : (c.acctOrEmpty k).owner = dep.progId) : c.accts k = some (c.acctOrEmpty k) := by
  cases found : c.accts k with
  | none =>
    simp only [Chain.acctOrEmpty, found] at own
    exact absurd own.symm notSystem
  | some a => simp only [Chain.acctOrEmpty, found]

/-- What a call of the program for `k` leaves there. -/
theorem left_there {dep : Deployment} {op : UInt8} {n : Nat} {d : Attempt entry op (n + 1)} {words : Contract.Words}
    (one : ChangesOne d words) (pid : d.pid = dep.progId) :
    d.committed.accts (d.key 0) = some (d.committed.acctOrEmpty (d.key 0)) ∧
      (d.committed.acctOrEmpty (d.key 0)).owner = dep.progId ∧
      (d.committed.acctOrEmpty (d.key 0)).lamports ≠ 0 ∧
      (d.committed.acctOrEmpty (d.key 0)).data = newData d 0 := by
  have whole := one.itself
  have live : (d.committed.acctOrEmpty (d.key 0)).lamports ≠ 0 := by
    rw [whole]
    exact one.live
  refine ⟨some_of_live live, ?_, live, ?_⟩
  · rw [whole]
    exact one.owner.trans pid
  · unfold newData
    rw [one.after]

theorem opened_state {op : UInt8} {n : Nat} (d : Attempt entry op (n + 1)) (is : op = 0 ∧ n = 6 ∨ op = 1 ∧ n = 10)
    (ok : d.ok) : ∃ words, ChangesOne d words ∧ byteArrayReadU32 (dataOf d 0) 0 = 0 ∧ Opened (newData d 0) ∧
      byteArrayRead (newData d 0) 8 ≠ 2 ∧
      ((∀ i, i < (dataOf d 0).size → byteArrayRead (dataOf d 0) i = 0) → Counted (stateOf (newData d 0)) []) := by
  have counted {b : Bound} {x : Looked} (size : (dataOf d 0).size = 304) (kind : b.kind = 0 ∨ b.kind = 1)
      (few : b.flags = 0 ∨ b.flags = 1 ∨ b.flags = 2 ∨ b.flags = 3)
      (exponent : exponentFits b.dec (biasedWord b.unitByte) = true) (params : paramsFit b.params = true)
      (spot : priceFits x.spot = true) (data : newData d 0 =
        applyWordsBytes (dataOf d 0) (initWrites d.c.slot d.c.unixTimestamp { b with look := x }).words)
      (zero : ∀ i, i < (dataOf d 0).size → byteArrayRead (dataOf d 0) i = 0) : Counted (stateOf (newData d 0)) [] := by
    obtain ⟨sound, run, seeded⟩ := sound_after_init size zero d.c.slot d.c.unixTimestamp { b with look := x } kind few
      exponent params spot
    rw [data]
    exact ⟨sound.params, by rw [run]; exact Nat.zero_le _, fun _ => by rw [run]; exact Nat.zero_le _,
      fun some_ => absurd seeded some_⟩
  rcases is with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨words, -, one⟩ := changes_one_account (op := 0) (by decide) d ok
    obtain ⟨b, p, x, blank, kind, pool, _, fits, data, _, names⟩ := init_binds d ok
    refine ⟨words, one, blank.2, ⟨names.size, names.marker⟩, by rw [names.kind]; decide, ?_⟩
    exact counted one.size (.inl kind) (pool.sides.elim (fun h => .inl h.1) fun h => .inr (.inl h.1)) pool.exponent
      pool.asked.fit fits data
  · obtain ⟨words, -, one⟩ := changes_one_account (op := 1) (by decide) d ok
    obtain ⟨b, p, q, x, _, _, blank, kind, pool, _, sides, flags, _, _, _, fits, data, names⟩ := initHop_binds d ok
    refine ⟨words, one, blank.2, ⟨names.size, names.marker⟩, by rw [names.kind]; decide, ?_⟩
    exact counted one.size (.inr kind) (hop_flags pool.sides sides flags) pool.exponent pool.asked.fit fits data

theorem looked_one {op : UInt8} {n : Nat} (d : Attempt entry op (n + 1)) (is : op = 2 ∧ n = 5 ∨ op = 3 ∧ n = 9)
    (ok : d.ok) : ∃ words, ChangesOne d words := by
  rcases is with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨words, -, one⟩ := changes_one_account (op := 2) (by decide) d ok
    exact ⟨words, one⟩
  · obtain ⟨words, -, one⟩ := changes_one_account (op := 3) (by decide) d ok
    exact ⟨words, one⟩

theorem HistoryPath.last {dep : Deployment} {c₀ c c' : Chain} {es : List TxEntry} {e : TxEntry}
    (path : HistoryPath (EntryStep dep) c₀ es c) (step : EntryStep dep c e c') :
    HistoryPath (EntryStep dep) c₀ (es ++ [e]) c' :=
  path.append (.entry step (.nil _))

/-- `Past` follows a history: the instructions that it names lead from `c₀` to `c`. -/
theorem Past.path {dep : Deployment} {c₀ c : Chain} {k : Pubkey} {es : List TxEntry} {kinds : List Kind}
    (past : Past dep c₀ k es c kinds) : HistoryPath (EntryStep dep) c₀ es c := by
  induction past with
  | opened d _ path step _ _ => exact HistoryPath.last path step.2
  | looked d _ _ step _ _ _ ih => exact HistoryPath.last ih step.2
  | elsewhere d _ _ _ step _ _ ih => exact HistoryPath.last ih step.2
  | other _ step ih => exact HistoryPath.last ih step
  | reap _ ih => simpa only [List.append_nil] using ih.append (.reap (.nil _))
  | time _ slot accts ih => simpa only [List.append_nil] using ih.append (.time slot accts (.nil _))

/-- **Run and seeding count the looks of the history.** -/
theorem past_counted {dep : Deployment} (is : dep.entrypoint = entry) (notSystem : dep.progId ≠ systemProgId)
    {c₀ c : Chain} (fresh : StartsNew dep.progId c₀) {k : Pubkey} {es : List TxEntry} {kinds : List Kind}
    (past : Past dep c₀ k es c kinds) : ∃ a, PoolAccount dep c k a ∧ a.lamports ≠ 0 ∧ Counted (stateOf a.data) kinds := by
  induction past with
  | opened d which path step ok key =>
    subst key
    obtain ⟨words, one, blank, opened, pool, counted⟩ := opened_state d which ok
    obtain ⟨get, own, live, data⟩ := left_there one step.1
    rw [← data] at opened pool counted
    refine ⟨_, ⟨get, own, opened, pool⟩, live, counted ?_⟩
    have old := some_of_live one.live
    rcases reached_sound dep d.c ⟨is, notSystem, c₀, _, fresh, path⟩ (d.key 0) _ old (one.owner.trans step.1) with
      zero | ⟨was, _⟩
    · exact zero
    · exact absurd blank (not_fresh was.2)
  | looked d before_ which step ok key look ih =>
    subst key
    obtain ⟨a, there, funded, counted⟩ := ih
    obtain ⟨words, one⟩ := looked_one d which ok
    obtain ⟨get, own, live, data⟩ := left_there one step.1
    have old : a.data = dataOf d 0 := by
      unfold dataOf
      rw [acct_of there.get]
    have same := look_keeps look.size look.looks
    rw [← look.wrote, ← data, ← old] at same
    have word := word_after look.looks
    have after_ := look.state_after
    unfold after at after_
    rw [← data] at after_
    rw [old] at counted
    refine ⟨_, ⟨get, own, ⟨same.1.trans there.opened.1, (read64_same 0 fun j _ _ =>
      same.2 j (.inl (by omega))).trans there.opened.2⟩, by rw [same.2 8 (.inl (by omega))]; exact there.pool⟩, live, ?_⟩
    exact counted_look counted (by rw [after_]; exact word.1) (by rw [after_]; exact word.2.1) (by rw [after_])
      (by rw [after_])
  | elsewhere d _ known count step ok key ih =>
    subst count
    obtain ⟨a, there, funded, counted⟩ := ih
    obtain ⟨words, -, one⟩ := changes_one_account known d ok
    have kept := one.others k fun member => key (List.mem_singleton.mp member).symm
    rw [acct_of there.get] at kept
    have get := some_of_live (c := d.committed) (k := k) (by rw [kept]; exact funded)
    rw [kept] at get
    exact ⟨a, ⟨get, there.own, there.opened, there.pool⟩, funded, counted⟩
  | other _ step ih =>
    obtain ⟨a, there, funded, counted⟩ := ih
    cases step with
    | other notOurs rules _ =>
      obtain ⟨lam, more, get⟩ := rules.ownerRule k a there.get fun same => notOurs (same.symm.trans there.own)
      refine ⟨_, ⟨get, there.own, there.opened, there.pool⟩, fun none => funded (UInt64.toNat_inj.mp ?_), counted⟩
      change lam = 0 at none
      rw [none] at more
      exact Nat.le_zero.mp more
  | reap _ ih =>
    obtain ⟨a, there, funded, counted⟩ := ih
    exact ⟨a, ⟨reapZeroLamportAccounts_accts_some.mpr ⟨there.get, funded⟩, there.own, there.opened, there.pool⟩, funded,
      counted⟩
  | time _ _ accts ih =>
    obtain ⟨a, there, funded, counted⟩ := ih
    exact ⟨a, ⟨accts ▸ there.get, there.own, there.opened, there.pool⟩, funded, counted⟩

/-- One instruction of this program more. -/
theorem past_ours {dep : Deployment} (is : dep.entrypoint = entry) (notSystem : dep.progId ≠ systemProgId)
    {c₀ c c' : Chain} (fresh : StartsNew dep.progId c₀) {es : List TxEntry} (path : HistoryPath (EntryStep dep) c₀ es c)
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {calls : List CpiCall}
    (step : EntryStep dep c (.ours ms sg ix calls) c') {k : Pubkey}
    (before_ : ∀ a, PoolAccount dep c k a → ∃ kinds, Past dep c₀ k es c kinds) (a : ChainAcct)
    (there : PoolAccount dep c' k a) : ∃ kinds, Past dep c₀ k (es ++ [.ours ms sg ix calls]) c' kinds := by
  have reached : Reached entry dep c := ⟨is, notSystem, c₀, es, fresh, path⟩
  obtain ⟨some_, known, count⟩ := known_of_step is step
  generalize same : byteArrayRead ix 0 = op at known count
  have found := Attempt.ofStepAt step ⟨some_, same⟩ (Nat.le_of_eq count.symm)
  rw [is] at found
  obtain ⟨d, rfl, pid, rfl, rfl, rfl, ok, rfl, rfl⟩ := found
  have mine : Stepped dep d := ⟨pid, step⟩
  obtain ⟨words, -, one⟩ := changes_one_account known d ok
  by_cases key : d.key 0 = k
  · subst key
    obtain ⟨get, -, -, data⟩ := left_there one pid
    have now : a.data = newData d 0 := by
      rw [← data, acct_of there.get]
    have pool := there.pool
    rw [now] at pool
    have was (marker : byteArrayReadU64 (dataOf d 0) 0 = priceDiscriminator)
        (kind : byteArrayRead (dataOf d 0) 8 ≠ 2) : ∃ kinds, Past dep c₀ (d.key 0) es d.c kinds :=
      before_ _ ⟨some_of_live one.live, one.owner.trans pid, ⟨one.size, marker⟩, kind⟩
    rcases op_cases known with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, .opened d (.inl ⟨rfl, rfl⟩) path mine ok rfl⟩
    · exact ⟨_, .opened d (.inr ⟨rfl, rfl⟩) path mine ok rfl⟩
    · obtain ⟨_, _, _, _, _, _, h, look⟩ := refresh_looks d reached pid ok
      obtain ⟨kinds, past⟩ := was h.marker fun two => absurd (h.kind.symm.trans two) (by decide)
      exact ⟨_, .looked d past (.inl ⟨rfl, rfl⟩) mine ok rfl look⟩
    · obtain ⟨_, _, _, _, _, _, _, h, look⟩ := refreshHop_looks d reached pid ok
      obtain ⟨kinds, past⟩ := was h.marker fun two => absurd (h.kind.symm.trans two) (by decide)
      exact ⟨_, .looked d past (.inr ⟨rfl, rfl⟩) mine ok rfl look⟩
    · obtain ⟨_, _, _, _, names⟩ := initPyth_binds d ok
      exact absurd names.kind pool
    · obtain ⟨_, r, h⟩ := refreshPyth_did d ok
      have new := congrArg (fun data => byteArrayRead data 8) (refreshPyth_new h)
      exact absurd (new.trans (((pyth_keeps r).2 8 (.inl (by omega))).trans h.kind)) pool
  · have kept := one.others k fun member => key (List.mem_singleton.mp member).symm
    rw [acct_of there.get] at kept
    have get := some_of_owned notSystem (c := d.c) (k := k) (by rw [← kept]; exact there.own)
    rw [← kept] at get
    obtain ⟨kinds, past⟩ := before_ a ⟨get, there.own, there.opened, there.pool⟩
    exact ⟨kinds, .elsewhere d past known rfl mine ok key⟩

/-- **Every history has its looks.** Whatever instructions `es` led to `c`, a pool's price account there was opened by one
of them, and `Past` lists the looks at it since. -/
theorem has_past {dep : Deployment} (is : dep.entrypoint = entry) (notSystem : dep.progId ≠ systemProgId)
    {c₀ c : Chain} (fresh : StartsNew dep.progId c₀) {es : List TxEntry} (path : HistoryPath (EntryStep dep) c₀ es c)
    (k : Pubkey) (a : ChainAcct) (there : PoolAccount dep c k a) : ∃ kinds, Past dep c₀ k es c kinds := by
  suffices carry : ∀ {b : Chain} {pre es : List TxEntry}, HistoryPath (EntryStep dep) c₀ pre b →
      HistoryPath (EntryStep dep) b es c → (∀ a, PoolAccount dep b k a → ∃ kinds, Past dep c₀ k pre b kinds) →
      ∃ kinds, Past dep c₀ k (pre ++ es) c kinds from
    carry (pre := []) (.nil _) path fun a none => absurd none.own fun own => fresh.unowned k (by
      rw [acct_of none.get]
      exact own)
  clear path
  intro b pre es first path
  induction path generalizing pre with
  | nil =>
    intro known
    rw [List.append_nil]
    exact known a there
  | @entry b b' _ e es step _ ih =>
    intro known
    have next : ∀ a, PoolAccount dep b' k a → ∃ kinds, Past dep c₀ k (pre ++ [e]) b' kinds := by
      intro a there
      cases e with
      | ours ms sg ix calls => exact past_ours is notSystem fresh first step known a there
      | other p =>
        have whole := step
        cases step with
        | other notOurs rules _ =>
          have old : ∃ old, b.accts k = some old ∧ old.owner = dep.progId := by
            refine Decidable.byContradiction fun none => ?_
            refine absurd there.opened.2 ?_
            rw [read64_zero (rules.assignZeroInit dep.progId k a (fun same => notOurs same.symm) ?_ there.get there.own)]
            · decide
            · cases had : b.accts k with
              | none => exact .inl rfl
              | some old => exact .inr ⟨old, rfl, fun own => none ⟨old, had, own⟩⟩
          obtain ⟨old, had, own⟩ := old
          obtain ⟨lam, _, get⟩ := rules.ownerRule k old had fun same => notOurs (same.symm.trans own)
          rw [there.get] at get
          obtain rfl := Option.some.inj get
          obtain ⟨kinds, past⟩ := known old ⟨had, own, there.opened, there.pool⟩
          exact ⟨kinds, .other past whole⟩
    have done := ih there (HistoryPath.last first step) next
    rw [List.append_assoc] at done
    exact done
  | reap _ ih =>
    intro known
    have next := first.append (.reap (.nil _))
    rw [List.append_nil] at next
    refine ih there next fun a there => ?_
    have old := reapZeroLamportAccounts_accts_some.mp there.get
    obtain ⟨kinds, past⟩ := known a ⟨old.1, there.own, there.opened, there.pool⟩
    exact ⟨kinds, .reap past⟩
  | time slot accts _ ih =>
    intro known
    have next := first.append (.time slot accts (.nil _))
    rw [List.append_nil] at next
    refine ih there next fun a there => ?_
    obtain ⟨kinds, past⟩ := known a ⟨accts ▸ there.get, there.own, there.opened, there.pool⟩
    exact ⟨kinds, .time past slot accts⟩

/-- **What a publication means for the looks before it.** Take any history from a chain in which the program owned no
account, and the looks `kinds` at `k` in it (`Past`), the latest first. If the account is seeded, then at some time its
last looks held `nInit` samples in a row without a silence and without a cut by the cap. If its run is at least `nMin`,
then there were as many samples since the last silence. By `publication` both hold after every look that publishes. -/
theorem published_means {dep : Deployment} (is : dep.entrypoint = entry) (notSystem : dep.progId ≠ systemProgId)
    {c₀ c : Chain} (fresh : StartsNew dep.progId c₀) {k : Pubkey} {es : List TxEntry} {kinds : List Kind}
    (past : Past dep c₀ k es c kinds) : ∃ a, PoolAccount dep c k a ∧
      (seededIn (stateOf a.data) = 1 → ∃ later earlier, kinds = later ++ earlier ∧
        (second16 (stateOf a.data).counts).toNat ≤ cleans earlier) ∧
      (low16 (stateOf a.data).counts ≤ runIn (stateOf a.data) →
        (low16 (stateOf a.data).counts).toNat ≤ samples kinds) ∧
      1 ≤ (low16 (stateOf a.data).counts).toNat ∧
      (low16 (stateOf a.data).counts).toNat ≤ (second16 (stateOf a.data).counts).toNat := by
  obtain ⟨a, there, _, counted⟩ := past_counted is notSystem fresh past
  have fit := fit_of counted.params
  exact ⟨a, there, fun seeded => counted.seeded (by rw [seeded]; decide),
    fun enough => Nat.le_trans (UInt64.le_iff_toNat_le.mp enough) counted.run, fit.least, fit.first⟩

/-- Before an account is seeded, nothing is published in it: price, confidence, time and slot are zero. -/
theorem nothing_before_seeding (dep : Deployment) (c : Chain) (reached : Reached entry dep c) (k : Pubkey)
    (a : ChainAcct) (get : c.accts k = some a) (own : a.owner = dep.progId) (opened : Opened a.data)
    (pool : byteArrayRead a.data 8 ≠ 2) (unseeded : seededIn (stateOf a.data) = 0) :
    Published (stateOf a.data) 0 0 0 0 := by
  rcases reached_sound dep c reached k a get own with zero | ⟨_, pyth | ⟨_, sound⟩⟩
  · have marker := opened.2
    rw [read64_zero zero] at marker
    exact absurd marker (by decide)
  · exact absurd pyth pool
  · obtain ⟨h1, h2, h3, h4⟩ := sound.unseeded unseeded
    exact ⟨h1, h2, h3, h4, sound.posted.2.1.trans h4, sound.posted.2.2.trans h4⟩

end PerpUpG0004.PricePublish
