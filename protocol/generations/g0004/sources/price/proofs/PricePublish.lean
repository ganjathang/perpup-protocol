-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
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

/-- The data of a pool's price account after `Init` and the looks `kinds`, the latest first. -/
inductive Lived : ByteArray → List Kind → Prop
  | opened (old : ByteArray) (slot time : UInt64) (b : Bound) : old.size = 304 →
      (∀ i, i < old.size → byteArrayRead old i = 0) → (b.kind = 0 ∨ b.kind = 1) →
      (b.flags = 0 ∨ b.flags = 1 ∨ b.flags = 2 ∨ b.flags = 3) →
      exponentFits b.dec (biasedWord b.unitByte) = true → paramsFit b.params = true → priceFits b.look.spot = true →
      Lived (applyWordsBytes old (initWrites slot time b).words) []
  | looked {old : ByteArray} {kinds : List Kind} (x : Looked) (slot time : UInt64) (r : Price.Step)
      (most low high : UInt64) : Lived old kinds → old.size = 304 → Looks (stateOf old) x slot time r most low high →
      Lived (applyWordsBytes old (stepWrites r).words) (kindOf (stateOf old) x.spot slot time most :: kinds)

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

theorem lived_counted {data : ByteArray} {kinds : List Kind} (h : Lived data kinds) : Counted (stateOf data) kinds := by
  induction h with
  | opened old slot time b size zero small few exponent params spot =>
    obtain ⟨sound, run, seeded⟩ := sound_after_init size zero slot time b small few exponent params spot
    exact ⟨sound.params, by rw [run]; exact Nat.zero_le _, fun _ => by rw [run]; exact Nat.zero_le _,
      fun some_ => absurd seeded some_⟩
  | looked x slot time r most low high _ size looks ih =>
    have word := word_after looks
    have after := state_after_look _ size r
    exact counted_look ih (by rw [after]; exact word.1) (by rw [after]; exact word.2.1) (by rw [after]) (by rw [after])

/-- Every pool's price account that a history leads to came from an `Init` and looks. -/
theorem reached_lived (dep : Deployment) (c : Chain) (reached : Reached entry dep c) (k : Pubkey) (a : ChainAcct)
    (get : c.accts k = some a) (own : a.owner = dep.progId) (opened : Opened a.data) (pool : byteArrayRead a.data 8 ≠ 2) :
    ∃ kinds, Lived a.data kinds := by
  refine (reached_keeps (fun now data => SoundData now data ∧
    (Opened data → byteArrayRead data 8 ≠ 2 → ∃ kinds, Lived data kinds)) ?_ ?_ ?_ dep c reached k a get own).2 opened pool
  · intro now data zero
    refine ⟨.inl zero, fun opened => ?_⟩
    have marker := opened.2
    rw [read64_zero zero] at marker
    exact absurd marker (by decide)
  · exact fun _ _ _ le h => ⟨h.1.later le, h.2⟩
  · intro slot old new h became
    refine ⟨became_sound h.1 became, ?_⟩
    cases became with
    | same => exact h.2
    | opened time b size fresh small few exponent params spot =>
      have zero : ∀ i, i < old.size → byteArrayRead old i = 0 :=
        h.1.elim id fun open_ => absurd fresh (not_fresh open_.1.2)
      exact fun _ _ => ⟨[], .opened old slot time b size zero small few exponent params spot⟩
    | openedPyth b _ _ _ _ _ names => exact fun _ no => absurd names.kind no
    | looked x time r most low high size marker kind looks =>
      intro _ _
      obtain ⟨kinds, lived⟩ := h.2 ⟨size, marker⟩ (by rcases kind with k | k <;> rw [k] <;> decide)
      exact ⟨_, .looked x slot time r most low high lived size looks⟩
    | priced s time r size marker kind =>
      exact fun _ no => absurd (((pyth_keeps r).2 8 (.inl (by omega))).trans kind) no

/-- **What a publication means for the looks before it.** Take an account after `Init` and the looks `kinds`, the latest
first. If it is seeded, then at some time its last looks held `nInit` samples in a row without a silence and without a
cut by the cap. If its run is at least `nMin`, then there were as many samples since the last silence. By `publication`
both hold after every look that publishes. -/
theorem published_means {data : ByteArray} {kinds : List Kind} (lived : Lived data kinds)
    (seeded : seededIn (stateOf data) = 1) (enough : low16 (stateOf data).counts ≤ runIn (stateOf data)) :
    (∃ later earlier, kinds = later ++ earlier ∧ (second16 (stateOf data).counts).toNat ≤ cleans earlier) ∧
      (low16 (stateOf data).counts).toNat ≤ samples kinds ∧ 1 ≤ (low16 (stateOf data).counts).toNat ∧
      (low16 (stateOf data).counts).toNat ≤ (second16 (stateOf data).counts).toNat := by
  have counted := lived_counted lived
  have fit := fit_of counted.params
  exact ⟨counted.seeded (by rw [seeded]; decide), Nat.le_trans (UInt64.le_iff_toNat_le.mp enough) counted.run, fit.least,
    fit.first⟩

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
