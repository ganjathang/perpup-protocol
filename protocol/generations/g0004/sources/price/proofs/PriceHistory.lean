-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import PerpUpG0004.PriceWord

/-!
# Every price account that the program reaches is sound

`reached_sound`: in every chain that a history of the program leads to, each account of the program is either all zero or
an opened price account, and an account of a pool holds a sound state: `M` and the pending value in the range of prices,
parameters that `Init` accepts, no clock ahead of the chain's slot, and no price before it is seeded. The statements
about a single look ask for such a state.
-/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.TypedRecord
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)

namespace PerpUpG0004.PriceHistory
open PerpUpG0004.Price PerpUpG0004.PriceRuns PerpUpG0004.PriceStep PerpUpG0004.PriceFields PerpUpG0004.PriceInit
open PerpUpG0004.PriceBound PerpUpG0004.PriceCap PerpUpG0004.PriceWord

/-! ### The words after a look -/

theorem look_words (r : Price.Step) : (stepWrites r).words =
    ([(8, r.state), (16, r.mark), (24, r.pending), (32, r.pendingSlot), (73, r.price), (81, r.conf), (93, r.publishTime),
      (101, r.pendingTime), (125, r.postedSlot), (200, r.obsSlot), (208, r.signedSlot), (240, r.gap), (248, r.span),
      (256, r.reserve), (264, r.hopReserve), (272, r.burnedBps), (280, r.calm), (296, r.settled),
      (224, r.look), (216, r.lookPrice)] : Contract.Words) := rfl

/-- The next look reads what this one wrote, and the parameters and the unit as they were. -/
theorem state_after_look (a : ByteArray) (size : a.size = 304) (r : Price.Step) :
    stateOf (applyWordsBytes a (stepWrites r).words) =
      ⟨r.state, r.mark, r.pending, r.pendingSlot, r.pendingTime, (stateOf a).timing, (stateOf a).counts,
        (stateOf a).unitWord, r.price, r.conf, r.publishTime, r.postedSlot, r.obsSlot, r.signedSlot, r.gap, r.span,
        r.calm, r.settled⟩ := by
  rw [look_words]
  unfold stateOf
  rw [State.mk.injEq]
  exact ⟨word_at a _ 0 8 _ rfl (by omega) (by decide) rfl, word_at a _ 1 16 _ rfl (by omega) (by decide) rfl,
    word_at a _ 2 24 _ rfl (by omega) (by decide) rfl, word_at a _ 3 32 _ rfl (by omega) (by decide) rfl,
    word_at a _ 7 101 _ rfl (by omega) (by decide) rfl, word_kept a _ 109 rfl, word_kept a _ 117 rfl,
    word_kept a _ 232 rfl, word_at a _ 4 73 _ rfl (by omega) (by decide) rfl,
    word_at a _ 5 81 _ rfl (by omega) (by decide) rfl, word_at a _ 6 93 _ rfl (by omega) (by decide) rfl,
    word_at a _ 8 125 _ rfl (by omega) (by decide) rfl, word_at a _ 9 200 _ rfl (by omega) (by decide) rfl,
    word_at a _ 10 208 _ rfl (by omega) (by decide) rfl, word_at a _ 11 240 _ rfl (by omega) (by decide) rfl,
    word_at a _ 12 248 _ rfl (by omega) (by decide) rfl, word_at a _ 16 280 _ rfl (by omega) (by decide) rfl,
    word_at a _ 17 296 _ rfl (by omega) (by decide) rfl⟩

/-! ### A sound state -/

/-- The state of a pool's price account in a chain at slot `now`. -/
structure Sound (now : UInt64) (s : State) : Prop where
  mark : priceFits s.mark = true
  pending : priceFits s.pending = true
  params : paramsFit ⟨s.timing, s.counts⟩ = true
  exponent : exponentFits ((s.state >>> 16) &&& 0xFF) (biasedWord (s.unitWord &&& 0xFF)) = true
  seeded : seededIn s = 0 ∨ seededIn s = 1
  past : s.pendingSlot ≤ now
  unseeded : seededIn s = 0 → s.price = 0 ∧ s.conf = 0 ∧ s.publishTime = 0 ∧ s.postedSlot = 0
  price : s.price = 0 ∨ priceFits s.price = true
  posted : s.postedSlot ≤ s.pendingSlot ∧ s.obsSlot = s.postedSlot ∧ s.signedSlot = s.postedSlot

theorem run_small (s : State) : (runIn s).toNat < 2 ^ 32 := by
  unfold runIn
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have := s.state.toNat_lt
  have : (32 : UInt64).toNat % 64 = 32 := rfl
  rw [this]
  omega

theorem nextRun_small {run seeded moved v : UInt64} (small : run.toNat < 2 ^ 32) :
    (nextRun run seeded moved v).toNat < 2 ^ 32 := by
  unfold nextRun
  split
  · decide
  · split
    · decide
    · next h =>
      have most : (0xFFFFFFFF : UInt64).toNat = 4294967295 := rfl
      rw [ge_iff_le, UInt64.le_iff_toNat_le, most] at h
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
      omega

theorem runAfter_small (s : State) (spot slot time most : UInt64) : (runAfter s spot slot time most).toNat < 2 ^ 32 := by
  unfold runAfter
  refine pick_cases (P := fun w => w.toNat < 2 ^ 32) _ (fun _ => by decide) fun _ => ?_
  exact pick_cases (P := fun w => w.toNat < 2 ^ 32) _ (fun _ => nextRun_small (run_small s)) fun _ => run_small s

theorem nowSeeded_bit (seeded sample run nInit : UInt64) :
    nowSeeded seeded sample run nInit = 0 ∨ nowSeeded seeded sample run nInit = 1 := by
  unfold nowSeeded
  split
  · exact .inr rfl
  · split
    · exact .inr rfl
    · exact .inl rfl

/-- The next look finds the seeding and the run that this one left. -/
theorem word_after {s : State} {x : Looked} {slot time : UInt64} {r : Price.Step} {most low high : UInt64}
    (looks : Looks s x slot time r most low high) :
    (r.state >>> 24) &&& (0xFF : UInt64) = seededAfter s x.spot slot time most ∧
      r.state >>> 32 = runAfter s x.spot slot time most ∧
      (r.state >>> 16) &&& (0xFF : UInt64) = (s.state >>> 16) &&& (0xFF : UInt64) := by
  have is : r.state = packed s.state (s.state >>> 8) (s.state >>> 16) (seededAfter s x.spot slot time most)
      (runAfter s x.spot slot time most) := looks.state
  have bit := nowSeeded_bit (seededIn s) (sampleAt s slot time) (runAfter s x.spot slot time most) (second16 s.counts)
  rw [is]
  exact ⟨packed_seeded _ _ _ _ _ bit, packed_run _ _ _ _ _ bit (runAfter_small ..), packed_dec ..⟩

theorem publishes_iff (sample seeded run nMin : UInt64) :
    (publishes sample seeded run nMin != 0) = true ↔ sample ≠ 0 ∧ seeded ≠ 0 ∧ nMin ≤ run := by
  unfold publishes
  split
  · next h =>
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, ge_iff_le] at h
    exact ⟨fun _ => ⟨h.1.1, h.1.2, h.2⟩, fun _ => rfl⟩
  · next h =>
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, ge_iff_le] at h
    exact ⟨fun no => (nomatch no), fun yes => absurd ⟨⟨yes.1, yes.2.1⟩, yes.2.2⟩ h⟩

/-- Once seeded, an account stays seeded. -/
theorem seeded_stays {s : State} (spot slot time most : UInt64) (h : seededIn s ≠ 0) :
    seededAfter s spot slot time most = 1 := by
  unfold seededAfter nowSeeded
  rw [ite_eq_left (bne_iff_ne.mpr h)]

theorem or_ne_zero {a b : UInt64} (h : b ≠ 0) : ((a ||| b) != 0) = true := by
  refine bne_iff_ne.mpr fun zero => h ?_
  have bits := congrArg UInt64.toBitVec zero
  rw [UInt64.toBitVec_or] at bits
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have bit := congrArg (fun w => w.getLsbD i) bits
  simp only [BitVec.getLsbD_or, UInt64.toBitVec_zero, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at bit
  rw [bit.2, UInt64.toBitVec_zero, BitVec.getLsbD_zero]

/-- A look leaves a sound state sound. -/
theorem sound_after_look {a : ByteArray} (size : a.size = 304) {x : Looked} {slot time : UInt64} {r : Price.Step}
    {most low high : UInt64} (sound : Sound slot (stateOf a)) (looks : Looks (stateOf a) x slot time r most low high) :
    Sound slot (stateOf (applyWordsBytes a (stepWrites r).words)) := by
  have after := state_after_look a size r
  obtain ⟨seeded, _, dec⟩ := word_after looks
  obtain ⟨mark, pending⟩ := mark_in_range looks sound.mark sound.pending sound.params
  have bit := nowSeeded_bit (seededIn (stateOf a)) (sampleAt (stateOf a) slot time)
    (runAfter (stateOf a) x.spot slot time most) (second16 (stateOf a).counts)
  rw [after]
  refine ⟨mark, pending, sound.params, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change exponentFits ((r.state >>> 16) &&& (0xFF : UInt64)) _ = true
    rw [dec]
    exact sound.exponent
  · change (r.state >>> 24) &&& (0xFF : UInt64) = 0 ∨ (r.state >>> 24) &&& (0xFF : UInt64) = 1
    rw [seeded]
    exact bit
  · change r.pendingSlot ≤ slot
    rw [looks.pendingSlot]
    exact pick_cases (P := fun w => w ≤ slot) _ (fun _ => UInt64.le_refl _) fun _ => sound.past
  · intro none
    change (r.state >>> 24) &&& (0xFF : UInt64) = 0 at none
    rw [seeded] at none
    have before : seededIn (stateOf a) = 0 := by
      refine Decidable.byContradiction fun h => ?_
      rw [seeded_stays _ _ _ _ h] at none
      exact absurd none (by decide)
    have quiet : (publishesAt (stateOf a) x.spot slot time most != 0) = false :=
      Bool.eq_false_iff.mpr fun yes => ((publishes_iff _ _ _ _).mp yes).2.1 none
    obtain ⟨h1, h2, h3, h4⟩ := sound.unseeded before
    exact ⟨by rw [looks.price, quiet]; exact h1, by rw [looks.conf, quiet]; exact h2,
      by rw [looks.publishTime, quiet]; exact h3, by rw [looks.postedSlot, quiet]; exact h4⟩
  · change r.price = 0 ∨ priceFits r.price = true
    rw [looks.price]
    exact pick_cases (P := fun w => w = 0 ∨ priceFits w = true) _ (fun _ => .inr mark) fun _ => sound.price
  · change r.postedSlot ≤ r.pendingSlot ∧ r.obsSlot = r.postedSlot ∧ r.signedSlot = r.postedSlot
    rw [looks.postedSlot, looks.obsSlot, looks.signedSlot, looks.pendingSlot]
    cases publish : publishesAt (stateOf a) x.spot slot time most != 0 with
    | true =>
      have sample := ((publishes_iff _ _ _ _).mp publish).1
      rw [or_ne_zero sample]
      exact ⟨UInt64.le_refl _, rfl, rfl⟩
    | false =>
      refine ⟨?_, sound.posted.2⟩
      exact pick_cases (P := fun w => (stateOf a).postedSlot ≤ w) _
        (fun _ => UInt64.le_trans sound.posted.1 sound.past) fun _ => sound.posted.1

/-! ### A new account -/

theorem read8_zero {a : ByteArray} (zero : ∀ i, i < a.size → byteArrayRead a i = 0) (j : Nat) :
    byteArrayRead a j = 0 := by
  by_cases h : j < a.size
  · exact zero j h
  · unfold byteArrayRead
    rw [dite_eq_right h]

theorem read32_zero {a : ByteArray} (zero : ∀ i, i < a.size → byteArrayRead a i = 0) (j : Nat) :
    byteArrayReadU32 a j = 0 := by
  unfold byteArrayReadU32
  rw [read8_zero zero, read8_zero zero, read8_zero zero, read8_zero zero]
  decide

theorem read64_zero {a : ByteArray} (zero : ∀ i, i < a.size → byteArrayRead a i = 0) (j : Nat) :
    byteArrayReadU64 a j = 0 := by
  unfold byteArrayReadU64
  rw [read32_zero zero, read32_zero zero]
  decide

theorem mask_small {w : UInt64} (h : w.toNat < 256) : w &&& (0xFF : UInt64) = w := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The unit byte as the look reads it from the account's word. -/
theorem biased_mask (w : UInt64) : biasedWord (w &&& 0xFF) = biasedWord w := by
  unfold biasedWord
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_xor, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases w.toBitVec.getLsbD i
  all_goals
    cases (0xFF : UInt64).toBitVec.getLsbD i
    all_goals simp

theorem exponent_iff (dec ub : UInt64) : exponentFits dec ub = true ↔
    (119 ≤ ub.toNat ∧ ub.toNat ≤ 146) ∧ dec.toNat ≤ 18 ∧ 128 ≤ dec.toNat + ub.toNat ∧ dec.toNat + ub.toNat ≤ 147 := by
  unfold exponentFits unitFits
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, ge_iff_le, UInt64.toNat_add]
  have h1 : UNIT_LOWEST.toNat = 119 := rfl
  have h2 : UNIT_HIGHEST.toNat = 146 := rfl
  have h3 : (18 : UInt64).toNat = 18 := rfl
  have h4 : (128 : UInt64).toNat = 128 := rfl
  have h5 : MAX_EXP.toNat = 19 := rfl
  rw [h1, h2, h3, h4, h5]
  omega

/-- The venues stand above the unit's byte and do not reach it. -/
theorem unit_byte (unit first second depth hopDepth : UInt64) :
    withVenues unit first second depth hopDepth &&& 0xFF = unit &&& 0xFF := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [withVenues, Venue.first, Venue.second, Venue.depth, Venue.hopDepth, UInt64.toBitVec_and, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_or]
  by_cases low : i < 8
  · simp [BitVec.getLsbD_shiftLeft, low, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega]
  · have none : (0xFF : UInt64).toBitVec.getLsbD i = false := by
      rw [show (0xFF : UInt64).toBitVec = BitVec.ofNat 64 (2 ^ 8 - 1) from rfl, BitVec.getLsbD_ofNat,
        Nat.testBit_two_pow_sub_one, decide_eq_false low, Bool.and_false]
    rw [none, Bool.and_false, Bool.and_false]

/-- The state of an account that `Init` or `InitHop` opened, where every byte was zero before. -/
theorem sound_after_init {a : ByteArray} (size : a.size = 304)
    (zero : ∀ i, i < a.size → byteArrayRead a i = 0) (slot time : UInt64) (b : Bound)
    (small : b.kind = 0 ∨ b.kind = 1) (few : b.flags = 0 ∨ b.flags = 1 ∨ b.flags = 2 ∨ b.flags = 3)
    (exponent : exponentFits b.dec (biasedWord b.unitByte) = true) (params : paramsFit b.params = true)
    (spot : priceFits b.look.spot = true) :
    Sound slot (stateOf (applyWordsBytes a (initWrites slot time b).words)) ∧
      runIn (stateOf (applyWordsBytes a (initWrites slot time b).words)) = 0 ∧
      seededIn (stateOf (applyWordsBytes a (initWrites slot time b).words)) = 0 := by
  have after := state_after_init a size slot time b
  have dec : b.dec.toNat < 256 := by
    have := (exponent_iff _ _).mp exponent
    omega
  have word : b.kind ||| (b.flags <<< 8) ||| (b.dec <<< 16) = packed b.kind b.flags b.dec 0 0 := by
    unfold packed
    rw [mask_small dec, show (0 : UInt64) <<< 24 = 0 from rfl, show (0 : UInt64) <<< 32 = 0 from rfl, UInt64.or_zero,
      UInt64.or_zero]
    rcases small with h | h
    all_goals
      rw [h]
      rcases few with k | k | k | k
      all_goals
        rw [k]
        rfl
  have seeded := packed_seeded b.kind b.flags b.dec 0 0 (.inl rfl)
  have run := packed_run b.kind b.flags b.dec 0 0 (.inl rfl) (by decide)
  have decimals := packed_dec b.kind b.flags b.dec 0 0
  rw [after, word]
  refine ⟨⟨spot, spot, params, ?_, .inl seeded, UInt64.le_refl _, fun _ => ⟨read64_zero zero _, read64_zero zero _, ?_,
    read64_zero zero _⟩, .inl (read64_zero zero _), ?_⟩, run, seeded⟩
  · change exponentFits ((packed b.kind b.flags b.dec 0 0 >>> 16) &&& (0xFF : UInt64))
      (biasedWord (withVenues b.unitByte b.venue b.hopVenue b.depth b.hopDepth &&& 0xFF)) = true
    rw [decimals, mask_small dec, unit_byte, biased_mask]
    exact exponent
  · change (byteArrayReadU32 a 97).toUInt64 <<< 32 = 0
    rw [read32_zero zero]
    rfl
  · change byteArrayReadU64 a 125 ≤ slot ∧ byteArrayReadU64 a 200 = byteArrayReadU64 a 125 ∧
      byteArrayReadU64 a 208 = byteArrayReadU64 a 125
    rw [read64_zero zero, read64_zero zero, read64_zero zero]
    exact ⟨UInt64.le_iff_toNat_le.mpr (Nat.zero_le _), rfl, rfl⟩

/-! ### Over any history -/

/-- An account of the program at slot `now`: all zero and not opened yet, or a Pyth price account, or the price account
of one or two pools with a sound state. -/
def SoundData (now : UInt64) (data : ByteArray) : Prop :=
  (∀ i, i < data.size → byteArrayRead data i = 0) ∨
    (Opened data ∧ (byteArrayRead data 8 = 2 ∨
      (byteArrayRead data 8 = 0 ∨ byteArrayRead data 8 = 1) ∧ Sound now (stateOf data)))

theorem SoundData.later {now next : UInt64} (le : now.toNat ≤ next.toNat) {data : ByteArray}
    (h : SoundData now data) : SoundData next data :=
  h.imp id fun ⟨opened, kind⟩ => ⟨opened, kind.imp id fun ⟨pool, s⟩ =>
    ⟨pool, { s with past := UInt64.le_trans s.past (UInt64.le_iff_toNat_le.mpr le) }⟩⟩

theorem became_sound {slot : UInt64} {old new : ByteArray} (sound : SoundData slot old) (b : Became slot old new) :
    SoundData slot new := by
  cases b with
  | same => exact sound
  | opened time b size fresh small few exponent params spot =>
    have zero : ∀ i, i < old.size → byteArrayRead old i = 0 :=
      sound.elim id fun h => absurd fresh (not_fresh h.1.2)
    have names := init_names old size slot time b small few
    refine .inr ⟨⟨names.size, names.marker⟩, .inr ⟨?_, (sound_after_init size zero slot time b small few exponent params
      spot).1⟩⟩
    rw [names.kind]
    rcases small with h | h
    · exact .inl (by rw [h]; rfl)
    · exact .inr (by rw [h]; rfl)
  | openedPyth b _ _ _ _ _ names => exact .inr ⟨⟨names.size, names.marker⟩, .inl names.kind⟩
  | looked x time r most low high size marker kind looks =>
    have same := look_keeps size looks
    have place := same.2 8 (.inl (by omega))
    refine .inr ⟨⟨same.1.trans size, (read64_same 0 fun j _ _ => same.2 j (.inl (by omega))).trans marker⟩, .inr ⟨?_, ?_⟩⟩
    · rw [place]
      exact kind
    · refine sound_after_look size ?_ looks
      rcases sound with zero | ⟨_, pyth | pool⟩
      · rw [read64_zero zero] at marker
        exact absurd marker (by decide)
      · rw [pyth] at kind
        exact absurd kind (by decide)
      · exact pool.2
  | priced s time r size marker kind =>
    have same := pyth_keeps (data := old) r
    exact .inr ⟨⟨same.1.trans size, (read64_same 0 fun j _ _ => same.2 j (.inl (by omega))).trans marker⟩,
      .inl ((same.2 8 (.inl (by omega))).trans kind)⟩

theorem acct_of {c : Chain} {k : Pubkey} {a : ChainAcct} (get : c.accts k = some a) : c.acctOrEmpty k = a := by
  simp only [Chain.acctOrEmpty, get]

/-- What holds of every account of the program in a chain `b`, holds of all-zero data, stays as slots pass and is kept by
`Became`, holds of every account of the program in every chain that a history leads to from `b`. `first` is a slot that `b`
has reached: no later chain is before it. The history may hold any instructions of any programs. -/
theorem path_keeps {dep : Deployment} (is : dep.entrypoint = entry) (notSystem : dep.progId ≠ systemProgId) (first : Nat)
    (P : Pubkey → UInt64 → ByteArray → Prop)
    (zeroed : ∀ k now (data : ByteArray), first ≤ now.toNat → (∀ i, i < data.size → byteArrayRead data i = 0) → P k now data)
    (later : ∀ k (now next : UInt64) data, now.toNat ≤ next.toNat → P k now data → P k next data)
    (keeps : ∀ k slot old new, first ≤ slot.toNat → P k slot old → Became slot old new → P k slot new)
    {b c : Chain} {history : List TxEntry} (path : HistoryPath (EntryStep dep) b history c) (since : first ≤ b.slot.toNat)
    (before : ∀ k a, b.accts k = some a → a.owner = dep.progId → P k b.slot a.data) :
    ∀ k a, c.accts k = some a → a.owner = dep.progId → P k c.slot a.data := by
  induction path with
  | nil => exact before
  | @entry b b' _ e _ step _ ih =>
    have now : first ≤ b'.slot.toNat := by
      cases step with
      | ours => exact since
      | other _ rules _ => exact Nat.le_trans since rules.slotMono
    refine ih now ?_
    cases step with
    | ours policy signed bounds unlinked run recorded =>
      intro k a get own
      obtain ⟨slot, whole, became⟩ := step_leaves is (.ours policy signed bounds unlinked run recorded) k
      have there := acct_of get
      rw [there] at whole became
      rw [slot]
      refine keeps _ _ _ _ since ?_ became
      have owner : (b.acctOrEmpty k).owner = dep.progId := by
        rw [whole] at own
        exact own
      cases had : b.accts k with
      | none =>
        simp only [Chain.acctOrEmpty, had] at owner
        exact absurd owner.symm notSystem
      | some old =>
        simp only [Chain.acctOrEmpty, had] at owner ⊢
        exact before k old had owner
    | @other _ p notOurs rules _ =>
      intro k a' get own
      have new (h : b.accts k = none ∨ ∃ a, b.accts k = some a ∧ a.owner ≠ dep.progId) : P k b'.slot a'.data :=
        zeroed _ _ _ now (rules.assignZeroInit dep.progId k a' (fun same => notOurs same.symm) h get own)
      cases had : b.accts k with
      | none => exact new (.inl had)
      | some a =>
        by_cases mine : a.owner = dep.progId
        · obtain ⟨lam, _, there⟩ := rules.ownerRule k a had (fun same => notOurs (same.symm.trans mine))
          rw [there] at get
          obtain rfl := Option.some.inj get
          exact later _ _ _ _ rules.slotMono (before k a had mine)
        · exact new (.inr ⟨a, had, mine⟩)
  | reap _ ih =>
    exact ih since fun k a get own => before k a (reapZeroLamportAccounts_accts_some.mp get).1 own
  | time slot accts _ ih =>
    exact ih (Nat.le_trans since slot) fun k a get own => later _ _ _ _ slot (before k a (accts ▸ get) own)

/-- The same from the start: what holds of all-zero data, stays as slots pass, and is kept by `Became`, holds of every account
that the program owns, in every chain that a history leads to. The history starts before the program owned any account. -/
theorem reached_keeps (P : UInt64 → ByteArray → Prop)
    (zeroed : ∀ now (data : ByteArray), (∀ i, i < data.size → byteArrayRead data i = 0) → P now data)
    (later : ∀ (now next : UInt64) data, now.toNat ≤ next.toNat → P now data → P next data)
    (keeps : ∀ slot old new, P slot old → Became slot old new → P slot new)
    (dep : Deployment) (c : Chain) (reached : Reached entry dep c) (k : Pubkey) (a : ChainAcct)
    (get : c.accts k = some a) (own : a.owner = dep.progId) : P c.slot a.data := by
  obtain ⟨is, notSystem, c₀, history, fresh, path⟩ := reached
  refine path_keeps is notSystem 0 (fun _ => P) (fun _ now data _ => zeroed now data) (fun _ => later)
    (fun _ slot old new _ => keeps slot old new) path (Nat.zero_le _) (fun k a get own => ?_) k a get own
  refine absurd own (fun own => fresh.unowned k ?_)
  simp only [Chain.acctOrEmpty, get]
  exact own

/-- Every account that the program owns, in every chain that a history leads to, is sound at the slot of that chain. -/
theorem reached_sound (dep : Deployment) (c : Chain) (reached : Reached entry dep c) (k : Pubkey) (a : ChainAcct)
    (get : c.accts k = some a) (own : a.owner = dep.progId) : SoundData c.slot a.data :=
  reached_keeps SoundData (fun _ _ zero => .inl zero) (fun _ _ _ le h => h.later le)
    (fun _ _ _ sound became => became_sound sound became) dep c reached k a get own

/-- The state that a look finds in a reached chain is sound. -/
theorem sound_of_reached {dep : Deployment} {op : UInt8} {n : Nat} {len : UInt64} {α β : Type}
    {d : Attempt entry op (n + 1)} {H : Handler 1 (Fin (n + 1)) len α β} {v : α} {new : β}
    (reached : Reached entry dep d.c) (ours : d.pid = dep.progId) (a : Accepted d H v new)
    (marker : byteArrayReadU64 (PriceSources.dataOf d 0) 0 = priceDiscriminator)
    (pool : byteArrayRead (PriceSources.dataOf d 0) 8 ≠ 2) :
    Sound d.c.slot (stateOf (PriceSources.dataOf d 0)) := by
  have there : ∃ acct, d.c.accts (d.key 0) = some acct ∧ d.c.acctOrEmpty (d.key 0) = acct := by
    cases get : d.c.accts (d.key 0) with
    | none => exact absurd (by simp only [Chain.acctOrEmpty, get]) a.live
    | some acct => exact ⟨acct, rfl, by simp only [Chain.acctOrEmpty, get]⟩
  obtain ⟨acct, get, is⟩ := there
  have owner := a.owner
  unfold PriceSources.dataOf at marker pool ⊢
  rw [is] at owner marker pool ⊢
  rcases reached_sound dep d.c reached (d.key 0) acct get (owner.trans ours) with zero | ⟨_, pyth | sound⟩
  · rw [read64_zero zero] at marker
    exact absurd marker (by decide)
  · exact absurd pyth pool
  · exact sound.2

end PerpUpG0004.PriceHistory
