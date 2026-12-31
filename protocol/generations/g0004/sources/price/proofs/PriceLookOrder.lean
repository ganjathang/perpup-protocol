-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import PerpUpG0004.PricePublish

/-!
# The slot of the last look never goes back

The upper bits of the word at 224 name the slot of the last look. In any history of the program they stay or grow, for each
price account, whatever instructions run in between. Whoever reads the account several times, as the Matcher's `CheckMark`
does, finds the looks in the order of their slots, and a look with a slot is never followed by none.

The word has 48 bits for the slot, so all of this is about slots below 2^48.
-/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)

namespace PerpUpG0004.PriceLookOrder
open PerpUpG0004.Price PerpUpG0004.PriceRuns PerpUpG0004.PriceStep PerpUpG0004.PriceFields PerpUpG0004.PriceInit
open PerpUpG0004.PriceBound PerpUpG0004.PriceWord PerpUpG0004.PriceHistory PerpUpG0004.PricePublish

/-- The slot of the last look that a price account names, 0 for none and for a Pyth source, which has no looks. -/
def lookSlotOf (data : ByteArray) : UInt64 :=
  if byteArrayRead data 8 = 2 then 0 else byteArrayReadU64 data 224 >>> 16

theorem slot_back (slot : UInt64) (soon : slot.toNat < 2 ^ 48) : slot <<< 16 >>> 16 = slot := by
  apply UInt64.toNat_inj.mp
  have by16 : (16 : UInt64).toNat % 64 = 16 := rfl
  rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, by16, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem zero_look {data : ByteArray} (zero : ∀ i, i < data.size → byteArrayRead data i = 0) : lookSlotOf data = 0 := by
  unfold lookSlotOf
  rw [read64_zero zero]
  split <;> rfl

theorem pyth_look {data : ByteArray} (kind : byteArrayRead data 8 = 2) : lookSlotOf data = 0 := by
  unfold lookSlotOf
  exact ite_eq_left kind

/-- What one call does to it: nothing, or the account is a Pyth source's afterwards, or it names the slot of the call. -/
theorem became_look {slot : UInt64} {old new : ByteArray} (soon : slot.toNat < 2 ^ 48) (b : Became slot old new) :
    new = old ∨ byteArrayRead new 8 = 2 ∨ lookSlotOf new = slot := by
  cases b with
  | same => exact .inl rfl
  | opened time b size _ small few =>
    refine .inr (.inr ?_)
    have names := init_names old size slot time b small few
    have word : byteArrayReadU64 (applyWordsBytes old (initWrites slot time b).words) 224 = slot <<< 16 := by
      rw [init_words]
      exact word_at old _ 5 224 _ rfl (by omega) (by decide) rfl
    unfold lookSlotOf
    rw [word, ite_eq_right, slot_back slot soon]
    rw [names.kind]
    rcases small with h | h
    all_goals
      rw [h]
      decide
  | openedPyth b _ _ _ _ _ names => exact .inr (.inl names.kind)
  | looked x time r most low high size marker kind looks =>
    refine .inr (.inr ?_)
    have place := (look_keeps size looks).2 8 (.inl (by omega))
    unfold lookSlotOf
    rw [(look_stands old size r).2.1, looks.look, ite_eq_right, look_slot]
    · exact UInt64.lt_iff_toNat_lt.mpr soon
    · rw [place]
      rcases kind with h | h
      all_goals
        rw [h]
        decide
  | priced s time r size marker kind => exact .inr (.inl (((pyth_keeps r).2 8 (.inl (by omega))).trans kind))

/-- **No price account names a look of a later slot** than that of its chain. -/
theorem look_slot_past (dep : Deployment) (c : Chain) (reached : Reached entry dep c) (soon : c.slot.toNat < 2 ^ 48)
    (k : Pubkey) (a : ChainAcct) (get : c.accts k = some a) (own : a.owner = dep.progId) : lookSlotOf a.data ≤ c.slot := by
  refine reached_keeps (fun now data => now.toNat < 2 ^ 48 → lookSlotOf data ≤ now) (fun now data zero _ => ?_)
    (fun now next data le h soon => ?_) (fun slot old new h b soon => ?_) dep c reached k a get own soon
  · rw [zero_look zero]
    exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
  · exact UInt64.le_trans (h (Nat.lt_of_le_of_lt le soon)) (UInt64.le_iff_toNat_le.mpr le)
  · rcases became_look soon b with same | pyth | is
    · rw [same]
      exact h soon
    · rw [pyth_look pyth]
      exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
    · rw [is]
      exact UInt64.le_refl _

/-- **The slot of the last look never goes back.** Take a price account in a chain that the program reached, and the same
account in any later chain, with any instructions of any programs in between: it names a look of the same slot or a later one.
So once it names a slot it never names none. -/
theorem look_slot_ordered (dep : Deployment) {c c' : Chain} {es : List TxEntry} (reached : Reached entry dep c)
    (path : HistoryPath (EntryStep dep) c es c') (soon : c'.slot.toNat < 2 ^ 48) {k : Pubkey} {a a' : ChainAcct}
    (get : c.accts k = some a) (own : a.owner = dep.progId) (get' : c'.accts k = some a') (own' : a'.owner = dep.progId) :
    lookSlotOf a.data ≤ lookSlotOf a'.data := by
  by_cases none_ : lookSlotOf a.data = 0
  · rw [none_]
    exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
  have pool : byteArrayRead a.data 8 ≠ 2 := fun two => none_ (pyth_look two)
  have opened : Opened a.data := (reached_sound dep c reached k a get own).elim (fun zero => absurd (zero_look zero) none_) (·.1)
  obtain ⟨is, notSystem, c₀, _, fresh, first⟩ := id reached
  -- the account holds lamports, so it is still there
  have funded : a.lamports ≠ 0 := by
    obtain ⟨_, past⟩ := has_past is notSystem fresh first k a ⟨get, own, opened, pool⟩
    obtain ⟨b, there, funded, _⟩ := past_counted is notSystem fresh past
    rw [Option.some.inj (get.symm.trans there.get)]
    exact funded
  obtain ⟨b, there, _, _, still, same⟩ := fixed_stays dep reached path k a get own funded opened
  obtain rfl := Option.some.inj (get'.symm.trans there)
  have kind : byteArrayRead a'.data 8 ≠ 2 := by
    rw [same.2 8 (.inl (by omega))]
    exact pool
  have slots {x y : Chain} {fs : List TxEntry} (p : HistoryPath (EntryStep dep) x fs y) : x.slot.toNat ≤ y.slot.toNat := by
    induction p with
    | nil => exact Nat.le_refl _
    | entry step _ ih =>
      cases step with
      | ours => exact ih
      | other _ rules _ => exact Nat.le_trans rules.slotMono ih
    | reap _ ih => exact ih
    | time slot _ _ ih => exact Nat.le_trans slot ih
  have since := look_slot_past dep c reached (Nat.lt_of_le_of_lt (slots path) soon) k a get own
  have kept := path_keeps is notSystem (lookSlotOf a.data).toNat
    (fun j now data => now.toNat < 2 ^ 48 → j = k → (∀ i, i < data.size → byteArrayRead data i = 0) ∨
      byteArrayRead data 8 = 2 ∨ lookSlotOf a.data ≤ lookSlotOf data)
    (fun _ _ _ _ zero _ _ => .inl zero) (fun _ now next _ le h soon => h (Nat.lt_of_le_of_lt le soon))
    (fun j slot old new le h b soon here => ?_) path (UInt64.le_iff_toNat_le.mp since)
    (fun j b found _ _ here => by
      subst here
      obtain rfl := Option.some.inj (get.symm.trans found)
      exact .inr (.inr (UInt64.le_refl _))) k a' get' own' soon rfl
  · rcases kept with zero | two | le
    · have marker := still.2
      rw [read64_zero zero] at marker
      exact absurd marker (by decide)
    · exact absurd two kind
    · exact le
  · rcases became_look soon b with same | two | is
    · rw [same]
      exact h soon here
    · exact .inr (.inl two)
    · refine .inr (.inr ?_)
      rw [is]
      exact UInt64.le_iff_toNat_le.mpr le

end PerpUpG0004.PriceLookOrder
