-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import MatcherCheck


/-! How many accounts an accepted `CheckMark` names, the five that it checks and no other, and that the first is a context. -/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.HandlerContract Percolator Percolator.Declared

namespace PerpUpG0004.Matcher.Proofs

theorem check_takes_five (d : Attempt PerpUpG0004.Matcher.entry 3 5) (ok : d.ok) : d.metas.length = 5 :=
  (ran_timed d _ table check_row ok (by decide) unique).1

/-- **An accepted `CheckMark` writes to a context of this program**: account 0 belongs to it, has the length of a context and
starts with its mark. -/
theorem check_context (d : Attempt PerpUpG0004.Matcher.entry 3 5) (ok : d.ok) :
    (d.c.acctOrEmpty (d.key 0)).owner = d.pid ∧ (d.c.acctOrEmpty (d.key 0)).data.size = 232 ∧
      byteArrayReadU32 (d.c.acctOrEmpty (d.key 0)).data 0 = Context.marker := by
  obtain ⟨count, ran⟩ := ran_timed d _ table check_row ok (by decide) unique
  obtain ⟨_, _, specs, -⟩ := met_of_ran d (fun _ => checkHandler d.c.unixTimestamp) (check_safe _) (check_bounded _) count ran (by decide)
  have held := (d.sat_record 0 (Context.accountOf contextSize { writable := true }) rfl rfl rfl rfl
    (UInt64.le_refl _)).mp (specs _ (List.Mem.head _))
  exact ⟨held.2.2.2.1, held.2.2.2.2.1, held.2.2.2.2.2⟩

/-- **So does an accepted quote.** -/
theorem quote_context (d : Attempt PerpUpG0004.Matcher.entry 2 3) (ok : d.ok) :
    (d.c.acctOrEmpty (d.key 0)).owner = d.pid ∧ (d.c.acctOrEmpty (d.key 0)).data.size = 232 ∧
      byteArrayReadU32 (d.c.acctOrEmpty (d.key 0)).data 0 = Context.marker := by
  obtain ⟨_, _, specs, -⟩ := d.met (fun _ => quoteHandler) table quote_row quote_safe quote_bounded ok (by decide) unique
  have held := (d.sat_record 0 contextSpec rfl rfl rfl rfl (UInt64.le_refl _)).mp (specs _ (List.Mem.head _))
  exact ⟨held.2.2.2.1, held.2.2.2.2.1, held.2.2.2.2.2⟩

/-! ### The byte of an operation -/

/-- The table runs `Init` for the byte 0. What the Wrapper's call has to do with it is `init_matcher_order` in SentOrders.lean. -/
theorem init_order : (0, CheckedDispatch.exactly 1 initEntry) ∈ rows := by simp [rows]

/-- **The quote.** Every request in Core's form begins with 2, and the table runs `Quote` for that byte. -/
theorem quote_order (r : MatcherRequest) : r.bytes.head? = some 2 ∧ (2, CheckedDispatch.exactly 3 quoteEntry) ∈ rows :=
  ⟨rfl, by simp [rows]⟩

end PerpUpG0004.Matcher.Proofs
