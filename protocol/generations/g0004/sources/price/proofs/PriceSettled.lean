-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import PerpUpG0004.PriceStep

/-!
# Nothing depends on the flag "settled"

Apart from the other files, because the rule that sets the flag may still change: whatever it is, `M`, price,
confidence, gap and every other field are the same with and without the flag.
-/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query

namespace PerpUpG0004.PriceSettled
open PerpUpG0004.Price PerpUpG0004.PriceStep

/-- What a look writes apart from the flag "settled" and its counter. -/
def apart_ (r : Price.Step) : Price.Step := { r with calm := 0, settled := 0 }

theorem bind_eval {α β : Type} (v : Scalar α) (f : α → Scalar β) :
    (v >>= f).eval = v.eval.bind fun a => (f a).eval := rfl

theorem map_bind {α β γ : Type} (v : Except UInt64 α) (f g : α → Except UInt64 β) (k : β → γ)
    (same : ∀ a, (f a).map k = (g a).map k) : (v.bind f).map k = (v.bind g).map k := by
  cases v with
  | error => rfl
  | ok a => exact same a

/-- **Nothing depends on "settled".** Two states that differ only in the flag and its counter lead, with the same look at
the same time, to the same result in every other field, or are refused alike. -/
theorem settled_apart (s : State) (calm settled : UInt64) (x : Looked) (slot time : UInt64) :
    (step { s with calm := calm, settled := settled } x slot time).eval.map apart_ =
      (step s x slot time).eval.map apart_ := by
  unfold step
  dsimp only
  simp only [bind_eval]
  refine map_bind _ _ _ _ fun _ => map_bind _ _ _ _ fun _ => map_bind _ _ _ _ fun _ => map_bind _ _ _ _ fun _ =>
    map_bind _ _ _ _ fun _ => rfl

end PerpUpG0004.PriceSettled
