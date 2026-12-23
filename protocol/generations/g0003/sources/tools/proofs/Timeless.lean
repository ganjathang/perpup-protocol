/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Steps that leave the clock alone. A theorem about "the slot and time of the transaction" needs that nothing
  between the start of an instruction and its clock read moves them; this class carries that through a program.
  `timeless` mirrors `silent` in Steps.lean.
-/
import PerpUpG0003.Steps

namespace PerpUpG0003.Steps

open LeanSVM LeanSVM.CPI LeanSVM.Verify

class Timeless {α : Type} (f : SolanaM α) : Prop where
  keeps : ∀ (s : SvmState) (a : α) (t : SvmState), f s = .ok a t → t.slot = s.slot ∧ t.unixTimestamp = s.unixTimestamp

theorem timeless_ok {α : Type} {m : SolanaM α} [i : Timeless m] {s t : SvmState} {a : α} (e : m s = .ok a t) :
    t.slot = s.slot ∧ t.unixTimestamp = s.unixTimestamp := i.keeps s a t e

instance timeless_bind {α β : Type} (m : SolanaM α) (f : α → SolanaM β) [i : Timeless m] [j : ∀ a, Timeless (f a)] :
    Timeless (m >>= f) := ⟨fun s b t h => by
  obtain ⟨a, u, one, rest⟩ := bind_ok.mp h
  have x := i.keeps s a u one
  have y := (j a).keeps u b t rest
  exact ⟨y.1.trans x.1, y.2.trans x.2⟩⟩

instance {α : Type} (a : α) : Timeless (pure a) := ⟨fun _ _ _ h => by rw [(pure_ok.mp h).2]; exact ⟨rfl, rfl⟩⟩
instance {α : Type} (c : Prop) [Decidable c] (f g : SolanaM α) [i : Timeless f] [j : Timeless g] : Timeless (if c then f else g) := by
  split <;> assumption
instance (c : Bool) (e : UInt64) : Timeless (SolanaM.require c e) := ⟨fun _ _ _ h => by rw [(require_ok.mp h).2]; exact ⟨rfl, rfl⟩⟩
instance (p o : UInt64) : Timeless (loadU8 p o) := ⟨fun _ _ _ h => by cases h; exact ⟨rfl, rfl⟩⟩
instance (p o : UInt64) : Timeless (loadU16 p o) := ⟨fun _ _ _ h => by cases h; exact ⟨rfl, rfl⟩⟩
instance (p o : UInt64) : Timeless (loadU32 p o) := ⟨fun _ _ _ h => by cases h; exact ⟨rfl, rfl⟩⟩
instance (p o : UInt64) : Timeless (loadU64 p o) := ⟨fun _ _ _ h => by cases h; exact ⟨rfl, rfl⟩⟩
instance (p o : UInt64) (v : UInt8) : Timeless (storeU8 p o v) := ⟨fun _ _ _ h => by cases h; exact ⟨rfl, rfl⟩⟩
instance (p o : UInt64) (v : UInt32) : Timeless (storeU32 p o v) := ⟨fun _ _ _ h => by
  rw [store32_ok.mp h]; exact ⟨rfl, rfl⟩⟩
instance (p o v : UInt64) : Timeless (storeU64 p o v) := ⟨fun _ _ _ h => by rw [store64_ok.mp h]; exact ⟨rfl, rfl⟩⟩
instance (n : UInt64) : Timeless (stackAlloc n) := ⟨fun _ _ _ h => by cases h; exact ⟨rfl, rfl⟩⟩

instance (p q : UInt64) : Timeless (pubkeyEq p q) := ⟨fun _ _ _ h => by rw [((pubkeyEq_ok_iff ..).mp h).2]; exact ⟨rfl, rfl⟩⟩
/-- Writing bytes leaves the clock alone. -/
theorem writeBytes_clock (bs : List UInt8) : ∀ (s : SvmState) (p : UInt64),
    (s.writeBytes p bs).slot = s.slot ∧ (s.writeBytes p bs).unixTimestamp = s.unixTimestamp := by
  induction bs with
  | nil => intro s p; exact ⟨rfl, rfl⟩
  | cons b bs ih => intro s p; exact ih (s.writeU8 p b) (p + 1)

theorem pda_clock {a b rc : UInt64} {s t : SvmState} {r : Option (List UInt8 × UInt8)} (h : applyPdaResult a b s r = .ok rc t) :
    t.slot = s.slot ∧ t.unixTimestamp = s.unixTimestamp := by
  unfold applyPdaResult at h
  cases r with
  | none => cases h; exact ⟨rfl, rfl⟩
  | some r =>
    obtain ⟨d, y⟩ := r
    dsimp only at h
    split at h
    · cases h
    simp only [SvmStep.ok.injEq] at h
    rw [← h.2]
    exact writeBytes_clock d (s.writeU8 b y) a

instance (v n o : UInt64) : Timeless (sysSha256 v n o) := ⟨fun s a t h => by
  unfold sysSha256 at h
  split at h
  · cases h
  simp only [SvmStep.ok.injEq] at h
  rw [← h.2]
  exact writeBytes_clock _ _ _⟩
instance (v n g p b : UInt64) : Timeless (sysTryFindProgramAddress v n g p b) := ⟨fun s a t h => by
  unfold sysTryFindProgramAddress tryFindPdaDecoded at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · simp only [SvmStep.ok.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl⟩
  · exact pda_clock h⟩
instance (p : UInt64) : Timeless (sysGetClock p) := ⟨fun s a t h => by
  unfold sysGetClock at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  split at h
  · cases h
  cases h
  exact ⟨rfl, rfl⟩⟩
instance (a : UInt64) : Timeless (AccountView.dataLen a) := ⟨fun _ _ _ h => by rw [(len_ok.mp h).2]; exact ⟨rfl, rfl⟩⟩
instance (p : UInt64) : Timeless (rawLoadU8 p) := ⟨fun _ _ _ h => by cases h; exact ⟨rfl, rfl⟩⟩
instance (p : UInt64) : Timeless (rawLoadU64 p) := ⟨fun _ _ _ h => by cases h; exact ⟨rfl, rfl⟩⟩

/-- Shows that the functions named consist of steps that leave the clock alone. -/
macro "timeless" " [" ds:ident,* "]" : tactic =>
  `(tactic| (unfold $[$ds]*; repeat' (first | refine @timeless_bind _ _ _ _ ?_ (fun _ => ?_) | infer_instance | split)))

end PerpUpG0003.Steps
