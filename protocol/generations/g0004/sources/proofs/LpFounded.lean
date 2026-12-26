/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  `Graduate` and `ReserveMarket`, seen from an account that is there already. Both create accounts, and both check of each
  that it has no data before they do (`unborn`, `reserve_spares`). So none of them is a pool, a token account, a lot or an epoch
  record at the entry. Of the accounts that are there, the two change none but those that a call may write, by key: the runtime
  lets a call change an account only if the call names its key as writable. The program itself writes the new pool record only.

  Called programs are not modelled. Nothing is said here of what they leave in the accounts that they may write.
-/
import PerpUpG0004.EntryProofs
import PerpUpG0004.LpLeaving
import PerpUpG0004.Wrapper.Program

set_option autoImplicit false

namespace PerpUpG0004.LpFounded

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.CallFrame PerpUpG0004.GraduationMoney PerpUpG0004.ReservationProofs PerpUpG0004.EntryProofs
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.LpBank (nameOf)

/-! ### The accounts that keep their bytes -/

/-- The positions of the accounts that a call of `graduate` may write, and of the pool record, which the program writes. -/
def written : List UInt64 := [0, 1, 8, 9, 11, 12, 14, 15, 16, 17, 19, 21, 22, 24, 25, 26]

/-- **What an accepted `graduate` leaves alone, and what it found.** Every account beside the thirty whose key is none of those at
    the positions `written` keeps the bytes `Inside` it, also if it is one of the thirty. At the entry the nine accounts that it
    creates have no data; the reserved market, account 12, and the curve, account 24, have their length and mark. At the end the
    first word of the pool record is the mark of a pool. -/
theorem graduate_spares {room : UInt64 → Nat} {arr data program : UInt64} {u : Unit} {s t : SvmState}
    (h : graduate arr data program s = .ok u t) (e : Laid s arr) (space : Spaced room s arr 30) (lens : Lengths room s arr 30) :
    (∀ x : UInt64, Account x → (∀ i : UInt64, i.toNat < 30 → Beside room (role s arr i) x) →
        (∀ i ∈ written, readPubkey s (x + 8) ≠ nameOf s arr i) → Same x s t) ∧
      (∀ i ∈ unborn, s.readU64 (role s arr i + 80) = 0) ∧
      (s.readU64 (role s arr 12 + 80) = marketSize ∧ s.readU32 (role s arr 12 + 88) = marketMagic) ∧
      (s.readU64 (role s arr 24 + 80) = curveSize ∧ s.readU64 (role s arr 24 + 88) = curveMagic) ∧
      t.readU64 (role s arr 1 + 88) = poolMagic := by
  obtain ⟨ctx, values, clock, c, a, run⟩ := graduation_run h
  obtain ⟨m, n, r⟩ := reached e run.before
  have an := e.accounts.keep r.opening.frame
  have names (i : UInt64) (li : i.toNat < 30) : a.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) :=
    (an.same r.handing.frame i li).trans (e.accounts.same r.opening.frame i li)
  have rule := housed_slots e.accounts.input space lens
  obtain ⟨rule_n, rule_a⟩ := r.housed e rule
  obtain ⟨-, -, -, -, -, -, -, -, -, late, mark⟩ := graduate_words run.after r.entered (space.of names) fun i li => by
    rw [names i li]; exact rule_a.sized _ ⟨i, li, rfl⟩
  have first : Guard (Slots s arr 30) (At s arr written) 11664 s n :=
    r.opening.mono (at_slots (thirty (by decide))) (fun _ q => q.mono (among (by decide))) (at_slots (thirty (by decide)))
  have second : Guard (Slots s arr 30) (At s arr written) 1320 n a := by
    refine r.handing.mono (fun y ⟨i, mi, q⟩ => ?_) (fun y ⟨i, mi, q⟩ => ?_) (at_slots (thirty (by decide)))
    · have li := thirty (l := given) (by decide) i mi
      exact ⟨i, li, q.trans (e.accounts.same r.opening.frame i li)⟩
    · exact ⟨i, among (l := paying) (by decide) i mi,
        q.trans (e.accounts.same r.opening.frame i (thirty (l := paying) (by decide) i mi))⟩
  have both := first.trans second
  refine ⟨fun x ax beside keys => ?_, r.checked.unborn, r.checked.marketMark, r.checked.curveMark, ?_⟩
  · have near : ∀ y, Slots s arr 30 y → Beside room y x := fun y ⟨i, li, q⟩ => by rw [q]; exact beside i li
    have apart : ∀ y, At s arr written y → readPubkey s (x + 8) ≠ readPubkey s (y + 8) := fun y ⟨i, mi, q⟩ => by
      rw [q]; exact keys i mi
    refine (both.spares room x ax near rule apart).trans
      (late room x ax (fun y ⟨i, mi, q⟩ => ?_) (rule_a.sub ?_) fun y ⟨i, mi, q⟩ => ?_)
    · rw [q, names i (moved_small i mi)]; exact beside i (moved_small i mi)
    · rintro y ⟨i, mi, q⟩
      exact ⟨i, moved_small i mi, q.trans (names i (moved_small i mi))⟩
    · have li := thirty (l := altered) (by decide) i mi
      have at_ : At s arr written y := ⟨i, among (l := altered) (by decide) i mi, q.trans (names i li)⟩
      rw [both.frame.key ax near rule, both.frame.key (rule.accounts y ⟨i, li, q.trans (names i li)⟩)
        (fun z k => rule.beside z y k ⟨i, li, q.trans (names i li)⟩) rule]
      exact apart y at_
  · unfold later at mark
    rw [names 1 (by decide), UInt64.add_zero] at mark
    exact mark

/-- **What an accepted `reserveMarket` leaves alone, and what it found.** Every account beside the ten whose key is none of those of
    the payer, the market and the DEX keeps the bytes `Inside` it. At the entry the account of the market has no data. -/
theorem reserve_spares {room : UInt64 → Nat} {arr data program : UInt64} {u : Unit} {s t : SvmState}
    (h : reserveMarket arr data program s = .ok u t) (a : Ten s arr) (deep : 21000 ≤ s.stackSp.toNat)
    (space : Spaced room s arr 10) (lens : Lengths room s arr 10) :
    (∀ x : UInt64, Account x → (∀ i : UInt64, i.toNat < 10 → Beside room (role s arr i) x) →
        (∀ i ∈ [(0 : UInt64), 1, 2], readPubkey s (x + 8) ≠ nameOf s arr i) → Same x s t) ∧
      s.readU64 (role s arr 1 + 80) = 0 := by
  obtain ⟨keys, c, ceiling, buf, seeds, m, n, x, run⟩ := reservation_run h
  have us := to_create_uses (by omega) a.top run.prefix_
  have none_ := to_create_unused a run.prefix_
  obtain ⟨am, rm, f⟩ := ten_of_entry a deep run.prefix_
  have names (i : UInt64) (li : i.toNat < 10) : m.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := a.same f li
  have small {l : List UInt64} (h : l.all (fun i => decide (i.toNat < 10)) = true) : ∀ i ∈ l, i.toNat < 10 := fun i q =>
    of_decide_eq_true (List.all_eq_true.mp h i q)
  have rule := housed_slots a.input space lens
  have g := reserve_guard run.rest am rm
  refine ⟨fun x ax beside keys => ?_, none_⟩
  have low (y : UInt64) (ay : Account y) : Same y s m := fun b hb => us.mem b (by have := ay.1; have := hb.1; have := a.top; omega)
  refine (low x ax).trans (g.spares room x ax (fun y ⟨i, mi, q⟩ => ?_) ((rule.uses us f.setting a.top).sub ?_) fun y ⟨i, mi, q⟩ =>
    ?_)
  · have li := small (l := [0, 1, 2, 3, 4]) (by decide) i mi
    rw [q, names i li]; exact beside i li
  · rintro y ⟨i, mi, q⟩
    have li := small (l := [0, 1, 2, 3, 4]) (by decide) i mi
    exact ⟨i, li, q.trans (names i li)⟩
  · have li := small (l := [0, 1, 2]) (by decide) i mi
    rw [q, names i li, (low x ax).key ax (by decide), (low _ (a.input.acc i li)).key (a.input.acc i li) (by decide)]
    exact keys i mi

/-! ### The two as one -/

/-- An accepted run of one of the two, with the premises about the entry state. `n` is the count of its accounts. The lists are the
    position of the account that the Wrapper itself writes, of the accounts that are there already and that a call may write, and of
    all accounts that a call may write. -/
inductive Accepted (s t : SvmState) (arr program : UInt64) : Nat → List UInt64 → List UInt64 → List UInt64 → Prop where
  /-- `Graduate`: the payer, the share mint, the vault of Core and the curve's two escrows are there already. So are the reserved
      market and the curve, whose marks the program checks. -/
  | graduate {data : UInt64} : graduate arr data program s = .ok () t → Laid s arr →
      Accepted s t arr program 30 [1] [0, 9, 11, 25, 26] [0, 8, 9, 11, 12, 14, 15, 16, 17, 19, 21, 22, 24, 25, 26]
  /-- `ReserveMarket`: the payer and the DEX are there already. -/
  | reserve {data : UInt64} : reserveMarket arr data program s = .ok () t → Ten s arr → 21000 ≤ s.stackSp.toNat →
      Accepted s t arr program 10 [] [0, 2] [0, 1, 2]

/-- An account that is no pool, no token account, no lot and no epoch record, by its length and its first word. -/
def Blank (s : SvmState) (x : UInt64) : Prop :=
  s.readU64 (x + 80) ≠ poolSize ∧ s.readU64 (x + 80) ≠ tokenSize ∧
    (s.readU64 (x + 80) = 0 ∨ s.readU64 (x + 88) ≠ lotMagic ∧ s.readU64 (x + 88) ≠ epochEndMagic)

theorem Blank.empty {s : SvmState} {x : UInt64} (h : s.readU64 (x + 80) = 0) : Blank s x :=
  ⟨by rw [h]; decide, by rw [h]; decide, .inl h⟩

/-- What the history needs to know of such a run. -/
structure Founds (room : UInt64 → Nat) (s t : SvmState) (arr : UInt64) (n : Nat) (own bound js : List UInt64) : Prop where
  input : Input s arr n
  small : ∀ j ∈ own ++ js, j.toNat < n
  spares : ∀ i : UInt64, i.toNat < n → (∀ j ∈ own ++ js, nameOf s arr i ≠ nameOf s arr j) → Same (role s arr i) s t
  /-- What may be written and is not one of the accounts `bound` is none of the accounts that count. -/
  blank : ∀ j ∈ own ++ js, j ∈ bound ∨ Blank s (role s arr j)
  /-- What the Wrapper itself writes is a pool. -/
  born : ∀ j ∈ own, t.readU64 (role s arr j + 88) = poolMagic

/-- The first half of a word. -/
theorem half_word {s : SvmState} {p v : UInt64} (h : s.readU64 p = v) : s.readU32 p = v.toUInt32 := by
  subst h
  have a := (s.readU32 p).toNat_lt
  refine UInt32.toNat_inj.mp ?_
  rw [UInt64.toNat_toUInt32]
  unfold SvmState.readU64
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, Nat.or_mod_two_pow, Nat.mod_eq_of_lt a]
  have z : (s.readU32 (p + 4)).toUInt64.toNat <<< (UInt64.toNat 32 % 64) % 2 ^ 64 % 2 ^ 32 = 0 := by
    rw [show UInt64.toNat 32 % 64 = 32 from rfl, Nat.shiftLeft_eq]
    omega
  rw [z, Nat.or_zero]

theorem accepted_founds {room : UInt64 → Nat} {s t : SvmState} {arr program : UInt64} {n : Nat} {own bound js : List UInt64}
    (h : Accepted s t arr program n own bound js) (space : Spaced room s arr n) (lens : Lengths room s arr n) :
    Founds room s t arr n own bound js := by
  cases h with
  | graduate run e =>
    obtain ⟨spares, unborn_, market, curve, mark⟩ := graduate_spares run e space lens
    refine ⟨e.accounts.input, thirty (by decide), fun i li keys => ?_, fun j m => ?_, fun j m => ?_⟩
    · exact spares _ (e.accounts.input.acc i li) (fun k lk => space k i lk li) fun j m => keys j
        (among (l := written) (by decide) j m)
    · have twelve : Blank s (role s arr 12) := by
        refine ⟨by rw [market.1]; decide, by rw [market.1]; decide, .inr ⟨fun q => ?_, fun q => ?_⟩⟩ <;>
          exact absurd (market.2.symm.trans (half_word q)) (by decide)
      have last : Blank s (role s arr 24) :=
        ⟨by rw [curve.1]; decide, by rw [curve.1]; decide, .inr ⟨by rw [curve.2]; decide, by rw [curve.2]; decide⟩⟩
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
          | exact .inl (by decide)
          | exact .inr twelve
          | exact .inr last
          | exact .inr (.empty (unborn_ _ (by decide)))
    · rw [List.mem_singleton.mp m]; exact mark
  | reserve run a deep =>
    obtain ⟨spares, none_⟩ := reserve_spares run a deep space lens
    refine ⟨a.input, fun j m => ?_, fun i li keys => ?_, fun j m => ?_, fun j m => absurd m List.not_mem_nil⟩
    · simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl <;> decide
    · exact spares _ (a.input.acc i li) (fun k lk => space k i lk li) keys
    · simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl
      · exact .inl (by decide)
      · exact .inr (.empty none_)
      · exact .inl (by decide)

/-! ### `Identity` -/

/-- **An accepted `Identity` has no account and changes nothing.** The first of its input words is the count of its accounts. -/
theorem identity_ok {input : UInt64} {u : Unit} {s t : SvmState} (h : runIdentity input s = .ok u t) :
    s.readU64 input = 0 ∧ t = s := by
  unfold runIdentity shape at h
  simp only [bind_assoc] at h
  past h
  past h
  take_step count v q at h
  obtain ⟨e, rfl⟩ := load64_ok.mp q
  take_step _x v q at h
  obtain ⟨z, rfl⟩ := require_ok.mp q
  past h
  past h
  rw [UInt64.add_zero] at e
  exact ⟨e.symm.trans (eq_of_beq z), (require_ok.mp h).2⟩

end PerpUpG0004.LpFounded
