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
    first word of the pool record is the mark of a pool. The program itself makes none of the thirty a lot or an epoch record: one
    that is none at the entry is none at the end, if no call makes it one (`Harmless`). -/
theorem graduate_spares {room : UInt64 → Nat} {arr data program : UInt64} {u : Unit} {s t : SvmState}
    (h : graduate arr data program s = .ok u t) (e : Laid s arr) (space : Spaced room s arr 30) (lens : Lengths room s arr 30) :
    (∀ x : UInt64, Account x → (∀ i : UInt64, i.toNat < 30 → Beside room (role s arr i) x) →
        (∀ i ∈ written, readPubkey s (x + 8) ≠ nameOf s arr i) → Same x s t) ∧
      (∀ i ∈ unborn, s.readU64 (role s arr i + 80) = 0) ∧
      (s.readU64 (role s arr 12 + 80) = marketSize ∧ s.readU32 (role s arr 12 + 88) = marketMagic) ∧
      (s.readU64 (role s arr 24 + 80) = curveSize ∧ s.readU64 (role s arr 24 + 88) = curveMagic) ∧
      t.readU64 (role s arr 1 + 88) = poolMagic ∧
      ∀ (U : Pubkey) (x : UInt64), Slots s arr 30 x → Harmless U (Slots s arr 30) s x → Plain U s x → Plain U t x := by
  obtain ⟨ctx, values, clock, c, a, run⟩ := graduation_run h
  obtain ⟨m, n, r⟩ := reached e run.before
  have an := e.accounts.keep r.opening.frame
  have names (i : UInt64) (li : i.toNat < 30) : a.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) :=
    (an.same r.handing.frame i li).trans (e.accounts.same r.opening.frame i li)
  have rule := housed_slots e.accounts.input space lens
  obtain ⟨rule_n, rule_a⟩ := r.housed e rule
  obtain ⟨-, -, -, -, -, -, -, -, -, late, mark, marks⟩ := graduate_words run.after r.entered (space.of names) fun i li => by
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
  refine ⟨fun x ax beside keys => ?_, r.checked.unborn, r.checked.marketMark, r.checked.curveMark, ?_, fun U x m fair p => ?_⟩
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
  · have slots : Slots a arr 30 = Slots s arr 30 := funext fun y => propext (by
      constructor <;> rintro ⟨i, l, q⟩ <;> exact ⟨i, l, by first | exact q.trans (names i l) | exact q.trans (names i l).symm⟩)
    refine marks U x (slots ▸ m) ?_ (both.frame.plain (fun _ k => k) rule m fair p)
    rw [slots]; exact fair.of both.frame.setting (both.frame.names (fun _ k => k) rule)

/-- **What an accepted `reserveMarket` leaves alone, and what it found.** Every account beside the ten whose key is none of those of
    the payer, the market and the DEX keeps the bytes `Inside` it. At the entry the account of the market has no data. The
    program itself makes none of the ten a lot or an epoch record (`Harmless`). -/
theorem reserve_spares {room : UInt64 → Nat} {arr data program : UInt64} {u : Unit} {s t : SvmState}
    (h : reserveMarket arr data program s = .ok u t) (a : Ten s arr) (deep : 21000 ≤ s.stackSp.toNat)
    (space : Spaced room s arr 10) (lens : Lengths room s arr 10) :
    (∀ x : UInt64, Account x → (∀ i : UInt64, i.toNat < 10 → Beside room (role s arr i) x) →
        (∀ i ∈ [(0 : UInt64), 1, 2], readPubkey s (x + 8) ≠ nameOf s arr i) → Same x s t) ∧
      s.readU64 (role s arr 1 + 80) = 0 ∧
      ∀ (U : Pubkey) (x : UInt64), Slots s arr 10 x → Harmless U (Slots s arr 10) s x → Plain U s x → Plain U t x := by
  obtain ⟨keys, c, ceiling, fee, buf, seeds, m, n, x, run⟩ := reservation_run h
  have us := to_create_uses (by omega) a.top run.prefix_
  have none_ := to_create_unused a run.prefix_
  obtain ⟨am, rm, f⟩ := ten_of_entry a deep run.prefix_
  have names (i : UInt64) (li : i.toNat < 10) : m.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := a.same f li
  have small {l : List UInt64} (h : l.all (fun i => decide (i.toNat < 10)) = true) : ∀ i ∈ l, i.toNat < 10 := fun i q =>
    of_decide_eq_true (List.all_eq_true.mp h i q)
  have rule := housed_slots a.input space lens
  have g := reserve_guard run.rest am rm
  refine ⟨fun x ax beside keys => ?_, none_, fun U x h fair p => ?_⟩
  rotate_left
  · refine g.frame.plain (L := Slots s arr 10) (fun y ⟨i, mi, q⟩ => ?_) (rule.uses us f.setting a.top) h (fair.of f.setting
      (CallFrame.names_of_bytes rule.accounts fun y ym b l _ => us.mem b (by have := (rule.accounts y ym).1; have := a.top; omega)))
      (p.low (rule.accounts x h) fun y l => us.mem y (by have := a.top; omega))
    have li := small (l := [0, 1, 2, 3, 4]) (by decide) i mi
    exact ⟨i, li, q.trans (names i li)⟩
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

/-! ### The keys that the two compare -/

/-- The DEX of Core, a constant of the program. -/
def dex : Pubkey := ⟨DEX_0, DEX_1, DEX_2, DEX_3⟩

section
variable {k n : Nat} {s v : SvmState} {arr j : UInt64} {w0 w1 w2 w3 : UInt64}

/-- A signer flag that a run reads before anything but stack was written is that of the entry. -/
theorem signs_back (i : Input s arr n) (us : Uses k s v) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (l : j.toNat < n)
    (h : (v.readU8 (v.readU64 (arr + 8 * j) + 1) != 0) = true) : s.readU8 (role s arr j + 1) ≠ 0 := by
  rw [i.same us.ran j l, us.byte (near (i.acc j l) top).1 (by decide)] at h
  simpa using h

/-- So is a key. -/
theorem key_back (i : Input s arr n) (us : Uses k s v) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (l : j.toNat < n)
    (h : decide (readPubkey v (AccountView.keyPtr (v.readU64 (arr + 8 * j))) = ⟨w0, w1, w2, w3⟩) = true) :
    nameOf s arr j = ⟨w0, w1, w2, w3⟩ := by
  rw [i.same us.ran j l] at h
  exact (us.name (near (i.acc j l) top).1 (o := 8) (by decide)).symm.trans (of_decide_eq_true h)
end

/-- An accepted `graduate` has found that the payer signs and that account 11 is the vault. -/
theorem graduate_known {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : graduate arr data program s = .ok u t)
    (e : Laid s arr) : s.readU8 (role s arr 0 + 1) ≠ 0 ∧ nameOf s arr 11 = LpKeys.vault := by
  obtain ⟨ctx, values, clock, c, a, run⟩ := graduation_run h
  have h := run.before
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := e.top; have room := e.room
  rw [handover_split] at h
  take_step r m first at h
  clear h
  unfold toChecked at first
  have n64 : Ctx.block.toNat = 64 := rfl
  have n56 : Val.block.toNat = 56 := rfl
  have n40 : (40 : UInt64).toNat = 40 := rfl
  take_step ctx' v1 al1 at first
  take_step values' v2 al2 at first
  take_step clock' v3 al3 at first
  obtain ⟨p1, sp1, u1⟩ := alloc_ok al1 (by decide) (by omega)
  have z1 : v1.stackSp.toNat = ctx'.toNat := by rw [sp1]
  obtain ⟨p2, sp2, u2⟩ := alloc_ok al2 (by decide) (by omega)
  have z2 : v2.stackSp.toNat = values'.toNat := by rw [sp2]
  obtain ⟨p3, sp3, u3⟩ := alloc_ok al3 (by decide) (by omega)
  rw [z1] at p2
  rw [z2] at p3
  rw [n64] at p1 u1; rw [n56] at p2 u2; rw [n40] at p3 u3
  take_step rc v4 ck at first
  have clocked := clock_wrote ck (by omega)
  past first
  take_step _x v5 d1 at first
  take_step _x v6 d2 at first
  take_step _x v7 d3 at first
  have o0 : (ctx' + Ctx.list).toNat = ctx'.toNat := by rw [show ctx' + Ctx.list = ctx' from UInt64.add_zero _]
  have o8 : (ctx' + Ctx.data).toNat = ctx'.toNat + 8 := plus (show ctx'.toNat + 8 < _ by omega)
  have o16 : (ctx' + Ctx.program).toNat = ctx'.toNat + 16 := plus (show ctx'.toNat + 16 < _ by omega)
  have us : Uses 160 s v7 := (((((u1.trans u2).trans u3).wrote clocked (by omega)).wrote (stored64 d1 (by omega))
    (by omega)).wrote (stored64 d2 (by omega)) (by omega)).wrote (stored64 d3 (by omega)) (by omega)
  take_step _x v8 fixed at first
  clear first
  have i := e.accounts.input
  steps [checkFixed, GraduationProofs.acc_ok, keyAt, signer_ok, LpSteps.is_ok] at fixed
  obtain ⟨payer, _, _, w, _, _, key, -, -, -, -, -, -, -, safe, -⟩ := fixed
  obtain rfl := (LpSteps.writes_ok w).symm
  obtain rfl := (reads key).symm
  exact ⟨signs_back i us top (by decide) payer, key_back i us top (by decide) safe⟩

/-- An accepted `reserveMarket` has found that the payer signs and that account 2 is the DEX. -/
theorem reserve_known {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : reserveMarket arr data program s = .ok u t)
    (a : Ten s arr) : s.readU8 (role s arr 0 + 1) ≠ 0 ∧ nameOf s arr 2 = dex := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := a.top; have room := a.room
  obtain ⟨keys, c, ceiling, fee, buf, seeds, m, n, x, run⟩ := reservation_run h
  have h := run.prefix_
  unfold toCreate at h
  have n184 : Keys.block.toNat = 184 := rfl
  have n136 : Keys.number.toNat = 136 := rfl
  take_step k v0 al at h
  obtain ⟨e, sp0, u0⟩ := alloc_ok al (by decide) (by omega)
  rw [n184] at e u0
  past h
  take_step _x v1 d1 at h
  have o : (k + Keys.number).toNat = k.toNat + 136 := plus (show k.toNat + 136 < _ by omega)
  have us : Uses 184 s v1 := u0.wrote (stored64 d1 (by omega)) (by omega)
  take_step _x v2 fixed at h
  clear h
  steps [checkReserveFixed, GraduationProofs.acc_ok, keyAt, signer_ok, LpSteps.is_ok] at fixed
  obtain ⟨payer, _, _, w0, _, _, w1, _, _, w2, named, -⟩ := fixed
  obtain rfl := (LpSteps.writes_ok w0).symm
  obtain rfl := (LpSteps.writes_ok w1).symm
  obtain rfl := (LpSteps.writes_ok w2).symm
  exact ⟨signs_back a.input us top (by decide) payer, key_back a.input us top (by decide) named⟩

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

/-- The positions in the list of `Graduate` of the share mint, which is compared with the curve record, and of the curve's two
    escrows, which `Graduate` leaves to the Curve to check. The list of `ReserveMarket` has none of them among `bound`. -/
def loose : List UInt64 := [9, 25, 26]

/-- What the history needs to know of such a run. -/
structure Founds (room : UInt64 → Nat) (s t : SvmState) (arr : UInt64) (n : Nat) (own bound js : List UInt64) : Prop where
  input : Input s arr n
  small : ∀ j ∈ own ++ js, j.toNat < n
  low : ∀ j ∈ bound, j.toNat < n
  spares : ∀ i : UInt64, i.toNat < n → (∀ j ∈ own ++ js, nameOf s arr i ≠ nameOf s arr j) → Same (role s arr i) s t
  /-- What may be written and is not one of the accounts `bound` is none of the accounts that count. -/
  blank : ∀ j ∈ own ++ js, j ∈ bound ∨ Blank s (role s arr j)
  /-- Of the accounts `bound` all but those at the positions `loose` sign or have the key of the vault or of the DEX. -/
  known : ∀ j ∈ bound, j ∈ loose ∨ s.readU8 (role s arr j + 1) ≠ 0 ∨ nameOf s arr j = LpKeys.vault ∨ nameOf s arr j = dex
  /-- What the Wrapper itself writes is a pool. -/
  born : ∀ j ∈ own, t.readU64 (role s arr j + 88) = poolMagic
  /-- The Wrapper itself makes none of its accounts a lot or an epoch record: one that is none at the entry is none at the exit, if
      no call makes it one (`Harmless`). -/
  plain : ∀ (U : Pubkey) (x : UInt64), Slots s arr n x → Harmless U (Slots s arr n) s x → Plain U s x → Plain U t x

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
    obtain ⟨spares, unborn_, market, curve, mark, marks⟩ := graduate_spares run e space lens
    refine ⟨e.accounts.input, thirty (by decide), thirty (by decide), fun i li keys => ?_, fun j m => ?_, fun j m => ?_,
      fun j m => ?_, marks⟩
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
    · obtain ⟨payer, safe⟩ := graduate_known run e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl
      · exact .inr (.inl payer)
      · exact .inl (by decide)
      · exact .inr (.inr (.inl safe))
      · exact .inl (by decide)
      · exact .inl (by decide)
    · rw [List.mem_singleton.mp m]; exact mark
  | reserve run a deep =>
    obtain ⟨spares, none_, marks⟩ := reserve_spares run a deep space lens
    refine ⟨a.input, fun j m => ?_, LpTerminal.small rfl, fun i li keys => ?_, fun j m => ?_, fun j m => ?_,
      fun j m => absurd m List.not_mem_nil, marks⟩
    · simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl <;> decide
    · exact spares _ (a.input.acc i li) (fun k lk => space k i lk li) keys
    · simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl
      · exact .inl (by decide)
      · exact .inr (.empty none_)
      · exact .inl (by decide)
    · obtain ⟨payer, named⟩ := reserve_known run a
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact .inr (.inl payer)
      · exact .inr (.inr (.inr named))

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

/-! ### `AssertPortfolio` -/

instance (a : UInt64) : Reads (ownedByCore a) := by mere_reads [ownedByCore]
instance (a : UInt64) : Reads (requirePortfolio a) := by mere_reads [requirePortfolio]
instance (a n : UInt64) : Reads (requireMarket a n) := by mere_reads [requireMarket]
instance (l k n f : UInt64) : Reads (seeLeg l k n f) := by mere_reads [seeLeg]
instance (p m n : UInt64) : Reads (findLeg p m n) := by mere_reads [findLeg]
instance (m d r : UInt64) : Reads (worth m d r) := by mere_reads [worth]
instance (d x r e : UInt64) : Reads (checkHeld d x r e) := by mere_reads [checkHeld]
instance (d p g e : UInt64) : Reads (checkMoney d p g e) := by mere_reads [checkMoney]
instance (p m d : UInt64) : Reads (assertPortfolio p m d) := by mere_reads [assertPortfolio]

/-- **`AssertPortfolio` only reads**: it leaves the whole state as it is, so it makes no call either. -/
theorem asserting_same {portfolio market data : UInt64} {u : Unit} {s t : SvmState}
    (h : assertPortfolio portfolio market data s = .ok u t) : t = s := reads h

end PerpUpG0004.LpFounded
