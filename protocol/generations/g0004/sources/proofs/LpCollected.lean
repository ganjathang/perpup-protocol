/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The collection of a settled lot, `Wrapper.collectLocked`, from its entry to its exit: the one payment it can order, what an
  accepted run has checked, and what stays as it was. Nothing is assumed about what the called program writes. Where a
  statement says what stays, its premise is about the entry: the state records the lengths of the accounts (`Lengths`).
-/
import PerpUpG0004.LpSteps
import PerpUpG0004.LpModel

set_option autoImplicit false

namespace PerpUpG0004.LpCollected

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpSteps
open PerpUpG0004.CallRules (Frames KeyApart address_same AddressOf)
open PerpUpG0004.CallFrame (Beside Spaced Same Sized Lengths Slots Housed housed_slots Harmless Plain)

/-- The accounts of the instruction: 0 holder, 1 pool, 2 lot, 3 epoch record, 4 release escrow, 5 the holder's quote account,
    6 quote mint, 7 Token program. -/
abbrev role (s : SvmState) (arr i : UInt64) : UInt64 := s.readU64 (arr + 8 * i)

/-- What the program computes for the lot out of the epoch record. -/
def dueOf (s : SvmState) (lot record : UInt64) : UInt64 :=
  lotPayment (s.readU64 (lot + 88 + Lot.start)) (s.readU64 (lot + 88 + Lot.lock)) (s.readU64 (record + 88 + End.shares)) (s.readU64 (record + 88 + End.payment))

/-- The recorded amount that settled lots have not collected yet, and the balance of a token account. -/
def unpaid (s : SvmState) (pool : UInt64) : UInt64 := s.readU64 (pool + 88 + Pool.settledUnpaid)
def held (s : SvmState) (account : UInt64) : UInt64 := s.readU64 (account + 88 + tokenAmount)

/-- `s` with the pool's unpaid amount lowered by `due`, and nothing else changed. -/
def lowered (s : SvmState) (pool due : UInt64) : SvmState := s.writeU64 (pool + 88 + Pool.settledUnpaid) (unpaid s pool - due)

/-- The transfer of `due` out of the release escrow to account 5, naming the pool as signer. When it is ordered, account 5 is a
    quote account of the holder that the lot records and is not frozen, and all memory of the accounts is that of the entry
    with the unpaid amount lowered. -/
def Ordered (s : SvmState) (a : UInt64 → UInt64) (due : UInt64) : Calls := fun m j =>
  Asks ⟨a 7, a 4, a 6, a 5, a 1, due⟩ m j ∧ Usable { s with mem := m } (a 5) quoteMint (readPubkey s (a 2 + 88 + Lot.holder)) ∧
    ∀ b : UInt64, ACC_MEM_LO.toNat ≤ b.toNat → m b = (lowered s (a 1) due).mem b

/-- What an accepted run has checked and done, whatever the called program did. -/
structure Collected (s t : SvmState) (a : UInt64 → UInt64) (program due : UInt64) : Prop where
  signed : s.readU8 (a 0 + 1) ≠ 0
  pool : IsPool s (a 1) program
  escrow : readPubkey s (a 4 + 8) = readPubkey s (a 1 + 88 + Pool.releaseEscrow)
  mint : readPubkey s (a 6 + 8) = quoteMint
  token : readPubkey s (a 7 + 8) = tokenProgram
  lot : IsLot s (a 2) (a 1) (a 0) program
  unused : s.readU8 (a 2 + 88 + Lot.used) = 0
  dest : Usable s (a 5) quoteMint (readPubkey s (a 0 + 8))
  record : IsEnd s (a 3) program (s.readU64 (a 2 + 88 + Lot.epoch))
  inside : lotInside (s.readU64 (a 2 + 88 + Lot.start)) (s.readU64 (a 2 + 88 + Lot.lock)) (s.readU64 (a 3 + 88 + End.shares)) = true
  least : due ≤ unpaid s (a 1)
  /-- The balance of the escrow is read again after the payment. The words are compared, so this is a difference of 64-bit
      words, also when the escrow held less than `due`. -/
  left : a 2 ≠ a 4 → held t (a 4) = held s (a 4) - due
  closed : Closed t (a 2)

/-- Every account that is `Beside` those of the instruction, is not the lot, and has not the key of the escrow or of the
    destination if the transfer names it, ends as `lowered` has it. This also speaks of accounts that the instruction is not given. -/
def Spares (room : UInt64 → Nat) (s t : SvmState) (a : UInt64 → UInt64) (due : UInt64) : Prop :=
  ∀ x : UInt64, Account x → (∀ i : UInt64, i.toNat < 8 → Beside room (a i) x) → x ≠ a 2 →
    (x ∈ [a 4, a 6, a 5, a 1] → ∀ y ∈ [a 4, a 5], readPubkey s (x + 8) ≠ readPubkey s (y + 8)) → Same x (lowered s (a 1) due) t

theorem write_same {s t : SvmState} {p v y : UInt64} (e : t.mem y = s.mem y) : (t.writeU64 p v).mem y = (s.writeU64 p v).mem y := by
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, e]

theorem byte_at {s t : SvmState} {x o : UInt64} (h : Same x s t) (a : Account x) (l : o.toNat ≤ 4096) : t.readU8 (x + 88 + o) = s.readU8 (x + 88 + o) := by
  have big := a.2
  have e1 : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  have e : (x + 88 + o).toNat = x.toNat + 88 + o.toNat := by rw [plus (by omega), e1]
  exact h _ ⟨by omega, by omega, by omega⟩

theorem name_at {s t : SvmState} {x o : UInt64} (h : Same x s t) (a : Account x) (l : o.toNat ≤ 4000) : readPubkey t (x + 88 + o) = readPubkey s (x + 88 + o) := by
  have big := a.2
  have e1 : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  have e : (x + 88 + o).toNat = x.toNat + 88 + o.toNat := by rw [plus (by omega), e1]
  exact key_same (by omega) fun b y z => h b ⟨by omega, by omega, by omega⟩

theorem length_at {s t : SvmState} {x : UInt64} (h : Same x s t) (a : Account x) : t.readU64 (x + 80) = s.readU64 (x + 80) := by
  have big := a.2
  have e : (x + 80).toNat = x.toNat + 80 := plus (by simp; omega)
  exact read64_same (by omega) fun b y z => h b ⟨by omega, by omega, by omega⟩

/-- A usable token account stays one while its bytes stay. -/
theorem usable_moved {s t : SvmState} {x : UInt64} {m o : Pubkey} (h : Usable s x m o) (e : Same x s t) (a : Account x) : Usable t x m o := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have z := name_at (o := 0) e a (by decide)
  rw [UInt64.add_zero] at z
  exact ⟨(e.key a (by decide)).trans h1, (length_at e a).trans h2, z.trans h3, (name_at e a (by decide)).trans h4, (byte_at e a (by decide)).trans h5⟩

theorem counter_at {x : UInt64} (a : Account x) : (x + 88 + Pool.settledUnpaid).toNat = x.toNat + 696 := by
  have big := a.2
  have e1 : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  have e := plus (p := x + 88) (n := Pool.settledUnpaid) (by rw [e1]; change _ + 608 < _; omega)
  rw [e, e1]; rfl

theorem lowered_wrote (s : SvmState) {pool due : UInt64} (a : Account pool) : Wrote (pool.toNat + 696) 8 s (lowered s pool due) := by
  have e := counter_at a
  have big := a.2
  have w := wrote64 s (p := pool + 88 + Pool.settledUnpaid) (v := unpaid s pool - due) (by omega)
  rwa [e] at w

/-- Lowering the pool's word leaves every other account as it is. -/
theorem lowered_same (s : SvmState) {pool x due : UInt64} (a : Account pool) (d : Aside pool x) (n : x ≠ pool) : Same x s (lowered s pool due) := fun b h =>
  (lowered_wrote s a).mem b (by
    have h1 := h.1; have h2 := h.2.1
    rcases d with e | d | d
    · exact absurd e.symm n
    · omega
    · omega)

/-- It leaves the key of every account as it is, also the pool's own. -/
theorem lowered_name (s : SvmState) {pool x due : UInt64} (a : Account pool) (d : Aside pool x) (ax : Account x) :
    readPubkey (lowered s pool due) (x + 8) = readPubkey s (x + 8) :=
  address_same ax fun b h => (lowered_wrote s a).mem b (by
    have h1 := h.1; have h2 := h.2
    rcases d with e | d | d
    · subst e; omega
    · omega
    · omega)

/-- The recorded length and the length in the header stay when the pool's word is lowered. -/
theorem lowered_sized {room : UInt64 → Nat} {s : SvmState} {pool y due : UInt64} (h : Sized room s y) (a : Account pool)
    (d : Aside pool y)
    (ay : Account y) : Sized room (lowered s pool due) y :=
  h.data ay d rfl fun b far => (lowered_wrote s a).mem b (by omega)

/-- **The collection of a settled lot.** It makes at most one call, also when it fails: the order `Ordered`, for the amount that
    the program computes for the lot. An amount of zero is no order. An accepted run has checked and done what `Collected` says,
    whatever the called program did, and if the state records the lengths of the accounts (`Lengths`), it `Spares` everything
    else. -/
theorem collect_orders {arr program : UInt64} {s : SvmState} (i : Input s arr 8) (own : Near s program)
    (room : 2048 ≤ s.stackSp.toNat) :
    let a := role s arr
    let due := dueOf s (a 2) (a 3)
    Runs (if due = 0 then [] else [Ordered s a due]) (fun t => Collected s t a program due ∧ (∀ room, Lengths room s arr 8 →
        Spares room s t a due) ∧ ∀ room, Lengths room s arr 8 → Spaced room s arr 8 → ∀ (U : Pubkey) (j : UInt64), j.toNat < 8 →
          Harmless U (Slots s arr 8) s (a j) → Plain U s (a j) → Plain U t (a j))
      (collectLocked arr program) s := by
  intro a due
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have in' (k : UInt64) (h : k.toNat < 8) : Account (a k) := i.acc k h
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have n0 := near (in' 0 (by decide)) top; have n1 := near (in' 1 (by decide)) top; have n2 := near (in' 2 (by decide)) top; have n3 := near (in' 3 (by decide)) top
  have n4 := near (in' 4 (by decide)) top; have n5 := near (in' 5 (by decide)) top; have n6 := near (in' 6 (by decide)) top; have n7 := near (in' 7 (by decide)) top
  unfold collectLocked
  refine next_acc <| next_acc <| next_acc <| next_acc <| next_acc <| next_acc <| next_signed fun c1 => next_writes <| next_writes <| next_writes <| next_writes <|
    next_writes <| .next fun _ t1 pl => ?_
  obtain ⟨rfl, u1, isPool⟩ := pool_ok pl (by omega)
  refine next_key fun e4 => next_quote fun e6 => next_acc ?_
  rw [i.same u1.ran 7 (by decide)]
  refine next_token fun e7 => .next fun _ t2 lt => ?_
  obtain ⟨rfl, u2, isLot⟩ := lot_ok lt (by have := u1.room; omega)
  have u12 := u1.trans u2
  refine next_load8 <| next_require fun fresh => .next fun ok t3 us => ?_
  obtain ⟨rfl, usable'⟩ := usable_ok us
  refine next_require fun yes => next_acc <| next_load64 ?_
  rw [i.same u12.ran 3 (by decide), u12.word n2.2 (by decide)]
  refine .next fun _ t4 en => ?_
  obtain ⟨rfl, u3, isEnd⟩ := end_ok en (by have := u12.room; omega)
  have u := u12.trans u3
  have e4s : settingOf t4 = settingOf s := (setting_ok en).trans ((setting_ok us).trans ((setting_ok lt).trans (setting_ok pl)))
  refine .next fun due' t4' dk => ?_
  obtain ⟨insideB, hdue, ht⟩ := due_checked dk
  obtain rfl := ht.symm
  rw [u.word n2.2 (by decide), u.word n2.2 (by decide), u.word n3.2 (by decide)] at insideB
  rw [u.word n2.2 (by decide), u.word n2.2 (by decide), u.word n3.2 (by decide), u.word n3.2 (by decide)] at hdue
  have dd : due' = due := hdue
  subst dd
  clear hdue
  refine .next fun _ t5 l5 => next_balance <| .next fun args s0 al => .next fun _ s1 st1 => .next fun _ t6 st2 => ?_
  have e5s : settingOf t5 = settingOf s := (setting_ok l5).trans e4s
  obtain ⟨least, l5⟩ := lower_ok l5
  rw [u.word n1.2 (by decide)] at least l5
  have r5 : Ran 648 s t5 := by rw [l5]; exact ran_field u.ran (in' 1 (by decide)) (by decide)
  obtain rfl := store64_ok.mp st1
  obtain rfl := store64_ok.mp st2
  have q1 := r5.room; have q2 := r5.low
  obtain ⟨us', sp, e, m1, m2⟩ := prepared (mint := a 6) (amount := due) al (by omega)
  have r6 := r5.trans us'.ran
  refine next_acc ?_
  rw [i.same r6 7 (by decide)]
  have e6s : settingOf ((s0.writeU64 (args + 0) (a 6)).writeU64 (args + 8) due) = settingOf s := (setting_ok al).trans e5s
  generalize s6e : (s0.writeU64 (args + 0) (a 6)).writeU64 (args + 8) due = s6 at us' sp m1 m2 r6 e6s ⊢
  -- the accounts when the payment is ordered
  have high5 (b : UInt64) (l : ACC_MEM_LO.toNat ≤ b.toNat) : t5.mem b = (lowered s (a 1) due).mem b := by
    rw [l5]; exact write_same (u.mem b (by omega))
  have high (b : UInt64) (l : ACC_MEM_LO.toNat ≤ b.toNat) : s6.mem b = (lowered s (a 1) due).mem b := (us'.mem b (by omega)).trans (high5 b l)
  have q := (u1.name n6.1 (by decide)).symm.trans e6
  have mine : Usable s (a 5) quoteMint (readPubkey s (a 0 + 8)) := by
    have k := (usable' yes).same u12 n5
    rw [u12.name n6.1 (by decide), q, show readPubkey _ (AccountView.keyPtr (a 0)) = _ from u12.name n0.1 (by decide)] at k
    exact k
  have lotS : IsLot s (a 2) (a 1) (a 0) program := isLot.same u1 n2 n1.1 n0.1 own
  have p1 := in' 1 (by decide)
  have two : a 2 ≠ a 1 := fun same => by
    have x := lotS.2.1
    rw [same, isPool.2.1] at x
    exact absurd x (by decide)
  have five : a 5 ≠ a 1 := fun same => by
    have x := mine.2.1
    rw [same, isPool.2.1] at x
    exact absurd x (by decide)
  have pay := escrow_runs (c := Ordered s a due) (K := fun x => x ∈ [a 4, a 6, a 5, a 1]) (W := fun x => x ∈ [a 4, a 5])
    (token := a 7) (source := a 4) (dest := a 5) (pool := a 1) (args := args) (s := s6)
    (by rw [sp]; omega) (by rw [sp]; omega) (by rw [sp]; omega) (in' 4 (by decide)) (by rw [m1]; exact in' 6 (by decide)) (in' 5 (by decide)) p1
    (by rw [m1]; exact fun _ h => h) (by simp) (by simp)
    (by
      intro y m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact in' 4 (by decide)
      · exact in' 5 (by decide))
    (fun m j k p => by
      rw [m1, m2] at p
      have all (b : UInt64) (l : ACC_MEM_LO.toNat ≤ b.toNat) : m b = (lowered s (a 1) due).mem b := (k b (by rw [sp]; omega)).trans (high b l)
      refine ⟨p, ?_, all⟩
      rw [← lotS.2.2.2.2.2]
      refine usable_moved mine (fun b h => ?_) (in' 5 (by decide))
      exact (all b (by have := (in' 5 (by decide)).1; have := h.1; omega)).trans
        (lowered_same s p1 (i.apart 1 5 (by decide) (by decide)) five b h))
  rw [m2] at pay
  rw [← List.append_nil (if due = 0 then [] else [Ordered s a due])]
  refine .part pay.1 fun _ t7 e7' => next_balance <| next_require fun bal => .done fun _ t e' => ?_
  obtain ⟨-, framed, steady⟩ := pay.2 _ _ e7'
  obtain ⟨shut, rest⟩ := lot_closed e' (in' 2 (by decide)) (in' 0 (by decide)) (i.apart 2 0 (by decide) (by decide))
  replace rest : ∀ y : UInt64, (y.toNat < (a 2).toNat ∨ (a 2).toNat + 192 ≤ y.toNat) → (y.toNat < (a 0).toNat + 72 ∨ (a 0).toNat + 80 ≤ y.toNat) →
      t.mem y = t7.mem y := rest
  have field (x : UInt64) (ax : Account x) : (x + 88 + tokenAmount).toNat = x.toNat + 152 := by
    have big := ax.2
    have e1 : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
    have e := plus (p := x + 88) (n := tokenAmount) (by rw [e1]; change _ + 64 < _; omega)
    rw [e, e1]; rfl
  refine ⟨⟨c1, isPool, ?_, q, (u1.name n7.1 (by decide)).symm.trans e7, lotS, ?_, mine, isEnd.same u n3 own, insideB, least, fun apart => ?_, shut⟩,
    fun big lens x ax beside other keys => ?_, fun big lens spaced U j lj fair p => ?_⟩
  · exact (u1.name n4.1 (by decide)).symm.trans (e4.trans (u1.name n1.2 (by decide)))
  · exact (u12.byte n2.2 (by decide)).symm.trans (eq_of_beq fresh)
  · have a4 := in' 4 (by decide)
    have x1 := a4.1; have x2 := a4.2
    have f := field _ a4
    have after : held t (a 4) = held t7 (a 4) := read64_same (by omega) fun b l m => rest b (by
        rcases i.apart 2 4 (by decide) (by decide) with e | d | d
        · exact absurd e apart
        · change (a 2).toNat + 10328 ≤ (a 4).toNat at d; omega
        · change (a 4).toNat + 10328 ≤ (a 2).toNat at d; omega) (by
        rcases i.apart 0 4 (by decide) (by decide) with e | d | d
        · change a 0 = a 4 at e; rw [e]; omega
        · change (a 0).toNat + 10328 ≤ (a 4).toNat at d; omega
        · change (a 4).toNat + 10328 ≤ (a 0).toNat at d; omega)
    have before : held t5 (a 4) = held s (a 4) := read64_same (by omega) fun b l m => (high5 b (by omega)).trans ((lowered_wrote s p1).mem b (by
        rcases i.apart 1 4 (by decide) (by decide) with e | d | d
        · change a 1 = a 4 at e; rw [e]; omega
        · change (a 1).toNat + 10328 ≤ (a 4).toNat at d; omega
        · change (a 4).toNat + 10328 ≤ (a 1).toNat at d; omega))
    rw [after, ← before]
    exact eq_of_beq bal
  · have key (y : UInt64) (ay : Account y) (d : Aside (a 1) y) : readPubkey s6 (y + 8) = readPubkey s (y + 8) :=
      (address_same ay fun b h => high b (by have := ay.1; have := h.1; omega)).trans (lowered_name s p1 d ay)
    have sized (k : UInt64) (l : k.toNat < 8) : Sized big s6 (a k) :=
      (lowered_sized (lens k l) p1 (i.apart 1 k (by decide) l) (in' k l)).low (in' k l) e6s high
    have called : Same x s6 t7 := framed big x (fun y m => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl | rfl
        · exact sized 4 (by decide)
        · exact sized 6 (by decide)
        · exact sized 5 (by decide)
        · exact sized 1 (by decide)) ax (fun y m => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl | rfl
        · exact beside 4 (by decide)
        · exact beside 6 (by decide)
        · exact beside 5 (by decide)
        · exact beside 1 (by decide)) fun m y my => by
      rw [key x ax (beside 1 (by decide)).1]
      have k := keys m y my
      simp only [List.mem_cons, List.not_mem_nil, or_false] at my
      rcases my with rfl | rfl
      · rw [key _ (in' 4 (by decide)) (i.apart 1 4 (by decide) (by decide))]; exact k
      · rw [key _ (in' 5 (by decide)) (i.apart 1 5 (by decide) (by decide))]; exact k
    intro b h
    have x1 := ax.1
    have h1 := h.1; have h2 := h.2.1; have h3 := h.2.2
    refine (rest b ?_ ?_).trans ((called b h).trans (high b (by omega)))
    · rcases (beside 2 (by decide)).1 with e | d | d
      · exact absurd e.symm other
      · omega
      · omega
    · rcases (beside 0 (by decide)).1 with e | d | d
      · rw [e]; omega
      · omega
      · omega
  · have ax := in' j lj
    by_cases e : a j = a 2
    · rw [e]; exact .closed (in' 2 (by decide)) fun y m => shut y (.inr ⟨m.1, by
      have m2 : y.toNat < (a 2).toNat + 88 := m.2
      have m1 : (a 2).toNat + 80 ≤ y.toNat := m.1
      change y.toNat < (a 2).toNat + 192
      omega⟩)
    have housed := housed_slots i spaced lens
    have far : ∀ b : UInt64, b.toNat < (a 1).toNat + 88 ∨ (a 1).toNat + 10328 ≤ b.toNat →
        (lowered s (a 1) due).mem b = s.mem b := fun b l => (lowered_wrote s p1).mem b (by omega)
    have first : (lowered s (a 1) due).readU64 (a 1 + 88) = s.readU64 (a 1 + 88) := by
      have big := p1.2
      have e88 : (a 1 + 88).toNat = (a 1).toNat + 88 := plus (by simp; omega)
      exact (lowered_wrote s p1).r64 (by omega) (by omega)
    have h0 : Housed big (Slots s arr 8) (lowered s (a 1) due) := housed.data ⟨1, by decide, rfl⟩ rfl far
    have q0 : Plain U (lowered s (a 1) due) (a j) := p.data ax (i.apart 1 j (by decide) lj) far (.inl first)
    have q7 := (steady (Slots s arr 8) (fun y m => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl | rfl <;> exact ⟨_, by decide, rfl⟩) big (h0.low e6s high)).2.2.2 U _ ⟨j, lj, rfl⟩
      (fair.of e6s (CallFrame.names_of_bytes h0.accounts fun y my b l r => (high b (by have := (h0.accounts y my).1; omega)).trans <| far b (by
        obtain ⟨k, lk, rfl⟩ := my
        rcases i.apart 1 k (by decide) lk with q | d | d
        · have q := congrArg UInt64.toNat q; change (a 1).toNat = (a k).toNat at q; change b.toNat < (a k).toNat + 40 at r; omega
        · change (a 1).toNat + 10328 ≤ (a k).toNat at d; change (a k).toNat + 8 ≤ b.toNat at l; omega
        · change (a k).toNat + 10328 ≤ (a 1).toNat at d; change b.toNat < (a k).toNat + 40 at r; omega))) (q0.low ax high)
    refine q7.same ax fun b h => rest b ?_ ?_
    · have r1 : (a j).toNat ≤ b.toNat := h.1
      have r2 : b.toNat < (a j).toNat + 4192 := h.2.1
      rcases i.apart 2 j (by decide) lj with q | d | d
      · exact absurd q.symm e
      · change (a 2).toNat + 10328 ≤ (a j).toNat at d; omega
      · change (a j).toNat + 10328 ≤ (a 2).toNat at d; omega
    · have r1 : (a j).toNat ≤ b.toNat := h.1
      have r2 : b.toNat < (a j).toNat + 4192 := h.2.1
      have r3 : ¬ ((a j).toNat + 72 ≤ b.toNat ∧ b.toNat < (a j).toNat + 80) := h.2.2
      rcases i.apart 0 j (by decide) lj with q | d | d
      · change a 0 = a j at q; rw [q]; omega
      · change (a 0).toNat + 10328 ≤ (a j).toNat at d; omega
      · change (a j).toNat + 10328 ≤ (a 0).toNat at d; omega

/-- The amount as natural numbers: the lot's part of what its epoch was paid, the difference of two rounded down shares. -/
theorem due_exact {s t : SvmState} {a : UInt64 → UInt64} {program due : UInt64} (h : Collected s t a program due) (e : due = dueOf s (a 2) (a 3)) :
    due.toNat = LpModel.lotDue (s.readU64 (a 2 + 88 + Lot.start)).toNat (s.readU64 (a 2 + 88 + Lot.lock)).toNat
      (s.readU64 (a 3 + 88 + End.shares)).toNat (s.readU64 (a 3 + 88 + End.payment)).toNat := by
  rw [e]
  refine LpModel.lot_exact _ _ _ _ h.inside ?_
  have some' := h.lot.2.2.2.1
  have k := h.inside
  simp only [lotInside, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le] at k
  obtain ⟨k1, k2⟩ := k
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr k1)] at k2
  have : (s.readU64 (a 2 + 88 + Lot.lock)).toNat ≠ 0 := fun z => some' (UInt64.toNat_inj.mp z)
  omega

/-- The recorded unpaid amount of `pool` is covered by the balance of `escrow`. -/
def Covered (s : SvmState) (pool escrow : UInt64) : Prop := (unpaid s pool).toNat ≤ (held s escrow).toNat

/-- **The books after a collection.** In an accepted run with accounts beside each other, whose lengths the state records, and
    a pool whose key is not that of the escrow or the destination, the recorded unpaid amount falls by exactly the amount due,
    as natural numbers. If it was `Covered` by the release escrow at the entry, the balance of the escrow falls by the same
    amount, without a wrap, and it is `Covered` at the exit. -/
theorem collect_keeps_covered {arr program : UInt64} {s t : SvmState} {u : Unit} {big : UInt64 → Nat} (i : Input s arr 8) (own : Near s program)
    (room : 2048 ≤ s.stackSp.toNat) (run : collectLocked arr program s = .ok u t) (spaced : Spaced big s arr 8)
    (lens : Lengths big s arr 8) (keys : KeyApart s arr 1 [4, 5]) (other : role s arr 2 ≠ role s arr 4) :
    let due := dueOf s (role s arr 2) (role s arr 3)
    (unpaid t (role s arr 1)).toNat + due.toNat = (unpaid s (role s arr 1)).toNat ∧
      (Covered s (role s arr 1) (role s arr 4) →
        (held t (role s arr 4)).toNat + due.toNat = (held s (role s arr 4)).toNat ∧ Covered t (role s arr 1) (role s arr 4)) := by
  intro due
  obtain ⟨c, spares, -⟩ := (collect_orders i own room).2 u t run
  have two : role s arr 1 ≠ role s arr 2 := fun same => by
    have x := c.lot.2.1
    rw [← same, c.pool.2.1] at x
    exact absurd x (by decide)
  have p1 : Account (role s arr 1) := i.acc 1 (by decide)
  have same := spares big lens (role s arr 1) p1 (fun j l => spaced j 1 l (by decide)) two (fun _ y m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact keys 4 (by decide)
    · exact keys 5 (by decide))
  have now : unpaid t (role s arr 1) = unpaid s (role s arr 1) - due :=
    (same.word p1 (o := Pool.settledUnpaid) (by decide)).trans (SvmState.readU64_writeU64_same ..)
  have least := UInt64.le_iff_toNat_le.mp c.least
  have fell : (unpaid t (role s arr 1)).toNat + due.toNat = (unpaid s (role s arr 1)).toNat := by
    rw [now, UInt64.toNat_sub_of_le _ _ c.least]; exact Nat.sub_add_cancel least
  refine ⟨fell, fun covered => ?_⟩
  have enough : due ≤ held s (role s arr 4) := UInt64.le_iff_toNat_le.mpr (Nat.le_trans least covered)
  have paid : (held t (role s arr 4)).toNat + due.toNat = (held s (role s arr 4)).toNat := by
    rw [c.left other, UInt64.toNat_sub_of_le _ _ enough]; exact Nat.sub_add_cancel (UInt64.le_iff_toNat_le.mp enough)
  refine ⟨paid, ?_⟩
  unfold Covered at covered ⊢
  omega

/-- **Every other account stays.** In an accepted run, if the state records the lengths of the accounts: an account at `x`
    that is neither the pool nor the lot and lies beside the accounts of the instruction keeps its header, except the
    lamports, and the first 4,104 bytes of its data. If the transfer names it, this needs that its key is not that of the
    escrow or of the destination. So another pool and its escrow, which the instruction is not given, stay `Covered`. -/
theorem collect_keeps_other {arr program x : UInt64} {s t : SvmState} {u : Unit} {big : UInt64 → Nat} (i : Input s arr 8) (own : Near s program)
    (room : 2048 ≤ s.stackSp.toNat) (run : collectLocked arr program s = .ok u t) (lens : Lengths big s arr 8)
    (ax : Account x) (beside : ∀ j : UInt64, j.toNat < 8 → Beside big (role s arr j) x) (pool : x ≠ role s arr 1) (lot : x ≠ role s arr 2)
    (keys : x ∈ [role s arr 4, role s arr 6, role s arr 5, role s arr 1] → ∀ y ∈ [role s arr 4, role s arr 5], readPubkey s (x + 8) ≠ readPubkey s (y + 8)) :
    Same x s t :=
  (lowered_same s (i.acc 1 (by decide)) (beside 1 (by decide)).1 pool).trans
    (((collect_orders i own room).2 u t run).2.1 big lens x ax beside lot keys)

/-- **The epoch record stays**, if its key is not that of the escrow or of the destination. That it is neither the pool nor
    the lot follows from what the program checks. -/
theorem collect_keeps_record {arr program : UInt64} {s t : SvmState} {u : Unit} {big : UInt64 → Nat} (i : Input s arr 8) (own : Near s program)
    (room : 2048 ≤ s.stackSp.toNat) (run : collectLocked arr program s = .ok u t) (spaced : Spaced big s arr 8)
    (lens : Lengths big s arr 8) (keys : KeyApart s arr 3 [4, 5]) : Same (role s arr 3) s t := by
  obtain ⟨c, -⟩ := (collect_orders i own room).2 u t run
  have size := c.record.2.1
  refine collect_keeps_other i own room run lens (i.acc 3 (by decide)) (fun j l => spaced j 3 l (by decide)) (fun same => ?_)
      (fun same => ?_) fun _ y m => ?_
  · rw [same, c.pool.2.1] at size
    exact absurd size (by decide)
  · rw [same, c.lot.2.1] at size
    exact absurd size (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact keys 4 (by decide)
    · exact keys 5 (by decide)

end PerpUpG0004.LpCollected
