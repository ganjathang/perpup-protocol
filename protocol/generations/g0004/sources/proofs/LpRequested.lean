/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  `Wrapper.executeLpRequest` for a request to redeem, from the entry of the function. Its own checks give what
  `LpExecuted.Start` asks for of the request, its owner's accounts and the pool (`Entry.start`). What is left as a premise
  (`Entry`) is about the entry alone: where the accounts lie, their recorded lengths, the stack, and keys that differ. The function
  compares none of these keys itself. `apart_keys` shows that all of them differ if the 19 accounts have different keys, except
  payer and owner. The dispatch refuses any other repetition; that is read off the program, not proved.
-/
import PerpUpG0004.LpRequestSteps
import PerpUpG0004.LpRedeemValue

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpRequested

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps (Usable)
open PerpUpG0004.LpAccounts (role held)
open PerpUpG0004.LpFigures (Calm supplyOf Pending Reserved)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Lengths Spaced Beside Same Sized Housed housed_slots Slots)
open PerpUpG0004.LpFeeCalls (acct)
open PerpUpG0004.LpRedeemSteps
open PerpUpG0004.LpRedeemed (paidTo Roles Heading askedFor giving)
open PerpUpG0004.LpExecuteSteps PerpUpG0004.LpReturned PerpUpG0004.LpExecuted PerpUpG0004.LpRequestSteps

/-- The key inequalities that the function does not check. The last says that pool and request, if they have one key, are one
    account; the checks refuse that. -/
structure Keys (s : SvmState) (arr : UInt64) : Prop where
  pool : KeyApart s arr 1 [2, 3, 4, 7, 9, 18]
  mint : KeyApart s arr 2 [3, 4, 7, 9, 13, 18]
  market : KeyApart s arr 3 [4, 7, 9]
  portfolio : KeyApart s arr 4 [7, 9, 13, 18]
  request : KeyApart s arr 13 [2, 3, 4, 7, 9, 18]
  once : readPubkey s (role s arr 1 + 8) = readPubkey s (role s arr 13 + 8) → role s arr 1 = role s arr 13

/-- The keys of the owner's two token accounts and of the deposit escrow, which a run may name in an order. -/
structure Payees (s : SvmState) (arr : UInt64) : Prop where
  quote : Payee s arr 15
  escrow : Payee s arr 17
  shares : KeyApart s arr 16 [1, 2, 3, 4, 7, 9, 13, 15, 17]

/-- The 19 accounts have different keys, except that payer and owner may be one. -/
def Apart (s : SvmState) (arr : UInt64) : Prop :=
  ∀ i j : UInt64, i.toNat < 19 → j.toNat < 19 → i ≠ j → readPubkey s (role s arr i + 8) = readPubkey s (role s arr j + 8) →
    i = 0 ∧ j = 14 ∨ i = 14 ∧ j = 0

/-- Different keys, as `Apart` says, are enough for all key premises. -/
theorem apart_keys {s : SvmState} {arr : UInt64} (a : Apart s arr) : Keys s arr ∧ Payees s arr := by
  have k (i : UInt64) (js : List UInt64) (l : i.toNat < 19) (h : ∀ j ∈ js, j.toNat < 19 ∧ i ≠ j ∧
      ¬ (i = 0 ∧ j = 14 ∨ i = 14 ∧ j = 0)) : KeyApart s arr i js := fun j m e => by
    obtain ⟨h1, h2, h3⟩ := h j m
    exact h3 (a i j l h1 h2 e)
  refine ⟨⟨k _ _ (by decide) ?_, k _ _ (by decide) ?_, k _ _ (by decide) ?_, k _ _ (by decide) ?_, k _ _ (by decide) ?_,
    fun e => absurd (a 1 13 (by decide) (by decide) (by decide) e) (by decide)⟩,
    ⟨k _ _ (by decide) ?_, k _ _ (by decide) ?_, k _ _ (by decide) ?_⟩⟩
  all_goals
    intro j m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **The entry**: nothing here is about a called program. -/
structure Entry (room : UInt64 → Nat) (s : SvmState) (arr program : UInt64) : Prop where
  input : Input s arr 19
  lens : Lengths room s arr 19
  spaced : Spaced room s arr 19
  stack : 9216 ≤ s.stackSp.toNat
  own : Near s program
  redeems : s.readU8 (role s arr 13 + 88 + Req.kind) ≠ 0
  keys : Keys s arr

section
variable {room : UInt64 → Nat} {s e t : SvmState} {arr program way clock : UInt64} {priced : Bool} {k : Nat}

/-! ### From the entry to the state after the checks -/

/-- The accounts of the instruction and their data lie above the stack. -/
theorem entry_near (i : Input s arr 19) (j : UInt64) (l : j.toNat < 19) : Near s (role s arr j) ∧ Near s (role s arr j + 88) := by
  have h1 := i.low; have h2 := i.high
  exact near (i.acc j l) (by omega)

theorem slots_small {js : List UInt64} (h : js.all (fun j => decide (j.toNat < 19)) = true) : ∀ j ∈ js, j.toNat < 19 :=
  fun j m => of_decide_eq_true (List.all_eq_true.mp h j m)

theorem apart_keep {x : UInt64} {js : List UInt64} (i : Input s arr 19) (u : Uses k s e) (h : KeyApart s arr x js)
    (l : x.toNat < 19) (h' : js.all (fun j => decide (j.toNat < 19)) = true) : KeyApart e arr x js := fun j m q => h j m (by
  have small := slots_small h'
  have a1 : e.readU64 (arr + 8 * x) = role s arr x := i.same u.ran x l
  have a2 : e.readU64 (arr + 8 * j) = role s arr j := i.same u.ran j (small j m)
  rw [a1, a2, u.name (entry_near i x l).1 (by decide), u.name (entry_near i j (small j m)).1 (by decide)] at q
  exact q)

/-- Pool and request are two accounts, because the checks found different lengths. -/
theorem Checked.two (c : Checked s arr program) : role s arr 13 ≠ role s arr 1 := fun z =>
  absurd ((z ▸ c.request.size).symm.trans (show s.readU64 (role s arr 1 + 80) = poolSize from c.accounts.pool.2.1)) (by decide)

/-- **The checks give the premises of the execution.** -/
theorem Entry.start (h : Entry room s arr program) (run : opened arr program s = .ok (way, role s arr 13 + 88, clock,
    priced) e) : Start room e arr way ∧ Uses 912 s e ∧ settingOf e = settingOf s ∧ Checked s arr program := by
  have i := h.input
  have room' := h.stack
  obtain ⟨-, u, c, p⟩ := opened_ok run i (by omega) h.own
  have hs := setting_ok run
  have q := u.room
  have ie := i.keep u.ran
  have ra (j : UInt64) (l : j.toNat < 19) : role e arr j = role s arr j := i.same u.ran j l
  have n14 := entry_near i 13 (by decide)
  have n1 := Checked.two c
  have K := h.keys
  have cons {x j : UInt64} {js : List UInt64} (a : readPubkey s (role s arr x + 8) ≠ readPubkey s (role s arr j + 8))
      (b : KeyApart s arr x js) : KeyApart s arr x (j :: js) := fun y m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact a
    · exact b y m
  have pool : KeyApart s arr 1 [2, 3, 4, 7, 9, 13, 18] := fun j m => cons (fun z => n1 (K.once z).symm) K.pool j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
    rcases m with m | m | m | m | m | m | m <;> simp [m])
  have portfolio : KeyApart s arr 4 [3, 7, 9, 13, 18] := cons (fun z => K.market 4 (by decide) z.symm) K.portfolio
  exact ⟨⟨ie, p, by omega, ⟨fun j l => by
    rw [show e.readU64 (arr + 8 * j) = role s arr j from ra j l]
    exact (h.lens j l).moved hs (u.word (entry_near i j l).1 (by decide)), h.spaced.of ra,
    apart_keep i u pool (by decide) (by decide), apart_keep i u K.mint (by decide) (by decide),
    apart_keep i u K.market (by decide) (by decide), apart_keep i u portfolio (by decide) (by decide),
    apart_keep i u K.request (by decide) (by decide)⟩,
    by rw [ra 13 (by decide), u.byte n14.2 (by decide)]; exact h.redeems,
    by rw [ra 13 (by decide), u.byte n14.2 (by decide)]; exact c.pending⟩, u, hs, c⟩

/-! ### Back to the entry -/

theorem same_back (u : Uses k s e) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) {x : UInt64} (a : Account x) (h : Same x e t) :
    Same x s t := fun b m => (h b m).trans (u.mem b (by have := a.1; have := m.1; omega))

theorem head_back (i : Input s arr 19) (u : Uses k s e) {j : UInt64} (l : j.toNat < 19) (h : Heading (role s arr j) e t) :
    Heading (role s arr j) s t := fun b g m n =>
  (h b g m n).trans (u.mem b (Nat.le_trans (entry_near i j l).1.1 g))

/-- What a return leaves, said of the entry. -/
theorem returned_back {owed : UInt64} {calm : UInt64 → Prop} {js : List UInt64} (small : ∀ j ∈ js, j.toNat < 19)
    (near' : ∀ q, calm q → q.toNat ≤ 4096) (i : Input s arr 19) (u : Uses k s e)
    (h : Returned room e t arr owed calm js) :
    Returned room s t arr owed calm js := by
  have h1 := i.low; have h2 := i.high
  have ra (j : UInt64) (l : j.toNat < 19) : role e arr j = role s arr j := i.same u.ran j l
  have n (j : UInt64) (l : j.toNat < 19) := entry_near i j l
  have r1 := ra 1 (by decide); have r2 := ra 2 (by decide); have r14 := ra 13 (by decide); have r15 := ra 14 (by decide)
  have r17 := ra 16 (by decide)
  have w14 (o : UInt64) (l : o.toNat ≤ 4096) := u.word (n 13 (by decide)).2 l
  have w1 (o : UInt64) (l : o.toNat ≤ 4096) := u.word (n 1 (by decide)).2 l
  have key (j : UInt64) (l : j.toNat < 19) := u.name (o := 8) (n j l).1 (by decide)
  have z2 : readPubkey e (role s arr 2 + 8) = _ := key 2 (by decide)
  have z15 : readPubkey e (role s arr 14 + 8) = _ := key 14 (by decide)
  have use : Usable e (role s arr 16) (readPubkey s (role s arr 2 + 8)) (readPubkey s (role s arr 14 + 8)) →
      Usable s (role s arr 16) (readPubkey s (role s arr 2 + 8)) (readPubkey s (role s arr 14 + 8)) := by
    unfold Usable
    have n0 := n 16 (by decide)
    have y := u.name (o := 0) n0.2 (by decide)
    rw [UInt64.add_zero] at y
    rw [u.name n0.1 (by decide), u.word n0.1 (by decide), y, u.name n0.2 (by decide), u.byte n0.2 (by decide)]
    exact id
  obtain ⟨a, b, c, d, f, g, m, q, hd⟩ := h
  have e4 : askedFor e arr = askedFor s arr := by unfold askedFor; rw [r14]; exact w14 _ (by decide)
  rw [e4] at a b c
  simp only [e4] at q
  rw [r1, w1 _ (by decide)] at c d
  rw [r17, r2, r15, z2, z15] at b
  rw [r14] at g m q
  refine ⟨a, fun x => use (b x), c, d, fun y cy h3 h4 => ?_, g, fun x => ?_, fun x ax bx x1 x2 h3 h4 => ?_, ?_⟩
  · have := f y cy h3 h4
    rwa [r1, w1 y (near' y cy)] at this
  · obtain ⟨m1, m2, m3, m4⟩ := m x
    exact ⟨m1, m2, m3, fun y ly l1 l2 => (m4 y ly l1 l2).trans (u.byte (n 13 (by decide)).2 ly)⟩
  · have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
    have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have nx : Near s x := (near ax top).1
    have back (js : List UInt64) (small : ∀ j ∈ js, j.toNat < 19)
        (z : Roles s arr x → ∀ j ∈ js, readPubkey s (x + 8) ≠ readPubkey s (role s arr j + 8)) :
        Roles e arr x → ∀ j ∈ js, readPubkey e (x + 8) ≠ readPubkey e (role e arr j + 8) := fun ⟨y, ly, qy⟩ j mj => by
      rw [ra j (small j mj), key j (small j mj), u.name nx (by decide)]
      exact z ⟨y, ly, qy.trans (ra y ly)⟩ j mj
    exact same_back u top ax (q x ax (fun j l => by rw [ra j l]; exact bx j l) (r1 ▸ x1) x2 (back js small h3) fun y =>
      back [16, 18] (slots_small (by decide)) (h4 y))
  · rw [r1] at hd
    exact head_back i u (by decide) hd

/-- The orders of an execution name accounts of the instruction alone. -/
theorem execution_same {P Q a b : UInt64 → UInt64} (h : ∀ i : UInt64, i.toNat < 12 → P i = Q i) (h' : ∀ i : UInt64, i.toNat < 19 →
    a i = b i) (n : UInt64) (g : Plan) : execution P a n g = execution Q b n g := by
  have to : a (paidTo g.out.owed g.out.pay) = b (paidTo g.out.owed g.out.pay) := by
    unfold paidTo; split <;> exact h' _ (by decide)
  unfold execution giving LpRedeemed.redemption giving
  rw [LpStages.opening_same h, LpStages.fees_same h, LpRedeemSteps.burns_same h, LpStages.withdrawals_same h, to,
    h' 11 (by decide), h' 18 (by decide), h' 2 (by decide), h' 16 (by decide), h' 1 (by decide)]

theorem block_back (i : Input s arr 19) (u : Uses k s e) (j : UInt64) (l : j.toNat < 12) : acct e (arr + 8) j = acct s
    (arr + 8) j := by
  rw [LpPoolBlock.acct_role, LpPoolBlock.acct_role]
  exact i.same u.ran (j + 1) (by rw [plus (n := 1) (by simp; omega)]; simp; omega)

theorem worth_back {g : Plan} {profit reserve drop : UInt64} (i : Input s arr 19) (u : Uses k s e) (h : Worth e arr g profit reserve drop) :
    Worth s arr g profit reserve drop := by
  have r2 : role e arr 2 = role s arr 2 := i.same u.ran 2 (by decide)
  have r4 : role e arr 4 = role s arr 4 := i.same u.ran 4 (by decide)
  have r14 : role e arr 13 = role s arr 13 := i.same u.ran 13 (by decide)
  have w (j o : UInt64) (l : j.toNat < 19) (l' : o.toNat ≤ 4096) := u.word (entry_near i j l).2 l'
  have b14 := u.byte (o := Req.flags) (entry_near i 13 (by decide)).2 (by decide)
  obtain ⟨⟨r, m, a, p⟩, ⟨r', m', a', p'⟩, c, d, f, q, v, x⟩ := h
  unfold worthOf quoteOf equityOf askedFor flagsOf supplyOf LpFigures.marginOf LpFigures.initialOf at *
  simp only [r2, r4, r14, w 2 _ (by decide) (show mintSupply.toNat ≤ 4096 by decide),
    w 13 _ (by decide) (show Req.amount.toNat ≤ 4096 by decide), w 13 _ (by decide) (show Req.minOut.toNat ≤ 4096 by decide),
    w 13 _ (by decide) (show Req.maxForfeit.toNat ≤ 4096 by decide), b14] at c d f q v x
  exact ⟨⟨r, m, fun j l => (a j l).trans (block_back i u j l), p⟩, ⟨r', m', fun j l => (a' j l).trans (block_back i u j l), p'⟩,
    c, d, f, q, v, x⟩

theorem executed_back {g : Plan} (i : Input s arr 19) (u : Uses k s e) (h : Executed room e t arr g) : Executed room s t arr g := by
  have h1 := i.low; have h2 := i.high
  have ra (j : UInt64) (l : j.toNat < 19) : role e arr j = role s arr j := i.same u.ran j l
  have w (j o : UInt64) (l : j.toNat < 19) (l' : o.toNat ≤ 4096) := u.word (entry_near i j l).2 l'
  have key (j : UInt64) (l : j.toNat < 19) := u.name (o := 8) (entry_near i j l).1 (by decide)
  have lp : (paidTo g.out.owed g.out.pay).toNat < 19 := by unfold paidTo; split <;> decide
  have rp := ra _ lp
  have r1 := ra 1 (by decide); have r2 := ra 2 (by decide); have r4 := ra 4 (by decide); have r14 := ra 13 (by decide)
  have e1 : supplyOf e (role e arr) = supplyOf s (role s arr) := by unfold supplyOf; rw [r2]; exact w 2 _ (by decide) (by decide)
  have e4 : askedFor e arr = askedFor s arr := by unfold askedFor; rw [r14]; exact w 13 _ (by decide) (by decide)
  have e5 : backOf e arr g = backOf s arr g := by unfold backOf; rw [e4]
  have e6 : supplyOf t (role e arr) = supplyOf t (role s arr) := by unfold supplyOf; rw [r2]
  have e8 : held e (role s arr (paidTo g.out.owed g.out.pay)) = held s (role s arr (paidTo g.out.owed g.out.pay)) := by
    unfold held; exact w _ _ lp (by decide)
  have use {j m : UInt64} (l : j.toNat < 19) (lm : m.toNat < 19) (z : Usable e (role e arr j) (readPubkey e (role e arr m + 8))
      (readPubkey e (role e arr 14 + 8))) : Usable s (role s arr j) (readPubkey s (role s arr m + 8))
      (readPubkey s (role s arr 14 + 8)) := by
    have n0 := entry_near i j l
    have y := u.name (o := 0) n0.2 (by decide)
    rw [UInt64.add_zero] at y
    unfold Usable at z ⊢
    rwa [ra j l, ra m lm, ra 14 (by decide), key m lm, key 14 (by decide), u.name n0.1 (by decide),
      u.word n0.1 (by decide), y, u.name n0.2 (by decide), u.byte n0.2 (by decide)] at z
  obtain ⟨a1, a2, a3, a3', a4, a6, a7, a7', a8, a9, b1, b4, b5⟩ := h
  rw [e6, e1] at a1
  rw [r4] at a2
  rw [e4] at a3'
  rw [rp, e8] at a4
  rw [r1, e4, w 1 _ (by decide) (by decide)] at a6
  rw [r1, w 1 _ (by decide) (by decide)] at a7
  rw [r1, w 1 _ (by decide) (by decide)] at a7'
  rw [r14] at a9 b1
  rw [e5] at b4
  refine ⟨a1, a2, fun x => use (by decide) (by decide) (a3 x), fun x => use (by decide) (by decide) (a3' x), a4, a6, a7, a7',
    fun q c l1 => ?_, a9, fun x => ?_, fun x ax bx h3 h4 => ?_, head_back i u (by decide) (r1 ▸ b5)⟩
  · have z := a8 q c l1
    rwa [r1, w 1 q (by decide) c.1] at z
  · obtain ⟨m1, m2, m3, m4⟩ := b1 x
    exact ⟨m1, m2, m3, fun y ly l1 l2 => (m4 y ly l1 l2).trans (u.byte (entry_near i 13 (by decide)).2 ly)⟩
  · have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
    refine same_back u top ax (b4 x ax (fun j l => by rw [ra j l]; exact bx j l) (fun ⟨y, ly, qy⟩ j mj => ?_)
      fun n ⟨y, ly, qy⟩ => ?_)
    · have lj : j.toNat < 19 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mj
        rcases mj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact lp | decide
      rw [ra j lj, key j lj, u.name (near ax top).1 (by decide)]
      exact h3 ⟨y, ly, qy.trans (ra y ly)⟩ j mj
    · rw [ra 16 (by decide), key 16 (by decide), u.name (near ax top).1 (by decide)]
      exact h4 n ⟨y, ly, qy.trans (ra y ly)⟩

theorem result_back {g : Plan} {profit reserve drop : UInt64} (i : Input s arr 19) (u : Uses k s e)
    (h : Result room e t arr g profit reserve drop) : Result room s t arr g profit reserve drop := by
  have e4 : askedFor e arr = askedFor s arr := by
    unfold askedFor
    rw [show role e arr 13 = role s arr 13 from i.same u.ran 13 (by decide)]
    exact u.word (entry_near i 13 (by decide)).2 (by decide)
  rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · rw [e4] at b c
    exact .inl ⟨a, b, fun q => returned_back (slots_small (by decide)) (fun _ z => z.1) i u (c fun z => apart_keep i u (q z) (by
      decide) (by decide))⟩
  · have small : ([1, 2, 3, 4, 7, 9, 13, paidTo g.out.owed g.out.pay] : List UInt64).all (fun j => decide (j.toNat < 19)) = true := by
      unfold paidTo; split <;> decide
    refine .inr ⟨a, worth_back i u b, fun q q' => executed_back i u (c ?_ fun n => ?_)⟩
    · exact apart_keep i u q (by unfold paidTo; split <;> decide) (by decide)
    · exact apart_keep i u (q' (by unfold backOf at n ⊢; rwa [e4] at n)) (by decide) small

/-! ### The function -/

/-- The two endings of a run: it executes the request under a plan, or returns the shares without a price, except those that
    stay `owed`. -/
inductive Ending where
  | priced (g : Plan)
  | unpriced (owed : UInt64)

def ordersOf (s : SvmState) (arr : UInt64) : Ending → List Calls
  | .priced g => execution (acct s (arr + 8)) (role s arr) (askedFor s arr) g
  | .unpriced owed => giving (role s arr) (askedFor s arr - owed)

/-- What an accepted run from `s` to `t` has done. The checks lead to `e` and to the decision, which says how the run ends. A
    priced run is `Traced` from `e` on, where every account is as in `s`. -/
def Requested (room : UInt64 → Nat) (s t : SvmState) (arr program : UInt64) (w : Ending) : Prop :=
  Checked s arr program ∧ ∃ e way clock priced, opened arr program s = .ok (way, role s arr 13 + 88, clock, priced) e ∧
    Uses 912 s e ∧
    match w with
    | .priced g => priced = true ∧ ∃ v z reserve, Traced e t arr way clock g v z ∧
        Result room s t arr g (z.readU64 (v + PoolVal.profit)) reserve (z.readU64 (v + PoolVal.drop))
    | .unpriced owed => priced = false ∧ (owed = 0 ∨ owed = askedFor s arr) ∧
      ((owed ≠ askedFor s arr → KeyApart s arr 16 [1, 13]) → Returned room s t arr owed (fun q => q.toNat ≤ 4096) [])

/-- **`executeLpRequest` for a request to redeem.** Under the premises of `Entry`, whether it fails or not, it makes the orders of
    one ending in this sequence and no other; a run that fails may stop early. An accepted run is what `Requested` says. -/
theorem request_orders (h : Entry room s arr program) :
    ∃ w, Runs (ordersOf s arr w) (fun t => Requested room s t arr program w) (executeLpRequest arr program) s := by
  haveI : Nonempty Ending := ⟨.unpriced 0⟩
  have i := h.input
  rw [request_split]
  refine LpFeesSettled.Runs.pass fun x e run => ?_
  obtain ⟨way, r, clock, priced⟩ := x
  obtain ⟨rfl, -, -, -⟩ := opened_ok run i (by have := h.stack; omega) h.own
  obtain ⟨st, u, hs, c⟩ := h.start run
  have ra (j : UInt64) (l : j.toNat < 19) : role e arr j = role s arr j := i.same u.ran j l
  have n14 := (entry_near i 13 (by decide)).2
  have e4 : askedFor e arr = askedFor s arr := by
    unfold askedFor; rw [ra 13 (by decide)]; exact u.word n14 (by decide)
  cases priced with
  | true =>
    simp only [ite_true]
    obtain ⟨g, k⟩ := execution_orders (clock := clock) st
    rw [ra 13 (by decide), e4, execution_same (block_back i u) ra] at k
    exact ⟨.priced g, LpFeesSettled.Runs.imp k fun t ⟨v, z, reserve, tr, res⟩ => ⟨c, e, way, clock, true, run, u, rfl, v, z,
      reserve, tr, result_back i u res⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have n1 := Checked.two c
    obtain ⟨owed, k⟩ := returned_runs st.input st.party (by have := st.stack; omega) st.kind (by
      rw [ra 13 (by decide), ra 1 (by decide)]; exact n1)
    rw [e4, ra 13 (by decide)] at k
    have same : giving (role e arr) (askedFor s arr - owed) = giving (role s arr) (askedFor s arr - owed) := by
      unfold giving
      rw [ra 11 (by decide), ra 18 (by decide), ra 2 (by decide), ra 16 (by decide), ra 1 (by decide)]
    rw [same] at k
    refine ⟨.unpriced owed, LpFeesSettled.Runs.imp k fun t ⟨d, y, ret⟩ => ⟨c, e, way, clock, false, run, u, rfl, ?_, fun q => ?_⟩⟩
    · have z := ret.whole
      rwa [e4] at z
    · have k19 : KeyApart s arr 18 [1, 13] := fun j m => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl
        · exact fun z => h.keys.pool 18 (by decide) z.symm
        · exact fun z => h.keys.request 18 (by decide) z.symm
      refine returned_back (fun _ m => absurd m List.not_mem_nil) (fun _ z => z) i u (returned_of ret
        (housed_slots st.input st.front.spaced st.front.lens) st.pending ?_ (fun z => apart_keep i u (q (e4 ▸ z)) (by decide) (by decide))
        (apart_keep i u k19 (by decide) (by decide)))
      rw [ra 13 (by decide), ra 1 (by decide)]; exact n1

/-! ### Accepted runs -/

/-- An accepted run of the instruction for a request to redeem, with the premises about its entry. -/
structure Accepted (room : UInt64 → Nat) (s t : SvmState) (arr program : UInt64) : Prop where
  entry : Entry room s arr program
  payees : Payees s arr
  run : executeLpRequest arr program s = .ok () t

/-- The checks of the instruction pass from `s`, and end with this decision whether the request is priced. -/
def Decides (s : SvmState) (arr program : UInt64) (priced : Bool) : Prop :=
  ∃ way r clock e, opened arr program s = .ok (way, r, clock, priced) e

theorem Requested.decided {w : Ending} (h : Requested room s t arr program w) (d : Decides s arr program priced) :
    match w with
    | .priced _ => priced = true
    | .unpriced _ => priced = false := by
  obtain ⟨-, e, way, clock, b, run, -, m⟩ := h
  obtain ⟨_, _, _, _, run'⟩ := d
  rw [run] at run'
  simp only [SvmStep.ok.injEq, Prod.mk.injEq] at run'
  obtain ⟨⟨-, -, -, rfl⟩, -⟩ := run'
  cases w <;> exact m.1

/-- **An accepted request that is not priced.** The one order at most is the transfer of the shares out of account 18 into account
    17. That they arrive is not stated: the program does not read a balance again behind the order. -/
theorem Accepted.unpriced (h : Accepted room s t arr program) (d : Decides s arr program false) :
    Checked s arr program ∧ ∃ owed, Makes (giving (role s arr) (askedFor s arr - owed))
      (executeLpRequest arr program) s ∧
      Returned room s t arr owed (fun q => q.toNat ≤ 4096) [] := by
  obtain ⟨w, k⟩ := request_orders h.entry
  have r := k.2 _ _ h.run
  have m := r.decided d
  cases w with
  | priced g => exact absurd (show false = true from m) (by decide)
  | unpriced owed =>
    obtain ⟨c, _, _, _, _, _, _, _, _, ret⟩ := r
    refine ⟨c, owed, k.1, ret fun _ j m => h.payees.shares j ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
    rcases m with m | m <;> simp [m]

/-- **A request past its window is only returned.** If the market is not Active, or 1,500 slots or more have passed since the request
    when the program reads the clock, an accepted run settles no fee and redeems nothing: it sends the shares back, or they stay
    owed. The slot is the one that the runtime has written to `clock` in the state `e` after the checks. -/
theorem Accepted.late (h : Accepted room s t arr program)
    (late : s.readU8 (role s arr 3 + 88 + Mkt.status) ≠ 0 ∨ ∀ way r clock priced e, opened arr program s =
      .ok (way, r, clock, priced) e → (s.readU64 (role s arr 13 + 88 + Req.requestSlot)).toNat + 1500 ≤ (e.readU64 clock).toNat) :
    ∃ owed, Makes (giving (role s arr) (askedFor s arr - owed)) (executeLpRequest arr program) s ∧
      Returned room s t arr owed (fun q => q.toNat ≤ 4096) [] := by
  have go := h.run
  rw [request_split] at go
  obtain ⟨⟨way, r, clock, priced⟩, e, op, -⟩ := bind_ok.mp go
  cases priced with
  | false => exact (h.unpriced ⟨way, r, clock, e, op⟩).2
  | true =>
    obtain ⟨active, young⟩ := (opened_all op h.entry.input (by have := h.entry.stack; omega) h.entry.own).2.1 rfl
    rcases late with x | x
    · exact absurd active x
    · have := x _ _ _ _ _ op
      omega

/-- **An accepted request that is priced**, with a plan of this run, whose values and decision the run fixes: from the state `e`
    after the checks it read its values in `g.values`, and it took the return branch or redeemed for what `Worth` says about them. All books are those from
    the entry `s` to the exit `t`. -/
theorem Accepted.at_price (h : Accepted room s t arr program) (d : Decides s arr program true) :
    Checked s arr program ∧ ∃ g e way clock v z reserve,
      Makes (execution (acct s (arr + 8)) (role s arr) (askedFor s arr) g) (executeLpRequest arr program) s ∧
      opened arr program s = .ok (way, role s arr 13 + 88, clock, true) e ∧ Uses 912 s e ∧ Traced e t arr way clock g v z ∧
      (LpRedeemValue.Takes e arr clock true ∧ g.out.returned = true ∧ Returned room s t arr g.out.left Calm [3, 4, 7, 9] ∨
        LpRedeemValue.Takes e arr clock false ∧ g.out.returned = false ∧ Worth s arr g (z.readU64 (v + PoolVal.profit)) reserve (z.readU64 (v + PoolVal.drop)) ∧
          Executed room s t arr g) := by
  obtain ⟨w, k⟩ := request_orders h.entry
  have r := k.2 _ _ h.run
  have m := r.decided d
  cases w with
  | unpriced owed => exact absurd (show true = false from m) (by decide)
  | priced g =>
    obtain ⟨c, e, way, clock, _, run, u, rfl, v, z, reserve, tr, res⟩ := r
    refine ⟨c, g, e, way, clock, v, z, reserve, k.1, run, u, tr, ?_⟩
    have takes : LpRedeemValue.Takes e arr clock g.out.returned := ⟨v, g.values, z, g.out, tr.reached, tr.read, tr.chosen, rfl⟩
    rcases res with ⟨a, -, x⟩ | ⟨a, b, x⟩
    · exact .inl ⟨a ▸ takes, a, x fun _ j m => h.payees.shares j (by revert j; simp)⟩
    · refine .inr ⟨a ▸ takes, a, b, x ?_ fun _ => ?_⟩
      all_goals unfold paidTo; split
      · exact h.payees.escrow
      · exact h.payees.quote
      · exact fun j m => h.payees.shares j (by revert j; simp)
      · exact fun j m => h.payees.shares j (by revert j; simp)

/-- **A priced request to redeem from a pool with a position has a look of its slot.** `positioned` of the plan is what the program
    read of the pool's position. If it is not 0 and the price account, account 5, is no Pyth price (kind 2), its last look has a price
    above zero and was taken in the slot that the runtime has written to `clock` in the state `e` after the checks. Both words are
    those of the entry. The key of the price account is none of the five that a refresh or a fee settlement may write. -/
theorem Accepted.looked (h : Accepted room s t arr program) (d : Decides s arr program true)
    (apart : KeyApart s arr 5 [1, 3, 4, 7, 9]) : ∃ g e way clock v z, opened arr program s = .ok (way, role s arr 13 + 88, clock, true) e ∧
      Traced e t arr way clock g v z ∧ (g.positioned ≠ 0 → s.readU8 (role s arr 5 + 88 + Price.kind) ≠ 2 →
        s.readU64 (role s arr 5 + 88 + Price.lookPrice) ≠ 0 ∧ s.readU64 (role s arr 5 + 88 + Price.look) >>> 16 = e.readU64 clock) := by
  obtain ⟨-, g, e, way, clock, v, z, -, -, op, u, tr, -⟩ := h.at_price d
  have i := h.entry.input
  have low := i.low; have high := i.high
  have place := (opened_all op i (by have := h.entry.stack; omega) h.entry.own).2.2
  have r5 : role e arr 5 = role s arr 5 := i.same u.ran 5 (by decide)
  have n5 := (entry_near i 5 (by decide)).2
  refine ⟨g, e, way, clock, v, z, op, tr, fun holds pool => ?_⟩
  have f := tr.fresh (i.keep u.ran) (apart_keep i u apart (by decide) (by decide)) place.1 (by omega) holds (by
    rw [r5, u.byte n5 (by decide)]; exact pool)
  rwa [r5, u.word n5 (by decide), u.word n5 (by decide)] at f

end

end PerpUpG0004.LpRequested
