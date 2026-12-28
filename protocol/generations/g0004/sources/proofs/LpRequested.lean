/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  `Wrapper.executeLpRequest` for a request to redeem, from the entry of the function. Its own checks give what
  `LpExecuted.Start` asks for of the request, its owner's accounts, the pool and the lot (`Entry.start`). What is left as a premise
  (`Entry`) is about the entry alone: where the accounts lie, their recorded lengths, the stack, and keys that differ. The function
  compares none of these keys itself. `apart_keys` shows that all of them differ if the 21 accounts have different keys, except
  payer and owner, and request and lot as one account. The dispatch refuses any other repetition; that is read off the program, not proved.
-/
import PerpUpG0004.LpRequestSteps
import PerpUpG0004.LpRedeemValue

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpRequested

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps (Usable)
open PerpUpG0004.LpCollected (role held)
open PerpUpG0004.LpCohortSettled (Calm supplyOf lockedOf epochOf Pending)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Lengths Spaced Beside Same Sized Housed housed_slots Slots Harmless Plain)
open PerpUpG0004.LpFeeCalls (acct)
open PerpUpG0004.LpRedeemSteps
open PerpUpG0004.LpRedeemed (paidTo Roles Heading)
open PerpUpG0004.LpExecuteSteps PerpUpG0004.LpReturned PerpUpG0004.LpExecuted PerpUpG0004.LpRequestSteps

/-- The key inequalities that the function does not check. The last says that pool, request and lot, if two of them have one key,
    are one account. -/
structure Keys (s : SvmState) (arr : UInt64) : Prop where
  pool : KeyApart s arr 1 [2, 3, 4, 7, 9, 19]
  mint : KeyApart s arr 2 [3, 4, 7, 9, 14, 20]
  market : KeyApart s arr 3 [4, 7, 9]
  portfolio : KeyApart s arr 4 [7, 9, 14, 19, 20]
  request : KeyApart s arr 14 [2, 3, 4, 7, 9, 19]
  lot : KeyApart s arr 20 [2, 3, 4, 7, 9, 19]
  once : ∀ i ∈ [(1 : UInt64), 14, 20], ∀ j ∈ [(1 : UInt64), 14, 20], readPubkey s (role s arr i + 8) = readPubkey s
    (role s arr j + 8) →
    role s arr i = role s arr j

/-- The keys of the owner's two token accounts and of the deposit escrow, which a run may name in an order. -/
structure Payees (s : SvmState) (arr : UInt64) : Prop where
  quote : Payee s arr 16
  escrow : Payee s arr 18
  shares : KeyApart s arr 17 [1, 3, 4, 7, 9, 14]

/-- The 21 accounts have different keys, except that payer and owner may be one, and that request and lot may be one account. -/
def Apart (s : SvmState) (arr : UInt64) : Prop :=
  ∀ i j : UInt64, i.toNat < 21 → j.toNat < 21 → i ≠ j → readPubkey s (role s arr i + 8) = readPubkey s (role s arr j + 8) →
    (i = 0 ∧ j = 15 ∨ i = 15 ∧ j = 0) ∨ (i = 14 ∧ j = 20 ∨ i = 20 ∧ j = 14) ∧ role s arr 14 = role s arr 20

/-- Different keys, as `Apart` says, are enough for all key premises. -/
theorem apart_keys {s : SvmState} {arr : UInt64} (a : Apart s arr) : Keys s arr ∧ Payees s arr := by
  have k (i : UInt64) (js : List UInt64) (l : i.toNat < 21) (h : ∀ j ∈ js, j.toNat < 21 ∧ i ≠ j ∧
      ¬ ((i = 0 ∧ j = 15 ∨ i = 15 ∧ j = 0) ∨ (i = 14 ∧ j = 20 ∨ i = 20 ∧ j = 14))) : KeyApart s arr i js := fun j m e => by
    obtain ⟨h1, h2, h3⟩ := h j m
    rcases a i j l h1 h2 e with q | ⟨q, -⟩
    · exact h3 (.inl q)
    · exact h3 (.inr q)
  refine ⟨⟨k _ _ (by decide) ?_, k _ _ (by decide) ?_, k _ _ (by decide) ?_, k _ _ (by decide) ?_, k _ _ (by decide) ?_,
    k _ _ (by decide) ?_, ?_⟩, ⟨k _ _ (by decide) ?_, k _ _ (by decide) ?_, k _ _ (by decide) ?_⟩⟩
  case refine_7 =>
    intro i mi j mj e
    by_cases q : i = j
    · rw [q]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mi mj
    rcases mi with rfl | rfl | rfl <;> rcases mj with rfl | rfl | rfl <;> first
      | exact absurd rfl q
      | (rcases a _ _ (by decide) (by decide) q e with h | ⟨h, g⟩
         · exact absurd h (by decide)
         · first | exact g | exact g.symm | exact absurd h (by decide))
  all_goals
    intro j m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **The entry**: nothing here is about a called program. `alone` is what the dispatch does with 20 accounts: it lists the
    request again in the place of the lot. -/
structure Entry (room : UInt64 → Nat) (s : SvmState) (arr program count : UInt64) : Prop where
  input : Input s arr 21
  lens : Lengths room s arr 21
  spaced : Spaced room s arr 21
  stack : 9216 ≤ s.stackSp.toNat
  own : Near s program
  redeems : s.readU8 (role s arr 14 + 88 + Req.kind) ≠ 0
  alone : count ≠ 21 → role s arr 20 = role s arr 14
  keys : Keys s arr

section
variable {room : UInt64 → Nat} {s e t : SvmState} {arr program count way clock : UInt64} {priced : Bool} {k : Nat}

/-! ### From the entry to the state after the checks -/

/-- The accounts of the instruction and their data lie above the stack. -/
theorem entry_near (i : Input s arr 21) (j : UInt64) (l : j.toNat < 21) : Near s (role s arr j) ∧ Near s (role s arr j + 88) := by
  have h1 := i.low; have h2 := i.high
  exact near (i.acc j l) (by omega)

theorem slots_small {js : List UInt64} (h : js.all (fun j => decide (j.toNat < 21)) = true) : ∀ j ∈ js, j.toNat < 21 :=
  fun j m => of_decide_eq_true (List.all_eq_true.mp h j m)

theorem apart_keep {x : UInt64} {js : List UInt64} (i : Input s arr 21) (u : Uses k s e) (h : KeyApart s arr x js)
    (l : x.toNat < 21) (h' : js.all (fun j => decide (j.toNat < 21)) = true) : KeyApart e arr x js := fun j m q => h j m (by
  have small := slots_small h'
  have a1 : e.readU64 (arr + 8 * x) = role s arr x := i.same u.ran x l
  have a2 : e.readU64 (arr + 8 * j) = role s arr j := i.same u.ran j (small j m)
  rw [a1, a2, u.name (entry_near i x l).1 (by decide), u.name (entry_near i j (small j m)).1 (by decide)] at q
  exact q)

/-- Pool, request and a reserved lot are three accounts, because the checks found three different lengths. -/
theorem Entry.three (h : Entry room s arr program count) (c : Checked s arr program count) : role s arr 14 ≠ role s arr 1 ∧
    role s arr 20 ≠ role s arr 1 ∧ (flagsOf s arr &&& 4 = 0 → role s arr 20 ≠ role s arr 14) := by
  have kind : s.readU8 (role s arr 14 + 88 + Req.kind) = 1 := by
    have a := c.request.kind; have b := h.redeems
    apply UInt8.toNat_inj.mp
    have a' : (s.readU8 (role s arr 14 + 88 + Req.kind)).toNat ≤ 1 := a
    have b' : (s.readU8 (role s arr 14 + 88 + Req.kind)).toNat ≠ 0 := fun z => b (UInt8.toNat_inj.mp z)
    change _ = 1
    omega
  have size1 : s.readU64 (role s arr 1 + 80) = poolSize := c.accounts.pool.2.1
  have n1 : role s arr 14 ≠ role s arr 1 := fun z => absurd ((z ▸ c.request.size).symm.trans size1) (by decide)
  have own : flagsOf s arr &&& 4 = 0 → role s arr 20 ≠ role s arr 14 := fun f z =>
    absurd ((z ▸ (c.lotted kind f).2.size).symm.trans c.request.size) (by decide)
  have n2 : role s arr 20 ≠ role s arr 1 := by
    by_cases f : flagsOf s arr &&& 4 = 0
    · exact fun z => absurd ((z ▸ (c.lotted kind f).2.size).symm.trans size1) (by decide)
    · rw [h.alone (by rw [c.plain fun z => f z.2]; decide)]; exact n1
  exact ⟨n1, n2, own⟩

/-- **The checks give the premises of the execution.** -/
theorem Entry.start (h : Entry room s arr program count) (run : opened arr program count s = .ok (way, role s arr 14 + 88, clock,
    priced) e) : Start room e arr way ∧ Uses 912 s e ∧ settingOf e = settingOf s ∧ Checked s arr program count := by
  have i := h.input
  have room' := h.stack
  obtain ⟨-, u, c, p⟩ := opened_ok run i (by omega) h.own
  have hs := setting_ok run
  have q := u.room
  have ie := i.keep u.ran
  have ra (j : UInt64) (l : j.toNat < 21) : role e arr j = role s arr j := i.same u.ran j l
  have n14 := entry_near i 14 (by decide)
  obtain ⟨n1, n2, own⟩ := h.three c
  have K := h.keys
  have flags : flagsOf e arr = flagsOf s arr := by
    unfold flagsOf; rw [ra 14 (by decide), u.byte n14.2 (by decide)]
  have cons {x j : UInt64} {js : List UInt64} (a : readPubkey s (role s arr x + 8) ≠ readPubkey s (role s arr j + 8))
      (b : KeyApart s arr x js) : KeyApart s arr x (j :: js) := fun y m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact a
    · exact b y m
  have p14 : readPubkey s (role s arr 1 + 8) ≠ readPubkey s (role s arr 14 + 8) := fun z => n1 (K.once 1 (by decide) 14 (by
    decide) z).symm
  have p20 : readPubkey s (role s arr 1 + 8) ≠ readPubkey s (role s arr 20 + 8) := fun z => n2 (K.once 1 (by decide) 20 (by
    decide) z).symm
  have pool : KeyApart s arr 1 [2, 3, 4, 7, 9, 14, 19, 20] := fun j m => cons p14 (cons p20 K.pool) j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
    rcases m with m | m | m | m | m | m | m | m <;> simp [m])
  have portfolio : KeyApart s arr 4 [3, 7, 9, 14, 19, 20] := cons (fun z => K.market 4 (by decide) z.symm) K.portfolio
  exact ⟨⟨ie, p, by omega, ⟨fun j l => by
    rw [show e.readU64 (arr + 8 * j) = role s arr j from ra j l]
    exact (h.lens j l).moved hs (u.word (entry_near i j l).1 (by decide)), h.spaced.of ra,
    apart_keep i u pool (by decide) (by decide), apart_keep i u K.mint (by decide) (by decide),
    apart_keep i u K.market (by decide) (by decide), apart_keep i u portfolio (by decide) (by decide),
    apart_keep i u K.request (by decide) (by decide), apart_keep i u K.lot (by decide) (by decide)⟩,
    by rw [ra 14 (by decide), u.byte n14.2 (by decide)]; exact h.redeems,
    by rw [ra 14 (by decide), u.byte n14.2 (by decide)]; exact c.pending,
    by rw [flags, ra 14 (by decide), ra 20 (by decide)]; exact own⟩, u, hs, c⟩

/-! ### Back to the entry -/

theorem same_back (u : Uses k s e) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) {x : UInt64} (a : Account x) (h : Same x e t) :
    Same x s t := fun b m => (h b m).trans (u.mem b (by have := a.1; have := m.1; omega))

theorem head_back (i : Input s arr 21) (u : Uses k s e) {j : UInt64} (l : j.toNat < 21) (h : Heading (role s arr j) e t) :
    Heading (role s arr j) s t := fun b g m n =>
  (h b g m n).trans (u.mem b (Nat.le_trans (entry_near i j l).1.1 g))

theorem slots_back (i : Input s arr 21) (u : Uses k s e) : Slots e arr 21 = Slots s arr 21 := funext fun x => propext (by
  constructor <;> rintro ⟨j, l, m⟩ <;>
    exact ⟨j, l, by first | exact m.trans (i.same u.ran j l) | exact m.trans (i.same u.ran j l).symm⟩)

/-- The kind of an account in a state behind the checks. -/
theorem plain_back (i : Input s arr 21) (u : Uses k s e) (hs : settingOf e = settingOf s) {U : Pubkey} {x : UInt64}
    (m : Slots s arr 21 x) (fair : Harmless U (Slots s arr 21) s x) (p : Plain U s x) :
    Slots e arr 21 x ∧ Harmless U (Slots e arr 21) e x ∧ Plain U e x := by
  have h1 := i.low; have h2 := i.high
  rw [slots_back i u]
  obtain ⟨j, l, rfl⟩ := m
  exact ⟨⟨j, l, rfl⟩, fair.of hs (by
    rintro _ ⟨k, lk, rfl⟩
    exact u.name (near (i.acc k lk) (by omega)).1 (by decide)), p.low (i.acc j l) fun a b => u.mem a (by omega)⟩

/-- What a return leaves, said of the entry. -/
theorem returned_back {owed : UInt64} {calm : UInt64 → Prop} {js : List UInt64} (small : ∀ j ∈ js, j.toNat < 21)
    (near' : ∀ q, calm q → q.toNat ≤ 4096) (i : Input s arr 21) (u : Uses k s e) (hs : settingOf e = settingOf s)
    (h : Returned room e t arr owed calm js) :
    Returned room s t arr owed calm js := by
  have h1 := i.low; have h2 := i.high
  have ra (j : UInt64) (l : j.toNat < 21) : role e arr j = role s arr j := i.same u.ran j l
  have n (j : UInt64) (l : j.toNat < 21) := entry_near i j l
  have r1 := ra 1 (by decide); have r2 := ra 2 (by decide); have r14 := ra 14 (by decide); have r15 := ra 15 (by decide)
  have r17 := ra 17 (by decide); have r20 := ra 20 (by decide)
  have w14 (o : UInt64) (l : o.toNat ≤ 4096) := u.word (n 14 (by decide)).2 l
  have w1 (o : UInt64) (l : o.toNat ≤ 4096) := u.word (n 1 (by decide)).2 l
  have key (j : UInt64) (l : j.toNat < 21) := u.name (o := 8) (n j l).1 (by decide)
  have z2 : readPubkey e (role s arr 2 + 8) = _ := key 2 (by decide)
  have z15 : readPubkey e (role s arr 15 + 8) = _ := key 15 (by decide)
  have use : Usable e (role s arr 17) (readPubkey s (role s arr 2 + 8)) (readPubkey s (role s arr 15 + 8)) →
      Usable s (role s arr 17) (readPubkey s (role s arr 2 + 8)) (readPubkey s (role s arr 15 + 8)) := by
    unfold Usable
    have n0 := n 17 (by decide)
    have y := u.name (o := 0) n0.2 (by decide)
    rw [UInt64.add_zero] at y
    rw [u.name n0.1 (by decide), u.word n0.1 (by decide), y, u.name n0.2 (by decide), u.byte n0.2 (by decide)]
    exact id
  obtain ⟨a, b, c, d, f, g, m, o, q, hd, pl⟩ := h
  rw [r14, w14 _ (by decide)] at a b c q
  rw [r1, w1 _ (by decide)] at c d
  rw [r17, r2, r15, z2, z15] at b
  rw [r14] at g m o
  rw [r20] at q
  refine ⟨a, fun x => use (b x), c, d, fun y cy h3 h4 => ?_, g, fun x => ?_, ?_, fun x ax bx x1 x2 x3 h3 h4 => ?_, ?_,
    fun U x m x14 x20 fair p => ?_⟩
  · have := f y cy h3 h4
    rwa [r1, w1 y (near' y cy)] at this
  · obtain ⟨m1, m2, m3, m4⟩ := m x
    exact ⟨m1, m2, m3, fun y ly l1 l2 => (m4 y ly l1 l2).trans (u.byte (n 14 (by decide)).2 ly)⟩
  · rwa [r20] at o
  · have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
    have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have nx : Near s x := (near ax top).1
    have back (js : List UInt64) (small : ∀ j ∈ js, j.toNat < 21)
        (z : Roles s arr x → ∀ j ∈ js, readPubkey s (x + 8) ≠ readPubkey s (role s arr j + 8)) :
        Roles e arr x → ∀ j ∈ js, readPubkey e (x + 8) ≠ readPubkey e (role e arr j + 8) := fun ⟨y, ly, qy⟩ j mj => by
      rw [ra j (small j mj), key j (small j mj), u.name nx (by decide)]
      exact z ⟨y, ly, qy.trans (ra y ly)⟩ j mj
    exact same_back u top ax (q x ax (fun j l => by rw [ra j l]; exact bx j l) (r1 ▸ x1) x2 x3 (back js small h3) fun y =>
      back [17, 19] (slots_small (by decide)) (h4 y))
  · rw [r1] at hd
    exact head_back i u (by decide) hd
  · obtain ⟨m', fair', p'⟩ := plain_back i u hs m fair p
    exact pl U x m' (r14 ▸ x14) (r20 ▸ x20) fair' p'

/-- The orders of an execution name accounts of the instruction alone. -/
theorem execution_same {P Q a b : UInt64 → UInt64} (h : ∀ i : UInt64, i.toNat < 13 → P i = Q i) (h' : ∀ i : UInt64, i.toNat < 21 →
    a i = b i) (n : UInt64) (g : Plan) : execution P a n g = execution Q b n g := by
  have to : a (paidTo g.out.owed g.out.pay) = b (paidTo g.out.owed g.out.pay) := by
    unfold paidTo; split <;> exact h' _ (by decide)
  unfold execution giving LpRedeemed.redemption LpCohortCalls.withdrawals
  rw [LpCohortStages.opening_same h, LpCohortStages.fees_same h, LpRedeemSteps.burns_same h, LpFeeCalls.deposits_same h, to,
    h Blk.core (by decide), h Blk.market (by decide), h' 11 (by decide), h' 19 (by decide), h' 2 (by decide), h' 17 (by decide),
    h' 1 (by decide)]

theorem block_back (i : Input s arr 21) (u : Uses k s e) (j : UInt64) (l : j.toNat < 13) : acct e (arr + 8) j = acct s
    (arr + 8) j := by
  rw [LpCohortCalls.acct_role, LpCohortCalls.acct_role]
  exact i.same u.ran (j + 1) (by rw [plus (n := 1) (by simp; omega)]; simp; omega)

theorem worth_back {g : Plan} {profit : UInt64} (i : Input s arr 21) (u : Uses k s e) (h : Worth e arr g profit) :
    Worth s arr g profit := by
  have r1 : role e arr 1 = role s arr 1 := i.same u.ran 1 (by decide)
  have r2 : role e arr 2 = role s arr 2 := i.same u.ran 2 (by decide)
  have r4 : role e arr 4 = role s arr 4 := i.same u.ran 4 (by decide)
  have r14 : role e arr 14 = role s arr 14 := i.same u.ran 14 (by decide)
  have w (j o : UInt64) (l : j.toNat < 21) (l' : o.toNat ≤ 4096) := u.word (entry_near i j l).2 l'
  have b14 := u.byte (o := Req.flags) (entry_near i 14 (by decide)).2 (by decide)
  obtain ⟨⟨r, m, a, p⟩, c, d, f, q, v, x, y⟩ := h
  unfold quoteOf totalOf equityOf sharesOf flagsOf supplyOf lockedOf epochOf LpCohortSettled.marginOf LpCohortSettled.initialOf at *
  simp only [r1, r2, r4, r14, w 1 _ (by decide) (show Pool.lockedShares.toNat ≤ 4096 by decide),
    w 1 _ (by decide) (show Pool.lockEpoch.toNat ≤ 4096 by decide), w 2 _ (by decide) (show mintSupply.toNat ≤ 4096 by decide),
    w 14 _ (by decide) (show Req.amount.toNat ≤ 4096 by decide), w 14 _ (by decide) (show Req.minOut.toNat ≤ 4096 by decide),
    w 14 _ (by decide) (show Req.maxForfeit.toNat ≤ 4096 by decide), b14] at c d f q v y
  exact ⟨⟨r, m, fun j l => (a j l).trans (block_back i u j l), p⟩, c, d, f, q, v, x, y⟩

theorem executed_back {g : Plan} (i : Input s arr 21) (u : Uses k s e) (hs : settingOf e = settingOf s)
    (h : Executed room e t arr g) : Executed room s t arr g := by
  have h1 := i.low; have h2 := i.high
  have ra (j : UInt64) (l : j.toNat < 21) : role e arr j = role s arr j := i.same u.ran j l
  have w (j o : UInt64) (l : j.toNat < 21) (l' : o.toNat ≤ 4096) := u.word (entry_near i j l).2 l'
  have key (j : UInt64) (l : j.toNat < 21) := u.name (o := 8) (entry_near i j l).1 (by decide)
  have lp : (paidTo g.out.owed g.out.pay).toNat < 21 := by unfold paidTo; split <;> decide
  have rp := ra _ lp
  have r1 := ra 1 (by decide); have r2 := ra 2 (by decide); have r4 := ra 4 (by decide); have r14 := ra 14 (by decide)
  have r20 := ra 20 (by decide)
  have e1 : supplyOf e (role e arr) = supplyOf s (role s arr) := by unfold supplyOf; rw [r2]; exact w 2 _ (by decide) (by decide)
  have e2 : lockedOf e (role e arr) = lockedOf s (role s arr) := by unfold lockedOf; rw [r1]; exact w 1 _ (by decide) (by decide)
  have e3 : epochOf e (role e arr) = epochOf s (role s arr) := by unfold epochOf; rw [r1]; exact w 1 _ (by decide) (by decide)
  have e4 : sharesOf e arr = sharesOf s arr := by unfold sharesOf; rw [r14]; exact w 14 _ (by decide) (by decide)
  have e5 : lockOf e arr g = lockOf s arr g := by unfold lockOf; rw [e4]
  have e6 : supplyOf t (role e arr) = supplyOf t (role s arr) := by unfold supplyOf; rw [r2]
  have e7 : lockedOf t (role e arr) = lockedOf t (role s arr) := by unfold lockedOf; rw [r1]
  have e8 : held e (role s arr (paidTo g.out.owed g.out.pay)) = held s (role s arr (paidTo g.out.owed g.out.pay)) := by
    unfold held; exact w _ _ lp (by decide)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, ⟨b5, b6⟩, b7⟩ := h
  rw [e6, e1, e4] at a1
  rw [r4] at a2
  rw [rp, e8] at a4
  rw [e7, e2, e5] at a5
  rw [r1, e4, w 1 _ (by decide) (by decide)] at a6
  rw [r1, w 1 _ (by decide) (by decide)] at a7
  rw [r14] at a9 b1
  rw [e5, r20, r14] at b2
  rw [e5, r20, e3, e2] at b3
  refine ⟨a1, a2, fun x => ?_, a4, a5, a6, a7, fun q c l1 l2 => ?_, a9, fun x => ?_, b2, fun x => ?_, fun x ax bx h3 => ?_,
    ⟨head_back i u (by decide) (r1 ▸ b5), fun x => head_back i u (by decide) (r20 ▸ b6 (e5.symm ▸ x))⟩,
    fun U x m x14 x20 fair p => ?_⟩
  · have n0 := entry_near i 16 (by decide)
    have y := u.name (o := 0) n0.2 (by decide)
    rw [UInt64.add_zero] at y
    have z := a3 x
    unfold Usable at z ⊢
    rwa [ra 16 (by decide), ra 10 (by decide), ra 15 (by decide), key 10 (by decide), key 15 (by decide), u.name n0.1 (by decide),
      u.word n0.1 (by decide), y, u.name n0.2 (by decide), u.byte n0.2 (by decide)] at z
  · have z := a8 q c l1 l2
    rwa [r1, w 1 q (by decide) c.1] at z
  · obtain ⟨m1, m2, m3, m4⟩ := b1 x
    exact ⟨m1, m2, m3, fun y ly l1 l2 => (m4 y ly l1 l2).trans (u.byte (entry_near i 14 (by decide)).2 ly)⟩
  · obtain ⟨m1, m2, m3, m4⟩ := b3 x
    exact ⟨m1, m2, m3, fun y ly l1 l2 => (m4 y ly l1 l2).trans (u.byte (entry_near i 20 (by decide)).2 ly)⟩
  · have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
    refine same_back u top ax (b4 x ax (fun j l => by rw [ra j l]; exact bx j l) fun ⟨y, ly, qy⟩ j mj => ?_)
    have lj : j.toNat < 21 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mj
      rcases mj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact lp | decide
    rw [ra j lj, key j lj, u.name (near ax top).1 (by decide)]
    exact h3 ⟨y, ly, qy.trans (ra y ly)⟩ j mj
  · obtain ⟨m', fair', p'⟩ := plain_back i u hs m fair p
    exact b7 U x m' (r14.symm ▸ x14) (r20.symm ▸ x20) fair' p'

theorem result_back {g : Plan} {profit : UInt64} (i : Input s arr 21) (u : Uses k s e) (hs : settingOf e = settingOf s)
    (h : Result room e t arr g profit) :
    Result room s t arr g profit := by
  have e4 : sharesOf e arr = sharesOf s arr := by
    unfold sharesOf
    rw [show role e arr 14 = role s arr 14 from i.same u.ran 14 (by decide)]
    exact u.word (entry_near i 14 (by decide)).2 (by decide)
  rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · rw [e4] at b c
    exact .inl ⟨a, b, fun q => returned_back (slots_small (by decide)) (fun _ z => z.1) i u hs (c fun z => apart_keep i u (q z) (by
      decide) (by decide))⟩
  · refine .inr ⟨a, worth_back i u b, fun q => executed_back i u hs (c ?_)⟩
    exact apart_keep i u q (by unfold paidTo; split <;> decide) (by decide)

/-! ### The function -/

/-- The two endings of a run: it executes the request under a plan, or returns the shares without a price, except those that
    stay `owed`. -/
inductive Ending where
  | priced (g : Plan)
  | unpriced (owed : UInt64)

def ordersOf (s : SvmState) (arr : UInt64) : Ending → List Calls
  | .priced g => execution (acct s (arr + 8)) (role s arr) (sharesOf s arr) g
  | .unpriced owed => giving (role s arr) (sharesOf s arr - owed)

/-- What an accepted run from `s` to `t` has done. The checks lead to `e` and to the decision, which says how the run ends. A
    priced run is `Traced` from `e` on, where every account is as in `s`. -/
def Requested (room : UInt64 → Nat) (s t : SvmState) (arr program count : UInt64) (w : Ending) : Prop :=
  Checked s arr program count ∧ ∃ e way clock priced, opened arr program count s = .ok (way, role s arr 14 + 88, clock, priced) e ∧
    Uses 912 s e ∧
    match w with
    | .priced g => priced = true ∧ ∃ v z, Traced e t arr way clock g v z ∧ Result room s t arr g (z.readU64 (v + PoolVal.profit))
    | .unpriced owed => priced = false ∧ (owed = 0 ∨ owed = sharesOf s arr) ∧
      ((owed ≠ sharesOf s arr → KeyApart s arr 17 [1, 14]) → Returned room s t arr owed (fun q => q.toNat ≤ 4096) [])

/-- **`executeLpRequest` for a request to redeem.** Under the premises of `Entry`, whether it fails or not, it makes the orders of
    one ending in this sequence and no other; a run that fails may stop early. An accepted run is what `Requested` says. -/
theorem request_orders (h : Entry room s arr program count) :
    ∃ w, Runs (ordersOf s arr w) (fun t => Requested room s t arr program count w) (executeLpRequest arr program count) s := by
  haveI : Nonempty Ending := ⟨.unpriced 0⟩
  have i := h.input
  rw [request_split]
  refine LpFeesSettled.Runs.pass fun x e run => ?_
  obtain ⟨way, r, clock, priced⟩ := x
  obtain ⟨rfl, -, -, -⟩ := opened_ok run i (by have := h.stack; omega) h.own
  obtain ⟨st, u, hs, c⟩ := h.start run
  have ra (j : UInt64) (l : j.toNat < 21) : role e arr j = role s arr j := i.same u.ran j l
  have n14 := (entry_near i 14 (by decide)).2
  have e4 : sharesOf e arr = sharesOf s arr := by
    unfold sharesOf; rw [ra 14 (by decide)]; exact u.word n14 (by decide)
  cases priced with
  | true =>
    simp only [ite_true]
    obtain ⟨g, k⟩ := execution_orders (clock := clock) st
    rw [ra 14 (by decide), e4, execution_same (block_back i u) ra] at k
    exact ⟨.priced g, LpFeesSettled.Runs.imp k fun t ⟨v, z, tr, res⟩ => ⟨c, e, way, clock, true, run, u, rfl, v, z, tr,
      result_back i u hs res⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨n1, n2, -⟩ := h.three c
    obtain ⟨owed, k⟩ := returned_runs st.input st.party (by have := st.stack; omega) st.kind (by
      rw [ra 14 (by decide), ra 1 (by decide)]; exact n1)
    rw [show e.readU64 (role e arr 14 + 88 + Req.amount) = sharesOf s arr from e4, ra 14 (by decide)] at k
    have same : giving (role e arr) (sharesOf s arr - owed) = giving (role s arr) (sharesOf s arr - owed) := by
      unfold giving
      rw [ra 11 (by decide), ra 19 (by decide), ra 2 (by decide), ra 17 (by decide), ra 1 (by decide)]
    rw [same] at k
    refine ⟨.unpriced owed, LpFeesSettled.Runs.imp k fun t ⟨d, y, ret⟩ => ⟨c, e, way, clock, false, run, u, rfl, ?_, fun q => ?_⟩⟩
    · have z := ret.whole
      rwa [show e.readU64 (role e arr 14 + 88 + Req.amount) = sharesOf s arr from e4] at z
    · have k19 : KeyApart s arr 19 [1, 14] := fun j m => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl
        · exact fun z => h.keys.pool 19 (by decide) z.symm
        · exact fun z => h.keys.request 19 (by decide) z.symm
      refine returned_back (fun _ m => absurd m List.not_mem_nil) (fun _ z => z) i u hs (returned_of st.input ret
        (housed_slots st.input
        st.front.spaced st.front.lens) st.pending ?_ ?_ (fun z => apart_keep i u (q (e4 ▸ z)) (by decide) (by decide))
        (apart_keep i u k19 (by decide) (by decide)))
      · rw [ra 14 (by decide), ra 1 (by decide)]; exact n1
      · rw [ra 20 (by decide), ra 1 (by decide)]; exact n2

/-! ### Accepted runs -/

/-- An accepted run of the instruction for a request to redeem, with the premises about its entry. -/
structure Accepted (room : UInt64 → Nat) (s t : SvmState) (arr program count : UInt64) : Prop where
  entry : Entry room s arr program count
  payees : Payees s arr
  run : executeLpRequest arr program count s = .ok () t

/-- The checks of the instruction pass from `s`, and end with this decision whether the request is priced. -/
def Decides (s : SvmState) (arr program count : UInt64) (priced : Bool) : Prop :=
  ∃ way r clock e, opened arr program count s = .ok (way, r, clock, priced) e

theorem Requested.decided {w : Ending} (h : Requested room s t arr program count w) (d : Decides s arr program count priced) :
    match w with
    | .priced _ => priced = true
    | .unpriced _ => priced = false := by
  obtain ⟨-, e, way, clock, b, run, -, m⟩ := h
  obtain ⟨_, _, _, _, run'⟩ := d
  rw [run] at run'
  simp only [SvmStep.ok.injEq, Prod.mk.injEq] at run'
  obtain ⟨⟨-, -, -, rfl⟩, -⟩ := run'
  cases w <;> exact m.1

/-- **An accepted request that is not priced.** The one order at most is the transfer of the shares out of account 19 into account
    17. That they arrive is not stated: the program does not read a balance again behind the order. -/
theorem Accepted.unpriced (h : Accepted room s t arr program count) (d : Decides s arr program count false) :
    Checked s arr program count ∧ ∃ owed, Makes (giving (role s arr) (sharesOf s arr - owed))
      (executeLpRequest arr program count) s ∧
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

/-- **An accepted request that is priced**, with a plan of this run, whose values and decision the run fixes: from the state `e`
    after the checks it read its values in `g.values`, and it took the return branch or redeemed for what `Worth` says about them. All books are those from
    the entry `s` to the exit `t`. -/
theorem Accepted.at_price (h : Accepted room s t arr program count) (d : Decides s arr program count true) :
    Checked s arr program count ∧ ∃ g e way clock v z,
      Makes (execution (acct s (arr + 8)) (role s arr) (sharesOf s arr) g) (executeLpRequest arr program count) s ∧
      opened arr program count s = .ok (way, role s arr 14 + 88, clock, true) e ∧ Uses 912 s e ∧ Traced e t arr way clock g v z ∧
      (LpRedeemValue.Takes e arr clock true ∧ g.out.returned = true ∧ Returned room s t arr g.out.owed Calm [3, 4, 7, 9] ∨
        LpRedeemValue.Takes e arr clock false ∧ g.out.returned = false ∧ Worth s arr g (z.readU64 (v + PoolVal.profit)) ∧
          Executed room s t arr g) := by
  obtain ⟨w, k⟩ := request_orders h.entry
  have r := k.2 _ _ h.run
  have m := r.decided d
  cases w with
  | unpriced owed => exact absurd (show true = false from m) (by decide)
  | priced g =>
    obtain ⟨c, e, way, clock, _, run, u, rfl, v, z, tr, res⟩ := r
    refine ⟨c, g, e, way, clock, v, z, k.1, run, u, tr, ?_⟩
    have takes : LpRedeemValue.Takes e arr clock g.out.returned := ⟨v, g.values, z, g.out, tr.reached, tr.read, tr.chosen, rfl⟩
    rcases res with ⟨a, -, x⟩ | ⟨a, b, x⟩
    · exact .inl ⟨a ▸ takes, a, x fun _ => h.payees.shares⟩
    · refine .inr ⟨a ▸ takes, a, b, x ?_⟩
      unfold paidTo
      split
      · exact h.payees.escrow
      · exact h.payees.quote

end

end PerpUpG0004.LpRequested
