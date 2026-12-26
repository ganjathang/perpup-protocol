/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The ledger of one pool's locked shares: a model, not a program. Its moves are a lock, a settlement and a collection, in any
  order and across epochs, and an invariant holds after any sequence of them. The definitions and the reasoning are those of
  the released line. That the accounts of a pool follow this ledger is the subject of `LpHistory`.
-/
import LeanSVM.Verify.Memory
import PerpUpG0004.LpModel

set_option autoImplicit false

namespace PerpUpG0004.LpLedger

open LeanSVM LeanSVM.Verify

/-! ### The ledger of one pool and its moves (model) -/

/-- A locked lot: the key of its account, the epoch in which its shares were locked, and its range. -/
structure Entry where
  key : Pubkey
  epoch : Nat
  start : Nat
  lock : Nat

/-- What a pool and its accounts hold of the locked shares. `record n` is the record of epoch `n`, its `T` and `Q`.
    `ranges`, `opened` and `done` are kept by the proofs: every range ever locked in an epoch, the lots that hold shares, and
    the lots collected, each with the amount ordered. -/
structure Ledger where
  locked : Nat
  epoch : Nat
  unpaid : Nat
  record : Nat → Option (Nat × Nat)
  ranges : Nat → List LpModel.Lot
  opened : List Entry
  done : List (Entry × Nat)

def update {α : Type} (f : Nat → α) (n : Nat) (a : α) : Nat → α := fun m => if m = n then a else f m

/-- A pool that has just graduated. -/
def Ledger.empty : Ledger := ⟨0, 0, 0, fun _ => none, fun _ => [], [], []⟩

def Entry.range (e : Entry) : LpModel.Lot := ⟨0, e.start, e.lock⟩

/-- `len` shares are locked into the lot of key `k`. -/
def Ledger.lock (L : Ledger) (k : Pubkey) (len : Nat) : Ledger :=
  { L with locked := L.locked + len, ranges := update L.ranges L.epoch (⟨0, L.locked, len⟩ :: L.ranges L.epoch),
           opened := ⟨k, L.epoch, L.locked, len⟩ :: L.opened }

/-- The epoch is settled with the payment `q`. -/
def Ledger.settle (L : Ledger) (q : Nat) : Ledger :=
  { L with locked := 0, epoch := L.epoch + 1, unpaid := L.unpaid + q, record := update L.record L.epoch (some (L.locked, q)) }

/-- The lot `e` is collected with the amount `due`; `rest` are the other lots that hold shares. -/
def Ledger.collect (L : Ledger) (e : Entry) (rest : List Entry) (due : Nat) : Ledger :=
  { L with unpaid := L.unpaid - due, opened := rest, done := (e, due) :: L.done }

inductive Move : Ledger → Ledger → Prop where
  | lock (L : Ledger) (k : Pubkey) (len : Nat) : 0 < len → (∀ e ∈ L.opened, e.key ≠ k) → Move L (L.lock k len)
  | settle (L : Ledger) (q : Nat) : 0 < L.locked → Move L (L.settle q)
  | collect (L : Ledger) (e : Entry) (rest : List Entry) (total quote : Nat) : L.opened.Perm (e :: rest) →
      L.record e.epoch = some (total, quote) → LpModel.lotDue e.start e.lock total quote ≤ L.unpaid →
      Move L (L.collect e rest (LpModel.lotDue e.start e.lock total quote))
  | same (L : Ledger) : Move L L

/-- Any number of moves, in any order. -/
inductive Reach : Ledger → Ledger → Prop where
  | refl (L : Ledger) : Reach L L
  | step {a b c : Ledger} : Reach a b → Move b c → Reach a c

/-! ### The invariant (model) -/

/-- Every lot that was ever locked and not given up: those that hold shares and those collected. -/
def lots (L : Ledger) : List Entry := L.opened ++ L.done.map Prod.fst

/-- What the record of epoch `n` set aside, zero without a record. -/
def setAside (L : Ledger) (n : Nat) : Nat := (L.record n).elim 0 Prod.snd

/-- What a lot is paid by the record of its epoch, zero while that epoch has none. -/
def dueOf (L : Ledger) (e : Entry) : Nat := (L.record e.epoch).elim 0 fun r => LpModel.lotDue e.start e.lock r.1 r.2

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- What has been ordered for the lots of epoch `n`. -/
def collected (L : Ledger) (n : Nat) : Nat := ((L.done.filter fun d => d.1.epoch == n).map Prod.snd).sum

structure Inv (L : Ledger) : Prop where
  /-- The ranges of the current epoch are adjacent and make up the pool's count of locked shares. -/
  current : LpModel.Tiles (L.ranges L.epoch) L.locked
  /-- Every earlier epoch has a record, and its ranges make up the record's `T`. -/
  settled : ∀ n, n < L.epoch → ∃ total quote, L.record n = some (total, quote) ∧ LpModel.Tiles (L.ranges n) total
  unsettled : ∀ n, L.epoch ≤ n → L.record n = none
  later : ∀ n, L.epoch < n → L.ranges n = []
  ranged : ∀ e ∈ lots L, e.range ∈ L.ranges e.epoch
  /-- No two lots, holding or collected, have the same epoch and start. -/
  once : (lots L).Pairwise fun a b => a.epoch ≠ b.epoch ∨ a.start ≠ b.start
  keys : L.opened.Pairwise fun a b => a.key ≠ b.key
  /-- A collected lot belongs to a settled epoch and was ordered what that record gives it. -/
  paid : ∀ d ∈ L.done, d.1.epoch < L.epoch ∧ d.2 = dueOf L d.1
  money : L.unpaid + (L.done.map Prod.snd).sum = sumTo (setAside L) L.epoch

theorem inv_empty : Inv Ledger.empty :=
  ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl, fun _ h => (nomatch h), .nil, .nil,
    fun _ h => (nomatch h), rfl⟩

theorem update_same {α : Type} (f : Nat → α) (n : Nat) (a : α) : update f n a n = a := ite_eq_left rfl

theorem update_other {α : Type} (f : Nat → α) {n m : Nat} (a : α) (h : m ≠ n) : update f n a m = f m := ite_eq_right h

theorem sumTo_congr {f g : Nat → Nat} : ∀ {n : Nat}, (∀ m, m < n → f m = g m) → sumTo f n = sumTo g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumTo]
    rw [sumTo_congr (n := n) fun m l => h m (by omega), h n (by omega)]

theorem sumTo_le {f g : Nat → Nat} : ∀ {n : Nat}, (∀ m, m < n → f m ≤ g m) → sumTo f n ≤ sumTo g n
  | 0, _ => Nat.le_refl _
  | n + 1, h => Nat.add_le_add (sumTo_le (n := n) fun m l => h m (by omega)) (h n (by omega))

theorem sumTo_add (f g : Nat → Nat) : ∀ n, sumTo (fun m => f m + g m) n = sumTo f n + sumTo g n
  | 0 => rfl
  | n + 1 => by simp only [sumTo, sumTo_add f g n]; omega

theorem sumTo_one (k c : Nat) : ∀ n, sumTo (fun m => if k = m then c else 0) n = if k < n then c else 0
  | 0 => rfl
  | n + 1 => by
    simp only [sumTo, sumTo_one k c n]
    by_cases a : k < n
    · rw [ite_eq_left a, ite_eq_right (show k ≠ n by omega), ite_eq_left (show k < n + 1 by omega)]; rfl
    · by_cases b : k = n
      · rw [ite_eq_right a, ite_eq_left b, ite_eq_left (show k < n + 1 by omega), Nat.zero_add]
      · rw [ite_eq_right a, ite_eq_right b, ite_eq_right (show ¬ k < n + 1 by omega)]

theorem sumTo_zero : ∀ n, sumTo (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by simp only [sumTo, sumTo_zero n]

/-- A sum over a list is the sum over its groups, where what lies outside the groups counts nothing. -/
theorem by_group {α : Type} (group f : α → Nat) (n : Nat) : ∀ (l : List α), (∀ x ∈ l, n ≤ group x → f x = 0) →
    (l.map f).sum = sumTo (fun m => ((l.filter fun x => group x == m).map f).sum) n
  | [], _ => by simp only [List.map_nil, List.filter_nil, List.sum_nil, sumTo_zero]
  | a :: rest, outside => by
    have split (m : Nat) : (((a :: rest).filter fun x => group x == m).map f).sum =
        (if group a = m then f a else 0) + ((rest.filter fun x => group x == m).map f).sum := by
      by_cases h : group a = m
      · rw [List.filter_cons_of_pos (by simpa using h), ite_eq_left h, List.map_cons, List.sum_cons]
      · rw [List.filter_cons_of_neg (by simpa using h), ite_eq_right h, Nat.zero_add]
    rw [sumTo_congr (g := fun m => (if group a = m then f a else 0) + ((rest.filter fun x => group x == m).map f).sum)
      (fun m _ => split m), sumTo_add, sumTo_one, ← by_group group f n rest (fun x m => outside x (List.mem_cons_of_mem _ m)),
      List.map_cons, List.sum_cons]
    by_cases h : group a < n
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, outside a List.mem_cons_self (by omega)]

/-- Ranges with different starts, each one of `all`, add up to at most what `all` adds up to. -/
theorem sum_within (g : LpModel.Lot → Nat) : ∀ (part all : List LpModel.Lot), part.Pairwise (fun a b => a.start ≠ b.start) →
    (∀ x ∈ part, x ∈ all) → (part.map g).sum ≤ (all.map g).sum
  | [], _, _, _ => Nat.zero_le _
  | a :: rest, all, apart, inside => by
    obtain ⟨before, after, e⟩ := List.append_of_mem (inside a List.mem_cons_self)
    obtain ⟨different, tail⟩ := List.pairwise_cons.mp apart
    have z := sum_within g rest (before ++ after) tail fun x m => by
      have n := inside x (List.mem_cons_of_mem _ m)
      rw [e, List.mem_append, List.mem_cons] at n
      rw [List.mem_append]
      rcases n with n | rfl | n
      · exact .inl n
      · exact absurd rfl (different x m)
      · exact .inr n
    rw [e]
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at z ⊢
    omega

/-- The ranges of one tiling that start differently do not overlap. -/
theorem tiles_apart {l : List LpModel.Lot} : ∀ {n : Nat}, LpModel.Tiles l n → ∀ a ∈ l, ∀ b ∈ l, a.start ≠ b.start →
    a.start + a.lock ≤ b.start ∨ b.start + b.lock ≤ a.start := by
  induction l with
  | nil => intro n _ a m; cases m
  | cons x rest ih =>
    intro n t a ma b mb different
    obtain ⟨-, e, tail⟩ := t
    have below (y : LpModel.Lot) (m : y ∈ rest) : y.start + y.lock ≤ x.start := by
      clear ih ma mb different e
      have inside : ∀ (l : List LpModel.Lot) (n : Nat), LpModel.Tiles l n → ∀ y ∈ l, y.start + y.lock ≤ n := by
        intro l
        induction l with
        | nil => intro n _ y m; cases m
        | cons z more ih =>
          intro n t y m
          obtain ⟨-, e, t'⟩ := t
          rcases List.mem_cons.mp m with rfl | m
          · exact Nat.le_of_eq e
          · have := ih _ t' y m; omega
      exact inside rest _ tail y m
    rcases List.mem_cons.mp ma with ea | ma <;> rcases List.mem_cons.mp mb with eb | mb
    · exact absurd (by rw [ea, eb]) different
    · rw [ea]; exact .inr (below b mb)
    · rw [eb]; exact .inl (below a ma)
    · exact ih tail a ma b mb different

theorem dueOf_record {L M : Ledger} {e : Entry} (h : M.record e.epoch = L.record e.epoch) : dueOf M e = dueOf L e := by
  unfold dueOf; rw [h]

theorem inv_lock {L : Ledger} {k : Pubkey} {len : Nat} (v : Inv L) (positive : 0 < len) (free : ∀ e ∈ L.opened, e.key ≠ k) :
    Inv (L.lock k len) := by
  have all : lots (L.lock k len) = ⟨k, L.epoch, L.locked, len⟩ :: lots L := rfl
  have here : (L.lock k len).ranges L.epoch = ⟨0, L.locked, len⟩ :: L.ranges L.epoch := update_same ..
  have there (n : Nat) (h : n ≠ L.epoch) : (L.lock k len).ranges n = L.ranges n := update_other _ _ h
  have grows (n : Nat) (x : LpModel.Lot) (m : x ∈ L.ranges n) : x ∈ (L.lock k len).ranges n := by
    by_cases h : n = L.epoch
    · subst h; rw [here]; exact List.mem_cons_of_mem _ m
    · rw [there n h]; exact m
  have starts : ∀ (l : List LpModel.Lot) (n : Nat), LpModel.Tiles l n → ∀ y ∈ l, y.start < n := by
    intro l
    induction l with
    | nil => intro n _ y m; cases m
    | cons z more ih =>
      intro n t y m
      obtain ⟨p, e, t'⟩ := t
      rcases List.mem_cons.mp m with rfl | m
      · omega
      · have := ih _ t' y m; omega
  refine ⟨?_, fun n l => ?_, v.unsettled, fun n l => ?_, fun e m => ?_, ?_, ?_, v.paid, v.money⟩
  · show LpModel.Tiles ((L.lock k len).ranges L.epoch) (L.locked + len)
    rw [here]; exact ⟨positive, rfl, v.current⟩
  · change n < L.epoch at l
    rw [there n (by omega)]; exact v.settled n l
  · change L.epoch < n at l
    rw [there n (by omega)]; exact v.later n l
  · rw [all, List.mem_cons] at m
    rcases m with rfl | m
    · show _ ∈ (L.lock k len).ranges L.epoch
      rw [here]; exact List.mem_cons_self
    · exact grows _ _ (v.ranged e m)
  · rw [all]
    refine List.pairwise_cons.mpr ⟨fun e m => ?_, v.once⟩
    by_cases h : e.epoch = L.epoch
    · refine .inr (Ne.symm (Nat.ne_of_lt ?_))
      have z := v.ranged e m
      rw [h] at z
      exact starts _ _ v.current _ z
    · exact .inl (Ne.symm h)
  · exact List.pairwise_cons.mpr ⟨fun e m => Ne.symm (free e m), v.keys⟩

theorem inv_settle {L : Ledger} {q : Nat} (v : Inv L) : Inv (L.settle q) := by
  have now : (L.settle q).record L.epoch = some (L.locked, q) := update_same ..
  have other (n : Nat) (h : n ≠ L.epoch) : (L.settle q).record n = L.record n := update_other _ _ h
  have empty : L.ranges (L.epoch + 1) = [] := v.later _ (Nat.lt_succ_self _)
  refine ⟨?_, fun n l => ?_, fun n l => ?_, fun n l => ?_, v.ranged, v.once, v.keys, fun d m => ?_, ?_⟩
  · show LpModel.Tiles (L.ranges (L.epoch + 1)) 0
    rw [empty]; rfl
  · change n < L.epoch + 1 at l
    by_cases h : n = L.epoch
    · subst h; exact ⟨L.locked, q, now, v.current⟩
    · rw [other n h]; exact v.settled n (by omega)
  · change L.epoch + 1 ≤ n at l
    rw [other n (by omega)]; exact v.unsettled n (by omega)
  · change L.epoch + 1 < n at l
    exact v.later n (by omega)
  · obtain ⟨l, e⟩ := v.paid d m
    refine ⟨Nat.lt_succ_of_lt l, e.trans (dueOf_record ?_).symm⟩
    exact other _ (by omega)
  · have before : sumTo (setAside (L.settle q)) L.epoch = sumTo (setAside L) L.epoch :=
      sumTo_congr fun n l => by unfold setAside; rw [other n (by omega)]
    have this : setAside (L.settle q) L.epoch = q := by unfold setAside; rw [now]; rfl
    show L.unpaid + q + (L.done.map Prod.snd).sum = sumTo (setAside (L.settle q)) L.epoch + setAside (L.settle q) L.epoch
    rw [before, this, ← v.money]; omega

theorem inv_collect {L : Ledger} {e : Entry} {rest : List Entry} {total quote : Nat} (v : Inv L) (held : L.opened.Perm (e :: rest))
    (rec : L.record e.epoch = some (total, quote)) (covered : LpModel.lotDue e.start e.lock total quote ≤ L.unpaid) :
    Inv (L.collect e rest (LpModel.lotDue e.start e.lock total quote)) := by
  have moved : (lots L).Perm (lots (L.collect e rest (LpModel.lotDue e.start e.lock total quote))) := by
    show (L.opened ++ L.done.map Prod.fst).Perm (rest ++ e :: L.done.map Prod.fst)
    exact (held.append_right _).trans List.perm_middle.symm
  have settled : e.epoch < L.epoch := Nat.lt_of_not_le fun h => by
    rw [v.unsettled _ h] at rec; cases rec
  refine ⟨v.current, v.settled, v.unsettled, v.later, fun x m => v.ranged x (moved.mem_iff.mpr m),
    (moved.pairwise_iff fun h => h.imp Ne.symm Ne.symm).mp v.once,
    (List.pairwise_cons.mp ((held.pairwise_iff Ne.symm).mp v.keys)).2, fun d m => ?_, ?_⟩
  · rcases List.mem_cons.mp m with rfl | m
    · refine ⟨settled, ?_⟩
      show _ = dueOf L e
      unfold dueOf; rw [rec]; rfl
    · exact v.paid d m
  · show L.unpaid - LpModel.lotDue e.start e.lock total quote +
        (LpModel.lotDue e.start e.lock total quote :: L.done.map Prod.snd).sum =
      sumTo (setAside L) L.epoch
    rw [List.sum_cons, ← v.money]; omega

theorem inv_move {L M : Ledger} (v : Inv L) (m : Move L M) : Inv M := by
  cases m with
  | lock k len p f => exact inv_lock v p f
  | settle q _ => exact inv_settle v
  | collect e rest total quote h r c => exact inv_collect v h r c
  | same => exact v

/-- **The invariant holds after any history** that starts at a graduated pool. -/
theorem inv_reach {L M : Ledger} (v : Inv L) (r : Reach L M) : Inv M := by
  induction r with
  | refl => exact v
  | step _ m ih => exact inv_move ih m

/-! ### What the invariant says (model) -/

/-- **A record, once there, never changes**, whatever follows. -/
theorem record_stays {L M : Ledger} {n : Nat} {r : Nat × Nat} (v : Inv L) (h : Reach L M) (rec : L.record n = some r) :
    M.record n = some r := by
  induction h with
  | refl => exact rec
  | step before m ih =>
    have w := inv_reach v before
    cases m with
    | lock => exact ih
    | settle q _ =>
      refine (update_other _ _ fun e => ?_).trans ih
      rw [w.unsettled n (by omega)] at ih
      cases ih
    | collect => exact ih
    | same => exact ih

/-- **Every record was written by a settlement of its epoch:** in the history there is a settlement from a state of epoch
    `n` with exactly `total` shares locked, which set aside exactly `quote`. -/
theorem record_written {M : Ledger} {n total quote : Nat} (h : Reach Ledger.empty M) (rec : M.record n = some (total, quote)) :
    ∃ L, Reach Ledger.empty L ∧ L.epoch = n ∧ L.locked = total ∧ 0 < total ∧ Reach (L.settle quote) M := by
  generalize start : Ledger.empty = first at h ⊢
  induction h with
  | refl => subst start; cases rec
  | @step b c before m ih =>
    cases m with
    | lock k len p f =>
      obtain ⟨L, a, b', c', d, e⟩ := ih rec
      exact ⟨L, a, b', c', d, e.step (.lock _ k len p f)⟩
    | settle q p =>
      change update b.record b.epoch (some (b.locked, q)) n = some (total, quote) at rec
      by_cases e : n = b.epoch
      · subst e
        rw [update_same] at rec
        cases rec
        exact ⟨b, before, rfl, rfl, p, .refl _⟩
      · rw [update_other _ _ e] at rec
        obtain ⟨L, a, b', c', d, e'⟩ := ih rec
        exact ⟨L, a, b', c', d, e'.step (.settle _ q p)⟩
    | collect e rest total' quote' held r c =>
      obtain ⟨L, a, b', c', d, e'⟩ := ih rec
      exact ⟨L, a, b', c', d, e'.step (.collect _ e rest total' quote' held r c)⟩
    | same => exact ih rec

/-- **The lots of one epoch never overlap**, whether they still hold shares or have been collected. -/
theorem lots_apart {L : Ledger} (v : Inv L) :
    (lots L).Pairwise fun a b => a.epoch = b.epoch → a.start + a.lock ≤ b.start ∨ b.start + b.lock ≤ a.start := by
  refine v.once.imp_of_mem fun {a b} ma mb different same => ?_
  have tiles : ∃ n, LpModel.Tiles (L.ranges b.epoch) n := by
    by_cases h : b.epoch < L.epoch
    · obtain ⟨total, _, _, t⟩ := v.settled _ h; exact ⟨total, t⟩
    · by_cases e : b.epoch = L.epoch
      · rw [e]; exact ⟨_, v.current⟩
      · rw [v.later _ (by omega)]; exact ⟨0, rfl⟩
  obtain ⟨n, t⟩ := tiles
  have x := v.ranged a ma
  rw [same] at x
  exact tiles_apart t a.range x b.range (v.ranged b mb) (different.resolve_left fun h => h same)

/-- **The lots of a settled epoch together are given at most what was set aside for it**, collected or not. -/
theorem epoch_covered {L : Ledger} {n total quote : Nat} (v : Inv L) (rec : L.record n = some (total, quote)) :
    (((lots L).filter fun e => e.epoch == n).map (dueOf L)).sum ≤ quote := by
  have old : n < L.epoch := Nat.lt_of_not_le fun h => by rw [v.unsettled _ h] at rec; cases rec
  obtain ⟨total', quote', rec', t⟩ := v.settled n old
  rw [rec] at rec'
  cases rec'
  have mine (e : Entry) (m : e ∈ (lots L).filter fun e => e.epoch == n) : e ∈ lots L ∧ e.epoch = n := by
    obtain ⟨a, b⟩ := List.mem_filter.mp m
    exact ⟨a, by simpa using b⟩
  have due : ((lots L).filter fun e => e.epoch == n).map (dueOf L) =
      (((lots L).filter fun e => e.epoch == n).map Entry.range).map fun x => LpModel.lotDue x.start x.lock total quote := by
    rw [List.map_map]
    refine List.map_congr_left fun e m => ?_
    unfold dueOf
    rw [(mine e m).2, rec]; rfl
  have apart : (((lots L).filter fun e => e.epoch == n).map Entry.range).Pairwise fun a b => a.start ≠ b.start := by
    rw [List.pairwise_map]
    refine (v.once.filter _).imp_of_mem fun {a b} ma mb h => h.resolve_left fun d => d ?_
    rw [(mine a ma).2, (mine b mb).2]
  have z := sum_within (fun x => LpModel.lotDue x.start x.lock total quote) _ (L.ranges n) apart fun x m => by
    obtain ⟨e, me, rfl⟩ := List.mem_map.mp m
    have r := v.ranged e (mine e me).1
    rw [(mine e me).2] at r
    exact r
  rw [due]
  refine Nat.le_trans z ?_
  rw [LpModel.lots_sum (quote := quote) (total := total) t]
  rcases Nat.eq_zero_or_pos total with h | h
  · subst h; simp
  · rw [Nat.mul_div_cancel _ h]; exact Nat.le_refl _

/-- **The collections of an epoch order at most its payment.** -/
theorem collected_le {L : Ledger} {n total quote : Nat} (v : Inv L) (rec : L.record n = some (total, quote)) :
    collected L n ≤ quote := by
  refine Nat.le_trans ?_ (epoch_covered v rec)
  have done : ((L.done.filter fun d => d.1.epoch == n).map Prod.snd) =
      ((L.done.map Prod.fst).filter fun e => e.epoch == n).map (dueOf L) := by
    rw [List.filter_map, List.map_map]
    exact List.map_congr_left fun d m => (v.paid d (List.mem_filter.mp m).1).2
  unfold collected lots
  rw [done, List.filter_append, List.map_append, List.sum_append]
  omega

/-- **The unpaid counter is what the settled epochs have not yet ordered out.** -/
theorem unpaid_is {L : Ledger} (v : Inv L) : L.unpaid = sumTo (fun n => setAside L n - collected L n) L.epoch := by
  have groups : (L.done.map Prod.snd).sum = sumTo (collected L) L.epoch :=
    by_group (fun d : Entry × Nat => d.1.epoch) Prod.snd L.epoch L.done fun d m h => absurd (v.paid d m).1 (by omega)
  have whole : sumTo (fun n => (setAside L n - collected L n) + collected L n) L.epoch = sumTo (setAside L) L.epoch := by
    refine sumTo_congr fun n l => ?_
    obtain ⟨total, quote, rec, -⟩ := v.settled n l
    have := collected_le v rec
    have e : setAside L n = quote := by unfold setAside; rw [rec]; rfl
    omega
  rw [sumTo_add] at whole
  have := v.money
  omega

/-- **Every lot that still holds shares of a settled epoch is covered**, all of them together. -/
theorem holders_covered {L : Ledger} (v : Inv L) : (L.opened.map (dueOf L)).sum ≤ L.unpaid := by
  have outside (e : Entry) (_ : e ∈ lots L) (h : L.epoch ≤ e.epoch) : dueOf L e = 0 := by
    unfold dueOf; rw [v.unsettled _ h]; rfl
  have total : ((lots L).map (dueOf L)).sum ≤ sumTo (setAside L) L.epoch := by
    rw [by_group Entry.epoch (dueOf L) L.epoch (lots L) outside]
    refine sumTo_le fun n l => ?_
    obtain ⟨total, quote, rec, -⟩ := v.settled n l
    have e : setAside L n = quote := by unfold setAside; rw [rec]; rfl
    rw [e]; exact epoch_covered v rec
  have done : (L.done.map Prod.fst).map (dueOf L) = L.done.map Prod.snd := by
    rw [List.map_map]
    exact List.map_congr_left fun d m => (v.paid d m).2.symm
  unfold lots at total
  rw [List.map_append, List.sum_append, done, ← v.money] at total
  omega

end PerpUpG0004.LpLedger
