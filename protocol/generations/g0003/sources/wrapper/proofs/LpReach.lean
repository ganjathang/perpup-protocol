/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  One pool over a history: an invariant over any sequence of locks, settlements and collections, in any order and across
  epochs. The first half is a ledger of the locked shares and its moves; that half is a model. The second half is a history
  of the pool's concrete accounts, by public key, in which each step is a successful execution of a handler or leaves those
  accounts as they are (`Frame`), and shows that the ledger follows it. What the runtime does between two instructions is
  assumed, and stated in one place.
-/
import PerpUpG0003.LpRunning
import PerpUpG0003.LpDrawn
import PerpUpG0003.LpSettleLocked
import PerpUpG0003.LpModel
import PerpUpG0003.LpStart

namespace PerpUpG0003.LpReach

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0003.LpHandlers
  PerpUpG0003.LpExits PerpUpG0003.LpLots PerpUpG0003.LpReturn PerpUpG0003.LpRunning PerpUpG0003.LpDrawn
  PerpUpG0003.LpRequests PerpUpG0003.LpPool PerpUpG0003.Wrapper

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
  · show L.unpaid - LpModel.lotDue e.start e.lock total quote + (LpModel.lotDue e.start e.lock total quote :: L.done.map Prod.snd).sum =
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

/-! ### The accounts of one pool, and what is assumed of the runtime -/

/-- The words of a lot account. -/
structure LotWords where
  epoch : UInt64
  start : UInt64
  lock : UInt64

/-- The words of a record account. -/
structure RecordWords where
  epoch : UInt64
  shares : UInt64
  payment : UInt64

/-- What one pool holds of the locked shares between two instructions: the three words of its pool account, and its lot and
    record accounts by public key. -/
structure Chain where
  locked : UInt64
  epoch : UInt64
  unpaid : UInt64
  lot : Pubkey → Option LotWords
  record : Pubkey → Option RecordWords

open Classical in
noncomputable def put {α : Type} (f : Pubkey → α) (k : Pubkey) (a : α) : Pubkey → α := fun x => if x = k then a else f x

def lotIn (s : SvmState) (a : UInt64) : LotWords :=
  ⟨s.readU64 (a + 88 + Lot.epoch), s.readU64 (a + 88 + Lot.start), s.readU64 (a + 88 + Lot.lock)⟩

def recordIn (s : SvmState) (a : UInt64) : RecordWords :=
  ⟨s.readU64 (a + 88 + End.epoch), s.readU64 (a + 88 + End.shares), s.readU64 (a + 88 + End.payment)⟩

/-- **Assumed: an instruction starts with what the pool holds.** The account at `a` is this pool, and its three words are
    those of `C`. -/
structure PoolIn (pool : Pubkey) (C : Chain) (s : SvmState) (a : UInt64) : Prop where
  key : readPubkey s (a + 8) = pool
  locked : s.readU64 (a + 88 + Pool.lockedShares) = C.locked
  epoch : s.readU64 (a + 88 + Pool.lockEpoch) = C.epoch
  unpaid : s.readU64 (a + 88 + Pool.settledUnpaid) = C.unpaid

/-- **Assumed: a lot account that an instruction is given holds what the pool holds under its key.** -/
def LotIn (C : Chain) (s : SvmState) (a : UInt64) : Prop := C.lot (readPubkey s (a + 8)) = some (lotIn s a)

/-- **Assumed: a record account that an instruction is given holds what the pool holds under its key.** -/
def RecordIn (C : Chain) (s : SvmState) (a : UInt64) : Prop := C.record (readPubkey s (a + 8)) = some (recordIn s a)

/-- **Assumed: a key under which the pool holds a record is not an empty account.** -/
def RecordTaken (C : Chain) (s : SvmState) (a : UInt64) : Prop :=
  C.record (readPubkey s (a + 8)) ≠ none → s.readU64 (a + 80) ≠ 0

/-- The pool's words as `t` holds them at `a`; lots and records as before. -/
def withPool (C : Chain) (t : SvmState) (a : UInt64) : Chain :=
  { C with locked := t.readU64 (a + 88 + Pool.lockedShares), epoch := t.readU64 (a + 88 + Pool.lockEpoch),
           unpaid := t.readU64 (a + 88 + Pool.settledUnpaid) }

/-- **The assumption about every other instruction:** it leaves the pool's three words and every record, and it neither
    changes, removes nor adds a lot that holds shares. -/
structure Frame (C D : Chain) : Prop where
  locked : D.locked = C.locked
  epoch : D.epoch = C.epoch
  unpaid : D.unpaid = C.unpaid
  record : D.record = C.record
  lots : ∀ k w, (C.lot k = some w ∨ D.lot k = some w) → w.lock ≠ 0 → D.lot k = C.lot k

/-! ### The three executions -/

/-- A successful `settleLocked`, from `s` to `t`, under the conditions of `settle_locked`. -/
structure SettleCall (s t : SvmState) (arr data program : UInt64) : Prop where
  input : Input s arr 17
  room : 4096 ≤ s.stackSp.toNat
  near : Near s data
  dataKept : DataKept s data (s.readU64 (arr + 8 * 1))
  programKept : DataKept s (program - 1) (s.readU64 (arr + 8 * 1))
  shield : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 1))
  keys : KeysKept s (fun x => ∃ j : UInt64, SettleKey j ∧ x = s.readU64 (arr + 8 * j))
  ids : DistinctIds (readPubkey s program)
  system : readPubkey s program ≠ ⟨0, 0, 0, 0⟩
  ran : settleLocked arr data program s = .ok () t

/-- A successful `collectLocked`, from `s` to `t`, under the conditions of `collect_drawn`. -/
structure CollectCall (s t : SvmState) (arr program : UInt64) : Prop where
  input : Input s arr 8
  own : Near s program
  room : 2048 ≤ s.stackSp.toNat
  shield : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 1))
  ids : DistinctIds (readPubkey s program)
  ran : collectLocked arr program s = .ok () t

/-- A successful `executeLpRequest` of a redemption, from `s` to `t`, under the conditions of `execute_redemption`, with
    `Shields` for the reserved lot as well. -/
structure RedeemCall (s t : SvmState) (arr program count : UInt64) : Prop where
  input : Input s arr 21
  own : Near s program
  room : 4096 ≤ s.stackSp.toNat
  poolShield : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 1))
  requestShield : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 14))
  lotShield : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 20))
  keys : KeysKept s (fun x => ∃ j : UInt64, RunningKey j ∧ x = s.readU64 (arr + 8 * j))
  ids : DistinctIds (readPubkey s program)
  burns : BurnSupply s (shares (fun j => s.readU64 (arr + 8 + 8 * j)) (s.readU64 (arr + 8 * 19)) 8
    (s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount))) (s.readU64 (arr + 8 * 2))
  redemption : s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) ≠ 0
  ran : executeLpRequest arr program count s = .ok () t

/-- What an execution that locked `len` shares left in the reserved lot (account 20) and the pool (account 1). -/
structure LockedSome (s t : SvmState) (arr len : UInt64) : Prop where
  positive : len ≠ 0
  made : LockedLot t (s.readU64 (arr + 8 * 20)) (s.readU64 (arr + 8 * 1))
    (s.readU64 (s.readU64 (arr + 8 * 1) + 88 + Pool.lockedShares)) len
  stays : LockStays s t (s.readU64 (arr + 8 * 20)) (s.readU64 (arr + 8 * 1))
  /-- The reserved lot is now of the epoch that was open, and held no share before. -/
  current : t.readU64 (s.readU64 (arr + 8 * 20) + 88 + Lot.epoch) = s.readU64 (s.readU64 (arr + 8 * 1) + 88 + Pool.lockEpoch)
  empty : s.readU64 (s.readU64 (arr + 8 * 20) + 88 + Lot.lock) = 0

/-- How a successful redemption ends, in terms of the calls `l` that it makes. Either the shares of the request go back:
    the calls are those of fee settlement, if it was reached, and the transfer of the shares. Or the request is priced: the
    calls are those of fee settlement, the burn and the payment, `x` is the share count that the program calculates from the
    values it reads after fee settlement, and `locked x` holds. -/
def Ends (s t : SvmState) (arr program count : UInt64) (l : List Calls) (locked : UInt64 → Prop) : Prop :=
  let a := fun j : UInt64 => s.readU64 (arr + 8 * j)
  let P := fun j : UInt64 => s.readU64 (arr + 8 + 8 * j)
  let n := s.readU64 (a 14 + 88 + Req.amount)
  (∃ pre back, l = pre ++ paidTo ⟨a 11, a 19, a 2, a 17, a 1, back⟩ (readPubkey s (a 14 + 88 + Req.user)) ∧ (back = n ∨ back = 0) ∧
    (pre = [] ∨ ∃ q w way vp, Settles executeRedemption s arr program count q w way vp ∧ pre = settleCalls P (arr + 8) q) ∧
    LpReturn.Kept t (a 14) (s.readU8 (a 14 + 88 + Req.kind)) (n - back)) ∨
  (∃ q w way vp x pay dest paid, Settles executeRedemption s arr program count q w way vp ∧
    l = settleCalls P (arr + 8) q ++ (Placed (shares P (a 19) 8 n) :: payoutTo P dest pay paid) ∧
    let T := w.readU64 (a 2 + 88 + mintSupply) + w.readU64 (a 1 + 88 + Pool.lockedShares)
    let E := w.readU64 (a 4 + 88 + Pfl.capital) + w.readU64 (a 4 + 88 + Pfl.lockedMm)
    let F := w.readU64 (a 4 + 88 + Pfl.capital)
    x.toNat = LpModel.payable n.toNat (w.readU64 (a 2 + 88 + mintSupply)).toNat T.toNat E.toNat
      (availableQuote F E (w.readU64 (a 4 + 88 + Pfl.margin))).toNat ∧
    x.toNat ≤ n.toNat ∧ locked x)

/-- **Every successful redemption** either gives the shares of the request back, or burns the request's shares; in the
    second case, if the calculated paid share count `x` is below the requested amount, the reserved lot records the
    other `n - x` shares in the epoch that was open. -/
theorem redemption_cases {s t : SvmState} {arr program count : UInt64} (c : RedeemCall s t arr program count) :
    ∃ l, Makes l (executeLpRequest arr program count) s ∧
      Ends s t arr program count l (fun x =>
        s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount) - x ≠ 0 →
          LockedSome s t arr (s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount) - x)) := by
  obtain ⟨l, run⟩ := execute_redemption c.input c.own c.room c.poolShield c.requestShield c.keys c.ids c.burns c.redemption
  obtain ⟨accepted, out⟩ := run.2 () t c.ran
  refine ⟨l, run.1, ?_⟩
  rcases out with ⟨pre, back, el, one, settled, kept, _⟩ | ⟨q, w, way, vp, x, pay, dest, settles, el, priced, lot⟩
  · exact .inl ⟨pre, back, el, one, settled, kept⟩
  refine .inr ⟨q, w, way, vp, x, pay, dest, _, settles, el, priced.calculated, priced.part.1, fun nz => ?_⟩
  obtain ⟨ne1, ne14, lown, empty⟩ := lot nz
  have fees := fees_keep c.input c.room c.poolShield c.keys c.ids accepted.accounts settles.runtime settles.quiet settles.settled
  have locked := fees.1 Pool.lockedShares (.inl rfl)
  obtain ⟨made, stays⟩ := priced.written nz ne1 ne14 c.lotShield lown c.poolShield accepted.accounts.pool.1
  rw [locked] at made
  exact ⟨nz, made, stays, stays.lotEpoch, empty⟩

/-! ### The history of a pool -/

/-- A step of one pool. A settlement, a collection or a redemption that locks is a successful execution that starts with
    what the pool holds, and the step ends with what that execution left. Every other instruction satisfies `Frame`; so does
    a redemption that locks nothing, which this file does not prove. That the program's writes to these accounts are the ones
    taken over here, and that it writes no other lot or record, is part of the assumption. -/
inductive Step (pool : Pubkey) : Chain → Chain → Prop where
  | settled {C : Chain} {s t : SvmState} {arr data program : UInt64} : SettleCall s t arr data program →
      PoolIn pool C s (s.readU64 (arr + 8 * 1)) → RecordTaken C s (s.readU64 (arr + 8 * 15)) →
      Step pool C { withPool C t (s.readU64 (arr + 8 * 1)) with
        record := put C.record (readPubkey s (s.readU64 (arr + 8 * 15) + 8))
          (some ⟨C.epoch, C.locked, t.readU64 (s.readU64 (arr + 8 * 1) + 88 + Pool.settledUnpaid) - C.unpaid⟩) }
  | collected {C : Chain} {s t : SvmState} {arr program : UInt64} : CollectCall s t arr program →
      PoolIn pool C s (s.readU64 (arr + 8 * 1)) → LotIn C s (s.readU64 (arr + 8 * 2)) →
      RecordIn C s (s.readU64 (arr + 8 * 3)) →
      Step pool C { withPool C t (s.readU64 (arr + 8 * 1)) with
        lot := put C.lot (readPubkey s (s.readU64 (arr + 8 * 2) + 8)) none }
  | redeemed {C D : Chain} {s t : SvmState} {arr program count : UInt64} : RedeemCall s t arr program count →
      PoolIn pool C s (s.readU64 (arr + 8 * 1)) →
      ((∃ len, LockedSome s t arr len) → LotIn C s (s.readU64 (arr + 8 * 20)) ∧
        D = { withPool C t (s.readU64 (arr + 8 * 1)) with
          lot := put C.lot (readPubkey s (s.readU64 (arr + 8 * 20) + 8)) (some (lotIn t (s.readU64 (arr + 8 * 20)))) }) →
      ((∀ len, ¬ LockedSome s t arr len) → Frame C D) → Step pool C D
  | other {C D : Chain} : Frame C D → Step pool C D

/-- **The words that a settlement step records are the ones the settlement wrote.** Its execution writes, into the record
    account, the epoch and the locked shares that the pool held when it began and the amount that it added to
    `settledUnpaid`, in the state `q` of this run from which the payment is ordered (`SettleRun`). That the account still holds them in `t` needs `Shields` for it and
    that this program owns it when the payment is ordered (`CohortSettled.stays`); over later steps it is `Frame`. -/
theorem record_of_settlement {pool : Pubkey} {C : Chain} {s t : SvmState} {arr data program : UInt64}
    (c : SettleCall s t arr data program) (p : PoolIn pool C s (s.readU64 (arr + 8 * 1))) :
    let e := s.readU64 (arr + 8 * 15)
    let paid := t.readU64 (s.readU64 (arr + 8 * 1) + 88 + Pool.settledUnpaid) - C.unpaid
    ∃ w q : SvmState, SettleRun s w q t arr data program (worth w (fun j => s.readU64 (arr + 8 * j)) C.locked) ∧
      EndWritten q (e + 88) C.epoch C.locked paid ∧
      (Shields s (readPubkey s program) e → readPubkey q (e + 40) = readPubkey s program → recordIn t e = ⟨C.epoch, C.locked, paid⟩) := by
  intro e paid
  have run := settle_locked c.input c.room c.near c.dataKept c.programKept c.shield c.keys c.ids c.system
  obtain ⟨q, h⟩ := run.2 () t c.ran
  have ran := h.run
  have reserved := h.reserved
  have record := h.record
  have stays := h.stays
  dsimp only at ran reserved record stays
  rw [p.locked] at ran
  have value := UInt64.toNat_sub_of_le (t.readU64 (s.readU64 (arr + 8 * 1) + 88 + Pool.settledUnpaid)) C.unpaid
    (UInt64.le_iff_toNat_le.mpr (by rw [← p.unpaid]; omega))
  rw [p.locked, p.unpaid] at reserved
  rw [p.locked, p.epoch] at record stays
  generalize worth _ (fun j => s.readU64 (arr + 8 * j)) C.locked = due at reserved record stays
  have amount : paid = due := UInt64.toNat.inj (by
    show (t.readU64 _ - C.unpaid).toNat = _
    rw [value, reserved]; omega)
  refine ⟨_, q, ran, amount ▸ record, fun shield own => ?_⟩
  have kept := amount ▸ stays shield own
  unfold recordIn
  rw [kept.epoch_, kept.shares_, kept.payment_]

/-- **A redemption that locks nothing is a return, or the calculated paid share count is the whole request.** `Frame` is
    assumed of both; every other successful redemption locks. -/
theorem unlocking_redemption {s t : SvmState} {arr program count : UInt64} (c : RedeemCall s t arr program count)
    (h : ∀ len, ¬ LockedSome s t arr len) :
    ∃ l, Makes l (executeLpRequest arr program count) s ∧
      Ends s t arr program count l (fun x => s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount) - x = 0) := by
  obtain ⟨l, made, ends⟩ := redemption_cases c
  refine ⟨l, made, ?_⟩
  rcases ends with back | ⟨q, w, way, vp, x, pay, dest, paid, settles, el, calculated, le, locks⟩
  · exact .inl back
  · exact .inr ⟨q, w, way, vp, x, pay, dest, paid, settles, el, calculated, le,
      Classical.byContradiction fun ne => h _ (locks ne)⟩

/-- What the accounts and the ledger have in common. -/
structure Follows (C : Chain) (L : Ledger) : Prop where
  locked : C.locked.toNat = L.locked
  epoch : C.epoch.toNat = L.epoch
  unpaid : C.unpaid.toNat = L.unpaid
  record : ∀ k r, C.record k = some r → L.record r.epoch.toNat = some (r.shares.toNat, r.payment.toNat)
  listed : ∀ k w, C.lot k = some w → w.lock ≠ 0 → (⟨k, w.epoch.toNat, w.start.toNat, w.lock.toNat⟩ : Entry) ∈ L.opened
  held : ∀ e ∈ L.opened, ∃ w, C.lot e.key = some w ∧ w.lock ≠ 0 ∧ w.epoch.toNat = e.epoch ∧ w.start.toNat = e.start ∧
    w.lock.toNat = e.lock

theorem put_same {α : Type} (f : Pubkey → α) (k : Pubkey) (a : α) : put f k a k = a := by
  unfold put; exact ite_eq_left rfl

theorem put_other {α : Type} (f : Pubkey → α) {k x : Pubkey} (a : α) (h : x ≠ k) : put f k a x = f x := by
  unfold put; exact ite_eq_right h

theorem follows_frame {C D : Chain} {L : Ledger} (f : Follows C L) (h : Frame C D) : Follows D L := by
  refine ⟨h.locked ▸ f.locked, h.epoch ▸ f.epoch, h.unpaid ▸ f.unpaid, h.record ▸ f.record, fun k w m n => ?_, fun e m => ?_⟩
  · rw [h.lots k w (.inr m) n] at m
    exact f.listed k w m n
  · obtain ⟨w, a, n, rest⟩ := f.held e m
    exact ⟨w, (h.lots e.key w (.inl a) n).trans a, n, rest⟩

/-- **A settlement moves the ledger by a settlement**, and the accounts follow it. -/
theorem settled_follows {pool : Pubkey} {C : Chain} {L : Ledger} {s t : SvmState} {arr data program : UInt64}
    (c : SettleCall s t arr data program) (p : PoolIn pool C s (s.readU64 (arr + 8 * 1)))
    (v : Inv L) (f : Follows C L) :
    let paid := t.readU64 (s.readU64 (arr + 8 * 1) + 88 + Pool.settledUnpaid) - C.unpaid
    Move L (L.settle paid.toNat) ∧
      Follows { withPool C t (s.readU64 (arr + 8 * 1)) with
        record := put C.record (readPubkey s (s.readU64 (arr + 8 * 15) + 8)) (some ⟨C.epoch, C.locked, paid⟩) }
        (L.settle paid.toNat) := by
  intro paid
  have run := settle_locked c.input c.room c.near c.dataKept c.programKept c.shield c.keys c.ids c.system
  obtain ⟨q, h⟩ := run.2 () t c.ran
  have positive : 0 < L.locked := by
    rw [← f.locked, ← p.locked]
    exact Nat.pos_of_ne_zero fun z => h.some (UInt64.toNat.inj z)
  have reserved := h.reserved
  have unlocked := h.unlocked
  have next := h.epoch
  dsimp only at reserved unlocked next
  rw [p.unpaid] at reserved
  rw [p.epoch] at next
  have value : paid.toNat = (t.readU64 (s.readU64 (arr + 8 * 1) + 88 + Pool.settledUnpaid)).toNat - C.unpaid.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  refine ⟨Move.settle L _ positive, ?_, ?_, ?_, fun k r m => ?_, f.listed, f.held⟩
  · show (t.readU64 _).toNat = 0
    rw [unlocked]; rfl
  · show (t.readU64 _).toNat = L.epoch + 1
    rw [next, f.epoch]
  · show (t.readU64 _).toNat = L.unpaid + paid.toNat
    rw [← f.unpaid, value]; omega
  · change put C.record _ _ k = some r at m
    show update L.record L.epoch (some (L.locked, paid.toNat)) r.epoch.toNat = _
    by_cases same : k = readPubkey s (s.readU64 (arr + 8 * 15) + 8)
    · rw [same, put_same] at m
      cases m
      show update L.record L.epoch (some (L.locked, paid.toNat)) C.epoch.toNat = some (C.locked.toNat, paid.toNat)
      rw [f.epoch, update_same, f.locked]
    · rw [put_other _ _ same] at m
      have old := f.record k r m
      refine (update_other _ _ fun e => ?_).trans old
      rw [e, v.unsettled _ (Nat.le_refl _)] at old
      cases old

/-- **A collection moves the ledger by a collection** of the lot that the account is, and the accounts follow it. -/
theorem collected_follows {pool : Pubkey} {C : Chain} {L : Ledger} {s t : SvmState} {arr program : UInt64}
    (c : CollectCall s t arr program) (p : PoolIn pool C s (s.readU64 (arr + 8 * 1)))
    (lot : LotIn C s (s.readU64 (arr + 8 * 2))) (record : RecordIn C s (s.readU64 (arr + 8 * 3))) (v : Inv L) (f : Follows C L) :
    ∃ M, Move L M ∧ Follows { withPool C t (s.readU64 (arr + 8 * 1)) with
      lot := put C.lot (readPubkey s (s.readU64 (arr + 8 * 2) + 8)) none } M := by
  have h := (collect_drawn c.input c.own c.room c.shield c.ids).2 () t c.ran
  have holds := h.drawn.bound.2.1.2.2.2.1
  have epochs := h.drawn.bound.2.2.2.2.2
  have amount := h.exact_
  have counted := h.counted
  have reserved := UInt64.le_iff_toNat_le.mp h.drawn.reserved
  have stayed := h.stayed
  dsimp only at holds epochs amount counted reserved stayed
  have member := f.listed _ _ lot holds
  obtain ⟨before, after, split⟩ := List.append_of_mem member
  dsimp only [lotIn] at split member
  generalize one : (⟨readPubkey s (s.readU64 (arr + 8 * 2) + 8), (s.readU64 (s.readU64 (arr + 8 * 2) + 88 + Lot.epoch)).toNat,
    (s.readU64 (s.readU64 (arr + 8 * 2) + 88 + Lot.start)).toNat,
    (s.readU64 (s.readU64 (arr + 8 * 2) + 88 + Lot.lock)).toNat⟩ : Entry) = e at split member
  have held : L.opened.Perm (e :: (before ++ after)) := split ▸ List.perm_middle
  have found := f.record _ _ record
  dsimp only [recordIn] at found
  rw [epochs] at found
  have at_ : L.record e.epoch = some ((s.readU64 (s.readU64 (arr + 8 * 3) + 88 + End.shares)).toNat,
      (s.readU64 (s.readU64 (arr + 8 * 3) + 88 + End.payment)).toNat) := by rw [← one]; exact found
  have due : LpModel.lotDue e.start e.lock (s.readU64 (s.readU64 (arr + 8 * 3) + 88 + End.shares)).toNat
      (s.readU64 (s.readU64 (arr + 8 * 3) + 88 + End.payment)).toNat =
      (lotPayment (s.readU64 (s.readU64 (arr + 8 * 2) + 88 + Lot.start)) (s.readU64 (s.readU64 (arr + 8 * 2) + 88 + Lot.lock))
        (s.readU64 (s.readU64 (arr + 8 * 3) + 88 + End.shares))
        (s.readU64 (s.readU64 (arr + 8 * 3) + 88 + End.payment))).toNat := by rw [← one]; exact amount.symm
  have words : (s.readU64 (s.readU64 (arr + 8 * 1) + 88 + Pool.settledUnpaid)).toNat = L.unpaid := by
    rw [p.unpaid]; exact f.unpaid
  refine ⟨_, Move.collect L e (before ++ after) _ _ held at_ (by rw [due, ← words]; exact reserved), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (t.readU64 _).toNat = L.locked
    rw [stayed.1, p.locked]; exact f.locked
  · show (t.readU64 _).toNat = L.epoch
    rw [stayed.2, p.epoch]; exact f.epoch
  · show (t.readU64 _).toNat = L.unpaid - _
    rw [due, ← words]; omega
  · exact f.record
  · intro k w m n
    change put C.lot _ none k = some w at m
    by_cases same : k = readPubkey s (s.readU64 (arr + 8 * 2) + 8)
    · rw [same, put_same] at m; cases m
    rw [put_other _ _ same] at m
    have old := f.listed k w m n
    rcases List.mem_cons.mp (held.mem_iff.mp old) with q | q
    · exact absurd (by rw [← one] at q; exact congrArg Entry.key q) same
    · exact q
  · intro x m
    change x ∈ before ++ after at m
    have other : e.key ≠ x.key := (List.pairwise_cons.mp ((held.pairwise_iff Ne.symm).mp v.keys)).1 x m
    obtain ⟨w, a, rest⟩ := f.held x (held.mem_iff.mpr (List.mem_cons_of_mem _ m))
    refine ⟨w, ?_, rest⟩
    change put C.lot _ none x.key = some w
    rw [put_other _ _ (by rw [← one] at other; exact Ne.symm other)]
    exact a

/-- **A redemption that locks moves the ledger by a lock**, with the counts read from what the execution left; one that locks
    nothing leaves the ledger, under `Frame`. -/
theorem redeemed_follows {pool : Pubkey} {C D : Chain} {L : Ledger} {s t : SvmState} {arr : UInt64}
    (p : PoolIn pool C s (s.readU64 (arr + 8 * 1)))
    (locks : (∃ len, LockedSome s t arr len) → LotIn C s (s.readU64 (arr + 8 * 20)) ∧
      D = { withPool C t (s.readU64 (arr + 8 * 1)) with
        lot := put C.lot (readPubkey s (s.readU64 (arr + 8 * 20) + 8)) (some (lotIn t (s.readU64 (arr + 8 * 20)))) })
    (rest : (∀ len, ¬ LockedSome s t arr len) → Frame C D) (f : Follows C L) : ∃ M, Move L M ∧ Follows D M := by
  by_cases any : ∃ len, LockedSome s t arr len
  case neg => exact ⟨L, .same _, follows_frame f (rest fun len h => any ⟨len, h⟩)⟩
  obtain ⟨len, h⟩ := any
  obtain ⟨lot, rfl⟩ := locks ⟨len, h⟩
  have positive : 0 < len.toNat := Nat.pos_of_ne_zero fun z => h.positive (UInt64.toNat.inj z)
  have free : ∀ e ∈ L.opened, e.key ≠ readPubkey s (s.readU64 (arr + 8 * 20) + 8) := fun e m same => by
    obtain ⟨w, a, n, -⟩ := f.held e m
    rw [same, lot] at a
    cases a
    exact n h.empty
  have total : (t.readU64 (s.readU64 (arr + 8 * 1) + 88 + Pool.lockedShares)).toNat = L.locked + len.toNat := by
    rw [h.made.counted, p.locked, f.locked]
  have new : lotIn t (s.readU64 (arr + 8 * 20)) = ⟨C.epoch, C.locked, len⟩ := by
    unfold lotIn
    rw [h.current, p.epoch, h.made.start, p.locked, h.made.lock_]
  refine ⟨_, Move.lock L _ _ positive free, total, ?_, ?_, f.record, fun k w m n => ?_, fun e m => ?_⟩
  · show (t.readU64 _).toNat = L.epoch
    rw [h.stays.epoch, p.epoch]; exact f.epoch
  · show (t.readU64 _).toNat = L.unpaid
    rw [h.stays.unpaid, p.unpaid]; exact f.unpaid
  · change put C.lot _ _ k = some w at m
    show _ ∈ _ :: L.opened
    by_cases same : k = readPubkey s (s.readU64 (arr + 8 * 20) + 8)
    · rw [same, put_same, new] at m
      cases m
      dsimp only
      rw [same, f.epoch, f.locked]
      exact List.mem_cons_self
    · rw [put_other _ _ same] at m
      exact List.mem_cons_of_mem _ (f.listed k w m n)
  · change e ∈ _ :: L.opened at m
    rcases List.mem_cons.mp m with rfl | m
    · refine ⟨⟨C.epoch, C.locked, len⟩, ?_, h.positive, f.epoch, f.locked, rfl⟩
      change put C.lot _ _ _ = some _
      rw [put_same, new]
    · obtain ⟨w, a, rest⟩ := f.held e m
      refine ⟨w, ?_, rest⟩
      change put C.lot _ _ e.key = some w
      rw [put_other _ _ (free e m)]
      exact a

theorem step_follows {pool : Pubkey} {C D : Chain} {L : Ledger} (h : Step pool C D) (v : Inv L) (f : Follows C L) :
    ∃ M, Move L M ∧ Follows D M := by
  cases h with
  | settled c p _ => exact ⟨_, settled_follows c p v f⟩
  | collected c p lot record => exact collected_follows c p lot record v f
  | redeemed _ p locks rest => exact redeemed_follows p locks rest f
  | other h => exact ⟨L, .same _, follows_frame f h⟩

/-- **The start of a pool.** The verifier's check of the pool record passed on the pool's account, and the pool has no record
    and no lot that holds shares yet (assumed: a pool that has just graduated has been given neither). -/
def Started (pool : Pubkey) (C : Chain) : Prop :=
  (∃ (arr a data values : UInt64) (s t : SvmState),
      PerpUpG0003.Verifier.checkPoolValues arr (a + 88) data values s = .ok () t ∧ PoolIn pool C s a) ∧
    (∀ k, C.record k = none) ∧ ∀ k w, C.lot k = some w → w.lock = 0

theorem started_follows {pool : Pubkey} {C : Chain} (h : Started pool C) : Follows C Ledger.empty := by
  obtain ⟨⟨arr, a, data, values, s, t, ran, p⟩, records, lots⟩ := h
  have z := LpStart.checked_words ran
  have locked : C.locked = 0 := p.locked.symm.trans z.1
  have epoch : C.epoch = 0 := p.epoch.symm.trans z.2.1
  have unpaid : C.unpaid = 0 := p.unpaid.symm.trans z.2.2
  refine ⟨by rw [locked]; rfl, by rw [epoch]; rfl, by rw [unpaid]; rfl, fun k r m => ?_, fun k w m n => absurd (lots k w m) n,
    fun e m => (nomatch m)⟩
  rw [records k] at m; cases m

/-- Any number of steps of one pool, in any order; each starts where the one before ended. -/
inductive Reached (pool : Pubkey) : Chain → Chain → Prop where
  | refl (C : Chain) : Reached pool C C
  | step {a b c : Chain} : Reached pool a b → Step pool b c → Reached pool a c

/-- **After any history of a pool** the ledger has followed it and the invariant holds. With them `lots_apart`,
    `epoch_covered`, `collected_le`, `unpaid_is` and `holders_covered` speak of the pool's accounts (`Follows`). -/
theorem reached_follows {pool : Pubkey} {start C : Chain} (s : Started pool start) (h : Reached pool start C) :
    ∃ L, Reach Ledger.empty L ∧ Inv L ∧ Follows C L := by
  induction h with
  | refl => exact ⟨_, .refl _, inv_empty, started_follows s⟩
  | step _ one ih =>
    obtain ⟨L, r, v, f⟩ := ih
    obtain ⟨M, m, f'⟩ := step_follows one v f
    exact ⟨M, r.step m, inv_move v m, f'⟩

/-- **Every record that the pool holds was written by a settlement** of the epoch it names, in this history: the ledger,
    which moves only with the history's steps, has a settlement from that epoch with exactly the record's `T` locked, which
    set aside its `Q`. -/
theorem accepted_written {pool : Pubkey} {start C : Chain} {k : Pubkey} {r : RecordWords} (s : Started pool start)
    (h : Reached pool start C) (at_ : C.record k = some r) :
    ∃ before after, Reach Ledger.empty before ∧ before.epoch = r.epoch.toNat ∧ before.locked = r.shares.toNat ∧
      Reach (before.settle r.payment.toNat) after ∧ Follows C after := by
  obtain ⟨L, reach, -, f⟩ := reached_follows s h
  obtain ⟨before, a, e, t, -, rest⟩ := record_written reach (f.record k r at_)
  exact ⟨before, L, a, e, t, rest, f⟩

/-- **A record never changes**, whatever steps follow. -/
theorem record_unchanged {pool : Pubkey} {C D : Chain} {k : Pubkey} {r : RecordWords} (h : Reached pool C D)
    (at_ : C.record k = some r) : D.record k = some r := by
  induction h with
  | refl => exact at_
  | step _ one ih =>
    cases one with
    | @settled s t arr data program c p taken =>
      change put _ _ _ k = some r
      by_cases same : k = readPubkey s (s.readU64 (arr + 8 * 15) + 8)
      · have run := settle_locked c.input c.room c.near c.dataKept c.programKept c.shield c.keys c.ids c.system
        obtain ⟨q, w⟩ := run.2 () t c.ran
        have full := taken (by rw [← same, ih]; exact fun e => nomatch e)
        exact absurd w.fresh full
      · rw [put_other _ _ same]; exact ih
    | collected => exact ih
    | redeemed c p locks rest =>
      rename_i s t arr program count
      by_cases any : ∃ len, LockedSome s t arr len
      · rw [(locks any).2]; exact ih
      · rw [(rest fun len w => any ⟨len, w⟩).record]; exact ih
    | other h => rw [h.record]; exact ih

end PerpUpG0003.LpReach
