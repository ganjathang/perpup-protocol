/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The locked lots of one epoch together: the ranges that redemptions write tile the pool's count of locked shares, so
  collecting lots cannot take more than the settlement set aside, and the pool's unpaid counter covers every lot that
  has not been collected. The steps are the program's functions; that nothing else writes the counters between them is a
  hypothesis of the chains below.
-/
import PerpUpG0003.LpRunning
import PerpUpG0003.LpDrawn
import PerpUpG0003.LpModel

namespace PerpUpG0003.LpCohort

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0003.LpHandlers
  PerpUpG0003.LpExits PerpUpG0003.LpLots PerpUpG0003.LpReturn PerpUpG0003.LpRunning PerpUpG0003.LpDrawn PerpUpG0003.Wrapper

/-- **One lock, completely, as far as the pool's counters go.** A successful `lockShares` writes the lot's start as the
    count of locked shares that the pool held, and the lot's share count as `lock`; the pool's count rises by exactly
    `lock`, without wrap; the lock epoch is what it was. -/
theorem lock_step {arr way lock token pool owner request lot : UInt64} {u : Unit} {s t : SvmState}
    (h : lockShares arr way lock s = .ok u t) (p : Party s way token pool owner request lot)
    (hp : pool = s.readU64 (arr + 8 * 1)) (away : LpFees.Apart lot pool) :
    LockedLot t lot pool (s.readU64 (pool + 88 + Pool.lockedShares)) lock ∧
      t.readU64 (pool + 88 + Pool.lockEpoch) = s.readU64 (pool + 88 + Pool.lockEpoch) := by
  refine ⟨lock_written h p hp away, ?_⟩
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := p.low; have h2 := p.high
  have ap := p.accounts.1; have al := p.accounts.2.2.2
  have x : extent = 10328 := rfl
  unfold LpFees.Apart at away
  unfold lockShares at h
  obtain ⟨d, v1, a1, h1'⟩ := bind_ok.mp h
  obtain ⟨e1, x1⟩ := load64_ok.mp a1
  rw [x1, e1, p.words.2.2.2.2] at h1'
  obtain ⟨field, v2, a2, h2'⟩ := bind_ok.mp h1'
  have f : v2 = s ∧ field = pool + 88 := by
    obtain ⟨d1, d2, a3, a4⟩ := bind_ok.mp a2
    obtain ⟨b1, b2⟩ := acc_ok.mp a3
    obtain ⟨b3, b4⟩ := pure_ok.mp a4
    exact ⟨b4.trans b2, by rw [b3, b1, hp]; rfl⟩
  rw [f.1, f.2] at h2'
  obtain ⟨epoch, v9, a9, h8'⟩ := bind_ok.mp h2'
  obtain ⟨-, x9⟩ := load64_ok.mp a9
  rw [x9] at h8'
  obtain ⟨_, t0, w0, h9'⟩ := bind_ok.mp h8'
  have q0 : t0 = s.writeU64 (lot + 88 + Lot.epoch) epoch := store64_ok.mp w0
  obtain ⟨start, v3, a5, h3'⟩ := bind_ok.mp h9'
  obtain ⟨-, x3⟩ := load64_ok.mp a5
  rw [x3] at h3'
  obtain ⟨_, t1, w1, h4'⟩ := bind_ok.mp h3'
  have q1 : t1 = t0.writeU64 (lot + 88 + Lot.start) start := store64_ok.mp w1
  obtain ⟨_, t2, w2, h5'⟩ := bind_ok.mp h4'
  have q2 : t2 = t1.writeU64 (lot + 88 + Lot.lock) lock := store64_ok.mp w2
  obtain ⟨_, t3, r, h6'⟩ := bind_ok.mp h5'
  have q3 : t3 = t2.writeU64 (pool + 88 + Pool.lockedShares) (t2.readU64 (pool + 88 + Pool.lockedShares) + lock) := raise_ok r
  obtain ⟨last, v4, a6, h7'⟩ := bind_ok.mp h6'
  obtain ⟨-, x4⟩ := acc_ok.mp a6
  rw [x4] at h7'
  have q4 : t = t3.writeU64 (way + Way.lot) last := store64_ok.mp h7'
  have es : (lot + 88 + Lot.start).toNat = lot.toNat + 88 + 88 := data_word al (by decide)
  have el : (lot + 88 + Lot.lock).toNat = lot.toNat + 88 + 96 := data_word al (by decide)
  have ep : (pool + 88 + Pool.lockedShares).toNat = pool.toNat + 88 + 504 := data_word ap (by decide)
  have ee : (pool + 88 + Pool.lockEpoch).toNat = pool.toNat + 88 + 512 := data_word ap (by decide)
  have e32 : (way + Way.lot).toNat = way.toNat + 32 := plus (by change way.toNat + 32 < 2 ^ 64; omega)
  have lb := al.1; have pb := ap.1; have lb' := al.2; have pb' := ap.2
  have eo : (lot + 88 + Lot.epoch).toNat = lot.toNat + 88 + 16 := data_word al (by decide)
  have w0' := wrote64 s (p := lot + 88 + Lot.epoch) (v := epoch) (by omega)
  have w1' := wrote64 t0 (p := lot + 88 + Lot.start) (v := start) (by omega)
  have w2' := wrote64 t1 (p := lot + 88 + Lot.lock) (v := lock) (by omega)
  have w3 := wrote64 t2 (p := pool + 88 + Pool.lockedShares) (v := t2.readU64 (pool + 88 + Pool.lockedShares) + lock) (by omega)
  have w4 := wrote64 t3 (p := way + Way.lot) (v := last) (by omega)
  rw [← q0] at w0'
  rw [← q1] at w1'
  rw [← q2] at w2'
  rw [← q3] at w3
  rw [← q4] at w4
  exact (w4.r64 (by omega) (by omega)).trans ((w3.r64 (by omega) (by omega)).trans
    ((w2'.r64 (by omega) (by omega)).trans ((w1'.r64 (by omega) (by omega)).trans (w0'.r64 (by omega) (by omega)))))

/-- **A lot that holds shares is never taken for a reservation**, so no later redemption or cancellation writes it or
    closes it that way. -/
theorem reserved_empty {lot pool r program : UInt64} {u : Unit} {s t : SvmState} (h : reservedLot lot pool r program s = .ok u t) :
    s.readU64 (lot + 88 + Lot.lock) = 0 := by
  steps [reservedLot, lotSeeds, key_ok] at h
  obtain ⟨-, -, held, -⟩ := h
  simp only [Bool.and_eq_true] at held
  exact eq_of_beq held.2

/-- The locks of one epoch of the pool at `pool`, newest first: the pool starts with no locked share, and each lock starts
    at the count that the one before left (`lock_step` gives `LockedLot`). That the count does not change between two locks,
    `v` and `s` below, is the hypothesis: the other instructions leave it, which is read in the source. -/
inductive Counted (pool : UInt64) : SvmState → List LpModel.Lot → Prop where
  | opened {s : SvmState} : s.readU64 (pool + 88 + Pool.lockedShares) = 0 → Counted pool s []
  | locked {s v t : SvmState} {l : List LpModel.Lot} {lot lock : UInt64} : Counted pool s l →
      v.readU64 (pool + 88 + Pool.lockedShares) = s.readU64 (pool + 88 + Pool.lockedShares) →
      LockedLot t lot pool (v.readU64 (pool + 88 + Pool.lockedShares)) lock → lock ≠ 0 →
      Counted pool t (⟨0, (v.readU64 (pool + 88 + Pool.lockedShares)).toNat, lock.toNat⟩ :: l)

/-- **The ranges tile the count.** After any chain of locks the written ranges are adjacent, none is empty, and they make up
    exactly the pool's count of locked shares, which the settlement records as `T` (`settle_locked`). -/
theorem counted_tiles {pool : UInt64} {s : SvmState} {l : List LpModel.Lot} (h : Counted pool s l) :
    LpModel.Tiles l (s.readU64 (pool + 88 + Pool.lockedShares)).toNat := by
  induction h with
  | opened z => rw [z]; rfl
  | @locked s v t l lot lock _ same written_ nonzero ih =>
    refine ⟨?_, written_.counted.symm, by rw [same]; exact ih⟩
    exact Nat.pos_of_ne_zero fun z => nonzero (UInt64.toNat.inj z)

/-- Every range of a tiling holds a share and ends inside the total. -/
theorem tile_inside {l : List LpModel.Lot} : ∀ {n : Nat}, LpModel.Tiles l n → ∀ x ∈ l, 0 < x.lock ∧ x.start + x.lock ≤ n := by
  induction l with
  | nil => intro n _ x m; cases m
  | cons a rest ih =>
    intro n t x m
    obtain ⟨pos, e, tail⟩ := t
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨pos, Nat.le_of_eq e⟩
    · have z := ih tail x m
      exact ⟨z.1, by omega⟩

/-- `part` takes each range of `all` at most once, in any order. -/
def Among (part all : List LpModel.Lot) : Prop := ∃ q, part.Perm q ∧ q.Sublist all

theorem sum_sublist {q l : List Nat} (h : q.Sublist l) : q.sum ≤ l.sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => simp only [List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.sum_cons]; omega

theorem sum_perm {q l : List Nat} (h : q.Perm l) : q.sum = l.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.sum_cons, ih]
  | swap a b l => simp only [List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

/-- **The payments of different lots of one epoch add up to at most what was set aside.** `quote` is the payment that the
    record holds and `total` its locked shares; `part` names each counted range at most once, in any order. -/
theorem cohort_bound {l part : List LpModel.Lot} {total quote : Nat} (t : LpModel.Tiles l total) (a : Among part l) :
    (part.map (fun x => LpModel.lotDue x.start x.lock total quote)).sum ≤ quote := by
  obtain ⟨q, p, sub⟩ := a
  rw [sum_perm (p.map _)]
  refine Nat.le_trans (sum_sublist (sub.map _)) ?_
  rw [LpModel.lots_sum (quote := quote) (total := total) t]
  rcases Nat.eq_zero_or_pos total with z | pos
  · subst z; simp
  · rw [Nat.mul_div_cancel _ pos]; exact Nat.le_refl _

/-- **The same for the words the program orders.** `lots` holds the start and share count stored in each collected lot; the
    amounts are `lotPayment`, which `collect_drawn` shows to be what `collectLocked` orders. With `T` and `Q` the words of
    the record, the ordered amounts add up, in whole numbers, to at most `Q`. -/
theorem cohort_orders {l : List LpModel.Lot} {lots : List (UInt64 × UInt64)} {total quote : UInt64} (t : LpModel.Tiles l total.toNat)
    (a : Among (lots.map fun x => ⟨0, x.1.toNat, x.2.toNat⟩) l) :
    (lots.map fun x => (lotPayment x.1 x.2 total quote).toNat).sum ≤ quote.toNat := by
  have bound := cohort_bound (quote := quote.toNat) t a
  have each : ∀ x ∈ lots, (lotPayment x.1 x.2 total quote).toNat = LpModel.lotDue x.1.toNat x.2.toNat total.toNat quote.toNat := by
    intro x m
    obtain ⟨q, p, sub⟩ := a
    have inl : (⟨0, x.1.toNat, x.2.toNat⟩ : LpModel.Lot) ∈ l :=
      sub.subset (p.subset (List.mem_map.mpr ⟨x, m, rfl⟩))
    obtain ⟨pos, within⟩ := tile_inside t _ inl
    change x.1.toNat + x.2.toNat ≤ total.toNat at within
    change 0 < x.2.toNat at pos
    have tt := total.toNat_lt
    have fits : x.2 ≤ total := UInt64.le_iff_toNat_le.mpr (by omega)
    refine LpModel.lot_exact _ _ _ _ ?_ (by omega)
    simp only [lotInside, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fits, UInt64.le_iff_toNat_le.mpr ?_⟩
    rw [UInt64.toNat_sub_of_le _ _ fits]
    omega
  rw [List.map_congr_left each]
  rw [List.map_map] at bound
  exact bound

/-- A run of successful collections from the pool at `pool`, with the amounts they ordered. Between two of them the unpaid
    counter does not change (the hypothesis; the other instructions that write it are read in the source). -/
inductive Collections (program pool : UInt64) : SvmState → SvmState → List UInt64 → Prop where
  | done {s t : SvmState} : t.readU64 (pool + 88 + Pool.settledUnpaid) = s.readU64 (pool + 88 + Pool.settledUnpaid) →
      Collections program pool s t []
  | collect {s t v z : SvmState} {a : UInt64 → UInt64} {due : UInt64} {rest : List UInt64} : LpDrawn.Collected s t program a due →
      a 1 = pool → v.readU64 (pool + 88 + Pool.settledUnpaid) = t.readU64 (pool + 88 + Pool.settledUnpaid) →
      Collections program pool v z rest → Collections program pool s z (due :: rest)

/-- **The unpaid counter falls by exactly the sum of the amounts ordered**, and never below zero. -/
theorem unpaid_total {program pool : UInt64} {s t : SvmState} {dues : List UInt64} (h : Collections program pool s t dues) :
    (t.readU64 (pool + 88 + Pool.settledUnpaid)).toNat + (dues.map UInt64.toNat).sum =
      (s.readU64 (pool + 88 + Pool.settledUnpaid)).toNat := by
  induction h with
  | done same => rw [same]; rfl
  | collect first at_ between _ ih =>
    have z := first.counted
    rw [at_] at z
    rw [between] at ih
    simp only [List.map_cons, List.sum_cons]
    omega

end PerpUpG0003.LpCohort
