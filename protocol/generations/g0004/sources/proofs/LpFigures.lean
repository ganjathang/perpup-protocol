/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The figures of the pool that a payment or a deposit is computed from, as words of the accounts of the instruction, and
  what a fee settlement in the middle of an instruction leaves of them. The pool block begins at account 1 of the
  instruction, which is given `n` accounts.
-/
import PerpUpG0004.LpStages

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpFigures

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls
open PerpUpG0004.LpFeesSettled PerpUpG0004.LpCreated PerpUpG0004.LpPoolBlock PerpUpG0004.LpStages
open PerpUpG0004.LpAccounts (role held write_same)
open PerpUpG0004.CallRules (KeyApart address_same)
open PerpUpG0004.CallFrame (Housed Lengths housed_slots Same Spaced Slots)

/-- The figures as the accounts stand in the state `m`: all shares, and of the pool's portfolio the locked margin and the
    initial margin. -/
def supplyOf (m : SvmState) (a : UInt64 → UInt64) : UInt64 := m.readU64 (a 2 + 88 + mintSupply)
def marginOf (m : SvmState) (a : UInt64 → UInt64) : UInt64 := m.readU64 (a 4 + 88 + Pfl.lockedMm)
def initialOf (m : SvmState) (a : UInt64 → UInt64) : UInt64 := m.readU64 (a 4 + 88 + Pfl.im)

/-- The program reads `x` by `f` for the pool block `block` in a state with the account memory of `m` and the 13 account
    pointers that the block has in `s`. -/
def Reading (f : UInt64 → SolanaM UInt64) (s m : SvmState) (block x : UInt64) : Prop :=
  ∃ r, (∀ y : UInt64, ACC_MEM_LO.toNat ≤ y.toNat → r.mem y = m.mem y) ∧ (∀ i : UInt64, i.toNat < 12 → acct r block i = acct s block i) ∧
    f block r = .ok x r

/-- The pending profit of the pool, and the reserve that must stay in it. -/
abbrev Pending := Reading pendingProfit
abbrev Reserved := Reading poolReserve

/-- The reading of the values, which returns their place. -/
def valuing (block : UInt64) : SolanaM UInt64 := do
  let v ← stackAlloc PoolVal.block
  readValues block v
  return v

/-- What the fee settlement booked: the status of the market, its reward, the pool's part of it and the market's buffer. -/
structure FeePlan where
  later : UInt64
  reward : UInt64
  lp : UInt64
  buffer : UInt64

/-- `s` with the words of the pool that the fee settlement books; a market that is gone has none. -/
def afterFees (s : SvmState) (pool : UInt64) (g : FeePlan) : SvmState := if g.later = marketGone then s else booked s pool g.reward

/-- The figures of the model's state `x` are those that the program reads in `m`, with the pending profit `profit`, the
    reserve `reserve` and the loss `drop` from the mark to the look that the profit does not cover. -/
structure Figures (x : LpModel.State) (m : SvmState) (a : UInt64 → UInt64) (profit reserve drop : UInt64) : Prop where
  supply : x.supply = (supplyOf m a).toNat
  free : x.free = (capitalOf m (a 4)).toNat
  margin : x.margin = (marginOf m a).toNat
  initial : x.initial = (initialOf m a).toNat
  profit_ : x.profit = profit.toNat
  reserve_ : x.reserve = reserve.toNat
  drop_ : x.drop = drop.toNat

def Roles (n : Nat) (s : SvmState) (arr y : UInt64) : Prop := ∃ i : UInt64, i.toNat < n ∧ y = role s arr i
def Among (s : SvmState) (arr : UInt64) (js : List UInt64) (y : UInt64) : Prop := ∃ j ∈ js, y = role s arr j

section
variable {n : Nat} {room : UInt64 → Nat} {s : SvmState} {arr : UInt64}

/-- The words of the pool that `booked` leaves. -/
def Calm (q : UInt64) : Prop := q.toNat ≤ 4096 ∧ (q.toNat + 8 ≤ 496 ∨ 504 ≤ q.toNat) ∧ (q.toNat + 8 ≤ 536 ∨ 544 ≤ q.toNat) ∧ (q.toNat + 8 ≤ 624 ∨ 632 ≤ q.toNat)

theorem afterFees_word (s : SvmState) {pool q : UInt64} (g : FeePlan) (a : Account pool) (c : Calm q) :
    (afterFees s pool g).readU64 (pool + 88 + q) = s.readU64 (pool + 88 + q) := by
  unfold afterFees
  split
  · rfl
  · exact (booked_words s a).2.2.2 q c.1 c.2.1 c.2.2.1 c.2.2.2

theorem afterFees_far (s : SvmState) {pool y : UInt64} (g : FeePlan) (a : Account pool) (d : y.toNat < pool.toNat + 88 ∨ pool.toNat + 10328 ≤ y.toNat) :
    (afterFees s pool g).mem y = s.mem y := by
  unfold afterFees
  split
  · rfl
  · exact booked_far s a d

/-- The accounts of the pool block are accounts of the instruction. -/
theorem next_small {j : UInt64} (l : j.toNat < 12) : (j + 1).toNat < 13 ∧ (j + 1).toNat = j.toNat + 1 := by
  have e : (j + 1).toNat = j.toNat + 1 := plus (by simp; omega)
  omega

theorem in_block (big : 12 < n) {j : UInt64} (l : j.toNat < 12) : (j + 1).toNat < n := by have := (next_small l).1; omega

/-- The fee settlement from `r` to `m`, behind a stage that left the pool. -/
theorem keeps_fees {r m : SvmState} {W : UInt64 → Prop} {g : FeePlan} (big : 12 < n) (i : Input s arr n) (lay : Spaced room s arr n)
    (h : Keeps room (Roles n s arr) W s s r) (same : ∀ j : UInt64, j.toNat < 12 → acct r (arr + 8) j = role s arr (j + 1)) (pool : Same (role s arr 1) s r)
    (kp : KeyApart s arr 1 [3, 4, 7, 9]) (km : KeyApart s arr 3 [4, 7, 9]) (kf : KeyApart s arr 4 [3, 7, 9])
    (sub : ∀ j ∈ [(3 : UInt64), 4, 7, 9], W (role s arr j)) (f : Fees (arr + 8) r m g.later g.reward g.lp g.buffer) :
    Keeps room (Roles n s arr) W s (afterFees s (role s arr 1) g) m := by
  unfold afterFees
  rcases f with ⟨gone, rfl⟩ | ⟨here, -, setting, c, k⟩
  · rw [ite_eq_left gone]; exact h
  rw [ite_eq_right here]
  have p1 : Account (role s arr 1) := i.acc 1 (Nat.lt_of_le_of_lt (by decide) big)
  have nm (j : UInt64) (l : j.toNat < 12) : readPubkey r (acct r (arr + 8) j + 8) = readPubkey s (role s arr (j + 1) + 8) := by
    rw [same j l]; exact h.names _ ⟨j + 1, (in_block big l), rfl⟩
  have mine (j : UInt64) (mj : j ∈ used) : Roles n s arr (acct r (arr + 8) j) :=
      ⟨j + 1, (in_block big (used_small j mj)), same j (used_small j mj)⟩
  obtain ⟨there, still, -⟩ := c.steady (Roles n s arr) mine room h.housed
  have b := k room (fun j mj => h.housed.sized _ (mine j mj)) ⟨fun j mj k' mk => by
      have l1 := used_small j mj; have l2 := used_small k' mk
      rw [same j l1, same k' l2]; exact lay _ _ (in_block big l1) (in_block big l2), ?_, ?_, ?_⟩
  · have eq0 : acct r (arr + 8) Blk.pool = role s arr 1 := same _ (by decide)
    have words : booked r (acct r (arr + 8) Blk.pool) g.reward = booked r (role s arr 1) g.reward := by rw [eq0]
    have same' (x : UInt64) (e : Same x s r) : Same x (booked s (role s arr 1) g.reward) (booked r (role s arr 1) g.reward) := by
      intro y my
      unfold booked
      simp only [pool.word p1 (o := Pool.feeCarry) (by decide), pool.word p1 (o := Pool.treasuryHeld) (by decide), pool.word p1 (o := Pool.treasuryAccrued) (by decide)]
      exact write_same (write_same (write_same (e y my)))
    have usedRole {y : UInt64} (my : y ∈ used.map (acct r (arr + 8))) : ∃ j ∈ used, y = role s arr (j + 1) := by
      obtain ⟨j, mj, rfl⟩ := List.mem_map.mp my
      exact ⟨j, mj, same j (used_small j mj)⟩
    refine ⟨setting.trans h.setting, fun y my => ?_, fun x ax bx keys => ?_, there⟩
    · exact (address_same (h.housed.accounts y my) (still y my (h.housed.accounts y my))).trans (h.names y my)
    · have z := b.spares x ax (fun j mj => by rw [same j (used_small j mj)]; exact bx _ ⟨j + 1, (in_block big (used_small j mj)), rfl⟩) fun m' j mj => by
        obtain ⟨j', mj', e⟩ := usedRole m'
        have kx : Roles n s arr x := ⟨j' + 1, (in_block big (used_small j' mj')), e⟩
        have q : j + 1 ∈ [(3 : UInt64), 4, 7, 9] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mj
          rcases mj with rfl | rfl | rfl | rfl <;> decide
        rw [nm j (used_small j (four_used j mj)), h.names x kx]
        exact keys kx _ (sub _ q)
      rw [words] at z
      exact (same' x (h.spares x ax bx keys)).trans z
  all_goals
    intro j mj
    show readPubkey r (acct r (arr + 8) _ + 8) ≠ readPubkey r (acct r (arr + 8) j + 8)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mj
  · rcases mj with rfl | rfl | rfl | rfl <;> rw [nm _ (by decide), nm _ (by decide)] <;> exact kp _ (by decide)
  · rcases mj with rfl | rfl | rfl <;> rw [nm _ (by decide), nm _ (by decide)] <;> exact km _ (by decide)
  · rcases mj with rfl | rfl | rfl <;> rw [nm _ (by decide), nm _ (by decide)] <;> exact kf _ (by decide)

theorem Among.of {js ks : List UInt64} (h : ∀ j ∈ js, j ∈ ks) : ∀ j ∈ js, Among s arr ks (role s arr j) := fun j m => ⟨j, h j m, rfl⟩

theorem Among.widen {js ks : List UInt64} (h : ∀ j ∈ js, j ∈ ks) : ∀ y, Among s arr js y → Among s arr ks y := by
  rintro _ ⟨j, m, rfl⟩; exact ⟨j, h j m, rfl⟩

/-- An account of the instruction whose key is none of the listed ones, through a stage that writes only the listed ones. -/
theorem keeps_named {b v : SvmState} {js : List UInt64} (h : Keeps room (Roles n s arr) (Among s arr js) s b v) (i : Input s arr n) (lay : Spaced room s arr n)
    {j : UInt64} (l : j.toNat < n) (k : KeyApart s arr j js) : Same (role s arr j) b v :=
  h.spares _ (i.acc j l) (by rintro _ ⟨k', l', rfl⟩; exact lay k' j l' l) fun _ y my => by
    obtain ⟨k', mk, rfl⟩ := my; exact k k' mk

/-- An account that the instruction does not name. -/
theorem keeps_outside {b v : SvmState} {W : UInt64 → Prop} (h : Keeps room (Roles n s arr) W s b v) {x : UInt64} (a : Account x)
    (k : ∀ i : UInt64, i.toNat < n → Beside room (role s arr i) x ∧ x ≠ role s arr i) : Same x b v :=
  h.spares x a (by rintro _ ⟨k', l', rfl⟩; exact (k k' l').1) fun m => by
    obtain ⟨k', l', e⟩ := m; exact absurd e (k k' l').2

end

end PerpUpG0004.LpFigures
