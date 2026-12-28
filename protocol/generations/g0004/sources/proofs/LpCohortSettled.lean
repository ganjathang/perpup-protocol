/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The settlement of the locked shares of an epoch, `Wrapper.settleLocked`, from its first check to its last write: the
  orders in their sequence, what an accepted run has checked, the words of the pool and of the epoch's record afterwards,
  the release escrow, and what stays as it was. Nothing is assumed about what Core or the System
  program write. Where a statement says what stays, its premises are about the entry: the lengths that the state records
  (`Lengths`), and the layout and the keys of the accounts (`Layout`).
-/
import PerpUpG0004.LpCohortStages

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpCohortSettled

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls
open PerpUpG0004.LpFeesSettled PerpUpG0004.LpCreated PerpUpG0004.LpCohortCalls PerpUpG0004.LpCohortStages
open PerpUpG0004.LpCollected (role held unpaid Covered write_same)
open PerpUpG0004.CallRules (KeyApart address_same)
open PerpUpG0004.CallFrame (Housed Lengths housed_slots Same Spaced Slots Plain Harmless)

/-! ### The orders -/

/-- What the orders of one run are made of: the `status` and the `place` that choose the first order, which no statement below ties to
    the accounts, the status and the amounts of the fee settlement, the lamports of the record's address and the ones it shall have, the cohort's
    payment, whether the pool holds a position, and the program id. `values` is the state whose values the payment is
    computed from; `Traced`, `Cohort` and `Settled` say what ties it to the entry and the exit. -/
structure Plan where
  status : UInt64
  place : UInt64
  later : UInt64
  reward : UInt64
  lp : UInt64
  buffer : UInt64
  lamports : UInt64
  fund : UInt64
  pay : UInt64
  positioned : UInt64
  owner : Pubkey
  values : SvmState

/-- The orders of a settlement: the claim or the refresh, the fee settlement, the account for the record, and the payment
    into account 14. `a i` is the account at position `i` of the instruction; `P i` is the account at position `i` of the
    pool block, which begins at account 1. A payment of zero is no order. -/
def cohort (P a : UInt64 → UInt64) (g : Plan) : List Calls :=
  (opening P g.status g.place ++ fees P g.later g.reward g.lp g.buffer) ++
    (creation (a 16) (a 0) (a 15) g.lamports g.fund epochEndSize g.owner ++ if g.pay = 0 then [] else [Placed (withdrawals P g.positioned (a 14) g.pay)])

/-! ### What an accepted run has checked and done -/

/-- The figures of the payment as the accounts stand in the state `m`: locked shares, all shares, equity, and what is free. -/
def lockedOf (m : SvmState) (a : UInt64 → UInt64) : UInt64 := m.readU64 (a 1 + 88 + Pool.lockedShares)
def supplyOf (m : SvmState) (a : UInt64 → UInt64) : UInt64 := m.readU64 (a 2 + 88 + mintSupply)
def marginOf (m : SvmState) (a : UInt64 → UInt64) : UInt64 := m.readU64 (a 4 + 88 + Pfl.lockedMm)
def initialOf (m : SvmState) (a : UInt64 → UInt64) : UInt64 := m.readU64 (a 4 + 88 + Pfl.im)
def epochOf (m : SvmState) (a : UInt64 → UInt64) : UInt64 := m.readU64 (a 1 + 88 + Pool.lockEpoch)

/-- The program reads the pending profit `profit` for the pool block `block` in a state with the account memory of `m` and the
    13 account pointers that the block has in `s`. -/
def Pending (s m : SvmState) (block profit : UInt64) : Prop :=
  ∃ r, (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → r.mem x = m.mem x) ∧ (∀ i : UInt64, i.toNat < 13 → acct r block i = acct s block i) ∧
    pendingProfit block r = .ok profit r

/-- `Wrapper.settleLocked` up to the reading of the values: the checks, the claim or the refresh, and the fee settlement. It
    returns the place of the pool's data and the bump of the record's address. -/
def started (arr program : UInt64) : SolanaM (UInt64 × UInt8) := do
  let p ← checkSettleAccounts arr program
  let bump ← checkEpochEnd arr p program
  SolanaM.require ((← loadU64 p Pool.lockedShares) != 0) errNothingLocked
  prepareSettlement (arr + 8) p
  return (p, bump)

/-- The reading of the values, which returns their place. -/
def valuing (block : UInt64) : SolanaM UInt64 := do
  let v ← stackAlloc PoolVal.block
  readValues block v
  return v

/-- What follows the two in the program. -/
theorem settle_split (arr data program : UInt64) : settleLocked arr data program = (do
    let x ← started arr program
    let v ← valuing (arr + 8)
    let pay ← cohortPayment v
    raise (x.1 + Pool.settledUnpaid) pay
    let epoch ← loadU64 x.1 Pool.lockEpoch
    SolanaM.require (epoch != 0xffffffffffffffff) errOverflow
    let fund ← loadU64 data 1
    requireFunded (← acc arr 15) fund
    writeEpochEnd arr program x.2 fund pay
    withdraw (arr + 8) v (← acc arr 14) pay
    storeU64 x.1 Pool.lockedShares 0
    storeU64 x.1 Pool.lockEpoch (epoch + 1)) := by
  unfold settleLocked started valuing
  simp only [bind_assoc, pure_bind]

/-- The run from `s` and the plan `g` belong together: the successful steps up to the reading of the values lead from `s` to
    `g.values`, the values are read there and lie at `v` in `z`, and the payment is what `cohortPayment` returns for them. -/
structure Traced (s : SvmState) (arr program : UInt64) (g : Plan) (v : UInt64) (z : SvmState) : Prop where
  reached : ∃ x, started arr program s = .ok x g.values
  read : valuing (arr + 8) g.values = .ok v z
  pending : Pending s g.values (arr + 8) (z.readU64 (v + PoolVal.profit))
  pay : ∃ u, cohortPayment v z = .ok g.pay u
  /-- The locked shares' part of the pending profit rounds to zero. -/
  rounds : shareOf (lockedOf g.values (role s arr)) (z.readU64 (v + PoolVal.profit)) (supplyOf g.values (role s arr) + lockedOf g.values (role s arr)) = 0

/-- The entry fixes the state that the values are read in, the values and the payment. -/
theorem Traced.unique {s z z' : SvmState} {arr program v v' : UInt64} {g g' : Plan} (a : Traced s arr program g v z)
    (b : Traced s arr program g' v' z') : g.values = g'.values ∧ v = v' ∧ z = z' ∧ g.pay = g'.pay := by
  obtain ⟨x, e⟩ := a.reached; obtain ⟨x', e'⟩ := b.reached
  rw [e] at e'
  have m : g.values = g'.values := by injection e'
  have q := a.read
  rw [m, b.read] at q
  simp only [SvmStep.ok.injEq] at q
  obtain ⟨rfl, rfl⟩ := q
  obtain ⟨u, p⟩ := a.pay; obtain ⟨u', p'⟩ := b.pay
  rw [p] at p'
  exact ⟨m, rfl, rfl, by injection p'⟩

/-- What an accepted run has checked, whatever the called programs did. -/
structure Cohort (s : SvmState) (arr program : UInt64) (g : Plan) : Prop where
  settler : Settler s program (role s arr)
  /-- Unless the market was gone, the fee settlement began in a state `r`, behind the claim or the refresh, with the reward
      that the market recorded there, and has checked what LpFeesSettled.lean says. -/
  fees : g.later = marketGone ∨ ∃ r, g.reward = r.readU64 (acct r (arr + 8) Blk.market + 88 + Mkt.rewardAccrued) ∧ Checked r g.values (acct r (arr + 8)) g.later g.reward g.lp g.buffer
  /-- Before, the address of the record held no data and belonged to the System program. -/
  absent_ : s.readU64 (role s arr 15 + 80) = 0 ∧ readPubkey s (role s arr 15 + 40) = ⟨0, 0, 0, 0⟩
  some_ : lockedOf s (role s arr) ≠ 0
  equityFits : (capitalOf g.values (role s arr 4)).toNat + (marginOf g.values (role s arr)).toNat < 2 ^ 64
  totalFits : (supplyOf g.values (role s arr)).toNat + (lockedOf g.values (role s arr)).toNat < 2 ^ 64
  /-- The payment is the locked shares' part of the equity, rounded down. -/
  pay : g.pay = shareOf (lockedOf g.values (role s arr)) (capitalOf g.values (role s arr 4) + marginOf g.values (role s arr))
    (supplyOf g.values (role s arr) + lockedOf g.values (role s arr))
  /-- The locked shares' part of a pending-profit value rounds to zero. `Pending` witnesses that value in a state with the
      account memory of `g.values` and the block's account pointers of the entry. -/
  profit : ∃ y, Pending s g.values (arr + 8) y ∧ shareOf (lockedOf g.values (role s arr)) y (supplyOf g.values (role s arr) + lockedOf g.values (role s arr)) = 0
  least : g.pay ≤ availableQuote (capitalOf g.values (role s arr 4)) (capitalOf g.values (role s arr 4) + marginOf g.values (role s arr)) (initialOf g.values (role s arr))
  unpaidFits : (unpaid g.values (role s arr 1)).toNat + g.pay.toNat < 2 ^ 64
  epochFits : epochOf g.values (role s arr) ≠ 0xffffffffffffffff

/-- `s` with the words of the pool that the fee settlement books; a market that is gone has none. -/
def afterFees (s : SvmState) (pool : UInt64) (g : Plan) : SvmState := if g.later = marketGone then s else booked s pool g.reward

/-- `b` with the three words of the pool that settling the cohort changes: the payment is added to the unpaid amount, no shares are
    locked, and the next epoch begins. -/
def settledAs (b : SvmState) (pool pay : UInt64) : SvmState :=
  ((b.writeU64 (pool + 88 + Pool.settledUnpaid) (b.readU64 (pool + 88 + Pool.settledUnpaid) + pay)).writeU64 (pool + 88 + Pool.lockedShares) 0).writeU64
    (pool + 88 + Pool.lockEpoch) (b.readU64 (pool + 88 + Pool.lockEpoch) + 1)

/-- The premises about the accounts that no check gives. The accounts satisfy `Spaced`, and the instruction data and program id
    each lie beside and differ from every account. `Layout` requires the listed key inequalities for each role. -/
structure Layout (room : UInt64 → Nat) (s : SvmState) (arr data program : UInt64) : Prop where
  spaced : Spaced room s arr 17
  data : Account data ∧ ∀ i : UInt64, i.toNat < 17 → Beside room (role s arr i) data ∧ data ≠ role s arr i
  program : Account program ∧ ∀ i : UInt64, i.toNat < 17 → Beside room (role s arr i) program ∧ program ≠ role s arr i
  pool : KeyApart s arr 1 [0, 3, 4, 7, 9, 14, 15]
  mint : KeyApart s arr 2 [3, 4, 7, 9]
  market : KeyApart s arr 3 [4, 7, 9]
  portfolio : KeyApart s arr 4 [0, 3, 7, 9, 15]
  escrow : KeyApart s arr 14 [0, 3, 4, 7, 9, 15]
  record : KeyApart s arr 15 [4, 9, 14]

/-- What holds besides, if the state records the lengths of the accounts (`Lengths`) and they have the `Layout`. -/
structure Settled (room : UInt64 → Nat) (s t : SvmState) (arr data program : UInt64) (g : Plan) : Prop where
  /-- Every account beside the 17 ends as `settledAs` has it: the pool with its words, any other as it was. If the instruction
      names it, its key must be none of the seven that an order names as writable. -/
  spares : ∀ x : UInt64, Account x → (∀ i : UInt64, i.toNat < 17 → Beside room (role s arr i) x) →
    ((∃ i : UInt64, i.toNat < 17 ∧ x = role s arr i) → ∀ j ∈ [0, 3, 4, 7, 9, 14, 15], readPubkey s (x + 8) ≠ readPubkey s (role s arr j + 8)) →
    Same x (settledAs (afterFees s (role s arr 1) g) (role s arr 1) g.pay) t
  /-- The shares, the epoch and the unpaid amount that the payment is computed with are those of the entry. -/
  shares : lockedOf g.values (role s arr) = lockedOf s (role s arr) ∧ supplyOf g.values (role s arr) = supplyOf s (role s arr)
  counters : epochOf g.values (role s arr) = epochOf s (role s arr) ∧ unpaid g.values (role s arr 1) = unpaid s (role s arr 1)
  capital : (capitalOf t (role s arr 4)).toNat + g.pay.toNat = (capitalOf g.values (role s arr 4)).toNat
  /-- The balance of the release escrow rises by the payment, as a 64-bit word. -/
  gain : held t (role s arr 14) = held s (role s arr 14) + g.pay
  record : EndWritten t (role s arr 15) (epochOf s (role s arr)) (lockedOf s (role s arr)) g.pay
  /-- The funding target is the instruction's `fund` word. Transfer orders only the shortfall, and Assign names the supplied
      program id under the stated premises. -/
  owner : g.owner = readPubkey s program
  fund : g.fund = s.readU64 (data + 1)
  /-- The instruction itself makes no account but the record a lot or an epoch record: if no call does (`Harmless`), an account that is
      none at the entry is none at the exit. -/
  plain : ∀ (U : Pubkey) (i : UInt64), i.toNat < 17 → role s arr i ≠ role s arr 15 → Harmless U (Slots s arr 17) s (role s arr i) →
    Plain U s (role s arr i) → Plain U t (role s arr i)

/-! ### Through the stages -/

def Roles (s : SvmState) (arr y : UInt64) : Prop := ∃ i : UInt64, i.toNat < 17 ∧ y = role s arr i
def Among (s : SvmState) (arr : UInt64) (js : List UInt64) (y : UInt64) : Prop := ∃ j ∈ js, y = role s arr j

section
variable {room : UInt64 → Nat} {s : SvmState} {arr : UInt64}

/-- The words of the pool that `booked` leaves. -/
def Calm (q : UInt64) : Prop := q.toNat ≤ 4096 ∧ (q.toNat + 8 ≤ 496 ∨ 504 ≤ q.toNat) ∧ (q.toNat + 8 ≤ 536 ∨ 544 ≤ q.toNat) ∧ (q.toNat + 8 ≤ 624 ∨ 632 ≤ q.toNat)

theorem afterFees_word (s : SvmState) {pool q : UInt64} (g : Plan) (a : Account pool) (c : Calm q) :
    (afterFees s pool g).readU64 (pool + 88 + q) = s.readU64 (pool + 88 + q) := by
  unfold afterFees
  split
  · rfl
  · exact (booked_words s a).2.2.2 q c.1 c.2.1 c.2.2.1 c.2.2.2

theorem afterFees_far (s : SvmState) {pool y : UInt64} (g : Plan) (a : Account pool) (d : y.toNat < pool.toNat + 88 ∨ pool.toNat + 10328 ≤ y.toNat) :
    (afterFees s pool g).mem y = s.mem y := by
  unfold afterFees
  split
  · rfl
  · exact booked_far s a d

/-- The accounts of the pool block are accounts of the instruction. -/
theorem next_small {j : UInt64} (l : j.toNat < 13) : (j + 1).toNat < 17 ∧ (j + 1).toNat = j.toNat + 1 := by
  have e : (j + 1).toNat = j.toNat + 1 := plus (by simp; omega)
  omega

/-- The fee settlement from `r` to `m`, behind a stage that left the pool. -/
theorem keeps_fees {r m : SvmState} {W : UInt64 → Prop} {g : Plan} (i : Input s arr 17) (lay : Spaced room s arr 17)
    (h : Keeps room (Roles s arr) W s s r) (same : ∀ j : UInt64, j.toNat < 13 → acct r (arr + 8) j = role s arr (j + 1)) (pool : Same (role s arr 1) s r)
    (kp : KeyApart s arr 1 [3, 4, 7, 9]) (km : KeyApart s arr 3 [4, 7, 9]) (kf : KeyApart s arr 4 [3, 7, 9])
    (sub : ∀ j ∈ [(3 : UInt64), 4, 7, 9], W (role s arr j)) (f : Fees (arr + 8) r m g.later g.reward g.lp g.buffer) :
    Keeps room (Roles s arr) W s (afterFees s (role s arr 1) g) m := by
  unfold afterFees
  rcases f with ⟨gone, rfl⟩ | ⟨here, -, setting, c, k⟩
  · rw [ite_eq_left gone]; exact h
  rw [ite_eq_right here]
  have p1 : Account (role s arr 1) := i.acc 1 (by decide)
  have nm (j : UInt64) (l : j.toNat < 13) : readPubkey r (acct r (arr + 8) j + 8) = readPubkey s (role s arr (j + 1) + 8) := by
    rw [same j l]; exact h.names _ ⟨j + 1, (next_small l).1, rfl⟩
  have mine (j : UInt64) (mj : j ∈ used) : Roles s arr (acct r (arr + 8) j) :=
      ⟨j + 1, (next_small (used_small j mj)).1, same j (used_small j mj)⟩
  obtain ⟨there, still, -, plain⟩ := c.steady (Roles s arr) mine room h.housed
  have b := k room (fun j mj => h.housed.sized _ (mine j mj)) ⟨fun j mj k' mk => by
      have l1 := used_small j mj; have l2 := used_small k' mk
      rw [same j l1, same k' l2]; exact lay _ _ (next_small l1).1 (next_small l2).1, ?_, ?_, ?_⟩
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
    refine ⟨setting.trans h.setting, fun y my => ?_, fun x ax bx keys => ?_, there,
      fun U x m d f p => plain U x m (f.of h.setting h.names) (h.plain U x m d f p)⟩
    · exact (address_same (h.housed.accounts y my) (still y my (h.housed.accounts y my))).trans (h.names y my)
    · have z := b.spares x ax (fun j mj => by rw [same j (used_small j mj)]; exact bx _ ⟨j + 1, (next_small (used_small j mj)).1, rfl⟩) fun m' j mj => by
        obtain ⟨j', mj', e⟩ := usedRole m'
        have kx : Roles s arr x := ⟨j' + 1, (next_small (used_small j' mj')).1, e⟩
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
end

/-- The states of an accepted run: `p` after the checks, `g.values` after the fee settlement, `z` with the values on the
    stack, `u`, `c` and `w` around the creation of the record, `x` after the withdrawal. -/
structure Passed (s t : SvmState) (arr data program : UInt64) (g : Plan) (p z u c w x : SvmState) : Prop where
  first : Uses 600 s p ∧ settingOf p = settingOf s
  prep : Prepared (arr + 8) p g.values g.later g.reward g.lp g.buffer
  read : Uses 72 g.values z ∧ settingOf z = settingOf g.values
  recorded : Recorded (role s arr) program g.pay g.owner (z.writeU64 (role s arr 1 + 88 + Pool.settledUnpaid) (z.readU64 (role s arr 1 + 88 + Pool.settledUnpaid) + g.pay)) u c w
  fund : g.fund = (z.writeU64 (role s arr 1 + 88 + Pool.settledUnpaid) (z.readU64 (role s arr 1 + 88 + Pool.settledUnpaid) + g.pay)).readU64 (data + 1)
  paid : g.pay = 0 ∧ x = w ∨ g.pay ≠ 0 ∧ Withdrawn (acct w (arr + 8)) g.positioned (role s arr 14) (capitalOf g.values (role s arr 4)) g.pay w x
  last : t = (x.writeU64 (role s arr 1 + 88 + Pool.lockedShares) 0).writeU64 (role s arr 1 + 88 + Pool.lockEpoch)
    ((z.writeU64 (role s arr 1 + 88 + Pool.settledUnpaid) (z.readU64 (role s arr 1 + 88 + Pool.settledUnpaid) + g.pay)).readU64 (role s arr 1 + 88 + Pool.lockEpoch) + 1)

section
variable {room : UInt64 → Nat} {s t : SvmState} {arr data program : UInt64} {g : Plan} {p z u c w x : SvmState}

theorem Among.of {js ks : List UInt64} (h : ∀ j ∈ js, j ∈ ks) : ∀ j ∈ js, Among s arr ks (role s arr j) := fun j m => ⟨j, h j m, rfl⟩

theorem Among.widen {js ks : List UInt64} (h : ∀ j ∈ js, j ∈ ks) : ∀ y, Among s arr js y → Among s arr ks y := by
  rintro _ ⟨j, m, rfl⟩; exact ⟨j, h j m, rfl⟩

/-- An account of the instruction whose key is none of the listed ones, through a stage that writes only the listed ones. -/
theorem keeps_named {b v : SvmState} {js : List UInt64} {D : UInt64 → Prop} (h : Keeps room (Roles s arr) (Among s arr js) s b v D) (i : Input s arr 17) (lay : Spaced room s arr 17)
    {j : UInt64} (l : j.toNat < 17) (k : KeyApart s arr j js) : Same (role s arr j) b v :=
  h.spares _ (i.acc j l) (by rintro _ ⟨k', l', rfl⟩; exact lay k' j l' l) fun _ y my => by
    obtain ⟨k', mk, rfl⟩ := my; exact k k' mk

/-- An account that the instruction does not name. -/
theorem keeps_outside {b v : SvmState} {W D : UInt64 → Prop} (h : Keeps room (Roles s arr) W s b v D) {x : UInt64} (a : Account x)
    (k : ∀ i : UInt64, i.toNat < 17 → Beside room (role s arr i) x ∧ x ≠ role s arr i) : Same x b v :=
  h.spares x a (by rintro _ ⟨k', l', rfl⟩; exact (k k' l').1) fun m => by
    obtain ⟨k', l', e⟩ := m; exact absurd e (k k' l').2

/-- To the state in which the values are read. -/
theorem to_values (i : Input s arr 17) (h : Passed s t arr data program g p z u c w x) (housed : Housed room (Roles s arr) s)
    (lay : Layout room s arr data program)
    {js : List UInt64} (sub : ∀ j ∈ [(3 : UInt64), 4, 7, 9], j ∈ js) :
    Keeps room (Roles s arr) (Among s arr js) s (afterFees s (role s arr 1) g) g.values := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  obtain ⟨q, r, us, hq, o, f⟩ := h.prep
  have us2 := h.first.1.trans us
  have hq2 : settingOf q = settingOf s := hq.trans h.first.2
  have slotq (j : UInt64) (l : j.toNat < 13) : acct q (arr + 8) j = role s arr (j + 1) := (acct_role q arr j).trans (i.same us2.ran _ (next_small l).1)
  have rr := us2.ran.trans o.ran
  have slotr (j : UInt64) (l : j.toNat < 13) : acct r (arr + 8) j = role s arr (j + 1) := (acct_role r arr j).trans (i.same rr _ (next_small l).1)
  have first {ks : List UInt64} (sk : ∀ j ∈ [(3 : UInt64), 4], j ∈ ks) : Keeps room (Roles s arr) (Among s arr ks) s s r := by
    have low : Lets room (Roles s arr) (fun _ => False) s q := Lets.uses housed us2 hq2 top
    refine Keeps.lets (Keeps.start low fun _ no => no.elim) (o.lets room (Roles s arr) low.housed fun j mj =>
        ⟨j + 1, (next_small (used_small j mj)).1, slotq j (used_small j mj)⟩) ?_ ?_
    · rintro y (rfl | rfl) <;> rw [slotq _ (by decide)]
      · exact Among.of sk _ (by decide)
      · exact Among.of sk _ (by decide)
    · rintro y (rfl | rfl) <;> rw [slotq _ (by decide)] <;> exact ⟨_, by decide, rfl⟩
  have narrow {j : UInt64} {ks ls : List UInt64} (k : KeyApart s arr j ks) (l : ∀ j ∈ ls, j ∈ ks) : KeyApart s arr j ls := fun a b => k a (l a b)
  have pool := keeps_named (first (ks := [3, 4]) fun _ h => h) i lay.spaced (j := 1) (by decide) (narrow lay.pool (by simp))
  exact keeps_fees i lay.spaced (first (ks := js) fun j mj =>
      sub j ((by simp : ∀ j ∈ [(3 : UInt64), 4], j ∈ [(3 : UInt64), 4, 7, 9]) j mj)) slotr pool (narrow lay.pool (by simp))
      lay.market (narrow lay.portfolio (by simp)) (Among.of sub) f

/-- From the values to the record: the program's word for the unpaid amount, the account of the record, and the record. -/
theorem to_record (i : Input s arr 17) (h : Passed s t arr data program g p z u c w x) {s0 b : SvmState} {W : UInt64 → Prop}
    {D : UInt64 → Prop} (k : Keeps room (Roles s arr) W s0 b g.values D) (w0 : W (role s arr 0)) (w15 : W (role s arr 15))
    (d15 : D (role s arr 15)) :
    Keeps room (Roles s arr) W s0 (b.writeU64 (role s arr 1 + 88 + Pool.settledUnpaid) (z.readU64 (role s arr 1 + 88 + Pool.settledUnpaid) + g.pay))
        (z.writeU64 (role s arr 1 + 88 + Pool.settledUnpaid) (z.readU64 (role s arr 1 + 88 + Pool.settledUnpaid) + g.pay)) D ∧
      Keeps room (Roles s arr) W s0 (b.writeU64 (role s arr 1 + 88 + Pool.settledUnpaid) (z.readU64 (role s arr 1 + 88 + Pool.settledUnpaid) + g.pay)) c D ∧
      Keeps room (Roles s arr) W s0 (b.writeU64 (role s arr 1 + 88 + Pool.settledUnpaid) (z.readU64 (role s arr 1 + 88 + Pool.settledUnpaid) + g.pay)) w D := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : g.values.stackSp.toNat < ACC_MEM_LO.toNat := by have := h.prep.ran.low; have := h.first.1.low; omega
  have top' : z.stackSp.toNat < ACC_MEM_LO.toNat := by have := h.read.1.low; omega
  have r (j : UInt64) (l : j.toNat < 17) : Roles s arr (role s arr j) := ⟨j, l, rfl⟩
  have kz := k.lets (V := fun _ => False) (Lets.uses k.housed h.read.1 h.read.2 top) (fun _ no => no.elim) fun _ no => no.elim
  have kq := kz.put (p := role s arr 1) (o := Pool.settledUnpaid) (v := z.readU64 (role s arr 1 + 88 + Pool.settledUnpaid) + g.pay)
      (r 1 (by decide)) (by decide)
  have rec' := h.recorded
  have ku := kq.lets (V := fun _ => False) (Lets.uses kq.housed rec'.before rec'.handled top') (fun _ no => no.elim) fun _ no =>
      no.elim
  have sub {P : UInt64 → Prop} (p0 : P (role s arr 0)) (p15 : P (role s arr 15)) : ∀ y, y = role s arr 0 ∨ y = role s arr 15 → P y := by
    rintro y (rfl | rfl) <;> assumption
  have kc := ku.lets ((rec'.made.lets room (Roles s arr) ku.housed (r 0 (by decide)) (r 15 (by decide))).allow fun _ no => no.elim)
      (sub w0 w15)
      (sub (r 0 (by decide)) (r 15 (by decide)))
  refine ⟨kq, kc, kc.lets (V := fun y => y = role s arr 15) (Lets.data kc.housed (r 15 (by decide)) rfl rec'.setting (fun a far =>
      rec'.wrote.mem a (by omega)) (.inr d15)) ?_ ?_⟩
  · rintro y rfl; exact w15
  · rintro y rfl; exact r 15 (by decide)

theorem seven {js : List UInt64} (h : ∀ j ∈ js, j ∈ [(0 : UInt64), 3, 4, 7, 9, 14, 15]) : ∀ y, Among s arr js y → Roles s arr y := by
  rintro _ ⟨j, m, rfl⟩
  have k := h j m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at k
  rcases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, by decide, rfl⟩

/-- **From the stages to the result.** -/
theorem settled_of (i : Input s arr 17) (h : Passed s t arr data program g p z u c w x)
    (lens : Lengths room s arr 17) (lay : Layout room s arr data program) : Settled room s t arr data program g := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have housed : Housed room (Roles s arr) s := housed_slots i lay.spaced lens
  have a (j : UInt64) (l : j.toNat < 17) : Account (role s arr j) := i.acc j l
  have p1 := a 1 (by decide); have a14 := a 14 (by decide); have a15 := a 15 (by decide); have a4 := a 4 (by decide)
  have rn := h.first.1.ran.trans h.prep.ran
  have top : g.values.stackSp.toNat < ACC_MEM_LO.toNat := by have := rn.low; omega
  -- two accounts with different keys lie apart
  have far {j k : UInt64} (lj : j.toNat < 17) (lk : k.toNat < 17) (ne : readPubkey s (role s arr j + 8) ≠ readPubkey s (role s arr k + 8)) {y : UInt64} (my : Inside (role s arr j) y) :
      y.toNat < (role s arr k).toNat + 88 ∨ (role s arr k).toNat + 10328 ≤ y.toNat := inside_far (i.apart k j lk lj) (fun e => ne (congrArg (fun v => readPubkey s (v + 8)) e)) my
  have n1 (k : UInt64) (m' : k ∈ [(0 : UInt64), 3, 4, 7, 9, 14, 15]) := lay.pool k m'
  -- the words of the pool where the values are read
  have kv := to_values (js := [0, 3, 4, 7, 9, 14, 15]) i h housed lay (by simp)
  have poolV := keeps_named kv i lay.spaced (j := 1) (by decide) lay.pool
  have word {q : UInt64} (cq : Calm q) : g.values.readU64 (role s arr 1 + 88 + q) = s.readU64 (role s arr 1 + 88 + q) := (poolV.word p1 cq.1).trans (afterFees_word s g p1 cq)
  have cl : Calm Pool.lockedShares := by unfold Calm; decide
  have ce : Calm Pool.lockEpoch := by unfold Calm; decide
  have cu : Calm Pool.settledUnpaid := by unfold Calm; decide
  have np := (near p1 top).2
  have zu : z.readU64 (role s arr 1 + 88 + Pool.settledUnpaid) = s.readU64 (role s arr 1 + 88 + Pool.settledUnpaid) := (h.read.1.word np (by decide)).trans (word cu)
  have ze : (z.writeU64 (role s arr 1 + 88 + Pool.settledUnpaid) (z.readU64 (role s arr 1 + 88 + Pool.settledUnpaid) + g.pay)).readU64 (role s arr 1 + 88 + Pool.lockEpoch) =
      s.readU64 (role s arr 1 + 88 + Pool.lockEpoch) :=
    (other_word z p1 (by decide) (by decide) (by decide)).trans ((h.read.1.word np (by decide)).trans (word ce))
  -- to the record, and through the withdrawal
  obtain ⟨kq, kc, kw⟩ := to_record i h (kv.allow (E := fun y => y = role s arr 15) fun _ no => no.elim) ⟨0, by simp, rfl⟩ ⟨15, by simp, rfl⟩ rfl
  have stay : Ran 0 z (z.writeU64 (role s arr 1 + 88 + Pool.settledUnpaid) (z.readU64 (role s arr 1 + 88 + Pool.settledUnpaid) + g.pay)) :=
    ⟨fun y _ l' => write_far z p1 (by decide) (.inl (by have := p1.1; omega)), Nat.le_refl _, Nat.le_refl _⟩
  have rw' := stay.trans (h.recorded.ran a15)
  have slotw (j : UInt64) (l : j.toNat < 13) : acct w (arr + 8) j = role s arr (j + 1) :=
    (acct_role w arr j).trans (i.same ((rn.trans h.read.1.ran).trans rw') _ (next_small l).1)
  have paid : Lets room (Roles s arr) (Among s arr [4, 14, 9]) w x := by
    rcases h.paid with ⟨-, rfl⟩ | ⟨-, k⟩
    · exact Lets.low kw.housed rfl fun _ _ => rfl
    · refine Lets.sent k.sent kw.housed (fun y my => ?_) fun y my => ?_
      all_goals
        simp only [withdrawals, deposits, slotw Blk.dex (by decide), slotw Blk.portfolio (by decide), slotw Blk.pool (by decide), slotw Blk.quote (by decide), slotw Blk.vault (by decide),
          slotw Blk.token (by decide), slotw Blk.market (by decide)] at my
        have my := List.mem_append.mp my
        rcases my with my | my
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at my
        rcases my with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, by decide, rfl⟩
      · split at my
        · cases my
        · rw [List.mem_singleton] at my; subst my; exact ⟨_, by decide, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at my
        rcases my with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro no <;> first | exact absurd rfl no | exact ⟨_, by decide, rfl⟩
      · split at my
        · cases my
        · rw [List.mem_singleton] at my; subst my; intro no; exact absurd rfl no
  have kx := kw.lets (paid.allow fun _ no => no.elim) (Among.widen (by simp)) (seven (by simp))
  have kt := (kx.put (p := role s arr 1) (o := Pool.lockedShares) (v := 0) ⟨1, by decide, rfl⟩ (by decide)).put (p := role s arr 1)
      (o := Pool.lockEpoch)
    (v := s.readU64 (role s arr 1 + 88 + Pool.lockEpoch) + 1) ⟨1, by decide, rfl⟩ (by decide)
  have last := h.last
  rw [ze] at last
  rw [← last, zu] at kt
  -- the last two writes are the pool's
  have tail {j : UInt64} (lj : j.toNat < 17) (ne : readPubkey s (role s arr j + 8) ≠ readPubkey s (role s arr 1 + 8)) : Same (role s arr j) x t := fun y my => by
    rw [last]
    exact (write_far _ p1 (by decide) (far lj (by decide) ne my)).trans (write_far _ p1 (by decide) (far lj (by decide) ne my))
  have baseFar {j : UInt64} (lj : j.toNat < 17) (ne : readPubkey s (role s arr j + 8) ≠ readPubkey s (role s arr 1 + 8)) {v : UInt64} :
      Same (role s arr j) s ((afterFees s (role s arr 1) g).writeU64 (role s arr 1 + 88 + Pool.settledUnpaid) v) := fun y my =>
    (write_far _ p1 (by decide) (far lj (by decide) ne my)).trans (afterFees_far s g p1 (far lj (by decide) ne my))
  have outer {y : UInt64} (_ : Account y) (k : ∀ j : UInt64, j.toNat < 17 → Beside room (role s arr j) y ∧ y ≠ role s arr j) {v : UInt64} :
      Same y s ((afterFees s (role s arr 1) g).writeU64 (role s arr 1 + 88 + Pool.settledUnpaid) v) := fun b mb =>
    have d := inside_far (k 1 (by decide)).1.1 (k 1 (by decide)).2 mb
    (write_far _ p1 (by decide) d).trans (afterFees_far s g p1 d)
  have e14 := n1 14 (by simp); have e15 := n1 15 (by simp); have e4 := n1 4 (by simp)
  refine ⟨fun y ay by' keys => ?_, ⟨word cl, ?_⟩, ⟨word ce, word cu⟩, ?_, ?_, ?_, ?_, ?_, fun U j l => kt.plain U _ ⟨j, l, rfl⟩⟩
  · have k := kt.spares y ay (by rintro _ ⟨k', l', rfl⟩; exact by' k' l') fun mine y' my => by
      obtain ⟨k', mk, rfl⟩ := my; exact keys mine k' mk
    unfold settledAs
    rw [afterFees_word s g p1 cu, afterFees_word s g p1 ce]
    exact k
  · -- the share mint: its supply is a word that the fee settlement does not book, wherever it lies
    have k := keeps_named (to_values (js := [3, 4, 7, 9]) i h housed lay fun _ m' => m') i lay.spaced (j := 2) (by decide) lay.mint
    refine (k.word (a 2 (by decide)) (o := mintSupply) (by decide)).trans ?_
    by_cases e : role s arr 2 = role s arr 1
    · show (afterFees s (role s arr 1) g).readU64 (role s arr 2 + 88 + mintSupply) = s.readU64 (role s arr 2 + 88 + mintSupply)
      rw [e]
      exact afterFees_word s g p1 (by unfold Calm; decide)
    · exact Same.word (s := s) (fun y my => afterFees_far s g p1 (inside_far (i.apart 1 2 (by decide) (by decide)) e my)) (a 2 (by decide)) (by decide)
  · -- the capital: from the values to the withdrawal nothing but the record's creation writes
    have nv (j : UInt64) (l : j.toNat < 17) : readPubkey g.values (role s arr j + 8) = readPubkey s (role s arr j + 8) := kv.names _ ⟨j, l, rfl⟩
    have k0 : Keeps room (Roles s arr) (Among s arr [0, 15]) g.values g.values g.values (fun _ => True) :=
        ⟨rfl, fun _ _ => rfl, fun y _ _ _ => Same.refl y _, kv.housed, fun _ _ _ no => absurd trivial no⟩
    have k := (to_record i h k0 ⟨0, by simp, rfl⟩ ⟨15, by simp, rfl⟩ trivial).2.2
    have same : Same (role s arr 4) g.values w := fun y my => (k.spares _ a4 (by rintro _ ⟨k', l', rfl⟩; exact lay.spaced k' 4 l' (by decide)) (fun _ y' my' => by
      obtain ⟨k', mk, rfl⟩ := my'
      rw [nv 4 (by decide), nv k' (by simp only [List.mem_cons, List.not_mem_nil, or_false] at mk; rcases mk with rfl | rfl <;> decide)]
      exact lay.portfolio k' (by simp only [List.mem_cons, List.not_mem_nil, or_false] at mk; rcases mk with rfl | rfl <;> simp)) y my).trans
      (write_far _ p1 (by decide) (far (by decide) (by decide) e4.symm my))
    have ew : capitalOf w (role s arr 4) = capitalOf g.values (role s arr 4) := same.word a4 (by decide)
    have et : capitalOf t (role s arr 4) = capitalOf x (role s arr 4) := (tail (by decide) e4.symm).word a4 (by decide)
    rw [et]
    rcases h.paid with ⟨zero, rfl⟩ | ⟨-, k⟩
    · rw [ew, zero]; rfl
    · have cap := k.capital
      rw [slotw Blk.portfolio (by decide)] at cap
      have least := UInt64.le_iff_toNat_le.mp k.least
      rw [show capitalOf x (role s arr 4) = capitalOf g.values (role s arr 4) - g.pay from cap, UInt64.toNat_sub_of_le _ _ k.least]
      omega
  · -- the release escrow
    have k := (to_record i h ((to_values (js := [0, 3, 4, 7, 9, 15]) i h housed lay (by simp)).allow (E := fun _ => True) fun _ _ =>
        trivial) ⟨0, by simp, rfl⟩ ⟨15, by simp, rfl⟩ trivial).2.2
    have ew : held w (role s arr 14) = held s (role s arr 14) :=
      ((baseFar (by decide) e14.symm).trans (keeps_named k i lay.spaced (j := 14) (by decide) lay.escrow)).word a14 (o := tokenAmount) (by decide)
    have et : held t (role s arr 14) = held x (role s arr 14) := (tail (by decide) e14.symm).word a14 (o := tokenAmount) (by decide)
    rw [et]
    rcases h.paid with ⟨zero, rfl⟩ | ⟨-, k⟩
    · rw [ew, zero, UInt64.add_zero]
    · have gain := k.gain
      rw [ew] at gain
      rw [← gain, UInt64.add_comm, UInt64.sub_add_cancel]
  · -- the record
    have r := h.recorded.record
    rw [ze] at r
    have locked : c.readU64 (role s arr 1 + 88 + Pool.lockedShares) = s.readU64 (role s arr 1 + 88 + Pool.lockedShares) :=
      ((keeps_named kc i lay.spaced (j := 1) (by decide) lay.pool).word p1 (o := Pool.lockedShares) (by decide)).trans
        ((other_word _ p1 (by decide) (by decide) (by decide)).trans (afterFees_word s g p1 cl))
    rw [locked] at r
    have k : Same (role s arr 15) w x := paid.spares _ a15 (by rintro _ ⟨k', l', rfl⟩; exact lay.spaced k' 15 l' (by decide)) fun _ y my => by
      obtain ⟨k', mk, rfl⟩ := my
      have l' : k'.toNat < 17 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mk
        rcases mk with rfl | rfl | rfl <;> decide
      rw [kw.names _ ⟨15, by decide, rfl⟩, kw.names _ ⟨k', l', rfl⟩]
      exact lay.record k' (by simp only [List.mem_cons, List.not_mem_nil, or_false] at mk ⊢; rcases mk with rfl | rfl | rfl <;> simp)
    exact r.same (k.trans (tail (by decide) e15.symm)) a15
  · -- the program id
    have topz : z.stackSp.toNat < ACC_MEM_LO.toNat := by have := h.read.1.low; omega
    have own := h.recorded.owner_ room (Roles s arr) (kq.housed.uses h.recorded.before h.recorded.handled topz) ⟨0, by decide, rfl⟩
        ⟨15, by decide, rfl⟩ lay.program.1
      (by rintro _ ⟨k', l', rfl⟩; exact (lay.program.2 k' l').1) (by rintro ⟨k', l', e⟩; exact (lay.program.2 k' l').2 e)
    have k := (outer lay.program.1 lay.program.2).trans (keeps_outside kq lay.program.1 lay.program.2)
    have e := k.key (o := 0) lay.program.1 (by decide)
    rw [UInt64.add_zero] at e
    exact own.trans e
  · have k := (outer lay.data.1 lay.data.2).trans (keeps_outside kq lay.data.1 lay.data.2)
    have big := lay.data.1.2
    have e1 : (data + 1).toNat = data.toNat + 1 := plus (by simp; omega)
    exact h.fund.trans (read64_same (by omega) fun b l r => k b ⟨by omega, by omega, by omega⟩)
end

/-! ### The run -/

theorem withdrawals_same {P Q : UInt64 → UInt64} (h : ∀ i : UInt64, i.toNat < 13 → P i = Q i) (positioned tokens amount : UInt64) :
    withdrawals P positioned tokens amount = withdrawals Q positioned tokens amount := by
  unfold withdrawals
  rw [deposits_same h, h Blk.market (by decide), h Blk.core (by decide)]

theorem recorded_same {a b : UInt64 → UInt64} {program pay : UInt64} {owner : Pubkey} {t u c w : SvmState} (h : Recorded a program pay owner t u c w)
    (e0 : a 0 = b 0) (e1 : a 1 = b 1) (e15 : a 15 = b 15) : Recorded b program pay owner t u c w := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [e0, e15] at h3
  rw [e0, e15] at h4
  rw [e15] at h6
  rw [e15, e1] at h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- What a run establishes: the checks, the values that it read, and the stages from which `settled_of` concludes. -/
def Ended (s : SvmState) (arr data program : UInt64) (g : Plan) (t : SvmState) : Prop :=
  Cohort s arr program g ∧ (∃ v z, Traced s arr program g v z) ∧ ∃ p z u c w x, Passed s t arr data program g p z u c w x

theorem cohort_runs {arr data program : UInt64} {s : SvmState} (i : Input s arr 17) (room : 8192 ≤ s.stackSp.toNat) (own : Near s program) :
    ∃ g, Runs (cohort (acct s (arr + 8)) (role s arr) g) (Ended s arr data program g) (settleLocked arr data program) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  haveI : Nonempty Plan := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 0, 0, 0⟩, s⟩⟩
  have a (j : UInt64) (l : j.toNat < 17) : Account (role s arr j) := i.acc j l
  have p1 := a 1 (by decide)
  unfold settleLocked
  refine Runs.pass fun _ s1 c1 => Runs.pass fun bump s2 c2 => Runs.pass fun _ _ l1 => Runs.pass fun _ _ some' => ?_
  obtain ⟨rfl, us1, settler⟩ := settler_ok c1 i (by omega)
  have i1 := i.keep us1.ran
  obtain ⟨us2, empty, free⟩ := epoch_free c2 i1 (by decide) (by have := us1.room; omega)
  obtain ⟨e, e'⟩ := load64_ok.mp l1
  subst e; obtain rfl := e'.symm
  obtain ⟨locked, e'⟩ := require_ok.mp some'
  obtain rfl := e'.symm
  have us : Uses 600 s s2 := us1.trans us2
  have hs : settingOf s2 = settingOf s := (setting_ok c2).trans (setting_ok c1)
  have ib := i.keep us.ran
  have q2 := us.room
  have slot (j : UInt64) (l : j.toNat < 13) : acct s2 (arr + 8) j = acct s (arr + 8) j := (block_of i (by decide)).same us.ran l
  have named (j : UInt64) (l : j.toNat < 13) : acct s (arr + 8) j = role s arr (j + 1) := acct_role s arr j
  rw [show s1.readU64 (arr + 8 * 15) = role s arr 15 from i.same us1.ran 15 (by decide)] at empty free
  have n15 := (near (a 15 (by decide)) top).1
  rw [us1.word n15 (by decide)] at empty
  rw [us1.name n15 (by decide)] at free
  rw [us.word (near p1 top).2 (by decide)] at locked
  have apart : role s arr 15 ≠ role s arr 1 := fun e => by
    have z := settler.pool.2.1
    rw [← e, empty] at z
    exact absurd z (by decide)
  obtain ⟨⟨status, place, later, reward, lp, buffer⟩, h⟩ := prepare_runs (block_of ib (by decide)) (by omega)
  rw [opening_same slot, fees_same slot, show acct s2 (arr + 8) Blk.pool = role s arr 1 from (slot _ (by decide)).trans (named _ (by decide))] at h
  suffices ∃ g : UInt64 × UInt64 × UInt64 × UInt64 × Pubkey × SvmState,
      Runs ((opening (acct s (arr + 8)) status place ++ fees (acct s (arr + 8)) later reward lp buffer) ++
        (creation (role s arr 16) (role s arr 0) (role s arr 15) g.1 g.2.1 epochEndSize g.2.2.2.2.1 ++
          if g.2.2.1 = 0 then [] else [Placed (withdrawals (acct s (arr + 8)) g.2.2.2.1 (role s arr 14) g.2.2.1)]))
        (Ended s arr data program ⟨status, place, later, reward, lp, buffer, g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2⟩)
        (prepareSettlement (arr + 8) (role s arr 1 + 88) >>= fun _ => stackAlloc PoolVal.block >>= fun v => readValues (arr + 8) v >>= fun _ => cohortPayment v >>= fun pay =>
          raise (role s arr 1 + 88 + Pool.settledUnpaid) pay >>= fun _ => loadU64 (role s arr 1 + 88) Pool.lockEpoch >>= fun epoch =>
          SolanaM.require (epoch != 0xffffffffffffffff) errOverflow >>= fun _ => loadU64 data 1 >>= fun fund => acc arr 15 >>= fun target => requireFunded target fund >>= fun _ =>
          writeEpochEnd arr program bump fund pay >>= fun _ => acc arr 14 >>= fun dest => withdraw (arr + 8) v dest pay >>= fun _ =>
          storeU64 (role s arr 1 + 88) Pool.lockedShares 0 >>= fun _ => storeU64 (role s arr 1 + 88) Pool.lockEpoch (epoch + 1)) s2 by
    obtain ⟨g, k⟩ := this
    exact ⟨⟨status, place, later, reward, lp, buffer, g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2⟩, k⟩
  haveI : Nonempty (UInt64 × UInt64 × UInt64 × UInt64 × Pubkey × SvmState) := ⟨0, 0, 0, 0, ⟨0, 0, 0, 0⟩, s⟩
  refine Runs.pick h.1 fun _ m em => ?_
  have prep := h.2 _ _ em
  have reach : started arr program s = .ok (role s arr 1 + 88, bump) m :=
    bind_ok.mpr ⟨_, _, c1, bind_ok.mpr ⟨_, _, c2, bind_ok.mpr ⟨_, _, l1, bind_ok.mpr ⟨_, _, some', bind_ok.mpr ⟨_, _, em, rfl⟩⟩⟩⟩⟩
  have rm := us.ran.trans prep.ran
  have qm := rm.room; have lm := rm.low
  refine Runs.pass fun v v1 al => Runs.pass fun _ z rv => Runs.pass fun pay _ cp => Runs.pass fun _ z2 rs => Runs.pass fun _ _ l1 => Runs.pass fun _ _ r1 => Runs.pass fun _ _ l2 =>
    Runs.pass fun _ _ l3 => Runs.pass fun _ _ rf => ?_
  obtain ⟨ev, sv, uv⟩ := alloc_ok al (by decide) (by change 72 ≤ _; omega)
  have n72 : PoolVal.block.toNat = 72 := rfl
  have im := i.keep rm
  have slotm (j : UInt64) (l : j.toNat < 13) : acct v1 (arr + 8) j = role s arr (j + 1) := (acct_role v1 arr j).trans (i.same (rm.trans uv.ran) _ (next_small l).1)
  have vals := values_ok rv (by omega) (by rw [slotm _ (by decide)]; exact a 4 (by decide))
  obtain ⟨wv, vc, ve, vl, vt, va, ⟨r, rm', rp⟩, fe, ft⟩ := vals
  have mem1 : ∀ q, v1.readU64 q = m.readU64 q := fun q => by
    simp only [stackAlloc, rawStackAlloc, SvmStep.ok.injEq] at al
    obtain ⟨-, rfl⟩ := al; rfl
  have mem2 : v1.mem = m.mem := by
    simp only [stackAlloc, rawStackAlloc, SvmStep.ok.injEq] at al
    obtain ⟨-, rfl⟩ := al; rfl
  have slotr (j : UInt64) (l : j.toNat < 13) : acct r (arr + 8) j = acct s (arr + 8) j := by
    refine Eq.trans ?_ ((slotm j l).trans (named j l).symm)
    have e8 : (arr + 8).toNat = arr.toNat + 8 := plus (by simp; omega)
    have ej : (8 * j).toNat = 8 * j.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have e : (arr + 8 + 8 * j).toNat = arr.toNat + 8 + 8 * j.toNat := by rw [plus (by omega), e8, ej]
    have ls := us.low
    exact read64_same (by omega) fun y b _ => rm' y (.inr (by omega))
  unfold capitalOf at vc ve va fe
  simp only [slotm Blk.portfolio (by decide), slotm Blk.pool (by decide), slotm Blk.shareMint (by decide), mem1] at vc ve vl vt va fe ft
  obtain ⟨e, ep, zero, least⟩ := cohort_ok cp
  obtain rfl := e.symm
  rw [vl, ve, vt] at ep
  rw [vl, vt] at zero
  rw [va] at least
  have uz : Uses 72 m z := by have k := uv.wrote wv (by omega); rwa [n72] at k
  have hz : settingOf z = settingOf m := (setting_ok rv).trans (setting_ok al)
  steps [raise] at rs
  obtain ⟨good, rfl⟩ := rs
  rw [LpModel.held_exact] at good
  have good := of_decide_eq_true good
  obtain ⟨e, e'⟩ := load64_ok.mp l1
  subst e; obtain rfl := e'.symm
  obtain ⟨last, e'⟩ := require_ok.mp r1
  obtain rfl := e'.symm
  obtain ⟨e, e'⟩ := load64_ok.mp l2
  subst e; obtain rfl := e'.symm
  obtain ⟨-, e'⟩ := acc_ok.mp l3
  obtain rfl := e'.symm
  obtain rfl := (reads rf).symm
  have nm : Near m (role s arr 1 + 88) := (near p1 (by omega)).2
  have stay : Ran 0 z (z.writeU64 (role s arr 1 + 88 + Pool.settledUnpaid) (z.readU64 (role s arr 1 + 88 + Pool.settledUnpaid) + pay)) :=
    ⟨fun y _ l' => write_far z p1 (by decide) (.inl (by have := p1.1; omega)), Nat.le_refl _, Nat.le_refl _⟩
  have r2 := (rm.trans uz.ran).trans stay
  have q3 := r2.room; have l3' := r2.low
  have i2 := i.keep r2
  have same2 (j : UInt64) (l : j.toNat < 17) := i.same r2 j l
  obtain ⟨held, owner, hw⟩ := recorded_runs (program := program) (fund := (z.writeU64 (role s arr 1 + 88 + Pool.settledUnpaid) (z.readU64 (role s arr 1 + 88 + Pool.settledUnpaid) + pay)).readU64 (data + 1))
    (pay := pay) (bump := bump) i2 (by omega) ⟨by have := own.1; omega, own.2⟩ (by unfold role; rw [same2 15 (by decide), same2 1 (by decide)]; exact apart)
  unfold role at hw
  rw [same2 16 (by decide), same2 0 (by decide), same2 15 (by decide)] at hw
  refine ⟨⟨held, (z.writeU64 (role s arr 1 + 88 + Pool.settledUnpaid) (z.readU64 (role s arr 1 + 88 + Pool.settledUnpaid) + pay)).readU64 (data + 1), pay, z.readU64 (v + PoolVal.positioned), owner, m⟩, ?_⟩
  refine .part hw.1 fun _ w ew => ?_
  obtain ⟨u, c, rec'⟩ := hw.2 _ _ ew
  have rec' := recorded_same (b := role s arr) rec' (same2 0 (by decide)) (same2 1 (by decide)) (same2 15 (by decide))
  have rw' := rec'.ran (a 15 (by decide))
  have all := r2.trans rw'
  have iw := i.keep all
  have qw := all.room
  have slotw (j : UInt64) (l : j.toNat < 13) : acct w (arr + 8) j = acct s (arr + 8) j := (block_of i (by decide)).same all l
  have vw (o : UInt64) (l : o.toNat ≤ 64) : w.readU64 (v + o) = z.readU64 (v + o) := by
    have e : (v + o).toNat = v.toNat + o.toNat := plus (by omega)
    have := congrArg UInt64.toNat (wv.sp.trans sv)
    exact (stay.trans rw').r64 (by omega) (by omega)
  refine .next fun _ _ l14 => ?_
  obtain ⟨e, e'⟩ := acc_ok.mp l14
  obtain rfl := e.trans (i.same all 14 (by decide)); obtain rfl := e'.symm
  have hd := withdraw_checked (v := v) (amount := pay) (block_of iw (by decide)) (a 14 (by decide)) (by omega)
  rw [withdrawals_same slotw, vw _ (by decide), vw _ (by decide), vc] at hd
  rw [← List.append_nil (if pay = 0 then _ else _)]
  refine .part hd.1 fun _ x ex => .done fun _ t et => ?_
  steps [raise] at et
  have pend : Pending s m (arr + 8) (z.readU64 (v + PoolVal.profit)) :=
    ⟨r, fun y l => (rm' y (.inr (by omega))).trans (by rw [mem2]), slotr, rp⟩
  refine ⟨⟨settler, ?_, ⟨empty, free⟩, by simpa [lockedOf] using locked, fe, ft, ep, ⟨_, pend, zero⟩, least, ?_, ?_⟩,
    ⟨v, z, ⟨_, reach⟩, bind_ok.mpr ⟨_, _, al, bind_ok.mpr ⟨_, _, rv, rfl⟩⟩, pend, ⟨_, cp⟩, zero⟩, s2, z, u, c, w, x, ⟨us, hs⟩, prep, ⟨uz, hz⟩, rec', rfl, hd.2 _ _ ex, et⟩
  · obtain ⟨_, r', -, -, -, f⟩ := prep
    rcases f with ⟨gone, -⟩ | ⟨-, e, -, c, -⟩
    · exact .inl gone
    · exact .inr ⟨r', e, c⟩
  · have e := uz.word nm (o := Pool.settledUnpaid) (by decide)
    rw [e] at good
    exact good
  · have e := (other_word z p1 (o := Pool.settledUnpaid) (q := Pool.lockEpoch) (v := z.readU64 (role s arr 1 + 88 + Pool.settledUnpaid) + pay) (by decide) (by decide) (by decide)).trans
      (uz.word nm (o := Pool.lockEpoch) (by decide))
    rw [e] at last
    simpa [epochOf] using last

/-- **The settlement of an epoch's locked shares.** Whether it fails or not, it makes the orders of `cohort` in this sequence and
    no other; a run that fails may stop early. An accepted run has checked what `Cohort` says, whatever the called programs
    did, and is `Traced`. If the state also records the lengths of the accounts at the entry (`Lengths`) and they have the `Layout`, `Settled`
    holds too. That the orders move money is Core's part: the Wrapper compares balances. -/
theorem settle_cohort_orders {arr data program : UInt64} {s : SvmState} (room : UInt64 → Nat) (i : Input s arr 17) (stack : 8192 ≤ s.stackSp.toNat) (own : Near s program) :
    ∃ g, Runs (cohort (acct s (arr + 8)) (role s arr) g) (fun t => Cohort s arr program g ∧ (∃ v z, Traced s arr program g v z) ∧
      (Lengths room s arr 17 → Layout room s arr data program → Settled room s t arr data program g))
          (settleLocked arr data program) s := by
  obtain ⟨g, h⟩ := cohort_runs (data := data) (program := program) i stack own
  refine ⟨g, h.1, fun u t run => ?_⟩
  obtain ⟨c, tr, _, _, _, _, _, _, k⟩ := h.2 u t run
  exact ⟨c, tr, settled_of i k⟩

/-! ### What follows for an accepted settlement -/

/-- The premises that the statements below share: an accepted run, a state that records the lengths of the
    accounts at the entry, and the `Layout`. -/
structure Accepted (room : UInt64 → Nat) (s t : SvmState) (arr data program : UInt64) : Prop where
  input : Input s arr 17
  stack : 8192 ≤ s.stackSp.toNat
  own : Near s program
  run : settleLocked arr data program s = .ok () t
  lens : Lengths room s arr 17
  layout : Layout room s arr data program

/-- The payment that the record of the epoch, account 15, holds after the run. -/
def setAside (t : SvmState) (a : UInt64 → UInt64) : UInt64 := t.readU64 (a 15 + 88 + End.payment)

section
variable {room : UInt64 → Nat} {s t : SvmState} {arr data program : UInt64}

theorem Accepted.outcome (h : Accepted room s t arr data program) : ∃ g, g.pay = setAside t (role s arr) ∧ Cohort s arr program g ∧ (∃ v z, Traced s arr program g v z) ∧
    Settled room s t arr data program g := by
  obtain ⟨g, -, after⟩ := settle_cohort_orders room h.input h.stack h.own
  obtain ⟨c, tr, k⟩ := after () t h.run
  have k := k h.lens h.layout
  exact ⟨g, k.record.payment_.symm, c, tr, k⟩

/-- **The record and the pool's words.** The record holds the epoch and the locked shares of the entry and the payment. In the
    pool, no shares are locked, the epoch is the next one and the unpaid amount is higher by exactly the payment, both as
    natural numbers. Every other word of the first 4,104 bytes is as it was, except those that the fee settlement books. -/
theorem settling_books (h : Accepted room s t arr data program) : let a := role s arr
    EndWritten t (a 15) (epochOf s a) (lockedOf s a) (setAside t a) ∧ lockedOf t a = 0 ∧ (epochOf t a).toNat = (epochOf s a).toNat + 1 ∧
      (unpaid t (a 1)).toNat = (unpaid s (a 1)).toNat + (setAside t a).toNat ∧
      ∀ q : UInt64, Calm q → (q.toNat + 8 ≤ 504 ∨ 520 ≤ q.toNat) → (q.toNat + 8 ≤ 608 ∨ 616 ≤ q.toNat) → t.readU64 (a 1 + 88 + q) = s.readU64 (a 1 + 88 + q) := by
  obtain ⟨g, e, c, -, k⟩ := h.outcome
  have p1 := h.input.acc 1 (by decide)
  have pool := k.spares _ p1 (fun j l => h.layout.spaced j 1 l (by decide)) fun _ => h.layout.pool
  have word {q : UInt64} (l : q.toNat ≤ 4096) := pool.word p1 (o := q) l
  have n1 : Pool.lockedShares.toNat = 504 := rfl
  have n2 : Pool.lockEpoch.toNat = 512 := rfl
  have n3 : Pool.settledUnpaid.toNat = 608 := rfl
  have base {q : UInt64} (cq : Calm q) := afterFees_word s g p1 cq
  unfold settledAs at word
  dsimp only
  rw [← e]
  refine ⟨k.record, ?_, ?_, ?_, fun q cq d1 d2 => ?_⟩
  · refine (word (q := Pool.lockedShares) (by decide)).trans ?_
    rw [other_word _ p1 (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same ..
  · have z : epochOf t (role s arr) = epochOf s (role s arr) + 1 := by
      refine (word (q := Pool.lockEpoch) (by decide)).trans ?_
      rw [SvmState.readU64_writeU64_same, base (by unfold Calm; decide)]; rfl
    have ne := c.epochFits
    rw [k.counters.1] at ne
    have big := (epochOf s (role s arr)).toNat_lt
    have ne' : (epochOf s (role s arr)).toNat ≠ 2 ^ 64 - 1 := fun x => ne (UInt64.toNat_inj.mp x)
    rw [z, UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by change _ + 1 < 2 ^ 64; omega)
  · have z : unpaid t (role s arr 1) = unpaid s (role s arr 1) + g.pay := by
      refine (word (q := Pool.settledUnpaid) (by decide)).trans ?_
      rw [other_word _ p1 (by decide) (by decide) (by decide), other_word _ p1 (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same, base (by unfold Calm; decide)]; rfl
    have f := c.unpaidFits
    rw [k.counters.2] at f
    rw [z, UInt64.toNat_add]
    exact Nat.mod_eq_of_lt f
  · refine (word (q := q) cq.1).trans ?_
    rw [other_word _ p1 (by decide) cq.1 (by omega), other_word _ p1 (by decide) cq.1 (by omega), other_word _ p1 (by decide) cq.1 (by omega)]
    exact base cq

/-- **The release escrow covers what is unpaid.** The program compares the increase of the escrow's balance with the payment
    modulo 2^64. If the sum of balance and payment is below 2^64, which is a premise here, the balance rises by exactly the
    payment as natural numbers, and an escrow that covered the unpaid amount at the entry covers it at the exit. -/
theorem settling_keeps_covered (h : Accepted room s t arr data program) (sum : (held s (role s arr 14)).toNat + (setAside t (role s arr)).toNat < 2 ^ 64)
    (covered : Covered s (role s arr 1) (role s arr 14)) :
    (held t (role s arr 14)).toNat = (held s (role s arr 14)).toNat + (setAside t (role s arr)).toNat ∧ Covered t (role s arr 1) (role s arr 14) := by
  have b := (settling_books h).2.2.2.1
  obtain ⟨g, e, -, -, k⟩ := h.outcome
  have z : (held t (role s arr 14)).toNat = (held s (role s arr 14)).toNat + (setAside t (role s arr)).toNat := by
    rw [k.gain, e, UInt64.toNat_add]
    exact Nat.mod_eq_of_lt sum
  unfold Covered at covered ⊢
  exact ⟨z, by omega⟩

/-- **Other accounts.** An account other than the pool satisfying the spacing condition retains `Same` if, when listed, its key
    differs from all seven potentially writable keys: its header, except the lamports, and the first 4,104 bytes of its
    data. This covers other pools, lots, requests and epoch records that meet these conditions. -/
theorem settling_keeps_other (h : Accepted room s t arr data program) {x : UInt64} (ax : Account x) (beside : ∀ i : UInt64, i.toNat < 17 → Beside room (role s arr i) x)
    (other : x ≠ role s arr 1)
    (keys : (∃ i : UInt64, i.toNat < 17 ∧ x = role s arr i) → ∀ j ∈ [0, 3, 4, 7, 9, 14, 15], readPubkey s (x + 8) ≠ readPubkey s (role s arr j + 8)) : Same x s t := by
  obtain ⟨g, -, -, -, k⟩ := h.outcome
  have p1 := h.input.acc 1 (by decide)
  refine Same.trans (fun y m => ?_) (k.spares x ax beside keys)
  have far := inside_far (beside 1 (by decide)).1 other m
  unfold settledAs
  rw [write_far _ p1 (by decide) far, write_far _ p1 (by decide) far, write_far _ p1 (by decide) far]
  exact afterFees_far s g p1 far

/-- The figures of the model's state `x` are those that the program reads in `m`, with the pending profit `profit`. -/
structure Figures (x : LpModel.State) (m : SvmState) (a : UInt64 → UInt64) (profit : UInt64) : Prop where
  supply : x.supply = (supplyOf m a).toNat
  locked : x.locked = (lockedOf m a).toNat
  free : x.free = (capitalOf m (a 4)).toNat
  margin : x.margin = (marginOf m a).toNat
  initial : x.initial = (initialOf m a).toNat
  profit_ : x.profit = profit.toNat
  unpaid_ : x.unpaid = (unpaid m (a 1)).toNat
  epoch : x.epoch = (epochOf m a).toNat

/-- **The payment is the model's.** The steps of this run up to the reading of the values lead from `s` to `m`, and the values
    read there lie at `v` in `z`. Every model state that matches the `Figures` of `m`, with the pending profit read, settles for
    the recorded payment and matches the four stated exit figures. The release escrow of the model rises by the same payment. -/
theorem settling_model (h : Accepted room s t arr data program) : let a := role s arr
    ∃ m v z, (∃ x, started arr program s = .ok x m) ∧ valuing (arr + 8) m = .ok v z ∧
      Pending s m (arr + 8) (z.readU64 (v + PoolVal.profit)) ∧ lockedOf m a = lockedOf s a ∧ supplyOf m a = supplyOf s a ∧ epochOf m a = epochOf s a ∧
      unpaid m (a 1) = unpaid s (a 1) ∧ ∀ x : LpModel.State, Figures x m a (z.readU64 (v + PoolVal.profit)) → LpModel.cohortPayment x = (setAside t a).toNat ∧
        ∃ y, LpModel.settleCohort x = some y ∧ y.free = (capitalOf t (a 4)).toNat ∧ y.locked = (lockedOf t a).toNat ∧ y.epoch = (epochOf t a).toNat ∧
          y.unpaid = (unpaid t (a 1)).toNat ∧ y.releaseEscrow = x.releaseEscrow + (setAside t a).toNat := by
  have b := settling_books h
  obtain ⟨g, e, c, ⟨v, z, tr⟩, k⟩ := h.outcome
  have none' := tr.rounds
  refine ⟨g.values, v, z, tr.reached, tr.read, tr.pending, k.shares.1, k.shares.2, k.counters.1, k.counters.2, fun x f => ?_⟩
  have ne := c.some_
  rw [← k.shares.1] at ne
  have pos : 0 < (lockedOf g.values (role s arr)).toNat := Nat.pos_of_ne_zero fun z => ne (UInt64.toNat_inj.mp z)
  have tot : (supplyOf g.values (role s arr) + lockedOf g.values (role s arr)).toNat = x.total := by
    rw [UInt64.toNat_add, LpModel.State.total, f.supply, f.locked]; exact Nat.mod_eq_of_lt c.totalFits
  have eq : (capitalOf g.values (role s arr 4) + marginOf g.values (role s arr)).toNat = x.equity := by
    rw [UInt64.toNat_add, LpModel.State.equity, f.free, f.margin]; exact Nat.mod_eq_of_lt c.equityFits
  have size : (lockedOf g.values (role s arr)).toNat ≤ (supplyOf g.values (role s arr) + lockedOf g.values (role s arr)).toNat := by
    rw [tot, LpModel.State.total, f.locked]; omega
  have pay : LpModel.cohortPayment x = (setAside t (role s arr)).toNat := by
    rw [← e, c.pay, LpModel.share_exact _ _ _ (by omega) size, eq, tot, ← f.locked]; rfl
  have zero : x.locked * x.profit / x.total = 0 := by
    have z := congrArg UInt64.toNat none'
    rw [LpModel.share_exact _ _ _ (by omega) size, tot, ← f.locked, ← f.profit_] at z
    exact z
  have least : LpModel.cohortPayment x ≤ x.quote := by
    have z := UInt64.le_iff_toNat_le.mp c.least
    rw [LpModel.available_exact, eq, ← f.free, ← f.initial, e, ← pay] at z
    exact z
  refine ⟨pay, _, ite_eq_left ⟨by rw [f.locked]; exact pos, zero, least⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show x.free - LpModel.cohortPayment x = _
    have z := k.capital
    rw [pay, f.free, ← z, e]; omega
  · rw [b.2.1]; rfl
  · show x.epoch + 1 = _
    rw [b.2.2.1, f.epoch, k.counters.1]
  · show x.unpaid + LpModel.cohortPayment x = _
    rw [b.2.2.2.1, f.unpaid_, k.counters.2, pay]
  · show x.releaseEscrow + LpModel.cohortPayment x = _
    rw [pay]
end

end PerpUpG0004.LpCohortSettled
