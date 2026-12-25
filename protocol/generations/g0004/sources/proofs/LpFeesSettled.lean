/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A whole fee settlement, `Wrapper.settleFees`: the orders to Core in their sequence and with their amounts, what an accepted
  run has checked, what it books in the pool, and what stays as it was. Nothing is assumed about what Core writes, except
  where a statement names `Within` or `RunFits`: there the calls write data only within the room of an account.
-/
import PerpUpG0004.LpFeeCalls
import PerpUpG0004.LpRuns

set_option autoImplicit false

namespace PerpUpG0004.LpFeesSettled

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpSteps
open PerpUpG0004.LpFeeCalls PerpUpG0004.LpCollected
open PerpUpG0004.CallRules (KeyApart AddressOf Fenced address_same makes_other)
open PerpUpG0004.CallFrame (Within within_guarded RunFits Fitting Beside Same)

instance (a : UInt64) : Silent (ownedByCore a) := by silent [ownedByCore]
instance (a p : UInt64) : Silent (marketStatus a p) := by silent [marketStatus]
instance (a p : UInt64) : Silent (knownMarket a p) := by silent [knownMarket]
instance (a : UInt64) : Silent (checkFeeAccounts a) := by silent [checkFeeAccounts]
instance (f a : UInt64) : Silent (raise f a) := by silent [raise]
instance (p a : UInt64) : Silent (creditTreasury p a) := by silent [creditTreasury]

instance (p a b c d : UInt64) : Reads (keyIs p a b c d) := by only_reads [keyIs]
instance (a : UInt64) : Reads (ownedByCore a) := by only_reads [ownedByCore]
instance (a p : UInt64) : Reads (marketStatus a p) := by only_reads [marketStatus]
instance (a p : UInt64) : Reads (knownMarket a p) := by only_reads [knownMarket]

/-! ### The sequence -/

/-- The status that `knownMarket` reads for the pool with data at `p`; a refused read counts as malformed. -/
def statusOf (market p : UInt64) (s : SvmState) : UInt64 :=
  match knownMarket market p s with
  | .ok v _ => v
  | .err _ _ => marketMalformed

theorem status_guard (market p : UInt64) (Q : Calls) (s : SvmState) : statusOf market p (guarded Q s) = statusOf market p s := by
  have e : knownMarket market p (guarded Q s) = _ := (quiet (knownMarket market p) s).1 _
  unfold statusOf
  rw [e]
  cases knownMarket market p s <;> rfl

/-- The deposit of the pool's part `lp` of `reward`: `lpFee` with the carry that the pool records at the call. -/
def LpOrder (P : UInt64 → UInt64) (p reward lp : UInt64) : Calls := fun m i =>
  Placed (deposits P (P Blk.feeEscrow) lp) m i ∧ lp = lpFee reward (memReadU64 m (p + Pool.feeCarry))

/-- The withdrawal of `buffer`: the market was resolved, and it is the whole buffer that the market records at the call. -/
def BufferOrder (P : UInt64 → UInt64) (status buffer : UInt64) : Calls := fun m i =>
  Placed (payouts P (P Blk.pool) 25 buffer) m i ∧ status = 2 ∧ buffer = memReadU64 m (P Blk.market + 88 + Mkt.buffer)

/-- The orders of a settlement: the payout of the reward and the deposit of the pool's part, then the payout and the deposit
    of the buffer. An amount of zero is no order. -/
def settlement (P : UInt64 → UInt64) (p status reward lp buffer : UInt64) : List Calls :=
  (if reward = 0 then [] else [Placed (payouts P (P Blk.reward) 21 reward)]) ++
    ((if lp = 0 then [] else [LpOrder P p reward lp]) ++
      (if buffer = 0 then [] else [BufferOrder P status buffer, Placed (deposits P (P Blk.feeEscrow) buffer)]))

/-! ### The four steps, each with its call and its check -/

def capitalOf (s : SvmState) (portfolio : UInt64) : UInt64 := s.readU64 (portfolio + 88 + Pfl.capital)

structure Claimed (P : UInt64 → UInt64) (reward : UInt64) (s t : SvmState) : Prop where
  sent : Sent 776 (payouts P (P Blk.reward) 21 reward) s t
  gain : held t (P Blk.feeEscrow) - held s (P Blk.feeEscrow) = reward
  empty : t.readU64 (P Blk.market + 88 + Mkt.rewardAccrued) = 0

structure Deposited (P : UInt64 → UInt64) (amount : UInt64) (s t : SvmState) : Prop where
  sent : Sent 776 (deposits P (P Blk.feeEscrow) amount) s t
  gave : held s (P Blk.feeEscrow) - held t (P Blk.feeEscrow) = amount
  got : capitalOf t (P Blk.portfolio) - capitalOf s (P Blk.portfolio) = amount

structure Returned (P : UInt64 → UInt64) (buffer : UInt64) (s t : SvmState) : Prop where
  sent : Sent 776 (payouts P (P Blk.pool) 25 buffer) s t
  gain : held t (P Blk.feeEscrow) - held s (P Blk.feeEscrow) = buffer
  empty : t.readU64 (P Blk.market + 88 + Mkt.buffer) = 0

theorem Runs.imp {α : Type} {l : List Calls} {P Q : SvmState → Prop} {f : SolanaM α} {s : SvmState} (h : Runs l P f s) (q : ∀ t, P t → Q t) : Runs l Q f s :=
  ⟨h.1, fun a t r => q t (h.2 a t r)⟩

section
variable {block : UInt64} {s : SvmState} {P : UInt64 → UInt64}

theorem collect_runs {reward : UInt64} (b : Block s block) (room : 776 ≤ s.stackSp.toNat) (hP : ∀ i : UInt64, i.toNat < 13 → s.readU64 (block + 8 * i) = P i) :
    Runs (if reward = 0 then [] else [Placed (payouts P (P Blk.reward) 21 reward)]) (fun t => reward = 0 ∧ t = s ∨ reward ≠ 0 ∧ Claimed P reward s t)
      (collectReward block reward) s := by
  by_cases z : reward = 0
  · subst z
    unfold collectReward
    rw [ite_eq_left (show ((0 : UInt64) == 0) = true from rfl)]
    exact .done fun _ t h => .inl ⟨rfl, (pure_ok.mp h).2⟩
  have order := claim_runs (amount := reward) b room
  simp only at order
  rw [payouts_same hP, show acct s block Blk.reward = _ from hP _ (by decide)] at order
  rw [ite_eq_right z]
  refine ⟨?_, fun _ t run => .inr ?_⟩
  · refine (?_ : Runs _ (fun _ => True) _ _).1
    unfold collectReward
    rw [ite_eq_right (by simpa using z)]
    refine .next fun _ _ h => ?_
    obtain ⟨rfl, e⟩ := LpRuns.dataAt_ok h
    obtain rfl := e.symm
    refine next_acc <| next_balance ?_
    rw [← List.append_nil [_]]
    exact .part order.1 fun _ _ _ => .done fun _ _ _ => trivial
  · obtain ⟨called, gain, empty⟩ := LpRuns.collected_ok run z
    have e6 : s.readU64 (block + 8 * Blk.feeEscrow) = _ := hP _ (by decide)
    have e2 : s.readU64 (block + 8 * Blk.market) = _ := hP _ (by decide)
    rw [LpRuns.escrowIn, e6] at gain
    rw [LpRuns.marketData, e2] at empty
    exact ⟨z, order.2 _ _ called, gain, empty⟩

theorem escrowed_runs {amount : UInt64} {c : Calls} (b : Block s block) (room : 776 ≤ s.stackSp.toNat)
    (hP : ∀ i : UInt64, i.toNat < 13 → s.readU64 (block + 8 * i) = P i)
    (seen : ∀ m i, Unwritten s m → Placed (deposits P (P Blk.feeEscrow) amount) m i → c m i) :
    Runs (if amount = 0 then [] else [c]) (fun t => amount = 0 ∧ t = s ∨ Deposited P amount s t) (depositEscrowed block amount) s := by
  by_cases z : amount = 0
  · subst z
    unfold depositEscrowed
    rw [ite_eq_left (show ((0 : UInt64) == 0) = true from rfl)]
    exact .done fun _ t h => .inl ⟨rfl, (pure_ok.mp h).2⟩
  have e6 : s.readU64 (block + 8 * Blk.feeEscrow) = _ := hP _ (by decide)
  have e3 : s.readU64 (block + 8 * Blk.portfolio) = _ := hP _ (by decide)
  have order := deposit_runs (tokens := P Blk.feeEscrow) (amount := amount) (c := c) b (by rw [← e6]; exact b.acc _ (by decide)) room
    (by rw [deposits_same hP]; exact seen)
  rw [deposits_same hP] at order
  rw [ite_eq_right z]
  refine ⟨?_, fun _ t run => .inr ?_⟩
  · refine (?_ : Runs _ (fun _ => True) _ _).1
    unfold depositEscrowed
    rw [ite_eq_right (by simpa using z)]
    refine next_acc <| next_acc <| next_balance <| next_load64 ?_
    rw [e6, ← List.append_nil [c]]
    exact .part order.1 fun _ _ _ => .done fun _ _ _ => trivial
  · obtain ⟨called, gave, got⟩ := LpRuns.deposited_ok run z
    rw [e6] at called
    rw [LpRuns.escrowIn, e6] at gave
    rw [LpRuns.capitalIn, e3] at got
    exact ⟨order.2 _ _ called, gave, got⟩

theorem take_runs {status buffer : UInt64} (b : Block s block) (room : 1552 ≤ s.stackSp.toNat)
    (hP : ∀ i : UInt64, i.toNat < 13 → s.readU64 (block + 8 * i) = P i) (due : bufferDue status (s.readU64 (P Blk.market + 88 + Mkt.buffer)) = buffer) :
    Runs (if buffer = 0 then [] else [BufferOrder P status buffer, Placed (deposits P (P Blk.feeEscrow) buffer)])
      (fun t => buffer = 0 ∧ t = s ∨ status = 2 ∧ buffer ≠ 0 ∧ ∃ u, Returned P buffer s u ∧ Deposited P buffer u t) (takeBuffer block status) s := by
  have e6 : s.readU64 (block + 8 * Blk.feeEscrow) = _ := hP _ (by decide)
  have e2 : s.readU64 (block + 8 * Blk.market) = _ := hP _ (by decide)
  have e0 : acct s block Blk.pool = _ := hP _ (by decide)
  have mk := b.acc Blk.market (by decide)
  rw [show acct s block Blk.market = _ from e2] at mk
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := b.low; have h2 := b.high
  unfold takeBuffer
  refine .next fun _ _ h => ?_
  obtain ⟨rfl, e⟩ := LpRuns.dataAt_ok h
  obtain rfl := e.symm
  refine next_load64 ?_
  rw [e2, show bufferDue status (s.readU64 (AccountView.dataPtr (P Blk.market) + Mkt.buffer)) = buffer from due]
  by_cases z : buffer = 0
  · subst z
    dsimp only
    rw [ite_eq_left (show ((0 : UInt64) == 0) = true from rfl)]
    exact .done fun _ t h => .inl ⟨rfl, (pure_ok.mp h).2⟩
  rw [ite_eq_right z, ite_eq_right (show ¬ (buffer == 0) = true by simpa using z)]
  have two : status = 2 := Classical.byContradiction fun n => z (by rw [← due]; simp [bufferDue, n])
  have whole : buffer = s.readU64 (P Blk.market + 88 + Mkt.buffer) := by rw [← due]; simp [bufferDue, two]
  have order := withdraw_runs (amount := buffer) (c := BufferOrder P status buffer) b (by omega) (fun m i same p => by
    rw [payouts_same hP, e0] at p
    refine ⟨p, two, whole.trans ?_⟩
    have f := field_high (o := Mkt.buffer) mk (by decide)
    exact (read64_same (s := s) (t := { s with mem := m }) (by omega) fun a x _ => same a (by omega)).symm)
  rw [payouts_same hP, e0] at order
  refine next_acc <| next_balance ?_
  rw [e6, show [BufferOrder P status buffer, Placed (deposits P (P Blk.feeEscrow) buffer)] = [BufferOrder P status buffer] ++ [Placed (deposits P (P Blk.feeEscrow) buffer)] from rfl]
  refine .part order.1 fun _ u e => next_balance <| next_load64 <| next_require fun good => ?_
  have sent := order.2 _ _ e
  rw [Bool.and_eq_true] at good
  have hu (i : UInt64) (l : i.toNat < 13) : u.readU64 (block + 8 * i) = P i := (b.same sent.ran l).trans (hP i l)
  have rest := escrowed_runs (amount := buffer) (b.keep sent.ran) (by have := sent.ran.room; omega) hu (fun _ _ _ p => p)
  rw [ite_eq_right z] at rest
  refine Runs.imp rest fun t h => .inr ⟨two, z, u, ⟨sent, eq_of_beq good.1, eq_of_beq good.2⟩, ?_⟩
  rcases h with ⟨no, -⟩ | h
  · exact absurd no z
  · exact h
end

/-! ### The booking -/

/-- `s` with the three words of the pool that a settlement of `reward` changes: the treasury's part is added to what the pool
    holds for it and to its lifetime total, and the carry is the next one. The words are 64-bit words, so a sum that does
    not fit is one modulo 2^64. -/
def booked (s : SvmState) (pool reward : UInt64) : SvmState :=
  let carry := s.readU64 (pool + 88 + Pool.feeCarry)
  let part := treasuryFee reward carry
  ((s.writeU64 (pool + 88 + Pool.treasuryHeld) (s.readU64 (pool + 88 + Pool.treasuryHeld) + part)).writeU64 (pool + 88 + Pool.treasuryAccrued)
    (s.readU64 (pool + 88 + Pool.treasuryAccrued) + part)).writeU64 (pool + 88 + Pool.feeCarry) (nextCarry reward carry)

theorem field_at {x o : UInt64} (a : Account x) (l : o.toNat ≤ 4096) : (x + 88 + o).toNat = x.toNat + 88 + o.toNat := by
  have big := a.2
  have e1 : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  rw [plus (by omega), e1]

/-- A write to one word of an account's data leaves the other words of its data. -/
theorem other_word (s : SvmState) {x o q v : UInt64} (a : Account x) (l : o.toNat ≤ 4096) (m : q.toNat ≤ 4096) (d : q.toNat + 8 ≤ o.toNat ∨ o.toNat + 8 ≤ q.toNat) :
    (s.writeU64 (x + 88 + o) v).readU64 (x + 88 + q) = s.readU64 (x + 88 + q) := by
  have big := a.2
  have e1 := field_at a l; have e2 := field_at a m
  exact (wrote64 s (by omega)).r64 (by omega) (by omega)

/-- It leaves the header, and every other account. -/
theorem write_far (s : SvmState) {x o v y : UInt64} (a : Account x) (l : o.toNat ≤ 4096) (d : y.toNat < x.toNat + 88 ∨ x.toNat + 10328 ≤ y.toNat) :
    (s.writeU64 (x + 88 + o) v).mem y = s.mem y := by
  have big := a.2
  have e := field_at a l
  exact (wrote64 s (by omega)).mem y (by omega)

theorem inside_far {x y a : UInt64} (d : Aside x y) (n : y ≠ x) (h : Inside y a) : a.toNat < x.toNat + 88 ∨ x.toNat + 10328 ≤ a.toNat := by
  have h1 := h.1; have h2 := h.2.1
  rcases d with e | d | d
  · exact absurd e.symm n
  · omega
  · omega

theorem address_far {x y a : UInt64} (d : Aside x y) (h : AddressOf y a) : a.toNat < x.toNat + 88 ∨ x.toNat + 10328 ≤ a.toNat := by
  have h1 := h.1; have h2 := h.2
  rcases d with e | d | d
  · subst e; omega
  · omega
  · omega

/-- What the credit to the treasury has checked and written. -/
def credited (s : SvmState) (pool part : UInt64) : SvmState :=
  (s.writeU64 (pool + 88 + Pool.treasuryHeld) (s.readU64 (pool + 88 + Pool.treasuryHeld) + part)).writeU64 (pool + 88 + Pool.treasuryAccrued)
    (s.readU64 (pool + 88 + Pool.treasuryAccrued) + part)

theorem credit_ok {pool part : UInt64} {u : Unit} {s t : SvmState} (a : Account pool) (h : creditTreasury (pool + 88) part s = .ok u t) :
    (s.readU64 (pool + 88 + Pool.treasuryHeld)).toNat + part.toNat < 2 ^ 64 ∧ t = credited s pool part := by
  steps [creditTreasury, raise] at h
  obtain ⟨good, rfl⟩ := h
  rw [LpModel.held_exact] at good
  refine ⟨of_decide_eq_true good, ?_⟩
  unfold credited
  rw [other_word s a (by decide) (by decide) (by decide)]

theorem credited_word (s : SvmState) {pool part q : UInt64} (a : Account pool) (m : q.toNat ≤ 4096)
    (d : (q.toNat + 8 ≤ Pool.treasuryHeld.toNat ∨ Pool.treasuryHeld.toNat + 8 ≤ q.toNat) ∧ (q.toNat + 8 ≤ Pool.treasuryAccrued.toNat ∨ Pool.treasuryAccrued.toNat + 8 ≤ q.toNat)) :
    (credited s pool part).readU64 (pool + 88 + q) = s.readU64 (pool + 88 + q) := by
  unfold credited
  rw [other_word _ a (by decide) m d.2, other_word _ a (by decide) m d.1]

theorem credited_far (s : SvmState) {pool part y : UInt64} (a : Account pool) (d : y.toNat < pool.toNat + 88 ∨ pool.toNat + 10328 ≤ y.toNat) :
    (credited s pool part).mem y = s.mem y := by
  unfold credited
  rw [write_far _ a (by decide) d, write_far _ a (by decide) d]

theorem booked_far (s : SvmState) {pool reward y : UInt64} (a : Account pool) (d : y.toNat < pool.toNat + 88 ∨ pool.toNat + 10328 ≤ y.toNat) :
    (booked s pool reward).mem y = s.mem y :=
  (write_far _ a (by decide) d).trans (credited_far s a d)

/-- The words of the pool after the booking. -/
theorem booked_words (s : SvmState) {pool reward : UInt64} (a : Account pool) :
    let carry := s.readU64 (pool + 88 + Pool.feeCarry)
    let part := treasuryFee reward carry
    let t := booked s pool reward
    t.readU64 (pool + 88 + Pool.treasuryHeld) = s.readU64 (pool + 88 + Pool.treasuryHeld) + part ∧
      t.readU64 (pool + 88 + Pool.treasuryAccrued) = s.readU64 (pool + 88 + Pool.treasuryAccrued) + part ∧
      t.readU64 (pool + 88 + Pool.feeCarry) = nextCarry reward carry ∧
      ∀ q : UInt64, q.toNat ≤ 4096 → (q.toNat + 8 ≤ 496 ∨ 504 ≤ q.toNat) → (q.toNat + 8 ≤ 536 ∨ 544 ≤ q.toNat) → (q.toNat + 8 ≤ 624 ∨ 632 ≤ q.toNat) →
        t.readU64 (pool + 88 + q) = s.readU64 (pool + 88 + q) := by
  intro carry part t
  refine ⟨?_, ?_, SvmState.readU64_writeU64_same .., fun q m d1 d2 d3 => ?_⟩
  · exact (other_word _ a (by decide) (by decide) (by decide)).trans <| (other_word _ a (by decide) (by decide) (by decide)).trans (SvmState.readU64_writeU64_same ..)
  · exact (other_word _ a (by decide) (by decide) (by decide)).trans (SvmState.readU64_writeU64_same ..)
  · exact (other_word _ a (o := Pool.feeCarry) (by decide) m d1).trans (credited_word s a m ⟨d3, d2⟩)

/-! ### A whole settlement -/

/-- The premises about the accounts of the block that no check of `settleFees` gives: they lie beside each other, and the
    keys of the pool, the market and the portfolio are none of the keys that an order names as writable, other than their own. -/
structure Distinct (room : UInt64 → Nat) (s : SvmState) (block : UInt64) : Prop where
  beside : ∀ i ∈ used, ∀ j ∈ used, Beside room (acct s block i) (acct s block j)
  pool : KeyApart s block Blk.pool [Blk.market, Blk.portfolio, Blk.feeEscrow, Blk.vault]
  market : KeyApart s block Blk.market [Blk.portfolio, Blk.feeEscrow, Blk.vault]
  portfolio : KeyApart s block Blk.portfolio [Blk.market, Blk.feeEscrow, Blk.vault]

/-- What an accepted run has checked, whatever Core did. -/
structure Checked (s t : SvmState) (P : UInt64 → UInt64) (status reward lp buffer : UInt64) : Prop where
  ran : Ran 3104 s t
  known : status ≠ marketMalformed
  recipient : readPubkey s (P Blk.market + 88 + Mkt.rewardRecipient) = readPubkey s (P Blk.reward + 8)
  /-- The fee escrow is a quote account that the key of the pool controls. -/
  escrow : readPubkey s (P Blk.feeEscrow + 40) = tokenProgram ∧ s.readU64 (P Blk.feeEscrow + 80) = tokenSize ∧
    readPubkey s (P Blk.feeEscrow + 88) = readPubkey s (P Blk.quote + 8) ∧ readPubkey s (P Blk.feeEscrow + 88 + Tok.owner) = readPubkey s (P Blk.pool + 8)
  /-- What the pool holds for the treasury and the treasury's part have a sum below 2^64. -/
  fits : (s.readU64 (P Blk.pool + 88 + Pool.treasuryHeld)).toNat + (treasuryFee reward (s.readU64 (P Blk.pool + 88 + Pool.feeCarry))).toNat < 2 ^ 64
  resolved : buffer ≠ 0 → status = 2
  /-- If pool and fee escrow are two accounts, the balance of the fee escrow is the one before plus `reward` less `lp`,
      modulo 2^64. -/
  balance : P Blk.feeEscrow ≠ P Blk.pool → held t (P Blk.feeEscrow) = held s (P Blk.feeEscrow) + reward - lp

/-- What holds besides, if the calls write data only within `room` and the accounts are `Distinct`. -/
structure Booked (room : UInt64 → Nat) (s t : SvmState) (P : UInt64 → UInt64) (status reward lp buffer : UInt64) : Prop where
  /-- The pool's part is computed with the carry that the pool had at the entry. -/
  part : lp = lpFee reward (s.readU64 (P Blk.pool + 88 + Pool.feeCarry))
  /-- Every account beside those of the block ends as `booked` has it: the pool with its three words, any other as it was. If the
      block names it, its key must be none of the four that an order names as writable. -/
  spares : ∀ x : UInt64, Account x → (∀ i ∈ used, Beside room (P i) x) →
    (x ∈ used.map P → ∀ j ∈ [Blk.market, Blk.portfolio, Blk.feeEscrow, Blk.vault], readPubkey s (x + 8) ≠ readPubkey s (P j + 8)) →
    Same x (booked s (P Blk.pool) reward) t
  /-- The addresses of the block's accounts are as they were. -/
  names : ∀ i ∈ used, readPubkey t (P i + 8) = readPubkey s (P i + 8)
  capital : capitalOf t (P Blk.portfolio) = capitalOf s (P Blk.portfolio) + lp + buffer
  rewardGone : buffer = 0 → t.readU64 (P Blk.market + 88 + Mkt.rewardAccrued) = 0
  bufferGone : status = 2 → t.readU64 (P Blk.market + 88 + Mkt.buffer) = 0
  /-- Without a reward the amount due from the buffer is `bufferDue` of the status and the buffer at the entry. -/
  bufferRead : reward = 0 → buffer = bufferDue status (s.readU64 (P Blk.market + 88 + Mkt.buffer))

/-- The called programs and the addresses are still those of `s`. -/
structure Track (s : SvmState) (P : UInt64 → UInt64) (q : SvmState) : Prop where
  handler : q.cpiHandler = s.cpiHandler
  names : ∀ i ∈ used, readPubkey q (P i + 8) = readPubkey s (P i + 8)

theorem deposit_from {P : UInt64 → UInt64} {amount : UInt64} : ∀ a ∈ (deposits P (P Blk.feeEscrow) amount).accounts, ∃ i ∈ used, a.1 = P i := by
  intro a m
  simp only [deposits, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Blk.dex, by decide, rfl⟩
  · exact ⟨Blk.portfolio, by decide, rfl⟩
  · exact ⟨Blk.pool, by decide, rfl⟩
  · exact ⟨Blk.feeEscrow, by decide, rfl⟩
  · exact ⟨Blk.quote, by decide, rfl⟩
  · exact ⟨Blk.vault, by decide, rfl⟩
  · exact ⟨Blk.token, by decide, rfl⟩

theorem payout_from {P : UInt64 → UInt64} {k amount : UInt64} {op : UInt8} (hk : k ∈ used) : ∀ a ∈ (payouts P (P k) op amount).accounts, ∃ i ∈ used, a.1 = P i := by
  intro a m
  simp only [payouts, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Blk.dex, by decide, rfl⟩
  · exact ⟨Blk.market, by decide, rfl⟩
  · exact ⟨k, hk, rfl⟩
  · exact ⟨Blk.feeEscrow, by decide, rfl⟩
  · exact ⟨Blk.quote, by decide, rfl⟩
  · exact ⟨Blk.vault, by decide, rfl⟩
  · exact ⟨Blk.token, by decide, rfl⟩

theorem deposit_written {P : UInt64 → UInt64} {amount y : UInt64} (h : Written (deposits P (P Blk.feeEscrow) amount) y) :
    ∃ j ∈ [Blk.portfolio, Blk.feeEscrow, Blk.vault], y = P j := by
  obtain ⟨a, m, w, rfl⟩ := h
  simp only [deposits, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl w
  · exact ⟨Blk.portfolio, by decide, rfl⟩
  · exact absurd rfl w
  · exact ⟨Blk.feeEscrow, by decide, rfl⟩
  · exact absurd rfl w
  · exact ⟨Blk.vault, by decide, rfl⟩
  · exact absurd rfl w

theorem payout_written {P : UInt64 → UInt64} {k amount y : UInt64} {op : UInt8} (h : Written (payouts P (P k) op amount) y) :
    ∃ j ∈ [Blk.market, Blk.feeEscrow, Blk.vault], y = P j := by
  obtain ⟨a, m, w, rfl⟩ := h
  simp only [payouts, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl w
  · exact ⟨Blk.market, by decide, rfl⟩
  · exact absurd rfl w
  · exact ⟨Blk.feeEscrow, by decide, rfl⟩
  · exact absurd rfl w
  · exact ⟨Blk.vault, by decide, rfl⟩
  · exact absurd rfl w

theorem pay_four : ∀ j ∈ [Blk.market, Blk.feeEscrow, Blk.vault], j ∈ [Blk.market, Blk.portfolio, Blk.feeEscrow, Blk.vault] := by
  intro j m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl <;> decide
theorem put_four : ∀ j ∈ [Blk.portfolio, Blk.feeEscrow, Blk.vault], j ∈ [Blk.market, Blk.portfolio, Blk.feeEscrow, Blk.vault] :=
  fun _ m => List.mem_cons_of_mem _ m
theorem four_used : ∀ j ∈ [Blk.market, Blk.portfolio, Blk.feeEscrow, Blk.vault], j ∈ used := by
  intro j m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl <;> decide

section
variable {s q t : SvmState} {P : UInt64 → UInt64} {room : UInt64 → Nat} {o : Order}

theorem Track.sent (k : Track s P q) (h : Sent 776 o q t) (sub : ∀ a ∈ o.accounts, ∃ i ∈ used, a.1 = P i) (within : Within room s)
    (acc : ∀ i ∈ used, Account (P i)) (beside : ∀ i ∈ used, ∀ j ∈ used, Beside room (P i) (P j)) : Track s P t := by
  have fence : Fenced (fun y => ∃ i ∈ used, y = P i) q :=
    ⟨room, by rintro _ _ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩; exact beside i hi j hj, within.of k.handler⟩
  obtain ⟨-, same⟩ := h.steady _ sub fence
  exact ⟨h.handler.trans k.handler, fun i m => (address_same (acc i m) (same _ ⟨i, m, rfl⟩ (acc i m))).trans (k.names i m)⟩

/-- One order leaves the account at `x` alone. The keys are compared as they were at the entry of the settlement. -/
theorem Track.spared (k : Track s P q) (h : Sent 776 o q t) (sub : ∀ a ∈ o.accounts, ∃ i ∈ used, a.1 = P i) (js : List UInt64) (small : ∀ j ∈ js, j ∈ used)
    (writes : ∀ y, Written o y → ∃ j ∈ js, y = P j) (within : Within room s) {x : UInt64} (ax : Account x) (beside : ∀ i ∈ used, Beside room (P i) x)
    (keys : x ∈ used.map P → ∀ j ∈ js, readPubkey s (x + 8) ≠ readPubkey s (P j + 8)) : Same x q t := by
  refine h.frames room x (within.of k.handler) ax (fun y m => ?_) fun m y w => ?_
  · obtain ⟨a, m1, rfl⟩ := List.mem_map.mp m
    obtain ⟨i, hi, e⟩ := sub a m1
    rw [e]; exact beside i hi
  · obtain ⟨a, m1, e⟩ := List.mem_map.mp m
    obtain ⟨i, hi, e'⟩ := sub a m1
    obtain ⟨j, hj, rfl⟩ := writes y w
    have ex : x = P i := e.symm.trans e'
    rw [k.names j (small j hj), ex, k.names i hi, ← ex]
    exact keys (List.mem_map.mpr ⟨i, hi, ex.symm⟩) j hj
end

theorem came {x y r : UInt64} (h : x - y = r) : x = y + r := by rw [← h, UInt64.add_comm, UInt64.sub_add_cancel]
theorem went {x y r : UInt64} (h : y - x = r) : x = y - r := by
  have a := x.toNat_lt; have b := y.toNat_lt
  apply UInt64.toNat_inj.mp
  rw [← h, UInt64.toNat_sub, UInt64.toNat_sub]
  omega
theorem through (x r : UInt64) : x + r - r = x := by
  have a := x.toNat_lt; have b := r.toNat_lt
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub, UInt64.toNat_add]
  omega

/-- The states of an accepted settlement: after the credit, `u` after the reward, `v` after the deposit, and `t`. -/
structure Stages (P : UInt64 → UInt64) (status reward lp buffer : UInt64) (s u v t : SvmState) : Prop where
  claimed : reward = 0 ∧ u = credited s (P Blk.pool) (treasuryFee reward (s.readU64 (P Blk.pool + 88 + Pool.feeCarry))) ∨
    reward ≠ 0 ∧ Claimed P reward (credited s (P Blk.pool) (treasuryFee reward (s.readU64 (P Blk.pool + 88 + Pool.feeCarry)))) u
  amount : lp = lpFee reward (u.readU64 (P Blk.pool + 88 + Pool.feeCarry))
  deposited : lp = 0 ∧ v = u ∨ Deposited P lp u v
  due : bufferDue status ((v.writeU64 (P Blk.pool + 88 + Pool.feeCarry) (nextCarry reward (u.readU64 (P Blk.pool + 88 + Pool.feeCarry)))).readU64
    (P Blk.market + 88 + Mkt.buffer)) = buffer
  taken : let w := v.writeU64 (P Blk.pool + 88 + Pool.feeCarry) (nextCarry reward (u.readU64 (P Blk.pool + 88 + Pool.feeCarry)))
    buffer = 0 ∧ t = w ∨ status = 2 ∧ buffer ≠ 0 ∧ ∃ x, Returned P buffer w x ∧ Deposited P buffer x t

theorem steps_balance {P : UInt64 → UInt64} {status reward lp buffer : UInt64} {s u v t : SvmState} (h : Stages P status reward lp buffer s u v t)
    (acc : ∀ i ∈ used, Account (P i)) (d : Aside (P Blk.pool) (P Blk.feeEscrow)) (n : P Blk.feeEscrow ≠ P Blk.pool) :
    held t (P Blk.feeEscrow) = held s (P Blk.feeEscrow) + reward - lp := by
  have ap := acc Blk.pool (by decide); have ae := acc Blk.feeEscrow (by decide)
  have word {q r : SvmState} (e : ∀ y : UInt64, y.toNat < (P Blk.pool).toNat + 88 ∨ (P Blk.pool).toNat + 10328 ≤ y.toNat → r.mem y = q.mem y) :
      held r (P Blk.feeEscrow) = held q (P Blk.feeEscrow) :=
    Same.word (o := tokenAmount) (fun y m => e y (inside_far d n m)) ae (by decide)
  have h1 : held u (P Blk.feeEscrow) = held s (P Blk.feeEscrow) + reward := by
    rcases h.claimed with ⟨z, rfl⟩ | ⟨-, c⟩
    · rw [z, UInt64.add_zero]; exact word fun y m => credited_far s ap m
    · rw [came c.gain]; exact congrArg (· + reward) (word fun y m => credited_far s ap m)
  have h2 : held v (P Blk.feeEscrow) = held u (P Blk.feeEscrow) - lp := by
    rcases h.deposited with ⟨z, rfl⟩ | c
    · rw [z, UInt64.sub_zero]
    · exact went c.gave
  rw [← h1, ← h2]
  rcases h.taken with ⟨-, rfl⟩ | ⟨-, -, x, c1, c2⟩
  · exact word fun y m => write_far v ap (by decide) m
  · rw [went c2.gave, came c1.gain, through]; exact word fun y m => write_far v ap (by decide) m

theorem steps_booked {P : UInt64 → UInt64} {status reward lp buffer : UInt64} {s u v t : SvmState} {room : UInt64 → Nat}
    (h : Stages P status reward lp buffer s u v t) (hr : s.readU64 (P Blk.market + 88 + Mkt.rewardAccrued) = reward)
    (acc : ∀ i ∈ used, Account (P i)) (within : Within room s) (beside : ∀ i ∈ used, ∀ j ∈ used, Beside room (P i) (P j))
    (kp : ∀ j ∈ [Blk.market, Blk.portfolio, Blk.feeEscrow, Blk.vault], readPubkey s (P Blk.pool + 8) ≠ readPubkey s (P j + 8))
    (km : ∀ j ∈ [Blk.portfolio, Blk.feeEscrow, Blk.vault], readPubkey s (P Blk.market + 8) ≠ readPubkey s (P j + 8))
    (kf : ∀ j ∈ [Blk.market, Blk.feeEscrow, Blk.vault], readPubkey s (P Blk.portfolio + 8) ≠ readPubkey s (P j + 8)) :
    Booked room s t P status reward lp buffer := by
  have ap := acc Blk.pool (by decide); have am := acc Blk.market (by decide); have af := acc Blk.portfolio (by decide)
  obtain ⟨claimed, hlp, deposited, due, taken⟩ := h
  generalize ea : credited s (P Blk.pool) (treasuryFee reward (s.readU64 (P Blk.pool + 88 + Pool.feeCarry))) = a at claimed
  generalize ew : v.writeU64 (P Blk.pool + 88 + Pool.feeCarry) (nextCarry reward (u.readU64 (P Blk.pool + 88 + Pool.feeCarry))) = w at due taken
  have farA {y : UInt64} (m : y.toNat < (P Blk.pool).toNat + 88 ∨ (P Blk.pool).toNat + 10328 ≤ y.toNat) : a.mem y = s.mem y := by rw [← ea]; exact credited_far s ap m
  have farW {y : UInt64} (m : y.toNat < (P Blk.pool).toNat + 88 ∨ (P Blk.pool).toNat + 10328 ≤ y.toNat) : w.mem y = v.mem y := by rw [← ew]; exact write_far v ap (by decide) m
  have named {q r : SvmState} (e : ∀ {y : UInt64}, y.toNat < (P Blk.pool).toNat + 88 ∨ (P Blk.pool).toNat + 10328 ≤ y.toNat → r.mem y = q.mem y) (i : UInt64) (m : i ∈ used) :
      readPubkey r (P i + 8) = readPubkey q (P i + 8) := address_same (acc i m) fun y l => e (address_far (beside _ (by decide) i m).1 l)
  have ka : Track s P a := ⟨by rw [← ea]; rfl, named farA⟩
  have ku : Track s P u := by
    rcases claimed with ⟨-, rfl⟩ | ⟨-, c⟩
    · exact ka
    · exact ka.sent c.sent (payout_from (by decide)) within acc beside
  have kv : Track s P v := by
    rcases deposited with ⟨-, rfl⟩ | c
    · exact ku
    · exact ku.sent c.sent deposit_from within acc beside
  have kw : Track s P w := ⟨by rw [← ew]; exact kv.handler, fun i m => (named farW i m).trans (kv.names i m)⟩
  -- an account through the two halves
  have pays {q r : SvmState} {k amount : UInt64} {op : UInt8} (hk : k ∈ used) (tr : Track s P q) (c : Sent 776 (payouts P (P k) op amount) q r) {x : UInt64} (ax : Account x)
      (bx : ∀ i ∈ used, Beside room (P i) x) (keys : x ∈ used.map P → ∀ j ∈ [Blk.market, Blk.feeEscrow, Blk.vault], readPubkey s (x + 8) ≠ readPubkey s (P j + 8)) :
      Same x q r := tr.spared c (payout_from hk) _ (fun j m => four_used j (pay_four j m)) (fun _ => payout_written) within ax bx keys
  have puts {q r : SvmState} {amount : UInt64} (tr : Track s P q) (c : Sent 776 (deposits P (P Blk.feeEscrow) amount) q r) {x : UInt64} (ax : Account x)
      (bx : ∀ i ∈ used, Beside room (P i) x) (keys : x ∈ used.map P → ∀ j ∈ [Blk.portfolio, Blk.feeEscrow, Blk.vault], readPubkey s (x + 8) ≠ readPubkey s (P j + 8)) :
      Same x q r := tr.spared c deposit_from _ (fun j m => four_used j (put_four j m)) (fun _ => deposit_written) within ax bx keys
  have first {x : UInt64} (ax : Account x) (bx : ∀ i ∈ used, Beside room (P i) x)
      (keys : x ∈ used.map P → ∀ j ∈ [Blk.market, Blk.feeEscrow, Blk.vault], readPubkey s (x + 8) ≠ readPubkey s (P j + 8)) : Same x a u := by
    rcases claimed with ⟨-, rfl⟩ | ⟨-, c⟩
    · exact Same.refl x _
    · exact pays (by decide) ka c.sent ax bx keys
  have second {x : UInt64} (ax : Account x) (bx : ∀ i ∈ used, Beside room (P i) x)
      (keys : x ∈ used.map P → ∀ j ∈ [Blk.portfolio, Blk.feeEscrow, Blk.vault], readPubkey s (x + 8) ≠ readPubkey s (P j + 8)) : Same x u v := by
    rcases deposited with ⟨-, rfl⟩ | c
    · exact Same.refl x _
    · exact puts ku c.sent ax bx keys
  have pb (i : UInt64) (m : i ∈ used) := fun j l => beside j l i m
  have carry : u.readU64 (P Blk.pool + 88 + Pool.feeCarry) = s.readU64 (P Blk.pool + 88 + Pool.feeCarry) := by
    rw [(first ap (pb _ (by decide)) fun _ j m => kp j (pay_four j m)).word ap (by decide), ← ea]
    exact credited_word s ap (by decide) (by decide)
  have apart {x : UInt64} (i : UInt64) (hi : i ∈ used) (ne : P i ≠ P Blk.pool) {o : UInt64} (l : o.toNat ≤ 4096) :
      a.readU64 (P i + 88 + o) = s.readU64 (P i + 88 + o) ∧ w.readU64 (P i + 88 + o) = v.readU64 (P i + 88 + o) :=
    ⟨Same.word (fun y m => farA (inside_far (beside _ (by decide) i hi).1 ne m)) (acc i hi) l, Same.word (fun y m => farW (inside_far (beside _ (by decide) i hi).1 ne m)) (acc i hi) l⟩
  have nm : P Blk.market ≠ P Blk.pool := fun e => kp Blk.market (by decide) (by rw [e])
  have nf : P Blk.portfolio ≠ P Blk.pool := fun e => kp Blk.portfolio (by decide) (by rw [e])
  refine ⟨by rw [hlp, carry], fun x ax bx keys => ?_, ?_, ?_, fun z => ?_, fun two => ?_, fun z => ?_⟩
  · have k1 := fun (m : x ∈ used.map P) (j : UInt64) (l : j ∈ [Blk.market, Blk.feeEscrow, Blk.vault]) => keys m j (pay_four j l)
    have k2 := fun (m : x ∈ used.map P) (j : UInt64) (l : j ∈ [Blk.portfolio, Blk.feeEscrow, Blk.vault]) => keys m j (put_four j l)
    have half : Same x w t := by
      rcases taken with ⟨-, rfl⟩ | ⟨-, -, r, c1, c2⟩
      · exact Same.refl x _
      · exact (pays (by decide) kw c1.sent ax bx k1).trans (puts (kw.sent c1.sent (payout_from (by decide)) within acc beside) c2.sent ax bx k2)
    intro y m
    refine (half y m).trans ?_
    rw [← ew, carry]
    unfold booked
    refine write_same (((second ax bx k2) y m).trans (((first ax bx k1) y m).trans ?_))
    rw [← ea]; rfl
  · rcases taken with ⟨-, rfl⟩ | ⟨-, -, r, c1, c2⟩
    · exact kw.names
    · exact ((kw.sent c1.sent (payout_from (by decide)) within acc beside).sent c2.sent deposit_from within acc beside).names
  · have e1 : capitalOf u (P Blk.portfolio) = capitalOf s (P Blk.portfolio) :=
      ((first af (pb _ (by decide)) fun _ => kf).word af (by decide)).trans (apart (x := 0) _ (by decide) nf (by decide)).1
    have e2 : capitalOf v (P Blk.portfolio) = capitalOf u (P Blk.portfolio) + lp := by
      rcases deposited with ⟨z, rfl⟩ | c
      · rw [z, UInt64.add_zero]
      · exact came c.got
    have e3 : capitalOf w (P Blk.portfolio) = capitalOf v (P Blk.portfolio) := (apart (x := 0) _ (by decide) nf (by decide)).2
    rw [← e1, ← e2, ← e3]
    rcases taken with ⟨z, rfl⟩ | ⟨-, -, r, c1, c2⟩
    · rw [z, UInt64.add_zero]
    · rw [came c2.got]
      exact congrArg (· + buffer) ((pays (by decide) kw c1.sent af (pb _ (by decide)) fun _ => kf).word af (by decide))
  · rcases taken with ⟨-, rfl⟩ | ⟨-, no, -⟩
    · refine (apart (x := 0) _ (by decide) nm (by decide)).2.trans (((second am (pb _ (by decide)) fun _ => km).word am (by decide)).trans ?_)
      rcases claimed with ⟨z', rfl⟩ | ⟨-, c⟩
      · exact ((apart (x := 0) _ (by decide) nm (by decide)).1.trans hr).trans z'
      · exact c.empty
    · exact absurd z no
  · rcases taken with ⟨z, rfl⟩ | ⟨-, -, r, c1, c2⟩
    · rw [z, two] at due; simpa [bufferDue] using due
    · exact ((puts (kw.sent c1.sent (payout_from (by decide)) within acc beside) c2.sent am (pb _ (by decide)) fun _ => km).word am (by decide)).trans c1.empty
  · rcases claimed with ⟨-, rfl⟩ | ⟨no, -⟩
    · rw [← due, (apart (x := 0) _ (by decide) nm (by decide)).2, (second am (pb _ (by decide)) fun _ => km).word am (by decide), (apart (x := 0) _ (by decide) nm (by decide)).1]
    · exact absurd z no

theorem Runs.pick {α β γ : Type} [i : Nonempty γ] {k : List Calls} {F : γ → List Calls} {R : γ → SvmState → Prop} {m : SolanaM β} {f : β → SolanaM α} {s : SvmState}
    (a : Makes k m s) (h : ∀ x t, m s = .ok x t → ∃ g, Runs (F g) (R g) (f x) t) : ∃ g, Runs (k ++ F g) (R g) (m >>= f) s := by
  cases e : m s with
  | ok x t =>
    obtain ⟨g, z⟩ := h x t e
    exact ⟨g, .part a fun y u r => by rw [e] at r; cases r; exact z⟩
  | err x t =>
    obtain ⟨g⟩ := i
    exact ⟨g, .part a fun y u r => by rw [e] at r; cases r⟩

theorem Runs.pass {α β γ : Type} [Nonempty γ] {F : γ → List Calls} {R : γ → SvmState → Prop} {m : SolanaM β} [Silent m] {f : β → SolanaM α} {s : SvmState}
    (h : ∀ x t, m s = .ok x t → ∃ g, Runs (F g) (R g) (f x) t) : ∃ g, Runs (F g) (R g) (m >>= f) s :=
  Runs.pick (k := []) (.quiet (quiet m s)) h

theorem Ran.wide {j k : Nat} {s t : SvmState} (r : Ran j s t) (h : j ≤ k) : Ran k s t := ⟨r.mem, r.low, Nat.le_trans r.room (by omega)⟩

theorem fees_ok {block : UInt64} {u : Unit} {s t : SvmState} (h : checkFeeAccounts block s = .ok u t) : t = s ∧
    readPubkey s (acct s block Blk.market + 88 + Mkt.rewardRecipient) = readPubkey s (acct s block Blk.reward + 8) ∧
    readPubkey s (acct s block Blk.feeEscrow + 40) = tokenProgram ∧ s.readU64 (acct s block Blk.feeEscrow + 80) = tokenSize ∧
    readPubkey s (acct s block Blk.feeEscrow + 88) = readPubkey s (acct s block Blk.quote + 8) ∧
    readPubkey s (acct s block Blk.feeEscrow + 88 + Tok.owner) = readPubkey s (acct s block Blk.pool + 8) := by
  steps [checkFeeAccounts, dataAt, keyAt, acc_ok] at h
  obtain ⟨own, r, v, tok, yes, rfl⟩ := h
  obtain ⟨rfl, k⟩ := tokens_ok tok
  exact ⟨rfl, of_decide_eq_true own, k yes⟩

/-- **The settlement of a market that is gone** makes no call and changes nothing. -/
theorem settle_gone {block p : UInt64} {s : SvmState} (gone : statusOf (acct s block Blk.market) p s = marketGone) :
    Runs [] (fun t => t = s) (settleFees block p) s := by
  unfold settleFees
  refine next_acc <| .next fun status t known => ?_
  obtain rfl := (reads known).symm
  unfold statusOf at gone
  rw [known] at gone
  rw [ite_eq_left (show (status == marketGone) = true by simpa using gone)]
  exact .done fun _ _ h => (pure_ok.mp h).2

/-- The settlement under called programs of which `Within` may be assumed of every call. For the proofs about the
    instructions that settle fees on their way. -/
theorem settle_within {block p status reward : UInt64} {s : SvmState} (b : Block s block) (hp : p = acct s block Blk.pool + 88) (room : 3104 ≤ s.stackSp.toNat)
    (hs : statusOf (acct s block Blk.market) p s = status) (here : status ≠ marketGone) (hr : s.readU64 (acct s block Blk.market + 88 + Mkt.rewardAccrued) = reward) :
    ∃ lp buffer, Runs (settlement (acct s block) p status reward lp buffer) (fun t => Checked s t (acct s block) status reward lp buffer ∧
      ∀ big, Within big s → Distinct big s block → Booked big s t (acct s block) status reward lp buffer) (settleFees block p) s := by
  subst hp
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := b.low; have h2 := b.high
  have ap := b.acc Blk.pool (by decide)
  suffices ∃ g : UInt64 × UInt64, Runs (settlement (acct s block) (acct s block Blk.pool + 88) status reward g.1 g.2) (fun t => Checked s t (acct s block) status reward g.1 g.2 ∧
      ∀ big, Within big s → Distinct big s block → Booked big s t (acct s block) status reward g.1 g.2) (settleFees block (acct s block Blk.pool + 88)) s by
    obtain ⟨⟨lp, buffer⟩, h⟩ := this
    exact ⟨lp, buffer, h⟩
  unfold settleFees
  refine Runs.pass fun _ _ h => ?_
  obtain ⟨rfl, e⟩ := acc_ok.mp h
  obtain rfl := e.symm
  refine Runs.pass fun status' _ known => ?_
  obtain rfl := (reads known).symm
  have e : status' = status := by rw [← hs]; unfold statusOf; rw [known]
  subst e
  have fine : status' ≠ marketMalformed := by
    steps [knownMarket] at known
    obtain ⟨x, _, -, good, rfl, -⟩ := known
    simpa using good
  rw [ite_eq_right (show ¬ (status' == marketGone) = true by simpa using here)]
  refine Runs.pass fun _ _ h => ?_
  obtain ⟨e, recipient, escrow⟩ := fees_ok h
  obtain rfl := e.symm
  refine Runs.pass fun _ _ h => ?_
  obtain ⟨rfl, e⟩ := LpRuns.dataAt_ok h
  obtain rfl := e.symm
  refine Runs.pass fun _ _ h => ?_
  obtain ⟨e', e⟩ := load64_ok.mp h
  obtain rfl := e.symm
  obtain rfl := (e'.trans hr).symm
  refine Runs.pass fun _ _ h => ?_
  obtain ⟨rfl, e⟩ := load64_ok.mp h
  obtain rfl := e.symm
  refine Runs.pass fun _ a h => ?_
  obtain ⟨fits, ea⟩ := credit_ok ap h
  have ra : Ran 0 s a := by
    rw [ea]
    exact ran_field (ran_field (Uses.refl s).ran ap (by decide)) ap (by decide)
  have ba := b.keep ra
  have qa := ra.room
  have cr := collect_runs (P := acct s block) (reward := reward) ba (by omega) fun i l => b.same ra l
  refine Runs.pick cr.1 fun _ u h => ?_
  have c := cr.2 _ _ h
  have ru : Ran 776 s u := by
    rcases c with ⟨-, rfl⟩ | ⟨-, c⟩
    · exact Ran.wide ra (by decide)
    · exact Ran.wide (ra.trans c.sent.ran) (by decide)
  have qu := ru.room
  have bu := b.keep ru
  have fc := field_high (o := Pool.feeCarry) ap (by decide)
  have dr := escrowed_runs (P := acct s block) (amount := lpFee reward (u.readU64 (acct s block Blk.pool + 88 + Pool.feeCarry)))
    (c := LpOrder (acct s block) (acct s block Blk.pool + 88) reward (lpFee reward (u.readU64 (acct s block Blk.pool + 88 + Pool.feeCarry)))) bu (by omega) (fun i l => b.same ru l)
    (fun m i same p => ⟨p, congrArg (lpFee reward)
      (read64_same (s := u) (t := { u with mem := m }) (by omega) fun x l _ => same x (by have := ru.low; omega)).symm⟩)
  have split : Runs (if lpFee reward (u.readU64 (acct s block Blk.pool + 88 + Pool.feeCarry)) = 0 then [] else
      [LpOrder (acct s block) (acct s block Blk.pool + 88) reward (lpFee reward (u.readU64 (acct s block Blk.pool + 88 + Pool.feeCarry)))])
      (fun w => ∃ v, (lpFee reward (u.readU64 (acct s block Blk.pool + 88 + Pool.feeCarry)) = 0 ∧ v = u ∨
          Deposited (acct s block) (lpFee reward (u.readU64 (acct s block Blk.pool + 88 + Pool.feeCarry))) u v) ∧
        w = v.writeU64 (acct s block Blk.pool + 88 + Pool.feeCarry) (nextCarry reward (u.readU64 (acct s block Blk.pool + 88 + Pool.feeCarry))))
      (splitReward block (acct s block Blk.pool + 88) reward) u := by
    unfold splitReward
    refine next_load64 ?_
    rw [← List.append_nil (ite _ _ _)]
    exact .part dr.1 fun _ v h => .done fun _ w k => ⟨v, dr.2 _ _ h, store64_ok.mp k⟩
  suffices ∃ buffer, Runs ((if lpFee reward (u.readU64 (acct s block Blk.pool + 88 + Pool.feeCarry)) = 0 then [] else
        [LpOrder (acct s block) (acct s block Blk.pool + 88) reward (lpFee reward (u.readU64 (acct s block Blk.pool + 88 + Pool.feeCarry)))]) ++
        (if buffer = 0 then [] else [BufferOrder (acct s block) status' buffer, Placed (deposits (acct s block) (acct s block Blk.feeEscrow) buffer)]))
      (fun t => Checked s t (acct s block) status' reward (lpFee reward (u.readU64 (acct s block Blk.pool + 88 + Pool.feeCarry))) buffer ∧
        ∀ big, Within big s → Distinct big s block → Booked big s t (acct s block) status' reward (lpFee reward (u.readU64 (acct s block Blk.pool + 88 + Pool.feeCarry))) buffer)
      (splitReward block (acct s block Blk.pool + 88) reward >>= fun _ => takeBuffer block status') u by
    obtain ⟨buffer, h⟩ := this
    exact ⟨(_, buffer), h⟩
  refine Runs.pick split.1 fun _ w h => ?_
  obtain ⟨v, d, ew⟩ := split.2 _ _ h
  have rv : Ran 1552 s v := by
    rcases d with ⟨-, rfl⟩ | d
    · exact Ran.wide ru (by decide)
    · exact Ran.wide (ru.trans d.sent.ran) (by decide)
  have rw' : Ran 1552 s w := by rw [ew]; exact ran_field rv ap (by decide)
  have qw := rw'.room
  refine ⟨_, Runs.imp (take_runs (P := acct s block) (status := status') (b.keep rw') (by omega) (fun i l => b.same rw' l) rfl) fun t k => ?_⟩
  have st : Stages (acct s block) status' reward _ _ s u v t := ⟨by rw [← ea]; exact c, rfl, d, by rw [← ew], by rw [← ew]; exact k⟩
  refine ⟨⟨?_, fine, recipient, escrow, fits, fun no => ?_, steps_balance st b.acc (b.apart _ (by decide) _ (by decide))⟩, fun big within d =>
    steps_booked st hr b.acc within d.beside d.pool d.market d.portfolio⟩
  · rcases k with ⟨-, rfl⟩ | ⟨-, -, x, c1, c2⟩
    · exact Ran.wide rw' (by decide)
    · exact Ran.wide ((rw'.trans c1.sent.ran).trans c2.sent.ran) (by decide)
  · rcases k with ⟨z, -⟩ | ⟨two, -⟩
    · exact absurd z no
    · exact two

/-! These statements read only memory, so they say the same of a state whose called programs are guarded. -/

theorem Checked.plain {Q : Calls} {s t : SvmState} {P : UInt64 → UInt64} {status reward lp buffer : UInt64}
    (c : Checked (guarded Q s) (guarded Q t) P status reward lp buffer) : Checked s t P status reward lp buffer :=
  ⟨⟨c.ran.mem, c.ran.low, c.ran.room⟩, c.known, c.recipient, c.escrow, c.fits, c.resolved, c.balance⟩

theorem booked_same {s s' : SvmState} (r : ∀ a, s'.readU64 a = s.readU64 a) (m : ∀ a, s'.mem a = s.mem a) (pool reward y : UInt64) :
    (booked s' pool reward).mem y = (booked s pool reward).mem y := by
  unfold booked
  simp only [r]
  exact write_same (write_same (write_same (m y)))

theorem Booked.plain {Q : Calls} {big : UInt64 → Nat} {s t : SvmState} {P : UInt64 → UInt64} {status reward lp buffer : UInt64}
    (z : Booked big (guarded Q s) (guarded Q t) P status reward lp buffer) : Booked big s t P status reward lp buffer :=
  ⟨z.part, fun x ax bx keys y m => (z.spares x ax bx keys y m).trans (booked_same (fun _ => rfl) (fun _ => rfl) ..),
    z.names, z.capital, z.rewardGone, z.bufferGone, z.bufferRead⟩

/-- **A fee settlement of a market that is not gone.** Whether it fails or not, it makes the orders of `settlement` in this
    sequence and no other; a run that fails may stop early. The first amount is the reward that the market records at the
    entry; the others stand in the orders themselves (`LpOrder`, `BufferOrder`), read when each order goes out. An accepted run has checked what `Checked`
    says, whatever Core did. If its calls also write data only within the room of the accounts (`RunFits`) and the accounts
    are `Distinct`, `Booked` holds too, with the accounts and bytes that `Booked.spares` keeps. That the orders move money is Core's part:
    the Wrapper compares balances, it does not see where money comes from. -/
theorem settle_orders {block p status reward : UInt64} {s : SvmState} (big : UInt64 → Nat) (b : Block s block) (hp : p = acct s block Blk.pool + 88)
    (room : 3104 ≤ s.stackSp.toNat) (hs : statusOf (acct s block Blk.market) p s = status) (here : status ≠ marketGone)
    (hr : s.readU64 (acct s block Blk.market + 88 + Mkt.rewardAccrued) = reward) :
    ∃ lp buffer, Runs (settlement (acct s block) p status reward lp buffer) (fun t => Checked s t (acct s block) status reward lp buffer ∧
      (RunFits big (settleFees block p) s → Distinct big s block → Booked big s t (acct s block) status reward lp buffer)) (settleFees block p) s := by
  by_cases good : RunFits big (settleFees block p) s ∧ ∃ u t, settleFees block p s = .ok u t
  · obtain ⟨fits, u, t, run⟩ := good
    have names : acct (guarded (Fitting big s) s) block = acct s block := rfl
    obtain ⟨lp, buffer, makes, after⟩ := settle_within (s := guarded (Fitting big s) s) ⟨b.low, b.high, b.acc, b.apart⟩ hp room
      ((status_guard ..).trans hs) here hr
    refine ⟨lp, buffer, makes_other makes s rfl fits u t run, fun u' t' run' => ?_⟩
    have k := after u' (guarded (Fitting big s) t') (fits.run run')
    rw [names] at k
    exact ⟨k.1.plain, fun _ d => (k.2 big (within_guarded big s) ⟨d.beside, d.pool, d.market, d.portfolio⟩).plain⟩
  · obtain ⟨lp, buffer, h⟩ := settle_within b hp room hs here hr
    exact ⟨lp, buffer, h.1, fun u t run => ⟨(h.2 u t run).1, fun fits => absurd ⟨fits, u, t, run⟩ good⟩⟩

/-! ### What follows for an accepted settlement -/

/-- The premises that the statements below share: an accepted run of a settlement whose market is not gone, with its layout, whose calls
    write data only within `big`, and whose accounts are `Distinct`. -/
structure Accepted (big : UInt64 → Nat) (s t : SvmState) (block : UInt64) : Prop where
  layout : Block s block
  stack : 3104 ≤ s.stackSp.toNat
  here : statusOf (acct s block Blk.market) (acct s block Blk.pool + 88) s ≠ marketGone
  run : settleFees block (acct s block Blk.pool + 88) s = .ok () t
  fits : RunFits big (settleFees block (acct s block Blk.pool + 88)) s
  distinct : Distinct big s block

section
variable {big : UInt64 → Nat} {s t : SvmState} {block : UInt64}

/-- The reward and the carry at the entry, and the treasury's and the pool's part of the reward, as the program computes them. -/
def rewardOf (s : SvmState) (block : UInt64) : UInt64 := s.readU64 (acct s block Blk.market + 88 + Mkt.rewardAccrued)
def carryAt (s : SvmState) (block : UInt64) : UInt64 := s.readU64 (acct s block Blk.pool + 88 + Pool.feeCarry)
def treasuryPart (s : SvmState) (block : UInt64) : UInt64 := treasuryFee (rewardOf s block) (carryAt s block)
def poolPart (s : SvmState) (block : UInt64) : UInt64 := lpFee (rewardOf s block) (carryAt s block)

theorem Accepted.outcome (h : Accepted big s t block) : ∃ buffer,
    Checked s t (acct s block) (statusOf (acct s block Blk.market) (acct s block Blk.pool + 88) s) (rewardOf s block) (poolPart s block) buffer ∧
      Booked big s t (acct s block) (statusOf (acct s block Blk.market) (acct s block Blk.pool + 88) s) (rewardOf s block) (poolPart s block) buffer := by
  obtain ⟨lp, buffer, -, after⟩ := settle_orders big h.layout rfl h.stack rfl h.here rfl
  obtain ⟨c, k⟩ := after () t h.run
  have k := k h.fits h.distinct
  obtain rfl : lp = poolPart s block := k.part
  exact ⟨buffer, c, k⟩

/-- **Every other account stays**: one at `x` that is not the pool and lies beside the accounts of the block keeps its header,
    except the lamports, and the first 4,104 bytes of its data. If the block names it, this needs that its key is none of
    those of market, portfolio, fee escrow and vault. So the release escrow, the requests, the lots and the epoch records stay. -/
theorem settle_keeps_other (h : Accepted big s t block) {x : UInt64} (ax : Account x) (beside : ∀ i ∈ used, Beside big (acct s block i) x)
    (other : x ≠ acct s block Blk.pool)
    (keys : x ∈ used.map (acct s block) → ∀ j ∈ [Blk.market, Blk.portfolio, Blk.feeEscrow, Blk.vault], readPubkey s (x + 8) ≠ readPubkey s (acct s block j + 8)) :
    Same x s t := by
  obtain ⟨_, -, k⟩ := h.outcome
  exact Same.trans (fun y m => booked_far s (h.layout.acc _ (by decide)) (inside_far (beside _ (by decide)).1 other m)) (k.spares x ax beside keys)

theorem Accepted.pool_same (h : Accepted big s t block) : Same (acct s block Blk.pool) (booked s (acct s block Blk.pool) (rewardOf s block)) t := by
  obtain ⟨_, -, k⟩ := h.outcome
  exact k.spares _ (h.layout.acc _ (by decide)) (fun i m => h.distinct.beside i m _ (by decide)) fun _ => h.distinct.pool

/-- **The books of the pool.** What it holds for the treasury rises by the treasury's part as natural numbers, which the
    program checks. The lifetime total rises by the same word modulo 2^64. The carry is the next one, and every other word
    of the first 4,104 bytes of the pool is as it was, among them the unpaid amount of settled lots. -/
theorem settle_books (h : Accepted big s t block) :
    let pool := acct s block Blk.pool + 88
    (t.readU64 (pool + Pool.treasuryHeld)).toNat = (s.readU64 (pool + Pool.treasuryHeld)).toNat + (treasuryPart s block).toNat ∧
      t.readU64 (pool + Pool.treasuryAccrued) = s.readU64 (pool + Pool.treasuryAccrued) + treasuryPart s block ∧
      t.readU64 (pool + Pool.feeCarry) = nextCarry (rewardOf s block) (carryAt s block) ∧
      ∀ q : UInt64, q.toNat ≤ 4096 → (q.toNat + 8 ≤ 496 ∨ 504 ≤ q.toNat) → (q.toNat + 8 ≤ 536 ∨ 544 ≤ q.toNat) → (q.toNat + 8 ≤ 624 ∨ 632 ≤ q.toNat) →
        t.readU64 (pool + q) = s.readU64 (pool + q) := by
  intro pool
  have ap := h.layout.acc Blk.pool (by decide)
  have same := h.pool_same
  obtain ⟨_, c, -⟩ := h.outcome
  obtain ⟨w1, w2, w3, rest⟩ := booked_words s (reward := rewardOf s block) ap
  refine ⟨?_, (same.word ap (by decide)).trans w2, (same.word ap (by decide)).trans w3, fun q l d1 d2 d3 => (same.word ap l).trans (rest q l d1 d2 d3)⟩
  rw [(same.word ap (o := Pool.treasuryHeld) (by decide)).trans w1, UInt64.toNat_add]
  exact Nat.mod_eq_of_lt c.fits

/-- **The money of the pool**, as 64-bit words. The balance of the fee escrow rises by the treasury's part, and the capital that Core records
    for the pool's portfolio by the pool's part and the buffer. `buffer` is zero unless the market was resolved. In a resolved
    market without a reward it is the buffer at the entry; with a reward, the withdrawal order names the buffer recorded at that
    call. In a resolved market no buffer is left. A sum that does not fit is one modulo 2^64. -/
theorem settle_money (h : Accepted big s t block) : ∃ buffer,
    held t (acct s block Blk.feeEscrow) = held s (acct s block Blk.feeEscrow) + treasuryPart s block ∧
      capitalOf t (acct s block Blk.portfolio) = capitalOf s (acct s block Blk.portfolio) + poolPart s block + buffer ∧
      (buffer ≠ 0 → statusOf (acct s block Blk.market) (acct s block Blk.pool + 88) s = 2) ∧
      (rewardOf s block = 0 → statusOf (acct s block Blk.market) (acct s block Blk.pool + 88) s = 2 → buffer = s.readU64 (acct s block Blk.market + 88 + Mkt.buffer)) ∧
      (statusOf (acct s block Blk.market) (acct s block Blk.pool + 88) s = 2 → t.readU64 (acct s block Blk.market + 88 + Mkt.buffer) = 0) := by
  obtain ⟨buffer, c, k⟩ := h.outcome
  refine ⟨buffer, ?_, k.capital, c.resolved, fun z two => by rw [k.bufferRead z, two]; rfl, k.bufferGone⟩
  rw [c.balance fun e => h.distinct.pool Blk.feeEscrow (by decide) (by rw [show s.readU64 (block + 8 * Blk.feeEscrow) = s.readU64 (block + 8 * Blk.pool) from e])]
  apply UInt64.toNat_inj.mp
  unfold treasuryPart poolPart treasuryFee
  rw [UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_sub]
  have := (lpFee (rewardOf s block) (carryAt s block)).toNat_lt
  omega

/-- **The two parts as natural numbers**, if the carry at the entry is below 10,000: the pool's part is four fifths of the
    reward with the carry, rounded down, the treasury's part is the rest of the reward, and the new carry is below 10,000 again. -/
theorem settle_exact (h : Accepted big s t block) (small : (carryAt s block).toNat < 10000) :
    let W := (rewardOf s block).toNat
    let c := (carryAt s block).toNat
    let pool := acct s block Blk.pool + 88
    (poolPart s block).toNat = LpModel.lpPart W c ∧ (poolPart s block).toNat + (treasuryPart s block).toNat = W ∧
      (t.readU64 (pool + Pool.treasuryHeld)).toNat = (s.readU64 (pool + Pool.treasuryHeld)).toNat + (W - LpModel.lpPart W c) ∧
      (t.readU64 (pool + Pool.feeCarry)).toNat = LpModel.carryOf W c ∧ (t.readU64 (pool + Pool.feeCarry)).toNat < 10000 := by
  intro W c pool
  obtain ⟨e1, e2, e3, e4⟩ := LpModel.fee_split_exact (rewardOf s block) (carryAt s block) small
  obtain ⟨b1, -, b3, -⟩ := settle_books h
  have le := LpModel.lp_le_income W c small
  have e1 : (poolPart s block).toNat = LpModel.lpPart W c := e1
  have e4 : (treasuryPart s block).toNat = W - LpModel.lpPart W c := e4
  exact ⟨e1, by omega, by rw [← e4]; exact b1, by rw [b3]; exact e2, by rw [b3]; exact e3⟩

/-- **The release escrow stays covered**: the unpaid amount of the pool and the balance of an `escrow` that the block does not name,
    or whose key no order names as writable, are the same words as before. -/
theorem settle_keeps_covered (h : Accepted big s t block) {escrow : UInt64} (ax : Account escrow) (beside : ∀ i ∈ used, Beside big (acct s block i) escrow)
    (other : escrow ≠ acct s block Blk.pool)
    (keys : escrow ∈ used.map (acct s block) → ∀ j ∈ [Blk.market, Blk.portfolio, Blk.feeEscrow, Blk.vault], readPubkey s (escrow + 8) ≠ readPubkey s (acct s block j + 8)) :
    unpaid t (acct s block Blk.pool) = unpaid s (acct s block Blk.pool) ∧ held t escrow = held s escrow ∧
      (Covered s (acct s block Blk.pool) escrow → Covered t (acct s block Blk.pool) escrow) := by
  have e1 : unpaid t (acct s block Blk.pool) = unpaid s (acct s block Blk.pool) :=
    (settle_books h).2.2.2 Pool.settledUnpaid (by decide) (by decide) (by decide) (by decide)
  have e2 : held t escrow = held s escrow := (settle_keeps_other h ax beside other keys).word ax (o := tokenAmount) (by decide)
  exact ⟨e1, e2, fun covered => by unfold Covered at covered ⊢; rw [e1, e2]; exact covered⟩

/-- **The fee escrow covers what the pool holds for the treasury** after the settlement if it did before and its new balance
    fits 64 bits. That it fits is a premise: the program does not check it, and the Token program is not part of this. -/
theorem settle_keeps_treasury (h : Accepted big s t block)
    (fits : (held s (acct s block Blk.feeEscrow)).toNat + (treasuryPart s block).toNat < 2 ^ 64)
    (covered : (s.readU64 (acct s block Blk.pool + 88 + Pool.treasuryHeld)).toNat ≤ (held s (acct s block Blk.feeEscrow)).toNat) :
    (t.readU64 (acct s block Blk.pool + 88 + Pool.treasuryHeld)).toNat ≤ (held t (acct s block Blk.feeEscrow)).toNat := by
  obtain ⟨_, e, -⟩ := settle_money h
  rw [(settle_books h).1, e, UInt64.toNat_add, Nat.mod_eq_of_lt fits]
  omega
end

end PerpUpG0004.LpFeesSettled
