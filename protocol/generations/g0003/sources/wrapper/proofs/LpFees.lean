/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Fee settlement: every call that `settleFees` makes, in order, with its amount, what it books for the treasury and what
  it leaves alone.
-/
import PerpUpG0003.LpPool

namespace PerpUpG0003.LpFees

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0003.LpHandlers PerpUpG0003.LpReturn PerpUpG0003.LpPool PerpUpG0003.Wrapper

instance (a : UInt64) : Silent (ownedByCore a) := by silent [ownedByCore]
instance (a : UInt64) : Silent (marketStatus a) := by silent [marketStatus]
instance (a : UInt64) : Silent (knownMarket a) := by silent [knownMarket]
instance (a : UInt64) : Silent (marketSwept a) := by silent [marketSwept]
instance (a i : UInt64) : Silent (keyAt a i) := by silent [keyAt]
instance (a i : UInt64) : Silent (dataAt a i) := by silent [dataAt]
instance (a : UInt64) : Silent (checkFeeAccounts a) := by silent [checkFeeAccounts]
instance (a b c : UInt64) : Silent (returnedBuffer a b c) := by silent [returnedBuffer]
instance (a b : UInt64) : Silent (creditTreasury a b) := by silent [creditTreasury]

/-- The status that `knownMarket` reads in `s`. -/
def statusOf (market : UInt64) (s : SvmState) : UInt64 :=
  match knownMarket market s with
  | .ok v _ => v
  | _ => marketMalformed

/-- The returned buffer that `returnedBuffer` finds in `s`. -/
def returnedOf (block p reward : UInt64) (s : SvmState) : UInt64 :=
  match returnedBuffer block p reward s with
  | .ok v _ => v
  | _ => 0

instance (a : UInt64) : Reads (rawLoadU64 a) := ⟨fun _ _ _ h => (raw64_ok.mp h).2⟩
instance (a : UInt64) : Reads (marketSwept a) := by only_reads [marketSwept]
instance (a : UInt64) : Reads (balance a) := by only_reads [balance]
instance (a : UInt64) : Reads (capital a) := by only_reads [capital]
instance (a m : UInt64) : Reads (holdsMint a m) := by only_reads [holdsMint]
instance (a : UInt64) : Reads (initialised a) := by only_reads [initialised]
instance (a m o : UInt64) : Reads (tokensOf a m o) := by only_reads [tokensOf]
instance (a : UInt64) : Reads (checkFeeAccounts a) := by only_reads [checkFeeAccounts]

/-- The bytes of the pool that finding the returned buffer may write. -/
def returnFields (p x : Nat) : Prop := x = p + 11 ∨ p + 592 ≤ x ∧ x < p + 600 ∨ x = p + 616

theorem returned_ok {block p reward v : UInt64} {s t : SvmState} (h : returnedBuffer block p reward s = .ok v t) (w : p.toNat + 1024 < 2 ^ 64) :
    v ≤ reward ∧ Touched (returnFields p.toNat) s t := by
  have at' (o : UInt64) (l : o.toNat ≤ 700) : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have e11 : (p + Pool.bufferRecorded).toNat = p.toNat + 11 := at' 11 (by decide)
  have e592 : (p + Pool.bufferReturned).toNat = p.toNat + 592 := at' 592 (by decide)
  have e616 : (p + Pool.bufferInconsistent).toNat = p.toNat + 616 := at' 616 (by decide)
  have still : ∀ y : SvmState, Touched (returnFields p.toNat) y y := fun _ => ⟨fun _ _ => rfl, rfl, rfl⟩
  have one (y : SvmState) (q : UInt64) (val : UInt8) (k : returnFields p.toNat q.toNat) : Touched (returnFields p.toNat) y (y.writeU8 q val) :=
    ⟨fun x n => (wrote8 y).mem x (by have : x.toNat ≠ q.toNat := fun e => n (e ▸ k); omega), (wrote8 y).sp, (wrote8 y).calls⟩
  have eight (y : SvmState) (val : UInt64) : Touched (returnFields p.toNat) y (y.writeU64 (p + Pool.bufferReturned) val) := by
    have z := wrote64 y (p := p + Pool.bufferReturned) (v := val) (by omega)
    exact ⟨fun x n => z.mem x (by simp only [returnFields] at n; omega), z.sp, z.calls⟩
  have both {a b c : SvmState} (x : Touched (returnFields p.toNat) a b) (y : Touched (returnFields p.toNat) b c) : Touched (returnFields p.toNat) a c :=
    ⟨fun q n => (y.mem q n).trans (x.mem q n), y.sp.trans x.sp, y.calls.trans x.calls⟩
  unfold returnedBuffer at h
  obtain ⟨_, _, a, h⟩ := bind_ok.mp h
  obtain rfl := (reads a).symm
  split at h
  · obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨UInt64.zero_le, still _⟩
  obtain ⟨_, _, a, h⟩ := bind_ok.mp h
  obtain rfl := (reads a).symm
  obtain ⟨_, _, a, h⟩ := bind_ok.mp h
  obtain rfl := (reads a).symm
  split at h
  · obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨UInt64.zero_le, still _⟩
  obtain ⟨seed, _, a, h⟩ := bind_ok.mp h
  obtain rfl := (reads a).symm
  obtain ⟨paid, _, a, h⟩ := bind_ok.mp h
  obtain rfl := (reads a).symm
  dsimp only at h
  generalize (if paid > seed then (0 : UInt64) else seed - paid) = left at h
  split at h
  · rename_i c
    obtain ⟨_, _, a, h⟩ := bind_ok.mp h
    obtain rfl := store8_ok.mp a
    obtain ⟨_, _, a, h⟩ := bind_ok.mp h
    obtain rfl := store64_ok.mp a
    obtain ⟨_, _, a, h⟩ := bind_ok.mp h
    obtain rfl := store8_ok.mp a
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨UInt64.zero_le, both (both (one _ _ _ (Or.inr (Or.inr e616))) (eight _ _)) (one _ _ _ (Or.inl e11))⟩
  · rename_i c
    obtain ⟨_, _, a, h⟩ := bind_ok.mp h
    obtain rfl := store64_ok.mp a
    obtain ⟨_, _, a, h⟩ := bind_ok.mp h
    obtain rfl := store8_ok.mp a
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨UInt64.not_lt.mp c, both (eight _ _) (one _ _ _ (Or.inl e11))⟩

theorem credit_ok {p amount : UInt64} {u : Unit} {s t : SvmState} (h : creditTreasury p amount s = .ok u t) (w : p.toNat + 1024 < 2 ^ 64) :
    Touched (fun x => p.toNat + 536 ≤ x ∧ x < p.toNat + 544 ∨ p.toNat + 624 ≤ x ∧ x < p.toNat + 632) s t ∧
      t.readU64 (p + Pool.treasuryHeld) = s.readU64 (p + Pool.treasuryHeld) + amount := by
  have at' (o : UInt64) (l : o.toNat ≤ 700) : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have e536 : (p + Pool.treasuryAccrued).toNat = p.toNat + 536 := at' 536 (by decide)
  have e624 : (p + Pool.treasuryHeld).toNat = p.toNat + 624 := at' 624 (by decide)
  steps [creditTreasury, raise] at h
  obtain ⟨_, -, rfl⟩ := h
  have a (y : SvmState) (val : UInt64) := wrote64 y (p := p + Pool.treasuryHeld) (v := val) (by omega)
  have b (y : SvmState) (val : UInt64) := wrote64 y (p := p + Pool.treasuryAccrued) (v := val) (by omega)
  refine ⟨⟨fun x n => ((b _ _).mem x (by omega)).trans ((a _ _).mem x (by omega)), (b _ _).sp.trans (a _ _).sp, (b _ _).calls.trans (a _ _).calls⟩, ?_⟩
  exact ((b _ _).r64 (by omega) (by omega)).trans (SvmState.readU64_writeU64_same ..)

/-- Two accounts that do not overlap. -/
def Apart (a b : UInt64) : Prop := a.toNat + extent ≤ b.toNat ∨ b.toNat + extent ≤ a.toNat

/-- The claim of the reward: at most one order; the accounts that this program owns and the keys stay as they are. -/
theorem collect_runs {block reward : UInt64} {s : SvmState} (b : Block s block) (room : 704 ≤ s.stackSp.toNat) :
    Runs (if reward = 0 then [] else [Placed (rewards (fun i => s.readU64 (block + 8 * i)) reward)])
      (fun t => Ran 704 s t ∧ t.cpiHandler = s.cpiHandler ∧
        (∀ (key : Pubkey) (x : UInt64), Shields s key x → Account x → Clear s block 13 x → readPubkey s (x + 40) = key →
          readPubkey s (s.readU64 (block + 8 * Blk.core) + 8) ≠ key → Kept x s t) ∧
        ∀ (accounts : UInt64 → Prop) (x : UInt64), AddressesKept s accounts → accounts x → Account x → Clear s block 13 x →
          readPubkey t (x + 8) = readPubkey s (x + 8))
      (collectReward block reward) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by have := b.low; have := b.high; omega
  unfold collectReward
  by_cases z : reward = 0
  · subst z
    rw [ite_eq_left (rfl : (0 : UInt64) = 0), ite_eq_left (show ((0 : UInt64) == 0) = true from rfl)]
    exact .done fun _ _ h => by
      obtain ⟨-, rfl⟩ := pure_ok.mp h
      exact ⟨⟨fun _ _ _ => rfl, Nat.le_refl _, Nat.le_add_right _ _⟩, rfl, fun _ x _ _ _ _ _ => Kept.refl x _, fun _ _ _ _ _ _ => rfl⟩
  · rw [ite_eq_right z, ite_eq_right (show ¬ (reward == 0) = true from fun h => z (eq_of_beq h))]
    refine .next fun _ t1 a1 => ?_
    obtain rfl := (reads a1).symm
    refine next_acc <| next_balance ?_
    have h := reward_full (amount := reward) b room
    rw [← List.append_nil [_]]
    refine .part h.1 fun x t e => .done fun _ u k => ?_
    have after := h.2 x t e
    have same : u = t := by
      obtain ⟨_, _, c, k⟩ := bind_ok.mp k
      obtain rfl := (reads c).symm
      obtain ⟨_, _, c, k⟩ := bind_ok.mp k
      obtain rfl := (reads c).symm
      exact (require_ok.mp k).2
    subst same
    have beside {x : UInt64} (c : Clear s block 13 x) : Beside (rewards (fun i => s.readU64 (block + 8 * i)) reward) x := by
      simp only [Beside, rewards, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨c _ (by decide), c _ (by decide), c _ (by decide), c _ (by decide), c _ (by decide), c _ (by decide), c _ (by decide)⟩
    exact ⟨after.1, h.1.handler e, fun key x sh ax c own other =>
      after.2.1 key x (h.1.handler e) sh ax (beside c) (near (b.acc _ (by decide)) top).1 own other,
      fun accounts x keys named ax c => after.2.2 accounts x (h.1.handler e) keys named ax (beside c)⟩

/-- A write of one word into the data of an account leaves every key alone: of that account and of any other. -/
theorem key_after_field {u : SvmState} {x y o v : UInt64} (ay : Account y) (ax : Account x) (_ : 40 ≤ 88 + o.toNat) (h : o.toNat ≤ 4096)
    (d : x = y ∨ Apart x y) : readPubkey (u.writeU64 (y + 88 + o) v) (x + 8) = readPubkey u (x + 8) := by
  have y1 := ay.1; have y2 := ay.2; have x1 := ax.1; have x2 := ax.2
  have e88 : (y + 88).toNat = y.toNat + 88 := plus (by simp; omega)
  have e : (y + 88 + o).toNat = y.toNat + 88 + o.toNat := by rw [plus (by omega), e88]
  have e8 : (x + 8).toNat = x.toNat + 8 := plus (by simp; omega)
  have w := wrote64 u (p := y + 88 + o) (v := v) (by omega)
  refine key_same (by omega) fun a a1 a2 => w.mem a ?_
  rcases d with rfl | d
  · omega
  · have z : extent = 10328 := rfl
    unfold Apart at d; omega

/-- The deposit of the LP part: at most one order, and the carry is written. -/
theorem split_runs {block reward returned : UInt64} {s : SvmState} (b : Block s block) (room : 776 ≤ s.stackSp.toNat)
    (pool : Account (s.readU64 (block + 8 * Blk.pool))) :
    let P := fun i : UInt64 => s.readU64 (block + 8 * i)
    let p := P Blk.pool + 88
    let deposit := lpFee (reward - returned) (s.readU64 (p + Pool.feeCarry)) + returned
    Runs (if deposit = 0 then [] else [Placed (moves P (P Blk.feeEscrow) 6 deposit)])
      (fun t => Ran 776 s t ∧ t.readU64 (p + Pool.feeCarry) = nextCarry (reward - returned) (s.readU64 (p + Pool.feeCarry)) ∧
        (∀ (key : Pubkey) (x : UInt64), Shields s key x → Account x → Clear s block 13 x → readPubkey s (x + 40) = key →
          readPubkey s (P Blk.core + 8) ≠ key → ∃ u, Kept x s u ∧ Wrote (p + Pool.feeCarry).toNat 8 u t) ∧
        ∀ (accounts : UInt64 → Prop) (x : UInt64), AddressesKept s accounts → accounts x → Account x → Clear s block 13 x →
          x = P Blk.pool ∨ Apart x (P Blk.pool) → readPubkey t (x + 8) = readPubkey s (x + 8))
      (splitReward block p reward returned) s := by
  intro P p deposit
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have high := field_high (o := Pool.feeCarry) pool (by decide)
  have written (u : SvmState) (r : Ran 776 s u)
      (kept : ∀ (key : Pubkey) (x : UInt64), Shields s key x → Account x → Clear s block 13 x → readPubkey s (x + 40) = key →
        readPubkey s (P Blk.core + 8) ≠ key → Kept x s u)
      (named : ∀ (accounts : UInt64 → Prop) (x : UInt64), AddressesKept s accounts → accounts x → Account x → Clear s block 13 x →
        x = P Blk.pool ∨ Apart x (P Blk.pool) → readPubkey u (x + 8) = readPubkey s (x + 8))
      {t : SvmState} {v : UInt64} (h : t = u.writeU64 (p + Pool.feeCarry) v) :
      Ran 776 s t ∧ t.readU64 (p + Pool.feeCarry) = v ∧
        (∀ (key : Pubkey) (x : UInt64), Shields s key x → Account x → Clear s block 13 x → readPubkey s (x + 40) = key →
          readPubkey s (P Blk.core + 8) ≠ key → ∃ u, Kept x s u ∧ Wrote (p + Pool.feeCarry).toNat 8 u t) ∧
        ∀ (accounts : UInt64 → Prop) (x : UInt64), AddressesKept s accounts → accounts x → Account x → Clear s block 13 x →
          x = P Blk.pool ∨ Apart x (P Blk.pool) → readPubkey t (x + 8) = readPubkey s (x + 8) := by
    subst h
    refine ⟨ran_field r pool (by decide), SvmState.readU64_writeU64_same .., fun key x sh ax c own other =>
      ⟨u, kept key x sh ax c own other, wrote64 _ high.2⟩, fun A x keys named' ax c ap => ?_⟩
    refine (key_after_field (y := P Blk.pool) (o := Pool.feeCarry) pool ax (by decide) (by decide) ap).trans (named A x keys named' ax c ap)
  unfold splitReward
  refine next_load64 ?_
  dsimp only
  by_cases z : deposit = 0
  · rw [ite_eq_left z, ite_eq_right (show ¬ (deposit != 0) = true by simp [z])]
    exact .done fun _ t h => written s ⟨fun _ _ _ => rfl, Nat.le_refl _, Nat.le_add_right _ _⟩ (fun _ x _ _ _ _ _ => Kept.refl x _)
      (fun _ _ _ _ _ _ _ => rfl) (store64_ok.mp h)
  · rw [ite_eq_right z, ite_eq_left (show (deposit != 0) = true by simpa using z)]
    refine next_acc <| next_acc <| next_balance <| .next fun before t1 a1 => ?_
    obtain rfl := (reads a1).symm
    have h := move_full (tokens := P Blk.feeEscrow) (op := 6) (amount := deposit) b (b.acc Blk.feeEscrow (by decide)) room
    rw [show (6 : UInt64).toUInt8 = 6 from rfl] at h
    refine .part (l := []) h.1 fun x u e => .done fun _ t k => ?_
    steps [balance, capital] at k
    obtain ⟨-, k⟩ := k
    have after := h.2 x _ e
    have beside {y : UInt64} (c : Clear s block 13 y) : Beside (moves P (P Blk.feeEscrow) 6 deposit) y := by
      simp only [Beside, moves, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨c _ (by decide), c _ (by decide), c _ (by decide), c _ (by decide), c _ (by decide), c _ (by decide), c _ (by decide)⟩
    exact written _ after.1 (fun key y sh ay c own other =>
      after.2.1 key y (h.1.handler e) sh ay (beside c) (near (b.acc Blk.core (by decide)) (by have := b.low; have := b.high; omega)).1 own other)
      (fun A y keys named ay c _ => after.2.2 A y (h.1.handler e) keys named ⟨by have := ay.1; exact this, ay.2⟩ (beside c)) k


/-- The fields of the pool, with their sizes, that fee settlement may write. -/
def feeFields : List (UInt64 × Nat) :=
  [(Pool.bufferRecorded, 1), (Pool.feeCarry, 8), (Pool.treasuryAccrued, 8), (Pool.bufferReturned, 8), (Pool.bufferInconsistent, 1), (Pool.treasuryHeld, 8)]

/-- What a settlement leaves behind. `held` and `carry` are the two counters of the pool that the split sets. -/
structure Settled (s t : SvmState) (program block held carry : UInt64) : Prop where
  ran : Ran 1480 s t
  held : t.readU64 (s.readU64 (block + 8 * Blk.pool) + 88 + Pool.treasuryHeld) = held
  carry : t.readU64 (s.readU64 (block + 8 * Blk.pool) + 88 + Pool.feeCarry) = carry
  rest : ∀ a, Inside (s.readU64 (block + 8 * Blk.pool)) a →
    (∀ f ∈ feeFields, a.toNat < (s.readU64 (block + 8 * Blk.pool) + 88 + f.1).toNat ∨
      (s.readU64 (block + 8 * Blk.pool) + 88 + f.1).toNat + f.2 ≤ a.toNat) → t.mem a = s.mem a
  others : ∀ x, Account x → Apart x (s.readU64 (block + 8 * Blk.pool)) → Clear s block 13 x → Shields s (readPubkey s program) x →
    readPubkey s (x + 40) = readPubkey s program → Kept x s t
  named : ∀ (accounts : UInt64 → Prop) (x : UInt64), AddressesKept s accounts → accounts x → Account x → Clear s block 13 x →
    x = s.readU64 (block + 8 * Blk.pool) ∨ Apart x (s.readU64 (block + 8 * Blk.pool)) → readPubkey t (x + 8) = readPubkey s (x + 8)

/-- **Fee settlement makes at most two calls, in this order, and no other.** Core pays the whole accrued reward into the
    pool's fee escrow. Core then moves the LP part and the returned buffer out of that escrow into the pool's capital,
    signed by the pool. The treasury is booked exactly its part, the carry is brought up to date, no other field of the
    pool changes outside `feeFields`. Under `Shields`, no other account that this program owns and that lies apart from the
    accounts of the calls changes. With a market that is gone
    nothing is called. -/
theorem settle_runs {block program : UInt64} {s : SvmState} (b : Block s block) (room : 1480 ≤ s.stackSp.toNat)
    (ip : IsPool s (s.readU64 (block + 8 * Blk.pool)) program)
    (sh : Shields s (readPubkey s program) (s.readU64 (block + 8 * Blk.pool)))
    (keys : AddressesKept s (fun x => x = s.readU64 (block + 8 * Blk.core)))
    (other : readPubkey s (s.readU64 (block + 8 * Blk.core) + 8) ≠ readPubkey s program)
    (coreClear : Clear s block 13 (s.readU64 (block + 8 * Blk.core)))
    (poolClear : Clear s block 13 (s.readU64 (block + 8 * Blk.pool))) :
    let P := fun i : UInt64 => s.readU64 (block + 8 * i)
    let p := P Blk.pool + 88
    let gone := statusOf (P Blk.market) s = marketGone
    let reward := s.readU64 (P Blk.market + 88 + Mkt.reward)
    let returned := returnedOf block p reward s
    let carry := s.readU64 (p + Pool.feeCarry)
    let deposit := lpFee (reward - returned) carry + returned
    Runs (if gone then [] else (if reward = 0 then [] else [Placed (rewards P reward)]) ++
        (if deposit = 0 then [] else [Placed (moves P (P Blk.feeEscrow) 6 deposit)]))
      (fun t => t.cpiHandler = s.cpiHandler ∧ Settled s t program block
        (if gone then s.readU64 (p + Pool.treasuryHeld) else s.readU64 (p + Pool.treasuryHeld) + treasuryFee (reward - returned) carry)
        (if gone then carry else nextCarry (reward - returned) carry))
      (settleFees block p) s := by
  intro P p gone reward returned carry deposit
  suffices h : Runs (if gone then [] else (if reward = 0 then [] else [Placed (rewards P reward)]) ++
        (if deposit = 0 then [] else [Placed (moves P (P Blk.feeEscrow) 6 deposit)]))
      (fun t => Settled s t program block
        (if gone then s.readU64 (p + Pool.treasuryHeld) else s.readU64 (p + Pool.treasuryHeld) + treasuryFee (reward - returned) carry)
        (if gone then carry else nextCarry (reward - returned) carry))
      (settleFees block p) s from ⟨h.1, fun a t e => ⟨h.1.handler e, h.2 a t e⟩⟩
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by have := b.low; have := b.high; omega
  have pool : Account (P Blk.pool) := b.acc _ (by decide)
  have coreAcc : Account (P Blk.core) := b.acc _ (by decide)
  have h1 := pool.1; have h2 := pool.2; have c1 := coreAcc.1; have c2 := coreAcc.2
  have x : extent = 10328 := rfl
  have e88 : p.toNat = (P Blk.pool).toNat + 88 := plus (by simp; omega)
  have fc : (p + Pool.feeCarry).toNat = (P Blk.pool).toNat + 584 := by
    have n : (Pool.feeCarry).toNat = 496 := rfl
    rw [plus (by omega), e88, n]
  have at' (o : UInt64) (l : o.toNat ≤ 700) : (p + o).toNat = (P Blk.pool).toNat + 88 + o.toNat := by rw [plus (by omega), e88]
  have th : (p + Pool.treasuryHeld).toNat = (P Blk.pool).toNat + 712 := at' 624 (by decide)
  have th' : (s.readU64 (block + 8 * Blk.pool) + 88 + Pool.treasuryHeld).toNat = (P Blk.pool).toNat + 712 := th
  have fc' : (s.readU64 (block + 8 * Blk.pool) + 88 + Pool.feeCarry).toNat = (P Blk.pool).toNat + 584 := fc
  have field (y : UInt64) (out : ∀ f ∈ feeFields, y.toNat < (p + f.1).toNat ∨ (p + f.1).toNat + f.2 ≤ y.toNat) (o : UInt64) (n : Nat)
      (m : (o, n) ∈ feeFields) (l : o.toNat ≤ 700) : y.toNat < (P Blk.pool).toNat + 88 + o.toNat ∨ (P Blk.pool).toNat + 88 + o.toNat + n ≤ y.toNat := by
    have z := out (o, n) m
    rw [at' o l] at z
    exact z
  have apartX (x : UInt64) (ap : Apart x (P Blk.pool)) (a : UInt64) (ha : Inside x a) :
      a.toNat < (P Blk.pool).toNat ∨ (P Blk.pool).toNat + 4192 ≤ a.toNat := by
    have i1 := ha.1; have i2 := ha.2.1
    unfold Apart at ap; omega
  unfold settleFees
  refine next_acc <| .next fun status t1 a1 => ?_
  have q : status = statusOf (P Blk.market) s := by unfold statusOf; rw [show knownMarket (P Blk.market) s = .ok status t1 from a1]
  obtain rfl := (reads a1).symm
  by_cases g : gone
  · rw [ite_eq_left g, ite_eq_left g, ite_eq_left g, ite_eq_left (show (status == marketGone) = true by rw [q]; exact beq_of_eq g)]
    refine .done fun _ t h => ?_
    obtain ⟨_, _, c, h⟩ := bind_ok.mp h
    obtain ⟨-, q0⟩ := load8_ok.mp c
    rw [q0] at h
    split at h
    · obtain ⟨_, _, c, h⟩ := bind_ok.mp h
      obtain rfl := store64_ok.mp c
      obtain rfl := store8_ok.mp h
      have e592 : (p + Pool.bufferReturned).toNat = (P Blk.pool).toNat + 680 := at' 592 (by decide)
      have e11 : (p + Pool.bufferRecorded).toNat = (P Blk.pool).toNat + 99 := at' 11 (by decide)
      have w592 (y : SvmState) := wrote64 y (p := p + Pool.bufferReturned) (v := 0) (by omega)
      have w11 (y : SvmState) := wrote8 y (p := p + Pool.bufferRecorded) (v := 1)
      have still (y : UInt64) (k : y.toNat ≠ (P Blk.pool).toNat + 99) (l : y.toNat < (P Blk.pool).toNat + 680 ∨ (P Blk.pool).toNat + 688 ≤ y.toNat) :
          ((s.writeU64 (p + Pool.bufferReturned) 0).writeU8 (p + Pool.bufferRecorded) 1).mem y = s.mem y :=
        ((w11 _).mem y (by omega)).trans ((w592 _).mem y (by omega))
      refine ⟨ran_field (o := Pool.bufferReturned) (v := 0) ⟨fun _ _ _ => rfl, Nat.le_refl _, Nat.le_add_right _ _⟩ pool (by decide) |>.wrote
        (w11 _) (by omega), ?_, ?_, fun a _ out => ?_, fun x _ ap _ _ _ => ⟨fun a ha => ?_, rfl⟩, fun _ x _ _ ax _ ap => ?_⟩
      · exact read64_same (by omega) fun y y1 y2 => still y (by omega) (Or.inr (by omega))
      · exact read64_same (by omega) fun y y1 y2 => still y (by omega) (Or.inl (by omega))
      · have f1 := field a out Pool.bufferRecorded 1 (by simp [feeFields]) (by decide)
        have f2 := field a out Pool.bufferReturned 8 (by simp [feeFields]) (by decide)
        have n1 : (Pool.bufferRecorded).toNat = 11 := rfl
        have n2 : (Pool.bufferReturned).toNat = 592 := rfl
        exact still a (by omega) (by omega)
      · have := apartX x ap a ha
        exact still a (by omega) (by omega)
      · have x1 := ax.1; have x2 := ax.2
        have e8 : (x + 8).toNat = x.toNat + 8 := plus (by simp; omega)
        refine key_same (by omega) fun y y1 y2 => ?_
        have : (P Blk.pool).toNat + 8 ≤ y.toNat ∧ y.toNat < (P Blk.pool).toNat + 40 ∨ y.toNat < (P Blk.pool).toNat ∨ (P Blk.pool).toNat + extent ≤ y.toNat := by
          have jj : (s.readU64 (block + 8 * Blk.pool)).toNat = (P Blk.pool).toNat := rfl
          rcases ap with e | ap
          · have : x.toNat = (P Blk.pool).toNat := congrArg UInt64.toNat e
            omega
          · unfold Apart at ap; omega
        exact still y (by omega) (by omega)
    · obtain ⟨-, rfl⟩ := pure_ok.mp h
      exact ⟨⟨fun _ _ _ => rfl, Nat.le_refl _, Nat.le_add_right _ _⟩, rfl, rfl, fun _ _ _ => rfl, fun x _ _ _ _ _ => Kept.refl x _, fun _ _ _ _ _ _ _ => rfl⟩
  rw [ite_eq_right g, ite_eq_right g, ite_eq_right g, ite_eq_right (show ¬ (status == marketGone) = true by rw [q]; exact fun h => g (eq_of_beq h))]
  refine .next fun _ t2 a2 => ?_
  obtain rfl := (reads a2).symm
  refine .next fun m t3 a3 => ?_
  have qm : m = P Blk.market + 88 := by
    steps [dataAt, acc_ok] at a3
    obtain ⟨rfl, -⟩ := a3
    rfl
  obtain rfl := (reads a3).symm
  subst qm
  refine next_load64 <| .next fun ret u1 a4 => ?_
  have qr : ret = returned := by
    show ret = returnedOf block p reward s
    unfold returnedOf; rw [show returnedBuffer block p reward s = .ok ret u1 from a4]
  obtain ⟨-, w1⟩ := returned_ok a4 (by omega)
  subst qr
  refine next_load64 <| .next fun _ u2 a5 => ?_
  obtain ⟨w2, booked⟩ := credit_ok a5 (by omega)
  -- Finding the returned buffer and crediting the treasury write only fields of the pool.
  have out (y : UInt64) (k : y.toNat < (P Blk.pool).toNat + 99 ∨ (P Blk.pool).toNat + 720 ≤ y.toNat ∨
      (P Blk.pool).toNat + 584 ≤ y.toNat ∧ y.toNat < (P Blk.pool).toNat + 592) : u2.mem y = s.mem y :=
    (w2.mem y (by omega)).trans (w1.mem y (by simp only [returnFields]; omega))
  have r2 : Ran 0 s u2 := ⟨fun y _ l => out y (Or.inl (by omega)), by rw [w2.sp, w1.sp]; exact Nat.le_refl _, by rw [w2.sp, w1.sp]; exact Nat.le_add_right _ _⟩
  have b2 := b.keep r2
  have sp2 : u2.stackSp = s.stackSp := by rw [w2.sp, w1.sp]
  have handler2 : u2.cpiHandler = s.cpiHandler := (handler_ok a5).trans (handler_ok a4)
  have carry2 : u2.readU64 (p + Pool.feeCarry) = carry :=
    read64_same (by omega) fun y y1 y2 => out y (Or.inr (Or.inr (by omega)))
  have own2 : readPubkey u2 (P Blk.pool + 40) = readPubkey s program := by
    have e40 : (P Blk.pool + 40).toNat = (P Blk.pool).toNat + 40 := plus (by simp; omega)
    exact (key_same (s := s) (by omega) fun y y1 y2 => out y (Or.inl (by omega))).trans ip.1
  have other2 : readPubkey u2 (u2.readU64 (block + 8 * Blk.core) + 8) ≠ readPubkey s program := by
    rw [b.same r2 (by decide)]
    have e8 : (s.readU64 (block + 8 * Blk.core) + 8).toNat = (P Blk.core).toNat + 8 := plus (n := 8) (by change (P Blk.core).toNat + 8 < 2 ^ 64; omega)
    rw [key_same (s := s) (t := u2) (by omega) fun y y1 y2 => out y (by
      rcases poolClear Blk.core (by decide) with e | a | a
      · have : (P Blk.core).toNat = (P Blk.pool).toNat := congrArg UInt64.toNat e
        omega
      · exact Or.inl (by change (P Blk.core).toNat + 10328 ≤ (P Blk.pool).toNat at a; omega)
      · exact Or.inr (Or.inl (by change (P Blk.pool).toNat + 10328 ≤ (P Blk.core).toNat at a; omega)))]
    exact other
  have claim := collect_runs (reward := reward) b2 (by rw [sp2]; omega)
  have list : (if reward = 0 then [] else [Placed (rewards (fun i => u2.readU64 (block + 8 * i)) reward)]) =
      (if reward = 0 then [] else [Placed (rewards P reward)]) := by
    have at' (i : UInt64) (l : i.toNat < 13) : u2.readU64 (block + 8 * i) = P i := b.same r2 l
    simp only [rewards]
    rw [at' _ (by decide), at' _ (by decide), at' _ (by decide), at' _ (by decide), at' _ (by decide), at' _ (by decide), at' _ (by decide), at' _ (by decide)]
  rw [list] at claim
  refine .part claim.1 fun _ u3 a6 => ?_
  obtain ⟨r3, handler3, kept, named⟩ := claim.2 _ u3 a6
  have r03 := r2.trans r3
  have b3 := b2.keep r3
  have clear2 {x : UInt64} (c : Clear s block 13 x) : Clear u2 block 13 x := b.clear_keep r2 c (Nat.le_refl _)
  have clear3 {x : UInt64} (c : Clear s block 13 x) : Clear u3 block 13 x := b2.clear_keep r3 (clear2 c) (Nat.le_refl _)
  have k3 := kept (readPubkey s program) (P Blk.pool) (sh.of handler2) pool (clear2 poolClear) own2 other2
  have carry3 : u3.readU64 (p + Pool.feeCarry) = carry :=
    (k3.word (o := Pool.feeCarry) (by omega) (by decide)).trans carry2
  have dep := split_runs (reward := reward) (returned := returned) b3 (by have := r03.room; omega)
    (by rw [b2.same r3 (by decide), b.same r2 (by decide)]; exact pool)
  have same (i : UInt64) (l : i.toNat < 13) : u3.readU64 (block + 8 * i) = P i := (b2.same r3 l).trans (b.same r2 l)
  have other3 : readPubkey u3 (P Blk.core + 8) ≠ readPubkey s program := by
    rw [named (fun x => x = P Blk.core) (P Blk.core) (keys.of handler2) rfl coreAcc (clear2 coreClear)]
    rw [b.same r2 (by decide)] at other2
    exact other2
  dsimp only at dep
  simp only [moves] at dep ⊢
  simp only [same Blk.dex (by decide), same Blk.pool (by decide), same Blk.portfolio (by decide), same Blk.feeEscrow (by decide), same Blk.quote (by decide),
    same Blk.vault (by decide), same Blk.token (by decide), same Blk.core (by decide), show P Blk.pool + 88 = p from rfl, carry3] at dep
  refine ⟨dep.1, fun a t e => ?_⟩
  obtain ⟨r4, z, frame, -⟩ := dep.2 a t e
  have sh3 {x : UInt64} (h : Shields s (readPubkey s program) x) : Shields u3 (readPubkey s program) x := h.of (handler3.trans handler2)
  have held2 : u2.readU64 (p + Pool.treasuryHeld) = s.readU64 (p + Pool.treasuryHeld) + treasuryFee (reward - returned) carry := by
    have q1 : u1.readU64 (p + Pool.treasuryHeld) = s.readU64 (p + Pool.treasuryHeld) :=
      read64_same (by omega) fun y y1 y2 => w1.mem y (by simp only [returnFields]; omega)
    have q2 : u1.readU64 (p + Pool.feeCarry) = carry := read64_same (by omega) fun y y1 y2 => w1.mem y (by simp only [returnFields]; omega)
    rw [booked, q1, q2]
  -- The pool, after the deposit and the write of the carry.
  have own3 : readPubkey u3 (P Blk.pool + 40) = readPubkey s program := (k3.owner (by omega)).trans own2
  obtain ⟨u4, k4, w4⟩ := frame (readPubkey s program) (P Blk.pool) (sh3 sh) pool (clear3 poolClear) own3 other3
  refine ⟨r03.trans r4, ?_, z, fun y inside out => ?_, fun x ax ap xc shx own => ?_, fun A x keysA namedA ax xc ap => ?_⟩
  · change t.readU64 (p + Pool.treasuryHeld) = _
    rw [w4.r64 (by omega) (by omega), k4.word (o := Pool.treasuryHeld) (by omega) (by decide),
      k3.word (o := Pool.treasuryHeld) (by omega) (by decide)]
    exact held2
  · have f0 := field y out Pool.bufferRecorded 1 (by simp [feeFields]) (by decide)
    have f1 := field y out Pool.feeCarry 8 (by simp [feeFields]) (by decide)
    have f2 := field y out Pool.treasuryAccrued 8 (by simp [feeFields]) (by decide)
    have f3 := field y out Pool.bufferReturned 8 (by simp [feeFields]) (by decide)
    have f4 := field y out Pool.bufferInconsistent 1 (by simp [feeFields]) (by decide)
    have f5 := field y out Pool.treasuryHeld 8 (by simp [feeFields]) (by decide)
    have n0 : (Pool.bufferRecorded).toNat = 11 := rfl
    have n1 : (Pool.feeCarry).toNat = 496 := rfl
    have n2 : (Pool.treasuryAccrued).toNat = 536 := rfl
    have n3 : (Pool.bufferReturned).toNat = 592 := rfl
    have n4 : (Pool.bufferInconsistent).toNat = 616 := rfl
    have n5 : (Pool.treasuryHeld).toNat = 624 := rfl
    refine (w4.mem y (by omega)).trans ((k4.mem y inside).trans ((k3.mem y inside).trans ?_))
    exact (w2.mem y (by omega)).trans (w1.mem y (by simp only [returnFields]; omega))
  · have x1 := ax.1; have x2 := ax.2
    have to2 : Kept x s u2 := ⟨fun y hy => by
      have := apartX x ap y hy
      exact out y (by omega), handler2⟩
    have own' : readPubkey u2 (x + 40) = readPubkey s program := (to2.owner (by omega)).trans own
    have to3 := kept (readPubkey s program) x (shx.of handler2) ax (clear2 xc) own' other2
    have own'' : readPubkey u3 (x + 40) = readPubkey s program := (to3.owner (by omega)).trans own'
    obtain ⟨u5, k5, w5⟩ := frame (readPubkey s program) x (sh3 shx) ax (clear3 xc) own'' other3
    have last : Kept x u5 t := by
      refine ⟨fun y hy => w5.mem y (by have := apartX x ap y hy; omega), ?_⟩
      have h1 : t.cpiHandler = u3.cpiHandler := by
        exact dep.1.handler e
      rw [h1, k5.handler]
    exact to2.trans (to3.trans (k5.trans last))
  · have x1 := ax.1; have x2 := ax.2
    have e8 : (x + 8).toNat = x.toNat + 8 := plus (by simp; omega)
    have q2 : readPubkey u2 (x + 8) = readPubkey s (x + 8) := by
      refine key_same (by omega) fun y y1 y2 => out y ?_
      have jj : (s.readU64 (block + 8 * Blk.pool)).toNat = (P Blk.pool).toNat := rfl
      rcases ap with e | ap
      · have : x.toNat = (P Blk.pool).toNat := congrArg UInt64.toNat e
        omega
      · unfold Apart at ap; omega
    have q3 := (named A x (keysA.of handler2) namedA ax (clear2 xc)).trans q2
    have to := (dep.2 a t e).2.2.2 A x (keysA.of (handler3.trans handler2)) namedA ax (clear3 xc)
    exact (to ap).trans q3

/-- **Fee settlement changes no other account of this program** that `Shields` covers and that lies apart from the accounts
    of the calls, such as a request or a lot. -/
theorem settle_kept {block program x : UInt64} {s t : SvmState} {u : Unit} (b : Block s block) (room : 1480 ≤ s.stackSp.toNat)
    (ip : IsPool s (s.readU64 (block + 8 * Blk.pool)) program)
    (sh : Shields s (readPubkey s program) (s.readU64 (block + 8 * Blk.pool)))
    (keys : AddressesKept s (fun x => x = s.readU64 (block + 8 * Blk.core)))
    (other : readPubkey s (s.readU64 (block + 8 * Blk.core) + 8) ≠ readPubkey s program)
    (coreClear : Clear s block 13 (s.readU64 (block + 8 * Blk.core)))
    (poolClear : Clear s block 13 (s.readU64 (block + 8 * Blk.pool)))
    (a : Account x) (ap : Apart x (s.readU64 (block + 8 * Blk.pool))) (xClear : Clear s block 13 x) (sx : Shields s (readPubkey s program) x)
    (own : readPubkey s (x + 40) = readPubkey s program)
    (e : settleFees block (s.readU64 (block + 8 * Blk.pool) + 88) s = .ok u t) : Kept x s t :=
  (((settle_runs b room ip sh keys other coreClear poolClear).2 u t e).2).others x a ap xClear sx own

end PerpUpG0003.LpFees
