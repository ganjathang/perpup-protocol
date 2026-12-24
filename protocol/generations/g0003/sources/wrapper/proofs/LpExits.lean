/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The instructions with which the owners of a pool get their money out of it. Every theorem is about the function that the
  program calls, for every state of the memory and for every behaviour of the called programs that meets the stated rules.
-/
import PerpUpG0003.Wrapper.LpSettle
import PerpUpG0003.LpFees
import PerpUpG0003.LpModel
import LeanSVM.Verify.Cpi

namespace PerpUpG0003.LpExits

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.LpHandlers PerpUpG0003.LpPool
  PerpUpG0003.LpFees PerpUpG0003.Wrapper

/-! ### The two assumptions about the deployment and the runtime that these instructions add -/

/-- The Core program that the release was built with. -/
abbrev coreProgram : Pubkey := ⟨CORE_PROGRAM_0, CORE_PROGRAM_1, CORE_PROGRAM_2, CORE_PROGRAM_3⟩

/-- ASSUMED ABOUT THE DEPLOYMENT. This program has another id than the Core program and the Token program. -/
def DistinctIds (program : Pubkey) : Prop := program ≠ coreProgram ∧ program ≠ tokenProgram

/-- ASSUMED RUNTIME RULE. No called program changes the instruction data of the caller: the runtime never writes it back.
    The statement covers the 32 bytes after the opcode byte (the 17 bytes of the data and the start of the program id that
    follows them). The data lies where the accounts lie and overlaps none of the `n` accounts of the instruction, listed at
    `arr`. The rule about the called program is `AddressesKept`, which the built-in programs obey. -/
structure DataKept (s : SvmState) (data arr : UInt64) (n : Nat) : Prop where
  region : Account (data - 7)
  apart : ∀ j : UInt64, j.toNat < n → LpFees.Apart (data - 7) (s.readU64 (arr + 8 * j))
  kept : AddressesKept s (fun x => x = data - 7)

/-- The data is such an address: no account of the instruction overlaps it. -/
theorem DataKept.clear {s : SvmState} {data arr : UInt64} {n : Nat} (d : DataKept s data arr n) : Clear s arr n (data - 7) :=
  fun j l => Or.inr ((d.apart j l).symm)

/-- The first byte of a word of memory. -/
theorem low_byte (s : SvmState) (p : UInt64) : (s.readU64 p).toUInt8 = s.readU8 p := by
  have h32 : (s.readU64 p).toUInt32 = s.readU32 p := SvmState.u32_or_shl32_toUInt32 _ _
  have z : ∀ (b : UInt32) (k : UInt32), 8 ≤ k.toNat → k.toNat < 32 → (b <<< k).toUInt8 = 0 := by
    intro b k h1 h2
    apply UInt8.toNat_inj.mp
    simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt h2]
    have : 2 ^ k.toNat = 2 ^ 8 * 2 ^ (k.toNat - 8) := by rw [← Nat.pow_add]; congr 1; omega
    rw [this, show b.toNat * (2 ^ 8 * 2 ^ (k.toNat - 8)) = 2 ^ 8 * (b.toNat * 2 ^ (k.toNat - 8)) by rw [Nat.mul_left_comm]]
    exact Nat.mul_mod_right _ _
  rw [← UInt64.toUInt8_toUInt32, h32]
  simp only [SvmState.readU32, SvmState.readU8, UInt32.toUInt8_or]
  rw [z _ 8 (by decide) (by decide), z _ 16 (by decide) (by decide), z _ 24 (by decide) (by decide)]
  simp

/-- What `DataKept` gives: the three fields of the instruction data read as before. -/
theorem data_same {s t : SvmState} {data : UInt64} (h : readPubkey t (data - 7 + 8) = readPubkey s (data - 7 + 8)) :
    t.readU64 (data + 1) = s.readU64 (data + 1) ∧ t.readU64 (data + 9) = s.readU64 (data + 9) ∧
      t.readU8 (data + 17) = s.readU8 (data + 17) := by
  have e1 : data - 7 + 8 = data + 1 := by
    rw [show (8 : UInt64) = 7 + 1 from rfl, ← UInt64.add_assoc, UInt64.sub_add_cancel]
  have e9 : data + 1 + 8 = data + 9 := by rw [UInt64.add_assoc]; rfl
  have e17 : data + 1 + 16 = data + 17 := by rw [UInt64.add_assoc]; rfl
  rw [e1] at h
  simp only [readPubkey, Pubkey.mk.injEq, e9, e17] at h
  exact ⟨h.1, h.2.1, by rw [← low_byte, ← low_byte, h.2.2.1]⟩

/-! ### States between the steps of an instruction -/

/-- The state in which `m`, started in `s`, ends when it succeeds. -/
def after {α : Type} (m : SolanaM α) (s : SvmState) : SvmState :=
  match m s with
  | .ok _ t => t
  | _ => s

theorem after_ok {α : Type} {m : SolanaM α} {s t : SvmState} {a : α} (h : m s = .ok a t) : after m s = t := by
  unfold after; rw [h]

/-- What a step of an instruction leaves alone: the accounts of this program (the program with the id `key`) for which
    `W` holds, and the keys of the accounts `A`. -/
structure Leaves (s t : SvmState) (key : Pubkey) (A W : UInt64 → Prop) : Prop where
  handler : t.cpiHandler = s.cpiHandler
  kept : ∀ x, Account x → W x → Shields s key x → readPubkey s (x + 40) = key → Kept x s t
  named : ∀ x, A x → Account x → readPubkey t (x + 8) = readPubkey s (x + 8)

theorem Leaves.trans {s t u : SvmState} {key : Pubkey} {A W : UInt64 → Prop} (a : Leaves s t key A W) (b : Leaves t u key A W) :
    Leaves s u key A W where
  handler := b.handler.trans a.handler
  kept x ax w sh own := by
    have k := a.kept x ax w sh own
    have big := ax.2
    exact k.trans (b.kept x ax w (sh.of a.handler) ((k.owner big).trans own))
  named x m ax := (b.named x m ax).trans (a.named x m ax)

theorem Leaves.weaken {s t : SvmState} {key : Pubkey} {A W V : UInt64 → Prop} (l : Leaves s t key A W) (h : ∀ x, V x → W x) :
    Leaves s t key A V := ⟨l.handler, fun x ax v => l.kept x ax (h x v), l.named⟩

/-- Writes to the stack alone leave every account as it was. -/
theorem Leaves.stack {k : Nat} {s t : SvmState} {key : Pubkey} {A W : UInt64 → Prop} (u : Uses k s t) (h : t.cpiHandler = s.cpiHandler)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : Leaves s t key A W where
  handler := h
  kept x ax _ _ _ := ⟨fun a ha => u.mem a (by have := ax.1; have := ha.1; omega), h⟩
  named x _ ax := by
    have x1 := ax.1; have x2 := ax.2
    have e : (x + 8).toNat = x.toNat + 8 := plus (by simp; omega)
    exact key_same (by omega) fun a l _ => u.mem a (by omega)

/-- Writes below the accounts leave every account as it was. -/
theorem Leaves.below {a n : Nat} {s t : SvmState} {key : Pubkey} {A W : UInt64 → Prop} (w : Wrote a n s t) (h : t.cpiHandler = s.cpiHandler)
    (low : a + n ≤ ACC_MEM_LO.toNat) : Leaves s t key A W where
  handler := h
  kept x ax _ _ _ := ⟨fun y hy => w.mem y (Or.inr (by have := ax.1; have := hy.1; omega)), h⟩
  named x _ ax := by
    have x1 := ax.1; have x2 := ax.2
    have e : (x + 8).toNat = x.toNat + 8 := plus (by simp; omega)
    exact key_same (by omega) fun y l _ => w.mem y (Or.inr (by omega))

/-- One order to another program leaves what `Leaves` says, when that program is not this one. -/
theorem Leaves.order {o : Order} {s t : SvmState} {key : Pubkey} {A W : UInt64 → Prop} (sp : Spares o s t) (h : t.cpiHandler = s.cpiHandler)
    (near : Near s o.program) (other : readPubkey s (o.program + 8) ≠ key) (keys : AddressesKept s A)
    (wide : ∀ x, W x → Beside o x) (named' : ∀ x, A x → Account x → Beside o x) : Leaves s t key A W where
  handler := h
  kept x ax w sh own := sp.1 key x h sh ax (wide x w) near own other
  named x m ax := sp.2 A x h keys m ax (named' x m ax)

theorem keys_part {s : SvmState} {A B : UInt64 → Prop} (k : AddressesKept s A) (h : ∀ x, B x → A x) : AddressesKept s B :=
  fun m inv x b => k m inv x (h x b)

/-! ### A list of calls, said less precisely -/

/-- Every call of the first list fits the same place of the second. -/
inductive Weaker : List Calls → List Calls → Prop
  | nil : Weaker [] []
  | cons {c d : Calls} {k l : List Calls} (h : ∀ m i, c m i → d m i) (r : Weaker k l) : Weaker (c :: k) (d :: l)

theorem makes_weaker {α : Type} {k : List Calls} {f : SolanaM α} {s : SvmState} (h : Makes k f s) :
    ∀ {l : List Calls}, Weaker k l → Makes l f s := by
  induction h with
  | quiet h => intro l w; cases w; exact .quiet h
  | next q _ ih => intro l w; exact .next q fun x t e => ih x t e w
  | call a z _ ih =>
    intro l w
    cases w with
    | cons h r => exact .call (h _ _ a) z fun rc t e n => ih rc t e n r

/-! ### The claim of the pool -/

/-- Core's order to pay the pool's portfolio its claim on a resolved market (17). Nobody signs; the accounts are the
    DEX, the market and the pool's portfolio. -/
def claimOrder (P : UInt64 → UInt64) : Order where
  program := P Blk.core
  accounts := [(P Blk.dex, 1, 0), (P Blk.market, 1, 0), (P Blk.portfolio, 1, 0)]
  op := 17
  amount := none

theorem beside_claim {s : SvmState} {block x : UInt64} (c : Clear s block 13 x) :
    Beside (claimOrder (fun i => s.readU64 (block + 8 * i))) x := by
  simp only [Beside, claimOrder, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨c _ (by decide), c _ (by decide), c _ (by decide)⟩

theorem beside_positioned {s : SvmState} {block tokens amount x : UInt64} (c : Clear s block 13 x) (d : Aside tokens x) :
    Beside (movesPositioned (fun i => s.readU64 (block + 8 * i)) tokens amount) x := by
  simp only [Beside, movesPositioned, moves, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨c _ (by decide), c _ (by decide), c _ (by decide), d, c _ (by decide), c _ (by decide), c _ (by decide), c _ (by decide)⟩

theorem claim_full {block : UInt64} {s : SvmState} (b : Block s block) (room : 272 ≤ s.stackSp.toNat) :
    Runs [Placed (claimOrder (fun i => s.readU64 (block + 8 * i)))]
      (fun t => Ran 272 s t ∧ Spares (claimOrder (fun i => s.readU64 (block + 8 * i))) s t) (claimResolved block) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := b.low; have h2 := b.high
  unfold claimResolved
  refine .next fun buf s0 al => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : (272 : UInt64).toNat = 272 := rfl
  have at' (i : UInt64) (l : i.toNat < 13) := b.same us.ran l
  refine next_acc <| .next fun _ s1 k1 => next_acc <| .next fun _ s2 k2 => next_acc <| .next fun _ s3 k3 => .next fun _ s4 d1 =>
    .next fun _ _ k4 => .next fun _ s5 k5 => ?_
  steps [entry] at k1
  steps [entry] at k2
  steps [entry] at k3
  obtain ⟨_, _, m1, i1⟩ := k1
  obtain ⟨_, _, m2, i2⟩ := k2
  obtain ⟨_, _, m3, i3⟩ := k3
  obtain rfl := store8_ok.mp d1
  steps [keyAt, acc_ok] at k4
  obtain ⟨rfl, rfl⟩ := k4
  have z : buf.toNat + 256 < 2 ^ 64 := by omega
  have n1 : (256 : UInt64).toNat = 256 := rfl
  have at1 {l : List Seat} {v : SvmState} (f : Filled s0 v buf 88 256 l) (i : UInt64) (k : i.toNat < 13) :
      v.readU64 (block + 8 * i) = s.readU64 (block + 8 * i) := by
    have e := slot h2 k
    exact (f.word (by omega) (by omega)).trans (at' i k)
  have f1 := (Filled.start (b := buf) (i := 88) (n := 256) (s := s0)).add (c := 0) m1 i1 (at' _ (by decide)) rfl (by decide) z
  have f2 := f1.add (c := 1) m2 i2 (at1 f1 _ (by decide)) rfl (by decide) z
  have f3 := f2.add (c := 2) m3 i3 (at1 f2 _ (by decide)) rfl (by decide) z
  have e256 : (buf + 256).toNat = buf.toNat + 256 := plus (by simp; omega)
  have core : (s3.writeU8 (buf + 256) 17).readU64 (block + 8 * Blk.core) = s.readU64 (block + 8 * Blk.core) := by
    have e1 := slot h2 (i := Blk.core) (by decide)
    have e0 : (Blk.core).toNat = 11 := rfl
    rw [(wrote8 _).r64 (by omega) (by omega), at1 f3 _ (by decide)]
  rw [core] at k5
  obtain ⟨hd, w1⟩ := head_ok k5 (by omega)
  have b40 : (buf + 40).toNat = buf.toNat + 40 := plus (by simp; omega)
  have d0 := wrote8 s3 (p := buf + 256) (v := 17)
  have t1 := d0.touched.trans w1.touched
  have all := f3.only.trans t1
  have use : Uses 272 s s5 := ⟨fun x k => (all.mem x (by omega)).trans (us.mem x k), by rw [all.sp]; exact us.low,
    by rw [all.sp]; exact us.room, all.calls.trans us.calls⟩
  have rows := rows_keep t1 _ f3.rows (by simp; omega) (by simp; omega) (fun x h => by simp; omega) (fun x h => by simp; omega)
  have data : s5.mem (buf + 256) = 17 := by
    refine (w1.mem _ (by omega)).trans ?_; simp [SvmState.writeU8]
  have high : ∀ a ∈ (claimOrder (fun i => s.readU64 (block + 8 * i))).accounts, ACC_MEM_LO.toNat ≤ a.1.toNat ∧ a.1.toNat < 2 ^ 62 := by
    intro a m
    simp only [claimOrder, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> exact b.acc _ (by decide)
  exact sent_full (o := claimOrder (fun i => s.readU64 (block + 8 * i))) (d := 256) (len := 1) use e (by omega) rows hd rfl data rfl
    (show (88 : UInt64).toNat + 56 * 3 ≤ 272 by decide) high

instance (a b : UInt64) : Silent (profitIn a b) := by silent [profitIn]
instance (a b : UInt64) : Silent (openProfit a b) := by silent [openProfit]
instance (a b : UInt64) : Reads (profitIn a b) := by only_reads [profitIn]
instance (a b : UInt64) : Reads (openProfit a b) := by only_reads [openProfit]

/-- Whether the pool's portfolio has open profit in this market, as `openProfit` finds it in `s`. -/
def openOf (block : UInt64) (s : SvmState) : Bool :=
  match openProfit (s.readU64 (block + 8 * Blk.portfolio)) (s.readU64 (block + 8 * Blk.market) + 8) s with
  | .ok v _ => v
  | _ => false

/-- The calls of "claim of the pool": one, when the market is resolved and the portfolio has open profit. -/
def claims (block : UInt64) (s : SvmState) : List Calls :=
  if statusOf (s.readU64 (block + 8 * Blk.market)) s = 2 ∧ openOf block s = true then
    [Placed (claimOrder (fun i => s.readU64 (block + 8 * i)))]
  else []

theorem claimPool_runs {block : UInt64} {s : SvmState} {key : Pubkey} {A W : UInt64 → Prop} (b : Block s block) (room : 272 ≤ s.stackSp.toNat)
    (keys : AddressesKept s A) (other : readPubkey s (s.readU64 (block + 8 * Blk.core) + 8) ≠ key)
    (wide : ∀ x, W x → Clear s block 13 x) (named : ∀ x, A x → Account x → Clear s block 13 x) :
    Runs (claims block s) (fun t => Ran 272 s t ∧ Leaves s t key A W) (claimPool block) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by have := b.low; have := b.high; omega
  have still : Ran 272 s s ∧ Leaves s s key A W :=
    ⟨⟨fun _ _ _ => rfl, Nat.le_refl _, Nat.le_add_right _ _⟩, Leaves.stack (Uses.refl s) rfl top⟩
  unfold claimPool claims
  refine next_acc <| .next fun status t1 a1 => ?_
  have q : status = statusOf (s.readU64 (block + 8 * Blk.market)) s := by
    have z : knownMarket (s.readU64 (block + 8 * Blk.market)) s = knownMarket (s.readU64 (block + 8 * Blk.market)) s := rfl
    unfold statusOf knownMarket
    simp only [Bind.bind, SolanaM.bind, a1]
    cases h : (status != marketMalformed) with
    | true => simp [SolanaM.require, Pure.pure, SolanaM.pure]
    | false =>
      have : status = marketMalformed := by simpa using h
      subst this
      simp [SolanaM.require, SolanaM.fail]
  obtain rfl := (reads a1).symm
  by_cases two : status = 2
  · subst two
    rw [ite_eq_right (show ¬ ((2 : UInt64) != 2) = true by decide)]
    refine next_acc <| .next fun found t2 a2 => ?_
    have qo : openOf block s = found := by
      unfold openOf
      rw [show openProfit (s.readU64 (block + 8 * Blk.portfolio)) (s.readU64 (block + 8 * Blk.market) + 8) s = .ok found t2 from a2]
    obtain rfl := (reads a2).symm
    rw [qo]
    cases found with
    | true =>
      rw [ite_eq_left (show statusOf (s.readU64 (block + 8 * Blk.market)) s = 2 ∧ true = true from ⟨q.symm, rfl⟩),
        ite_eq_left (rfl : true = true)]
      have h := claim_full b room
      refine ⟨h.1, fun a t e => ?_⟩
      obtain ⟨r, sp⟩ := h.2 a t e
      exact ⟨r, Leaves.order sp (h.1.handler e) (near (b.acc Blk.core (by decide)) top).1 other keys
        (fun x w => beside_claim (wide x w)) (fun x m ax => beside_claim (named x m ax))⟩
    | false =>
      rw [ite_eq_right (show ¬ (statusOf (s.readU64 (block + 8 * Blk.market)) s = 2 ∧ false = true) from fun h => by cases h.2),
        ite_eq_right (show ¬ false = true by decide)]
      exact .done fun _ t e => by obtain ⟨-, rfl⟩ := pure_ok.mp e; exact still
  · rw [ite_eq_right (show ¬ (statusOf (s.readU64 (block + 8 * Blk.market)) s = 2 ∧ openOf block s = true) from fun h => two (q.trans h.1)),
      ite_eq_left (show (status != 2) = true by simpa using two)]
    exact .done fun _ t e => by obtain ⟨-, rfl⟩ := pure_ok.mp e; exact still

/-! ### Fee settlement, as one step -/

/-- The calls of fee settlement: the accounts `P` of the pool block, the amounts as they stand in `v`. -/
def settleCalls (P : UInt64 → UInt64) (block : UInt64) (v : SvmState) : List Calls :=
  let reward := v.readU64 (P Blk.market + 88 + Mkt.reward)
  let returned := returnedOf block (P Blk.pool + 88) reward v
  let deposit := lpFee (reward - returned) (v.readU64 (P Blk.pool + 88 + Pool.feeCarry)) + returned
  if statusOf (P Blk.market) v = marketGone then []
  else (if reward = 0 then [] else [Placed (rewards P reward)]) ++
    (if deposit = 0 then [] else [Placed (moves P (P Blk.feeEscrow) 6 deposit)])

/-- Fee settlement, with the program named by the pool's own owner field. -/
theorem settle_step {block : UInt64} {v : SvmState} {key : Pubkey} {A W : UInt64 → Prop} (b : Block v block) (room : 1480 ≤ v.stackSp.toNat)
    (own : readPubkey v (v.readU64 (block + 8 * Blk.pool) + 40) = key)
    (size : v.readU64 (v.readU64 (block + 8 * Blk.pool) + 80) = poolSize)
    (magic : v.readU64 (v.readU64 (block + 8 * Blk.pool) + 88) = poolMagic)
    (sh : Shields v key (v.readU64 (block + 8 * Blk.pool)))
    (keys : AddressesKept v A) (hasCore : A (v.readU64 (block + 8 * Blk.core)))
    (other : readPubkey v (v.readU64 (block + 8 * Blk.core) + 8) ≠ key)
    (poolClear : Clear v block 13 (v.readU64 (block + 8 * Blk.pool)))
    (accounts : ∀ x, A x → x = v.readU64 (block + 8 * Blk.pool) ∨ LpFees.Apart x (v.readU64 (block + 8 * Blk.pool)))
    (away : ∀ x, W x → LpFees.Apart x (v.readU64 (block + 8 * Blk.pool)))
    (wide : ∀ x, W x → Clear v block 13 x) (named : ∀ x, A x → Account x → Clear v block 13 x) :
    Runs (settleCalls (fun i => v.readU64 (block + 8 * i)) block v)
      (fun t => Ran 1480 v t ∧ Leaves v t key A W ∧
        (∀ a, Inside (v.readU64 (block + 8 * Blk.pool)) a →
          (∀ f ∈ feeFields, a.toNat < (v.readU64 (block + 8 * Blk.pool) + 88 + f.1).toNat ∨
            (v.readU64 (block + 8 * Blk.pool) + 88 + f.1).toNat + f.2 ≤ a.toNat) → t.mem a = v.mem a))
      (settleFees block (v.readU64 (block + 8 * Blk.pool) + 88)) v := by
  have ip : IsPool v (v.readU64 (block + 8 * Blk.pool)) (v.readU64 (block + 8 * Blk.pool) + 40) := ⟨rfl, size, magic⟩
  have h := settle_runs b room ip (own.symm ▸ sh) (keys_part keys (fun _ h => h ▸ hasCore)) (own.symm ▸ other)
    (named _ hasCore (b.acc _ (by decide))) poolClear
  refine ⟨h.1, fun a t e => ?_⟩
  obtain ⟨handler, z⟩ := h.2 a t e
  refine ⟨z.ran, ⟨handler, fun x ax w shx o => ?_, fun x m ax => ?_⟩, z.rest⟩
  · exact z.others x ax (away x w) (wide x w) (own.symm ▸ shx) (o.trans own.symm)
  · exact z.named A x keys m ax (named x m ax) (accounts x m)

theorem settleCalls_congr {P Q : UInt64 → UInt64} {block : UInt64} {v : SvmState} (h : ∀ j : UInt64, j.toNat < 13 → P j = Q j) :
    settleCalls P block v = settleCalls Q block v := by
  simp only [settleCalls, rewards, moves]
  rw [h Blk.pool (by decide), h Blk.market (by decide), h Blk.feeEscrow (by decide), h Blk.core (by decide), h Blk.dex (by decide),
    h Blk.reward (by decide), h Blk.quote (by decide), h Blk.vault (by decide), h Blk.token (by decide), h Blk.portfolio (by decide)]

/-! ### Reading the pool's values -/

instance (a : UInt64) : Silent (holdsPosition a) := by silent [holdsPosition, openBit, legOpen]
instance (a : UInt64) : Silent (pendingProfit a) := by silent [pendingProfit, addProfit]
instance (a : UInt64) : Reads (holdsPosition a) := by only_reads [holdsPosition, openBit, legOpen]
instance (a : UInt64) : Reads (pendingProfit a) := by only_reads [pendingProfit, addProfit]
instance (a : UInt64) : Silent (supply a) := by silent [supply]
instance (a : UInt64) : Reads (supply a) := by only_reads [supply]
instance (a b : UInt64) : Silent (sum64 a b) := by silent [sum64]
instance (a b : UInt64) : Silent (readValues a b) := by silent [readValues, sum64, supply]

/-- One leg of the pool's portfolio added to the pending profit, as `addProfit` adds it: the profit of an active leg, the
    sum staying at the largest 64-bit number. -/
def legProfit (s : SvmState) (portfolio sum off : UInt64) : UInt64 :=
  if s.readU8 (portfolio + 88 + off) == 0 then sum
  else if s.readU64 (portfolio + 88 + (off + Leg.profit)) > 0xffffffffffffffff - sum then 0xffffffffffffffff
  else sum + s.readU64 (portfolio + 88 + (off + Leg.profit))

/-- The pending profit `R` of the portfolio as it stands in `s`: its eight legs, one after another. -/
def profitOf (s : SvmState) (p : UInt64) : UInt64 :=
  legProfit s p (legProfit s p (legProfit s p (legProfit s p (legProfit s p (legProfit s p (legProfit s p (legProfit s p 0
    Pfl.legs) (Pfl.legs + 104)) (Pfl.legs + 208)) (Pfl.legs + 312)) (Pfl.legs + 416)) (Pfl.legs + 520)) (Pfl.legs + 624))
    (Pfl.legs + 728)

theorem leg_profit_ok {p sum off leg r : UInt64} {s t : SvmState} (h : addProfit sum leg s = .ok r t) (e : leg = p + 88 + off) :
    t = s ∧ r = legProfit s p sum off := by
  have at' : leg + Leg.profit = p + 88 + (off + Leg.profit) := by rw [e, UInt64.add_assoc (p + 88)]
  have zero : leg + Leg.active = leg := UInt64.add_zero leg
  unfold addProfit at h
  obtain ⟨b, _, a, h⟩ := bind_ok.mp h
  obtain ⟨x, y⟩ := load8_ok.mp a
  rw [y] at h
  rw [zero, e] at x
  unfold legProfit
  split at h
  · rename_i z
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    rw [x] at z
    exact ⟨rfl, (ite_eq_left z).symm⟩
  · rename_i z
    rw [x] at z
    obtain ⟨v, _, c, h⟩ := bind_ok.mp h
    obtain ⟨x2, y2⟩ := load64_ok.mp c
    rw [y2] at h
    rw [at'] at x2
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    rw [ite_eq_right z, x2]
    exact ⟨rfl, rfl⟩

theorem profit_ok {p r : UInt64} {s t : SvmState} (h : pendingProfit p s = .ok r t) : r = profitOf s p := by
  have next {sum off leg : UInt64} {f : UInt64 → SolanaM UInt64} {u v : SvmState} {x : UInt64} (e : leg = p + 88 + off)
      (h : (addProfit sum leg >>= f) u = .ok x v) : f (legProfit u p sum off) u = .ok x v := by
    obtain ⟨y, w, a, h⟩ := bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := leg_profit_ok a e
    exact h
  unfold pendingProfit at h
  dsimp only [AccountView.dataPtr] at h
  replace h := next (off := Pfl.legs) rfl h
  replace h := next (off := Pfl.legs + 104) (by rw [UInt64.add_assoc (p + 88)]; try rfl) h
  replace h := next (off := Pfl.legs + 208) (by rw [UInt64.add_assoc (p + 88)]; try rfl) h
  replace h := next (off := Pfl.legs + 312) (by rw [UInt64.add_assoc (p + 88)]; try rfl) h
  replace h := next (off := Pfl.legs + 416) (by rw [UInt64.add_assoc (p + 88)]; try rfl) h
  replace h := next (off := Pfl.legs + 520) (by rw [UInt64.add_assoc (p + 88)]; try rfl) h
  replace h := next (off := Pfl.legs + 624) (by rw [UInt64.add_assoc (p + 88)]; try rfl) h
  exact (leg_profit_ok h (off := Pfl.legs + 728) (by rw [UInt64.add_assoc (p + 88)]; rfl)).2

/-- The pending profit is read from the data of the portfolio alone. -/
theorem profitOf_above {s t : SvmState} (h : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a) {p : UInt64}
    (ap : Account p) : profitOf t p = profitOf s p := by
  have b (o : UInt64) (l : o.toNat ≤ 4000) : t.readU8 (p + 88 + o) = s.readU8 (p + 88 + o) := by
    have e : (88 + o).toNat = 88 + o.toNat := plus (by change 88 + o.toNat < 2 ^ 64; omega)
    have := ap.1; have := ap.2
    rw [UInt64.add_assoc]
    exact h _ (by rw [plus (by omega)]; omega)
  have w (o : UInt64) (l : o.toNat ≤ 4096) : t.readU64 (p + 88 + o) = s.readU64 (p + 88 + o) := by
    have f := field_high ap l
    exact read64_same (by omega) fun a a1 _ => h a (by omega)
  have leg (sum off : UInt64) (l : off.toNat ≤ 1000) (l' : (off + Leg.profit).toNat ≤ 4096) : legProfit t p sum off = legProfit s p sum off := by
    simp only [legProfit, b off (by omega), w _ l']
  simp only [profitOf]
  rw [leg _ (Pfl.legs + 728) (by decide) (by decide), leg _ (Pfl.legs + 624) (by decide) (by decide),
    leg _ (Pfl.legs + 520) (by decide) (by decide), leg _ (Pfl.legs + 416) (by decide) (by decide),
    leg _ (Pfl.legs + 312) (by decide) (by decide), leg _ (Pfl.legs + 208) (by decide) (by decide),
    leg _ (Pfl.legs + 104) (by decide) (by decide), leg _ Pfl.legs (by decide) (by decide)]

/-- What `readValues` puts on the stack: the equity, the number of shares (the supply and the locked ones) and the
    capital, all as they stand in `s`. -/
structure Values (s t : SvmState) (block v : UInt64) : Prop where
  wrote : Wrote v.toNat 64 s t
  equity : t.readU64 (v + Val.equity) =
    s.readU64 (s.readU64 (block + 8 * Blk.portfolio) + 88 + Pfl.capital) + s.readU64 (s.readU64 (block + 8 * Blk.portfolio) + 88 + Pfl.lockedMm)
  total : t.readU64 (v + Val.total) =
    s.readU64 (s.readU64 (block + 8 * Blk.shareMint) + 88 + mintSupply) + s.readU64 (s.readU64 (block + 8 * Blk.pool) + 88 + Pool.lockedShares)
  capital : t.readU64 (v + Val.capital) = s.readU64 (s.readU64 (block + 8 * Blk.portfolio) + 88 + Pfl.capital)
  ordinary : t.readU64 (v + Val.ordinary) = s.readU64 (s.readU64 (block + 8 * Blk.shareMint) + 88 + mintSupply)
  available : t.readU64 (v + Val.available) = availableQuote (s.readU64 (s.readU64 (block + 8 * Blk.portfolio) + 88 + Pfl.capital))
    (s.readU64 (s.readU64 (block + 8 * Blk.portfolio) + 88 + Pfl.capital) + s.readU64 (s.readU64 (block + 8 * Blk.portfolio) + 88 + Pfl.lockedMm))
    (s.readU64 (s.readU64 (block + 8 * Blk.portfolio) + 88 + Pfl.margin))
  profit : t.readU64 (v + Val.profit) = profitOf s (s.readU64 (block + 8 * Blk.portfolio))
  locked : t.readU64 (v + Val.locked) = s.readU64 (s.readU64 (block + 8 * Blk.pool) + 88 + Pool.lockedShares)
  /-- The program's check that the sum of the shares fits: `T` is not below the supply. -/
  fits : (s.readU64 (s.readU64 (block + 8 * Blk.shareMint) + 88 + mintSupply)).toNat ≤ (t.readU64 (v + Val.total)).toNat
  /-- The program's check that the sum of the equity fits: `E` is not below the capital. -/
  equityFits : (s.readU64 (s.readU64 (block + 8 * Blk.portfolio) + 88 + Pfl.capital)).toNat ≤ (t.readU64 (v + Val.equity)).toNat

theorem values_ok {block v : UInt64} {u : Unit} {s t : SvmState} (h : readValues block v s = .ok u t)
    (low : v.toNat + 64 ≤ ACC_MEM_LO.toNat) (port : Account (s.readU64 (block + 8 * Blk.portfolio))) : Values s t block v := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have at' (o : UInt64) (l : o.toNat ≤ 56) : (v + o).toNat = v.toNat + o.toNat := plus (by omega)
  have e0 : (v + Val.ordinary).toNat = v.toNat := at' 0 (by decide)
  have e8 : (v + Val.locked).toNat = v.toNat + 8 := at' 8 (by decide)
  have e16 : (v + Val.total).toNat = v.toNat + 16 := at' 16 (by decide)
  have e24 : (v + Val.capital).toNat = v.toNat + 24 := at' 24 (by decide)
  have e32 : (v + Val.equity).toNat = v.toNat + 32 := at' 32 (by decide)
  have e40 : (v + Val.profit).toNat = v.toNat + 40 := at' 40 (by decide)
  have e48 : (v + Val.available).toNat = v.toNat + 48 := at' 48 (by decide)
  have e56 : (v + Val.positioned).toNat = v.toNat + 56 := at' 56 (by decide)
  steps [readValues, acc_ok, dataAt, supply, sum64] at h
  obtain ⟨c1, c2, a1, u1, pp, a2, u2, hp, rfl⟩ := h
  have profit := profit_ok pp
  obtain rfl := (reads pp).symm
  obtain rfl := (reads hp).symm
  have w (y : SvmState) (o x : UInt64) (l : o.toNat ≤ 56) : Wrote v.toNat 64 y (y.writeU64 (v + o) x) := by
    have e := at' o l
    exact (wrote64 y (p := v + o) (v := x) (by omega)).wide (by omega) (by omega)
  have w0 (y : SvmState) (x : UInt64) : Wrote v.toNat 64 y (y.writeU64 v x) :=
    (wrote64 y (p := v) (v := x) (by omega)).wide (Nat.le_refl _) (by omega)
  have keep (y : SvmState) (o p x : UInt64) (l : o.toNat ≤ 56) (lp : p.toNat ≤ 56) (d : o.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ o.toNat) :
      (y.writeU64 (v + p) x).readU64 (v + o) = y.readU64 (v + o) := by
    have e := at' o l; have e' := at' p lp
    exact (wrote64 y (p := v + p) (v := x) (by omega)).r64 (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?lockedWord, ?_, ?equityWord⟩
  case equityWord =>
    have fit : s.readU64 (s.readU64 (block + 8 * Blk.portfolio) + 88 + Pfl.lockedMm) ≤
        18446744073709551615 - s.readU64 (s.readU64 (block + 8 * Blk.portfolio) + 88 + Pfl.capital) := of_decide_eq_true c1
    have q := UInt64.le_iff_toNat_le.mp fit
    have cap := (s.readU64 (s.readU64 (block + 8 * Blk.portfolio) + 88 + Pfl.capital)).toNat_lt
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by change _ ≤ 2 ^ 64 - 1; omega))] at q
    have q' : (s.readU64 (s.readU64 (block + 8 * Blk.portfolio) + 88 + Pfl.lockedMm)).toNat ≤
        2 ^ 64 - 1 - (s.readU64 (s.readU64 (block + 8 * Blk.portfolio) + 88 + Pfl.capital)).toNat := q
    have sum : (s.readU64 (s.readU64 (block + 8 * Blk.portfolio) + 88 + Pfl.capital) +
        s.readU64 (s.readU64 (block + 8 * Blk.portfolio) + 88 + Pfl.lockedMm)).toNat =
        (s.readU64 (s.readU64 (block + 8 * Blk.portfolio) + 88 + Pfl.capital)).toNat +
        (s.readU64 (s.readU64 (block + 8 * Blk.portfolio) + 88 + Pfl.lockedMm)).toNat := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [keep _ Val.equity Val.positioned _ (by decide) (by decide) (by decide), keep _ Val.equity Val.available _ (by decide) (by decide) (by decide),
      keep _ Val.equity Val.profit _ (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
    refine Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq sum.symm)
  case lockedWord =>
    rw [keep _ Val.locked Val.positioned _ (by decide) (by decide) (by decide), keep _ Val.locked Val.available _ (by decide) (by decide) (by decide),
      keep _ Val.locked Val.profit _ (by decide) (by decide) (by decide), keep _ Val.locked Val.equity _ (by decide) (by decide) (by decide),
      keep _ Val.locked Val.capital _ (by decide) (by decide) (by decide), keep _ Val.locked Val.total _ (by decide) (by decide) (by decide),
      SvmState.readU64_writeU64_same]
    try rfl
  · exact ((((((w0 s _).also (w _ Val.locked _ (by decide))).also (w _ Val.total _ (by decide))).also (w _ Val.capital _ (by decide))).also
      (w _ Val.equity _ (by decide))).also (w _ Val.profit _ (by decide))).also (w _ Val.available _ (by decide)) |>.also (w _ Val.positioned _ (by decide))
  · rw [keep _ Val.equity Val.positioned _ (by decide) (by decide) (by decide), keep _ Val.equity Val.available _ (by decide) (by decide) (by decide),
      keep _ Val.equity Val.profit _ (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]; rfl
  · rw [keep _ Val.total Val.positioned _ (by decide) (by decide) (by decide), keep _ Val.total Val.available _ (by decide) (by decide) (by decide),
      keep _ Val.total Val.profit _ (by decide) (by decide) (by decide), keep _ Val.total Val.equity _ (by decide) (by decide) (by decide),
      keep _ Val.total Val.capital _ (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]; rfl
  · rw [keep _ Val.capital Val.positioned _ (by decide) (by decide) (by decide), keep _ Val.capital Val.available _ (by decide) (by decide) (by decide),
      keep _ Val.capital Val.profit _ (by decide) (by decide) (by decide), keep _ Val.capital Val.equity _ (by decide) (by decide) (by decide),
      SvmState.readU64_writeU64_same]; rfl
  · have o (y : SvmState) (p x : UInt64) (lp : p.toNat ≤ 56) (d : 8 ≤ p.toNat) : (y.writeU64 (v + p) x).readU64 v = y.readU64 v := by
      have e' := at' p lp
      exact (wrote64 y (p := v + p) (v := x) (by omega)).r64 (by omega) (by omega)
    rw [show v + Val.ordinary = v from UInt64.add_zero v, o _ Val.positioned _ (by decide) (by decide), o _ Val.available _ (by decide) (by decide),
      o _ Val.profit _ (by decide) (by decide), o _ Val.equity _ (by decide) (by decide), o _ Val.capital _ (by decide) (by decide),
      o _ Val.total _ (by decide) (by decide), o _ Val.locked _ (by decide) (by decide), SvmState.readU64_writeU64_same]; rfl
  · rw [keep _ Val.available Val.positioned _ (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
    refine congrArg (availableQuote _ _) ?_
    have high := field_high port (o := Pfl.margin) (by decide)
    refine (((((((w0 s _).also (w _ Val.locked _ (by decide))).also (w _ Val.total _ (by decide))).also (w _ Val.capital _ (by decide))).also
      (w _ Val.equity _ (by decide))).also (w _ Val.profit _ (by decide))).r64 (Or.inr ?_) ?_)
    · exact Nat.le_trans low high.1
    · exact Nat.le_of_lt high.2
  · rw [keep _ Val.profit Val.positioned _ (by decide) (by decide) (by decide),
      keep _ Val.profit Val.available _ (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same, profit]
    refine profitOf_above (fun a l => ?_) port
    exact (((((w0 s _).also (w _ Val.locked _ (by decide))).also (w _ Val.total _ (by decide))).also (w _ Val.capital _ (by decide))).also
      (w _ Val.equity _ (by decide))).mem a (.inr (by omega))
  · have no : (s.readU64 (s.readU64 (block + 8 * Blk.pool) + 88 + Pool.lockedShares)).toNat ≤
        2 ^ 64 - 1 - (s.readU64 (s.readU64 (block + 8 * Blk.shareMint) + 88 + mintSupply)).toNat := by
      have fit : s.readU64 (s.readU64 (block + 8 * Blk.pool) + 88 + Pool.lockedShares) ≤
          18446744073709551615 - s.readU64 (s.readU64 (block + 8 * Blk.shareMint) + 88 + mintSupply) := of_decide_eq_true c2
      have q := UInt64.le_iff_toNat_le.mp fit
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        have := (s.readU64 (s.readU64 (block + 8 * Blk.shareMint) + 88 + mintSupply)).toNat_lt
        change _ ≤ 2 ^ 64 - 1; omega))] at q
      exact q
    have sum : (s.readU64 (s.readU64 (block + 8 * Blk.shareMint) + 88 + mintSupply) +
        s.readU64 (s.readU64 (block + 8 * Blk.pool) + 88 + Pool.lockedShares)).toNat =
        (s.readU64 (s.readU64 (block + 8 * Blk.shareMint) + 88 + mintSupply)).toNat +
        (s.readU64 (s.readU64 (block + 8 * Blk.pool) + 88 + Pool.lockedShares)).toNat := by
      rw [UInt64.toNat_add]
      have := (s.readU64 (s.readU64 (block + 8 * Blk.shareMint) + 88 + mintSupply)).toNat_lt
      exact Nat.mod_eq_of_lt (by omega)
    rw [keep _ Val.total Val.positioned _ (by decide) (by decide) (by decide), keep _ Val.total Val.available _ (by decide) (by decide) (by decide),
      keep _ Val.total Val.profit _ (by decide) (by decide) (by decide), keep _ Val.total Val.equity _ (by decide) (by decide) (by decide),
      keep _ Val.total Val.capital _ (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
    refine Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq sum.symm)

/-! ### The accounts an instruction checks before it calls anybody -/

theorem shift (arr i : UInt64) : arr + 8 + 8 * i = arr + 8 * (i + 1) := by
  rw [UInt64.mul_add, UInt64.mul_one, UInt64.add_assoc, UInt64.add_comm 8]

/-- The pool block is the instruction's accounts from the second on. -/
theorem block_clear {s : SvmState} {arr x : UInt64} {n : Nat} (h : Clear s arr n x) (le : 14 ≤ n) :
    Clear s (arr + 8) 13 x := fun j l => by
  have j1 : (j + 1).toNat = j.toNat + 1 := plus (by simp; omega)
  rw [shift]; exact h (j + 1) (by omega)

theorem block_writable {block : UInt64} {u : Unit} {s t : SvmState} (h : blockWritable block s = .ok u t) : t = s := by
  steps [blockWritable, acc_ok] at h
  obtain ⟨_, _, h1, _, _, h2, _, _, h3, _, _, h4, _, _, h5, _, _, h6, h7⟩ := h
  obtain rfl := writes_ok h1
  obtain rfl := writes_ok h2
  obtain rfl := writes_ok h3
  obtain rfl := writes_ok h4
  obtain rfl := writes_ok h5
  obtain rfl := writes_ok h6
  exact writes_ok h7

theorem address_uses {packed key program target r : UInt64} {s t : SvmState} (h : addressDiff packed key program target s = .ok r t)
    (room : 184 ≤ s.stackSp.toNat) : Uses 184 s t := by
  steps [addressDiff] at h
  obtain ⟨m, _, al, _, _, h1, h2⟩ := h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  have n : seedBlock.toNat = 184 := rfl
  have top := s.stackSp.toBitVec.isLt
  have w : UInt64.toNat m + 176 < 2 ^ 64 := by have : s.stackSp.toNat < 2 ^ 64 := top; omega
  exact us.wrote ((start_wrote h1 (by decide) w).also (diff_wrote h2 (by decide) w)) (by omega)

/-- The bindings of the pool block that the money depends on: the share mint is the pool's, the quote mint and the Token
    program are the ones named in the program. -/
theorem bindings_ok {block p program : UInt64} {u : Unit} {s t : SvmState} (h : blockBindings block p program s = .ok u t) (b : Block s block)
    (room : 184 ≤ s.stackSp.toNat) :
    Uses 184 s t ∧ readPubkey s (s.readU64 (block + 8 * Blk.shareMint) + 8) = readPubkey s (p + Pool.shareMint) ∧
      readPubkey s (s.readU64 (block + 8 * Blk.quote) + 8) = quoteMint ∧ readPubkey s (s.readU64 (block + 8 * Blk.token) + 8) = tokenProgram ∧
      readPubkey s (s.readU64 (block + 8 * Blk.market) + 8) = readPubkey s (p + Pool.market) ∧
      readPubkey s (s.readU64 (block + 8 * Blk.portfolio) + 8) = readPubkey s (p + Pool.portfolio) ∧
      readPubkey s (s.readU64 (block + 8 * Blk.core) + 8) = coreProgram := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by have := b.low; have := b.high; omega
  steps [blockBindings, marketBindings, paymentBindings, acc_ok, keyAt, key_ok, requireQuoteMint, requireTokenProgram, requireCore, is_ok] at h
  obtain ⟨share, mk, pf, -, _, ⟨_, v, d, -, -, -, -, quote, token, core, same⟩, -, fin⟩ := h
  have us := address_uses d room
  have at' (i : UInt64) (l : i.toNat < 13) : v.readU64 (block + 8 * i) = s.readU64 (block + 8 * i) := b.same us.ran l
  have name (i : UInt64) (l : i.toNat < 13) : readPubkey v (s.readU64 (block + 8 * i) + 8) = readPubkey s (s.readU64 (block + 8 * i) + 8) :=
    us.name (near (b.acc i l) top).1 (by decide)
  refine ⟨by rw [fin, same]; exact us, share, ?_, ?_, mk, pf, ?_⟩
  · have q := of_decide_eq_true quote
    rw [show AccountView.keyPtr (v.readU64 (block + 8 * Blk.quote)) = v.readU64 (block + 8 * Blk.quote) + 8 from rfl, at' _ (by decide), name _ (by decide)] at q
    exact q
  · have q := of_decide_eq_true token
    rw [show AccountView.keyPtr (v.readU64 (block + 8 * Blk.token)) = v.readU64 (block + 8 * Blk.token) + 8 from rfl, at' _ (by decide), name _ (by decide)] at q
    exact q
  · have q := of_decide_eq_true core
    rw [show AccountView.keyPtr (v.readU64 (block + 8 * Blk.core)) = v.readU64 (block + 8 * Blk.core) + 8 from rfl, at' _ (by decide), name _ (by decide)] at q
    exact q

/-- The fee escrow of the block is the pool's. -/
theorem escrow_ok {block p program : UInt64} {u : Unit} {s t : SvmState} (h : blockBindings block p program s = .ok u t) (b : Block s block)
    (room : 184 ≤ s.stackSp.toNat) (np : Near s p) :
    readPubkey s (s.readU64 (block + 8 * Blk.feeEscrow) + 8) = readPubkey s (p + Pool.feeEscrow) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by have := b.low; have := b.high; omega
  steps [blockBindings, marketBindings, paymentBindings, acc_ok, keyAt, key_ok, requireQuoteMint, requireTokenProgram, requireCore, is_ok] at h
  obtain ⟨-, -, -, -, _, ⟨_, v, d, -, escrow, -⟩, -, -⟩ := h
  have us := address_uses d room
  have at' : v.readU64 (block + 8 * Blk.feeEscrow) = s.readU64 (block + 8 * Blk.feeEscrow) := b.same us.ran (by decide)
  rw [at', us.name (near (b.acc Blk.feeEscrow (by decide)) top).1 (by decide), us.name np (by decide)] at escrow
  exact escrow

instance (a b c : UInt64) (d : UInt64) : Silent (addressDiff a b c d) := by silent [addressDiff]
instance (a : UInt64) : Silent (blockWritable a) := by silent [blockWritable]
instance (a b : UInt64) : Silent (marketBindings a b) := by silent [marketBindings]
instance (a : UInt64) : Silent (requireCore a) := by silent [requireCore]
instance (a b c : UInt64) : Silent (paymentBindings a b c) := by silent [paymentBindings]
instance (a b c : UInt64) : Silent (blockBindings a b c) := by silent [blockBindings]
instance (a b c : UInt64) : Silent (checkRedeemer a b c) := by silent [checkRedeemer]

/-- What `checkRedeemer` has established when it succeeds: `a i` is the account at position `i` of the instruction. -/
structure Redeemer (s : SvmState) (program data : UInt64) (a : UInt64 → UInt64) : Prop where
  /-- The holder signed. -/
  signed : s.readU8 (a 0 + 1) ≠ 0
  /-- The pool is a pool of this program; the share mint, the quote mint and the Token program are the right ones. -/
  pool : IsPool s (a 1) program
  mint : readPubkey s (a 2 + 8) = readPubkey s (a 1 + 88 + Pool.shareMint)
  quote : readPubkey s (a 10 + 8) = quoteMint
  token : readPubkey s (a 11 + 8) = tokenProgram
  /-- The market and the portfolio are the pool's, and Core is the Core program. -/
  market : readPubkey s (a 3 + 8) = readPubkey s (a 1 + 88 + Pool.market)
  portfolio : readPubkey s (a 4 + 8) = readPubkey s (a 1 + 88 + Pool.portfolio)
  core : readPubkey s (a 12 + 8) = coreProgram
  /-- The share account is a token account of the share mint whose owner is the signer. -/
  source : readPubkey s (a 14 + 40) = tokenProgram ∧ s.readU64 (a 14 + 80) = tokenSize ∧ readPubkey s (a 14 + 88) = readPubkey s (a 2 + 8) ∧
    readPubkey s (a 14 + 88 + Tok.owner) = readPubkey s (a 0 + 8)
  /-- At least one share is redeemed, and no more than the account holds. -/
  covered : s.readU64 (data + 1) ≠ 0 ∧ s.readU64 (data + 1) ≤ s.readU64 (a 14 + 88 + tokenAmount)
  unlocked : s.readU64 (a 1 + 88 + Pool.lockedShares) = 0

theorem redeemer_ok {arr data program p : UInt64} {s t : SvmState} (h : checkRedeemer arr data program s = .ok p t) (i : Input s arr 16)
    (dn : Near s data) (room : 4096 ≤ s.stackSp.toNat) :
    p = s.readU64 (arr + 8 * 1) + 88 ∧ Uses 368 s t ∧ Redeemer s program data (fun j => s.readU64 (arr + 8 * j)) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have in' (k : UInt64) (l : k.toNat < 16) : Near s (s.readU64 (arr + 8 * k)) ∧ Near s (s.readU64 (arr + 8 * k) + 88) := near (i.acc k l) top
  have e8 : (arr + 8).toNat = arr.toNat + 8 := plus (by simp; omega)
  have b : Block s (arr + 8) := ⟨by omega, by omega, fun j l => by
    have j1 : (j + 1).toNat = j.toNat + 1 := plus (by simp; omega)
    rw [shift]; exact i.acc (j + 1) (by omega)⟩
  steps [checkRedeemer, acc_ok, signed_ok, keyAt] at h
  obtain ⟨signed, _, _, w1, _, _, bw, _, _, w2, _, _, w3, _, _, pl, _, _, bb, _, _, tk, yes, a_3, _, bal, shares, _, _, km, -, locked, rfl, rfl⟩ := h
  have e1 := writes_ok w1
  rw [e1] at bw
  have e2 := block_writable bw
  rw [e2] at w2
  have e3 := writes_ok w2
  rw [e3] at w3
  have e4 := writes_ok w3
  rw [e4] at pl
  obtain ⟨rfl, u1, isPool⟩ := pool_ok pl (by omega)
  have b1 := b.keep u1.ran
  obtain ⟨u2, share, quote, token, market, portfolio, core⟩ := bindings_ok bb b1 (by have := u1.room; omega)
  obtain ⟨rfl, held⟩ := tokens_ok tk
  obtain ⟨ksource, kmint, ksize, kowner⟩ : _ ∧ _ ∧ _ ∧ _ := by
    obtain ⟨k1, k2, k3, k4⟩ := held yes
    exact ⟨k1, k3, k2, k4⟩
  have u := u1.trans u2
  obtain ⟨rfl, -⟩ : a_3 = _ ∧ _ := by steps [balance] at bal; exact bal
  have ut : Uses (184 + 184) s t := by rw [reads km, reads bal]; exact u
  have at1 (j : UInt64) (l : j.toNat < 16) := i.same u1.ran j l
  have at2 (j : UInt64) (l : j.toNat < 16) := i.same u.ran j l
  rw [shift, show Blk.shareMint + 1 = (2 : UInt64) by decide, at1 2 (by decide), u1.name (in' 2 (by decide)).1 (by decide),
    u1.name (in' 1 (by decide)).2 (by decide)] at share
  rw [shift, show Blk.quote + 1 = (10 : UInt64) by decide, at1 10 (by decide), u1.name (in' 10 (by decide)).1 (by decide)] at quote
  rw [shift, show Blk.token + 1 = (11 : UInt64) by decide, at1 11 (by decide), u1.name (in' 11 (by decide)).1 (by decide)] at token
  rw [shift, show Blk.market + 1 = (3 : UInt64) by decide, at1 3 (by decide), u1.name (in' 3 (by decide)).1 (by decide),
    u1.name (in' 1 (by decide)).2 (by decide)] at market
  rw [shift, show Blk.portfolio + 1 = (4 : UInt64) by decide, at1 4 (by decide), u1.name (in' 4 (by decide)).1 (by decide),
    u1.name (in' 1 (by decide)).2 (by decide)] at portfolio
  rw [shift, show Blk.core + 1 = (12 : UInt64) by decide, at1 12 (by decide), u1.name (in' 12 (by decide)).1 (by decide)] at core
  rw [at2 14 (by decide), u.name (in' 14 (by decide)).1 (by decide)] at ksource
  rw [at2 14 (by decide), at2 2 (by decide), u.name (in' 14 (by decide)).1 (by decide), u.name (in' 2 (by decide)).1 (by decide)] at kmint
  rw [at2 14 (by decide), u.word (in' 14 (by decide)).1 (by decide)] at ksize
  rw [at2 14 (by decide), at2 0 (by decide), u.name (in' 14 (by decide)).2 (by decide),
    show AccountView.keyPtr (s.readU64 (arr + 8 * 0)) = s.readU64 (arr + 8 * 0) + 8 from rfl, u.name (in' 0 (by decide)).1 (by decide)] at kowner
  rw [at2 14 (by decide), u.word dn (by decide),
    show AccountView.dataPtr (s.readU64 (arr + 8 * 14)) = s.readU64 (arr + 8 * 14) + 88 from rfl, u.word (in' 14 (by decide)).2 (by decide),
    Bool.and_eq_true] at shares
  rw [ut.word (in' 1 (by decide)).2 (by decide)] at locked
  exact ⟨rfl, ut, signed, isPool, share, quote, token, market, portfolio, core, ⟨ksource, ksize, kmint, kowner⟩,
    ⟨bne_iff_ne.mp shares.1, of_decide_eq_true shares.2⟩, eq_of_beq locked⟩

/-! ### Burning shares -/

/-- The Token program's order to burn `amount` out of `account`, signed by `authority` (8). -/
def burnOrder (token account mint authority amount : UInt64) : Order where
  program := token
  accounts := [(account, 1, 0), (mint, 1, 0), (authority, 0, 1)]
  op := 8
  amount := some amount

/-! Where the later writes of `tokenBurn` lie, seen from the three account infos; `B` is the start of its block. -/

theorem apart1 (B x : Nat) (h : (B + 144 ≤ x ∧ x < B + 144 + 56 ∨ B + 200 ≤ x ∧ x < B + 200 + 56) ∨ B ≤ x ∧ x < B + 40) : x < B + 96 ∨ B + 96 + 8 ≤ x := by omega
theorem apart2 (B x : Nat) (h : B + 200 ≤ x ∧ x < B + 200 + 56 ∨ B ≤ x ∧ x < B + 40) : x < B + 152 ∨ B + 152 + 8 ≤ x := by omega
theorem apart3 (B x : Nat) (h : B ≤ x ∧ x < B + 40) : x < B + 208 ∨ B + 208 + 8 ≤ x := by omega

theorem below (B n : Nat) (h : B + 272 < 2 ^ 64) (l : n ≤ 264) : B + n + 8 < 2 ^ 64 := by omega

/-! ### What a Burn of the built-in Token program changes -/

/-- The Burn branch of the built-in handler: either no byte differs, or the source and the mint are writable accounts of
    the sizes of a token account and a mint, the supply covers the amount, and the result is the writes of the handler. -/
theorem burn_shape {m : UInt64 → UInt8} {inv : CpiInvocation} (token : memReadPubkey m inv.progKeyPtr = tokenProgram)
    (op : m inv.dataPtr = 8) :
    (defaultCpiHandler m inv).2 = m ∨
      ∃ (src mint : CpiAccountInfo) (rest : List CpiAccountInfo) (amt left : UInt64) (m0 : UInt64 → UInt8),
        resolveDefaultCpiInfos m inv = some (src :: mint :: rest) ∧ cpiCalleeIsWritable m inv 0 src = true ∧
        cpiCalleeIsWritable m inv 1 mint = true ∧ memEq32 m mint.ownerPtr inv.progKeyPtr = true ∧ mint.dataLen = 82 ∧
        src.dataLen = 165 ∧ amt ≤ memReadU64 m (mint.dataPtr + 36) ∧
        (m0 = m ∨ m0 = memWriteU64 m (src.dataPtr + 121) left ∨
          m0 = memWriteU32 (memWriteU64 m (src.dataPtr + 121) left) (src.dataPtr + 72) 0) ∧
        (defaultCpiHandler m inv).2 = memWriteU64 (memWriteU64 m0 (src.dataPtr + 64) (memReadU64 m (src.dataPtr + 64) - amt))
          (mint.dataPtr + 36) (memReadU64 m (mint.dataPtr + 36) - amt) := by
  unfold memReadPubkey tokenProgram at token
  simp only [Pubkey.mk.injEq] at token
  obtain ⟨w0, w1, w2, w3⟩ := token
  unfold defaultCpiHandler
  cases res : resolveDefaultCpiInfos m inv with
  | none => exact .inl rfl
  | some r =>
    dsimp -zeta only
    simp (config := { zeta := true }) only [w0, w1, w2, w3, op]
    rw [ite_eq_right (show ¬ (TOKEN_PROGRAM_0 ||| TOKEN_PROGRAM_1 ||| TOKEN_PROGRAM_2 ||| TOKEN_PROGRAM_3 == 0) = true by decide),
      ite_eq_left (show (TOKEN_PROGRAM_0 == 0x93a165d7e1f6dd06 && TOKEN_PROGRAM_1 == 0xac79ebce46e1cbd9 &&
        TOKEN_PROGRAM_2 == 0x91375b5fed85b41c && TOKEN_PROGRAM_3 == 0xa900ff7e85f58c3a) = true by decide)]
    by_cases short : inv.dataLen < 1
    · rw [ite_eq_left short]; exact .inl rfl
    rw [ite_eq_right short, ite_eq_right (show ¬ ((8 : UInt8) == 3) = true by decide), ite_eq_right (show ¬ ((8 : UInt8) == 12) = true by decide),
      ite_eq_right (show ¬ ((8 : UInt8) == 7) = true by decide), ite_eq_left (show ((8 : UInt8) == 8) = true by decide)]
    by_cases small : inv.dataLen < 9
    · rw [ite_eq_left small]; exact .inl rfl
    rw [ite_eq_right small]
    match r, res with
    | [], _ => exact .inl rfl
    | [_], _ => exact .inl rfl
    | [_, _], _ => exact .inl rfl
    | src :: mint :: auth :: rest, res =>
    dsimp only
    generalize memReadU64 m (inv.dataPtr + 1) = amt
    by_cases bad : (!cpiCalleeIsWritable m inv 0 src || !cpiCalleeIsWritable m inv 1 mint || !cpiCalleeIsSigner m inv 2 auth ||
        !memEq32 m src.ownerPtr inv.progKeyPtr || !memEq32 m mint.ownerPtr inv.progKeyPtr || !(src.dataLen == 165) ||
        !(mint.dataLen == 82) || m (mint.dataPtr + 45) != 1 || m (src.dataPtr + 108) != 1 ||
        memReadU32 m (src.dataPtr + 109) != 0 || !memEq32 m src.dataPtr mint.keyPtr) = true
    · rw [ite_eq_left bad]; exact .inl rfl
    rw [ite_eq_right bad]
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false', beq_iff_eq] at bad
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w0', w1'⟩, -⟩, -⟩, own⟩, size⟩, msize⟩, -⟩, -⟩, -⟩, -⟩ := bad
    generalize ((memReadU32 m (src.dataPtr + 72) == 1) && memEq32 m (src.dataPtr + 76) auth.keyPtr &&
      decide (memReadU64 m (src.dataPtr + 121) ≥ amt)) = delegated
    generalize (if (memReadU32 m (src.dataPtr + 72) == 1 && memEq32 m (src.dataPtr + 76) auth.keyPtr) = true then
      decide (memReadU64 m (src.dataPtr + 121) ≥ amt) else memEq32 m (src.dataPtr + 32) auth.keyPtr) = allowed
    cases allowed
    · exact .inl rfl
    rw [ite_eq_right (show ¬ ((!true) = true) by decide)]
    by_cases over : memReadU64 m (src.dataPtr + 64) < amt ∨ memReadU64 m (mint.dataPtr + 36) < amt
    · rw [ite_eq_left (by simpa [Bool.or_eq_true, decide_eq_true_eq] using over)]; exact .inl rfl
    rw [ite_eq_right (by simpa [Bool.or_eq_true, decide_eq_true_eq] using over)]
    refine .inr ⟨src, mint, auth :: rest, amt, memReadU64 m (src.dataPtr + 121) - amt, _, rfl, w0', w1', own, msize, size,
      UInt64.not_lt.mp (not_or.mp over).2, ?_, rfl⟩
    split
    · split
      · exact .inr (.inr rfl)
      · exact .inr (.inl rfl)
    · exact .inl rfl

/-- A byte that the handler may write is the byte of its result after the call. -/
theorem call_write {ix infos n seeds k a : UInt64} {s t : SvmState} (h : sysInvokeSignedC ix infos n seeds k s = .ok 0 t)
    (handler : s.cpiHandler = defaultCpiHandler)
    (writable : ∀ mode, cpiAddrWritable s.mem (defaultCpiHandler s.mem (callOf s ix infos n seeds k)).2 (callOf s ix infos n seeds k) a mode = true) :
    t.mem a = (defaultCpiHandler s.mem (callOf s ix infos n seeds k)).2 a := by
  unfold callOf at writable ⊢
  unfold sysInvokeSignedC at h
  rw [handler] at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · cases h
                dsimp only
                exact ite_eq_left ((filterMap_any_contains_eq_cpiAddrWritable _ _ _ _ _ _).trans (writable _))

/-- ASSUMED ABOUT THE TOKEN PROGRAM, first fact, proved below for the runtime's built-in programs (`burnSupply_builtin`):
    **a burn does not raise the supply.** A successful call of the order
    `o`, a Burn that names the share mint `mint`, to the Token program, does not raise the supply of the mint. It is a
    hypothesis of the theorems that use it, never an axiom. -/
def BurnSupply (s : SvmState) (o : Order) (mint : UInt64) : Prop :=
  ∀ (u t : SvmState) (ix infos n seeds k : UInt64), u.cpiHandler = s.cpiHandler → Placed o u.mem (callOf u ix infos n seeds k) →
    readPubkey u (o.program + 8) = tokenProgram → sysInvokeSignedC ix infos n seeds k u = .ok 0 t →
    t.readU64 (mint + 88 + mintSupply) ≤ u.readU64 (mint + 88 + mintSupply)

/-- ASSUMED ABOUT THE TOKEN PROGRAM, second fact, proved below for the runtime's built-in programs
    (`burnOthers_builtin`): **a burn writes only to the accounts it is handed.** The same call changes no byte `Inside` an
    account `x` whose address is none of those that its account infos stand for, all of them lying apart from `x`. Nothing
    is said about lamports or about any other call. It is a hypothesis of the theorems that use it, never an axiom. -/
def BurnOthers (s : SvmState) (o : Order) : Prop :=
  ∀ (u t : SvmState) (ix infos n seeds k : UInt64), u.cpiHandler = s.cpiHandler → Placed o u.mem (callOf u ix infos n seeds k) →
    readPubkey u (o.program + 8) = tokenProgram → sysInvokeSignedC ix infos n seeds k u = .ok 0 t →
    ∀ x, Account x → Listing (fun y => y ≠ x ∧ Aside y x) (callOf u ix infos n seeds k) → ∀ a, Inside x a → t.mem a = u.mem a

theorem read_is (s : SvmState) (p : UInt64) : s.readU64 p = memReadU64 s.mem p := rfl

theorem read_of_write (s : SvmState) (m : UInt64 → UInt8) (p v : UInt64) :
    ({ s with mem := memWriteU64 m p v } : SvmState).readU64 p = v := by
  rw [read_is]; exact LeanSVM.Verify.memReadU64_writeU64_same _ _ _

/-- A used account info of an accepted call whose infos stand for `accounts`: its data lies 88 bytes into one of them. -/
theorem burn_place {m : UInt64 → UInt8} {inv : CpiInvocation} {accounts : List UInt64} (places : cpiAccountInfosValid m inv = true)
    (infos : InfosOf accounts inv) (all : ∀ y ∈ accounts, Account y) {i : CpiAccountInfo} (mine : i ∈ cpiActiveInfos m inv) :
    ∃ y ∈ accounts, i.lamportsPtr = y + 72 ∧ i.dataPtr.toNat = y.toNat + 88 := by
  rw [cpiAccountInfosValid, Bool.and_eq_true] at places
  have pin := List.all_eq_true.mp places.1 i mine
  simp only [cpiAccountInfoPinned, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at pin
  obtain ⟨-, p4⟩ := pin
  obtain ⟨y, my, e⟩ := infos i (cpiActiveInfos_mem mine)
  have h := all y my
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have l : i.lamportsPtr.toNat = y.toNat + 72 := by rw [e]; exact plus (by have := h.2; simp; omega)
  have d : i.dataPtr.toNat = i.lamportsPtr.toNat + 16 := by rw [p4]; exact plus (by have := h.2; simp; omega)
  exact ⟨y, my, e, by omega⟩

/-- **The built-in Token program obeys `BurnSupply`,** for a Burn order whose accounts are the mint or lie apart from it. -/
theorem burnSupply_builtin {s : SvmState} (h : s.cpiHandler = defaultCpiHandler) {o : Order} (op : o.op = 8) {mint : UInt64}
    (am : Account mint) (all : ∀ y ∈ o.accounts.map Prod.fst, Account y ∧ Aside y mint) : BurnSupply s o mint := by
  intro u t ix infos n seeds k hu placed prog run
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have m1 := am.1; have m2 := am.2
  have hd : u.cpiHandler = defaultCpiHandler := hu.trans h
  obtain ⟨pp, -, -, data, -, listed⟩ := placed
  have token : memReadPubkey u.mem (callOf u ix infos n seeds k).progKeyPtr = tokenProgram := by rw [pp]; exact prog
  have e88 : (mint + 88).toNat = mint.toNat + 88 := plus (by simp; omega)
  have e124 : (mint + 88 + mintSupply).toNat = mint.toNat + 124 := by
    rw [plus (by rw [e88]; change mint.toNat + 88 + 36 < 2 ^ 64; omega), e88]; rfl
  have same (kept : ∀ a : UInt64, mint.toNat + 124 ≤ a.toNat → a.toNat < mint.toNat + 132 → t.mem a = u.mem a) :
      t.readU64 (mint + 88 + mintSupply) ≤ u.readU64 (mint + 88 + mintSupply) := by
    rw [read64_same (s := u) (t := t) (p := mint + 88 + mintSupply) (by omega) fun a x y => kept a (by omega) (by omega)]
    exact UInt64.le_refl _
  rcases burn_shape token (data.trans op) with none | ⟨src, mt, rest, amt, left, m0, res, ws, wm, own, msize, -, cover, before, result⟩
  · exact same fun a _ _ => call_same run (by rw [hd, none])
  have valid := call_valid run
  have acts : src ∈ cpiActiveInfos u.mem (callOf u ix infos n seeds k) :=
    resolved_active valid.1 res List.mem_cons_self (writable_named ws)
  have actm : mt ∈ cpiActiveInfos u.mem (callOf u ix infos n seeds k) :=
    resolved_active valid.1 res (List.mem_cons_of_mem _ List.mem_cons_self) (writable_named wm)
  obtain ⟨ys, mys, -, ds⟩ := burn_place valid.2 listed (fun y m => (all y m).1) acts
  obtain ⟨ym, mym, -, dm⟩ := burn_place valid.2 listed (fun y m => (all y m).1) actm
  have hs := (all ys mys).1; have hm := (all ym mym).1
  have s1 := hs.2; have s2 := hm.2
  have at36 : (mt.dataPtr + 36).toNat = ym.toNat + 124 := by rw [plus (by simp; omega), dm]; rfl
  by_cases one : ym = mint
  · subst one
    have eq : mt.dataPtr + 36 = ym + 88 + mintSupply := UInt64.toNat_inj.mp (by omega)
    have written (a : UInt64) (x : ym.toNat + 124 ≤ a.toNat) (y : a.toNat < ym.toNat + 132) :
        t.mem a = (defaultCpiHandler u.mem (callOf u ix infos n seeds k)).2 a := by
      refine call_write run hd (fun mode => ?_)
      refine List.any_eq_true.mpr ⟨mt, actm, ?_⟩
      have meta' : cpiMetaAllowsWrite u.mem (callOf u ix infos n seeds k) mt = true := by
        unfold cpiCalleeIsWritable at wm
        unfold cpiMetaAllowsWrite
        split at wm
        · cases wm
        · rename_i c
          rw [ite_eq_right c]
          dsimp only at wm
          split at wm
          · simp only [Bool.and_eq_true] at wm; exact wm.2
          · cases wm
      have long (new : UInt64) : 82 ≤ (cpiWritebackDataLen mt.dataLen new).toNat := by
        have capped : 82 ≤ (cpiCappedDataLen mt.dataLen new).toNat := by
          unfold cpiCappedDataLen
          rw [msize]
          split
          · rename_i bigger
            have := UInt64.lt_iff_toNat_lt.mp bigger
            split
            · simp at this; omega
            · decide
          · decide
        unfold cpiWritebackDataLen
        split
        · exact capped
        · decide
      unfold cpiAccountWritable cpiWriteWindowOf
      rw [meta']
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, own, Bool.or_true, Bool.true_or, CpiWriteWindow.contains,
        Bool.true_and]
      have off : (a - mt.dataPtr).toNat = a.toNat - mt.dataPtr.toNat :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
      refine Bool.or_eq_true_iff.mpr (.inr (Bool.or_eq_true_iff.mpr (.inr (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr ?_)))))
      have := long (memReadU64 (defaultCpiHandler u.mem (callOf u ix infos n seeds k)).2 (mt.infoPtr + 16))
      omega
    have new : t.readU64 (ym + 88 + mintSupply) = memReadU64 u.mem (mt.dataPtr + 36) - amt := by
      rw [← eq]
      have bytes : t.readU64 (mt.dataPtr + 36) =
          ({ u with mem := (defaultCpiHandler u.mem (callOf u ix infos n seeds k)).2 } : SvmState).readU64 (mt.dataPtr + 36) :=
        read64_same (by omega) fun a x y => written a (by omega) (by omega)
      rw [bytes, result]
      exact read_of_write u _ _ _
    have old : u.readU64 (ym + 88 + mintSupply) = memReadU64 u.mem (mt.dataPtr + 36) := by rw [← eq]; exact read_is u _
    rw [new, old]
    exact UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_sub_of_le _ _ cover]; omega)
  · refine same fun a x y => call_same run ?_
    rw [hd, result]
    have far : ym.toNat + 10328 ≤ mint.toNat ∨ mint.toNat + 10328 ≤ ym.toNat := (all ym mym).2.resolve_left one
    have away : ys.toNat = mint.toNat ∨ ys.toNat + 10328 ≤ mint.toNat ∨ mint.toNat + 10328 ≤ ys.toNat :=
      (all ys mys).2.imp (congrArg _) id
    have at64 : (src.dataPtr + 64).toNat = ys.toNat + 152 := by rw [plus (by simp; omega), ds]; rfl
    have at72 : (src.dataPtr + 72).toNat = ys.toNat + 160 := by rw [plus (by simp; omega), ds]; rfl
    have at121 : (src.dataPtr + 121).toNat = ys.toNat + 209 := by rw [plus (by simp; omega), ds]; rfl
    rw [out64 _ _ _ _ (by omega) (by omega), out64 _ _ _ _ (by omega) (by omega)]
    rcases before with rfl | rfl | rfl
    · rfl
    · rw [out64 _ _ _ _ (by omega) (by omega)]
    · rw [out32 _ _ _ _ (by omega) (by omega), out64 _ _ _ _ (by omega) (by omega)]

/-- **The built-in programs obey `BurnOthers`,** for every order. -/
theorem burnOthers_builtin {s : SvmState} (h : s.cpiHandler = defaultCpiHandler) (o : Order) : BurnOthers s o := by
  intro u t ix infos n seeds k hu _ _ run x ax listed a inside
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have x1 := ax.1
  unfold Inside at inside
  refine call_same run ?_
  rw [hu, h]
  refine (passed_run run listed fun _ z => z).builtin (by omega) fun y _ y2 p i _ _ _ => ?_
  have apart := p.2.resolve_left p.1
  exact ⟨by omega, fun _ => by omega⟩

/-- A witness with the built-in programs: three accounts that lie apart, and a burn of one of them against another. -/
theorem burn_rules_builtin (s : SvmState) (h : s.cpiHandler = defaultCpiHandler) (token amount : UInt64) :
    BurnSupply s (burnOrder token 0x400000000 0x400010000 0x400020000 amount) 0x400010000 ∧
      BurnOthers s (burnOrder token 0x400000000 0x400010000 0x400020000 amount) := by
  refine ⟨burnSupply_builtin h rfl (by unfold Account; decide) fun y m => ?_, burnOthers_builtin h _⟩
  simp only [burnOrder, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl <;> exact ⟨by unfold Account; decide, by unfold Aside; decide⟩

/-- Both facts can be met: they hold of the runtime's built-in programs, as above, and of called programs that succeed
    and change nothing. -/
theorem burnContract_of_idle (s : SvmState) (o : Order) (mint : UInt64) (idle : s.cpiHandler = fun m _ => (0, m)) :
    BurnSupply s o mint ∧ BurnOthers s o := by
  have still {u t : SvmState} {ix infos n seeds k : UInt64} (h : u.cpiHandler = s.cpiHandler)
      (run : sysInvokeSignedC ix infos n seeds k u = .ok 0 t) (a : UInt64) : t.mem a = u.mem a := call_same run (by rw [h, idle])
  refine ⟨fun u t ix infos n seeds k h _ _ run => ?_, fun u t ix infos n seeds k h _ _ run _ _ _ a _ => still h run a⟩
  have e : t.readU64 (mint + 88 + mintSupply) = u.readU64 (mint + 88 + mintSupply) := by
    simp only [SvmState.readU64, SvmState.readU32, still h run]
  rw [e]; exact UInt64.le_refl _

/-- A quote account stays one when none of its bytes `Inside` changes. -/
theorem holds_inside {s t : SvmState} {x : UInt64} {m o : Pubkey} (big : x.toNat < 2 ^ 62) (k : Kept x s t) (h : Holds s x m o) :
    Holds t x m o := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e80 : (x + 80).toNat = x.toNat + 80 := plus (by simp; omega)
  have z := k.name (o := 0) big (by decide)
  rw [UInt64.add_zero] at z
  exact ⟨(k.owner big).trans h1, (read64_same (by omega) fun a y w => k.mem a ⟨by omega, by omega, by omega⟩).trans h2,
    z.trans h3, (k.name big (by decide)).trans h4, (k.byte big (by decide)).trans h5⟩

theorem burn_full {token account mint authority amount : UInt64} {s : SvmState} (a1 : Account account) (a2 : Account mint) (a3 : Account authority)
    (room : 272 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) :
    Runs [Placed (burnOrder token account mint authority amount)]
      (fun t => Ran 272 s t ∧ Spares (burnOrder token account mint authority amount) s t ∧ Called (burnOrder token account mint authority amount) 272 s t)
      (tokenBurn token account mint authority amount) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold tokenBurn
  refine .next fun buf s0 al => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : (272 : UInt64).toNat = 272 := rfl
  refine .next fun _ s1 d1 => .next fun _ s2 d2 => .next fun _ s3 m1 => .next fun _ s4 m2 => .next fun _ s5 m3 => .next fun _ s6 i1 =>
    .next fun _ s7 i2 => .next fun _ s8 i3 => .next fun _ s9 k => ?_
  obtain rfl := store8_ok.mp d1
  obtain rfl := store64_ok.mp d2
  have at' (o : UInt64) (l : o.toNat ≤ 272) : (buf + o).toNat = buf.toNat + o.toNat := plus (by omega)
  have c40 : (buf + 40).toNat = buf.toNat + 40 := at' 40 (by decide)
  have c56 : (buf + 56).toNat = buf.toNat + 56 := at' 56 (by decide)
  have c72 : (buf + 72).toNat = buf.toNat + 72 := at' 72 (by decide)
  have c88 : (buf + 88).toNat = buf.toNat + 88 := at' 88 (by decide)
  have c144 : (buf + 144).toNat = buf.toNat + 144 := at' 144 (by decide)
  have c200 : (buf + 200).toNat = buf.toNat + 200 := at' 200 (by decide)
  have c256 : (buf + 256).toNat = buf.toNat + 256 := at' 256 (by decide)
  have j2 : buf + 40 + 16 = buf + 56 := by rw [UInt64.add_assoc]; rfl
  have j3 : buf + 40 + 32 = buf + 72 := by rw [UInt64.add_assoc]; rfl
  have k2 : buf + 88 + 56 = buf + 144 := by rw [UInt64.add_assoc]; rfl
  have k3 : buf + 88 + 112 = buf + 200 := by rw [UInt64.add_assoc]; rfl
  have j2' : buf + 56 + 16 = buf + 72 := by rw [UInt64.add_assoc]; rfl
  have k2' : buf + 144 + 56 = buf + 200 := by rw [UInt64.add_assoc]; rfl
  rw [j2] at m2
  rw [j3] at m3
  rw [k2] at i2
  rw [k3] at i3
  obtain ⟨y1, v1⟩ := entry_ok m1 (by omega)
  obtain ⟨y2, v2⟩ := entry_ok m2 (by omega)
  obtain ⟨y3, v3⟩ := entry_ok m3 (by omega)
  obtain ⟨q1, v4⟩ := info_ok i1 (by omega)
  obtain ⟨q2, v5⟩ := info_ok i2 (by omega)
  obtain ⟨q3, v6⟩ := info_ok i3 (by omega)
  have t1 := v1.touched; have t2 := v2.touched; have t3 := v3.touched
  have t4 := v4.touched; have t5 := v5.touched; have t6 := v6.touched
  rw [c40] at t1; rw [c56] at t2; rw [c72] at t3; rw [c88] at t4; rw [c144] at t5; rw [c200] at t6
  have w1 := wrote8 s0 (p := buf + 256 + 0) (v := 8)
  have z0 : buf + 256 + 0 = buf + 256 := UInt64.add_zero _
  have e257 : (buf + 256 + 1).toNat = buf.toNat + 257 := by rw [plus (by simp; omega), c256]; rfl
  have w2 := wrote64 (s0.writeU8 (buf + 256 + 0) 8) (p := buf + 256 + 1) (v := amount) (by omega)
  obtain ⟨hd, w3⟩ := head_ok k (by omega)
  have t7 := w3.touched
  -- The three entries and the three account infos, as they stand when the call is made.
  have r1 := ((((y1.keep t2 (by omega) (fun x h => by omega)).keep t3 (by omega) (fun x h => by omega)).keep t4 (by omega) (fun x h => by omega)).keep
    t5 (by omega) (fun x h => by omega)).keep t6 (by omega) (fun x h => by omega) |>.keep t7 (by omega) (fun x h => by omega)
  have r2 := (((y2.keep t3 (by omega) (fun x h => by omega)).keep t4 (by omega) (fun x h => by omega)).keep t5 (by omega) (fun x h => by omega)).keep
    t6 (by omega) (fun x h => by omega) |>.keep t7 (by omega) (fun x h => by omega)
  have r3 := ((y3.keep t4 (by omega) (fun x h => by omega)).keep t5 (by omega) (fun x h => by omega)).keep t6 (by omega) (fun x h => by omega)
    |>.keep t7 (by omega) (fun x h => by omega)
  have e96 : (buf + 88 + 8).toNat = buf.toNat + 96 := by
    rw [show buf + 88 + 8 = buf + 96 from by rw [UInt64.add_assoc]; rfl]; exact at' 96 (by decide)
  have e152 : (buf + 144 + 8).toNat = buf.toNat + 152 := by
    rw [show buf + 144 + 8 = buf + 152 from by rw [UInt64.add_assoc]; rfl]; exact at' 152 (by decide)
  have e208 : (buf + 200 + 8).toNat = buf.toNat + 208 := by
    rw [show buf + 200 + 8 = buf + 208 from by rw [UInt64.add_assoc]; rfl]; exact at' 208 (by decide)
  have later4 := (t5.trans t6).trans t7
  have fits : buf.toNat + 272 < 2 ^ 64 := by
    have q : buf.toNat + 272 = s.stackSp.toNat := e
    rw [q]; exact s.stackSp.toBitVec.isLt
  have n1 : s9.readU64 (buf + 88 + 8) = account + 72 :=
    Touched.word later4 q1 (by rw [e96]; exact below buf.toNat 96 fits (by decide)) (fun x z => by rw [e96]; exact apart1 _ x z)
  have n2 : s9.readU64 (buf + 144 + 8) = mint + 72 :=
    Touched.word (t6.trans t7) q2 (by rw [e152]; exact below buf.toNat 152 fits (by decide)) (fun x z => by rw [e152]; exact apart2 _ x z)
  have n3 : s9.readU64 (buf + 200 + 8) = authority + 72 :=
    Touched.word t7 q3 (by rw [e208]; exact below buf.toNat 208 fits (by decide)) (fun x z => by rw [e208]; exact apart3 _ x z)
  have rows : Rows s9 (buf + 40) (buf + 88) [(account, 1, 0), (mint, 1, 0), (authority, 0, 1)] := by
    simp only [Rows, j2, k2, j2', k2']
    exact ⟨⟨r1, n1⟩, ⟨r2, n2⟩, ⟨r3, n3⟩, trivial⟩
  have place (o : UInt64) (m n : Nat) {x y : SvmState} (w : Wrote (buf + o).toNat m x y) (h : o.toNat ≤ 272) (l : o.toNat + m ≤ n) :
      Wrote buf.toNat n x y := by
    refine w.wide ?_ ?_
    · rw [at' o h]; exact Nat.le_add_right _ _
    · rw [at' o h, Nat.add_assoc]; exact Nat.add_le_add_left l _
  have later : Wrote buf.toNat 256 ((s0.writeU8 (buf + 256 + 0) 8).writeU64 (buf + 256 + 1) amount) s9 :=
    ((((((place 40 16 256 v1 (by decide) (by decide)).also (place 56 16 256 v2 (by decide) (by decide))).also
      (place 72 16 256 v3 (by decide) (by decide))).also (place 88 56 256 v4 (by decide) (by decide))).also
      (place 144 56 256 v5 (by decide) (by decide))).also (place 200 56 256 v6 (by decide) (by decide))).also
      (w3.wide (Nat.le_refl _) (Nat.add_le_add_left (by decide) _))
  have data : Wrote buf.toNat 272 s0 ((s0.writeU8 (buf + 256 + 0) 8).writeU64 (buf + 256 + 1) amount) := by
    have d1 : Wrote (buf + 256).toNat 1 s0 (s0.writeU8 (buf + 256 + 0) 8) := by
      have q := w1
      rw [congrArg UInt64.toNat z0] at q
      exact q
    have d2 : Wrote (buf + 257).toNat 8 (s0.writeU8 (buf + 256 + 0) 8) ((s0.writeU8 (buf + 256 + 0) 8).writeU64 (buf + 256 + 1) amount) := by
      have q : buf + 256 + 1 = buf + 257 := by rw [UInt64.add_assoc]; rfl
      rw [← q]; exact w2
    exact (place 256 1 272 d1 (by decide) (by decide)).also (place 257 8 272 d2 (by decide) (by decide))
  have use : Uses 272 s s9 :=
    us.wrote (data.also (later.wide (Nat.le_refl _) (Nat.add_le_add_left (by decide) _))) (Nat.le_of_eq e)
  have op : s9.mem (buf + 256) = 8 := by
    refine (later.mem _ (Or.inr (Nat.le_of_eq c256.symm))).trans ((w2.mem _ (Or.inl ?_)).trans ?_)
    · rw [c256, e257]; exact Nat.lt_succ_self _
    · rw [z0]; simp [SvmState.writeU8]
  have am : s9.readU64 (buf + 256 + 1) = amount := by
    refine (read64_same (s := (s0.writeU8 (buf + 256 + 0) 8).writeU64 (buf + 256 + 1) amount) (t := s9) (p := buf + 256 + 1) ?_
      (fun x h1 _ => later.mem x (Or.inr ?_))).trans (SvmState.readU64_writeU64_same ..)
    · rw [e257]; exact Nat.le_of_lt (below buf.toNat 257 fits (by decide))
    · rw [e257] at h1; exact Nat.le_trans (Nat.add_le_add_left (by decide) _) h1
  have high : ∀ a ∈ (burnOrder token account mint authority amount).accounts, ACC_MEM_LO.toNat ≤ a.1.toNat ∧ a.1.toNat < 2 ^ 62 := by
    intro a m
    simp only [burnOrder, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact a1
    · exact a2
    · exact a3
  exact sent_called (o := burnOrder token account mint authority amount) (d := 256) (len := 9) use e (by omega) rows hd rfl op ⟨rfl, am⟩
    (show (88 : UInt64).toNat + 56 * 3 ≤ 272 by decide) high

/-! ### RedeemResolved: a holder takes their part of a resolved pool -/

theorem terminal_ok {data v pay : UInt64} {s t : SvmState} (h : terminalPayment data v s = .ok pay t) :
    t = s ∧ pay = shareOf (s.readU64 (data + 1)) (s.readU64 (v + Val.equity)) (s.readU64 (v + Val.total)) ∧
      (pay = 0 → s.readU8 (data + 17) = 1) ∧ s.readU64 (data + 9) ≤ pay := by
  steps [terminalPayment] at h
  obtain ⟨z, m, rfl, rfl⟩ := h
  refine ⟨rfl, rfl, fun e => ?_, of_decide_eq_true m⟩
  rw [e] at z
  simpa using z

instance (a b : UInt64) : Silent (terminalPayment a b) := by silent [terminalPayment]

/-- The calls of a payment of `pay` out of the pool's capital into `dest`: none for zero; otherwise one order to Core,
    with the market behind when the pool holds a position. -/
def payout (P : UInt64 → UInt64) (dest pay : UInt64) : List Calls :=
  if pay = 0 then []
  else [fun m inv => Placed (moves P dest 7 pay) m inv ∨ Placed (movesPositioned P dest pay) m inv]

/-- `payout`, given in a memory of which `Q` holds. -/
def payoutTo (P : UInt64 → UInt64) (dest pay : UInt64) (Q : (UInt64 → UInt8) → Prop) : List Calls :=
  if pay = 0 then []
  else [fun m inv => (Placed (moves P dest 7 pay) m inv ∨ Placed (movesPositioned P dest pay) m inv) ∧ Q m]

theorem payoutTo_congr {P R : UInt64 → UInt64} {dest pay : UInt64} {Q : (UInt64 → UInt8) → Prop} (h : ∀ j : UInt64, j.toNat < 13 → P j = R j) :
    payoutTo P dest pay Q = payoutTo R dest pay Q := by
  simp only [payoutTo, moves, movesPositioned]
  rw [h Blk.pool (by decide), h Blk.market (by decide), h Blk.core (by decide), h Blk.dex (by decide), h Blk.portfolio (by decide),
    h Blk.quote (by decide), h Blk.vault (by decide), h Blk.token (by decide)]

theorem payoutTo_weaker (P : UInt64 → UInt64) (dest pay : UInt64) {Q R : (UInt64 → UInt8) → Prop} (h : ∀ m, Q m → R m) :
    Weaker (payoutTo P dest pay Q) (payoutTo P dest pay R) := by
  unfold payoutTo
  split
  · exact .nil
  · exact .cons (fun m _ p => ⟨p.1, h m p.2⟩) .nil

theorem payout_weaker (P : UInt64 → UInt64) (dest pay positioned : UInt64) : Weaker (withdrawal P dest pay positioned) (payout P dest pay) := by
  unfold withdrawal payout
  split
  · exact .nil
  · refine .cons (fun m inv h => ?_) .nil
    split at h
    · exact .inl h
    · exact .inr h

theorem payout_congr {P Q : UInt64 → UInt64} {dest pay : UInt64} (h : ∀ j : UInt64, j.toNat < 13 → P j = Q j) :
    payout P dest pay = payout Q dest pay := by
  simp only [payout, moves, movesPositioned]
  rw [h Blk.pool (by decide), h Blk.market (by decide), h Blk.core (by decide), h Blk.dex (by decide), h Blk.portfolio (by decide),
    h Blk.quote (by decide), h Blk.vault (by decide), h Blk.token (by decide)]

/-- The equity `E` of the pool's portfolio in `w`: its capital and its locked margin. -/
def poolEquity (w : SvmState) (a : UInt64 → UInt64) : UInt64 :=
  w.readU64 (a 4 + 88 + Pfl.capital) + w.readU64 (a 4 + 88 + Pfl.lockedMm)

/-- The number `T` of the pool's shares in `w`: the supply of the share mint and the locked shares of the pool. -/
def poolShares (w : SvmState) (a : UInt64 → UInt64) : UInt64 :=
  w.readU64 (a 2 + 88 + mintSupply) + w.readU64 (a 1 + 88 + Pool.lockedShares)

/-- What `shares` are worth at the pool as it stands in `w`: `floor(shares x E / T)`. -/
def worth (w : SvmState) (a : UInt64 → UInt64) (shares : UInt64) : UInt64 := shareOf shares (poolEquity w a) (poolShares w a)

/-- The market at `m` is gone, or it is resolved with no positive profit and no buffer left. -/
def Swept (w : SvmState) (m : UInt64) : Prop :=
  statusOf m w = marketGone ∨ statusOf m w = 2 ∧ w.readU64 (m + 88 + Mkt.totalPosPnl) = 0 ∧ w.readU64 (m + 88 + Mkt.buffer) = 0

theorem swept_ok {m : UInt64} {s t : SvmState} (h : marketSwept m s = .ok true t) : Swept s m := by
  unfold marketSwept at h
  obtain ⟨status, x, a1, h⟩ := bind_ok.mp h
  have q : status ≠ marketMalformed → statusOf m s = status := by
    intro n
    unfold statusOf knownMarket
    simp [Bind.bind, SolanaM.bind, a1, SolanaM.require, Pure.pure, SolanaM.pure, n]
  obtain rfl := (reads a1).symm
  unfold Swept
  split at h
  · rename_i g
    have g' : status = marketGone := eq_of_beq g
    exact .inl ((q (by rw [g']; decide)).trans g')
  · obtain ⟨p, b, h1, h2⟩ := bind_ok.mp h
    obtain ⟨n, c, h3, h4⟩ := bind_ok.mp h2
    obtain ⟨e1, e2⟩ := load64_ok.mp h1
    rw [e2] at h3
    obtain ⟨e3, e4⟩ := load64_ok.mp h3
    rw [e4] at h4
    obtain ⟨e, -⟩ := pure_ok.mp h4
    rw [e1, e3] at e
    have e' := e.symm
    simp only [Bool.and_eq_true, beq_iff_eq] at e'
    obtain ⟨⟨two, z1⟩, z2⟩ := e'
    exact .inr ⟨(q (by rw [two]; decide)).trans two, z1, z2⟩

/-- The positions whose keys `redeemResolved` reads again after a call: holder, share mint, quote mint, Token program
    and Core. -/
def RedeemerKey (j : UInt64) : Prop := j = 0 ∨ j = 2 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 14

instance (j : UInt64) : Decidable (RedeemerKey j) := by unfold RedeemerKey; infer_instance

theorem RedeemerKey.low {j : UInt64} (h : RedeemerKey j) : j.toNat < 16 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- What holds when `redeemResolved` succeeds. `a i` is the account at position `i`; `s` is the state before, `w` the
    state after the claim and the fee settlement, `z` the state right after the burn, `t` the state after. The shares,
    the minimum and the flags are those of the instruction data as the holder signed it. -/
structure Redeemed (s w z t : SvmState) (program data : UInt64) (a : UInt64 → UInt64) : Prop where
  /-- The holder signed and owns the share account, which covers the shares; the pool and its bindings are right. -/
  checked : Redeemer s program data a
  /-- When the money is paid, the market is gone or swept, and no share is locked: `T` is the supply of the share mint. -/
  swept : Swept w (a 3)
  unlocked : w.readU64 (a 1 + 88 + Pool.lockedShares) = 0
  /-- Before the burn, account 15 is a quote account whose owner is the signer. -/
  dest : Holds w (a 15) quoteMint (readPubkey s (a 0 + 8))
  /-- It still is one after the burn, when the money is paid. `a 15` here is neither the share account that is burned
      from nor the share mint: the source does not compare these positions, the entrypoint refuses a repeated account. -/
  still : a 15 ≠ a 14 → a 15 ≠ a 2 → a 15 ≠ a 0 → Holds z (a 15) quoteMint (readPubkey s (a 0 + 8))
  /-- The payment is at least what the holder asked for, and zero only if the holder allowed it. -/
  asked : s.readU64 (data + 9) ≤ worth w a (s.readU64 (data + 1)) ∧
    (worth w a (s.readU64 (data + 1)) = 0 → s.readU8 (data + 17) = 1)
  /-- Never more than the capital of the pool's portfolio. -/
  funded : worth w a (s.readU64 (data + 1)) ≤ w.readU64 (a 4 + 88 + Pfl.capital)
  /-- The program's own check of the burn: the supply after it and the burned shares are the supply before it. -/
  burned : z.readU64 (a 2 + 88 + mintSupply) + s.readU64 (data + 1) = w.readU64 (a 2 + 88 + mintSupply)
  /-- The shares are a part of a positive whole, and the payment is exact. -/
  exactly : (s.readU64 (data + 1)).toNat ≤ (poolShares w a).toNat ∧ 0 < (poolShares w a).toNat ∧
      (worth w a (s.readU64 (data + 1))).toNat = (s.readU64 (data + 1)).toNat * (poolEquity w a).toNat / (poolShares w a).toNat
  /-- No other account of this program changes: none that lies apart from the accounts of the instruction and that `Shields` covers. -/
  others : ∀ x, Account x → LpFees.Apart x (a 1) → (∀ j : UInt64, j.toNat < 16 → Aside (a j) x) → Shields s (readPubkey s program) x →
    readPubkey s (x + 40) = readPubkey s program → Kept x s t

/-- **RedeemResolved.** A holder takes their part of a resolved pool. The orders the program gives are: the claim of the
    pool, fee settlement, the burn of the shares named in the instruction out of the account `a 14`, which the holder signs,
    and at most one payment of the pool's capital, of `floor(shares x E / T)`, into the account `a 15`. It gives no other
    order. `u`, `v` and `w` are the states after the checks, after the claim and after fee settlement, `p0` the state before
    the burn and `p1` the state after it. -/
theorem redeem_resolved {arr data program : UInt64} {s : SvmState} (i : Input s arr 16) (dn : Near s data)
    (room : 4096 ≤ s.stackSp.toNat)
    (sh : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 1)))
    (keys : AddressesKept s (fun x => ∃ j : UInt64, RedeemerKey j ∧ x = s.readU64 (arr + 8 * j)))
    (fixed : DataKept s data arr 16)
    (ids : DistinctIds (readPubkey s program))
    (burns : BurnSupply s (burnOrder (s.readU64 (arr + 8 * 11)) (s.readU64 (arr + 8 * 14)) (s.readU64 (arr + 8 * 2))
      (s.readU64 (arr + 8 * 0)) (s.readU64 (data + 1))) (s.readU64 (arr + 8 * 2)))
    (burnKeeps : BurnOthers s (burnOrder (s.readU64 (arr + 8 * 11)) (s.readU64 (arr + 8 * 14)) (s.readU64 (arr + 8 * 2))
      (s.readU64 (arr + 8 * 0)) (s.readU64 (data + 1)))) :
    let a := fun j : UInt64 => s.readU64 (arr + 8 * j)
    let P := fun j : UInt64 => s.readU64 (arr + 8 + 8 * j)
    let u := after (checkRedeemer arr data program) s
    let v := after (claimPool (arr + 8)) u
    let w := after (settleFees (arr + 8) (a 1 + 88)) v
    let p0 := after (do let vp ← stackAlloc Val.block; readValues (arr + 8) vp) w
    let p1 := after (tokenBurn (a 11) (a 14) (a 2) (a 0) (s.readU64 (data + 1))) p0
    Runs (claims (arr + 8) u ++ (settleCalls P (arr + 8) v ++
        ([Placed (burnOrder (a 11) (a 14) (a 2) (a 0) (s.readU64 (data + 1)))] ++ payoutTo P (a 15) (worth w a (s.readU64 (data + 1)))
          (fun m => a 15 ≠ a 14 → a 15 ≠ a 2 → a 15 ≠ a 0 → ownerIn m (a 15) = readPubkey s (a 0 + 8)))))
      (fun t => Redeemed s w p1 t program data a) (redeemResolved arr data program) s := by
  intro a P u v w p0 p1
  have du : u = after (checkRedeemer arr data program) s := rfl
  have dv : v = after (claimPool (arr + 8)) u := rfl
  have dw : w = after (settleFees (arr + 8) (a 1 + 88)) v := rfl
  have d0 : p0 = after (do let vp ← stackAlloc Val.block; readValues (arr + 8) vp) w := rfl
  have d1 : p1 = after (tokenBurn (a 11) (a 14) (a 2) (a 0) (s.readU64 (data + 1))) p0 := rfl
  clear_value u v w p0 p1
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have in' (k : UInt64) (l : k.toNat < 16) : Account (a k) := i.acc k l
  have near' (k : UInt64) (l : k.toNat < 16) : Near s (a k) ∧ Near s (a k + 88) := near (in' k l) top
  have e8 : (arr + 8).toNat = arr.toNat + 8 := plus (by simp; omega)
  have b : Block s (arr + 8) := ⟨by omega, by omega, fun j l => by
    have j1 : (j + 1).toNat = j.toNat + 1 := plus (by simp; omega)
    rw [shift]; exact i.acc (j + 1) (by omega)⟩
  unfold redeemResolved
  refine .next fun p u' e => ?_
  have qu : u = u' := du.trans (after_ok e)
  obtain ⟨rfl, us, checked⟩ := redeemer_ok e i dn room
  have hu : u'.cpiHandler = s.cpiHandler := handler_ok e
  obtain rfl : u = u' := qu
  clear e
  -- the accounts and the block, seen from `u`
  have key_u (k : UInt64) (l : k.toNat < 16) : readPubkey u (a k + 8) = readPubkey s (a k + 8) := us.name (near' k l).1 (by decide)
  have bu := b.keep us.ran
  have slot_u (j : UInt64) (l : j.toNat < 13) : u.readU64 (arr + 8 + 8 * j) = P j := b.same us.ran l
  have coreP : P Blk.core = a 12 := by simp only [P, a, shift]; rfl
  have sh_u := sh.of hu
  -- the keys that the orders and the later reads need, and the instruction data
  have all_keys : AddressesKept s (fun x => (∃ j : UInt64, RedeemerKey j ∧ x = a j) ∨ x = data - 7) :=
    fun m inv x h => h.elim (keys m inv x) (fixed.kept m inv x)
  have named_clear (x : UInt64) (hx : (∃ j : UInt64, RedeemerKey j ∧ x = a j) ∨ x = data - 7) : Clear s arr 16 x := by
    rcases hx with ⟨j, l, rfl⟩ | rfl
    · exact i.clear j l.low
    · exact fixed.clear
  have keys_u := all_keys.of hu
  have data_u : readPubkey u (data - 7 + 8) = readPubkey s (data - 7 + 8) := by
    have d1 := fixed.region.1; have d2 := fixed.region.2
    have e : (data - 7 + 8).toNat = (data - 7).toNat + 8 := plus (by simp; omega)
    exact key_same (by omega) fun x x1 _ => us.mem x (by omega)
  have clear_u {x : UInt64} (c : Clear s arr 16 x) : Clear u (arr + 8) 13 x := fun j l => by
    rw [slot_u j l]; exact block_clear c (by decide) j l
  have claim := claimPool_runs (key := readPubkey s program) (W := fun x => Clear s arr 16 x) bu (by have := us.room; omega) keys_u
    (by rw [slot_u _ (by decide), coreP, key_u 12 (by decide), checked.core]; exact Ne.symm ids.1)
    (fun _ c => clear_u c) (fun x m _ => clear_u (named_clear x m))
  refine .part claim.1 fun _ v' e => ?_
  have qv : v = v' := dv.trans (after_ok e)
  obtain ⟨r2, l2⟩ := claim.2 _ v' e
  obtain rfl : v = v' := qv
  clear e
  have bv := bu.keep r2
  have slot_v (j : UInt64) (l : j.toNat < 13) : v.readU64 (arr + 8 + 8 * j) = P j := (bu.same r2 l).trans (slot_u j l)
  have poolP : P Blk.pool = a 1 := by simp only [P, a, shift]; rfl
  have hv : v.cpiHandler = s.cpiHandler := l2.handler.trans hu
  have key_v (k : UInt64) (l : RedeemerKey k) : readPubkey v (a k + 8) = readPubkey s (a k + 8) :=
    (l2.named _ (.inl ⟨k, l, rfl⟩) (in' k l.low)).trans (key_u k l.low)
  have data_v : readPubkey v (data - 7 + 8) = readPubkey s (data - 7 + 8) :=
    (l2.named _ (.inr rfl) fixed.region).trans data_u
  have clear_v {x : UInt64} (c : Clear s arr 16 x) : Clear v (arr + 8) 13 x := fun j l => by
    rw [slot_v j l]; exact block_clear c (by decide) j l
  -- the pool after the claim
  have pa : Account (a 1) := in' 1 (by decide)
  have pa1 := pa.1; have pa2 := pa.2
  have own_u : readPubkey u (a 1 + 40) = readPubkey s program := (us.name (near' 1 (by decide)).1 (by decide)).trans checked.pool.1
  have kv : Kept (a 1) u v := l2.kept _ pa (i.clear 1 (by decide)) sh_u own_u
  have own_v : readPubkey v (a 1 + 40) = readPubkey s program := (kv.owner pa2).trans own_u
  have c80 : (a 1 + 80).toNat = (a 1).toNat + 80 := plus (by simp; omega)
  have size_v : v.readU64 (a 1 + 80) = poolSize := by
    refine (read64_same (s := u) (by omega) fun x x1 x2 => kv.mem x ⟨by omega, by omega, by omega⟩).trans ?_
    exact (us.word (near' 1 (by decide)).1 (by decide)).trans checked.pool.2.1
  have magic_v : v.readU64 (a 1 + 88) = poolMagic := by
    have z := kv.word (o := 0) pa2 (by decide)
    have y := us.word (o := 0) (near' 1 (by decide)).2 (by decide)
    rw [UInt64.add_zero] at z y
    exact z.trans (y.trans checked.pool.2.2)
  have locked_v : v.readU64 (a 1 + 88 + Pool.lockedShares) = 0 :=
    (kv.word pa2 (by decide)).trans ((us.word (near' 1 (by decide)).2 (by decide)).trans checked.unlocked)
  have apart (x : UInt64) (hx : (∃ j : UInt64, RedeemerKey j ∧ x = a j) ∨ x = data - 7) : x = a 1 ∨ LpFees.Apart x (a 1) := by
    rcases hx with ⟨j, l, rfl⟩ | rfl
    · exact i.apart j 1 l.low (by decide)
    · exact .inr (fixed.apart 1 (by decide))
  have hasCore : (∃ j : UInt64, RedeemerKey j ∧ v.readU64 (arr + 8 + 8 * Blk.core) = a j) ∨ v.readU64 (arr + 8 + 8 * Blk.core) = data - 7 :=
    .inl ⟨12, by decide, (slot_v _ (by decide)).trans coreP⟩
  have same_v : (fun j => v.readU64 (arr + 8 + 8 * j)) Blk.pool = a 1 := (slot_v _ (by decide)).trans poolP
  have settle := settle_step (block := arr + 8) (v := v) (key := readPubkey s program)
    (A := fun x => (∃ j : UInt64, RedeemerKey j ∧ x = a j) ∨ x = data - 7) (W := fun x => LpFees.Apart x (a 1) ∧ Clear s arr 16 x) bv
    (by have := us.room; have := r2.room; omega)
    (by rw [slot_v _ (by decide), poolP]; exact own_v) (by rw [slot_v _ (by decide), poolP]; exact size_v)
    (by rw [slot_v _ (by decide), poolP]; exact magic_v) (by rw [slot_v _ (by decide), poolP]; exact sh.of hv) (all_keys.of hv) hasCore
    (by rw [slot_v _ (by decide), coreP, key_v 12 (by decide), checked.core]; exact Ne.symm ids.1)
    (by rw [slot_v Blk.pool (by decide), poolP]; exact clear_v (i.clear 1 (by decide)))
    (by rw [slot_v _ (by decide), poolP]; exact apart)
    (by rw [slot_v _ (by decide), poolP]; exact fun _ h => h.1)
    (fun _ h => clear_v h.2) (fun x m _ => clear_v (named_clear x m))
  have calls := settleCalls_congr (block := arr + 8) (v := v) (P := fun j => v.readU64 (arr + 8 + 8 * j)) (Q := P) slot_v
  rw [calls, slot_v Blk.pool (by decide), poolP] at settle
  refine .part settle.1 fun _ w' e => ?_
  have qw : w = w' := dw.trans (after_ok e)
  obtain ⟨r3, l3, rest⟩ := settle.2 _ w' e
  obtain rfl : w = w' := qw
  clear e
  have bw := bv.keep r3
  have hw : w.cpiHandler = s.cpiHandler := l3.handler.trans hv
  have key_w (k : UInt64) (l : RedeemerKey k) : readPubkey w (a k + 8) = readPubkey s (a k + 8) :=
    (l3.named _ (.inl ⟨k, l, rfl⟩) (in' k l.low)).trans (key_v k l)
  have data_w : readPubkey w (data - 7 + 8) = readPubkey s (data - 7 + 8) :=
    (l3.named _ (.inr rfl) fixed.region).trans data_v
  obtain ⟨shares_w, min_w, flags_w⟩ := data_same data_w
  have locked_w : w.readU64 (a 1 + 88 + Pool.lockedShares) = 0 := by
    have c88 : (a 1 + 88).toNat = (a 1).toNat + 88 := plus (by simp; omega)
    have cl : (a 1 + 88 + Pool.lockedShares).toNat = (a 1).toNat + 592 := by
      rw [plus (by rw [c88]; change (a 1).toNat + 88 + 504 < 2 ^ 64; omega), c88]; rfl
    refine (read64_same (s := v) (by omega) fun x x1 x2 => rest x ⟨by omega, by omega, by omega⟩ fun f m => ?_).trans locked_v
    have at' (o : UInt64) (l : o.toNat ≤ 700) : (a 1 + 88 + o).toNat = (a 1).toNat + 88 + o.toNat := by
      rw [plus (by omega), c88]
    simp only [feeFields, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [at' _ (by decide)]; change x.toNat < (a 1).toNat + 88 + 11 ∨ (a 1).toNat + 88 + 11 + 1 ≤ x.toNat; omega
    · rw [at' _ (by decide)]; change x.toNat < (a 1).toNat + 88 + 496 ∨ (a 1).toNat + 88 + 496 + 8 ≤ x.toNat; omega
    · rw [at' _ (by decide)]; change x.toNat < (a 1).toNat + 88 + 536 ∨ (a 1).toNat + 88 + 536 + 8 ≤ x.toNat; omega
    · rw [at' _ (by decide)]; change x.toNat < (a 1).toNat + 88 + 592 ∨ (a 1).toNat + 88 + 592 + 8 ≤ x.toNat; omega
    · rw [at' _ (by decide)]; change x.toNat < (a 1).toNat + 88 + 616 ∨ (a 1).toNat + 88 + 616 + 1 ≤ x.toNat; omega
    · rw [at' _ (by decide)]; change x.toNat < (a 1).toNat + 88 + 624 ∨ (a 1).toNat + 88 + 624 + 8 ≤ x.toNat; omega
  have ws : w.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ w.stackSp.toNat + 2120 := by
    have := us.low; have := us.room; have := r2.low; have := r2.room; have := r3.low; have := r3.room; omega
  refine next_acc <| .next fun swept x1 m1 => ?_
  have sw := m1
  obtain rfl := (reads m1).symm
  refine next_require fun yes0 => .next fun vp x al => ?_
  have swept_w : Swept w (a 3) := by
    have q : w.readU64 (arr + 8 * 3) = a 3 := i.same (us.ran.trans r2 |>.trans r3) 3 (by decide)
    rw [yes0] at sw
    rw [← q]; exact swept_ok sw
  obtain ⟨ev, spx, ux⟩ := alloc_ok al (by decide) (by change 64 ≤ w.stackSp.toNat; omega)
  have n64 : (64 : UInt64).toNat = 64 := rfl
  have hx : x.cpiHandler = w.cpiHandler := handler_ok al
  refine .next fun _ y rv => ?_
  have bx := bw.keep ux.ran
  have values := values_ok rv (by change vp.toNat + 64 ≤ ACC_MEM_LO.toNat; omega)
    (by rw [(bw.same ux.ran (by decide)).trans ((bv.same r3 (by decide)).trans (slot_v _ (by decide))), show P Blk.portfolio = a 4 by simp only [P, a, shift]; rfl]; exact in' 4 (by decide))
  have uy : Uses 64 w y := by
    exact ux.wrote values.wrote (by have : vp.toNat + 64 = w.stackSp.toNat := ev; omega)
  have ysp : y.stackSp = vp := values.wrote.sp.trans spx
  have hy : y.cpiHandler = s.cpiHandler := (handler_ok rv).trans (hx.trans hw)
  have vps : vp.toNat + 64 = w.stackSp.toNat := ev
  have sy : Ran (368 + 272 + 1480 + 64) s y := us.ran.trans r2 |>.trans r3 |>.trans uy.ran
  have ytop : y.stackSp.toNat < ACC_MEM_LO.toNat := by have := sy.low; omega
  have wtop : w.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have slot_y (j : UInt64) (l : j.toNat < 16) : y.readU64 (arr + 8 * j) = a j := i.same sy j l
  have key_y (k : UInt64) (l : RedeemerKey k) : readPubkey y (a k + 8) = readPubkey s (a k + 8) :=
    (uy.name (near (in' k l.low) wtop).1 (by decide)).trans (key_w k l)
  -- the values that the payment is computed from
  have slot_x (j : UInt64) (l : j.toNat < 13) : x.readU64 (arr + 8 + 8 * j) = P j :=
    (bw.same ux.ran l).trans ((bv.same r3 l).trans (slot_v j l))
  have read_x (k o : UInt64) (l : k.toNat < 16) (h : o.toNat ≤ 4096) : x.readU64 (a k + 88 + o) = w.readU64 (a k + 88 + o) :=
    ux.word (near (in' k l) wtop).2 h
  have P1 : P Blk.shareMint = a 2 := by simp only [P, a, shift]; rfl
  have P3 : P Blk.portfolio = a 4 := by simp only [P, a, shift]; rfl
  have equity : y.readU64 (vp + Val.equity) = w.readU64 (a 4 + 88 + Pfl.capital) + w.readU64 (a 4 + 88 + Pfl.lockedMm) := by
    rw [values.equity, slot_x _ (by decide), P3, read_x 4 _ (by decide) (by decide), read_x 4 _ (by decide) (by decide)]
  have total : y.readU64 (vp + Val.total) = w.readU64 (a 2 + 88 + mintSupply) + w.readU64 (a 1 + 88 + Pool.lockedShares) := by
    rw [values.total, slot_x _ (by decide), slot_x _ (by decide), P1, poolP, read_x 2 _ (by decide) (by decide), read_x 1 _ (by decide) (by decide)]
  have capital_y : y.readU64 (vp + Val.capital) = w.readU64 (a 4 + 88 + Pfl.capital) := by
    rw [values.capital, slot_x _ (by decide), P3, read_x 4 _ (by decide) (by decide)]
  have shares_y : y.readU64 (data + 1) = w.readU64 (data + 1) := uy.word (x := data) (o := 1) (by
    exact ⟨by have := sy.low; have := uy.low; have := dn.1; omega, dn.2⟩) (by decide)
  have dw' : Near w data := ⟨by have := ws.1; have := dn.1; omega, dn.2⟩
  have q0 : p0 = y := d0.trans (after_ok (bind_ok.mpr ⟨vp, x, al, rv⟩))
  refine .next fun pay y' tp => ?_
  obtain ⟨rfl, hpay, zero, least⟩ := terminal_ok tp
  have worth_pay : pay = worth w a (s.readU64 (data + 1)) := by
    rw [hpay, shares_y, shares_w, equity, total]; rfl
  refine next_acc <| next_acc <| next_acc <| next_acc <| .next fun good y1 us1 => ?_
  rw [slot_y 0 (by decide), slot_y 15 (by decide), slot_y 10 (by decide)] at us1
  obtain ⟨rfl, held⟩ := usable_ok us1
  refine next_require fun yes => next_load64 <| next_acc <| next_acc ?_
  rw [slot_y 0 (by decide), slot_y 2 (by decide), slot_y 11 (by decide), slot_y 14 (by decide), slot_y 15 (by decide), shares_y, shares_w]
  have dest_w : Holds w (a 15) quoteMint (readPubkey s (a 0 + 8)) := by
    have z := held yes
    rw [show AccountView.keyPtr (a 0) = a 0 + 8 from rfl, key_y 10 (by decide), key_y 0 (by decide), checked.quote] at z
    exact z.same uy (near (in' 15 (by decide)) wtop)
  have burn := burn_full (token := a 11) (account := a 14) (mint := a 2) (authority := a 0) (amount := s.readU64 (data + 1)) (s := y1)
    (in' 14 (by decide)) (in' 2 (by decide)) (in' 0 (by decide)) (by have := uy.low; have := uy.room; rw [ysp]; omega) ytop
  refine .part burn.1 fun _ z eb => ?_
  obtain ⟨r4, spares, called⟩ := burn.2 _ z eb
  have q1 : p1 = z := by rw [d1, q0]; exact after_ok eb
  have hz : z.cpiHandler = y1.cpiHandler := burn.1.handler eb
  have burnBeside {x : UInt64} (c : Clear s arr 16 x) : Beside (burnOrder (a 11) (a 14) (a 2) (a 0) (s.readU64 (data + 1))) x := by
    simp only [Beside, burnOrder, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨c 14 (by decide), c 2 (by decide), c 0 (by decide)⟩
  have l4 : Leaves y1 z (readPubkey s program) (fun x => (∃ j : UInt64, RedeemerKey j ∧ x = a j) ∨ x = data - 7)
      (fun x => LpFees.Apart x (a 1) ∧ Clear s arr 16 x) :=
    Leaves.order spares hz (near (in' 11 (by decide)) ytop).1
      (by change readPubkey y1 (a 11 + 8) ≠ _; rw [key_y 11 (by decide), checked.token]; exact Ne.symm ids.2)
      (all_keys.of hy) (fun _ h => burnBeside h.2) (fun x m _ => burnBeside (named_clear x m))
  refine next_load64 <| .next fun m z1 sm => next_require fun counted => ?_
  have sm' := sm
  obtain rfl := (reads sm).symm
  have by_y : Block y1 (arr + 8) := bw.keep uy.ran
  have bz := by_y.keep r4
  have zsp : z.stackSp.toNat ≤ y1.stackSp.toNat ∧ y1.stackSp.toNat ≤ z.stackSp.toNat + 272 := ⟨r4.low, r4.room⟩
  have slot_z (j : UInt64) (l : j.toNat < 13) : z.readU64 (arr + 8 + 8 * j) = P j :=
    (by_y.same r4 l).trans ((bw.same uy.ran l).trans ((bv.same r3 l).trans (slot_v j l)))
  have out := withdraw_runs (block := arr + 8) (v := vp) (dest := a 15) (amount := pay) (s := z) bz (in' 15 (by decide))
    (by have := uy.low; have := uy.room; have := zsp.2; rw [ysp] at *; omega)
  -- what the burn of the Token program does: the supply does not rise, and account 15 stays as it was
  obtain ⟨bu, ix, infos, n, seeds, k, ub, placed, handed, ran⟩ := called
  have btop : y1.stackSp.toNat ≤ (a 2 + 88 + mintSupply).toNat ∧ (a 2 + 88 + mintSupply).toNat + 8 ≤ 2 ^ 64 := by
    have f := field_high (o := mintSupply) (in' 2 (by decide)) (by decide)
    exact ⟨by omega, by omega⟩
  have hb : bu.cpiHandler = s.cpiHandler := (call_handler ran).symm.trans (hz.trans hy)
  have prog : readPubkey bu ((burnOrder (a 11) (a 14) (a 2) (a 0) (s.readU64 (data + 1))).program + 8) = tokenProgram := by
    rw [show (burnOrder (a 11) (a 14) (a 2) (a 0) (s.readU64 (data + 1))).program = a 11 from rfl,
      ub.name (near (in' 11 (by decide)) ytop).1 (by decide), key_y 11 (by decide), checked.token]
  have lower := burns bu z ix infos n seeds k hb placed prog ran
  rw [ub.r64 btop.1 btop.2] at lower
  have supply_y : y1.readU64 (a 2 + 88 + mintSupply) = w.readU64 (a 2 + 88 + mintSupply) :=
    uy.word (near (in' 2 (by decide)) wtop).2 (by decide)
  rw [supply_y] at lower
  have others := burnKeeps bu z ix infos n seeds k hb placed prog ran
  have still : a 15 ≠ a 14 → a 15 ≠ a 2 → a 15 ≠ a 0 → Holds z (a 15) quoteMint (readPubkey s (a 0 + 8)) := by
    intro n14 n2 n0
    have at_y := held_back dest_w uy (near (in' 15 (by decide)) wtop)
    have at_u := held_back at_y ub (near (in' 15 (by decide)) ytop)
    have handedApart : Listing (fun y => y ≠ a 15 ∧ Aside y (a 15)) (callOf bu ix infos n seeds k) := by
      refine handed.mono fun y member => ?_
      simp only [burnOrder, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact ⟨Ne.symm n14, i.clear 15 (by decide) 14 (by decide)⟩
      · exact ⟨Ne.symm n2, i.clear 15 (by decide) 2 (by decide)⟩
      · exact ⟨Ne.symm n0, i.clear 15 (by decide) 0 (by decide)⟩
    refine holds_inside (in' 15 (by decide)).2 ⟨fun x hx => others (a 15) (in' 15 (by decide)) handedApart x hx,
      call_handler ran⟩ at_u
  have ztop : z.stackSp.toNat < ACC_MEM_LO.toNat := by have := zsp.1; omega
  have paid := withdraw_as (block := arr + 8) (v := vp) (dest := a 15) (amount := pay) (s := z)
    (c' := fun m inv => (Placed (moves (fun i => z.readU64 (arr + 8 + 8 * i)) (a 15) 7 pay) m inv ∨
        Placed (movesPositioned (fun i => z.readU64 (arr + 8 + 8 * i)) (a 15) pay) m inv) ∧
      (a 15 ≠ a 14 → a 15 ≠ a 2 → a 15 ≠ a 0 → ownerIn m (a 15) = readPubkey s (a 0 + 8))) bz (in' 15 (by decide))
    (by have := uy.low; have := uy.room; have := zsp.2; rw [ysp] at *; omega)
    fun _ m i un placed => by
      refine ⟨?_, fun n14 n2 n0 => (ownerIn_unwritten un ztop (in' 15 (by decide))).trans (still n14 n2 n0).2.2.2.1⟩
      split at placed
      · exact .inl placed
      · exact .inr placed
  have list : Makes (payoutTo (fun j => z.readU64 (arr + 8 + 8 * j)) (a 15) pay
      (fun m => a 15 ≠ a 14 → a 15 ≠ a 2 → a 15 ≠ a 0 → ownerIn m (a 15) = readPubkey s (a 0 + 8))) (withdraw (arr + 8) vp (a 15) pay) z := paid.1
  rw [payoutTo_congr (P := fun j => z.readU64 (arr + 8 + 8 * j)) (R := P) slot_z, worth_pay] at list
  rw [worth_pay]
  rw [worth_pay] at out
  refine ⟨list, fun r t et => ?_⟩
  obtain ⟨-, funded, sp2⟩ := out.2 r t et
  have ht : t.cpiHandler = z.cpiHandler := list.handler et
  have core_z : z.readU64 (arr + 8 + 8 * Blk.core) = a 12 := (slot_z _ (by decide)).trans coreP
  have l5 : Leaves z t (readPubkey s program) (fun x => (∃ j : UInt64, RedeemerKey j ∧ x = a j) ∨ x = data - 7)
      (fun x => LpFees.Apart x (a 1) ∧ Clear s arr 16 x) := by
    have ztop : z.stackSp.toNat < ACC_MEM_LO.toNat := by have := zsp.1; omega
    have moveBeside {x : UInt64} (c : Clear s arr 16 x) :
        Beside (movesPositioned (fun j => z.readU64 (arr + 8 + 8 * j)) (a 15) pay) x :=
      beside_positioned (fun j l => by rw [slot_z j l]; exact block_clear c (by decide) j l) (c 15 (by decide))
    refine Leaves.order sp2 ht ?_ ?_ (all_keys.of (hz.trans hy)) (fun _ h => moveBeside h.2) (fun x m _ => moveBeside (named_clear x m))
    · change Near z (z.readU64 (arr + 8 + 8 * Blk.core))
      rw [core_z]; exact (near (in' 12 (by decide)) ztop).1
    · change readPubkey z (z.readU64 (arr + 8 + 8 * Blk.core) + 8) ≠ _
      rw [core_z, l4.named _ (.inl ⟨12, by decide, rfl⟩) (in' 12 (by decide)), key_y 12 (by decide), checked.core]; exact Ne.symm ids.1
  have all := ((((Leaves.stack (W := fun x => LpFees.Apart x (a 1) ∧ Clear s arr 16 x) (key := readPubkey s program)
      (A := fun x => (∃ j : UInt64, RedeemerKey j ∧ x = a j) ∨ x = data - 7) us hu top).trans (l2.weaken fun _ h => h.2)).trans l3).trans
      (Leaves.stack uy (hy.trans hw.symm) wtop)).trans l4 |>.trans l5
  have capital_z : z.readU64 (vp + Val.capital) = w.readU64 (a 4 + 88 + Pfl.capital) := by
    refine (r4.r64 ?_ ?_).trans capital_y
    · have e : (vp + Val.capital).toNat = vp.toNat + 24 := plus (by change vp.toNat + 24 < 2 ^ 64; omega)
      rw [ysp]; omega
    · have e : (vp + Val.capital).toNat = vp.toNat + 24 := plus (by change vp.toNat + 24 < 2 ^ 64; omega)
      omega
  have ordinary_y : y1.readU64 (vp + Val.ordinary) = w.readU64 (a 2 + 88 + mintSupply) := by
    rw [values.ordinary, slot_x _ (by decide), P1, read_x 2 _ (by decide) (by decide)]
  have ordinary_z : z.readU64 (vp + Val.ordinary) = w.readU64 (a 2 + 88 + mintSupply) := by
    have e : (vp + Val.ordinary).toNat = vp.toNat := by rw [show vp + Val.ordinary = vp from UInt64.add_zero vp]
    refine (r4.r64 ?_ ?_).trans ordinary_y
    · rw [ysp]; omega
    · omega
  have burned : z.readU64 (a 2 + 88 + mintSupply) + s.readU64 (data + 1) = w.readU64 (a 2 + 88 + mintSupply) := by
    have hm : m = z.readU64 (a 2 + 88 + mintSupply) := (load64_ok.mp sm').1
    rw [← eq_of_beq counted, ordinary_z, hm, UInt64.add_comm, UInt64.sub_add_cancel]
  have exactly : (s.readU64 (data + 1)).toNat ≤ (poolShares w a).toNat ∧ 0 < (poolShares w a).toNat ∧
        (worth w a (s.readU64 (data + 1))).toNat = (s.readU64 (data + 1)).toNat * (poolEquity w a).toNat / (poolShares w a).toNat := by
    have le := lower
    have T : poolShares w a = w.readU64 (a 2 + 88 + mintSupply) := by
      unfold poolShares; rw [locked_w, UInt64.add_zero]
    have part : (s.readU64 (data + 1)).toNat ≤ (poolShares w a).toNat := by
      have q : s.readU64 (data + 1) = w.readU64 (a 2 + 88 + mintSupply) - z.readU64 (a 2 + 88 + mintSupply) := by
        rw [← burned, UInt64.add_comm (z.readU64 (a 2 + 88 + mintSupply)), UInt64.add_sub_cancel]
      rw [T, q, UInt64.toNat_sub_of_le _ _ le]; exact Nat.sub_le _ _
    have some : 0 < (s.readU64 (data + 1)).toNat :=
      Nat.pos_of_ne_zero fun h => checked.covered.1 (UInt64.toNat_inj.mp h)
    have pos := Nat.lt_of_lt_of_le some part
    exact ⟨part, pos, LpModel.share_exact _ _ _ pos part⟩
  rw [q1]
  refine ⟨checked, swept_w, locked_w, dest_w, still, ?_, ?_, burned, exactly, fun x ax ap c shx own => all.kept x ax ⟨ap, c⟩ shx own⟩
  · rw [← worth_pay]
    refine ⟨?_, fun h => ?_⟩
    · rw [← min_w, ← uy.word dw' (o := 9) (by decide)]; exact least
    · rw [← flags_w, ← uy.byte dw' (o := 17) (by decide)]; exact zero h
  · rw [← capital_z]; exact funded

/-! ### Steps that write only to the pool account -/

/-- Writes to fields of the pool leave every other account of this program as it was, and every key. -/
theorem Leaves.pool {s t : SvmState} {key : Pubkey} {A : UInt64 → Prop} {pool : UInt64} {T : Nat → Prop} (w : Touched T s t)
    (h : t.cpiHandler = s.cpiHandler) (acc : Account pool) (within : ∀ n, T n → pool.toNat + 88 ≤ n ∧ n < pool.toNat + extent)
    (accounts : ∀ x, A x → x = pool ∨ LpFees.Apart x pool) : Leaves s t key A (fun x => LpFees.Apart x pool) where
  handler := h
  kept x ax ap _ _ := ⟨fun a ha => w.mem a fun z => by
    have b := within _ z
    have x1 := ha.1; have x2 := ha.2.1
    rcases ap with ap | ap <;> simp only [extent] at ap b <;> omega, h⟩
  named x m ax := by
    have x1 := ax.1; have x2 := ax.2
    have e : (x + 8).toNat = x.toNat + 8 := plus (by simp; omega)
    refine key_same (by omega) fun a l u => w.mem a fun z => ?_
    have b := within _ z
    rcases accounts x m with rfl | ap
    · omega
    · rcases ap with ap | ap <;> simp only [extent] at ap b <;> omega

theorem credit_full {p amount : UInt64} {u : Unit} {s t : SvmState} (h : creditTreasury p amount s = .ok u t) (w : p.toNat + 1024 < 2 ^ 64) :
    Touched (fun x => p.toNat + 536 ≤ x ∧ x < p.toNat + 544 ∨ p.toNat + 624 ≤ x ∧ x < p.toNat + 632) s t ∧
      (t.readU64 (p + Pool.treasuryHeld)).toNat = (s.readU64 (p + Pool.treasuryHeld)).toNat + amount.toNat ∧
      t.readU64 (p + Pool.treasuryAccrued) = s.readU64 (p + Pool.treasuryAccrued) + amount := by
  have at' (o : UInt64) (l : o.toNat ≤ 700) : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have e536 : (p + Pool.treasuryAccrued).toNat = p.toNat + 536 := at' 536 (by decide)
  have e624 : (p + Pool.treasuryHeld).toNat = p.toNat + 624 := at' 624 (by decide)
  obtain ⟨touched, held⟩ := credit_ok h w
  steps [creditTreasury, raise] at h
  obtain ⟨fits, rfl⟩ := h
  refine ⟨touched, ?_, ?_⟩
  · rw [held, UInt64.toNat_add, Nat.mod_eq_of_lt]
    rw [LpModel.held_exact] at fits
    exact of_decide_eq_true fits
  · rw [SvmState.readU64_writeU64_same]
    exact congrArg (· + amount) ((wrote64 s (p := p + Pool.treasuryHeld) (by omega)).r64 (by omega) (by omega))

/-! ### RecoverOrphan: what nobody owns goes to the treasury -/

/-- Capital of the pool's portfolio that is free to leave it in `w`, as the program computes it. -/
def freeCapital (w : SvmState) (portfolio : UInt64) : UInt64 :=
  availableQuote (w.readU64 (portfolio + 88 + Pfl.capital))
    (w.readU64 (portfolio + 88 + Pfl.capital) + w.readU64 (portfolio + 88 + Pfl.lockedMm)) (w.readU64 (portfolio + 88 + Pfl.margin))

/-- No share of the pool exists, none is locked, and no request has a claim on it. `a i` is the account at position `i`. -/
structure Ownerless (s : SvmState) (a : UInt64 → UInt64) : Prop where
  shares : s.readU64 (a 1 + 88 + mintSupply) = 0
  locked : s.readU64 (a 0 + 88 + Pool.lockedShares) = 0
  pendingDeposits : s.readU64 (a 0 + 88 + Pool.pendingDepositQuote) = 0
  pendingRedemptions : s.readU64 (a 0 + 88 + Pool.pendingRedeemShares) = 0
  owedQuote : s.readU64 (a 0 + 88 + Pool.owedQuote) = 0
  owedShares : s.readU64 (a 0 + 88 + Pool.owedShares) = 0

theorem ownerless_ok {block : UInt64} {u : Unit} {s t : SvmState}
    (h : requireOwnerless block (s.readU64 (block + 8 * Blk.pool) + 88) s = .ok u t) :
    t = s ∧ Ownerless s (fun j => s.readU64 (block + 8 * j)) := by
  unfold requireOwnerless at h
  steps [acc_ok, supply, bind_ok] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, rfl⟩ := h
  exact ⟨rfl, ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Everything `recoverOrphan` does from fee settlement on. -/
def orphanRest (block v p : UInt64) : SolanaM Unit := do
  settleFees block p
  readValues block v
  let amount ← loadU64 v Val.available
  SolanaM.require (amount != 0) errOrphan
  creditTreasury p amount
  withdraw block v (← acc block Blk.feeEscrow) amount
  storeU64 p Pool.ownerlessAccrued ((← loadU64 p Pool.ownerlessAccrued) + amount)

/-- What the second half of `recoverOrphan` does with the money. `w` is the state after fee settlement, `t` the state
    after. -/
structure Booked (w t : SvmState) (pool portfolio : UInt64) : Prop where
  some : freeCapital w portfolio ≠ 0
  funded : freeCapital w portfolio ≤ w.readU64 (portfolio + 88 + Pfl.capital)
  held : (t.readU64 (pool + 88 + Pool.treasuryHeld)).toNat =
    (w.readU64 (pool + 88 + Pool.treasuryHeld)).toNat + (freeCapital w portfolio).toNat
  accrued : t.readU64 (pool + 88 + Pool.treasuryAccrued) = w.readU64 (pool + 88 + Pool.treasuryAccrued) + freeCapital w portfolio
  ownerless : t.readU64 (pool + 88 + Pool.ownerlessAccrued) = w.readU64 (pool + 88 + Pool.ownerlessAccrued) + freeCapital w portfolio

theorem orphan_rest {block vp : UInt64} {s : SvmState} {key : Pubkey} {A : UInt64 → Prop} (b : Block s block)
    (room : 2256 ≤ s.stackSp.toNat) (vlow : s.stackSp.toNat ≤ vp.toNat) (vhigh : vp.toNat + 64 ≤ block.toNat)
    (own : readPubkey s (s.readU64 (block + 8 * Blk.pool) + 40) = key)
    (size : s.readU64 (s.readU64 (block + 8 * Blk.pool) + 80) = poolSize)
    (magic : s.readU64 (s.readU64 (block + 8 * Blk.pool) + 88) = poolMagic)
    (sh : Shields s key (s.readU64 (block + 8 * Blk.pool)))
    (keys : AddressesKept s A) (hasCore : A (s.readU64 (block + 8 * Blk.core)))
    (other : readPubkey s (s.readU64 (block + 8 * Blk.core) + 8) ≠ key)
    (poolClear : Clear s block 13 (s.readU64 (block + 8 * Blk.pool)))
    (accounts : ∀ x, A x → x = s.readU64 (block + 8 * Blk.pool) ∨ LpFees.Apart x (s.readU64 (block + 8 * Blk.pool)))
    (named : ∀ x, A x → Account x → Clear s block 13 x) :
    let P := fun i : UInt64 => s.readU64 (block + 8 * i)
    let w := after (settleFees block (P Blk.pool + 88)) s
    Runs (settleCalls P block s ++ payout P (P Blk.feeEscrow) (freeCapital w (P Blk.portfolio)))
      (fun t => Leaves s t key A (fun x => LpFees.Apart x (P Blk.pool) ∧ Clear s block 13 x) ∧ Booked w t (P Blk.pool) (P Blk.portfolio))
      (orphanRest block vp (P Blk.pool + 88)) s := by
  intro P w
  have dw : w = after (settleFees block (P Blk.pool + 88)) s := rfl
  clear_value w
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := b.low; have h2 := b.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have pa : Account (P Blk.pool) := b.acc _ (by decide)
  have pa1 := pa.1; have pa2 := pa.2
  unfold orphanRest
  have settle := settle_step (block := block) (v := s) (key := key) (A := A)
    (W := fun x => LpFees.Apart x (P Blk.pool) ∧ Clear s block 13 x) b (by omega)
    own size magic sh keys hasCore other poolClear accounts (fun _ h => h.1) (fun _ h => h.2) named
  refine .part settle.1 fun _ w' e => ?_
  have qw : w = w' := dw.trans (after_ok e)
  obtain ⟨r3, l3, rest⟩ := settle.2 _ w' e
  obtain rfl : w = w' := qw
  clear e
  have bw := b.keep r3
  have hw : w.cpiHandler = s.cpiHandler := l3.handler
  have slot_w (j : UInt64) (l : j.toNat < 13) : w.readU64 (block + 8 * j) = P j := b.same r3 l
  have wsp : w.stackSp.toNat ≤ s.stackSp.toNat := r3.low
  have wroom : s.stackSp.toNat ≤ w.stackSp.toNat + 1480 := r3.room
  have vn : vp.toNat + 64 ≤ ACC_MEM_LO.toNat := by omega
  refine .next fun _ y rv => ?_
  have values := values_ok rv vn (by rw [slot_w _ (by decide)]; exact b.acc _ (by decide))
  have hy : y.cpiHandler = s.cpiHandler := (handler_ok rv).trans hw
  have ysp : y.stackSp = w.stackSp := values.wrote.sp
  have slot_y (j : UInt64) (l : j.toNat < 13) : y.readU64 (block + 8 * j) = P j := by
    have e := slot h2 l
    exact (values.wrote.r64 (by omega) (by omega)).trans (slot_w j l)
  have field_y (x o : UInt64) (ax : Account x) (l : o.toNat ≤ 4096) : y.readU64 (x + 88 + o) = w.readU64 (x + 88 + o) := by
    have high := field_high ax l
    exact values.wrote.r64 (Or.inr (by omega)) (by omega)
  have available : y.readU64 (vp + Val.available) = freeCapital w (P Blk.portfolio) := by
    rw [values.available, slot_w _ (by decide)]; rfl
  have capital_y : y.readU64 (vp + Val.capital) = w.readU64 (P Blk.portfolio + 88 + Pfl.capital) := by
    rw [values.capital, slot_w _ (by decide)]
  refine next_load64 <| next_require fun nonzero => ?_
  rw [available] at nonzero ⊢
  have amount_ne : freeCapital w (P Blk.portfolio) ≠ 0 := bne_iff_ne.mp nonzero
  refine .next fun _ z cr => ?_
  have pw : (P Blk.pool + 88).toNat = (P Blk.pool).toNat + 88 := plus (by simp; omega)
  obtain ⟨touched, held, accrued⟩ := credit_full cr (by omega)
  have hz : z.cpiHandler = s.cpiHandler := (handler_ok cr).trans hy
  have zsp : z.stackSp = w.stackSp := touched.sp.trans ysp
  have keep_z (p : UInt64) (h : p.toNat + 8 ≤ (P Blk.pool).toNat + 88) : z.readU64 p = y.readU64 p :=
    read64_same (by omega) fun a x1 x2 => touched.mem a (by omega)
  have slot_z (j : UInt64) (l : j.toNat < 13) : z.readU64 (block + 8 * j) = P j := by
    have e := slot h2 l
    exact (keep_z _ (by omega)).trans (slot_y j l)
  have below_z (o : UInt64) (l : o.toNat ≤ 56) : z.readU64 (vp + o) = y.readU64 (vp + o) := by
    have e : (vp + o).toNat = vp.toNat + o.toNat := plus (by omega)
    exact keep_z _ (by omega)
  have bz : Block z block := ⟨by rw [zsp]; omega, h2, fun j l => by rw [slot_z j l]; exact b.acc j l⟩
  refine next_acc ?_
  rw [show z.readU64 (block + 8 * Blk.feeEscrow) = P Blk.feeEscrow from slot_z _ (by decide)]
  have out := withdraw_runs (block := block) (v := vp) (dest := P Blk.feeEscrow) (amount := freeCapital w (P Blk.portfolio)) (s := z) bz
    (b.acc _ (by decide)) (by rw [zsp]; omega)
  have list := makes_weaker out.1 (payout_weaker (fun j => z.readU64 (block + 8 * j)) (P Blk.feeEscrow) (freeCapital w (P Blk.portfolio))
    (z.readU64 (vp + Val.positioned)))
  rw [payout_congr (P := fun j => z.readU64 (block + 8 * j)) (Q := P) slot_z] at list
  rw [← List.append_nil (payout P (P Blk.feeEscrow) (freeCapital w (P Blk.portfolio)))]
  refine .part list fun _ t et => .done fun _ u k => ?_
  obtain ⟨-, funded, spares⟩ := out.2 _ t et
  have ht : t.cpiHandler = z.cpiHandler := list.handler et
  steps [bind_ok] at k
  obtain ⟨-, rfl⟩ := k
  -- the keys of the named accounts, up to the payment
  have c72 : (P Blk.pool + 40).toNat = (P Blk.pool).toNat + 40 := plus (by simp; omega)
  have within : ∀ n, ((P Blk.pool + 88).toNat + 536 ≤ n ∧ n < (P Blk.pool + 88).toNat + 544 ∨
        (P Blk.pool + 88).toNat + 624 ≤ n ∧ n < (P Blk.pool + 88).toNat + 632) →
      (P Blk.pool).toNat + 88 ≤ n ∧ n < (P Blk.pool).toNat + extent := fun n h => by simp only [extent]; omega
  have lwy : Leaves w y key A (fun x => LpFees.Apart x (P Blk.pool) ∧ Clear s block 13 x) := by
    refine ⟨hy.trans hw.symm, fun x ax _ _ _ => ⟨fun a ha => values.wrote.mem a (Or.inr ?_), hy.trans hw.symm⟩, fun x _ ax => ?_⟩
    · have := ax.1; have := ha.1; omega
    · have x1 := ax.1; have x2 := ax.2
      have e : (x + 8).toNat = x.toNat + 8 := plus (by simp; omega)
      exact key_same (by omega) fun a l _ => values.wrote.mem a (Or.inr (by omega))
  have lyz : Leaves y z key A (fun x => LpFees.Apart x (P Blk.pool) ∧ Clear s block 13 x) :=
    (Leaves.pool touched (hz.trans hy.symm) pa within accounts).weaken fun _ h => h.1
  have lsz := (l3.trans lwy).trans lyz
  have own_w : readPubkey w (P Blk.pool + 40) = key := by
    refine (key_same (by omega) fun a x1 x2 => rest a (show Inside (P Blk.pool) a from ⟨by omega, by omega, by omega⟩) fun f m => ?_).trans own
    change a.toNat < (P Blk.pool + 88 + f.1).toNat ∨ (P Blk.pool + 88 + f.1).toNat + f.2 ≤ a.toNat
    have at' (o : UInt64) (l : o.toNat ≤ 700) : (P Blk.pool + 88 + o).toNat = (P Blk.pool).toNat + 88 + o.toNat := by
      rw [plus (by omega), pw]
    refine Or.inl ?_
    simp only [feeFields, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [at' _ (by decide)] <;> omega
  have own_z : readPubkey z (P Blk.pool + 40) = key := by
    refine (key_same (by omega) fun a x1 x2 => (touched.mem a (by omega)).trans (values.wrote.mem a (Or.inr (by omega)))).trans own_w
  have ztop : z.stackSp.toNat < ACC_MEM_LO.toNat := by rw [zsp]; omega
  have core_z : z.readU64 (block + 8 * Blk.core) = P Blk.core := slot_z _ (by decide)
  have coreAcc : Account (P Blk.core) := b.acc _ (by decide)
  have core_name : readPubkey z (P Blk.core + 8) ≠ key := by
    rw [lsz.named _ hasCore coreAcc]; exact other
  have core_near : Near z (moves (fun j => z.readU64 (block + 8 * j)) (P Blk.feeEscrow) 7 (freeCapital w (P Blk.portfolio))).program := by
    change Near z (z.readU64 (block + 8 * Blk.core))
    rw [core_z]; exact (near coreAcc ztop).1
  have core_other : readPubkey z ((moves (fun j => z.readU64 (block + 8 * j)) (P Blk.feeEscrow) 7 (freeCapital w (P Blk.portfolio))).program + 8) ≠ key := by
    change readPubkey z (z.readU64 (block + 8 * Blk.core) + 8) ≠ key
    rw [core_z]; exact core_name
  have moveBeside {x : UInt64} (c : Clear s block 13 x) (d : Aside (P Blk.feeEscrow) x) :
      Beside (movesPositioned (fun j => z.readU64 (block + 8 * j)) (P Blk.feeEscrow) (freeCapital w (P Blk.portfolio))) x :=
    beside_positioned (fun j l => by rw [slot_z j l]; exact c j l) d
  have kept : Kept (P Blk.pool) z t := spares.1 key _ ht (sh.of hz) pa (moveBeside poolClear (poolClear _ (by decide))) core_near own_z core_other
  have field (o : UInt64) (l : o.toNat ≤ 4000) : t.readU64 (P Blk.pool + 88 + o) = z.readU64 (P Blk.pool + 88 + o) := by
    have e : (P Blk.pool + 88 + o).toNat = (P Blk.pool).toNat + 88 + o.toNat := by rw [plus (by omega), pw]
    exact read64_same (by omega) fun a x1 x2 => kept.mem a ⟨by omega, by omega, by omega⟩
  have at' (o : UInt64) (l : o.toNat ≤ 700) : (P Blk.pool + 88 + o).toNat = (P Blk.pool).toNat + 88 + o.toNat := by
    rw [plus (by omega), pw]
  have e536 : (P Blk.pool + 88 + Pool.treasuryAccrued).toNat = (P Blk.pool).toNat + 88 + 536 := at' 536 (by decide)
  have e552 : (P Blk.pool + 88 + Pool.ownerlessAccrued).toNat = (P Blk.pool).toNat + 88 + 552 := at' 552 (by decide)
  have e624 : (P Blk.pool + 88 + Pool.treasuryHeld).toNat = (P Blk.pool).toNat + 88 + 624 := at' 624 (by decide)
  have last := wrote64 t (p := P Blk.pool + 88 + Pool.ownerlessAccrued)
    (v := t.readU64 (P Blk.pool + 88 + Pool.ownerlessAccrued) + freeCapital w (P Blk.portfolio)) (by omega)
  have lzt : Leaves z t key A (fun x => LpFees.Apart x (P Blk.pool) ∧ Clear s block 13 x) :=
    Leaves.order spares ht core_near core_other (keys.of hz) (fun x h => moveBeside h.2 (h.2 _ (by decide)))
      (fun x m ax => moveBeside (named x m ax) (named x m ax _ (by decide)))
  have lsu : Leaves s (t.writeU64 (P Blk.pool + 88 + Pool.ownerlessAccrued)
      (t.readU64 (P Blk.pool + 88 + Pool.ownerlessAccrued) + freeCapital w (P Blk.portfolio))) key A
      (fun x => LpFees.Apart x (P Blk.pool) ∧ Clear s block 13 x) :=
    (lsz.trans lzt).trans ((Leaves.pool last.touched rfl pa (fun n h => by simp only [extent]; omega) accounts).weaken fun _ h => h.1)
  refine ⟨lsu, amount_ne, ?_, ?_, ?_, ?_⟩
  · rw [← capital_y, ← below_z Val.capital (by decide)]; exact funded
  · rw [last.r64 (by omega) (by omega), field _ (by decide), held, field_y _ _ pa (by decide)]
  · rw [last.r64 (by omega) (by omega), field _ (by decide), accrued, field_y _ _ pa (by decide)]
  · rw [SvmState.readU64_writeU64_same, field _ (by decide),
      show z.readU64 (P Blk.pool + 88 + Pool.ownerlessAccrued) = y.readU64 (P Blk.pool + 88 + Pool.ownerlessAccrued) from
        read64_same (by omega) fun a x1 x2 => touched.mem a (by omega),
      field_y _ _ pa (by decide)]


instance (a b c : UInt64) : Silent (evidenceUsable a b c) := by silent [evidenceUsable, limitIsArmed]
instance (a b c : UInt64) : Reads (evidenceUsable a b c) := by only_reads [evidenceUsable, limitIsArmed]
instance (a b c d : UInt64) : Silent (legMargin a b c d) := by silent [legMargin]
instance (a b c d : UInt64) : Reads (legMargin a b c d) := by only_reads [legMargin]
instance (a b c d : UInt64) : Silent (marginsCurrent a b c d) := by silent [marginsCurrent]
instance (a b c d : UInt64) : Reads (marginsCurrent a b c d) := by only_reads [marginsCurrent]
instance (a b c : UInt64) : Silent (currentLeg a b c) := by silent [currentLeg, legOpen]
instance (a b c : UInt64) : Reads (currentLeg a b c) := by only_reads [currentLeg, legOpen]
instance (a b c : UInt64) : Silent (positionsCurrent a b c) := by silent [positionsCurrent]
instance (a b c : UInt64) : Reads (positionsCurrent a b c) := by only_reads [positionsCurrent]
instance (a b c : UInt64) (d : Bool) : Silent (checkValuation a b c d) := by silent [checkValuation]
instance (a b c : UInt64) (d : Bool) : Reads (checkValuation a b c d) := by only_reads [checkValuation]
instance (a b : UInt64) : Silent (requireOwnerless a b) := by silent [requireOwnerless]

/-- Everything `recoverOrphan` does before it gives its first order. -/
def orphanChecks (block program : UInt64) : SolanaM Unit := do
  let _ ← stackAlloc 40
  let _ ← stackAlloc Val.block
  blockWritable block
  let p ← lpPool (← acc block Blk.pool) program
  blockBindings block p program
  requireOwnerless block p
  let _ ← knownMarket (← acc block Blk.market)

/-- Everything `recoverOrphan` does before fee settlement: the checks, and then the claim of the pool in a resolved market
    or the valuation precondition in any other. -/
def orphanStart (block program : UInt64) : SolanaM Unit := do
  let clock ← stackAlloc 40
  let _ ← stackAlloc Val.block
  blockWritable block
  let p ← lpPool (← acc block Blk.pool) program
  blockBindings block p program
  requireOwnerless block p
  let status ← knownMarket (← acc block Blk.market)
  if status >= 2 then claimPool block
  else
    readClock clock
    checkValuation block clock status false

/-- What holds when `recoverOrphan` succeeds. `a i` is the account at position `i`; `s` is the state before, `w` the state
    after the claim and the fee settlement, `t` the state after. -/
structure Recovered (s w t : SvmState) (program : UInt64) (a : UInt64 → UInt64) : Prop where
  /-- The pool is a pool of this program. -/
  pool : IsPool s (a 0) program
  /-- When the instruction begins, no share exists or is locked and no request has a claim. -/
  ownerless : Ownerless s a
  /-- The share mint, the market, the portfolio, the fee escrow and Core are the right ones. -/
  mint : readPubkey s (a 1 + 8) = readPubkey s (a 0 + 88 + Pool.shareMint)
  market : readPubkey s (a 2 + 8) = readPubkey s (a 0 + 88 + Pool.market)
  portfolio : readPubkey s (a 3 + 8) = readPubkey s (a 0 + 88 + Pool.portfolio)
  escrow : readPubkey s (a 6 + 8) = readPubkey s (a 0 + 88 + Pool.feeEscrow)
  core : readPubkey s (a 11 + 8) = coreProgram
  /-- The free capital is not zero, is at most the portfolio's capital, and is booked to the treasury. -/
  booked : Booked w t (a 0) (a 3)
  /-- No other account of this program changes: none that lies apart from the accounts of the instruction and that `Shields` covers. -/
  others : ∀ x, Account x → LpFees.Apart x (a 0) → (∀ j : UInt64, j.toNat < 13 → Aside (a j) x) → Shields s (readPubkey s program) x →
    readPubkey s (x + 40) = readPubkey s program → Kept x s t

/-- **RecoverOrphan.** With no share and no claim left, the pool's free capital goes into the pool's own fee escrow and is
    booked to the treasury. Nobody signs: anyone may call it. The orders the program gives are: the claim of the pool,
    fee settlement, and at most one payment of the free capital into the fee escrow `a 6`. It gives no other order.
    `u` is the state after the checks, `v` the state before fee settlement and `w` the state after it. -/
theorem recover_orphan {block program : UInt64} {s : SvmState} (i : Input s block 13) (pn : Near s program)
    (room : 4096 ≤ s.stackSp.toNat)
    (sh : Shields s (readPubkey s program) (s.readU64 (block + 8 * 0)))
    (keys : AddressesKept s (fun x => x = s.readU64 (block + 8 * 11)))
    (ids : readPubkey s program ≠ coreProgram) :
    let a := fun j : UInt64 => s.readU64 (block + 8 * j)
    let u := after (orphanChecks block program) s
    let v := after (orphanStart block program) s
    let w := after (settleFees block (a 0 + 88)) v
    Runs (claims block u ++ (settleCalls a block v ++ payout a (a 6) (freeCapital w (a 3))))
      (fun t => Recovered s w t program a) (recoverOrphan block program) s := by
  intro a u v w
  have du : u = after (orphanChecks block program) s := rfl
  have dv : v = after (orphanStart block program) s := rfl
  have dw : w = after (settleFees block (a 0 + 88)) v := rfl
  clear_value u v w
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have in' (k : UInt64) (l : k.toNat < 13) : Account (a k) := i.acc k l
  have near' (k : UInt64) (l : k.toNat < 13) : Near s (a k) ∧ Near s (a k + 88) := near (in' k l) top
  have b : Block s block := ⟨h1, by omega, i.acc⟩
  unfold recoverOrphan
  refine .next fun clock s1 a1 => .next fun vp s2 a2 => ?_
  obtain ⟨ec, sp1, us1⟩ := alloc_ok a1 (by decide) (by change 40 ≤ s.stackSp.toNat; omega)
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have n64 : (Val.block).toNat = 64 := rfl
  obtain ⟨ev, sp2, us2⟩ := alloc_ok a2 (by decide) (by rw [sp1]; omega)
  rw [sp1] at ev
  refine .next fun _ s3 bw => ?_
  have e3 := block_writable bw
  refine next_acc <| .next fun p s4 pl => ?_
  rw [e3] at pl
  have us12 := us1.trans us2
  have s2sp : s2.stackSp.toNat + 104 = s.stackSp.toNat := by rw [sp2]; omega
  have pool4 : s2.readU64 (block + 8 * Blk.pool) = a 0 := b.same us12.ran (i := Blk.pool) (by decide)
  rw [pool4] at pl
  obtain ⟨rfl, u4, isPool⟩ := pool_ok pl (by omega)
  have us4 := us12.trans u4
  have b4 := b.keep us4.ran
  refine .next fun _ s5 bb => ?_
  obtain ⟨u5, share, -, -, market, portfolio, core⟩ := bindings_ok bb b4 (by have := u4.room; have := u4.low; omega)
  have escrow := escrow_ok bb b4 (by have := u4.room; have := u4.low; omega)
    (by have d1 := (near' 0 (by decide)).2; have := us4.low; exact ⟨by have := d1.1; omega, d1.2⟩)
  have us5 := us4.trans u5
  refine .next fun _ s6 ro => ?_
  have slot5 (j : UInt64) (l : j.toNat < 13) : s5.readU64 (block + 8 * j) = a j := b.same us5.ran l
  have eq5 : a 0 + 88 = s5.readU64 (block + 8 * Blk.pool) + 88 := by
    rw [slot5 _ (by decide)]
  rw [eq5] at ro
  obtain ⟨rfl, ownerless5⟩ := ownerless_ok ro
  refine next_acc <| .next fun status s7 km => ?_
  have q : status = statusOf (s6.readU64 (block + 8 * Blk.market)) s6 := by
    unfold statusOf; rw [km]
  obtain rfl := (reads km).symm
  -- the state after the checks
  have qu : u = s6 := by
    refine du.trans (after_ok (a := ()) ?_)
    unfold orphanChecks
    refine bind_ok.mpr ⟨clock, s1, a1, bind_ok.mpr ⟨vp, s2, a2, bind_ok.mpr ⟨(), s3, bw, ?_⟩⟩⟩
    rw [e3]
    refine bind_ok.mpr ⟨_, s2, acc_ok.mpr ⟨rfl, rfl⟩, ?_⟩
    rw [pool4]
    refine bind_ok.mpr ⟨_, _, pl, bind_ok.mpr ⟨(), _, bb, bind_ok.mpr ⟨(), _, eq5 ▸ ro, ?_⟩⟩⟩
    refine bind_ok.mpr ⟨_, _, acc_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, _, km, rfl⟩⟩
  -- what holds in `u`
  have hu : u.cpiHandler = s.cpiHandler := by
    rw [qu]
    exact (handler_ok km).trans <| (handler_ok ro).trans <| (handler_ok bb).trans <| (handler_ok pl).trans <|
      (handler_ok a2).trans (handler_ok a1)
  have su : u = s6 := qu
  subst su
  have b6 := b.keep us5.ran
  have slot6 (j : UInt64) (l : j.toNat < 13) : u.readU64 (block + 8 * j) = a j := b.same us5.ran l
  have key6 (k : UInt64) (l : k.toNat < 13) : readPubkey u (a k + 8) = readPubkey s (a k + 8) := us5.name (near' k l).1 (by decide)
  have prog2 : readPubkey s2 program = readPubkey s program := by
    have z := us12.name (o := 0) pn (by decide)
    rwa [UInt64.add_zero] at z
  have own_s : readPubkey s (a 0 + 40) = readPubkey s program := by
    rw [← prog2, ← isPool.1, us12.name (near' 0 (by decide)).1 (by decide)]
  have size_s : s.readU64 (a 0 + 80) = poolSize := by
    rw [← isPool.2.1, us12.word (near' 0 (by decide)).1 (by decide)]
  have magic_s : s.readU64 (a 0 + 88) = poolMagic := by
    have w := us12.word (o := 0) (near' 0 (by decide)).2 (by decide)
    rw [UInt64.add_zero] at w
    rw [← isPool.2.2, w]
  have slot4 (j : UInt64) (l : j.toNat < 13) : s4.readU64 (block + 8 * j) = a j := b.same us4.ran l
  have key4 (k : UInt64) (l : k.toNat < 13) : readPubkey s4 (a k + 8) = readPubkey s (a k + 8) := us4.name (near' k l).1 (by decide)
  have field4 (o : UInt64) (l : o.toNat ≤ 4096) : readPubkey s4 (a 0 + 88 + o) = readPubkey s (a 0 + 88 + o) :=
    us4.name (near' 0 (by decide)).2 l
  rw [slot4 _ (by decide), key4 _ (by decide), field4 _ (by decide)] at share market portfolio escrow
  rw [slot4 _ (by decide), key4 _ (by decide)] at core
  have owner5 : Ownerless s a := by
    have word (k o : UInt64) (l : k.toNat < 13) (h : o.toNat ≤ 4096) : u.readU64 (u.readU64 (block + 8 * k) + 88 + o) = s.readU64 (a k + 88 + o) := by
      rw [slot6 k l]; exact us5.word (near' k l).2 h
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := ownerless5
    exact ⟨(word 1 _ (by decide) (by decide)).symm.trans o1, (word 0 _ (by decide) (by decide)).symm.trans o2,
      (word 0 _ (by decide) (by decide)).symm.trans o3, (word 0 _ (by decide) (by decide)).symm.trans o4,
      (word 0 _ (by decide) (by decide)).symm.trans o5, (word 0 _ (by decide) (by decide)).symm.trans o6⟩
  have pa : Account (a 0) := in' 0 (by decide)
  have vps : vp.toNat + 64 ≤ s.stackSp.toNat := by have : (Val.block).toNat = 64 := rfl; omega
  have usp : u.stackSp.toNat ≤ vp.toNat ∧ s.stackSp.toNat ≤ u.stackSp.toNat + 472 :=
    ⟨Nat.le_trans u5.low (Nat.le_trans u4.low (Nat.le_of_eq (congrArg UInt64.toNat sp2))), us5.room⟩
  have keys6 := keys.of hu
  -- from fee settlement on, in whatever state `t0` the claim or the valuation left
  have finish : ∀ t0 : SvmState, v = t0 → t0.cpiHandler = s.cpiHandler →
      (∀ j : UInt64, j.toNat < 13 → t0.readU64 (block + 8 * j) = a j) →
      t0.stackSp.toNat ≤ vp.toNat → s.stackSp.toNat ≤ t0.stackSp.toNat + 744 →
      Leaves s t0 (readPubkey s program) (fun x => x = s.readU64 (block + 8 * 11)) (fun x => Clear s block 13 x) →
      Runs (settleCalls a block v ++ payout a (a 6) (freeCapital w (a 3))) (fun t => Recovered s w t program a)
        (orphanRest block vp (a 0 + 88)) t0 := by
    intro t0 hv ht slots low high l
    subst hv
    have pool0 : v.readU64 (block + 8 * Blk.pool) = a 0 := slots _ (by decide)
    have coreSlot : v.readU64 (block + 8 * Blk.core) = a 11 := slots _ (by decide)
    have kp : Kept (a 0) s v := l.kept _ pa (i.clear 0 (by decide)) (sh.of rfl) own_s
    have clear_v {x : UInt64} (c : Clear s block 13 x) : Clear v block 13 x := fun j lj => by rw [slots j lj]; exact c j lj
    have bv : Block v block := ⟨by omega, b.high, fun j lj => by rw [slots j lj]; exact in' j lj⟩
    have rest := orphan_rest (block := block) (vp := vp) (s := v) (key := readPubkey s program)
      (A := fun x => x = s.readU64 (block + 8 * 11)) bv (by omega) low
      (by omega)
      (by rw [pool0]; exact (kp.owner pa.2).trans own_s)
      (by
        have c80 : (a 0 + 80).toNat = (a 0).toNat + 80 := plus (by have := pa.2; simp; omega)
        have high := pa.1
        have low := pa.2
        rw [pool0]
        exact (read64_same (s := s) (by omega) fun x x1 x2 => kp.mem x ⟨by omega, by omega, by omega⟩).trans size_s)
      (by
        have z := kp.word (o := 0) pa.2 (by decide)
        rw [UInt64.add_zero] at z
        rw [pool0]; exact z.trans magic_s)
      (by rw [pool0]; exact sh.of ht) (keys.of ht)
      coreSlot
      (by rw [coreSlot, l.named _ rfl (in' 11 (by decide)), core]; exact Ne.symm ids)
      (by rw [pool0]; exact clear_v (i.clear 0 (by decide)))
      (by rw [pool0]; rintro x rfl; exact i.apart 11 0 (by decide) (by decide))
      (by rintro x rfl _; exact clear_v (i.clear 11 (by decide)))
    simp only at rest
    rw [settleCalls_congr (block := block) (v := v) (P := fun j => v.readU64 (block + 8 * j)) (Q := a) slots,
      payout_congr (P := fun j => v.readU64 (block + 8 * j)) (Q := a) slots] at rest
    rw [pool0, slots Blk.feeEscrow (by decide), slots Blk.portfolio (by decide), ← dw] at rest
    refine ⟨rest.1, fun r t e => ?_⟩
    obtain ⟨l3, booked⟩ := rest.2 r t e
    have l4 := l3.weaken (V := fun x => LpFees.Apart x (a 0) ∧ Clear s block 13 x) fun _ h => by
      exact ⟨h.1, clear_v h.2⟩
    have all := (l.weaken (V := fun x => LpFees.Apart x (a 0) ∧ Clear s block 13 x) fun _ h => h.2).trans l4
    exact ⟨⟨own_s, size_s, magic_s⟩, owner5, share, market, portfolio, escrow, core, booked,
      fun x ax ap c shx own => all.kept x ax ⟨ap, c⟩ shx own⟩
  have lu : Leaves s u (readPubkey s program) (fun x => x = s.readU64 (block + 8 * 11)) (fun x => Clear s block 13 x) :=
    Leaves.stack us5 hu top
  by_cases st : status ≥ 2
  · rw [ite_eq_left st]
    change Runs _ _ (claimPool block >>= fun _ => orphanRest block vp (a 0 + 88)) u
    have claim := claimPool_runs (key := readPubkey s program)
      (A := fun x => x = s.readU64 (block + 8 * 11)) (W := fun x => Clear s block 13 x) b6 (by omega)
      keys6
      (by rw [slot6 _ (by decide), key6 _ (by decide), core]; exact Ne.symm ids)
      (fun x c j l => by rw [slot6 j l]; exact c j l)
      (fun x m _ j l => by subst m; rw [slot6 j l]; exact i.clear 11 (by decide) j l)
    refine .part claim.1 fun x t0 e => ?_
    obtain ⟨r2, l2⟩ := claim.2 x t0 e
    have hv : v = t0 := by
      refine dv.trans (after_ok (a := x) ?_)
      unfold orphanStart
      refine bind_ok.mpr ⟨clock, s1, a1, bind_ok.mpr ⟨vp, s2, a2, bind_ok.mpr ⟨(), s3, bw, ?_⟩⟩⟩
      rw [e3]
      refine bind_ok.mpr ⟨_, s2, acc_ok.mpr ⟨rfl, rfl⟩, ?_⟩
      rw [pool4]
      refine bind_ok.mpr ⟨_, _, pl, bind_ok.mpr ⟨(), _, bb, bind_ok.mpr ⟨(), _, eq5 ▸ ro, ?_⟩⟩⟩
      refine bind_ok.mpr ⟨_, _, acc_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, _, km, ?_⟩⟩
      rw [ite_eq_left st]
      exact e
    refine finish t0 hv (l2.handler.trans hu) (fun j lj => (b6.same r2 lj).trans (slot6 j lj)) ?_ ?_ (lu.trans l2)
    · have := r2.low; omega
    · have := r2.room; omega
  · rw [ite_eq_right st]
    have nothing : claims block u = [] := by
      unfold claims
      rw [ite_eq_right]
      intro h
      apply st
      rw [q, h.1]; decide
    rw [nothing, List.nil_append]
    change Runs _ _ (readClock clock >>= fun _ => checkValuation block clock status false >>= fun _ => orphanRest block vp (a 0 + 88)) u
    refine .next fun x1 t1 c1 => .next fun x2 t0 c2 => ?_
    have c1' := c1
    steps [readClock] at c1'
    obtain ⟨_, _, k, -, -, et⟩ := c1'
    have cw : clock.toNat + 40 = s.stackSp.toNat := ec
    have wrote : Wrote clock.toNat 40 u t1 := by
      rw [et]; exact clock_wrote k (by omega)
    have same : t0 = t1 := reads c2
    have h1' : t1.cpiHandler = u.cpiHandler := handler_ok c1
    have hv : v = t0 := by
      refine dv.trans (after_ok (a := x2) ?_)
      unfold orphanStart
      refine bind_ok.mpr ⟨clock, s1, a1, bind_ok.mpr ⟨vp, s2, a2, bind_ok.mpr ⟨(), s3, bw, ?_⟩⟩⟩
      rw [e3]
      refine bind_ok.mpr ⟨_, s2, acc_ok.mpr ⟨rfl, rfl⟩, ?_⟩
      rw [pool4]
      refine bind_ok.mpr ⟨_, _, pl, bind_ok.mpr ⟨(), _, bb, bind_ok.mpr ⟨(), _, eq5 ▸ ro, ?_⟩⟩⟩
      refine bind_ok.mpr ⟨_, _, acc_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, _, km, ?_⟩⟩
      rw [ite_eq_right st]
      exact bind_ok.mpr ⟨x1, t1, c1, c2⟩
    subst same
    have l2 : Leaves u t0 (readPubkey s program) (fun x => x = s.readU64 (block + 8 * 11)) (fun x => Clear s block 13 x) :=
      Leaves.below wrote h1' (by omega)
    refine finish t0 hv (h1'.trans hu) (fun j lj => ?_) ?_ ?_ (lu.trans l2)
    · have e := slot b.high lj
      exact (wrote.r64 (by omega) (by omega)).trans (slot6 j lj)
    · rw [wrote.sp]; exact usp.1
    · rw [wrote.sp]; omega

end PerpUpG0003.LpExits
