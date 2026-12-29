/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The statements about the Wrapper's instructions, joined to its entry point: what the entry point hands to a function meets the
  premises about layout, recorded lengths, stack and different keys, and each account is found as the chain stores it. What the
  statements assume of the System program, and what the pool's history assumes of other programs and of the runtime after the
  run, stays a premise.
-/
import PerpUpG0004.LoaderListed
import PerpUpG0004.LoaderWrapperServed
import PerpUpG0004.LpHistorySteps
import PerpUpG0004.LpRequested
import PerpUpG0004.LpDepositValue

set_option autoImplicit false

namespace PerpUpG0004.Loader.Wrapper

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Loader PerpUpG0004.Wrapper
open PerpUpG0004.LpAccounts (role nameOf)
open PerpUpG0004.LpStored (Stored Bank image)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Spaced Lengths Recorded Beside roomOf)
open PerpUpG0004.LpHistory (Loaded)

variable {x : Instr} {s : SvmState} {arr : UInt64} {n size : Nat}

/-! ### The accounts of the chain -/

/-- The accounts of the runtime model's chain in the form in which the pool's history speaks of them. -/
def bank (c : Chain) : Bank := fun k =>
  { owner := (c.acctOrEmpty k).owner
    size := UInt64.ofNat (c.acctOrEmpty k).data.size
    word := fun o => if o.toNat + 8 ≤ (c.acctOrEmpty k).data.size ∧ o.toNat ≤ 4096
      then byteArrayReadU64 (c.acctOrEmpty k).data o.toNat else 0 }

theorem image_stored {a : UInt64} {i : Nat} (h : Shows x s a i) : image s a = bank x.chain (readPubkey s (a + 8)) := by
  rw [h.key]
  have size : (s.readU64 (a + 80)).toNat = (x.chain.acctOrEmpty (x.key i)).data.size := h.size
  unfold image bank
  rw [size]
  congr 1
  · exact h.owner
  · rw [← size, UInt64.ofNat_toNat]
  · funext o
    split
    · rename_i l; exact h.word l.1
    · rfl

/-! ### The premises -/

/-- Two positions, neither of which may repeat the other or repeat the same third one. -/
def clear (aliases i j : UInt64) : Bool :=
  j != i && twin aliases i != j && twin aliases j != i && (twin aliases i == 0xff || twin aliases i != twin aliases j)

theorem paired_keys {aliases i j : UInt64} (p : Paired x aliases n) (few : n ≤ 255) (li : i.toNat < n) (lj : j.toNat < n)
    (c : clear aliases i j = true) : x.key i.toNat ≠ x.key j.toNat := fun e => by
  unfold clear at c
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at c
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := c
  rcases p i li with f | ⟨l, f, k⟩ <;> rcases p j lj with g | ⟨l', g, k'⟩
  · exact bne_iff_ne.mp c1 (UInt64.toNat_inj.mp (first_same f g e)).symm
  · exact bne_iff_ne.mp c3 (UInt64.toNat_inj.mp (first_same g f (k'.trans e.symm)))
  · exact bne_iff_ne.mp c2 (UInt64.toNat_inj.mp (first_same f g (k.trans e)))
  · rcases c4 with z | z
    · rw [eq_of_beq z, show (0xff : UInt64).toNat = 255 from rfl] at l; omega
    · exact bne_iff_ne.mp z (UInt64.toNat_inj.mp (first_same f g (k.trans (e.trans k'.symm))))

/-- The keys that the function reads differ at two such positions. -/
theorem Twinned.keys {aliases i j : UInt64} (g : Twinned x s arr n size aliases) (b : x.Small) (li : i.toNat < n)
    (lj : j.toNat < n) (c : clear aliases i j = true) : readPubkey s (role s arr i + 8) ≠ readPubkey s (role s arr j + 8) := by
  have few : n ≤ 255 := g.all ▸ b.few
  rw [(g.handed.shows b i li).key, (g.handed.shows b j lj).key]
  exact paired_keys g.paired few li lj c

theorem Twinned.apart {aliases i : UInt64} {js : List UInt64} (g : Twinned x s arr n size aliases) (b : x.Small) (l : i.toNat < n)
    (h : js.all (fun j => decide (j.toNat < n) && clear aliases i j) = true) : KeyApart s arr i js := fun j m => by
  have q := List.all_eq_true.mp h j m
  rw [Bool.and_eq_true] at q
  exact g.keys b l (of_decide_eq_true q.1) q.2

/-- The mask of permitted pairs of an instruction, by the first byte of its data. The others permit none. -/
def pairsOf (op : UInt8) : Option UInt64 :=
  if op = 21 then some executeAliases else if op = 22 then some cancelAliases else if op = 23 then some collectAliases else none

/-- **What the entry point hands over, as the statements about functions ask for it:** the list is `Laid`, every account is
    stored under its key as the chain has it (`Loaded`), and the keys at two positions of the instruction differ, unless its mask
    of permitted pairs is about them. -/
structure Placed (x : Instr) (s : SvmState) (arr : UInt64) (n : Nat) : Prop extends Laid x s arr n where
  loaded : Loaded (bank x.chain) s arr n
  keys : ∀ i j : UInt64, i.toNat < x.metas.length → j.toNat < x.metas.length → i ≠ j →
    (∀ a, pairsOf (byteArrayRead x.data 0) = some a → clear a i j = true) → nameOf s arr i ≠ nameOf s arr j

theorem Given.placed (g : Given x s arr n size) (b : x.Small) : Placed x s arr n :=
  ⟨g.handed.laid b (by decide) g.all, fun i l => image_stored (g.handed.shows b i l),
    fun i j li lj ne _ => g.handed.keys_apart b g.different i j (g.all ▸ li) (g.all ▸ lj) ne⟩

theorem Twinned.placed {aliases : UInt64} (g : Twinned x s arr n size aliases) (b : x.Small)
    (op : pairsOf (byteArrayRead x.data 0) = some aliases) : Placed x s arr n :=
  ⟨g.handed.laid b (by decide) g.all, fun i l => image_stored (g.handed.shows b i l),
    fun i j li lj _ c => g.keys b (g.all ▸ li) (g.all ▸ lj) (c _ op)⟩

/-- An instruction that permits no pair gives different keys at one position and any others. -/
theorem Placed.apart (p : Placed x s arr n) (all : x.metas.length = n) (none : pairsOf (byteArrayRead x.data 0) = none)
    {i : UInt64} {js : List UInt64} (l : i.toNat < n) (h : js.all (fun j => decide (j.toNat < n) && j != i) = true) :
    KeyApart s arr i js := fun j m => by
  have q := List.all_eq_true.mp h j m
  rw [Bool.and_eq_true] at q
  exact p.keys i j (all ▸ l) (all ▸ of_decide_eq_true q.1) (fun e => bne_iff_ne.mp q.2 e.symm) fun a z => by
    rw [none] at z; exact absurd z nofun

theorem executing_clear : ∀ i < 19, ∀ j < 19, i = j ∨ (i = 0 ∧ j = 14 ∨ i = 14 ∧ j = 0) ∨
    clear executeAliases (UInt64.ofNat i) (UInt64.ofNat j) = true := by decide

/-- **The keys of an execution**: all differ, but that payer and owner may be one. -/
theorem execute_apart (g : Twinned x s arr 19 size executeAliases) (b : x.Small) : LpRequested.Apart s arr :=
  fun i j li lj ne e => by
    rcases executing_clear _ li _ lj with q | q | q
    · exact absurd (UInt64.toNat_inj.mp q) ne
    · exact (q.imp (fun q => ⟨UInt64.toNat_inj.mp q.1, UInt64.toNat_inj.mp q.2⟩)
        fun q => ⟨UInt64.toNat_inj.mp q.1, UInt64.toNat_inj.mp q.2⟩)
    · rw [UInt64.ofNat_toNat, UInt64.ofNat_toNat] at q
      exact absurd e (g.keys b li lj q)

theorem Given.apart (g : Given x s arr n size) (b : x.Small) {i : UInt64} {js : List UInt64} (l : i.toNat < n)
    (h : js.all (fun j => decide (j.toNat < n) && j != i) = true) : KeyApart s arr i js := g.handed.apart b g.different l h

theorem Given.distinct (g : Given x s arr n size) (b : x.Small) (i j : UInt64) (li : i.toNat < n) (lj : j.toNat < n)
    (e : s.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * j)) : i = j :=
  Classical.byContradiction fun ne => g.handed.different_words b g.different i j li lj ne e

/-! ### The instructions -/

/-- The function of ten of the instructions, by the first byte of the data, with the data and the program's id of the
    instruction. The others are named in `Ready` itself. -/
def functionOf (x : Instr) (arr : UInt64) : SolanaM Unit :=
  match byteArrayRead x.data 0 with
  | 6 => graduate arr x.dataAt x.programAt
  | 7 => redeemResolved arr x.dataAt x.programAt
  | 9 => settleFeesAlone arr x.programAt
  | 10 => claimFees arr x.programAt
  | 12 => requestDeposit arr x.dataAt x.programAt
  | 15 => recoverOrphan arr x.programAt
  | 16 => requestRedeem arr x.dataAt x.programAt
  | 22 => cancelLpRequest arr x.programAt
  | 23 => collectRequest arr x.programAt
  | 24 => reserveMarket arr x.dataAt x.programAt
  | _ => SolanaM.fail 0

/-- **An accepted run of the Wrapper with the premises of the statements about it.** Each case names the first byte of the
    instruction data, the count of accounts and the length of the data (`Sent`), and keeps the run of the function. `t` is the
    state at the end. -/
inductive Ready (x : Instr) (t : SvmState) : Prop
  /-- `Identity` is given no account, and its 33 bytes of data name the commitment. The function reads the count of the accounts
      and the place of the data at `input` (`Block`). -/
  | identity {s : SvmState} {input : UInt64} : Sent x 1 0 33 →
      byteArrayReadPubkey x.data 1 = ⟨COMMITMENT_0, COMMITMENT_1, COMMITMENT_2, COMMITMENT_3⟩ →
      Block x s input 40 → runIdentity input s = .ok () t → Ready x t
  /-- `Graduate` and `ReserveMarket`, with `Laid` and `Ten`. -/
  | founding {s : SvmState} {arr : UInt64} {n : Nat} {own bound js : List UInt64} :
      (Sent x 6 29 45 ∧ n = 29 ∨ Sent x 24 10 25 ∧ n = 10) →
      functionOf x arr s = .ok () t → LpFounded.Accepted s t arr x.programAt n own bound js → Placed x s arr n → Ready x t
  /-- `RedeemResolved`, `SettleFees`, `ClaimFees`, `RequestDeposit`, `RecoverOrphan`, `RequestRedeem`, `CancelLpRequest` and
      `CollectLpRequest`, with all keys apart that the statements ask for. `p` is the position of the pool. The six values in the
      list below are the first byte, the count of accounts, the length of the data, and what fixes which case of
      `LpLeaving.Accepted` it is. -/
  | passing {s : SvmState} {arr p : UInt64} {n : Nat} {own bound js : List UInt64} :
      (byteArrayRead x.data 0, n, x.data.size, p, own, bound) ∈ [((7 : UInt8), 15, 18, 1, [], [2, 3, 4, 7, 9]),
        (9, 10, 1, 0, [], [1, 2, 4, 6]), (10, 5, 1, 0, [], [1]), (12, 11, 37, 1, [4], [0, 3]), (15, 12, 1, 0, [], [2, 3, 6, 8]),
        (16, 10, 38, 1, [4], [0, 3]), (22, 10, 1, 1, [4], [6]), (23, 10, 1, 1, [2], [3, 4])] →
      x.metas.length = n → functionOf x arr s = .ok () t →
      LpLeaving.Accepted (roomOf s) s t arr x.programAt n p own bound js → Placed x s arr n → KeyApart s arr p js → Ready x t
  /-- `AssertPortfolio`: portfolio and market are the accounts 0 and 1. -/
  | asserting {s : SvmState} {arr : UInt64} : Sent x 17 2 51 →
      assertPortfolio (role s arr 0) (role s arr 1) x.dataAt s = .ok () t → Placed x s arr 2 → Ready x t
  /-- `RefreshIfStale`: the market is account 0. -/
  | refreshing {s : SvmState} {arr : UInt64} : Sent x 25 5 1 → refreshIfStale arr s = .ok () t → Placed x s arr 5 → Ready x t
  /-- `ExecuteLpRequest` for a request to deposit, with its `Entry`. -/
  | depositing {s : SvmState} {arr : UInt64} : Sent x 21 19 1 →
      executeLpRequest arr x.programAt s = .ok () t → LpDepositValue.Entry (roomOf s) s arr x.programAt →
      LpLeaving.Accepted (roomOf s) s t arr x.programAt 19 1 [13] [2, 3, 4, 7, 9, 17, 18] [2, 3, 4, 7, 9, 15, 16, 17, 18] →
      Placed x s arr 19 → KeyApart s arr 1 [2, 3, 4, 7, 9, 15, 16, 17, 18] → Ready x t
  /-- `ExecuteLpRequest` for a request to redeem, with its `Entry`, the keys of the accounts that are paid and the run. -/
  | returning {s : SvmState} {arr : UInt64} : Sent x 21 19 1 →
      LpRequested.Accepted (roomOf s) s t arr x.programAt → Placed x s arr 19 → Ready x t

/-- An accepted `ExecuteLpRequest`: which of the two statements holds, the stored kind of the request decides. -/
theorem executing_ready {t : SvmState} (sent : Sent x 21 19 1) (h : executeLpRequest arr x.programAt s = .ok () t)
    (p : Placed x s arr 19) (a : LpRequested.Apart s arr) : Ready x t := by
  have room := p.room
  obtain ⟨keys, payees⟩ := LpRequested.apart_keys a
  have apart {i : UInt64} {js : List UInt64} (l : i.toNat < 19) (h : js.all (fun j => decide (j.toNat < 19) && j != i &&
      !((i == 0 && j == 14) || (i == 14 && j == 0))) = true) : KeyApart s arr i js := fun j m e => by
    have q := List.all_eq_true.mp h j m
    rw [Bool.and_eq_true, Bool.and_eq_true] at q
    obtain ⟨⟨q1, q2⟩, q3⟩ := q
    rcases a i j l (of_decide_eq_true q1) (fun z => bne_iff_ne.mp q2 z.symm) e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact absurd q3 (by decide)
  by_cases k : s.readU8 (role s arr 13 + 88 + Req.kind) = 0
  · exact .depositing sent h ⟨p.input, p.lengths, p.spaced, by omega, p.program, k, a⟩
      (.execute h k (apart (by decide) (by decide)) (apart (by decide) (by decide)) (apart (by decide) (by decide))) p
      (apart (by decide) (by decide))
  · exact .returning sent ⟨⟨p.input, p.lengths, p.spaced, by omega, p.program, k, keys⟩, payees, h⟩ p

theorem identity_reads (b : x.Small) {input : UInt64} {used : Nat} {u : Unit} {t : SvmState} (B : Block x s input used)
    (size : x.data.size = 33) (h : runIdentity input s = .ok u t) :
    byteArrayReadPubkey x.data 1 = ⟨COMMITMENT_0, COMMITMENT_1, COMMITMENT_2, COMMITMENT_3⟩ := by
  unfold runIdentity at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  rw [(shaped b B h1).1] at h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  obtain ⟨e2, x2⟩ := load64_ok.mp h2
  rw [x2, e2, B.data] at h
  obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
  obtain ⟨e3, -⟩ := LpSteps.is_ok.mp h3
  have c := (require_ok.mp h).1
  rw [e3] at c
  have q := of_decide_eq_true c
  rw [← q]
  exact (B.keeps.data_key b (o := 1) (by rw [size]; decide)).symm

/-- **The Wrapper's accepted instructions, from the loader's state.** If the entry point accepts an instruction whose input is
    `Small`, the premises of the statements about that instruction hold as `Ready` lists them. -/
theorem accepted_ready (b : x.Small) {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok () t) : Ready x t := by
  rcases from_loader b with r | r
  · exact absurd h (r () t)
  generalize entrypoint ACC_MEM_LO x.state = run at h r
  cases r with
  | identity op none size B => exact .identity ⟨op, none, size⟩ (identity_reads b B size h) B h
  | graduate op g =>
    have p := g.placed b
    exact .founding (.inl ⟨⟨op, g.all, g.size⟩, rfl⟩) (by rw [functionOf, op]; exact h)
      (.graduate h ⟨⟨p.input, g.distinct b⟩, p.top, p.room⟩) p
  | reserveMarket op g =>
    have p := g.placed b
    have room := p.room
    exact .founding (.inr ⟨⟨op, g.all, g.size⟩, rfl⟩) (by rw [functionOf, op]; exact h)
      (.reserve h ⟨p.input, g.distinct b, by omega, p.top⟩ (by omega)) p
  | redeemResolved op _ g =>
    exact .passing (by rw [op, g.size]; simp) g.all (by rw [functionOf, op]; exact h)
      (.terminal h (g.apart b (by decide) (by decide)) (g.apart b (by decide) (by decide)))
      (g.placed b) (g.apart b (by decide) (by decide))
  | settleFees op g =>
    exact .passing (by rw [op, g.size]; simp) g.all (by rw [functionOf, op]; exact h)
      (.fees h (g.apart b (by decide) (by decide)) (g.apart b (by decide) (by decide)))
      (g.placed b) (g.apart b (by decide) (by decide))
  | claimFees op g =>
    exact .passing (by rw [op, g.size]; simp) g.all (by rw [functionOf, op]; exact h)
      (.claim h) (g.placed b) (g.apart b (by decide) (by decide))
  | requestDeposit op g =>
    exact .passing (by rw [op, g.size]; simp) g.all (by rw [functionOf, op]; exact h)
      (.deposit h (g.apart b (by decide) (by decide))) (g.placed b)
      (g.apart b (by decide) (by decide))
  | recoverOrphan op g =>
    exact .passing (by rw [op, g.size]; simp) g.all (by rw [functionOf, op]; exact h)
      (.orphan h (g.apart b (by decide) (by decide)) (g.apart b (by decide) (by decide)))
      (g.placed b) (g.apart b (by decide) (by decide))
  | requestRedeem op _ g =>
    exact .passing (by rw [op, g.size]; simp) g.all (by rw [functionOf, op]; exact h)
      (.redeem h (g.apart b (by decide) (by decide))) (g.placed b)
      (g.apart b (by decide) (by decide))
  | assertPortfolio op g => exact .asserting ⟨op, g.all, g.size⟩ h (g.placed b)
  | refreshIfStale op g => exact .refreshing ⟨op, g.all, g.size⟩ h (g.placed b)
  | executeLpRequest op g =>
    exact executing_ready ⟨op, g.all, g.size⟩ h (g.placed b (by rw [op]; rfl)) (execute_apart g b)
  | cancelLpRequest op g =>
    exact .passing (by rw [op, g.size]; simp) g.all (by rw [functionOf, op]; exact h)
      (.cancel h (g.apart b (by decide) (by decide)))
      (g.placed b (by rw [op]; rfl))
      (g.apart b (by decide) (by decide))
  | @collectRequest s arr op g =>
    refine .passing (by rw [op, g.size]; simp) g.all (by rw [functionOf, op]; exact h)
      (.collect h) (g.placed b (by rw [op]; rfl)) fun j m => ?_
    have q : KeyApart s arr 1 [3, 4, 5, 6] := g.apart b (by decide) (by decide)
    refine q j ?_
    rcases LpPassing.sent_from m with ⟨-, rfl | rfl⟩ | ⟨-, rfl | rfl⟩ <;> decide

end PerpUpG0004.Loader.Wrapper
