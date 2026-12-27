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
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.LpBank (Stored Bank image nameOf)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Spaced Lengths Recorded Beside roomOf)
open PerpUpG0004.LpHistory (Loaded)
open PerpUpG0004.LpAsked (Lotless Zeroes)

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

/-- A word that repeats an earlier one keeps the layout. -/
theorem Lent.placed {k : UInt64} (g : Lent s arr n k) (all : x.metas.length = n) (p : Placed x s arr n) (b : x.Small)
    (lk : k.toNat < n) : Placed x s arr (n + 1) := by
  have few := b.few
  have back (i : UInt64) (l : i.toNat < n + 1) : ∃ j : UInt64, j.toNat < n ∧ role s arr i = role s arr j := by
    rcases Nat.lt_or_ge i.toNat n with lt | ge
    · exact ⟨i, lt, rfl⟩
    · refine ⟨k, lk, ?_⟩
      have e : i = UInt64.ofNat n := UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
      rw [e]; exact g.copy
  exact { p with
    first := fun _ => p.first (by omega)
    input := {
      low := p.input.low
      high := Nat.le_trans g.high (by decide)
      acc := fun i l => by
        obtain ⟨j, lj, e⟩ := back i l
        exact (congrArg Account e).mpr (p.input.acc j lj)
      apart := fun i i' l l' => by
        obtain ⟨j, lj, e⟩ := back i l
        obtain ⟨j', lj', e'⟩ := back i' l'
        exact (congr (congrArg Aside e) e').mpr (p.input.apart j j' lj lj') }
    spaced := fun i i' l l' => by
      obtain ⟨j, lj, e⟩ := back i l
      obtain ⟨j', lj', e'⟩ := back i' l'
      exact (congr (congrArg (Beside (roomOf s)) e) e').mpr (p.spaced j j' lj lj')
    recorded := fun i l => by
      obtain ⟨j, lj, e⟩ := back i l
      have q := p.recorded j lj
      rw [← show role s arr i = s.readU64 (arr + 8 * j) from e] at q
      exact q
    loaded := fun i l => by
      obtain ⟨j, lj, e⟩ := back i l
      have q := p.loaded j lj
      unfold nameOf at q ⊢
      rw [← e] at q
      exact q
    outside := fun q above fin => ⟨(p.outside q above fin).1, fun i l => by
      obtain ⟨j, lj, e⟩ := back i l
      have h := (p.outside q above fin).2 j lj
      rw [← show role s arr i = s.readU64 (arr + 8 * j) from e] at h
      exact h⟩ }

theorem executing_clear : ∀ i < 21, ∀ j < 21, i = j ∨ (i = 0 ∧ j = 15 ∨ i = 15 ∧ j = 0) ∨
    clear executeAliases (UInt64.ofNat i) (UInt64.ofNat j) = true := by decide

/-- **The keys of an execution**, with a reserved lot: all differ, but that payer and owner may be one. -/
theorem execute_apart (g : Twinned x s arr 21 size executeAliases) (b : x.Small) : LpRequested.Apart s arr :=
  fun i j li lj ne e => by
    rcases executing_clear _ li _ lj with q | q | q
    · exact absurd (UInt64.toNat_inj.mp q) ne
    · exact .inl (q.imp (fun q => ⟨UInt64.toNat_inj.mp q.1, UInt64.toNat_inj.mp q.2⟩)
        fun q => ⟨UInt64.toNat_inj.mp q.1, UInt64.toNat_inj.mp q.2⟩)
    · rw [UInt64.ofNat_toNat, UInt64.ofNat_toNat] at q
      exact absurd e (g.keys b li lj q)

/-- Without a lot, where the list repeats the request in the place of the lot. -/
theorem execute_apart_lotless (g : Twinned x s arr 20 size executeAliases) (l : Lent s arr 20 14) (b : x.Small) :
    LpRequested.Apart s arr := by
  have copy : role s arr 20 = role s arr 14 := l.copy
  have main (i j : UInt64) (li : i.toNat < 20) (lj : j.toNat < 20) (ne : i ≠ j)
      (e : readPubkey s (role s arr i + 8) = readPubkey s (role s arr j + 8)) : i = 0 ∧ j = 15 ∨ i = 15 ∧ j = 0 := by
    rcases executing_clear _ (Nat.lt_succ_of_lt li) _ (Nat.lt_succ_of_lt lj) with q | q | q
    · exact absurd (UInt64.toNat_inj.mp q) ne
    · exact q.imp (fun q => ⟨UInt64.toNat_inj.mp q.1, UInt64.toNat_inj.mp q.2⟩)
        fun q => ⟨UInt64.toNat_inj.mp q.1, UInt64.toNat_inj.mp q.2⟩
    · rw [UInt64.ofNat_toNat, UInt64.ofNat_toNat] at q
      exact absurd e (g.keys b li lj q)
  have last (j : UInt64) (l : j.toNat < 20) (e : readPubkey s (role s arr 14 + 8) = readPubkey s (role s arr j + 8)) : j = 14 :=
    Classical.byContradiction fun ne => by
      rcases main 14 j (by decide) l (fun q => ne q.symm) e with q | q
      · exact absurd q.1 (by decide)
      · exact absurd q.1 (by decide)
  intro i j li lj ne e
  have edge {k : UInt64} (l : k.toNat < 21) (ge : 20 ≤ k.toNat) : k = 20 :=
    UInt64.toNat_inj.mp (show k.toNat = 20 by omega)
  rcases Nat.lt_or_ge i.toNat 20 with l1 | g1 <;> rcases Nat.lt_or_ge j.toNat 20 with l2 | g2
  · exact .inl (main i j l1 l2 ne e)
  · have q := edge lj g2
    rw [q, copy] at e
    exact .inr ⟨.inl ⟨last i l1 e.symm, q⟩, copy.symm⟩
  · have q := edge li g1
    rw [q, copy] at e
    exact .inr ⟨.inr ⟨q, last j l2 e⟩, copy.symm⟩
  · exact absurd ((edge li g1).trans (edge lj g2).symm) ne

theorem Given.apart (g : Given x s arr n size) (b : x.Small) {i : UInt64} {js : List UInt64} (l : i.toNat < n)
    (h : js.all (fun j => decide (j.toNat < n) && j != i) = true) : KeyApart s arr i js := g.handed.apart b g.different l h

theorem Given.distinct (g : Given x s arr n size) (b : x.Small) (i j : UInt64) (li : i.toNat < n) (lj : j.toNat < n)
    (e : s.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * j)) : i = j :=
  Classical.byContradiction fun ne => g.handed.different_words b g.different i j li lj ne e

/-- Whether the data exclude a lot is the same for the function and for the entry point. -/
theorem lotless_iff (g : Given x s arr n size) (b : x.Small) (l : 17 < x.data.size) :
    Lotless s x.dataAt ↔ (redeemFlags x &&& flagNoLock == 0) = false := by
  unfold Lotless redeemFlags
  have e : s.readU8 (x.dataAt + 17) = byteArrayRead x.data 17 := g.handed.keeps.data_byte b (o := 17) l
  rw [e, Bool.not_eq_true']

/-! ### The instructions -/

/-- The function of nine of the instructions, by the first byte of the data, with the data and the program's id of the
    instruction. The others are named in `Ready` itself. -/
def functionOf (x : Instr) (arr : UInt64) : SolanaM Unit :=
  match byteArrayRead x.data 0 with
  | 6 => graduate arr x.dataAt x.programAt
  | 7 => redeemResolved arr x.dataAt x.programAt
  | 9 => settleFeesAlone arr x.programAt
  | 10 => claimFees arr x.programAt
  | 12 => requestDeposit arr x.dataAt x.programAt
  | 15 => recoverOrphan arr x.programAt
  | 22 => cancelLpRequest arr x.programAt (UInt64.ofNat x.metas.length)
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
      (Sent x 6 30 45 ∧ n = 30 ∨ Sent x 24 10 25 ∧ n = 10) →
      functionOf x arr s = .ok () t → LpFounded.Accepted s t arr x.programAt n own bound js → Placed x s arr n → Ready x t
  /-- `RedeemResolved`, `SettleFees`, `ClaimFees`, `RequestDeposit`, `RecoverOrphan`, `CancelLpRequest` and
      `CollectLpRequest`, with all keys apart that the statements ask for. `p` is the position of the pool. The list has `n`
      accounts, as many as the instruction, but for a cancellation without a lot: there the function's list repeats the request
      at the end. The five values in the list below are the first byte, `n`, the length of the data, and what fixes which case of
      `LpLeaving.Accepted` it is. -/
  | passing {s : SvmState} {arr p : UInt64} {n : Nat} {own bound js : List UInt64} :
      (byteArrayRead x.data 0, n, x.data.size, p, own) ∈ [((7 : UInt8), 16, 18, 1, []), (9, 10, 1, 0, []), (10, 5, 1, 0, []),
        (12, 11, 29, 1, [4]), (15, 13, 1, 0, []), (22, 12, 1, 1, [5, 11]), (23, 10, 1, 1, [2])] →
      (x.metas.length = n ∨ byteArrayRead x.data 0 = 22 ∧ x.metas.length = 11) → functionOf x arr s = .ok () t →
      LpLeaving.Accepted (roomOf s) s t arr x.programAt n p own bound js → Placed x s arr n → KeyApart s arr p js → Ready x t
  /-- `RequestRedeem`. The byte of the data that excludes a lot decides which of the two it is: without a lot the instruction has
      ten accounts, and the function's list repeats the request in the place of the lot; with one it has eleven. With a lot, one
      premise is left: the System program fills the new lot with zeros (`Zeroes`). -/
  | redeeming {s : SvmState} {arr : UInt64} : (Lotless s x.dataAt ∧ Sent x 16 10 50 ∧ role s arr 10 = role s arr 4 ∨
        ¬ Lotless s x.dataAt ∧ Sent x 16 11 50) → requestRedeem arr x.dataAt x.programAt s = .ok () t →
      ((¬ Lotless s x.dataAt → Zeroes (roomOf s) s arr x.programAt 11 9 10) →
        LpLeaving.Accepted (roomOf s) s t arr x.programAt 11 1 [4, 10] [0, 3] [0, 3, 5]) →
      Placed x s arr 11 → KeyApart s arr 1 [0, 3, 5] → Ready x t
  /-- `SettleLocked`, with its `Layout`. -/
  | settling {s : SvmState} {arr : UInt64} : Sent x 13 17 9 →
      LpCohortSettled.Accepted (roomOf s) s t arr x.dataAt x.programAt → Placed x s arr 17 → Ready x t
  /-- `CollectLocked`. -/
  | collecting {s : SvmState} {arr : UInt64} : Sent x 14 8 1 → collectLocked arr x.programAt s = .ok () t →
      Placed x s arr 8 → Ready x t
  /-- `AssertPortfolio`: portfolio and market are the accounts 0 and 1. -/
  | asserting {s : SvmState} {arr : UInt64} : Sent x 17 2 51 →
      assertPortfolio (role s arr 0) (role s arr 1) x.dataAt s = .ok () t → Placed x s arr 2 → Ready x t
  /-- `ExecuteLpRequest` for a request to deposit, with its `Entry`. `count` is the number of accounts of the instruction, which
      the function is given. With 20 the function's list repeats the request in the place of the lot. -/
  | depositing {s : SvmState} {arr count : UInt64} : Sent x 21 count.toNat 1 → count = 20 ∨ count = 21 →
      executeLpRequest arr x.programAt count s = .ok () t → LpDepositValue.Entry (roomOf s) s arr x.programAt count →
      LpLeaving.Accepted (roomOf s) s t arr x.programAt 21 1 [14] [2, 3, 4, 7, 9, 18, 19] [2, 3, 4, 7, 9, 16, 17, 18, 19] →
      Placed x s arr 21 → KeyApart s arr 1 [2, 3, 4, 7, 9, 16, 17, 18, 19] → Ready x t
  /-- `ExecuteLpRequest` for a request to redeem, with its `Entry`, the keys of the accounts that are paid and the run. -/
  | returning {s : SvmState} {arr count : UInt64} : Sent x 21 count.toNat 1 → count = 20 ∨ count = 21 →
      LpRequested.Accepted (roomOf s) s t arr x.programAt count → Placed x s arr 21 → Ready x t

/-- An accepted `ExecuteLpRequest`: which of the two statements holds, the stored kind of the request decides. -/
theorem executing_ready {t : SvmState} {count : UInt64} (sent : Sent x 21 count.toNat 1) (two : count = 20 ∨ count = 21)
    (h : executeLpRequest arr x.programAt count s = .ok () t) (p : Placed x s arr 21) (a : LpRequested.Apart s arr)
    (alone : count ≠ 21 → role s arr 20 = role s arr 14) : Ready x t := by
  have room := p.room
  obtain ⟨keys, payees⟩ := LpRequested.apart_keys a
  have apart {i : UInt64} {js : List UInt64} (l : i.toNat < 21) (h : js.all (fun j => decide (j.toNat < 21) && j != i &&
      !((i == 0 && j == 15) || (i == 15 && j == 0) || (i == 14 && j == 20) || (i == 20 && j == 14))) = true) :
      KeyApart s arr i js := fun j m e => by
    have q := List.all_eq_true.mp h j m
    rw [Bool.and_eq_true, Bool.and_eq_true] at q
    obtain ⟨⟨q1, q2⟩, q3⟩ := q
    rcases a i j l (of_decide_eq_true q1) (fun z => bne_iff_ne.mp q2 z.symm) e with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩ <;> exact absurd q3 (by decide)
  by_cases k : s.readU8 (role s arr 14 + 88 + Req.kind) = 0
  · exact .depositing sent two h ⟨p.input, p.lengths, p.spaced, by omega, p.program, k, alone, a⟩
      (.execute h k alone (apart (by decide) (by decide)) (apart (by decide) (by decide)) (apart (by decide) (by decide))) p
      (apart (by decide) (by decide))
  · exact .returning sent two ⟨⟨p.input, p.lengths, p.spaced, by omega, p.program, k, alone, keys⟩, payees, h⟩ p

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
    exact .passing (by rw [op, g.size]; simp) (.inl g.all) (by rw [functionOf, op]; exact h)
      (.terminal h (g.apart b (by decide) (by decide)) (g.apart b (by decide) (by decide)))
      (g.placed b) (g.apart b (by decide) (by decide))
  | settleFees op g =>
    exact .passing (by rw [op, g.size]; simp) (.inl g.all) (by rw [functionOf, op]; exact h)
      (.fees h (g.apart b (by decide) (by decide)) (g.apart b (by decide) (by decide)))
      (g.placed b) (g.apart b (by decide) (by decide))
  | claimFees op g =>
    exact .passing (by rw [op, g.size]; simp) (.inl g.all) (by rw [functionOf, op]; exact h)
      (.claim h) (g.placed b) (g.apart b (by decide) (by decide))
  | requestDeposit op g =>
    exact .passing (by rw [op, g.size]; simp) (.inl g.all) (by rw [functionOf, op]; exact h)
      (.deposit h (g.apart b (by decide) (by decide))) (g.placed b)
      (g.apart b (by decide) (by decide))
  | recoverOrphan op g =>
    exact .passing (by rw [op, g.size]; simp) (.inl g.all) (by rw [functionOf, op]; exact h)
      (.orphan h (g.apart b (by decide) (by decide)) (g.apart b (by decide) (by decide)))
      (g.placed b) (g.apart b (by decide) (by decide))
  | @requestRedeem s arr op lot g =>
    have with_lot : ¬ Lotless s x.dataAt := fun q => by
      rw [(lotless_iff g b (by rw [g.size]; decide)).mp q] at lot; exact absurd lot (by decide)
    exact .redeeming (.inr ⟨with_lot, op, g.all, g.size⟩) h (fun zero =>
      .redeem h (g.apart b (by decide) (by decide)) (fun q => absurd q with_lot)
      fun _ => ⟨g.apart b (by decide) (by decide), zero with_lot⟩) (g.placed b) (g.apart b (by decide) (by decide))
  | @requestRedeemLotless s arr op lot g l =>
    have without : Lotless s x.dataAt := (lotless_iff g b (by rw [g.size]; decide)).mpr lot
    have copy : role s arr 10 = role s arr 4 := l.copy
    have pool : KeyApart s arr 1 [4] := g.apart b (by decide) (by decide)
    refine .redeeming (.inl ⟨without, ⟨op, g.all, g.size⟩, copy⟩) h (fun _ =>
      .redeem h (fun j m => ?_) (fun _ => copy) fun q => absurd without q)
      (l.placed g.all (g.placed b) b (by decide)) (g.apart b (by decide) (by decide))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact pool 4 (.head _)
    · rw [show s.readU64 (arr + 8 * 10) = s.readU64 (arr + 8 * 4) from copy]; exact pool 4 (.head _)
  | settleLocked op g =>
    have p := g.placed b
    have room := p.room
    obtain ⟨-, d2, d3⟩ := data_place b
    exact .settling ⟨op, g.all, g.size⟩ ⟨p.input, by omega, p.program, h, p.lengths, {
      spaced := p.spaced
      data := p.outside _ (Nat.le_refl _) (by omega)
      program := p.outside _ (by omega) (by omega)
      pool := g.apart b (by decide) (by decide)
      mint := g.apart b (by decide) (by decide)
      market := g.apart b (by decide) (by decide)
      portfolio := g.apart b (by decide) (by decide)
      escrow := g.apart b (by decide) (by decide)
      record := g.apart b (by decide) (by decide) }⟩ p
  | collectLocked op g => exact .collecting ⟨op, g.all, g.size⟩ h (g.placed b)
  | assertPortfolio op g => exact .asserting ⟨op, g.all, g.size⟩ h (g.placed b)
  | executeLpRequest op g =>
    exact executing_ready (count := 21) ⟨op, g.all, g.size⟩ (.inr rfl) h
      (g.placed b (by rw [op]; rfl)) (execute_apart g b) fun q => absurd rfl q
  | executeLpRequestLotless op g l =>
    exact executing_ready (count := 20) ⟨op, g.all, g.size⟩ (.inl rfl) h
      (l.placed g.all (g.placed b (by rw [op]; rfl)) b (by decide))
      (execute_apart_lotless g l b) fun _ => l.copy
  | cancelLpRequest op g =>
    exact .passing (by rw [op, g.size]; simp) (.inl g.all) (by rw [functionOf, op, g.all]; exact h)
      (.cancel h (fun q => absurd rfl q) (g.apart b (by decide) (by decide)))
      (g.placed b (by rw [op]; rfl))
      (g.apart b (by decide) (by decide))
  | cancelLpRequestLotless op g l =>
    exact .passing (by rw [op, g.size]; simp) (.inr ⟨op, g.all⟩) (by rw [functionOf, op, g.all]; exact h)
      (.cancel h (fun _ => l.copy) (g.apart b (by decide) (by decide)))
      (l.placed g.all (g.placed b (by rw [op]; rfl)) b (by decide)) (g.apart b (by decide) (by decide))
  | @collectRequest s arr op g =>
    refine .passing (by rw [op, g.size]; simp) (.inl g.all) (by rw [functionOf, op]; exact h)
      (.collect h) (g.placed b (by rw [op]; rfl)) fun j m => ?_
    have q : KeyApart s arr 1 [3, 4, 5, 6] := g.apart b (by decide) (by decide)
    refine q j ?_
    rcases LpPassing.sent_from m with ⟨-, rfl | rfl⟩ | ⟨-, rfl | rfl⟩ <;> decide

end PerpUpG0004.Loader.Wrapper
