-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import PerpUpG0004.PriceStep

/-!
# Only the price account changes, and only its fields

An accepted call changes the data of the first account and nothing else (`changes_one_account`). A look keeps every
byte that `Init` alone writes (`look_keeps`), and so does `RefreshPyth` (`pyth_keeps`).
-/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open LeanSVM.Verify.TypedRecord (Miss read8_miss bits8)

namespace PerpUpG0004.PriceFields
open PerpUpG0004.Price PerpUpG0004.PriceRuns PerpUpG0004.PriceStep

/-- The words of `RefreshPyth`. -/
def pythWords (r : PythStep) : Contract.Words :=
  ((refreshPythHandler 0).fields 0 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ 0 r).words

/-- The words that one of the six instructions writes. -/
inductive Written : UInt8 → Contract.Words → Prop
  | init (slot time : UInt64) (b : Bound) : Written 0 (initWrites slot time b).words
  | initHop (slot time : UInt64) (b : Bound) : Written 1 (initWrites slot time b).words
  | refresh (r : Price.Step) : Written 2 (stepWrites r).words
  | refreshHop (r : Price.Step) : Written 3 (stepWrites r).words
  | initPyth (b : PythBound) : Written 4 (initPythHandler.fields 0 b 0 b).words
  | refreshPyth (r : PythStep) : Written 5 (pythWords r)

/-- The call changed the data of its first account by `words`, and nothing else: not its owner, its lamports or its
length, and no other account. It called no program. The account is the program's, has 304 bytes and holds lamports. -/
structure ChangesOne {op : UInt8} {n : Nat} (d : Attempt entry op (n + 1)) (words : Contract.Words) : Prop where
  count : d.metas.length = n + 1
  others : d.OnlyChanges [d.key 0]
  silent : d.calls = []
  live : (d.c.acctOrEmpty (d.key 0)).lamports ≠ 0
  owner : (d.c.acctOrEmpty (d.key 0)).owner = d.pid
  size : (d.c.acctOrEmpty (d.key 0)).data.size = 304
  itself : d.committed.acctOrEmpty (d.key 0) = { d.c.acctOrEmpty (d.key 0) with
    data := applyWordsBytes (d.c.acctOrEmpty (d.key 0)).data words }
  after : d.after.acctOrEmpty (d.key 0) = d.committed.acctOrEmpty (d.key 0)

theorem changes {op : UInt8} {n : Nat} {len : UInt64} {α β : Type} {d : Attempt entry op (n + 1)}
    {H : Handler 1 (Fin (n + 1)) len α β} {v : α} {new : β} (a : Accepted d H v new) :
    ChangesOne d (H.fields 0 v d.c.slot new).words :=
  ⟨a.count, a.only, a.silent, a.live, a.owner, a.size, a.data, a.after⟩

/-- The number of accounts of an instruction, without the price account. -/
def others : UInt8 → Nat
  | 0 => 5 | 1 => 9 | 2 => 4 | 3 => 8 | _ => 1

theorem op_cases {op : UInt8} (known : op ≤ 5) : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 := by
  have le := UInt8.le_iff_toNat_le.mp known
  have five : (5 : UInt8).toNat = 5 := rfl
  have same (k : Nat) (h : op.toNat = k) : op = UInt8.ofNat k := by rw [← h, UInt8.ofNat_toNat]
  have : op.toNat = 0 ∨ op.toNat = 1 ∨ op.toNat = 2 ∨ op.toNat = 3 ∨ op.toNat = 4 ∨ op.toNat = 5 := by omega
  rcases this with h | h | h | h | h | h
  · exact .inl (same _ h)
  · exact .inr (.inl (same _ h))
  · exact .inr (.inr (.inl (same _ h)))
  · exact .inr (.inr (.inr (.inl (same _ h))))
  · exact .inr (.inr (.inr (.inr (.inl (same _ h)))))
  · exact .inr (.inr (.inr (.inr (.inr (same _ h)))))

/-- Every accepted call, of whatever instruction, changes the data of its first account by the words of that
instruction, and nothing else. -/
theorem changes_one_account {op : UInt8} (known : op ≤ 5) (d : Attempt entry op (others op + 1)) (ok : d.ok) :
    ∃ words, Written op words ∧ ChangesOne d words := by
  rcases op_cases known with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨_, b, a⟩ := init_accepted d ok
    exact ⟨_, .init _ _ b, changes a⟩
  · obtain ⟨_, b, a⟩ := initHop_accepted d ok
    exact ⟨_, .initHop _ _ b, changes a⟩
  · obtain ⟨_, r, a⟩ := refresh_accepted d ok
    exact ⟨_, .refresh r, changes a⟩
  · obtain ⟨_, r, a⟩ := refreshHop_accepted d ok
    exact ⟨_, .refreshHop r, changes a⟩
  · obtain ⟨_, b, a⟩ := initPyth_accepted d ok
    exact ⟨_, .initPyth b, changes a⟩
  · obtain ⟨_, r, a⟩ := refreshPyth_accepted d ok
    exact ⟨_, .refreshPyth r, changes a⟩

/-- An instruction with another first byte, without data, or with another number of accounts is refused. -/
theorem known_of_step {dep : Deployment} (is : dep.entrypoint = entry) {c c' : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {calls : List CpiCall}
    (step : EntryStep dep c (.ours ms sg ix calls) c') :
    0 < ix.size ∧ byteArrayRead ix 0 ≤ 5 ∧ ms.length = others (byteArrayRead ix 0) + 1 := by
  obtain ⟨bounds, some_, run, row, ran⟩ := step.row (is.trans table) unique
  refine ⟨some_, ?_⟩
  simp only [rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at row
  rcases row with ⟨op, rfl⟩ | ⟨op, rfl⟩ | ⟨op, rfl⟩ | ⟨op, rfl⟩ | ⟨op, rfl⟩ | ⟨op, rfl⟩
  all_goals
    rw [op]
    exact ⟨by decide, (RanCalling.exactly bounds ran (by decide)).1⟩

/-! ### The bytes that stay -/

/-- The places that `Init` alone writes, or nobody: discriminator, kind, flags and decimals, level, base mint, exponent,
timing and counts, sources, the unused words, unit and layout version. -/
def Fixed (j : Nat) : Prop :=
  j < 11 ∨ (40 ≤ j ∧ j < 73) ∨ (89 ≤ j ∧ j < 93) ∨ (109 ≤ j ∧ j < 125) ∨ (133 ≤ j ∧ j < 200) ∨
    (216 ≤ j ∧ j < 224) ∨ (232 ≤ j ∧ j < 240) ∨ (288 ≤ j ∧ j < 296) ∨ 304 ≤ j

/-- The same length, and the same bytes in the fixed places. -/
def SameFixed (old new : ByteArray) : Prop :=
  new.size = old.size ∧ ∀ j, Fixed j → byteArrayRead new j = byteArrayRead old j

/-- The three lowest bytes of a word that is put together as the state is. -/
theorem low_bytes (s seeded run : UInt64) (k : Nat) (h : k < 3) :
    (((s &&& (0xFF : UInt64)) ||| (((s >>> 8) &&& 0xFF) <<< 8) ||| (((s >>> 16) &&& 0xFF) <<< 16) ||| (seeded <<< 24) |||
      (run <<< 32)) >>> UInt64.ofNat (8 * k)).toUInt8 = (s >>> UInt64.ofNat (8 * k)).toUInt8 := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  all_goals
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp

theorem low_half (x : BitVec 64) : x % 4294967296#64 = (x.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have small : (4294967296#64).toNat = 4294967296 := rfl
  rw [BitVec.toNat_umod, BitVec.toNat_setWidth, BitVec.toNat_setWidth, small]
  omega

/-- A byte of a word in the data. -/
theorem byte_of_word (a : ByteArray) (o k : Nat) (h : k < 8) :
    (byteArrayReadU64 a o >>> UInt64.ofNat (8 * k)).toUInt8 = byteArrayRead a (o + k) := by
  apply UInt8.toBitVec_inj.mp
  rw [bits8 _ _ (by omega)]
  unfold byteArrayReadU64 byteArrayReadU32
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [low_half]

/-- The words `fs` stand at `places`, and none of them covers byte `j`. -/
theorem miss_of_places {fs : Contract.Words} (places : List UInt64) (is : fs.map Prod.fst = places) {j : Nat}
    (apart : ∀ o ∈ places, o.toNat + 8 ≤ j ∨ j + 1 ≤ o.toNat) : Miss fs j 1 :=
  fun w member => apart w.1 (is ▸ List.mem_map_of_mem member)

/-- A look keeps the fixed places. -/
theorem look_keeps {data : ByteArray} {x : Looked} {slot time : UInt64} {r : Price.Step} {most low high : UInt64}
    (size : data.size = 304) (looks : Looks (stateOf data) x slot time r most low high) :
    SameFixed data (applyWordsBytes data (stepWrites r).words) := by
  refine ⟨DslLifecycle.applyWordsBytes_size _ _, fun j fixed => ?_⟩
  have split_ : (stepWrites r).words = (8, r.state) :: ((stepWrites r).words.drop 1) := rfl
  have later : Miss ((stepWrites r).words.drop 1) j 1 := by
    refine miss_of_places [16, 24, 32, 73, 81, 93, 101, 125, 200, 208, 240, 248, 256, 264, 272, 280, 296, 224] rfl ?_
    unfold Fixed at fixed
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, UInt64.reduceToNat]
    omega
  rw [split_, TypedRecord.applyWordsBytes_cons, read8_miss _ _ _ later]
  by_cases state : 8 ≤ j ∧ j < 11
  · obtain ⟨k, rfl⟩ : ∃ k, j = 8 + k := ⟨j - 8, by omega⟩
    rw [TypedRecord.read8_in _ _ _ _ (by simp only [UInt64.reduceToNat]; omega), looks.state]
    simp only [UInt64.reduceToNat, Nat.add_sub_cancel_left]
    rw [low_bytes _ _ _ _ (by omega), show (stateOf data).state = byteArrayReadU64 data 8 from rfl,
      byte_of_word _ _ _ (by omega)]
  · refine TypedRecord.read8_out _ _ _ _ ?_
    unfold Fixed at fixed
    simp only [UInt64.reduceToNat]
    omega

/-- `RefreshPyth` keeps the fixed places, and more: it writes seven words. -/
theorem pyth_keeps {data : ByteArray} (r : PythStep) : SameFixed data (applyWordsBytes data (pythWords r)) := by
  refine ⟨DslLifecycle.applyWordsBytes_size _ _, fun j fixed => read8_miss _ _ _ ?_⟩
  refine miss_of_places [73, 81, 93, 125, 200, 208, 296] rfl ?_
  unfold Fixed at fixed
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, UInt64.reduceToNat]
  omega

end PerpUpG0004.PriceFields
