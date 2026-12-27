/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What the runtime model's loader puts into the memory for one instruction, in the terms in which the statements about the
  programs ask for it. `Instr` is the instruction with the accounts as the chain stores them. `Keeps` says of a state that the
  input is still as the loader left it, and `Handed` that a list of the instruction's accounts lies on the stack. The premises
  of the statements about functions (`Input`, `Spaced`, `Recorded`, the places of the data and of the program's id) follow from
  `Handed`, for every program. LoaderEntry.lean has the steps by which an entry point gets there.
-/
import LeanSVM.Verify.QueryTrailingDecode
import LeanSVM.Verify.MemBytesCore
import PerpUpG0004.CallFrame

set_option autoImplicit false

namespace PerpUpG0004.Loader

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.CallFrame

/-! ### The instruction -/

/-- One instruction as the runtime model gets it: the stored accounts, the list of accounts that the instruction names, the
    signers, the instruction data, the program's id, and how called programs answer. -/
structure Instr where
  chain : Chain
  metas : List TxAccMeta
  signers : List Pubkey
  data : ByteArray
  program : Pubkey
  answers : VerifyCpiHandler

section
variable (x : Instr)

/-- The state in which the entry point starts. -/
def Instr.state : SvmState := serializeTxWithCpi x.chain x.metas x.signers x.data x.program x.answers

/-- The key that the instruction names at position `i`, and the account that the chain stores under it. -/
def Instr.key (i : Nat) : Pubkey := ((x.metas[i]?).map TxAccMeta.key).getD Pubkey.zero
def Instr.account (i : Nat) : ChainAcct := x.chain.acctOrEmpty (x.key i)

/-- No earlier position names the key of position `i`. The loader writes the account only there. -/
def Instr.First (i : Nat) : Prop := ∀ j < i, x.key j ≠ x.key i

def Instr.specs : List SerializedAccSpec := txAccSpecs x.chain x.metas x.signers

/-- Where the loader's entry for position `i` begins, where the instruction data lies and where the program's id. -/
def Instr.slot (i : Nat) : UInt64 := accPtr ACC_MEM_LO x.specs i
def Instr.dataAt : UInt64 := afterAccsPtr ACC_MEM_LO x.specs + 8
def Instr.programAt : UInt64 := x.dataAt + UInt64.ofNat x.data.size

/-- **The size of the input.** At most 255 accounts, no account so large that its length and the loader's reserve wrap, and the
    whole input ends below 2^62. `small_of_limits` shows it for inputs within the runtime's limits. -/
structure Instr.Small : Prop where
  few : x.metas.length ≤ 255
  short : ∀ m ∈ x.metas, (x.chain.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64
  ends : ACC_MEM_LO.toNat + 8 + totalAccsBytes x.specs + 8 + x.data.size + 32 < 2 ^ 62

end

variable {x : Instr}

theorem specs_length : x.specs.length = x.metas.length := txAccSpecs_length ..

theorem Instr.Small.bounds (b : x.Small) : AgaveTxBounds x.chain x.metas x.signers x.data :=
  ⟨b.few, b.short, Nat.lt_trans b.ends (by decide)⟩

theorem key_eq {i : Nat} (h : i < x.metas.length) : x.key i = (x.metas[i]'h).key := by
  simp [Instr.key, List.getElem?_eq_getElem h]

/-! ### Entries that repeat an account -/

theorem dup_before (c : Chain) (all : List TxAccMeta) (signers : List Pubkey) : ∀ (ms : List TxAccMeta) (seen : List Pubkey)
    (k : Nat) (h : k < (txAccSpecsAux c all signers seen ms).length), ((txAccSpecsAux c all signers seen ms)[k]'h).isDup = true →
    ∃ j < seen.length + k, ((txAccSpecsAux c all signers seen ms)[k]'h).dupIdx = UInt8.ofNat j
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | m :: rest, seen, 0, _, d => by
    simp only [txAccSpecsAux, List.getElem_cons_zero] at d ⊢
    cases f : findKeyIdx m.key seen.reverse with
    | none => rw [f] at d; cases d
    | some j => exact ⟨j, by simpa using findKeyIdx_lt f, rfl⟩
  | m :: rest, seen, k + 1, h, d => by
    simp only [txAccSpecsAux, List.getElem_cons_succ] at d ⊢
    obtain ⟨j, l, e⟩ := dup_before c all signers rest (m.key :: seen) k _ d
    exact ⟨j, by simp only [List.length_cons] at l; omega, e⟩

theorem first_iff {i : Nat} (h : i < x.metas.length) (h' : i < x.specs.length) : (x.specs[i]'h').isDup = false ↔ x.First i := by
  have e := Query.isDup_eq (c := x.chain) (sg := x.signers) ⟨i, h⟩ h'
  show ((txAccSpecs x.chain x.metas x.signers)[i]'h').isDup = false ↔ _
  rw [e]
  simp only [Query.trailingEntry, decide_eq_false_iff_not, List.mem_map, not_exists, not_and, Instr.First]
  constructor
  · intro n j l q
    refine n (x.metas[j]'(Nat.lt_trans l h)) (List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩) ?_
    rw [key_eq h, key_eq (Nat.lt_trans l h)] at q
    exact q
  · intro n m mem q
    obtain ⟨j, l, rfl⟩ := List.mem_take_iff_getElem.mp mem
    refine n j (by omega) ?_
    rw [key_eq h, key_eq (by omega)]
    exact q

/-! ### The size of real inputs -/

/-- An entry of an account with at most 10 MiB of data takes less than 2^24 bytes. -/
theorem stride_small (each : ∀ m ∈ x.metas, (x.chain.acctOrEmpty m.key).data.size ≤ 10485760) {i : Nat} (h : i < x.specs.length) :
    (x.specs[i]'h).stride.toNat ≤ 2 ^ 24 := by
  have h' : i < x.metas.length := by rw [← specs_length]; exact h
  cases d : (x.specs[i]'h).isDup with
  | true => simp [SerializedAccSpec.stride, d]
  | false =>
    have q := each _ (List.getElem_mem h')
    have ln : (x.specs[i]'h).dataLen = UInt64.ofNat (x.chain.acctOrEmpty (x.metas[i]'h').key).data.size :=
      (txAccSpecs_nonDup_fields x.chain x.metas x.signers h' d).2.2.2.2.2.2
    have sz : (x.specs[i]'h).dataLen.toNat ≤ 10485760 := by rw [ln, UInt64.toNat_ofNat']; exact Nat.le_trans (Nat.mod_le _ _) q
    have c : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    simp only [SerializedAccSpec.stride, d, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_and]
    refine Nat.le_trans Nat.and_le_left ?_
    rw [plus (by omega)]; omega

/-- **Every input within the runtime's limits is `Small`:** at most 255 accounts of at most 10 MiB and at most 10 KiB of data. -/
theorem small_of_limits (few : x.metas.length ≤ 255) (each : ∀ m ∈ x.metas, (x.chain.acctOrEmpty m.key).data.size ≤ 10485760)
    (data : x.data.size ≤ 10240) : x.Small := by
  have grow (i : Nat) (l : i ≤ x.specs.length) : accOffsetNat x.specs i ≤ i * 2 ^ 24 := by
    induction i with
    | zero => cases x.specs <;> exact Nat.le_refl _
    | succ i ih =>
      have := ih (Nat.le_of_succ_le l)
      have := stride_small each (i := i) l
      rw [accOffsetNat_succ l]; omega
  have all := grow x.specs.length (Nat.le_refl _)
  have n := specs_length (x := x)
  have c : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  refine ⟨few, fun m l => by have := each m l; omega, ?_⟩
  rw [totalAccsBytes]; omega

/-! ### The input as the loader left it -/

/-- Where the stack begins; it grows down from here and ends below the input. -/
def TOP : Nat := 0x300000000

/-- Nothing but the stack in use has changed since the entry point started: every byte below the stack pointer and every byte
    from `TOP` on is the loader's, and so is all of the state that is not memory, but for the stack pointer. -/
structure Keeps (x : Instr) (s : SvmState) : Prop where
  rest : s = { x.state with mem := s.mem, stackSp := s.stackSp }
  mem : ∀ a : UInt64, a.toNat < s.stackSp.toNat ∨ TOP ≤ a.toNat → s.mem a = x.state.mem a

/-- So the input is as the loader left it. -/
theorem Keeps.above {x : Instr} {s : SvmState} (k : Keeps x s) (a : UInt64) (h : ACC_MEM_LO.toNat ≤ a.toNat) :
    s.mem a = x.state.mem a := k.mem a (.inr (Nat.le_trans (by decide) h))

theorem keeps_start : Keeps x x.state := ⟨rfl, fun _ _ => rfl⟩

theorem valid_start (b : x.Small) : ValidSerializedInput x.state ACC_MEM_LO x.specs (UInt64.ofNat x.data.size) :=
  serializeTxWithCpi_valid_input_of_bounds _ _ _ _ _ _ b.bounds

theorem data_size (b : x.Small) : (UInt64.ofNat x.data.size).toNat = x.data.size := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := b.ends; omega)]

theorem slot_toNat (b : x.Small) {i : Nat} (h : i ≤ x.metas.length) :
    (x.slot i).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat x.specs i :=
  (valid_start b).accPtr_toNat (by rw [specs_length]; exact h)

theorem dataAt_toNat (b : x.Small) : x.dataAt.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes x.specs + 8 := by
  have e : (afterAccsPtr ACC_MEM_LO x.specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes x.specs :=
    (valid_start b).accPtr_toNat (Nat.le_refl _)
  have := b.ends
  rw [Instr.dataAt, plus (by rw [e]; show _ + 8 < _; omega), e]; rfl

theorem programAt_toNat (b : x.Small) : x.programAt.toNat = x.dataAt.toNat + x.data.size := by
  have := b.ends
  rw [Instr.programAt, plus (by rw [data_size b, dataAt_toNat b]; omega), data_size b]

/-- An entry takes at least eight bytes, and one that holds an account has room for its header, its data and 10240 bytes. -/
theorem slot_ends (b : x.Small) {i : Nat} (h : i < x.metas.length) : (x.slot i).toNat + 8 ≤ (x.slot (i + 1)).toNat ∧
    (x.First i → (x.slot i).toNat + 88 + (x.account i).data.size + 10240 + 8 ≤ (x.slot (i + 1)).toNat) := by
  have h' : i < x.specs.length := by rw [specs_length]; exact h
  rw [slot_toNat b (Nat.le_of_lt h), slot_toNat b h, accOffsetNat_succ h']
  have v := (valid_start b).slotsValid i h'
  cases d : (x.specs[i]'h').isDup with
  | true =>
    have st : (x.specs[i]'h').stride.toNat = 8 := by simp [SerializedAccSpec.stride, d]
    exact ⟨by omega, fun f => absurd ((first_iff h h').mpr f) (by simp [d])⟩
  | false =>
    unfold ValidAccSlot at v
    simp only [d, Bool.false_eq_true, ↓reduceIte] at v
    have w := (accStride_bounds _ v.2.2.2.2.2.2.2.2).1
    have st : (x.specs[i]'h').stride = ((x.specs[i]'h').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      simp [SerializedAccSpec.stride, d]
    have ln : (x.specs[i]'h').dataLen = UInt64.ofNat (x.account i).data.size := by
      have q := (txAccSpecs_nonDup_fields x.chain x.metas x.signers h d).2.2.2.2.2.2
      rw [Instr.account, key_eq h]; exact q
    have sz : (x.specs[i]'h').dataLen.toNat = (x.account i).data.size := by
      have q := b.short _ (List.getElem_mem h)
      rw [ln, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by rw [Instr.account, key_eq h]; omega)]
    have k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    rw [← st, sz, k] at w
    exact ⟨by omega, fun _ => by omega⟩

theorem slot_mono (b : x.Small) {i j : Nat} (l : i ≤ j) (h : j ≤ x.metas.length) : (x.slot i).toNat ≤ (x.slot j).toNat := by
  rw [slot_toNat b (Nat.le_trans l h), slot_toNat b h]
  have := accOffsetNat_mono (accs := x.specs) l (by rw [specs_length]; exact h)
  omega

theorem slots_end (b : x.Small) : (x.slot x.metas.length).toNat + 8 = x.dataAt.toNat := by
  rw [dataAt_toNat b, slot_toNat b (Nat.le_refl _), totalAccsBytes, specs_length]

section
variable {s : SvmState}

theorem Keeps.r8 (k : Keeps x s) {p : UInt64} (h : ACC_MEM_LO.toNat ≤ p.toNat) : s.readU8 p = x.state.readU8 p := k.above p h
theorem Keeps.r64 (k : Keeps x s) {p : UInt64} (h : ACC_MEM_LO.toNat ≤ p.toNat) (l : p.toNat + 8 ≤ 2 ^ 64) :
    s.readU64 p = x.state.readU64 p := read64_same l fun a h1 _ => k.above a (by omega)
theorem Keeps.rkey (k : Keeps x s) {p : UInt64} (h : ACC_MEM_LO.toNat ≤ p.toNat) (l : p.toNat + 32 ≤ 2 ^ 64) :
    readPubkey s p = readPubkey x.state p := key_same l fun a h1 _ => k.above a (by omega)

/-- **The input is still a valid one.** Upstream's statements about a loaded input hold in every state that `Keeps` it. -/
theorem Keeps.valid (k : Keeps x s) (b : x.Small) : ValidSerializedInput s ACC_MEM_LO x.specs (UInt64.ofNat x.data.size) := by
  have v := valid_start b
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have fin := b.ends
  refine ⟨v.aboveAccLo, v.noWrap, v.lenLt64, ?_, fun i h => ?_, ?_⟩
  · rw [k.r64 (Nat.le_refl _) (by decide)]; exact v.numAccsEq
  · have h' : i < x.metas.length := by rw [← specs_length]; exact h
    have p := v.slotsValid i h
    have e := slot_toNat b (Nat.le_of_lt h')
    have far : (x.slot (i + 1)).toNat ≤ (x.slot x.metas.length).toNat := slot_mono b h' (Nat.le_refl _)
    have tail := slots_end b
    have da := dataAt_toNat b
    have ends := slot_ends b h'
    unfold Instr.slot at e far tail ends
    unfold ValidAccSlot at p ⊢
    cases d : (x.specs[i]'h).isDup with
    | true =>
      simp only [d, ↓reduceIte] at p ⊢
      rw [k.r8 (by omega)]; exact p
    | false =>
      simp only [d, Bool.false_eq_true, ↓reduceIte] at p ⊢
      have big := ends.2 ((first_iff h' h).mp d)
      have at_ (o : UInt64) (l : o.toNat ≤ 88) :
          (accPtr ACC_MEM_LO x.specs i + o).toNat = (accPtr ACC_MEM_LO x.specs i).toNat + o.toNat :=
        plus (by omega)
      have a1 := at_ ABI.accIsSignerOffset (by decide)
      have a2 := at_ ABI.accIsWritableOffset (by decide)
      have a3 := at_ ABI.accIsExecutableOffset (by decide)
      have a4 := at_ ABI.accKeyOffset (by decide)
      have a5 := at_ ABI.accOwnerOffset (by decide)
      have a6 := at_ ABI.accLamportsOffset (by decide)
      have a7 := at_ ABI.accDataLenOffset (by decide)
      have c1 : ABI.accIsSignerOffset.toNat = 1 := rfl
      have c2 : ABI.accIsWritableOffset.toNat = 2 := rfl
      have c3 : ABI.accIsExecutableOffset.toNat = 3 := rfl
      have c4 : ABI.accKeyOffset.toNat = 8 := rfl
      have c5 : ABI.accOwnerOffset.toNat = 40 := rfl
      have c6 : ABI.accLamportsOffset.toNat = 72 := rfl
      have c7 : ABI.accDataLenOffset.toNat = 80 := rfl
      unfold AccountView.keyPtr AccountView.ownerPtr at p ⊢
      rw [k.r8 (by omega), k.r8 (by omega), k.r8 (by omega), k.r8 (by omega), k.rkey (by omega) (by omega),
        k.rkey (by omega) (by omega), k.r64 (by omega) (by omega), k.r64 (by omega) (by omega)]
      exact p
  · have e : (afterAccsPtr ACC_MEM_LO x.specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes x.specs :=
      v.accPtr_toNat (Nat.le_refl _)
    rw [k.r64 (by omega) (by omega)]; exact v.ixLenEq

/-- The walk over the entries goes on by one. -/
theorem Keeps.next (k : Keeps x s) (b : x.Small) {i : Nat} (h : i < x.metas.length) :
    AccountView.nextCursor (x.slot i) s = .ok (x.slot (i + 1)) s := (k.valid b).nextCursor_at (by rw [specs_length]; exact h)

/-- The first byte of an entry is 255 where an account is written, and otherwise the earlier position that names the same key
    for the first time. -/
theorem Keeps.mark (k : Keeps x s) (b : x.Small) {i : Nat} (h : i < x.metas.length) :
    (s.readU8 (x.slot i) = ABI.nonDupMarker ∧ x.First i) ∨
      (s.readU8 (x.slot i) ≠ ABI.nonDupMarker ∧ ∃ j < i, s.readU8 (x.slot i) = UInt8.ofNat j ∧ x.First j ∧ x.key j = x.key i) := by
  have h' : i < x.specs.length := by rw [specs_length]; exact h
  have v := (k.valid b).slotsValid i h'
  unfold ValidAccSlot at v
  cases d : (x.specs[i]'h').isDup with
  | false =>
    simp only [d, Bool.false_eq_true, ↓reduceIte] at v
    exact .inl ⟨v.1, (first_iff h h').mp d⟩
  | true =>
    simp only [d, ↓reduceIte] at v
    obtain ⟨j, l, e⟩ := dup_before x.chain x.metas x.signers x.metas [] i h' d
    simp only [List.length_nil, Nat.zero_add] at l
    obtain ⟨-, q, f⟩ := txAccSpecs_dup_key_eq x.chain x.metas x.signers b.few h (Nat.lt_trans l h) d e
    refine .inr ⟨by rw [Instr.slot, v.1]; exact v.2, j, l, v.1.trans e, (first_iff (Nat.lt_trans l h) (Nat.lt_trans l h')).mp f, ?_⟩
    rw [key_eq h, key_eq (Nat.lt_trans l h)]; exact q.symm

/-! ### An account in the memory -/

/-- The account at `a` in the state `s` is the one that the chain stores under the key of position `i`. -/
structure Shows (x : Instr) (s : SvmState) (a : UInt64) (i : Nat) : Prop where
  key : readPubkey s (a + 8) = x.key i
  owner : readPubkey s (a + 40) = (x.account i).owner
  lamports : s.readU64 (a + 72) = (x.account i).lamports
  size : (s.readU64 (a + 80)).toNat = (x.account i).data.size
  signer : s.readU8 (a + 1) ≠ 0 ↔ x.key i ∈ x.signers
  writable : s.readU8 (a + 2) ≠ 0 ↔ metaIsWritable x.metas (x.key i) = true
  bytes : ∀ o < (x.account i).data.size, s.mem (a + 88 + UInt64.ofNat o) = byteArrayRead (x.account i).data o
  recorded : s.callerSlotOrigDataLens a = some (s.readU64 (a + 80))

theorem Shows.of_key {a : UInt64} {i j : Nat} (h : Shows x s a j) (e : x.key j = x.key i) : Shows x s a i := by
  have q : x.account j = x.account i := by rw [Instr.account, Instr.account, e]
  exact ⟨h.key.trans e, by rw [← q]; exact h.owner, by rw [← q]; exact h.lamports, by rw [← q]; exact h.size,
    by rw [← e]; exact h.signer,
    by rw [← e]; exact h.writable, by rw [← q]; exact h.bytes, h.recorded⟩

theorem Keeps.shows (k : Keeps x s) (b : x.Small) {i : Nat} (h : i < x.metas.length) (f : x.First i) : Shows x s (x.slot i) i := by
  have h' : i < x.specs.length := by rw [specs_length]; exact h
  have d := (first_iff h h').mpr f
  have info := serializeTx_slot_info x.chain x.metas x.signers x.data x.program b.bounds h d
  have same (a : UInt64) : readPubkey (serializeTx x.chain x.metas x.signers x.data x.program) a = readPubkey x.state a := rfl
  have same64 (a : UInt64) : (serializeTx x.chain x.metas x.signers x.data x.program).readU64 a = x.state.readU64 a := rfl
  have same8 (a : UInt64) : (serializeTx x.chain x.metas x.signers x.data x.program).mem a = x.state.mem a := rfl
  simp only [← key_eq h, same, same64, same8, AccountView.keyPtr, AccountView.ownerPtr, AccountView.dataPtr, ABI.accKeyOffset,
    ABI.accOwnerOffset, ABI.accLamportsOffset, ABI.accDataLenOffset, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
    ABI.accDataOffset]
    at info
  obtain ⟨low, high, -, key, owner, lam, len, sig, wr, bytes⟩ := info
  change ACC_MEM_LO.toNat ≤ (x.slot i).toNat at low
  change (x.slot i).toNat + 88 + (x.account i).data.size + 10240 < 2 ^ 64 at high
  have at_ (o : UInt64) (l : o.toNat ≤ 88) : (x.slot i + o).toNat = (x.slot i).toNat + o.toNat := plus (by omega)
  have a1 := at_ 1 (by decide); have a2 := at_ 2 (by decide); have a8 := at_ 8 (by decide); have a40 := at_ 40 (by decide)
  have a72 := at_ 72 (by decide); have a80 := at_ 80 (by decide); have a88 := at_ 88 (by decide)
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have c40 : (40 : UInt64).toNat = 40 := rfl
  have c72 : (72 : UInt64).toNat = 72 := rfl
  have c80 : (80 : UInt64).toNat = 80 := rfl
  have c88 : (88 : UInt64).toNat = 88 := rfl
  have v := k.valid b
  have orig := v.origDataLensOfSpecs_accPtr h' d
  have sv := v.slotsValid i h'
  unfold ValidAccSlot at sv
  simp only [d, Bool.false_eq_true, ↓reduceIte] at sv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun o l => ?_, ?_⟩
  · rw [k.rkey (by omega) (by omega)]; exact key
  · rw [k.rkey (by omega) (by omega)]; exact owner
  · rw [k.r64 (by omega) (by omega)]; exact lam
  · rw [k.r64 (by omega) (by omega)]
    refine (congrArg UInt64.toNat len).trans ?_
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (show (x.account i).data.size < 2 ^ 64 by omega)
  · rw [k.r8 (by omega)]; exact sig
  · rw [k.r8 (by omega)]; exact wr
  · have t : (x.slot i + 88 + UInt64.ofNat o).toNat = (x.slot i).toNat + 88 + o := by
      have q : (UInt64.ofNat o).toNat = o := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [plus (by omega), a88, q]; rfl
    rw [k.above _ (by omega)]; exact bytes o l
  · have e : s.callerSlotOrigDataLens = origDataLensOfSpecs ACC_MEM_LO x.specs := by rw [k.rest]; rfl
    rw [e]
    exact orig.trans (congrArg some sv.2.2.2.2.2.2.2.1.symm)

/-- Words, keys and bytes of the data, as the chain stores them. -/
theorem Shows.word {a : UInt64} {i : Nat} (h : Shows x s a i) {o : UInt64} (l : o.toNat + 8 ≤ (x.account i).data.size) :
    s.readU64 (a + 88 + o) = byteArrayReadU64 (x.account i).data o.toNat := MemBytes.readU64_byteArray_at_of_mem l h.bytes
theorem Shows.name {a : UInt64} {i : Nat} (h : Shows x s a i) {o : UInt64} (l : o.toNat + 32 ≤ (x.account i).data.size) :
    readPubkey s (a + 88 + o) = byteArrayReadPubkey (x.account i).data o.toNat := MemBytes.readPubkey_byteArray_at_of_mem l h.bytes
theorem Shows.byte {a : UInt64} {i : Nat} (h : Shows x s a i) {o : UInt64} (l : o.toNat < (x.account i).data.size) :
    s.readU8 (a + 88 + o) = byteArrayRead (x.account i).data o.toNat := by
  have := h.bytes o.toNat l
  rwa [UInt64.ofNat_toNat] at this

/-! ### The instruction data and the program's id -/

theorem Keeps.data_byte (k : Keeps x s) (b : x.Small) {o : Nat} (l : o < x.data.size) :
    s.mem (x.dataAt + UInt64.ofNat o) = byteArrayRead x.data o := by
  have q : (UInt64.ofNat o).toNat = o := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := b.ends; omega)]
  have e := dataAt_toNat b
  have fin := b.ends
  rw [k.above _ (by rw [plus (by omega)]; omega)]
  exact serializeTx_ix_byte x.chain x.metas x.signers x.data x.program b.bounds.2.2 l

theorem Keeps.data_half (k : Keeps x s) (b : x.Small) {o : UInt64} (l : o.toNat + 2 ≤ x.data.size) :
    s.readU16 (x.dataAt + o) = byteArrayReadU16 x.data o.toNat := MemBytes.readU16_byteArray_at_of_mem l fun _ h => k.data_byte b h
theorem Keeps.data_quad (k : Keeps x s) (b : x.Small) {o : UInt64} (l : o.toNat + 4 ≤ x.data.size) :
    s.readU32 (x.dataAt + o) = byteArrayReadU32 x.data o.toNat := MemBytes.readU32_byteArray_at_of_mem l fun _ h => k.data_byte b h
theorem Keeps.data_word (k : Keeps x s) (b : x.Small) {o : UInt64} (l : o.toNat + 8 ≤ x.data.size) :
    s.readU64 (x.dataAt + o) = byteArrayReadU64 x.data o.toNat := MemBytes.readU64_byteArray_at_of_mem l fun _ h => k.data_byte b h
theorem Keeps.data_key (k : Keeps x s) (b : x.Small) {o : UInt64} (l : o.toNat + 32 ≤ x.data.size) :
    readPubkey s (x.dataAt + o) = byteArrayReadPubkey x.data o.toNat :=
  MemBytes.readPubkey_byteArray_at_of_mem l fun _ h => k.data_byte b h

/-- Eight bytes that spell a number, the lowest first, read as that number. -/
theorem spelled64 {t : SvmState} {p v : UInt64} (h : ∀ i < 8, t.mem (p + UInt64.ofNat i) = u64Byte v i) : t.readU64 p = v := by
  have h0 : t.mem p = u64Byte v 0 := by simpa using h 0 (by decide)
  have h1 : t.mem (p + 1) = u64Byte v 1 := h 1 (by decide)
  have h2 : t.mem (p + 2) = u64Byte v 2 := h 2 (by decide)
  have h3 : t.mem (p + 3) = u64Byte v 3 := h 3 (by decide)
  have h4 : t.mem (p + 4) = u64Byte v 4 := h 4 (by decide)
  have h5 : t.mem (p + 4 + 1) = u64Byte v 5 := by rw [UInt64.add_assoc]; exact h 5 (by decide)
  have h6 : t.mem (p + 4 + 2) = u64Byte v 6 := by rw [UInt64.add_assoc]; exact h 6 (by decide)
  have h7 : t.mem (p + 4 + 3) = u64Byte v 7 := by rw [UInt64.add_assoc]; exact h 7 (by decide)
  simp only [SvmState.readU64, SvmState.readU32, h0, h1, h2, h3, h4, h5, h6, h7, u64Byte]
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i l
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  iterate 64 rcases i with _ | i; · simp
  omega

/-- Thirty-two bytes that spell a key read as that key. -/
theorem spelled {t : SvmState} {p : UInt64} {key : Pubkey} (h : ∀ i < 32, t.mem (p + UInt64.ofNat i) = pubkeyByte key i) :
    readPubkey t p = key := by
  have w (k : Nat) (v : UInt64) (l : k + 8 ≤ 32) (e : ∀ i < 8, pubkeyByte key (k + i) = u64Byte v i) :
      t.readU64 (p + UInt64.ofNat k) = v := spelled64 fun i li => by
    rw [UInt64.add_assoc, ← UInt64.ofNat_add, h (k + i) (by omega), e i li]
  have w0 := w 0 key.w0 (by decide) fun i l => by simp [pubkeyByte, l]
  have w1 := w 8 key.w1 (by decide) fun i l => by simp [pubkeyByte, show ¬ 8 + i < 8 by omega, show 8 + i < 16 by omega]
  have w2 := w 16 key.w2 (by decide) fun i l => by
    simp [pubkeyByte, show ¬ 16 + i < 8 by omega, show ¬ 16 + i < 16 by omega, show 16 + i < 24 by omega]
  have w3 := w 24 key.w3 (by decide) fun i l => by
    simp [pubkeyByte, show ¬ 24 + i < 8 by omega, show ¬ 24 + i < 16 by omega, show ¬ 24 + i < 24 by omega]
  rw [show p + UInt64.ofNat 0 = p by simp] at w0
  unfold readPubkey
  rw [w0]
  exact congr (congr (congrArg _ w1) w2) w3

theorem Keeps.program_key (k : Keeps x s) (b : x.Small) : readPubkey s x.programAt = x.program := by
  refine spelled fun i l => ?_
  have q : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have e := dataAt_toNat b
  have e' := programAt_toNat b
  have fin := b.ends
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have t : (x.programAt + UInt64.ofNat i).toNat = ACC_MEM_LO.toNat + (8 + totalAccsBytes x.specs + 8 + x.data.size + i) := by
    rw [plus (by omega)]; omega
  rw [k.above _ (by omega)]
  show serializeMem x.chain x.metas x.signers x.data x.program (x.programAt + UInt64.ofNat i) = _
  unfold serializeMem
  dsimp only
  rw [t]
  change (if ACC_MEM_LO.toNat + (8 + totalAccsBytes x.specs + 8 + x.data.size + i) < ACC_MEM_LO.toNat then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  change (if ACC_MEM_LO.toNat + (8 + totalAccsBytes x.specs + 8 + x.data.size + i) - ACC_MEM_LO.toNat < 8 + totalAccsBytes x.specs
    then _ else if _ < 8 + totalAccsBytes x.specs + 8 then _ else if _ < 8 + totalAccsBytes x.specs + 8 + x.data.size then _ else
      if _ < 8 + totalAccsBytes x.specs + 8 + x.data.size + 32 then
        pubkeyByte x.program (ACC_MEM_LO.toNat + (8 + totalAccsBytes x.specs + 8 + x.data.size + i) - ACC_MEM_LO.toNat -
          (8 + totalAccsBytes x.specs + 8 + x.data.size)) else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1; omega

end

/-! ### The list of accounts on the stack -/

theorem start_sp : x.state.stackSp.toNat = TOP := rfl

/-- **What an entry point hands to a function.** `arr` lies on the stack and lists `n` accounts: the word at position `i` is
    the entry in which the loader wrote the account that the instruction names there, the entry `i` itself or an earlier one
    with the same key. Nothing but the stack has changed, and at most `used` bytes of it are in use. -/
structure Handed (x : Instr) (s : SvmState) (arr : UInt64) (n used : Nat) : Prop where
  keeps : Keeps x s
  few : n ≤ x.metas.length
  low : s.stackSp.toNat ≤ arr.toNat
  deep : TOP ≤ s.stackSp.toNat + used
  high : arr.toNat + 8 * n ≤ TOP
  list : ∀ i : UInt64, i.toNat < n → ∃ j ≤ i.toNat, s.readU64 (arr + 8 * i) = x.slot j ∧ x.First j ∧ x.key j = x.key i.toNat

/-- The first `n` positions name `n` different accounts. -/
def Different (x : Instr) (n : Nat) : Prop := ∀ i < n, x.First i

theorem Different.keys {n i j : Nat} (d : Different x n) (li : i < n) (lj : j < n) (ne : i ≠ j) : x.key i ≠ x.key j := by
  rcases Nat.lt_or_gt_of_ne ne with l | l
  · exact d j lj i l
  · exact fun e => d i li j l e.symm

theorem first_same {i j : Nat} (fi : x.First i) (fj : x.First j) (e : x.key i = x.key j) : i = j := by
  rcases Nat.lt_trichotomy i j with l | l | l
  · exact absurd e (fj i l)
  · exact l
  · exact absurd e.symm (fi j l)

/-- Two accounts that the loader wrote lie one behind the other, with room for the data of the first and 10240 bytes. -/
theorem slot_before (b : x.Small) {i j : Nat} (l : i < j) (h : j ≤ x.metas.length) (f : x.First i) :
    (x.slot i).toNat + 88 + (x.account i).data.size + 10240 + 8 ≤ (x.slot j).toNat :=
  Nat.le_trans ((slot_ends b (Nat.lt_of_lt_of_le l h)).2 f) (slot_mono b l h)

theorem slot_low (b : x.Small) {i : Nat} (h : i ≤ x.metas.length) : ACC_MEM_LO.toNat + 8 ≤ (x.slot i).toNat := by
  rw [slot_toNat b h]; omega

theorem slot_eq (b : x.Small) {i j : Nat} (li : i < x.metas.length) (lj : j < x.metas.length) (fi : x.First i) (fj : x.First j) :
    x.slot i = x.slot j ↔ x.key i = x.key j := by
  refine ⟨fun e => ?_, fun e => by rw [first_same fi fj e]⟩
  rcases Nat.lt_trichotomy i j with l | l | l
  · have := slot_before b l (Nat.le_of_lt lj) fi; rw [e] at this; omega
  · rw [l]
  · have := slot_before b l (Nat.le_of_lt li) fj; rw [e] at this; omega

theorem room_of {s : SvmState} {a : UInt64} {d e : Nat} (size : (s.readU64 (a + 80)).toNat = d)
    (q : a.toNat + 88 + d + 10240 + 8 ≤ e) :
    a.toNat + 88 + roomOf s a ≤ e := by
  rw [show roomOf s a = d + 10240 from congrArg (· + 10240) size, ← Nat.add_assoc]
  exact Nat.le_trans (Nat.le_add_right _ 8) q

section
variable {s : SvmState} {arr : UInt64} {n used : Nat}

/-- **The account that the function reads at position `i` is the one that the chain stores under the key named there.** -/
theorem Handed.shows (h : Handed x s arr n used) (b : x.Small) (i : UInt64) (l : i.toNat < n) :
    Shows x s (s.readU64 (arr + 8 * i)) i.toNat := by
  obtain ⟨j, lj, e, f, k⟩ := h.list i l
  rw [e]
  exact (h.keeps.shows b (by have := h.few; omega) f).of_key k

/-- Two positions hold the same address exactly if the instruction names the same key at both. -/
theorem Handed.same_iff (h : Handed x s arr n used) (b : x.Small) (i j : UInt64) (li : i.toNat < n) (lj : j.toNat < n) :
    s.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * j) ↔ x.key i.toNat = x.key j.toNat := by
  obtain ⟨i', li', ei, fi, ki⟩ := h.list i li
  obtain ⟨j', lj', ej, fj, kj⟩ := h.list j lj
  have := h.few
  rw [ei, ej, slot_eq b (by omega) (by omega) fi fj, ki, kj]

/-- Where all positions name different accounts, position `i` holds the loader's entry `i`. -/
theorem Handed.own (h : Handed x s arr n used) (d : Different x n) (i : UInt64) (l : i.toNat < n) :
    s.readU64 (arr + 8 * i) = x.slot i.toNat := by
  obtain ⟨j, -, e, f, k⟩ := h.list i l
  rw [e, first_same f (d _ l) k]

/-- **The accounts lie one behind the other**, each with the room that `roomOf` asks for. -/
theorem Handed.spaced (h : Handed x s arr n used) (b : x.Small) : Spaced (roomOf s) s arr n := by
  intro i j li lj
  have si := (h.shows b i li).size
  have sj := (h.shows b j lj).size
  obtain ⟨i', li', ei, fi, ki⟩ := h.list i li
  obtain ⟨j', lj', ej, fj, kj⟩ := h.list j lj
  have few := h.few
  rw [show x.account i.toNat = x.account i' by rw [Instr.account, Instr.account, ki]] at si
  rw [show x.account j.toNat = x.account j' by rw [Instr.account, Instr.account, kj]] at sj
  rw [ei] at si ⊢
  rw [ej] at sj ⊢
  rcases Nat.lt_trichotomy i' j' with l | l | l
  · have q := slot_before b l (by omega) fi
    exact ⟨.inr (.inl (by omega)), fun _ => room_of si q⟩
  · rw [l]; exact ⟨.inl rfl, fun q => absurd q (Nat.lt_irrefl _)⟩
  · have q := slot_before b l (by omega) fj
    exact ⟨.inr (.inr (by omega)), fun _ => by omega⟩

/-- **The premise `Input`** of the statements about functions. -/
theorem Handed.input (h : Handed x s arr n used) (b : x.Small) : Input s arr n where
  low := h.low
  high := Nat.le_trans h.high (by decide)
  acc i l := by
    obtain ⟨j, lj, e, f, -⟩ := h.list i l
    have few := h.few
    have q := slot_before b (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt lj l) few) (Nat.le_refl _) f
    have := slots_end b
    have := dataAt_toNat b
    have := b.ends
    rw [e]
    exact ⟨Nat.le_trans (Nat.le_add_right _ _) (slot_low b (by omega)), by omega⟩
  apart i j li lj := (h.spaced b i j li lj).1

/-- **The premise `Recorded`:** the state records the length of each account as it stands in its header. -/
theorem Handed.recorded (h : Handed x s arr n used) (b : x.Small) : Recorded s arr n := fun i l => (h.shows b i l).recorded

/-- Every account of the list, with its data and 10240 bytes, ends before the instruction data begins. -/
theorem Handed.before_data (h : Handed x s arr n used) (b : x.Small) (i : UInt64) (l : i.toNat < n) :
    (s.readU64 (arr + 8 * i)).toNat + 88 + roomOf s (s.readU64 (arr + 8 * i)) ≤ x.dataAt.toNat := by
  have si := (h.shows b i l).size
  obtain ⟨j, lj, e, f, k⟩ := h.list i l
  rw [show x.account i.toNat = x.account j by rw [Instr.account, Instr.account, k]] at si
  rw [e] at si ⊢
  have few := h.few
  have q := slot_before b (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt lj l) few) (Nat.le_refl _) f
  exact Nat.le_trans (room_of si q) (by have := slots_end b; omega)

theorem Handed.different_words (h : Handed x s arr n used) (b : x.Small) (d : Different x n) (i j : UInt64) (li : i.toNat < n)
    (lj : j.toNat < n) (ne : i ≠ j) : s.readU64 (arr + 8 * i) ≠ s.readU64 (arr + 8 * j) := fun e =>
  d.keys li lj (fun q => ne (UInt64.toNat_inj.mp q)) ((h.same_iff b i j li lj).mp e)

/-- **The premise `KeyApart`:** where all accounts are different, so are the keys that the function reads. -/
theorem Handed.keys_apart (h : Handed x s arr n used) (b : x.Small) (d : Different x n) (i j : UInt64) (li : i.toNat < n)
    (lj : j.toNat < n) (ne : i ≠ j) : readPubkey s (s.readU64 (arr + 8 * i) + 8) ≠ readPubkey s (s.readU64 (arr + 8 * j) + 8) := by
  rw [(h.shows b i li).key, (h.shows b j lj).key]
  exact d.keys li lj fun q => ne (UInt64.toNat_inj.mp q)
end

/-- The instruction data and the program's id lie above every account and end below 2^62. -/
theorem data_place (b : x.Small) : ACC_MEM_LO.toNat + 16 ≤ x.dataAt.toNat ∧ x.programAt.toNat = x.dataAt.toNat + x.data.size ∧
    x.programAt.toNat + 32 < 2 ^ 62 := by
  have := b.ends
  have e := dataAt_toNat b
  have e' := programAt_toNat b
  exact ⟨by omega, e', by omega⟩

end PerpUpG0004.Loader
