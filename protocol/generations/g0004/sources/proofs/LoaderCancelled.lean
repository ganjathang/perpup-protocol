/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  **The cancellation of a waiting redemption is accepted**, from the state that the loader makes to the closed account. The walk
  over the accounts goes through, the accounts may be passed on to the Token program, and `cancel_accepts` does the rest.
-/
import LeanSVM.Verify.CallAccepted
import PerpUpG0004.CancelAccepts
import PerpUpG0004.LoaderListed
import PerpUpG0004.LoaderWrapperServed

set_option autoImplicit false

namespace PerpUpG0004.Loader.Wrapper

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Loader PerpUpG0004.Wrapper
open PerpUpG0004.LpAccounts (role nameOf)
open PerpUpG0004.TokenTakes PerpUpG0004.TransferAccepts PerpUpG0004.CancelGoes PerpUpG0004.CancelAccepts
open LeanSVM.Verify.CpiCallerFrame LeanSVM.Verify.CallAccepted

variable {x : Instr} {s : SvmState}

/-! ### The walk goes through -/

theorem after {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {a : α} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  show SolanaM.bind m f s = _
  unfold SolanaM.bind
  rw [h]

theorem paired_goes (b : x.Small) {s : SvmState} {arr i count aliases : UInt64} {used : Nat} (one : 1 ≤ i.toNat)
    (few : count.toNat ≤ x.metas.length) (room : arr.toNat + 8 * count.toNat ≤ TOP) (H : Handed x s arr i.toNat used)
    (d : Paired x aliases count.toNat) : ∃ t, collectPairedLoop (x.slot (i.toNat - 1)) arr i count aliases s = .ok () t := by
  rw [collectPairedLoop]
  split
  · rename_i l
    have l' : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp l
    have step := H.keeps.next b (i := i.toNat - 1) (by omega)
    rw [Nat.sub_add_cancel one] at step
    have p := place l' room
    have ix := step_index l' (Nat.le_trans few b.few)
    have go {v : UInt64} (entry : ∃ j ≤ i.toNat, v = x.slot j ∧ x.First j ∧ x.key j = x.key i.toNat) :
        ∃ t, collectPairedLoop (x.slot i.toNat) arr (i + 1) count aliases (s.writeU64 (arr + 8 * i) v) = .ok () t := by
      obtain ⟨H', -⟩ := H.push (v := v) (by omega) (by omega) p entry
      have r := paired_goes b (i := i + 1) (by omega) few room (ix ▸ H') d
      rwa [show (i + 1).toNat - 1 = i.toNat by omega] at r
    rcases H.keeps.mark b (i := i.toNat) (by omega) with ⟨m, f⟩ | ⟨n, j, lj, mj, fj, kj⟩
    · obtain ⟨t, r⟩ := go ⟨_, Nat.le_refl _, rfl, f, rfl⟩
      refine ⟨t, bind_ok.mpr ⟨_, s, step, bind_ok.mpr ⟨_, s, rfl, ?_⟩⟩⟩
      rw [ite_eq_left (beq_iff_eq.mpr m)]
      exact bind_ok.mpr ⟨(), _, store64_ok.mpr rfl, r⟩
    · obtain ⟨lt, ft, kt⟩ := (d i l').resolve_left fun f => f j lj kj
      have tw : (twin aliases i).toNat = j := first_same ft fj (kt.trans kj.symm)
      have few' := b.few
      have ne : twin aliases i ≠ 0xff := fun q => by
        have := congrArg UInt64.toNat q
        have n : (0xff : UInt64).toNat = 255 := rfl
        omega
      have mark : (s.readU8 (x.slot i.toNat)).toUInt64 = twin aliases i := UInt64.toNat_inj.mp (by
        rw [mj, UInt8.toNat_toUInt64, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega), tw])
      obtain ⟨j', -, ej, fj', kj'⟩ := H.list (twin aliases i) lt
      rw [tw] at kj'
      obtain ⟨t, r⟩ := go (v := s.readU64 (arr + 8 * (twin aliases i &&& 0xf)))
        ⟨j, Nat.le_of_lt lj, by rw [twin_small ne, ej, first_same fj' fj kj'], fj, kj⟩
      refine ⟨t, bind_ok.mpr ⟨_, s, step, bind_ok.mpr ⟨_, s, rfl, ?_⟩⟩⟩
      rw [ite_eq_right (fun q => n (beq_iff_eq.mp q))]
      exact bind_ok.mpr ⟨(), s, require_ok.mpr ⟨beq_iff_eq.mpr mark, rfl⟩, bind_ok.mpr ⟨_, s, load64_ok.mpr ⟨rfl, rfl⟩,
        bind_ok.mpr ⟨(), _, store64_ok.mpr rfl, r⟩⟩⟩
  · exact ⟨s, rfl⟩
termination_by (count - i).toNat
decreasing_by exact loop_step (by assumption)

/-- The opening of an entry point goes through for an instruction with data. -/
theorem opens (b : x.Small) (bad : UInt64) (rest : UInt64 → UInt8 → SolanaM Unit) (some : 1 ≤ x.data.size) :
    ∃ input s, Block x s input 40 ∧ opening bad ACC_MEM_LO rest x.state = rest input (byteArrayRead x.data 0) s := by
  obtain ⟨input, t, h⟩ : ∃ a z, stackAlloc 40 x.state = .ok a z := ⟨_, _, rfl⟩
  obtain ⟨place, sp, -⟩ := alloc_ok h (by decide) (by rw [start_sp]; decide)
  have k := keeps_start.alloc h (by rw [sp]; omega)
  rw [start_sp] at place
  change input.toNat + 40 = TOP at place
  have block := stored k (input := input) (used := 40) (by rw [sp]; exact Nat.le_refl _) (Nat.le_of_eq place)
    (by rw [sp, place]; exact Nat.le_refl _)
  refine ⟨input, _, block, ?_⟩
  have long : (UInt64.ofNat x.data.size >= 1) := UInt64.le_iff_toNat_le.mpr (by rw [data_size b]; exact some)
  rw [← block.keeps.data_byte b (Nat.lt_of_lt_of_le (Nat.zero_lt_one) some), show UInt64.ofNat 0 = 0 from rfl]
  unfold opening
  refine (after (valid_start b).parseIxOnly_valid).trans ?_
  dsimp only
  refine (after (a := ()) (require_ok.mpr ⟨decide_eq_true long, rfl⟩)).trans ((after h).trans ?_)
  rw [← specs_length]
  rfl

/-- From the loader's state to the function, when the counts and the pairs are right. -/
theorem cancel_reached (b : x.Small) (op : byteArrayRead x.data 0 = 22) (size : x.data.size = 1) (all : x.metas.length = 10)
    (pairs : Paired x cancelAliases 10) :
    ∃ s arr, Handed x s arr 10 280 ∧ s.stackSp.toNat % 8 = 0 ∧ entrypoint ACC_MEM_LO x.state = cancelLpRequest arr x.programAt s := by
  have top : TOP = 0x300000000 := rfl
  have start : ∃ input s, Block x s input 40 ∧ entrypoint ACC_MEM_LO x.state = dispatch input (byteArrayRead x.data 0) s := by
    refine opens b errMalformed dispatch (by omega)
  obtain ⟨input, s, B, e⟩ := start
  rw [op] at e
  have e : entrypoint ACC_MEM_LO x.state = runCancelLpRequest input s := e
  obtain ⟨arr, s1, h1⟩ : ∃ a z, stackAlloc 128 s = .ok a z := ⟨_, _, rfl⟩
  obtain ⟨B1, sp, below⟩ := B.list h1 (by decide) (by decide)
  have high := B1.high
  have n128 : (128 : UInt64).toNat = 128 := rfl
  have n10 : (10 : UInt64).toNat = 10 := rfl
  have H := B1.none sp
  obtain ⟨H1, -⟩ := H.start (by omega) (by omega)
  obtain ⟨t, go⟩ := paired_goes b (i := 1) (count := 10) (aliases := cancelAliases) (Nat.le_refl _) (by omega) (by omega) H1 pairs
  have walk : collectPaired (x.slot 0) arr 10 cancelAliases s1 = .ok () t := bind_ok.mpr ⟨(), _, store64_ok.mpr rfl, go⟩
  have even : t.stackSp.toNat % 8 = 0 := by
    obtain ⟨w, -, -⟩ := collected_paired b walk (by decide) (by omega) (by omega) H
    obtain ⟨p1, p2, -⟩ := alloc_ok h1 (by decide) (by have := B.deep; omega)
    have d1 := B.low; have d2 := B.high; have d3 := B.deep
    rw [w.sp, p2]; omega
  obtain ⟨T, B2, -⟩ := walked_paired b B h1 walk all size (by decide) (by decide) (by decide) (by decide)
  refine ⟨t, arr, T.handed, even, e.trans ?_⟩
  unfold runCancelLpRequest
  rw [load_then, B.size, size]
  refine (after (a := ()) (require_ok.mpr ⟨rfl, rfl⟩)).trans ?_
  rw [load_then, B.count, all]
  refine (after (a := ()) (require_ok.mpr ⟨rfl, rfl⟩)).trans ((after h1).trans ?_)
  rw [load_then, B1.first]
  refine (after walk).trans ?_
  rw [load_then, B2.program]

/-! ### The accounts may be passed on -/

/-- The instruction's accounts as lean-svm names them. -/
noncomputable def bundle (b : x.Small) : TxSlotBundle x.chain x.metas x.signers x.data x.program x.metas.length where
  hB := b.bounds
  hLen := Nat.le_refl _
  nonDup i := @decide (x.First i.val) (Classical.propDecidable _)
  hNonDup i h := (first_iff i.isLt (by rw [specs_length]; exact i.isLt)).mpr (@of_decide_eq_true _ (Classical.propDecidable _) h)

/-- No byte of the layout lies in an account's data. -/
theorem layout_apart (b : x.Small) {i : Nat} (l : i < x.metas.length) (f : x.First i) {y : UInt64}
    (at_ : (x.slot i).toNat + 88 ≤ y.toNat ∧ y.toNat < (x.slot i).toNat + 88 + (x.account i).data.size) :
    ¬ CallerHeaderByte ACC_MEM_LO x.specs y := by
  have l' : i < x.specs.length := by rw [specs_length]; exact l
  have d := (first_iff l l').mpr f
  have ln : (x.specs[i]'l').dataLen = UInt64.ofNat (x.account i).data.size := by
    have q := (txAccSpecs_nonDup_fields x.chain x.metas x.signers l d).2.2.2.2.2.2
    rw [Instr.account, key_eq l]; exact q
  have sz : (x.specs[i]'l').dataLen.toNat = (x.account i).data.size := by
    have q := b.short _ (List.getElem_mem l)
    rw [ln, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by rw [Instr.account, key_eq l]; omega)]
  refine CallerHeaderByte.not_body (valid_start b) l' d ?_
  rw [sz]
  change (x.slot i).toNat + 40 ≤ _ ∧ _ < (x.slot i).toNat + 80 ∨ (x.slot i).toNat + 88 ≤ _ ∧ _ < (x.slot i).toNat + 88 + _ + _
  omega

/-- What the call needs to know of a position: the entry that stands for it. -/
theorem entry_of {arr : UInt64} {n used : Nat} (H : Handed x s arr n used) (j : UInt64) (l : j.toNat < n) :
    ∃ i, ∃ _ : i < x.metas.length, role s arr j = x.slot i ∧ x.First i ∧ x.account i = x.account j.toNat := by
  obtain ⟨i, li, e, f, k⟩ := H.list j l
  exact ⟨i, by have := H.few; omega, e, f, by rw [Instr.account, Instr.account, k]⟩

/-- **The accounts of a transfer may be passed on**, in every state that differs from the loader's in the stack and the pool's
    counters: the escrow (6), the mint (8), the share account (7) and the pool (1), with writing for the escrow and the share account. -/
theorem cancel_reach (b : x.Small) {arr amount : UInt64} (H : Handed x s arr 10 280)
    (code : (x.account 6).executable = false ∧ (x.account 7).executable = false)
    (writes : s.readU8 (role s arr 6 + 2) ≠ 0 ∧ s.readU8 (role s arr 7 + 2) ≠ 0)
    (sizes : (x.account 6).data.size = 165 ∧ (x.account 8).data.size = 82 ∧ (x.account 7).data.size = 165 ∧ (x.account 1).data.size = 640)
    (z : SvmState) (m : Moved (role s arr 1) s z) : Reach z (back s arr amount) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have top : TOP = 0x300000000 := rfl
  have low := H.low; have high := H.high; have sunk := m.low
  obtain ⟨p, lp, ep, fp, qp⟩ := entry_of H 1 (by decide)
  have qp : x.account p = x.account 1 := qp
  -- the state is the loader's but for stack and counters
  have plain : z = { x.state with mem := z.mem, stackSp := z.stackSp } := by
    have h1 : z = { s with mem := z.mem, stackSp := z.stackSp } := m.only
    have h2 := H.keeps.rest
    generalize z.mem = zm at h1 ⊢
    generalize z.stackSp = zp at h1 ⊢
    generalize s.mem = sm at h2
    generalize s.stackSp = sq at h2
    rw [h1, h2]
  let B := bundle b
  have start := slot_low b (Nat.le_of_lt lp)
  have C : Caller B z := by
    refine ⟨by omega, fun y h => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have ly : ACC_MEM_LO.toNat ≤ y.toNat := h.input_le (valid_start b)
      refine (m.mem y (by omega) ?_).trans (H.keeps.above y ly)
      refine Decidable.byContradiction fun n => layout_apart b lp fp ?_ h
      rw [qp, sizes.2.2.2]
      rw [ep] at n
      omega
    all_goals rw [plain]; rfl
  have full {i : Nat} (l : i < x.metas.length) (f : x.First i) : B.nonDup ⟨i, l⟩ = true := @decide_eq_true _ (Classical.propDecidable _) f
  have ab {i : Nat} (l : i < x.metas.length) : B.acct ⟨i, l⟩ = x.account i := by
    show x.chain.acctOrEmpty _ = x.chain.acctOrEmpty _
    rw [key_eq l]; rfl
  have caller (j : UInt64) (l : j.toNat < 10) : CallerAccount z (role s arr j) := by
    obtain ⟨i, li, e, f, -⟩ := entry_of H j l
    rw [e]; exact (C.slot (full li f)).2.2.1
  have grant (j : UInt64) (l : j.toNat < 10) (w : Bool) (small : (x.account j.toNat).data.size ≤ 640)
      (ok : w = true → s.readU8 (role s arr j + 2) ≠ 0 ∧ (x.account j.toNat).executable = false) :
      AgaveAuto.CallerSlotConsistent z (role s arr j) w ∧ (w = true → SplTokenSpecs.accCallerWritable z (role s arr j) = true) := by
    obtain ⟨i, li, e, f, q⟩ := entry_of H j l
    rw [e] at ok ⊢
    have g : Granted B ⟨i, li⟩ w false := {
      full := full li f
      size := by rw [ab li, q]; exact Nat.le_trans small (by decide)
      write := fun h => ⟨by
        have k : B.key ⟨i, li⟩ = x.key i := (key_eq li).symm
        rw [k]; exact (H.keeps.shows b li f).writable.mp (ok h).1, by rw [ab li, q]; exact (ok h).2⟩
      sign := fun h => by cases h }
    exact ⟨(C.rights g).1, (C.rights g).2.1⟩
  have g6 := grant 6 (by decide) true (by rw [show (6 : UInt64).toNat = 6 from rfl, sizes.1]; decide) fun _ => ⟨writes.1, code.1⟩
  have g7 := grant 7 (by decide) true (by rw [show (7 : UInt64).toNat = 7 from rfl, sizes.2.2.1]; decide) fun _ => ⟨writes.2, code.2⟩
  have g8 := grant 8 (by decide) false (by rw [show (8 : UInt64).toNat = 8 from rfl, sizes.2.1]; decide) fun h => by cases h
  have g1 := grant 1 (by decide) false (by rw [show (1 : UInt64).toNat = 1 from rfl, sizes.2.2.2]; decide) fun h => by cases h
  refine ⟨?_, ?_, ⟨g6.2 rfl, g7.2 rfl⟩, C.linked, C.baseline, by rw [C.allocated]; decide, by rw [plain]; rfl⟩
  · simp only [views, back, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨caller 6 (by decide), caller 8 (by decide), caller 7 (by decide), caller 1 (by decide)⟩
  · simp only [entries, back, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨g6.1, g8.1, g7.1, g1.1⟩

/-! ### The names -/

/-- The walk permits one pair, the owner at the positions 0 and 5, so all other accounts are different. -/
theorem cancel_distinct {arr : UInt64} (b : x.Small) (H : Handed x s arr 10 280) (pairs : Paired x cancelAliases 10) : Distinct s arr := by
  have name (j : UInt64) (l : j.toNat < 10) : nameOf s arr j = x.key j.toNat := (H.shows b j l).key
  have later {i j : UInt64} (li : i.toNat < 10) (lt : j.toNat < i.toNat) (e : x.key j.toNat = x.key i.toNat) : j = 0 ∧ i = 5 := by
    have q := (pairs i li).resolve_left fun f => f j.toNat lt e
    obtain ⟨l1, f1, k1⟩ := q
    have five : i = 5 := by
      refine Decidable.byContradiction fun n => ?_
      unfold twin at l1
      rw [ite_eq_right (by rw [beq_iff_eq]; exact fun h => n h.symm)] at l1
      split at l1
      · rename_i h
        have z : i = 0 := (beq_iff_eq.mp h).symm
        rw [z] at lt; exact absurd lt (Nat.not_lt_zero _)
      · have : (0xff : UInt64).toNat = 255 := rfl
        omega
    subst five
    refine ⟨?_, rfl⟩
    have k0 : x.key 0 = x.key 5 := k1
    refine Decidable.byContradiction fun n => ?_
    have pos : 0 < j.toNat := Nat.pos_of_ne_zero fun h => n (UInt64.toNat_inj.mp h)
    have n5 : (5 : UInt64).toNat = 5 := rfl
    rcases pairs j (by omega) with f | ⟨l2, -, -⟩
    · exact f 0 pos (k0.trans e.symm)
    · unfold twin at l2
      rw [ite_eq_right (by rw [beq_iff_eq]; intro h; have h := congrArg UInt64.toNat h; have : (cancelAliases &&& 0xff).toNat = 5 := rfl; omega)] at l2
      split at l2
      · rename_i h; exact n (beq_iff_eq.mp h).symm
      · have : (0xff : UInt64).toNat = 255 := rfl
        omega
  intro i j li lj n e
  rw [name i li, name j lj] at e
  rcases Nat.lt_trichotomy i.toNat j.toNat with l | l | l
  · exact .inl (later lj l e)
  · exact absurd (UInt64.toNat_inj.mp l) n
  · obtain ⟨h1, h2⟩ := later li l e.symm; exact .inr ⟨h2, h1⟩

/-! ### The instruction -/

/-- **An instruction that cancels a waiting redemption**: one byte of data and ten accounts, repeated only where the owner is named
    twice. `Cancellable` and `Returnable` say it of the accounts as the loader hands them over (`Laid`), wherever the list of
    them lies. The token accounts hold no program, and the pool's address is one for which no key exists. -/
structure Cancels (x : Instr) (amount : UInt64) : Prop where
  op : byteArrayRead x.data 0 = 22
  size : x.data.size = 1
  all : x.metas.length = 10
  pairs : Paired x cancelAliases 10
  checked : ∀ s arr, Laid x s arr 10 → Cancellable s arr x.programAt ∧ Returnable s arr amount
  data : (x.account 6).executable = false ∧ (x.account 7).executable = false
  derived : Ed25519.isOffCurveBytes (pubkeyToBytes (x.key 1)) = true

/-- **The cancellation of a waiting redemption is accepted.** From the state that the loader makes the program accepts a
    `CancelLpRequest` that meets `Cancels`, and the request's account is `Closed` afterwards. The Token program is
    assumed to answer as the runtime model's does. -/
theorem cancel_goes_through (b : x.Small) {amount : UInt64} (c : Cancels x amount) (answers : TokenAnswers x.answers) :
    ∃ t, entrypoint ACC_MEM_LO x.state = .ok () t ∧ PerpUpG0004.LpSteps.Closed t (x.slot 4) := by
  have top : TOP = 0x300000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  obtain ⟨s, arr, H, even, e⟩ := cancel_reached b c.op c.size c.all c.pairs
  have L := H.laid b (by decide) c.all
  obtain ⟨k, r⟩ := c.checked s arr L
  have low := H.low; have high := H.high; have deep := H.deep
  have who : s.callerProgramId = pubkeyToBytes (readPubkey s x.programAt) := by rw [L.id, H.keeps.rest]; rfl
  have name : readPubkey s (role s arr 1 + 8) = x.key 1 := (H.shows b 1 (by decide)).key
  have own : OwnAddress s (role s arr 1) := by
    unfold OwnAddress
    have q := k.place
    unfold PoolPlace at q
    rw [who, q, name]
    exact ⟨rfl, c.derived⟩
  have sized (j : UInt64) (l : j.toNat < 10) {n : UInt64} (h : s.readU64 (role s arr j + 80) = n) : (x.account j.toNat).data.size = n.toNat := by
    rw [← h]; exact (H.shows b j l).size.symm
  have reach := cancel_reach (amount := amount) b H c.data ⟨k.writes 6 (by simp), k.writes 7 (by simp)⟩
    ⟨sized 6 (by decide) r.escrow.2.1, sized 8 (by decide) r.mint.size, sized 7 (by decide) r.dest.2.1, sized 1 (by decide) k.pool.2.1⟩
  have h : TokenAnswers s.cpiHandler := by rw [H.keeps.rest]; exact answers
  obtain ⟨t, run, shut⟩ := cancel_accepts k r (cancel_distinct b H c.pairs) L.input (by omega) (by omega) even
    ⟨L.program.1, by have := L.program.2; omega⟩ own h reach
  refine ⟨t, e.trans run, ?_⟩
  obtain ⟨i, li, ei, f, q⟩ := H.list 4 (by decide)
  have first : x.First 4 := (c.pairs 4 (by decide)).resolve_right fun h => by
    have := h.1; revert this; decide
  rw [← first_same f first q, ← ei]
  exact shut

end PerpUpG0004.Loader.Wrapper
