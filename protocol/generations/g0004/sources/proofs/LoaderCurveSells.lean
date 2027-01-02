/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A holder's sale is accepted from the state that the loader makes: the walk over nine different accounts, the accounts that the Curve
  passes on to the Token program, and the sale itself.
-/
import PerpUpG0004.CurveSells
import PerpUpG0004.LoaderCurveGoes
import PerpUpG0004.LoaderCancelled

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.Loader.Curve

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Loader PerpUpG0004.Curve
open LeanSVM.Verify.CpiCallerFrame LeanSVM.Verify.CallAccepted
open PerpUpG0004.Loader.Wrapper (bundle layout_apart entry_of)
open PerpUpG0004.TokenTakes PerpUpG0004.CurveBurns PerpUpG0004.CurvePays PerpUpG0004.CurveSellGoes PerpUpG0004.CurveSells

variable {x : Instr} {s : SvmState}

/-- The sizes of the accounts that a sale passes on or writes. -/
structure Sizes (x : Instr) : Prop where
  seller : (x.account 0).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
  curve : (x.account 1).data.size = 688
  mints : (x.account 2).data.size = 82 ∧ (x.account 4).data.size = 82
  tokens : ∀ i ∈ ([3, 5, 6, 7] : List Nat), (x.account i).data.size = 165

section
variable {z : SvmState} {n p : UInt64}
/-- How much data a transaction has allocated plays no part in the rights of its accounts. -/
theorem slot_alike {w : Bool} (h : AgaveAuto.CallerSlotConsistent { z with txDataAllocated := n } p w) : AgaveAuto.CallerSlotConsistent z p w := h
theorem writable_alike (h : SplTokenSpecs.accCallerWritable { z with txDataAllocated := n } p = true) : SplTokenSpecs.accCallerWritable z p = true := h
theorem signer_alike (h : SplTokenSpecs.accCallerSigner { z with txDataAllocated := n } p = true) : SplTokenSpecs.accCallerSigner z p = true := h
end

/-- **The accounts of a sale may be passed on**, in every state that differs from the loader's in the stack and the words that a sale
    changes. -/
theorem sell_reach (b : x.Small) {arr : UInt64} (H : Handed x s arr 9 168) (sizes : Sizes x)
    (code : ∀ i ∈ ([2, 3, 5, 6, 7] : List Nat), (x.account i).executable = false)
    (signed : s.readU8 (s.readU64 (arr + 8 * 0) + 1) ≠ 0)
    (writes : ∀ i ∈ ([1, 2, 3, 5, 6, 7] : List UInt64), s.readU8 (s.readU64 (arr + 8 * i) + 2) ≠ 0)
    (z : SvmState) (m : Moved (fun i => s.readU64 (arr + 8 * i)) True s z) : Passes (fun i => s.readU64 (arr + 8 * i)) z := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have top : TOP = 0x300000000 := rfl
  have low := H.low; have high := H.high; have sunk := m.low
  let B := bundle b
  -- no touched word is the loader's layout
  have bare (j : UInt64) (l : j.toNat < 9) (y : UInt64) (h1 : (s.readU64 (arr + 8 * j)).toNat + 88 ≤ y.toNat)
      (h2 : y.toNat < (s.readU64 (arr + 8 * j)).toNat + 88 + (x.account j.toNat).data.size) : ¬ CallerHeaderByte ACC_MEM_LO x.specs y := by
    obtain ⟨i, li, e, f, q⟩ := entry_of H j l
    have e : s.readU64 (arr + 8 * j) = x.slot i := e
    rw [e] at h1 h2
    exact layout_apart b li f ⟨h1, by rw [q]; exact h2⟩
  have s1 := sizes.curve; have s2 := sizes.mints.1
  have s3 := sizes.tokens 3 (by decide); have s5 := sizes.tokens 5 (by decide)
  have s6 := sizes.tokens 6 (by decide); have s7 := sizes.tokens 7 (by decide)
  have same (y : UInt64) (h : CallerHeaderByte ACC_MEM_LO x.specs y) : z.mem y = x.state.mem y := by
    have ly : ACC_MEM_LO.toNat ≤ y.toNat := h.input_le (valid_start b)
    refine (m.mem y ly ?_).trans (H.keeps.above y ly)
    unfold Touch
    dsimp only
    rintro (⟨-, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact bare 1 (by decide) y (by omega) (by rw [show (1 : UInt64).toNat = 1 from rfl, s1]; omega) h
    · exact bare 2 (by decide) y (by omega) (by rw [show (2 : UInt64).toNat = 2 from rfl, s2]; omega) h
    · exact bare 3 (by decide) y (by omega) (by rw [show (3 : UInt64).toNat = 3 from rfl, s3]; omega) h
    · exact bare 5 (by decide) y (by omega) (by rw [show (5 : UInt64).toNat = 5 from rfl, s5]; omega) h
    · exact bare 6 (by decide) y (by omega) (by rw [show (6 : UInt64).toNat = 6 from rfl, s6]; omega) h
    · exact bare 7 (by decide) y (by omega) (by rw [show (7 : UInt64).toNat = 7 from rfl, s7]; omega) h
  have env := m.env
  have base := H.keeps.rest
  have C : Caller B { z with txDataAllocated := 0 } := by
    refine ⟨?_, same, ?_, ?_, ?_, ?_, rfl⟩
    · show z.stackSp.toNat ≤ _; omega
    · show z.callerSlotPrivileges = _; rw [env.privileges, base]; rfl
    · show z.callerSlotOrigDataLens = _; rw [env.lens, base]; rfl
    · show z.linkedCalleeProgs = _; rw [env.linked, base]; rfl
    · show z.cpiBaselineMem = _; exact env.baseline (by rw [base]; rfl)
  have full {i : Nat} (l : i < x.metas.length) (f : x.First i) : B.nonDup ⟨i, l⟩ = true := @decide_eq_true _ (Classical.propDecidable _) f
  have ab {i : Nat} (l : i < x.metas.length) : B.acct ⟨i, l⟩ = x.account i := by
    show x.chain.acctOrEmpty _ = x.chain.acctOrEmpty _
    rw [key_eq l]; rfl
  have caller (j : UInt64) (l : j.toNat < 9) : CallerAccount z (s.readU64 (arr + 8 * j)) := by
    obtain ⟨i, li, e, f, -⟩ := entry_of H j l
    have e : s.readU64 (arr + 8 * j) = x.slot i := e
    rw [e]; exact (C.slot (full li f)).2.2.1
  have grant (j : UInt64) (l : j.toNat < 9) (w g : Bool) (small : (x.account j.toNat).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat)
      (ok : w = true → s.readU8 (s.readU64 (arr + 8 * j) + 2) ≠ 0 ∧ (x.account j.toNat).executable = false)
      (by_ : g = true → s.readU8 (s.readU64 (arr + 8 * j) + 1) ≠ 0) :
      AgaveAuto.CallerSlotConsistent z (s.readU64 (arr + 8 * j)) w ∧ (w = true → SplTokenSpecs.accCallerWritable z (s.readU64 (arr + 8 * j)) = true) ∧
        (g = true → SplTokenSpecs.accCallerSigner z (s.readU64 (arr + 8 * j)) = true) := by
    obtain ⟨i, li, e, f, q⟩ := entry_of H j l
    have e : s.readU64 (arr + 8 * j) = x.slot i := e
    rw [e] at ok by_ ⊢
    have k : B.key ⟨i, li⟩ = x.key i := (key_eq li).symm
    have G : Granted B ⟨i, li⟩ w g := {
      full := full li f
      size := by rw [ab li, q]; exact small
      write := fun h => ⟨by rw [k]; exact (H.keeps.shows b li f).writable.mp (ok h).1, by rw [ab li, q]; exact (ok h).2⟩
      sign := fun h => by rw [k]; exact (H.keeps.shows b li f).signer.mp (by_ h) }
    obtain ⟨g1, g2, g3⟩ := C.rights G
    exact ⟨slot_alike g1, fun h => writable_alike (g2 h), fun h => signer_alike (g3 h)⟩
  have mint : 82 ≤ MAX_ACCOUNT_DATA_LEN.toNat := by decide
  have tok : 165 ≤ MAX_ACCOUNT_DATA_LEN.toNat := by decide
  have some (j : UInt64) (l : j.toNat < 9) (mw : j ∈ ([1, 2, 3, 5, 6, 7] : List UInt64)) (mc : j.toNat ∈ ([2, 3, 5, 6, 7] : List Nat))
      (small : (x.account j.toNat).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat) :
      AgaveAuto.CallerSlotConsistent z (s.readU64 (arr + 8 * j)) true ∧ SplTokenSpecs.accCallerWritable z (s.readU64 (arr + 8 * j)) = true := by
    have h := grant j l true false small (fun _ => ⟨writes j mw, code _ mc⟩) (fun h => by cases h)
    exact ⟨h.1, h.2.1 rfl⟩
  have none_ (j : UInt64) (l : j.toNat < 9) (small : (x.account j.toNat).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat) :
      AgaveAuto.CallerSlotConsistent z (s.readU64 (arr + 8 * j)) false := (grant j l false false small (fun h => by cases h) (fun h => by cases h)).1
  refine ⟨caller, ?_, ?_, ?_, C.linked, C.baseline, env.allocated (by rw [base]; exact (by decide : (0 : UInt64) ≤ MAX_TX_DATA_ALLOC)), by rw [env.caller, base]; rfl⟩
  · rintro i (rfl | rfl | rfl)
    · exact none_ 0 (by decide) sizes.seller
    · exact none_ 1 (by decide) (by rw [show (1 : UInt64).toNat = 1 from rfl, s1]; decide)
    · exact none_ 4 (by decide) (by rw [show (4 : UInt64).toNat = 4 from rfl, sizes.mints.2]; exact mint)
  · rintro i (rfl | rfl | rfl | rfl | rfl)
    · exact some 2 (by decide) (by decide) (by decide) (by rw [show (2 : UInt64).toNat = 2 from rfl, s2]; exact mint)
    · exact some 3 (by decide) (by decide) (by decide) (by rw [show (3 : UInt64).toNat = 3 from rfl, s3]; exact tok)
    · exact some 5 (by decide) (by decide) (by decide) (by rw [show (5 : UInt64).toNat = 5 from rfl, s5]; exact tok)
    · exact some 6 (by decide) (by decide) (by decide) (by rw [show (6 : UInt64).toNat = 6 from rfl, s6]; exact tok)
    · exact some 7 (by decide) (by decide) (by decide) (by rw [show (7 : UInt64).toNat = 7 from rfl, s7]; exact tok)
  · exact (grant 0 (by decide) false true sizes.seller (fun h => by cases h) (fun _ => signed)).2.2 rfl

/-- **An instruction that sells shares**: 18 bytes of data and nine different accounts. `Checked`, `Tokens` and `Numbers` say of the
    accounts, as the loader hands them over, that they are what they stand for and that the numbers fit. The shares stand at byte 1 of
    the data, the least to receive at byte 9, and byte 17 is 1 if the seller accepts to receive nothing. The five accounts that are
    written hold no program, and the curve's address is one for which no key exists. -/
structure Selling (x : Instr) : Prop where
  op : byteArrayRead x.data 0 = 3
  size : x.data.size = 18
  all : x.metas.length = 9
  different : Different x 9
  flag : byteArrayRead x.data 17 ≤ ACCEPT_ZERO
  checked : ∀ s arr, Laid x s arr 9 → let P := fun i : UInt64 => s.readU64 (arr + 8 * i)
    (∃ owner, Checked s P x.programAt owner) ∧ Tokens P s ∧
      Numbers s P (byteArrayReadU64 x.data 1) (byteArrayReadU64 x.data 9) (byteArrayRead x.data 17)
  data : ∀ i ∈ ([2, 3, 5, 6, 7] : List Nat), (x.account i).executable = false
  derived : Ed25519.isOffCurveBytes (pubkeyToBytes (x.key 1)) = true

/-- **A holder's sale is accepted.** From the state that the loader makes the program accepts a `Sell` that meets `Selling`, on an open
    curve of either kind, for some of the shares and for the last ones. The Token program is assumed to answer as the runtime model's does. -/
theorem sell_goes_through (b : x.Small) (c : Selling x) (answers : TokenAnswers x.answers) (burns : BurnAnswers x.answers) :
    ∃ t, entrypoint ACC_MEM_LO x.state = .ok () t := by
  have top : TOP = 0x300000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  obtain ⟨input, arr, s, o, even, e⟩ := opens b (by rw [c.size]; decide)
  rw [c.op] at e
  have e : entrypoint ACC_MEM_LO x.state = runTrade input arr 3 s := e
  obtain ⟨t, G, even', e'⟩ := listed_goes b (count := 9) (len := 18) o even (by decide) (by decide) c.all c.size c.different
    (sell arr x.dataAt x.programAt)
  have L := G.laid b
  have low := G.handed.low; have high := G.handed.high; have deep := G.handed.deep
  have room := L.room
  obtain ⟨⟨owner, k⟩, tk, n⟩ := c.checked t arr L
  have sized (j : UInt64) (l : j.toNat < 9) {v : UInt64} (h : t.readU64 (t.readU64 (arr + 8 * j) + 80) = v) : (x.account j.toNat).data.size = v.toNat := by
    rw [← h]; exact (G.handed.shows b j l).size.symm
  have sizes : Sizes x := {
    seller := by
      have h := UInt64.le_iff_toNat_le.mp tk.small0
      rw [(G.handed.shows b 0 (by decide)).size] at h; exact h
    curve := sized 1 (by decide) k.curve.size
    mints := ⟨sized 2 (by decide) tk.mint.size, sized 4 (by decide) tk.quote.size⟩
    tokens := by
      intro i m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      obtain ⟨w, hw⟩ := tk.dest
      rcases m with rfl | rfl | rfl | rfl
      · exact sized 3 (by decide) tk.shares.2.1
      · exact sized 5 (by decide) tk.escrow.2.1
      · exact sized 6 (by decide) hw.2.1
      · exact sized 7 (by decide) tk.fees.2.1 }
  have name (j : UInt64) (l : j.toNat < 9) : readPubkey t (t.readU64 (arr + 8 * j) + 8) = x.key j.toNat := (G.handed.shows b j l).key
  have who : t.callerProgramId = pubkeyToBytes (readPubkey t x.programAt) := by rw [L.id, G.handed.keeps.rest]; rfl
  have own : OwnCurve t (t.readU64 (arr + 8 * 1)) := by
    unfold OwnCurve
    have q := k.curve.place
    dsimp only at q ⊢
    rw [who, q, name 1 (by decide)]
    exact ⟨rfl, c.derived⟩
  have distinct (i j : UInt64) (li : i.toNat < 9) (lj : j.toNat < 9) (ne : i ≠ j) : x.key i.toNat ≠ x.key j.toNat :=
    c.different.keys li lj fun h => ne (UInt64.toNat_inj.mp h)
  have ground : Ground (fun i => t.readU64 (arr + 8 * i)) t := ⟨L.input.acc, fun i j li lj ne => by
    rcases L.input.apart i j li lj with h | h
    · exact absurd ((G.handed.same_iff b i j li lj).mp h) (distinct i j li lj ne)
    · have : extent = 10328 := rfl
      omega, by omega⟩
  have sound : Sound (fun i => t.readU64 (arr + 8 * i)) t := {
    toTokens := tk
    small1 := by rw [k.curve.size]; decide
    own := own
    names := fun i j li lj ne => by rw [name i li, name j lj]; exact distinct i j li lj ne }
  have reach := sell_reach b G.handed sizes c.data k.signed k.writes
  have h : t.cpiHandler = x.answers := by rw [G.handed.keeps.rest]; rfl
  have ready : CurveSellGoes.Ready (fun i => t.readU64 (arr + 8 * i)) t := ⟨ground, sound, reach, by rw [h]; exact answers, by rw [h]; exact burns⟩
  have shares : t.readU64 (x.dataAt + 1) = byteArrayReadU64 x.data 1 := L.keeps.data_word b (by rw [c.size]; decide)
  have least : t.readU64 (x.dataAt + 9) = byteArrayReadU64 x.data 9 := L.keeps.data_word b (by rw [c.size]; decide)
  have flag : t.readU8 (x.dataAt + 17) = byteArrayRead x.data 17 := L.keeps.data_byte b (o := 17) (by rw [c.size]; decide)
  obtain ⟨z, run⟩ := sell_accepts (data := x.dataAt) k ready ⟨low, by omega, fun _ _ => rfl⟩ (by rw [shares, least, flag]; exact n) (by rw [flag]; exact c.flag)
    (by omega) even' L.data ⟨L.program.1, by have := L.program.2; omega⟩
  refine ⟨z, ?_⟩
  rw [e]
  unfold runTrade
  rw [load_then, load_then, o.block.program, o.block.data]
  exact e'.trans run

end PerpUpG0004.Loader.Curve
