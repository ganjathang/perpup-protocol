/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The reopening of a frozen curve is accepted, for the whole instruction from the state that the loader makes.
-/
import PerpUpG0004.CurveGoes

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.Loader.Curve

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Loader PerpUpG0004.Curve
open PerpUpG0004.CurveGoes
open PerpUpG0004.CurveRecordGoes (after)

variable {x : Instr}

/-- The walk over a list of different accounts goes through. -/
theorem collect_goes (b : x.Small) {s : SvmState} {arr i count alias : UInt64} {used : Nat} (one : 1 ≤ i.toNat)
    (few : count.toNat ≤ x.metas.length) (room : arr.toNat + 8 * count.toNat ≤ TOP) (H : Handed x s arr i.toNat used)
    (d : Different x count.toNat) : ∃ t, collectLoop (x.slot (i.toNat - 1)) arr i count alias s = .ok () t ∧ t.stackSp = s.stackSp := by
  rw [collectLoop]
  split
  · rename_i l
    have l' : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp l
    have step := H.keeps.next b (i := i.toNat - 1) (by omega)
    rw [Nat.sub_add_cancel one] at step
    have ix := step_index l' (Nat.le_trans few b.few)
    have f := d _ l'
    have m : s.readU8 (x.slot i.toNat) = ABI.nonDupMarker := by
      rcases H.keeps.mark b (i := i.toNat) (by omega) with ⟨m, -⟩ | ⟨-, j, lj, -, -, kj⟩
      · exact m
      · exact absurd kj (f j lj)
    obtain ⟨H', -⟩ := H.push (v := x.slot i.toNat) (by omega) (by omega) (place l' room) ⟨_, Nat.le_refl _, rfl, f, rfl⟩
    obtain ⟨t, r, sp⟩ := collect_goes b (i := i + 1) (alias := alias) (by omega) few room (ix ▸ H') d
    rw [show (i + 1).toNat - 1 = i.toNat by omega] at r
    refine ⟨t, bind_ok.mpr ⟨_, s, step, bind_ok.mpr ⟨_, s, rfl, ?_⟩⟩, sp⟩
    rw [ite_eq_left (beq_iff_eq.mpr m)]
    exact bind_ok.mpr ⟨(), _, store64_ok.mpr rfl, r⟩
  · exact ⟨s, rfl, rfl⟩
termination_by (count - i).toNat
decreasing_by exact Loader.loop_step (by assumption)

/-- The opening of the Curve's entry point goes through for an instruction with data. -/
theorem opens (b : x.Small) (some : 1 ≤ x.data.size) : ∃ input arr s, Opened x s input arr ∧ s.stackSp.toNat % 8 = 0 ∧
    entrypoint ACC_MEM_LO x.state = dispatch input arr (byteArrayRead x.data 0) s := by
  have top : TOP = 0x300000000 := rfl
  obtain ⟨input, t, h⟩ : ∃ a z, stackAlloc 40 x.state = .ok a z := ⟨_, _, rfl⟩
  obtain ⟨p, sp, -⟩ := alloc_ok h (by decide) (by rw [start_sp]; decide)
  have k := keeps_start.alloc h (by rw [sp]; omega)
  rw [start_sp] at p
  change input.toNat + 40 = TOP at p
  obtain ⟨arr, t', h'⟩ : ∃ a z, stackAlloc 128 t = .ok a z := ⟨_, _, rfl⟩
  have n128 : (128 : UInt64).toNat = 128 := rfl
  obtain ⟨p', sp', -⟩ := alloc_ok h' (by decide) (by rw [sp]; omega)
  have k' := k.alloc h' (by rw [sp']; omega)
  rw [sp, n128] at p'
  have block := stored k' (input := input) (used := 168) (by rw [sp']; omega) (Nat.le_of_eq p) (by rw [sp']; omega)
  refine ⟨input, arr, _, ⟨block, sp', p'⟩, by change t'.stackSp.toNat % 8 = 0; rw [sp']; omega, ?_⟩
  have long : (UInt64.ofNat x.data.size >= 1) := UInt64.le_iff_toNat_le.mpr (by rw [data_size b]; exact some)
  rw [← block.keeps.data_byte b (Nat.lt_of_lt_of_le (Nat.zero_lt_one) some), show UInt64.ofNat 0 = 0 from rfl]
  unfold entrypoint
  refine (after (valid_start b).parseIxOnly_valid).trans ?_
  dsimp only
  refine (after (a := ()) (require_ok.mpr ⟨decide_eq_true long, rfl⟩)).trans ((after h).trans ((after h').trans ?_))
  rw [← specs_length]
  rfl

/-- The counts are right and no account is repeated: the function begins with the list of the accounts. -/
theorem listed_goes (b : x.Small) {s : SvmState} {input arr count len : UInt64} (o : Opened x s input arr) (even : s.stackSp.toNat % 8 = 0)
    (one : 1 ≤ count.toNat) (small : count.toNat ≤ 16) (all : x.metas.length = count.toNat) (size : x.data.size = len.toNat)
    (d : Different x count.toNat) (rest : SolanaM Unit) :
    ∃ t, Given x t arr count.toNat len.toNat noAlias ∧ t.stackSp.toNat % 8 = 0 ∧
      (withAccounts input arr count len noAlias >>= fun _ => rest) s = rest t := by
  have below := o.below; have high := o.block.high
  have top : TOP = 0x300000000 := rfl
  obtain ⟨H1, -⟩ := (o.block.none o.sp).start (by omega) (by omega)
  obtain ⟨t, go, sp⟩ := collect_goes b (i := 1) (count := count) (alias := noAlias) (Nat.le_refl _) (by omega) (by omega) H1 d
  have walk : collect (x.slot 0) arr count noAlias s = .ok () t := bind_ok.mpr ⟨(), _, store64_ok.mpr rfl, go⟩
  obtain ⟨-, H, p⟩ := collected b walk (by decide) one (by omega) (by omega) (o.block.none o.sp)
  have shaped_ : shape input count len s = .ok () s := by
    unfold shape
    refine bind_ok.mpr ⟨_, s, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, s, load64_ok.mpr ⟨rfl, rfl⟩, require_ok.mpr ⟨?_, rfl⟩⟩⟩
    rw [o.block.count, o.block.size, all, size, UInt64.ofNat_toNat, UInt64.ofNat_toNat]
    simp
  refine ⟨t, ⟨H, all, size, p⟩, by rw [sp]; exact even, ?_⟩
  refine after (a := ()) ?_
  unfold withAccounts
  refine bind_ok.mpr ⟨(), s, shaped_, bind_ok.mpr ⟨x.slot 0, s, load64_ok.mpr ⟨o.block.first.symm, rfl⟩, walk⟩⟩

/-- **An instruction that reopens a curve**: one byte of data and the curve account, which `Reopens` describes as the loader hands
    it over. -/
structure Reopening (x : Instr) : Prop where
  op : byteArrayRead x.data 0 = 5
  size : x.data.size = 1
  all : x.metas.length = 1
  checked : ∀ s arr, Laid x s arr 1 → Reopens s (s.readU64 (arr + 8 * 0)) x.programAt

/-- **A frozen curve opens again when 600 seconds have passed and anybody asks for it.** From the state that the loader makes the
    program accepts `Reopen`, for a curve of either kind, and the curve is open. -/
theorem reopen_goes_through (b : x.Small) (c : Reopening x) :
    ∃ t, entrypoint ACC_MEM_LO x.state = .ok () t ∧ t.readU8 (x.slot 0 + 88 + Crv.phase) = phaseOpen := by
  have top : TOP = 0x300000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  obtain ⟨input, arr, s, o, even, e⟩ := opens b (by rw [c.size]; decide)
  rw [c.op] at e
  have e : entrypoint ACC_MEM_LO x.state = runTrade input arr 5 s := e
  have d : Different x 1 := fun i l j lj => by omega
  obtain ⟨t, G, even', e'⟩ := listed_goes b (count := 1) (len := 1) o even (by decide) (by decide) c.all c.size d
    (reopen arr x.programAt)
  have L := G.laid b
  have low := G.handed.low; have high := G.handed.high
  have room := L.room
  obtain ⟨z, run⟩ := reopen_accepts (c.checked t arr L) L.input (by omega) (by omega) even'
    ⟨L.program.1, by have := L.program.2; omega⟩
  have whole : entrypoint ACC_MEM_LO x.state = .ok () z := by
    rw [e]
    unfold runTrade
    rw [load_then, load_then, o.block.program]
    exact e'.trans run
  obtain ⟨-, -, -, now, -⟩ := (CurveHandlers.reopen_runs (program := x.programAt) L.input (by omega) L.top).2 () z run
  rw [L.first (by decide)] at now
  exact ⟨z, whole, now⟩

end PerpUpG0004.Loader.Curve
