/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  **A request to redeem is accepted**, from the state that the loader makes to the written request. The walk over the accounts goes
  through, the transaction gives the rights that the calls need, and `request_accepts` does the rest.
-/
import PerpUpG0004.LoaderCancelled
import PerpUpG0004.LoaderWrapperUses
import PerpUpG0004.RequestAccepts

set_option autoImplicit false

namespace PerpUpG0004.Loader.Wrapper

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Loader PerpUpG0004.Wrapper
open PerpUpG0004.LpAccounts (role nameOf)
open PerpUpG0004.LpSteps PerpUpG0004.LpAsked PerpUpG0004.TokenTakes PerpUpG0004.RedeemChecks PerpUpG0004.RequestAccepts
open LeanSVM.Verify.CpiCallerFrame LeanSVM.Verify.CallAccepted LeanSVM.Verify.SystemCall

variable {x : Instr} {s : SvmState}

/-- The walk over different accounts goes through. -/
theorem listed_goes (b : x.Small) {s : SvmState} {arr i count : UInt64} {used : Nat} (one : 1 ≤ i.toNat) (few : count.toNat ≤ x.metas.length)
    (room : arr.toNat + 8 * count.toNat ≤ TOP) (H : Handed x s arr i.toNat used) (d : Different x count.toNat) :
    ∃ t, collectLoop (x.slot (i.toNat - 1)) arr i count s = .ok () t := by
  rw [collectLoop]
  split
  · rename_i l
    have l' : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp l
    have step := H.keeps.next b (i := i.toNat - 1) (by omega)
    rw [Nat.sub_add_cancel one] at step
    have p := place l' room
    have ix := step_index l' (Nat.le_trans few b.few)
    have f := d i.toNat l'
    have m : s.readU8 (x.slot i.toNat) = ABI.nonDupMarker := by
      rcases H.keeps.mark b (i := i.toNat) (by omega) with ⟨m, -⟩ | ⟨-, j, lj, -, -, kj⟩
      · exact m
      · exact absurd kj (f j lj)
    obtain ⟨H', -⟩ := H.push (v := x.slot i.toNat) (by omega) (by omega) p ⟨_, Nat.le_refl _, rfl, f, rfl⟩
    obtain ⟨t, r⟩ := listed_goes b (i := i + 1) (by omega) few room (ix ▸ H') d
    rw [show (i + 1).toNat - 1 = i.toNat by omega] at r
    exact ⟨t, bind_ok.mpr ⟨_, s, step, bind_ok.mpr ⟨_, s, rfl, bind_ok.mpr ⟨(), s, require_ok.mpr ⟨beq_iff_eq.mpr m, rfl⟩,
      bind_ok.mpr ⟨(), _, store64_ok.mpr rfl, r⟩⟩⟩⟩⟩
  · exact ⟨s, rfl⟩
termination_by (count - i).toNat
decreasing_by exact loop_step (by assumption)

/-- From the loader's state to the function, when count, length and flags are right. -/
theorem request_reached (b : x.Small) (op : byteArrayRead x.data 0 = 16) (size : x.data.size = 38) (all : x.metas.length = 10)
    (known : (redeemFlags x &&& (0xff ^^^ (flagAcceptZero ||| flagTakeFree)) == 0) = true) (d : Different x 10) :
    ∃ s arr, Handed x s arr 10 280 ∧ s.stackSp.toNat % 8 = 0 ∧ entrypoint ACC_MEM_LO x.state = requestRedeem arr x.dataAt x.programAt s := by
  have top : TOP = 0x300000000 := rfl
  have start : ∃ input s, Block x s input 40 ∧ entrypoint ACC_MEM_LO x.state = dispatch input (byteArrayRead x.data 0) s := by
    refine opens b errMalformed dispatch (by omega)
  obtain ⟨input, s, B, e⟩ := start
  rw [op] at e
  have e : entrypoint ACC_MEM_LO x.state = runRequestRedeem input s := e
  obtain ⟨arr, s1, h1⟩ : ∃ a z, stackAlloc 80 s = .ok a z := ⟨_, _, rfl⟩
  obtain ⟨B1, sp, below⟩ := B.list h1 (by decide) (by decide)
  have high := B1.high
  have n80 : (80 : UInt64).toNat = 80 := rfl
  have n10 : (10 : UInt64).toNat = 10 := rfl
  have H := B1.none sp
  obtain ⟨H1, -⟩ := H.start (by omega) (by omega)
  obtain ⟨t, go⟩ := listed_goes b (i := 1) (count := 10) (Nat.le_refl _) (by omega) (by omega) H1 d
  have walk : collect (x.slot 0) arr 10 s1 = .ok () t := bind_ok.mpr ⟨(), _, store64_ok.mpr rfl, go⟩
  have even : t.stackSp.toNat % 8 = 0 := by
    obtain ⟨w, -, -⟩ := collected b walk (by decide) (by omega) (by omega) H
    obtain ⟨p1, p2, -⟩ := alloc_ok h1 (by decide) (by have := B.deep; omega)
    have d1 := B.low; have d2 := B.high; have d3 := B.deep
    rw [w.sp, p2]; omega
  obtain ⟨T, B2, -⟩ := walked b B h1 walk all size (by decide) (by decide) (by decide) (by decide)
  refine ⟨t, arr, T.handed, even, e.trans ?_⟩
  have flag : s.readU8 (x.dataAt + 17) = byteArrayRead x.data 17 := B.keeps.data_byte b (o := 17) (by omega)
  unfold runRequestRedeem
  rw [load_then, B.size, size]
  refine (after (a := ()) (require_ok.mpr ⟨rfl, rfl⟩)).trans ?_
  rw [load_then, B.data]
  refine (after (load8_ok.mpr ⟨flag.symm, rfl⟩)).trans ((after (a := ()) (require_ok.mpr ⟨known, rfl⟩)).trans ?_)
  rw [load_then, B.count, all]
  refine (after (a := ()) (require_ok.mpr ⟨rfl, rfl⟩)).trans ((after h1).trans ?_)
  rw [load_then, B1.first]
  refine (after walk).trans ?_
  rw [load_then, B2.data, load_then, B2.program]

/-- **An instruction that asks for a redemption**: 38 bytes of data with known flags and ten different accounts. `Redeemable` and
    `Fundable` say it of the accounts as the loader hands them over (`Laid`), wherever the list of them lies. The accounts that are
    written hold no program. -/
structure Asks (x : Instr) (bump : UInt8) : Prop where
  op : byteArrayRead x.data 0 = 16
  size : x.data.size = 38
  flags : (redeemFlags x &&& (0xff ^^^ (flagAcceptZero ||| flagTakeFree)) == 0) = true
  all : x.metas.length = 10
  different : Different x 10
  checked : ∀ s arr, Laid x s arr 10 → Redeemable s arr x.dataAt x.programAt bump ∧ Fundable s arr x.dataAt
  data : ∀ j ∈ [0, 3, 4, 5], (x.account j).executable = false

/-- **A request to redeem is accepted.** From the state that the loader makes the program accepts a `RequestRedeem` that meets `Asks`,
    and the request stands in account 4 as the instruction says it. The System program and the Token program are assumed to answer as
    the runtime model's do (`CpiPolicyNested`). -/
theorem request_goes_through (b : x.Small) {bump : UInt8} (c : Asks x bump) (policy : CpiPolicyNested x.program x.answers) :
    ∃ t, entrypoint ACC_MEM_LO x.state = .ok () t ∧
      Filed t (x.slot 4) kindRedemption.toUInt8 (byteArrayRead x.data 17) (byteArrayReadU32 x.data 18) (x.key 1) (x.key 0)
        (x.key 6) (x.key 5) (byteArrayReadU64 x.data 1) (byteArrayReadU64 x.data 9) (byteArrayReadU64 x.data 22) := by
  have top : TOP = 0x300000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have bottom : STACK_MEM_LO.toNat = 0x200000000 := rfl
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  obtain ⟨s, arr, H, even, e⟩ := request_reached b c.op c.size c.all c.flags c.different
  have L := H.laid b (by decide) c.all
  obtain ⟨r, f⟩ := c.checked s arr L
  have low := H.low; have high := H.high; have deep := H.deep
  let B := bundle b
  have full {i : Nat} (l : i < x.metas.length) (f : x.First i) : B.nonDup ⟨i, l⟩ = true := @decide_eq_true _ (Classical.propDecidable _) f
  have links : s.linkedCalleeProgs = [] := by rw [H.keeps.rest]; rfl
  have R : SystemCall.Ready B s := by
    refine ⟨by rw [hi]; omega, fun y h => H.keeps.above y (h.header.input_le (valid_start b)), ?_, ?_, ?_, ?_, ?_⟩
    · rw [H.keeps.rest]; rfl
    · rw [H.keeps.rest]; rfl
    · rw [H.keeps.rest]; rfl
    · rw [links]; exact ⟨List.not_mem_nil, List.not_mem_nil⟩
    · rw [H.keeps.rest]; rfl
  have shows (j : UInt64) (l : j.toNat < 10) := H.shows b j l
  have grant (j : UInt64) (l : j.toNat < 10) (w g : Bool) (small : (x.account j.toNat).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat)
      (ok : w = true → s.readU8 (role s arr j + 2) ≠ 0 ∧ (x.account j.toNat).executable = false) (sg : g = true → s.readU8 (role s arr j + 1) ≠ 0) :
      ∃ i : Fin x.metas.length, B.slotPtr i.val = role s arr j ∧ Granted B i w g := by
    obtain ⟨i, li, e, f, q⟩ := entry_of H j l
    rw [e] at ok sg
    have k : B.key ⟨i, li⟩ = x.key i := (key_eq li).symm
    have ab : B.acct ⟨i, li⟩ = x.account i := by
      show x.chain.acctOrEmpty _ = x.chain.acctOrEmpty _
      rw [key_eq li]; rfl
    exact ⟨⟨i, li⟩, e.symm, {
      full := full li f
      size := by rw [ab, q]; exact small
      write := fun h => ⟨by rw [k]; exact (H.keeps.shows b li f).writable.mp (ok h).1, by rw [ab, q]; exact (ok h).2⟩
      sign := fun h => by rw [k]; exact (H.keeps.shows b li f).signer.mp (sg h) }⟩
  have seat (j : UInt64) (l : j.toNat < 10) : ∃ i : Fin x.metas.length, B.slotPtr i.val = role s arr j ∧ B.nonDup i = true := by
    obtain ⟨i, li, e, f, -⟩ := entry_of H j l
    exact ⟨⟨i, li⟩, e.symm, full li f⟩
  have max : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
  have sized (j : UInt64) (l : j.toNat < 10) {n : UInt64} (h : s.readU64 (role s arr j + 80) = n) (m : n.toNat ≤ 10485760) :
      (x.account j.toNat).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat := by
    have q : _ = (x.account j.toNat).data.size := (shows j l).size
    rw [← q, max, h]; exact m
  have g : Rights B s arr := {
    holder := grant 0 (by decide) true true (sized 0 (by decide) rfl f.wallet) (fun _ => ⟨r.writes 0 (by simp), c.data 0 (by simp)⟩) fun _ => r.signs
    pool := seat 1 (by decide)
    escrow := grant 3 (by decide) true false (sized 3 (by decide) f.escrow.2.1 (by decide)) (fun _ => ⟨r.writes 3 (by simp), c.data 3 (by simp)⟩) nofun
    request := grant 4 (by decide) true false (sized 4 (by decide) r.unused.1 (by decide)) (fun _ => ⟨r.writes 4 (by simp), c.data 4 (by simp)⟩) nofun
    shares := grant 5 (by decide) true false (sized 5 (by decide) r.shares.2.1 (by decide)) (fun _ => ⟨r.writes 5 (by simp), c.data 5 (by simp)⟩) nofun
    mint := grant 7 (by decide) false false (sized 7 (by decide) f.mint.size (by decide)) nofun nofun
    system := seat 9 (by decide) }
  have names (i j : UInt64) (li : i.toNat < 10) (lj : j.toNat < 10) (n : i ≠ j) : nameOf s arr i ≠ nameOf s arr j := by
    rw [show nameOf s arr i = x.key i.toNat from (shows i li).key, show nameOf s arr j = x.key j.toNat from (shows j lj).key]
    exact c.different.keys li lj fun h => n (UInt64.toNat_inj.mp h)
  have ends := b.ends
  have at_ : x.programAt.toNat = x.dataAt.toNat + 38 := by rw [programAt_toNat b, c.size]
  have dl : ACC_MEM_LO.toNat ≤ x.dataAt.toNat ∧ x.dataAt.toNat + 60 < 2 ^ 62 := by
    have h := dataAt_toNat b
    rw [c.size] at ends
    omega
  have far1 := ((L.outside x.dataAt (Nat.le_refl _) (by omega)).2 1 (by decide))
  obtain ⟨t, run⟩ := request_accepts r f names L.input (by rw [bottom]; omega) even ⟨dl.1, by omega⟩
    (by
      rcases far1.1.1 with h | h | h
      · exact absurd h.symm far1.2
      · exact .inr (by have h : (role s arr 1).toNat + 10328 ≤ _ := h; omega)
      · exact .inl (by have h : _ ≤ (role s arr 1).toNat := h; omega))
    ⟨by omega, by omega⟩ (fun j l => by
      have far := (L.outside x.programAt (by omega) (by omega)).2 j l
      rcases far.1.1 with h | h | h
      · exact absurd h.symm far.2
      · exact .inr h
      · exact .inl (by have h : _ ≤ (role s arr j).toNat := h; omega))
    R g L.id (by rw [H.keeps.rest]; exact policy) links (by rw [H.keeps.rest]; rfl)
  have through := e.trans run
  refine ⟨t, through, ?_⟩
  obtain ⟨s', arr', P, -, -, -, filed, -⟩ := request_redeem_from_loader b through c.op
  obtain ⟨i, li, ei, fi, q⟩ := P.place 4 (by rw [c.all]; decide)
  rw [← first_same fi (c.different 4 (by decide)) q, ← ei]
  exact filed

end PerpUpG0004.Loader.Wrapper
