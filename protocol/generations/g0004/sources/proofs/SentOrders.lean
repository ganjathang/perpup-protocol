/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The first byte of a call and what the called program does with it. A program of PerpUp asks another one by the first byte of the
  instruction data. Each theorem has both sides of one such call. For the caller (`Only` with `First`): its run is the same, whatever the
  other programs do, if every call is refused whose data are empty or begin with another byte. For the called program: it runs for
  this byte the function that is meant. One name stands for the byte on both sides, so a theorem holds only
  if the two programs agree. For Core the name is the one of its own table (`IxOp`).

  Left out are the System program and the Token program, whose instructions the runtime model decodes itself, and the Matcher's
  table, which is in MatcherListed.lean, because the Matcher is compiled in a folder of its own.
-/
import PerpUpG0004.CallSends
import PerpUpG0004.HandoverJoined
import PerpUpG0004.LoaderCurve
import PerpUpG0004.LoaderRegister
import PerpUpG0004.LoaderVerifier
import PerpUpG0004.LoaderWrapper
import Percolator.Core.Program
import Percolator.OracleAdapter

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.SentOrders

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.CallSends
open PerpUpG0004.HandoverJoined (handoverOp)
open Percolator

/-! ### The steps of the Curve and of the Register up to a call -/

section
variable {b o p q : UInt64} {D : UInt64 → Prop}

theorem off16 {v : UInt16} (e : p + q = b + o) (w : o.toNat + 2 ≤ 2 ^ 64) (far : ∀ k, D k → k.toNat < o.toNat ∨ o.toNat + 2 ≤ k.toNat) :
    Off b D (storeU16 p q v) := ⟨fun s _ t h' k d => by
  have h := far k d
  have z : (o + 1).toNat = o.toNat + 1 := plus (by simp; omega)
  rw [GraduationMoney.store16_ok.mp h', e]
  show ((s.writeU8 (b + o) _).writeU8 (b + o + 1) _).mem (b + k) = _
  rw [put8 (fun q => by
    rw [UInt64.add_assoc] at q
    have := congrArg UInt64.toNat ((UInt64.add_right_inj b).mp q)
    omega), put8 fun q => by
    have := congrArg UInt64.toNat ((UInt64.add_right_inj b).mp q)
    omega]⟩
end

section
variable {d a i n : UInt64}

theorem copy_blind (h) (k : Nat) : ∀ (i : UInt64) (s : SvmState), (n - i).toNat = k →
    Curve.copyBytes d a i n { s with cpiHandler := h } = outcome (fun t => { t with cpiHandler := h }) (Curve.copyBytes d a i n s) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i s e
    rw [Curve.copyBytes]
    split
    · rename_i l
      exact ih _ (e ▸ Curve.loop_step l) (i + 1) (s.writeU8 (d + (i &&& 255)) (s.readU8 (a + i))) rfl
    · rfl

theorem copy_keeps (k : Nat) : ∀ (i : UInt64) (s t : SvmState) (u : Unit), (n - i).toNat = k → Curve.copyBytes d a i n s = .ok u t →
    t.cpiTrace = s.cpiTrace ∧ t.callerSlotOrigDataLens = s.callerSlotOrigDataLens := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i s t u e h
    rw [Curve.copyBytes] at h
    split at h
    · rename_i l
      obtain ⟨_, x, h1, g⟩ := bind_ok.mp h
      rw [(load8_ok.mp h1).2] at g
      obtain ⟨_, y, h2, g⟩ := bind_ok.mp g
      have z := ih _ (e ▸ Curve.loop_step l) (i + 1) y t u rfl g
      rw [store8_ok.mp h2] at z
      exact z
    · rw [(pure_ok.mp h).2]; exact ⟨rfl, rfl⟩

instance : Silent (Curve.copyBytes d a i n) :=
  ⟨fun s h => copy_blind h _ i s rfl, fun s _ t h => (copy_keeps _ i s t _ rfl h).1, fun s _ t h => (copy_keeps _ i s t _ rfl h).2⟩
end

local instance (a i : UInt64) : Reads (Curve.acc a i) := by only_reads [Curve.acc]
local instance (a i : UInt64) : Reads (Curve.keyAt a i) := by only_reads [Curve.keyAt]
local instance (a i : UInt64) : Reads (Register.acc a i) := by only_reads [Register.acc]
local instance (p : UInt64) : Reads (rawLoadU64 p) := ⟨fun _ _ _ h => by cases h; rfl⟩
local instance (p : UInt64) : Reads (rawLoadU8 p) := ⟨fun _ _ _ h => by cases h; rfl⟩
local instance (a i : UInt64) : Silent (Curve.acc a i) := by silent [Curve.acc]
local instance (a i : UInt64) : Silent (Curve.keyAt a i) := by silent [Curve.keyAt]
local instance (a i : UInt64) : Silent (Register.acc a i) := by silent [Register.acc]
local instance (e i a : UInt64) : Silent (Register.readOnlyEntry e i a) := by silent [Register.readOnlyEntry]
local instance (v i p l : UInt64) : Silent (Register.part v i p l) := by silent [Register.part]
local instance (a i : UInt64) : Silent (Register.keyAt a i) := by silent [Register.keyAt]
local instance (p a b c d : UInt64) : Silent (Register.storeKeyWords p a b c d) := by silent [Register.storeKeyWords]
local instance (p c e i : UInt64) : Silent (Register.componentPart p c e i) := by silent [Register.componentPart]
local instance (a c e : UInt64) : Silent (Register.componentParts a c e) := by silent [Register.componentParts]
local instance (v i p l : UInt64) : Silent (Curve.part v i p l) := by silent [Curve.part]
local instance (p n : UInt64) (b : UInt8) : Silent (Curve.signerFor p n b) := by silent [Curve.signerFor]
local instance (p k : UInt64) (tag : UInt32) : Silent (Curve.seedKey p tag k) := by silent [Curve.seedKey]
local instance (p c : UInt64) : Silent (Curve.curveSigner p c) := by silent [Curve.curveSigner]
local instance (e a : UInt64) : Silent (Curve.readOnlyMeta e a) := by silent [Curve.readOnlyMeta]
local instance (p e i : UInt64) : Silent (Curve.tailEntry p e i) := by silent [Curve.tailEntry]
local instance (a b : UInt64) : Silent (Curve.prefixInfos a b) := by silent [Curve.prefixInfos]

/-- A step writes elsewhere in the block, or nothing. -/
macro "besides" : tactic => `(tactic| (
  try unfold Curve.tailEntry
  try unfold Curve.prefixInfos
  try unfold Curve.readOnlyMeta
  try unfold Register.readOnlyEntry
  try unfold Curve.curveSigner
  try unfold Curve.seedKey
  try unfold Curve.signerFor
  try unfold Curve.part
  try unfold CPI.writeMeta
  try unfold CPI.writeAccountInfo
  try unfold pubkeyCopy
  repeat' (first
    | with_reducible exact Off.read _
    | ((with_reducible apply off64); place; decide; far)
    | ((with_reducible apply offRaw); place; decide; far)
    | ((with_reducible apply off8); place; decide; far)
    | ((with_reducible apply off16); place; decide; far)
    | ((with_reducible apply off32); place; decide; far)
    | with_reducible refine Off.bind ?_ fun _ => ?_)))

/-- The Verifier's data for a graduation: 271 bytes and the evidence. -/
theorem long {v : UInt8} : 271 + v.toUInt64 ≠ 0 := fun e => by
  have e := congrArg UInt64.toNat e
  have l := v.toNat_lt
  rw [plus (by simp; omega)] at e
  simp at e

/-- The steps up to the call. The data begin at the place `d`. -/
macro "onward " d:term:max : tactic => `(tactic| repeat (first
  | ((with_reducible refine named (d := $d) ?_ ?_ ?_ ?_); place; decide; decide; intro _ _)
  | ((with_reducible refine before ?_ ?_); (· besides); intro _ _)
  | ((with_reducible refine written (d := $d) ?_ ?_ ?_ ?_); decide; decide; (first | decide | exact long); intro _ _)
  | ((with_reducible refine behind ?_ ?_); (· besides); intro _ _)
  | ((with_reducible refine after ?_ ?_); (· besides); intro _ _)))

/-! ### The bytes, one name for each call between programs of PerpUp -/

/-- What the Verifier runs for a graduation, a release, a resolved market and an emptied pool. -/
def graduationOp : UInt8 := 0
def releaseOp : UInt8 := 1
def resolvedOp : UInt8 := 3
def emptiedOp : UInt8 := 4
/-- What the Register runs to reserve a mint for a curve and to record its graduation. -/
def reserveOp : UInt8 := 8
def commitOp : UInt8 := 9
/-- What the Wrapper runs when the Register asks for its identity. -/
def identityOp : UInt8 := 1
/-- What the price adapter runs to make its record, to look at the price and to record it. -/
def adapterInitOp : UInt8 := 0
def adapterCrankOp : UInt8 := 1
def adapterRecordOp : UInt8 := 2

section
variable {s : SvmState} {arr data ctx : UInt64}

/-! ### What the Register sends -/

theorem resolved_sends : Only (First resolvedOp) (Register.assertResolved arr) s := by
  unfold Register.assertResolved Register.callReadOnly
  refine taken (by decide) fun b t _ => ?_
  onward 688
  exact called fun _ _ _ _ h => h

theorem emptied_sends : Only (First emptiedOp) (Register.assertEmptied arr) s := by
  unfold Register.assertEmptied Register.callReadOnly
  refine taken (by decide) fun b t _ => ?_
  onward 688
  exact called fun _ _ _ _ h => h

theorem release_sends : Only (First releaseOp) (Register.assertRelease arr ctx) s := by
  unfold Register.assertRelease Register.assertRelease0 Register.assertRelease1 Register.assertRelease2 Register.assertRelease3
    Register.assertRelease4 Register.releaseCall Register.callReadOnly
  simp only [bind_assoc]
  refine only_bind ((quiet _ _).only _) fun count _ _ => ?_
  repeat' split
  all_goals
    refine taken (by decide) fun b t _ => ?_
    onward 688
    exact called fun _ _ _ _ h => h

/-! ### What the Curve sends -/

theorem reserve_sends : Only (First reserveOp) (Curve.reserveSlot arr data) s := by
  unfold Curve.reserveSlot
  refine taken (by decide) fun b t _ => ?_
  onward 472
  exact called fun _ _ _ _ h => h

theorem commit_sends : Only (First commitOp) (Curve.commitGraduation arr data) s := by
  unfold Curve.commitGraduation Curve.commitData
  simp only [bind_assoc]
  refine taken (by decide) fun b t _ => ?_
  onward 544
  exact called fun _ _ _ _ h => h

/-- The places of the Verifier's call that are kept until it is made. -/
abbrev Kept : UInt64 → Prop := Order 2752 2224

theorem copy_off {b a n : UInt64} (k : Nat) : ∀ i : UInt64, (n - i).toNat = k → Off b Kept (Curve.copyBytes (b + 2224 + 271) a i n) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i e
    rw [Curve.copyBytes]
    split
    · rename_i l
      have low : (i &&& 255).toNat ≤ 255 := by rw [UInt64.toNat_and]; exact Nat.and_le_right
      have n2495 : (2495 : UInt64).toNat = 2495 := rfl
      have at_ : (2495 + (i &&& 255)).toNat = 2495 + (i &&& 255).toNat := plus (by omega)
      refine .bind (.read _) fun _ => .bind (off8 (o := 2495 + (i &&& 255)) ?_ (by omega) fun k d => ?_) fun _ => ih _ (e ▸ Curve.loop_step l) _ rfl
      · rw [UInt64.add_assoc b 2224 271, UInt64.add_assoc]; rfl
      · rcases d with d | rfl
        · omega
        · have : (2224 : UInt64).toNat = 2224 := rfl
          omega
    · exact .read _

theorem tail2_off {b : UInt64} : Off b Kept (Curve.tail2 arr b) := by unfold Curve.tail2; exact .bind (by besides) fun _ => by besides
theorem tail3_off {b : UInt64} : Off b Kept (Curve.tail3 arr b) := by unfold Curve.tail3; exact .bind tail2_off fun _ => by besides
theorem tail4_off {b : UInt64} : Off b Kept (Curve.tail4 arr b) := by unfold Curve.tail4; exact .bind tail3_off fun _ => by besides
theorem tail5_off {b : UInt64} : Off b Kept (Curve.tail5 arr b) := by unfold Curve.tail5; exact .bind tail4_off fun _ => by besides
theorem tail6_off {b : UInt64} : Off b Kept (Curve.tail6 arr b) := by unfold Curve.tail6; exact .bind tail5_off fun _ => by besides
theorem tail7_off {b : UInt64} : Off b Kept (Curve.tail7 arr b) := by unfold Curve.tail7; exact .bind tail6_off fun _ => by besides
theorem tail8_off {b : UInt64} : Off b Kept (Curve.tail8 arr b) := by unfold Curve.tail8; exact .bind tail7_off fun _ => by besides
theorem tail9_off {b : UInt64} : Off b Kept (Curve.tail9 arr b) := by unfold Curve.tail9; exact .bind tail8_off fun _ => by besides
theorem tail10_off {b : UInt64} : Off b Kept (Curve.tail10 arr b) := by unfold Curve.tail10; exact .bind tail9_off fun _ => by besides
theorem tail11_off {b : UInt64} : Off b Kept (Curve.tail11 arr b) := by unfold Curve.tail11; exact .bind tail10_off fun _ => by besides
theorem tail12_off {b : UInt64} : Off b Kept (Curve.tail12 arr b) := by unfold Curve.tail12; exact .bind tail11_off fun _ => by besides
theorem tail13_off {b : UInt64} : Off b Kept (Curve.tail13 arr b) := by unfold Curve.tail13; exact .bind tail12_off fun _ => by besides
theorem tail14_off {b : UInt64} : Off b Kept (Curve.tail14 arr b) := by unfold Curve.tail14; exact .bind tail13_off fun _ => by besides
theorem tail15_off {b : UInt64} : Off b Kept (Curve.tail15 arr b) := by unfold Curve.tail15; exact .bind tail14_off fun _ => by besides
theorem tail16_off {b : UInt64} : Off b Kept (Curve.tail16 arr b) := by unfold Curve.tail16; exact .bind tail15_off fun _ => by besides

theorem either {c : Prop} [Decidable c] {Q : Calls} {f g : SolanaM Unit} (x : Only Q f s) (y : Only Q g s) :
    Only Q (if c then f else g) s := by split <;> assumption

/-- One of the fifteen calls of the Verifier, which differ in the number of accounts behind the first ones. -/
theorem verifier_sends {tail : UInt64 → SolanaM Unit} {infos metas : UInt64} (calls : ∀ b, Silent (tail b)) (off : ∀ b, Off b Kept (tail b)) :
    Only (First graduationOp) (do
      let b ← stackAlloc Curve.graduationBuffer
      Curve.graduationCall arr data b
      tail b
      Curve.callVerifier arr data b infos metas) s := by
  unfold Curve.graduationCall Curve.graduationData Curve.callVerifier
  simp only [bind_assoc]
  refine taken (by decide) fun b t _ => ?_
  onward 2224
  refine behind (copy_off _ _ rfl) fun _ _ => ?_
  onward 2224
  have := calls b
  refine behind (off b) fun _ _ => ?_
  onward 2224
  exact called fun _ _ _ _ h => h

theorem graduation_sends {count : UInt64} : Only (First graduationOp) (Curve.assertGraduation arr data count) s := by
  unfold Curve.assertGraduation
  refine either ?_ ?_
  · unfold Curve.assertGraduation2
    exact verifier_sends (fun _ => by silent [Curve.tail2])
      fun _ => tail2_off
  refine either ?_ ?_
  · unfold Curve.assertGraduation3
    exact verifier_sends (fun _ => by silent [Curve.tail3, Curve.tail2])
      fun _ => tail3_off
  refine either ?_ ?_
  · unfold Curve.assertGraduation4
    exact verifier_sends (fun _ => by silent [Curve.tail4, Curve.tail3, Curve.tail2])
      fun _ => tail4_off
  refine either ?_ ?_
  · unfold Curve.assertGraduation5
    exact verifier_sends (fun _ => by silent [Curve.tail5, Curve.tail4, Curve.tail3, Curve.tail2])
      fun _ => tail5_off
  refine either ?_ ?_
  · unfold Curve.assertGraduation6
    exact verifier_sends (fun _ => by silent [Curve.tail6, Curve.tail5, Curve.tail4, Curve.tail3, Curve.tail2])
      fun _ => tail6_off
  refine either ?_ ?_
  · unfold Curve.assertGraduation7
    exact verifier_sends (fun _ => by silent [Curve.tail7, Curve.tail6, Curve.tail5, Curve.tail4, Curve.tail3, Curve.tail2])
      fun _ => tail7_off
  refine either ?_ ?_
  · unfold Curve.assertGraduation8
    exact verifier_sends (fun _ => by silent [Curve.tail8, Curve.tail7, Curve.tail6, Curve.tail5, Curve.tail4, Curve.tail3, Curve.tail2])
      fun _ => tail8_off
  refine either ?_ ?_
  · unfold Curve.assertGraduation9
    exact verifier_sends (fun _ => by silent [Curve.tail9, Curve.tail8, Curve.tail7, Curve.tail6, Curve.tail5, Curve.tail4, Curve.tail3, Curve.tail2])
      fun _ => tail9_off
  refine either ?_ ?_
  · unfold Curve.assertGraduation10
    exact verifier_sends (fun _ => by silent [Curve.tail10, Curve.tail9, Curve.tail8, Curve.tail7, Curve.tail6, Curve.tail5, Curve.tail4, Curve.tail3, Curve.tail2])
      fun _ => tail10_off
  refine either ?_ ?_
  · unfold Curve.assertGraduation11
    exact verifier_sends (fun _ => by silent [Curve.tail11, Curve.tail10, Curve.tail9, Curve.tail8, Curve.tail7, Curve.tail6, Curve.tail5, Curve.tail4, Curve.tail3, Curve.tail2])
      fun _ => tail11_off
  refine either ?_ ?_
  · unfold Curve.assertGraduation12
    exact verifier_sends (fun _ => by silent [Curve.tail12, Curve.tail11, Curve.tail10, Curve.tail9, Curve.tail8, Curve.tail7, Curve.tail6, Curve.tail5, Curve.tail4, Curve.tail3, Curve.tail2])
      fun _ => tail12_off
  refine either ?_ ?_
  · unfold Curve.assertGraduation13
    exact verifier_sends (fun _ => by silent [Curve.tail13, Curve.tail12, Curve.tail11, Curve.tail10, Curve.tail9, Curve.tail8, Curve.tail7, Curve.tail6, Curve.tail5, Curve.tail4, Curve.tail3, Curve.tail2])
      fun _ => tail13_off
  refine either ?_ ?_
  · unfold Curve.assertGraduation14
    exact verifier_sends (fun _ => by silent [Curve.tail14, Curve.tail13, Curve.tail12, Curve.tail11, Curve.tail10, Curve.tail9, Curve.tail8, Curve.tail7, Curve.tail6, Curve.tail5, Curve.tail4, Curve.tail3, Curve.tail2])
      fun _ => tail14_off
  refine either ?_ ?_
  · unfold Curve.assertGraduation15
    exact verifier_sends (fun _ => by silent [Curve.tail15, Curve.tail14, Curve.tail13, Curve.tail12, Curve.tail11, Curve.tail10, Curve.tail9, Curve.tail8, Curve.tail7, Curve.tail6, Curve.tail5, Curve.tail4, Curve.tail3, Curve.tail2])
      fun _ => tail15_off
  · unfold Curve.assertGraduation16
    exact verifier_sends (fun _ => by silent [Curve.tail16, Curve.tail15, Curve.tail14, Curve.tail13, Curve.tail12, Curve.tail11, Curve.tail10, Curve.tail9, Curve.tail8, Curve.tail7, Curve.tail6, Curve.tail5, Curve.tail4, Curve.tail3, Curve.tail2])
      fun _ => tail16_off

/-- The Register's question for the identity of a Wrapper. Its instruction lies behind its data. -/
theorem identity_sends : Only (First identityOp) (Register.assertWrapperIdentity arr ctx) s := by
  unfold Register.assertWrapperIdentity
  refine only_bind ((quiet _ _).only _) fun b _ _ => ?_
  iterate 19 refine only_bind ((quiet _ _).only _) fun _ _ _ => ?_
  refine only_bind ((quiet _ _).only _) fun _ x h1 => only_bind ((quiet _ _).only _) fun key y h2 =>
    only_bind ((quiet _ _).only _) fun _ z h3 => only_bind (only_call ?_) fun _ _ _ => (quiet _ _).only _
  have same : y = x := by
    obtain ⟨_, _, h4, h5⟩ := bind_ok.mp h2
    rw [(pure_ok.mp h5).2, (load64_ok.mp h4).2]
  have put : x.mem (b + 47) = 1 := by rw [store8_ok.mp h1]; simp [SvmState.writeU8]
  have keep : Off b (· = 47) (writeInstruction (b + 80) key b 0 (b + 47) 33) := by
    have far {o : UInt64} (l : 80 ≤ o.toNat) : ∀ k : UInt64, k = 47 → k.toNat < o.toNat ∨ o.toNat + 8 ≤ k.toNat := fun k e => .inl (by
      rw [e]; exact Nat.lt_of_lt_of_le (by decide) l)
    unfold writeInstruction
    exact .bind (off64 (o := 80) (UInt64.add_zero _) (by decide) (far (by decide))) fun _ => .bind (off64 (o := 88) (by rw [UInt64.add_assoc]; rfl) (by decide) (far (by decide))) fun _ =>
      .bind (off64 (o := 96) (by rw [UInt64.add_assoc]; rfl) (by decide) (far (by decide))) fun _ =>
      .bind (off64 (o := 104) (by rw [UInt64.add_assoc]; rfl) (by decide) (far (by decide))) fun _ =>
      off64 (o := 112) (by rw [UInt64.add_assoc]; rfl) (by decide) (far (by decide))
  have place : z.readU64 (b + 80 + 24) = b + 47 := by
    steps [CPI.writeInstruction] at h3
    subst h3
    rw [get_other (by decide) (by decide), SvmState.readU64_writeU64_same]
  have some : z.readU64 (b + 80 + 32) = 33 := by
    steps [CPI.writeInstruction] at h3
    subst h3
    rw [SvmState.readU64_writeU64_same]
  refine ⟨show z.readU64 (b + 80 + 32) ≠ 0 by rw [some]; decide, ?_⟩
  show z.mem (z.readU64 (b + 80 + 24)) = 1
  rw [place, keep.keeps _ _ _ h3 47 rfl, same, put]
end

/-! ### Both sides of each call -/

section
variable {s : SvmState} {arr data ctx input list : UInt64}

/-- **The handover.** The byte that the Wrapper's call needs is the one for which the Curve runs its handover. -/
theorem handover_order : Only (First handoverOp) (Wrapper.callHandover ctx arr) s ∧
    Loader.Curve.dispatch input list handoverOp = Curve.runHandover input list :=
  ⟨handover_sends fun _ _ _ _ _ _ h => h, rfl⟩

/-- **The end of a handover**: the Curve asks the Verifier for its judgement and the Register for the record. -/
theorem graduation_order {count : UInt64} : Only (First graduationOp) (Curve.assertGraduation arr data count) s ∧
    Loader.Verifier.dispatch input graduationOp = Verifier.runGraduation input := ⟨graduation_sends, rfl⟩
theorem commit_order : Only (First commitOp) (Curve.commitGraduation arr data) s ∧
    Loader.Register.dispatch input list commitOp = Register.runMarket input list commitOp := ⟨commit_sends, rfl⟩
/-- **What the Wrapper asks Core for**: to reserve and start a market, and to move the money of a pool. Core's table has the entry
    that is meant behind each of these bytes. -/
theorem create_market_order {keys most c : UInt64} : Only (First IxOp.createMarket) (Wrapper.callCreateMarket arr keys most c) s ∧
    (IxOp.createMarket, Core.Impl.CreateMarket.createEntry) ∈ Core.rows := ⟨create_market_sends fun _ _ _ _ _ _ h => h, by simp [Core.rows]⟩
theorem init_portfolio_order : Only (First IxOp.initPortfolio) (Wrapper.callInitPortfolio ctx arr) s ∧
    (IxOp.initPortfolio, Core.Impl.NewPortfolio.initEntry) ∈ Core.rows := ⟨init_portfolio_sends fun _ _ _ _ _ _ h => h, by simp [Core.rows]⟩
theorem bind_matcher_order : Only (First IxOp.setPortfolioMatcher) (Wrapper.callBindMatcher ctx arr) s ∧
    (IxOp.setPortfolioMatcher, Core.Impl.SetMatcher.setMatcherEntry) ∈ Core.rows := ⟨bind_matcher_sends fun _ _ _ _ _ _ h => h, by simp [Core.rows]⟩
theorem deposit_buffer_order {target source amount : UInt64} : Only (First IxOp.depositBuffer) (Wrapper.callDeposit ctx target source IxOp.depositBuffer amount) s ∧
    (IxOp.depositBuffer, Core.Impl.Deposit.bufferEntry) ∈ Core.rows := ⟨deposit_sends fun _ _ _ _ _ _ _ _ _ _ h => h, by simp [Core.rows]⟩
theorem deposit_capital_order {target source amount : UInt64} : Only (First IxOp.depositCollateral) (Wrapper.callDeposit ctx target source IxOp.depositCollateral amount) s ∧
    (IxOp.depositCollateral, Core.Impl.Deposit.collateralEntry) ∈ Core.rows := ⟨deposit_sends fun _ _ _ _ _ _ _ _ _ _ h => h, by simp [Core.rows]⟩
theorem deposit_order {block tokens amount : UInt64} : Only (First IxOp.depositCollateral) (Wrapper.moveCollateral block tokens 6 amount) s ∧
    (IxOp.depositCollateral, Core.Impl.Deposit.collateralEntry) ∈ Core.rows := ⟨collateral_sends fun _ _ _ _ _ _ h => h, by simp [Core.rows]⟩
theorem withdraw_order {block tokens amount : UInt64} : Only (First IxOp.withdrawCollateral) (Wrapper.moveCollateral block tokens 7 amount) s ∧
    (IxOp.withdrawCollateral, Core.Impl.Withdraw.withdrawEntry) ∈ Core.rows := ⟨collateral_sends fun _ _ _ _ _ _ h => h, by simp [Core.rows]⟩
theorem withdraw_positioned_order {block tokens amount : UInt64} : Only (First IxOp.withdrawCollateral) (Wrapper.withdrawPositioned block tokens amount) s ∧
    (IxOp.withdrawCollateral, Core.Impl.Withdraw.withdrawEntry) ∈ Core.rows := ⟨positioned_sends fun _ _ _ _ _ _ h => h, by simp [Core.rows]⟩
theorem refresh_order {block : UInt64} : Only (First IxOp.refreshLeg) (Wrapper.callRefresh block) s ∧
    (IxOp.refreshLeg, Core.Impl.PortfolioProgram.refresh.entry) ∈ Core.rows := ⟨refresh_sends fun _ _ _ _ _ _ h => h, by simp [Core.rows]⟩
theorem claim_resolved_order {block place : UInt64} : Only (First IxOp.claimResolved) (Wrapper.claimResolved block place) s ∧
    (IxOp.claimResolved, Core.Impl.Claim.claimEntry) ∈ Core.rows := ⟨claim_resolved_sends fun _ _ _ _ _ _ h => h, by simp [Core.rows]⟩
theorem claim_reward_order {block amount : UInt64} : Only (First IxOp.claimReward) (Wrapper.claimReward block amount) s ∧
    (IxOp.claimReward, Core.Impl.ClaimReward.claimEntry) ∈ Core.rows := ⟨claim_reward_sends fun _ _ _ _ _ _ h => h, by simp [Core.rows]⟩
theorem withdraw_buffer_order {block amount : UInt64} : Only (First IxOp.withdrawBuffer) (Wrapper.withdrawBuffer block amount) s ∧
    (IxOp.withdrawBuffer, Core.Impl.PotPayout.bufferEntry) ∈ Core.rows := ⟨withdraw_buffer_sends fun _ _ _ _ _ _ h => h, by simp [Core.rows]⟩

/-- The table of the price adapter, which reads the first byte of the data. -/
theorem adapter_table : Oracle.Adapter.dispatch input = (do
    let (_, _, ix, _) ← Input.parseIxOnly input
    SolanaM.require (ix.len >= 1) Err.invalidInstructionData
    let op ← loadU8 ix.ptr 0
    CheckedDispatch.selectOp [(adapterInitOp, Oracle.Adapter.init), (adapterCrankOp, Oracle.crankAdapter),
      (adapterRecordOp, Oracle.Adapter.record)] PErr.invalidInstruction op input) := rfl

/-- **What the Wrapper asks the price adapter for.** `adapter_table` has the other side of the three. -/
theorem init_adapter_order : Only (First adapterInitOp) (Wrapper.callInitAdapter ctx arr) s := init_adapter_sends fun _ _ _ _ _ _ h => h
theorem crank_order : Only (First adapterCrankOp) (Wrapper.callCrank arr) s := crank_sends fun _ _ _ _ _ _ h => h
theorem new_round_order {market : UInt64} : Only (First adapterCrankOp) (newRound arr market) s := new_round_sends fun _ _ _ _ _ _ h => h
theorem record_order : Only (First adapterRecordOp) (Wrapper.callRecord arr) s := record_sends fun _ _ _ _ _ _ h => h

/-- **The Matcher's record** is made by the operation of this byte; `init_order` in MatcherListed.lean is the other side. -/
theorem init_matcher_order {values : UInt64} : Only (First 0) (Wrapper.callInitMatcher ctx arr values) s :=
  init_matcher_sends fun _ _ _ _ _ _ h => h

/-- **The opening of a curve** reserves the mint in the Register. -/
theorem reserve_order : Only (First reserveOp) (Curve.reserveSlot arr data) s ∧
    Loader.Register.dispatch input list reserveOp = Register.runMarket input list reserveOp := ⟨reserve_sends, rfl⟩

/-- **The Register's questions**: to the Verifier about a release, a resolved market and an emptied pool, to the Wrapper about its
    identity. -/
theorem release_order : Only (First releaseOp) (Register.assertRelease arr ctx) s ∧
    Loader.Verifier.dispatch input releaseOp = Verifier.runRelease input := ⟨release_sends, rfl⟩
theorem resolved_order : Only (First resolvedOp) (Register.assertResolved arr) s ∧
    Loader.Verifier.dispatch input resolvedOp = Verifier.runResolved input := ⟨resolved_sends, rfl⟩
theorem emptied_order : Only (First emptiedOp) (Register.assertEmptied arr) s ∧
    Loader.Verifier.dispatch input emptiedOp = Verifier.runEmptied input := ⟨emptied_sends, rfl⟩
theorem identity_order : Only (First identityOp) (Register.assertWrapperIdentity arr ctx) s ∧
    Loader.Wrapper.dispatch input identityOp = Wrapper.runIdentity input := ⟨identity_sends, rfl⟩
end

end PerpUpG0004.SentOrders
