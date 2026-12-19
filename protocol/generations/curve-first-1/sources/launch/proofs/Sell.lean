/-
  SPDX-License-Identifier: Apache-2.0
  Handler-level specification of Sell (opcode 3), level (S): a statement about `handleSell` of Launch.lean, the
  function `runSell` calls after the dispatcher selects opcode 3 (the composition with `entrypoint` is
  `Dispatch.lean`), under lean-svm 3a065765 source semantics. Not about the compiled ELF.

  The CPI handler of the state is arbitrary: the three token CPIs (Burn, and up to two TransferChecked) may do
  anything the lean-svm CPI semantics allows. What the theorem concludes about balances after those CPIs comes
  from the program's own post-call guard (escrow balance and share supply re-read and compared), not from a model
  of the Token program.

  Assumptions, stated as hypotheses: `StackOk` (stack pointer in the stack region) and `Layout` (the curve data,
  instruction data, share supply and escrow balance lie in the input region, and the two token fields do not
  overlap the curve data). Both hold for the loader's serialized input; neither is proved here.
-/
import PerpUpCurveFirst.LaunchProofs.Arith

set_option synthInstance.maxSize 4096

namespace PerpUpCurveFirst.LaunchProofs.Sell

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel PerpUpCurveFirst.Launch PerpUpCurveFirst.LaunchTerms
open PerpUpCurveFirst.LaunchProofs.Arith

/-- The values `handleSell` reads from the entry state `s`, its account array `arr` (Launch.lean: 0 seller,
    1 curve, 2 share mint, 5 escrow) and its instruction data `data` (`[3, shares, minimumQuote, flags]`). -/
structure View where
  seller : Ptr
  curve : Ptr
  mint : Ptr
  escrow : Ptr
  amount : UInt64
  minimum : UInt64
  flags : UInt8
  reserve : UInt64
  vq : UInt64
  vs : UInt64
  supply : UInt64
  escrowBal : UInt64

/-- Reads of the entry state, at the addresses `handleSell` reads them. -/
def view (s : SvmState) (arr data : Ptr) : View where
  seller := s.readU64 (arr + 0)
  curve := s.readU64 (arr + 8)
  mint := s.readU64 (arr + 16)
  escrow := s.readU64 (arr + 40)
  amount := s.readU64 (data + 1)
  minimum := s.readU64 (data + 9)
  flags := s.readU8 (data + 17)
  reserve := s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_RESERVE)
  vq := s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_VQUOTE)
  vs := s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_VSHARES)
  supply := s.readU64 (s.readU64 (arr + 16) + (ABI.accDataOffset + 36))
  escrowBal := s.readU64 (s.readU64 (arr + 40) + (ABI.accDataOffset + 64))

/-- Runtime layout facts the theorem assumes (see the file header). -/
structure Layout (s : SvmState) (arr data : Ptr) : Prop where
  curve : InInput (AccountView.dataPtr (s.readU64 (arr + 8))) 288
  ixData : InInput data 18
  supply : InInput (s.readU64 (arr + 16) + (ABI.accDataOffset + 36)) 8
  escrow : InInput (s.readU64 (arr + 40) + (ABI.accDataOffset + 64)) 8
  supplyApart : spansDisjoint (AccountView.dataPtr (s.readU64 (arr + 8))) 288
    (s.readU64 (arr + 16) + (ABI.accDataOffset + 36)) 8
  escrowApart : spansDisjoint (AccountView.dataPtr (s.readU64 (arr + 8))) 288
    (s.readU64 (arr + 40) + (ABI.accDataOffset + 64)) 8

/-- The outcome of a successful Sell: the guards that held in the entry state `s` and the curve, escrow and
    supply values in the final state `t`, all in terms of `Arith.sellOutput`, `Arith.sellNet`. It relates tracked
    fields and guards to the arithmetic definitions; fee delivery and seller credits are not specified. -/
def Outcome (s t : SvmState) (arr data : Ptr) : Prop :=
  let v := view s arr data
  let c := AccountView.dataPtr v.curve
  let out := sellOutput v.amount.toNat v.supply.toNat v.reserve.toNat v.vq.toNat v.vs.toNat
  s.readU8 (v.seller + ABI.accIsSignerOffset) ≠ 0 ∧ s.readU8 (c + OFF_PHASE) = PHASE_OPEN ∧
  0 < v.amount.toNat ∧ v.amount.toNat ≤ v.supply.toNat ∧
  out ≤ v.reserve.toNat ∧ out ≤ v.vq.toNat ∧ v.vs.toNat + v.amount.toNat < 2 ^ 64 ∧
  v.flags ≤ CLAIM_FLAG_ACCEPT_ZERO ∧ (0 < sellNet out ∨ v.flags = CLAIM_FLAG_ACCEPT_ZERO) ∧
  v.minimum.toNat ≤ sellNet out ∧ v.reserve.toNat ≤ v.escrowBal.toNat ∧
  (t.readU64 (c + OFF_RESERVE)).toNat = v.reserve.toNat - out ∧
  (t.readU64 (c + OFF_VQUOTE)).toNat = v.vq.toNat - out ∧
  (t.readU64 (c + OFF_VSHARES)).toNat = v.vs.toNat + v.amount.toNat ∧
  (t.readU64 (v.escrow + (ABI.accDataOffset + 64))).toNat = v.escrowBal.toNat - out ∧
  (t.readU64 (v.mint + (ABI.accDataOffset + 36))).toNat = v.supply.toNat - v.amount.toNat

theorem toNat_min (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
  rw [UInt64.min_def, Nat.min_def]; split <;> split <;> simp_all [UInt64.le_iff_toNat_le] <;> omega

/-- The fee expression of `handleSell` is `Arith.sellFee`. -/
theorem fee_toNat (out nf : UInt64) (h : nf.toNat = sellNominalFee out.toNat) :
    (if out > 0 then min nf (out - 1) else 0).toNat = sellFee out.toNat := by
  unfold sellFee
  by_cases hp : out > 0
  · have hp' : 0 < out.toNat := UInt64.lt_iff_toNat_lt.mp hp
    simp only [hp, hp', ↓reduceIte, toNat_min, h]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
    simp
  · have hp' : ¬ 0 < out.toNat := fun x => hp (UInt64.lt_iff_toNat_lt.mpr x)
    simp [hp, hp']

/-- The net expression of `handleSell` is `Arith.sellNet`. -/
theorem net_toNat (out nf : UInt64) (h : nf.toNat = sellNominalFee out.toNat) :
    (out - if out > 0 then min nf (out - 1) else 0).toNat = sellNet out.toNat := by
  have hf := fee_toNat out nf h
  unfold sellNet
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
    rw [hf]; unfold sellFee; split <;> omega)), hf]

/-- Assembles the outcome from the facts of one successful path (both output branches and all four transfer
    combinations end here). -/
theorem finish {s s1 u t : SvmState} {arr data : Ptr} (hL : Layout s arr data) (hag : AgreeAbove s1 s)
    (out nf : UInt64)
    (hsig : (s.readU8 (s.readU64 (arr + 0) + ABI.accIsSignerOffset) != 0) = true)
    (hphase : (s.readU8 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_PHASE) == PHASE_OPEN) = true)
    (hamt : (decide (s.readU64 (data + 1) > 0) &&
      decide (s.readU64 (data + 1) ≤ s.readU64 (s.readU64 (arr + 16) + (ABI.accDataOffset + 36)))) = true)
    (hout : out.toNat = sellOutput (view s arr data).amount.toNat (view s arr data).supply.toNat
      (view s arr data).reserve.toNat (view s arr data).vq.toNat (view s arr data).vs.toNat)
    (hg1 : (decide (out ≤ s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_RESERVE)) &&
      decide (out ≤ s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_VQUOTE))) = true)
    (hnf : nf.toNat = sellNominalFee out.toNat)
    (hflag : decide (s1.readU8 (data + 17) ≤ CLAIM_FLAG_ACCEPT_ZERO) = true)
    (hdust : (decide ((out - if out > 0 then min nf (out - 1) else 0) > 0) ||
      s1.readU8 (data + 17) == CLAIM_FLAG_ACCEPT_ZERO) = true)
    (hmin : decide ((out - if out > 0 then min nf (out - 1) else 0) ≥ s.readU64 (data + 9)) = true)
    (hesc : decide (s1.readU64 (s.readU64 (arr + 40) + (ABI.accDataOffset + 64)) ≥
      s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_RESERVE)) = true)
    (hG : (u.readU64 (s.readU64 (arr + 40) + (ABI.accDataOffset + 64)) ==
        s1.readU64 (s.readU64 (arr + 40) + (ABI.accDataOffset + 64)) - out &&
      u.readU64 (s.readU64 (arr + 16) + (ABI.accDataOffset + 36)) ==
        s.readU64 (s.readU64 (arr + 16) + (ABI.accDataOffset + 36)) - s.readU64 (data + 1)) = true)
    (hO : (s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_VSHARES)).toNat +
      (s.readU64 (data + 1)).toNat < 2 ^ 64)
    (ht : t = ((u.writeU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_RESERVE)
        (s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_RESERVE) - out)).writeU64
        (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_VQUOTE)
        (s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_VQUOTE) - out)).writeU64
        (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_VSHARES)
        (s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_VSHARES) + s.readU64 (data + 1))) :
    Outcome s t arr data := by
  have hflag1 : s1.readU8 (data + 17) = s.readU8 (data + 17) :=
    hag.readU8 (by simpa using hL.ixData.sub 17 1 (by decide) (by decide))
  have hesc1 : s1.readU64 (s.readU64 (arr + 40) + (ABI.accDataOffset + 64)) =
      s.readU64 (s.readU64 (arr + 40) + (ABI.accDataOffset + 64)) := hag.readU64 hL.escrow
  rw [hflag1] at hflag hdust
  rw [hesc1] at hesc hG
  obtain ⟨hR, hVQ, hVS, hframe⟩ := curveStores_read (u := u)
    (v1 := s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_RESERVE) - out)
    (v2 := s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_VQUOTE) - out)
    (v3 := s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_VSHARES) + s.readU64 (data + 1)) hL.curve
  subst ht
  have hnet := net_toNat out nf hnf
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq, Bool.or_eq_true,
    UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ge_iff_le, gt_iff_lt, UInt64.toNat_zero] at hsig hphase hamt hg1 hflag hdust hmin hesc hG hnet
  rw [hnet] at hdust hmin
  simp only [Outcome, view] at hout ⊢
  rw [← hout]
  obtain ⟨hGe, hGm⟩ := hG
  have hsupNat := hamt.2
  refine ⟨hsig, hphase, hamt.1, hamt.2, hg1.1, hg1.2, hO, hflag, ?_, hmin, hesc, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hdust with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr h
  · rw [hR, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hg1.1)]
  · rw [hVQ, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hg1.2)]
  · rw [hVS, u64_add_toNat_noWrap hO]
  · rw [hframe _ (by have := hL.escrow.2; omega) hL.escrowApart, hGe,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_trans hg1.1 hesc))]
  · rw [hframe _ (by have := hL.supply.2; omega) hL.supplyApart, hGm,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hamt.2)]

theorem nominal_eq (out : UInt64) :
    (out.toNat * CURVE_FEE_BPS.toNat + BPS.toNat - 1) / BPS.toNat = sellNominalFee out.toNat := by
  have h1 : CURVE_FEE_BPS.toNat = 95 := by decide
  have h2 : BPS.toNat = 10000 := by decide
  unfold sellNominalFee; rw [h1, h2]; omega

/-- **Sell, handler level (S).** Every successful run of `handleSell` from a state with the stated layout:
    the seller signed, the curve was Open, `0 < amount ≤ supply`; the gross output is `Arith.sellOutput` (the whole
    reserve for the last outstanding share, else the floor formula); the dust rule held (net payout positive, or
    flag bit 0 set); the slippage minimum held; and afterwards the reserve and virtual quote fell by exactly the
    output, the virtual shares rose by the amount, the escrow balance fell by exactly the output and the share
    supply by exactly the amount. -/
theorem handleSell_spec {arr data program : Ptr} {s t : SvmState} (hS : StackOk s) (hL : Layout s arr data)
    (run : (launch% handleSell) arr data program s = .ok () t) : Outcome s t arr data := by
  have room : MathSpecs.StackRoom s 8 := ⟨by have := hS.1; omega, hS.2⟩
  launch_unfold handleSell at run
  launch_flatten at run
  obtain ⟨hsig, c, hc, _, -, hphase, hamt, run⟩ := run
  obtain ⟨-, rfl, -, -⟩ := loadCurve_spec hc
  rcases run with ⟨hlast, run⟩ | ⟨hlast, run⟩
  · obtain ⟨hg1, nf, s1, hnf, hflag, hdust, hmin, hesc, _, s2, -, tail⟩ := run
    obtain ⟨hnfv, -, hag, -⟩ := mulDiv64Ceil_run room hnf
    rw [nominal_eq] at hnfv
    have hout : (s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_RESERVE)).toNat =
        sellOutput (view s arr data).amount.toNat (view s arr data).supply.toNat
          (view s arr data).reserve.toNat (view s arr data).vq.toNat (view s arr data).vs.toNat := by
      simp only [beq_iff_eq] at hlast
      simp [sellOutput, view, hlast]
    rcases tail with ⟨-, _, _, -, ⟨-, _, _, -, hG, hO, -, ht⟩ | ⟨-, hG, hO, -, ht⟩⟩ |
        ⟨-, ⟨-, _, _, -, hG, hO, -, ht⟩ | ⟨-, hG, hO, -, ht⟩⟩ <;>
      exact finish hL hag _ nf hsig hphase hamt hout hg1 hnfv hflag hdust hmin hesc hG hO ht
  · obtain ⟨hov0, -, out, s0, hout0, hg1, nf, s1, hnf, hflag, hdust, hmin, hesc, _, s2, -, tail⟩ := run
    obtain ⟨houtv, -, hag0, hstep⟩ := mulDiv64_run room hout0
    have room1 : MathSpecs.StackRoom s0 8 := ⟨by have := hS.1; have := hstep.1; omega,
      by have := hS.2; have := hstep.2; omega⟩
    obtain ⟨hnfv, -, hag1, -⟩ := mulDiv64Ceil_run room1 hnf
    rw [nominal_eq] at hnfv
    have hout : out.toNat =
        sellOutput (view s arr data).amount.toNat (view s arr data).supply.toNat
          (view s arr data).reserve.toNat (view s arr data).vq.toNat (view s arr data).vs.toNat := by
      have hne : (s.readU64 (data + 1)).toNat ≠
          (s.readU64 (s.readU64 (arr + 16) + (ABI.accDataOffset + 36))).toNat := fun h =>
        hlast (by simp [UInt64.toNat_inj.mp h])
      rw [houtv, u64_add_toNat_noWrap hov0]
      simp [sellOutput, view, hne]
    rcases tail with ⟨-, _, _, -, ⟨-, _, _, -, hG, hO, -, ht⟩ | ⟨-, hG, hO, -, ht⟩⟩ |
        ⟨-, ⟨-, _, _, -, hG, hO, -, ht⟩ | ⟨-, hG, hO, -, ht⟩⟩ <;>
      exact finish hL (hag1.trans hag0) out nf hsig hphase hamt hout hg1 hnfv hflag hdust hmin hesc hG hO ht

end PerpUpCurveFirst.LaunchProofs.Sell

