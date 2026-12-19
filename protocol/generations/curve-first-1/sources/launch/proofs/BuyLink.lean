/-
  SPDX-License-Identifier: Apache-2.0
  The purchase, level (S): a statement about `buyCore` of Launch.lean, the function both buy forms
  (`handleBuy`, `handleBuyWithEvidence`) call first, under lean-svm 3a065765 source semantics. Not about the
  compiled ELF. The CPI handler is arbitrary; the escrow and supply values after the three token CPIs come from
  the program's own post-call guard. Assumptions: `StackOk`, `Layout` (as in Sell.lean).

  Not covered here: what `handleBuy` does after `buyCore` (the freeze at the target). It re-reads the curve
  pointer from its account array after the CPIs; that the token CPIs leave the caller's stack frame unchanged is
  not proved (see README, "not proved").
-/
import PerpUpCurveFirst.LaunchProofs.Arith

set_option synthInstance.maxSize 4096

namespace PerpUpCurveFirst.LaunchProofs.BuyLink

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel PerpUpCurveFirst.Launch PerpUpCurveFirst.LaunchTerms
open PerpUpCurveFirst.LaunchProofs.Arith

/-- Values `buyCore` reads from the entry state (account array: 0 buyer, 1 curve, 2 share mint, 5 escrow;
    data `[1, amount, minimumShares]`). -/
structure View where
  buyer : Ptr
  curve : Ptr
  mint : Ptr
  escrow : Ptr
  amount : UInt64
  minimum : UInt64
  reserve : UInt64
  vq : UInt64
  vs : UInt64
  supply : UInt64
  escrowBal : UInt64

def view (s : SvmState) (arr data : Ptr) : View where
  buyer := s.readU64 (arr + 0)
  curve := s.readU64 (arr + 8)
  mint := s.readU64 (arr + 16)
  escrow := s.readU64 (arr + 40)
  amount := s.readU64 (data + 1)
  minimum := s.readU64 (data + 9)
  reserve := s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_RESERVE)
  vq := s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_VQUOTE)
  vs := s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_VSHARES)
  supply := s.readU64 (s.readU64 (arr + 16) + (ABI.accDataOffset + 36))
  escrowBal := s.readU64 (s.readU64 (arr + 40) + (ABI.accDataOffset + 64))

/-- Runtime layout facts the theorem assumes. -/
structure Layout (s : SvmState) (arr data : Ptr) : Prop where
  curve : InInput (AccountView.dataPtr (s.readU64 (arr + 8))) 288
  ixData : InInput data 17
  supply : InInput (s.readU64 (arr + 16) + (ABI.accDataOffset + 36)) 8
  escrow : InInput (s.readU64 (arr + 40) + (ABI.accDataOffset + 64)) 8
  supplyApart : spansDisjoint (AccountView.dataPtr (s.readU64 (arr + 8))) 288
    (s.readU64 (arr + 16) + (ABI.accDataOffset + 36)) 8
  escrowApart : spansDisjoint (AccountView.dataPtr (s.readU64 (arr + 8))) 288
    (s.readU64 (arr + 40) + (ABI.accDataOffset + 64)) 8

/-- The outcome of a successful purchase. Escrow and supply after the CPIs are stated as the program checks them,
    in wrapping `UInt64` addition (the program does not check these sums for overflow). It relates tracked fields
    and guards to the arithmetic definitions; fee delivery and buyer credits are not specified. -/
def Outcome (s t : SvmState) (arr data : Ptr) (o : UInt64) : Prop :=
  let v := view s arr data
  let c := AccountView.dataPtr v.curve
  let sp := buySpend v.amount.toNat v.reserve.toNat
  let out := buyOutput sp v.vq.toNat v.vs.toNat
  s.readU8 (v.buyer + ABI.accIsSignerOffset) ≠ 0 ∧ s.readU8 (c + OFF_PHASE) = PHASE_OPEN ∧
  v.reserve.toNat < 500000000 ∧ 0 < sp ∧ 0 < out ∧ out < v.vs.toNat ∧ v.minimum.toNat ≤ out ∧
  sp + buyFee sp ≤ v.amount.toNat ∧ v.reserve.toNat ≤ v.escrowBal.toNat ∧ v.vq.toNat + sp < 2 ^ 64 ∧
  o.toNat = out ∧
  (t.readU64 (c + OFF_RESERVE)).toNat = v.reserve.toNat + sp ∧
  (t.readU64 (c + OFF_VQUOTE)).toNat = v.vq.toNat + sp ∧
  (t.readU64 (c + OFF_VSHARES)).toNat = v.vs.toNat - out ∧
  t.readU64 (v.escrow + (ABI.accDataOffset + 64)) = v.escrowBal + UInt64.ofNat sp ∧
  t.readU64 (v.mint + (ABI.accDataOffset + 36)) = v.supply + o

theorem toNat_min (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
  rw [UInt64.min_def, Nat.min_def]; split <;> split <;> simp_all [UInt64.le_iff_toNat_le] <;> omega

/-- **Purchase, handler level (S).** Every successful run of `buyCore`: the buyer signed, the curve was Open below
    the target; the net spend is `Arith.buySpend` (budget after the 95 bps fee, capped at the remaining amount),
    the shares minted are `Arith.buyOutput` (positive, below the virtual shares, at least the slippage minimum),
    the fee is `Arith.buyFee`; afterwards reserve and virtual quote rose by the spend, virtual shares fell by
    the shares minted, and escrow and supply moved as the program's post-call guard requires. -/
theorem buyCore_spec {arr data program dest : Ptr} {s t : SvmState} {o : UInt64} (hS : StackOk s)
    (hL : Layout s arr data) (run : (launch% buyCore) arr data program dest s = .ok o t) :
    Outcome s t arr data o := by
  have room : MathSpecs.StackRoom s 8 := ⟨by have := hS.1; omega, hS.2⟩
  launch_unfold buyCore at run
  launch_flatten at run
  obtain ⟨hsig, c, hc, _, -, hphase, hres, bud, s1, hbud, hsp0, hov1, -, out, s2, hout, hg, fee, s3, hfee,
    hov2, -, hamt, hesc, _, s4, -, _, s5, -, _, u, -, hpost, rfl, rfl⟩ := run
  obtain ⟨-, rfl, -, -⟩ := loadCurve_spec hc
  obtain ⟨hbudv, -, hag1, hst1⟩ := mulDiv64_run room hbud
  have room1 : MathSpecs.StackRoom s1 8 := ⟨by have := hS.1; have := hst1.1; omega,
    by have := hS.2; have := hst1.2; omega⟩
  obtain ⟨houtv, -, hag2, hst2⟩ := mulDiv64_run room1 hout
  have room2 : MathSpecs.StackRoom s2 8 := ⟨by have := hS.1; have := hst1.1; have := hst2.1; omega,
    by have := hS.2; have := hst1.2; have := hst2.2; omega⟩
  obtain ⟨hfeev, -, hag3, -⟩ := mulDiv64Ceil_run room2 hfee
  have hag := hag3.trans (hag2.trans hag1)
  have hcur := hL.curve
  have hvq : s1.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_VQUOTE) =
      s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_VQUOTE) :=
    hag1.readU64 (by simpa using hcur.sub 112 8 (by decide) (by decide))
  have hvs : s1.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_VSHARES) =
      s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_VSHARES) :=
    hag1.readU64 (by simpa using hcur.sub 120 8 (by decide) (by decide))
  have hE : s3.readU64 (s.readU64 (arr + 40) + (ABI.accDataOffset + 64)) =
      s.readU64 (s.readU64 (arr + 40) + (ABI.accDataOffset + 64)) := hag.readU64 hL.escrow
  have hM : s3.readU64 (s.readU64 (arr + 16) + (ABI.accDataOffset + 36)) =
      s.readU64 (s.readU64 (arr + 16) + (ABI.accDataOffset + 36)) := hag.readU64 hL.supply
  simp only [hvq, hvs] at hov1 houtv hg hfeev
  simp only [hE, hM] at hpost hesc
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq,
    UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ge_iff_le, gt_iff_lt, UInt64.toNat_zero]
    at hsig hphase hres hsp0 hg hamt hesc hpost
  obtain ⟨hpE, hpM⟩ := hpost
  have kT : TARGET_NET.toNat = 500000000 := by decide
  have kB : BPS.toNat = 10000 := by decide
  have kBF : (BPS + CURVE_FEE_BPS).toNat = 10095 := by decide
  have kF : CURVE_FEE_BPS.toNat = 95 := by decide
  rw [kB, kBF] at hbudv
  rw [kF, kB] at hfeev
  rw [kT] at hres
  have hsub : (TARGET_NET - s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_RESERVE)).toNat =
      500000000 - (s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_RESERVE)).toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), kT]
  have hsp : (min bud (TARGET_NET - s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_RESERVE))).toNat =
      buySpend (s.readU64 (data + 1)).toNat
        (s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_RESERVE)).toNat := by
    rw [toNat_min, hsub, hbudv]; rfl
  rw [u64_add_toNat_noWrap hov1] at houtv
  rw [u64_add_toNat_noWrap hov2] at hamt
  simp only [hsp] at hsp0 houtv hfeev hamt
  have hov1x := hov1
  simp only [hsp] at hov1x
  have hfeeEq : fee.toNat = buyFee (buySpend (s.readU64 (data + 1)).toNat
      (s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_RESERVE)).toNat) := by
    rw [hfeev]; unfold buyFee; omega
  rw [hfeeEq] at hamt
  obtain ⟨hV1, hV2, hV3, hframe⟩ := curveStoresBuy_read (u := u)
    (v1 := s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_VQUOTE) +
      min bud (TARGET_NET - s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_RESERVE)))
    (v2 := s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_VSHARES) - o)
    (v3 := s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_RESERVE) +
      min bud (TARGET_NET - s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_RESERVE))) hL.curve
  simp only [Outcome, view]
  rw [hvq, hvs]
  have houtB : o.toNat = buyOutput (buySpend (s.readU64 (data + 1)).toNat
      (s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_RESERVE)).toNat)
      (s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_VQUOTE)).toNat
      (s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_VSHARES)).toNat := houtv
  have hspLe := buy_reserve_le_target (s.readU64 (data + 1)).toNat
    (s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_RESERVE)).toNat hres
  refine ⟨hsig, hphase, hres, hsp0, ?_, ?_, ?_, ?_, hesc, hov1x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← houtB]; exact hg.1.1
  · rw [← houtB]; exact hg.1.2
  · rw [← houtB]; exact hg.2
  · exact hamt
  · exact houtB
  · rw [hV3, u64_add_toNat_noWrap (by rw [hsp]; omega), hsp]
  · rw [hV1, u64_add_toNat_noWrap hov1, hsp]
  · rw [hV2, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hg.1.2)), houtB]
  · rw [hframe _ (by have := hL.escrow.2; omega) hL.escrowApart, hpE]
    have hm : min bud (TARGET_NET - s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_RESERVE)) =
        UInt64.ofNat (buySpend (s.readU64 (data + 1)).toNat
          (s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_RESERVE)).toNat) :=
      UInt64.toNat_inj.mp (by rw [hsp]; simp; omega)
    rw [hm]
  · rw [hframe _ (by have := hL.supply.2; omega) hL.supplyApart, hpM]

end PerpUpCurveFirst.LaunchProofs.BuyLink
