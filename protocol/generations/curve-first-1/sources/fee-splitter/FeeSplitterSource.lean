/-
  SPDX-License-Identifier: Apache-2.0
  Source-semantics proofs for the curve-first-1 trading-fee splitter: statements about the Lean definitions in
  FeeSplitter.lean (`payOut`, `crank`) as executed by lean-svm's `SolanaM` semantics at the pinned commit.
  Checked by build.sh.

  What the statements quantify over: every `SvmState`, hence every `cpiHandler` (the callee semantics of Core and
  of SPL Token are arbitrary, not modelled), every account layout in memory and every sysvar value. Conclusions
  about balances come from the program's own reads and checks, not from a callee model.
  What they do not cover: the compiled ELF (the lean-svm compiler is not verified), Agave's real runtime beyond
  lean-svm's `sysInvokeSignedC` model, and any statement about Core's or SPL Token's behaviour.
  The `∃ s₁ s₂ s₃` in `payOut_spec` are the states between the program's calls; each is fixed by an equation
  that runs the program's own sub-call from the previous state, so none can be chosen freely.
-/
import PerpUpCurveFirst.FeeSplitterProofs

namespace PerpUpCurveFirst.FeeSplitterSource

open LeanSVM LeanSVM.CPI Percolator
open PerpUpCurveFirst.FeeSplitter PerpUpCurveFirst.FeeSplitterProofs

namespace Step

/-- A successful bind is a successful first step followed by a successful continuation. -/
theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {b : β}
    (h : (m >>= f) s = .ok b t) : ∃ a s', m s = .ok a s' ∧ f a s' = .ok b t := by
  change SolanaM.bind m f s = _ at h
  unfold SolanaM.bind at h
  split at h
  · exact ⟨_, _, by assumption, h⟩
  · cases h

/-- `loadU64` reads memory and leaves the state unchanged. -/
theorem load_ok {p o : UInt64} {s s' : SvmState} {a : UInt64} (h : loadU64 p o s = .ok a s') :
    a = s.readU64 (p + o) ∧ s' = s := by
  unfold loadU64 rawLoadU64 at h
  cases h
  exact ⟨rfl, rfl⟩

/-- `SolanaM.require c e` succeeds only when `c` holds and leaves the state unchanged. -/
theorem require_ok {c : Bool} {e : UInt64} {s s' : SvmState} {u : Unit}
    (h : SolanaM.require c e s = .ok u s') : c = true ∧ s' = s := by
  unfold SolanaM.require at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

/-- `checkedAdd64` succeeds only without wrap-around and leaves the state unchanged. -/
theorem checkedAdd_ok {a b c : UInt64} {s s' : SvmState} (h : checkedAdd64 a b s = .ok c s') :
    c.toNat = a.toNat + b.toNat ∧ s' = s := by
  unfold checkedAdd64 at h
  obtain ⟨u, s1, h1, h2⟩ := bind_ok h
  obtain ⟨hc, hs1⟩ := require_ok h1
  have h3 : SvmStep.ok (a + b) s1 = SvmStep.ok c s' := h2
  cases h3
  refine ⟨?_, hs1⟩
  have hle : a ≤ a + b := of_decide_eq_true hc
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add] at hle
  rw [UInt64.toNat_add]
  have ha := a.toNat_lt_size
  have hb := b.toNat_lt_size
  have hs : UInt64.size = 18446744073709551616 := rfl
  omega

/-- The tail of `payOut` after the optional treasury claim, exactly as in `FeeSplitter.lean`. -/
def payOutTail (market vault recipient escrow treasury dex portfolio mint dexVault tokenProgram core : AccountView)
    (fee eb tb : UInt64) (bump : UInt8) : SolanaM Unit := do
  cpiClaimReward core dex market recipient mint dexVault escrow tokenProgram vault (fee - treasuryShare fee) bump
  let toCapital ← loadU64 escrow.dataPtr 64
  let x ← checkedAdd64 eb (fee - treasuryShare fee)
  SolanaM.require (toCapital == x) SErr.accounting
  let y ← loadU64 treasury.dataPtr 64
  let z ← checkedAdd64 tb (treasuryShare fee)
  SolanaM.require (y == z) SErr.accounting
  cpiDepositCollateral core dex portfolio recipient escrow mint dexVault tokenProgram market vault toCapital bump
  let w ← loadU64 escrow.dataPtr 64
  SolanaM.require (w == 0) SErr.accounting
  let r ← Market.get_rewardAccrued market.dataPtr
  SolanaM.require (r == 0) SErr.accounting
  log64 EVT_CRANK fee (treasuryShare fee) (fee - treasuryShare fee) toCapital

end Step

open Step

/-- The postcondition of S1 for one `payOut` call from `s` to `t` (see `payOut_spec`). -/
def PayOutPost (market vault recipient escrow treasury dex portfolio mint dexVault tokenProgram core : AccountView)
    (fee : UInt64) (bump : UInt8) (s t : SvmState) : Prop :=
  ∃ s₁ s₂ s₃,
      (if treasuryShare fee > 0 then
          cpiClaimReward core dex market recipient mint dexVault treasury tokenProgram vault (treasuryShare fee) bump s
        else SvmStep.ok () s) = .ok () s₁ ∧
      cpiClaimReward core dex market recipient mint dexVault escrow tokenProgram vault (fee - treasuryShare fee) bump s₁ =
        .ok () s₂ ∧
      (s₂.readU64 (escrow.dataPtr + 64)).toNat =
        (s.readU64 (escrow.dataPtr + 64)).toNat + (fee.toNat - fee.toNat * 2000 / 10000) ∧
      (s₂.readU64 (treasury.dataPtr + 64)).toNat =
        (s.readU64 (treasury.dataPtr + 64)).toNat + fee.toNat * 2000 / 10000 ∧
      cpiDepositCollateral core dex portfolio recipient escrow mint dexVault tokenProgram market vault
        (s₂.readU64 (escrow.dataPtr + 64)) bump s₂ = .ok () s₃ ∧
      s₃.readU64 (escrow.dataPtr + 64) = 0 ∧
      s₃.readU64 (market.dataPtr + Market.rewardAccruedOff) = 0 ∧
      t.mem = s₃.mem ∧ t.cpiTrace = s₃.cpiTrace

/-- **S1 (source semantics).** Every successful `payOut` (the call `crank` makes once its bindings hold and the
    fee read from the market is positive) did, in this order and from the states shown: the treasury
    `ClaimReward` CPI with amount `treasuryShare fee` if that is positive; the escrow `ClaimReward` CPI with
    `fee - treasuryShare fee`; and the `DepositCollateral` CPI of the escrow's whole balance. Between the claims
    and the deposit, the escrow balance grew by exactly `fee - floor(fee * 2000 / 10000)` and the treasury
    balance by exactly `floor(fee * 2000 / 10000)` (these are the program's own checks, with `checkedAdd64`
    ruling out wrap-around); after the deposit the escrow balance and the market's `rewardAccrued` read zero;
    the final state differs from that point only in its log. "Balance" is the `u64` at offset 64 of the account
    data, the SPL Token amount field. Holds for every CPI handler. -/
theorem payOut_spec {market vault recipient escrow treasury dex portfolio mint dexVault tokenProgram core : AccountView}
    {fee : UInt64} {bump : UInt8} {s t : SvmState}
    (run : payOut market vault recipient escrow treasury dex portfolio mint dexVault tokenProgram core fee bump s =
      .ok () t) :
    PayOutPost market vault recipient escrow treasury dex portfolio mint dexVault tokenProgram core fee bump s t := by
  unfold PayOutPost
  have tail : ∀ {s₁ : SvmState},
      payOutTail market vault recipient escrow treasury dex portfolio mint dexVault tokenProgram core fee
        (s.readU64 (escrow.dataPtr + 64)) (s.readU64 (treasury.dataPtr + 64)) bump s₁ = .ok () t →
      ∃ s₂ s₃,
        cpiClaimReward core dex market recipient mint dexVault escrow tokenProgram vault (fee - treasuryShare fee) bump
          s₁ = .ok () s₂ ∧
        (s₂.readU64 (escrow.dataPtr + 64)).toNat =
          (s.readU64 (escrow.dataPtr + 64)).toNat + (fee - treasuryShare fee).toNat ∧
        (s₂.readU64 (treasury.dataPtr + 64)).toNat =
          (s.readU64 (treasury.dataPtr + 64)).toNat + (treasuryShare fee).toNat ∧
        cpiDepositCollateral core dex portfolio recipient escrow mint dexVault tokenProgram market vault
          (s₂.readU64 (escrow.dataPtr + 64)) bump s₂ = .ok () s₃ ∧
        s₃.readU64 (escrow.dataPtr + 64) = 0 ∧
        s₃.readU64 (market.dataPtr + Market.rewardAccruedOff) = 0 ∧
        t.mem = s₃.mem ∧ t.cpiTrace = s₃.cpiTrace := by
    intro s₁ run
    unfold payOutTail at run
    obtain ⟨u1, s₂, hClaim, r1⟩ := bind_ok run
    obtain ⟨cap, sA, hA, r2⟩ := bind_ok r1
    obtain ⟨rfl, rfl⟩ := load_ok hA
    obtain ⟨x, sB, hB, r3⟩ := bind_ok r2
    obtain ⟨hx, rfl⟩ := checkedAdd_ok hB
    obtain ⟨u2, sC, hC, r4⟩ := bind_ok r3
    obtain ⟨hcap, rfl⟩ := require_ok hC
    obtain ⟨y, sD, hD, r5⟩ := bind_ok r4
    obtain ⟨rfl, rfl⟩ := load_ok hD
    obtain ⟨z, sE, hE, r6⟩ := bind_ok r5
    obtain ⟨hz, rfl⟩ := checkedAdd_ok hE
    obtain ⟨u3, sF, hF, r7⟩ := bind_ok r6
    obtain ⟨hy, rfl⟩ := require_ok hF
    obtain ⟨u4, s₃, hDep, r8⟩ := bind_ok r7
    obtain ⟨w, sG, hG, r9⟩ := bind_ok r8
    obtain ⟨rfl, rfl⟩ := load_ok hG
    obtain ⟨u5, sH, hH, r10⟩ := bind_ok r9
    obtain ⟨hw, rfl⟩ := require_ok hH
    obtain ⟨r, sI, hI, r11⟩ := bind_ok r10
    obtain ⟨rfl, rfl⟩ := load_ok hI
    obtain ⟨u6, sJ, hJ, r12⟩ := bind_ok r11
    obtain ⟨hr, rfl⟩ := require_ok hJ
    cases u1; cases u4
    unfold log64 sysLog64 at r12
    cases r12
    refine ⟨_, _, hClaim, ?_, ?_, hDep, eq_of_beq hw, eq_of_beq hr, rfl, rfl⟩
    · rw [eq_of_beq hcap, hx]
    · rw [eq_of_beq hy, hz]
  unfold payOut at run
  obtain ⟨eb, sA, hA, r1⟩ := bind_ok run
  obtain ⟨rfl, rfl⟩ := load_ok hA
  obtain ⟨tb, sB, hB, r2⟩ := bind_ok r1
  obtain ⟨rfl, rfl⟩ := load_ok hB
  have hT := treasuryShare_toNat fee
  have hL := lpShare_toNat fee
  unfold treasuryNat at hT
  unfold lpNat treasuryNat at hL
  dsimp only at r2
  split at r2
  · rename_i hpos
    obtain ⟨u, s₁, h1, r3⟩ := bind_ok r2
    cases u
    obtain ⟨s₂, s₃, c2, e2, t2, d3, e3, m3, tm, tc⟩ := tail r3
    refine ⟨s₁, s₂, s₃, by simp only [hpos, ↓reduceIte]; exact h1, c2, by rw [e2, hL], by rw [t2, hT], d3, e3, m3, tm, tc⟩
  · rename_i hpos
    obtain ⟨s₂, s₃, c2, e2, t2, d3, e3, m3, tm, tc⟩ := tail r2
    exact ⟨_, s₂, s₃, by simp only [hpos, ↓reduceIte], c2, by rw [e2, hL], by rw [t2, hT], d3, e3, m3, tm, tc⟩

namespace Step

/-- `readU64` depends only on memory. -/
theorem readU64_congr {s t : SvmState} (p : UInt64) (h : t.mem = s.mem) : t.readU64 p = s.readU64 p := by
  unfold SvmState.readU64 SvmState.readU32
  rw [h]

/-- The account `crank` names `market` is the first serialized account. -/
theorem parse_first {input : Ptr} {s s' : SvmState} {count : UInt64} {market : AccountView}
    {ix : LeanSVM.ByteSlice} {program : Ptr}
    (h : Input.parseIxOnly input s = .ok (count, market, ix, program) s') : market = Input.firstAccount input := by
  unfold Input.parseIxOnly at h
  obtain ⟨n, sA, _, h1⟩ := bind_ok h
  obtain ⟨after, sB, _, h2⟩ := bind_ok h1
  obtain ⟨len, sC, _, h3⟩ := bind_ok h2
  have h4 : SvmStep.ok (n, Input.firstAccount input, { ptr := after + 8, len := len : LeanSVM.ByteSlice },
      after + 8 + len) sC = SvmStep.ok (count, market, ix, program) s' := h3
  cases h4
  rfl

end Step

/-- **S2 (source semantics).** After every successful `crank` (the program's only instruction), the
    `rewardAccrued` field of the first account reads zero, for every CPI handler. With a zero fee the crank
    makes no CPI; with a positive fee this is the post-check of `payOut` (S1). -/
theorem crank_clears_reward {input : Ptr} {s t : SvmState} (run : FeeSplitter.crank input s = .ok () t) :
    t.readU64 ((Input.firstAccount input).dataPtr + Market.rewardAccruedOff) = 0 := by
  unfold FeeSplitter.crank at run
  obtain ⟨⟨count, market, ix, program⟩, sP, hP, r⟩ := bind_ok run
  rw [← Step.parse_first hP]
  dsimp only at r
  iterate 29 (obtain ⟨_, _, _, r⟩ := bind_ok r)
  obtain ⟨fee, sF, hF, rLast⟩ := bind_ok r
  obtain ⟨hfee, hsF⟩ := load_ok hF
  split at rLast
  · obtain ⟨_, _, _, _, _, _, _, _, _, m3, tm, _⟩ := payOut_spec rLast
    rw [Step.readU64_congr _ tm]
    exact m3
  · rename_i hpos
    have hq : SvmStep.ok () sF = SvmStep.ok () t := rLast
    cases hq
    rw [hsF, ← hfee]
    simp only [GT.gt, UInt64.lt_iff_toNat_lt, UInt64.toNat_zero] at hpos
    exact UInt64.toNat_inj.mp (by simp; omega)

#print axioms payOut_spec
#print axioms crank_clears_reward

end PerpUpCurveFirst.FeeSplitterSource
