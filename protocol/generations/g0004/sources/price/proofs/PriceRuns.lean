-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.TypedRecord
import Percolator.Matchers.Proofs.Declared
import PerpUpG0004.Price.Program

/-!
# What an accepted call of the price program did

For each of the six instructions: the checks that passed, the values that were read and calculated from the accounts and
the data, and the words that were written. The files about single statements start from `Accepted`.
-/
set_option autoImplicit false
-- the dispatch rows are checked by unfolding the handlers, whose readers branch by venue
set_option maxRecDepth 4000

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open LeanSVM.Verify.Handler (ClockNow getClockNow)
open Percolator.Declared

namespace PerpUpG0004.PriceRuns
open PerpUpG0004.Price

theorem table : entry = CheckedDispatch.dispatchRows rows errData := rfl
theorem unique : (rows.map Prod.fst).Nodup := by decide

/-! ### The rows -/

theorem init_row : ((0 : UInt8), CheckedDispatch.exactly 7
    (Handler.entryTimed (fun now => initHandler now.slot now.unixTime) getClockNow errAccounts)) ∈ rows := by
  rw [← show initEntry = _ from funext fun _ => DslEvent.verifiedBody_eq _ _]
  exact List.Mem.head _

theorem initHop_row : ((1 : UInt8), CheckedDispatch.exactly 11
    (Handler.entryTimed (fun now => initHopHandler now.slot now.unixTime) getClockNow errAccounts)) ∈ rows := by
  rw [← show initHopEntry = _ from funext fun _ => DslEvent.verifiedBody_eq _ _]
  exact List.Mem.tail _ (List.Mem.head _)

theorem refresh_row : ((2 : UInt8), CheckedDispatch.exactly 6
    (Handler.entryTimed (fun now => refreshHandler now.unixTime) getClockNow errAccounts)) ∈ rows := by
  rw [← show refreshEntry = _ from funext fun _ => DslEvent.verifiedBody_eq _ _]
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

theorem refreshHop_row : ((3 : UInt8), CheckedDispatch.exactly 10
    (Handler.entryTimed (fun now => refreshHopHandler now.unixTime) getClockNow errAccounts)) ∈ rows := by
  rw [← show refreshHopEntry = _ from funext fun _ => DslEvent.verifiedBody_eq _ _]
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

theorem initPyth_row : ((4 : UInt8), CheckedDispatch.exactly 2
    (Handler.entryTimed (fun _ => initPythHandler) getClockNow errAccounts)) ∈ rows := by
  rw [← show initPythEntry = _ from funext fun _ => DslEvent.verifiedBody_eq _ _]
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))

theorem refreshPyth_row : ((5 : UInt8), CheckedDispatch.exactly 2
    (Handler.entryTimed (fun now => refreshPythHandler now.unixTime) getClockNow errAccounts)) ∈ rows := by
  rw [← show refreshPythEntry = _ from funext fun _ => DslEvent.verifiedBody_eq _ _]
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))

/-! ### The reads stay inside the accounts, the writes inside the price account -/

/-- The size that the specs ask of account `i`. -/
def least {n : Nat} (specs : List (Fin n × AccountSpec (Fin n))) (i : Fin n) : Nat :=
  ((specs.find? fun p => p.1 == i).map fun p => p.2.minSize.toNat).getD 0

theorem fits_of_specs {n : Nat} {specs : List (Fin n × AccountSpec (Fin n))} {x : Inputs (Fin n)}
    (sat : ∀ p ∈ specs, p.2.Sat x p.1) (i : Fin n) (o : UInt64) (w : Nat) (some_ : 0 < w)
    (h : o.toNat + w ≤ least specs i) : Fits x i o w := by
  unfold least at h
  cases found : specs.find? (fun p => p.1 == i) with
  | none =>
    rw [found] at h
    simp only [Option.map_none, Option.getD_none] at h
    omega
  | some p =>
    rw [found] at h
    simp only [Option.map_some, Option.getD_some] at h
    have is : p.1 = i := by simpa using List.find?_some found
    have s := sat p (List.mem_of_find?_eq_some found)
    rw [is] at s
    have size := UInt64.le_iff_toNat_le.mp (s.minSize (UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_zero]; omega)))
    unfold Fits AccountRegion.fits
    omega

/-- Steps through the reads of a handler: each is inside an account of the size that the specs ask for. An offset
that depends on the venue is inside for either. -/
macro "reads_inside" sat:ident : tactic => `(tactic| repeat' first
  | exact trivial
  | exact ⟨trivial, trivial⟩
  | exact fits_of_specs $sat _ _ _ (by decide) (by decide)
  | exact fits_of_specs $sat _ _ _ (by decide) (by unfold pick; split <;> decide)
  | exact ⟨trivial, fits_of_specs $sat _ _ _ (by decide) (by decide)⟩
  | exact ⟨trivial, fits_of_specs $sat _ _ _ (by decide) (by unfold pick; split <;> decide)⟩
  | exact ⟨fits_of_specs $sat _ _ _ (by decide) (by decide), fits_of_specs $sat _ _ _ (by decide) (by decide)⟩
  | refine bind_bounded _ _ _ ?_ (fun _ _ => ?_))

/-- An account whose size a reader has asked for: every read below it is inside. -/
theorem fits_of_size {n : Nat} {x : Inputs (Fin n)} {i : Fin n} {o size : UInt64} {w : Nat}
    (is : UInt64.ofNat (x.acct i).data.size = size) (h : o.toNat + w ≤ size.toNat) : Fits x i o w := by
  unfold Fits AccountRegion.fits
  rw [is]
  exact h

/-- The type byte of a longer account, or byte 0 where there is none. -/
theorem checkShape_bounded {n l : Nat} {x : Inputs (Fin n)} {account : Fin n} (base : UInt64) (type_ : UInt8)
    (err : UInt64) (long : 1 ≤ (UInt64.ofNat (x.acct account).data.size).toNat) :
    (checkShape (l := l) account base type_ err).bounded x := by
  unfold checkShape
  refine bind_bounded _ _ _ trivial fun size read => ?_
  obtain rfl := Except.ok.inj read
  refine bind_bounded _ _ _ trivial fun _ _ => bind_bounded _ _ _ ?_ fun _ _ => trivial
  change AccountRegion.fits _ _ _
  unfold AccountRegion.fits
  generalize UInt64.ofNat (x.acct account).data.size = s at long ⊢
  by_cases big : s > Ext.typeAt
  · have := UInt64.lt_iff_toNat_lt.mp big
    simp [pick, big, Ext.typeAt] at this ⊢
    omega
  · simp [pick, big]
    omega

theorem walkStep_bounded {n l : Nat} {x : Inputs (Fin n)} {mint : Fin n}
    (long : 82 ≤ (UInt64.ofNat (x.acct mint).data.size).toNat) (pos : UInt64) :
    (walkStep (l := l) mint (x.acct mint).data.size.toUInt64 pos).bounded x := by
  unfold walkStep
  refine bind_bounded _ _ _ ?_ fun _ _ => trivial
  change AccountRegion.fits _ _ _
  unfold AccountRegion.fits
  have size : (x.acct mint).data.size.toUInt64 = UInt64.ofNat (x.acct mint).data.size := rfl
  rw [size]
  generalize UInt64.ofNat (x.acct mint).data.size = s at long ⊢
  have under : (s - 4).toNat = s.toNat - 4 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
  by_cases fits : pos ≤ s - 4 <;> by_cases start : pos = 0 <;> simp [pick, fits, start] <;> try omega
  have := UInt64.le_iff_toNat_le.mp fits
  omega

theorem walk4_bounded {n l : Nat} {x : Inputs (Fin n)} {mint : Fin n}
    (long : 82 ≤ (UInt64.ofNat (x.acct mint).data.size).toNat) (pos : UInt64) :
    (walk4 (l := l) mint (x.acct mint).data.size.toUInt64 pos).bounded x := by
  unfold walk4
  exact bind_bounded _ _ _ (walkStep_bounded long _) fun _ _ => bind_bounded _ _ _ (walkStep_bounded long _)
    fun _ _ => bind_bounded _ _ _ (walkStep_bounded long _) fun _ _ => walkStep_bounded long _

theorem checkBaseMint_bounded {n l : Nat} {specs : List (Fin n × AccountSpec (Fin n))} {x : Inputs (Fin n)}
    (sat : ∀ p ∈ specs, p.2.Sat x p.1) (cpmm whirl : Bool) (mint : Fin n) (at_ : least specs mint = 82) :
    (checkBaseMint (l := l) cpmm whirl mint).bounded x := by
  have m : ∀ (o : UInt64) (w : Nat), 0 < w → o.toNat + w ≤ 82 → Fits x mint o w :=
    fun o w s h => fits_of_specs sat _ o w s (at_ ▸ h)
  have long : 82 ≤ (UInt64.ofNat (x.acct mint).data.size).toNat := by
    have := m 0 82 (by decide) (by decide)
    simpa [Fits, AccountRegion.fits] using this
  have shape : ∀ (base : UInt64) (type_ : UInt8) (err : UInt64), (checkShape (l := l) mint base type_ err).bounded x :=
    fun base type_ err => checkShape_bounded base type_ err (by omega)
  have walk : (checkNoDelegate (l := l) mint).bounded x := by
    unfold checkNoDelegate
    refine bind_bounded _ _ _ trivial fun size read => ?_
    obtain rfl := Except.ok.inj read
    exact bind_bounded _ _ _ (walk4_bounded long _) fun _ _ => bind_bounded _ _ _ (walk4_bounded long _) fun _ _ =>
      bind_bounded _ _ _ (walkStep_bounded long _) fun _ _ => trivial
  unfold checkBaseMint
  repeat' first
    | with_reducible exact walk
    | with_reducible exact shape _ _ _
    | exact trivial
    | exact ⟨trivial, trivial⟩
    | exact m _ _ (by decide) (by decide)
    | exact ⟨trivial, m _ _ (by decide) (by decide)⟩
    | (change (if cpmm then _ else _); split)
    | refine bind_bounded _ _ _ ?_ (fun _ read => ?_)

/-- The reads of a pool and its accounts, where each is at least of the size that the specs of the smallest venue ask. -/
structure PoolLeast {n : Nat} (specs : List (Fin n × AccountSpec (Fin n))) (pool coinVault pcVault : Fin n) :
    Prop where
  pool : least specs pool = 287
  coin : least specs coinVault = 165
  pc : least specs pcVault = 165

theorem checkHolding_bounded {n l : Nat} {x : Inputs (Fin n)} (vault : Fin n)
    (long : 165 ≤ (UInt64.ofNat (x.acct vault).data.size).toNat) : (checkHolding (l := l) vault).bounded x := by
  unfold checkHolding
  refine bind_bounded _ _ _ trivial fun _ _ => bind_bounded _ _ _ trivial fun _ _ =>
    bind_bounded _ _ _ trivial fun size read => ?_
  obtain rfl := Except.ok.inj read
  refine bind_bounded _ _ _ ?_ fun _ _ => trivial
  change AccountRegion.fits _ _ _
  unfold AccountRegion.fits
  generalize UInt64.ofNat (x.acct vault).data.size = s at long ⊢
  by_cases big : s > Ext.typeAt
  · have := UInt64.lt_iff_toNat_lt.mp big
    simp [pick, big, Ext.typeAt] at this ⊢
    omega
  · simp [pick, big]
    omega

/-- Steps through the reads of one reader of a pool. -/
macro "pool_reads" p:ident q:ident r:ident lp:ident : tactic => `(tactic| repeat' first
  | with_reducible exact $lp _ (by decide)
  | exact trivial
  | exact $p _ _ (by decide) (by decide)
  | exact $q _ _ (by decide) (by decide)
  | exact $r _ _ (by decide) (by decide)
  | exact ⟨trivial, trivial⟩
  | exact ⟨trivial, $p _ _ (by decide) (by decide)⟩
  | exact ⟨trivial, $q _ _ (by decide) (by decide)⟩
  | exact ⟨trivial, $r _ _ (by decide) (by decide)⟩
  | exact ⟨$q _ _ (by decide) (by decide), $p _ _ (by decide) (by decide)⟩
  | exact ⟨$r _ _ (by decide) (by decide), $p _ _ (by decide) (by decide)⟩
  | refine bind_bounded _ _ _ ?_ (fun _ _ => ?_))

/-- `pool_reads`, with the types of the two vaults. -/
macro "cpmm_reads" p:ident q:ident r:ident lp:ident shapes:ident : tactic => `(tactic| repeat' first
  | with_reducible exact $lp _ (by decide)
  | with_reducible exact $shapes.1
  | with_reducible exact $shapes.2
  | exact trivial
  | exact $p _ _ (by decide) (by decide)
  | exact $q _ _ (by decide) (by decide)
  | exact $r _ _ (by decide) (by decide)
  | exact ⟨trivial, trivial⟩
  | exact ⟨trivial, $p _ _ (by decide) (by decide)⟩
  | exact ⟨trivial, $q _ _ (by decide) (by decide)⟩
  | exact ⟨trivial, $r _ _ (by decide) (by decide)⟩
  | exact ⟨$q _ _ (by decide) (by decide), $p _ _ (by decide) (by decide)⟩
  | exact ⟨$r _ _ (by decide) (by decide), $p _ _ (by decide) (by decide)⟩
  | refine bind_bounded _ _ _ ?_ (fun _ _ => ?_))

/-- The LP mint's reads: the key the pool names, then the mint, whose size the reader asks itself. -/
theorem readLp_bounded {n l : Nat} {x : Inputs (Fin n)} (pool lpMint : Fin n) (at_ : UInt64)
    (key : Fits x pool at_ 32) : (readLp (l := l) pool lpMint at_).bounded x := by
  unfold readLp keyEqConst
  refine bind_bounded _ _ _ ⟨trivial, key⟩ fun _ _ => bind_bounded _ _ _ trivial fun _ _ => ?_
  refine bind_bounded _ _ _ trivial fun _ _ => bind_bounded _ _ _ trivial fun _ _ => ?_
  refine bind_bounded _ _ _ trivial fun size read => bind_bounded _ _ _ trivial fun _ checked => ?_
  obtain rfl := Except.ok.inj read
  have long : UInt64.ofNat (x.acct lpMint).data.size = 82 := beq_iff_eq.mp (Query.check_ok.mp checked)
  have m : ∀ (o : UInt64) (w : Nat), o.toNat + w ≤ 82 → Fits x lpMint o w := fun o w h => fits_of_size long h
  refine bind_bounded _ _ _ (m _ _ (by decide)) fun _ _ => bind_bounded _ _ _ trivial fun _ _ => m _ _ (by decide)

theorem readPool_bounded {n l : Nat} {specs : List (Fin n × AccountSpec (Fin n))} {x : Inputs (Fin n)}
    (sat : ∀ p ∈ specs, p.2.Sat x p.1) (pool coinVault pcVault lpMint : Fin n) (time : UInt64)
    (at_ : PoolLeast specs pool coinVault pcVault) :
    (readPool (l := l) pool coinVault pcVault lpMint time).bounded x := by
  have q : ∀ (o : UInt64) (w : Nat), 0 < w → o.toNat + w ≤ 165 → Fits x coinVault o w :=
    fun o w s h => fits_of_specs sat _ o w s (at_.coin ▸ h)
  have r : ∀ (o : UInt64) (w : Nat), 0 < w → o.toNat + w ≤ 165 → Fits x pcVault o w :=
    fun o w s h => fits_of_specs sat _ o w s (at_.pc ▸ h)
  unfold readPool
  by_cases size : UInt64.ofNat (x.acct pool).data.size = 752
  · have p : ∀ (o : UInt64) (w : Nat), 0 < w → o.toNat + w ≤ 752 → Fits x pool o w :=
      fun o w _ h => fits_of_size size h
    have lp : ∀ o : UInt64, o.toNat + 32 ≤ 752 → (readLp (l := l) pool lpMint o).bounded x :=
      fun o h => readLp_bounded _ _ _ (p o 32 (by decide) h)
    pool_reads p q r lp
  · -- a pool of another size is refused before anything beyond the size that the specs ask for is read
    refine bind_bounded _ _ _ ?_ fun _ _ => bind_bounded _ _ _ trivial fun _ _ => bind_bounded _ _ _ trivial
      fun v read => bind_bounded _ _ _ trivial fun _ checked => ?_
    · exact trivial
    · obtain rfl := Except.ok.inj read
      exact absurd (beq_iff_eq.mp (Query.check_ok.mp checked)) size

theorem readCpmm_bounded {n l : Nat} {specs : List (Fin n × AccountSpec (Fin n))} {x : Inputs (Fin n)}
    (sat : ∀ p ∈ specs, p.2.Sat x p.1) (pool coinVault pcVault lpMint : Fin n) (time : UInt64)
    (at_ : PoolLeast specs pool coinVault pcVault) :
    (readCpmm (l := l) pool coinVault pcVault lpMint time).bounded x := by
  by_cases size : UInt64.ofNat (x.acct pool).data.size = 637
  case neg =>
    unfold readCpmm
    refine bind_bounded _ _ _ ?_ fun _ _ => bind_bounded _ _ _ trivial fun _ _ => bind_bounded _ _ _ trivial
      fun v read => bind_bounded _ _ _ trivial fun _ checked => ?_
    · exact trivial
    · obtain rfl := Except.ok.inj read
      exact absurd (beq_iff_eq.mp (Query.check_ok.mp checked)) size
  have p : ∀ (o : UInt64) (w : Nat), 0 < w → o.toNat + w ≤ 637 → Fits x pool o w :=
    fun o w _ h => fits_of_size size h
  have q : ∀ (o : UInt64) (w : Nat), 0 < w → o.toNat + w ≤ 165 → Fits x coinVault o w :=
    fun o w s h => fits_of_specs sat _ o w s (at_.coin ▸ h)
  have r : ∀ (o : UInt64) (w : Nat), 0 < w → o.toNat + w ≤ 165 → Fits x pcVault o w :=
    fun o w s h => fits_of_specs sat _ o w s (at_.pc ▸ h)
  have lp : ∀ o : UInt64, o.toNat + 32 ≤ 637 → (readLp (l := l) pool lpMint o).bounded x :=
    fun o h => readLp_bounded _ _ _ (p o 32 (by decide) h)
  have shapes : (checkHolding (l := l) coinVault).bounded x ∧ (checkHolding (l := l) pcVault).bounded x :=
    ⟨checkHolding_bounded _ (by have := q 0 165 (by decide) (by decide); simpa [Fits, AccountRegion.fits] using this),
      checkHolding_bounded _ (by have := r 0 165 (by decide) (by decide); simpa [Fits, AccountRegion.fits] using this)⟩
  unfold readCpmm
  cpmm_reads p q r lp shapes

theorem checkVault_bounded {n l : Nat} {x : Inputs (Fin n)} (pool vault : Fin n) (key mint : UInt64)
    (long : 165 ≤ (UInt64.ofNat (x.acct vault).data.size).toNat) (keyFits : Fits x pool key 32)
    (mintFits : Fits x pool mint 32) : (checkVault (l := l) pool vault key mint).bounded x := by
  have v : ∀ (o : UInt64) (w : Nat), o.toNat + w ≤ 165 → Fits x vault o w :=
    fun o w h => Nat.le_trans h long
  have holding : (checkHolding (l := l) vault).bounded x := checkHolding_bounded _ long
  unfold checkVault
  repeat' first
    | with_reducible exact holding
    | exact trivial
    | exact ⟨trivial, keyFits⟩
    | exact v _ _ (by decide)
    | exact ⟨v _ _ (by decide), mintFits⟩
    | refine bind_bounded _ _ _ ?_ (fun _ _ => ?_)

theorem readWhirl_bounded {n l : Nat} {specs : List (Fin n × AccountSpec (Fin n))} {x : Inputs (Fin n)}
    (sat : ∀ p ∈ specs, p.2.Sat x p.1) (pool vaultA vaultB : Fin n)
    (at_ : PoolLeast specs pool vaultA vaultB) : (readWhirl (l := l) pool vaultA vaultB).bounded x := by
  by_cases size : UInt64.ofNat (x.acct pool).data.size = 653
  case neg =>
    unfold readWhirl
    refine bind_bounded _ _ _ ?_ fun _ _ => bind_bounded _ _ _ trivial fun _ _ => bind_bounded _ _ _ trivial
      fun v read => bind_bounded _ _ _ trivial fun _ checked => ?_
    · exact trivial
    · obtain rfl := Except.ok.inj read
      exact absurd (beq_iff_eq.mp (Query.check_ok.mp checked)) size
  have p : ∀ (o : UInt64) (w : Nat), 0 < w → o.toNat + w ≤ 653 → Fits x pool o w :=
    fun o w _ h => fits_of_size size h
  have q : ∀ (o : UInt64) (w : Nat), 0 < w → o.toNat + w ≤ 165 → Fits x vaultA o w :=
    fun o w s h => fits_of_specs sat _ o w s (at_.coin ▸ h)
  have r : ∀ (o : UInt64) (w : Nat), 0 < w → o.toNat + w ≤ 165 → Fits x vaultB o w :=
    fun o w s h => fits_of_specs sat _ o w s (at_.pc ▸ h)
  have longA : 165 ≤ (UInt64.ofNat (x.acct vaultA).data.size).toNat := by
    have := q 0 165 (by decide) (by decide)
    simpa [Fits, AccountRegion.fits] using this
  have longB : 165 ≤ (UInt64.ofNat (x.acct vaultB).data.size).toNat := by
    have := r 0 165 (by decide) (by decide)
    simpa [Fits, AccountRegion.fits] using this
  have vaults : (checkVault (l := l) pool vaultA Whirl.vaultA Whirl.mintA).bounded x ∧
      (checkVault (l := l) pool vaultB Whirl.vaultB Whirl.mintB).bounded x :=
    ⟨checkVault_bounded _ _ _ _ longA (p _ _ (by decide) (by decide)) (p _ _ (by decide) (by decide)),
      checkVault_bounded _ _ _ _ longB (p _ _ (by decide) (by decide)) (p _ _ (by decide) (by decide))⟩
  unfold readWhirl keyEqConst
  repeat' first
    | with_reducible exact vaults.1
    | with_reducible exact vaults.2
    | exact trivial
    | exact ⟨trivial, trivial⟩
    | exact p _ _ (by decide) (by decide)
    | exact q _ _ (by decide) (by decide)
    | exact r _ _ (by decide) (by decide)
    | refine bind_bounded _ _ _ ?_ (fun _ _ => ?_)

/-- The `Oracle` is read only behind a check of its size. -/
theorem checkOpen_bounded {n l : Nat} {specs : List (Fin n × AccountSpec (Fin n))} {x : Inputs (Fin n)}
    (sat : ∀ p ∈ specs, p.2.Sat x p.1) (whirl : Bool) (pool oracle : Fin n) (time : UInt64)
    (at_ : least specs pool = 287) : (checkOpen (l := l) whirl pool oracle time).bounded x := by
  have p : ∀ (o : UInt64) (w : Nat), 0 < w → o.toNat + w ≤ 287 → Fits x pool o w :=
    fun o w s h => fits_of_specs sat _ o w s (at_ ▸ h)
  unfold checkOpen
  change (if whirl then _ else _)
  split
  case isFalse => exact trivial
  unfold Query.u16 keyEqConst
  refine bind_bounded _ _ _ ?_ fun _ _ => bind_bounded _ _ _ ?_ fun seed _ => ?_
  · exact bind_bounded _ _ _ (p _ _ (by decide) (by decide)) fun _ _ =>
      bind_bounded _ _ _ (p _ _ (by decide) (by decide)) fun _ _ => trivial
  · exact bind_bounded _ _ _ (p _ _ (by decide) (by decide)) fun _ _ =>
      bind_bounded _ _ _ (p _ _ (by decide) (by decide)) fun _ _ => trivial
  change (if _ then _ else _)
  split
  case isFalse => exact trivial
  refine bind_bounded _ _ _ trivial fun _ _ => bind_bounded _ _ _ trivial fun _ _ => ?_
  refine bind_bounded _ _ _ trivial fun size read => bind_bounded _ _ _ trivial fun _ checked => ?_
  obtain rfl := Except.ok.inj read
  have long : UInt64.ofNat (x.acct oracle).data.size = 254 := beq_iff_eq.mp (Query.check_ok.mp checked)
  have m : ∀ (o : UInt64) (w : Nat), o.toNat + w ≤ 254 → Fits x oracle o w := fun o w h => fits_of_size long h
  repeat' first
    | exact trivial
    | exact m _ _ (by decide)
    | exact ⟨m _ _ (by decide), trivial⟩
    | refine bind_bounded _ _ _ ?_ (fun _ _ => ?_)

theorem readPump_bounded {n l : Nat} {specs : List (Fin n × AccountSpec (Fin n))} {x : Inputs (Fin n)}
    (sat : ∀ p ∈ specs, p.2.Sat x p.1) (pool baseVault quoteVault lpMint : Fin n)
    (at_ : PoolLeast specs pool baseVault quoteVault) :
    (readPump (l := l) pool baseVault quoteVault lpMint).bounded x := by
  have p : ∀ (o : UInt64) (w : Nat), 0 < w → o.toNat + w ≤ 287 → Fits x pool o w :=
    fun o w s h => fits_of_specs sat _ o w s (at_.pool ▸ h)
  have q : ∀ (o : UInt64) (w : Nat), 0 < w → o.toNat + w ≤ 165 → Fits x baseVault o w :=
    fun o w s h => fits_of_specs sat _ o w s (at_.coin ▸ h)
  have r : ∀ (o : UInt64) (w : Nat), 0 < w → o.toNat + w ≤ 165 → Fits x quoteVault o w :=
    fun o w s h => fits_of_specs sat _ o w s (at_.pc ▸ h)
  have longA : 165 ≤ (UInt64.ofNat (x.acct baseVault).data.size).toNat := by
    have := q 0 165 (by decide) (by decide)
    simpa [Fits, AccountRegion.fits] using this
  have longB : 165 ≤ (UInt64.ofNat (x.acct quoteVault).data.size).toNat := by
    have := r 0 165 (by decide) (by decide)
    simpa [Fits, AccountRegion.fits] using this
  have vaults : (checkVault (l := l) pool baseVault Pump.baseVault Pump.baseMint).bounded x ∧
      (checkVault (l := l) pool quoteVault Pump.quoteVault Pump.quoteMint).bounded x :=
    ⟨checkVault_bounded _ _ _ _ longA (p _ _ (by decide) (by decide)) (p _ _ (by decide) (by decide)),
      checkVault_bounded _ _ _ _ longB (p _ _ (by decide) (by decide)) (p _ _ (by decide) (by decide))⟩
  have lp : (readPumpLp (l := l) pool lpMint).bounded x := by
    unfold readPumpLp keyEqConst
    refine bind_bounded _ _ _ ⟨trivial, p _ _ (by decide) (by decide)⟩ fun _ _ =>
      bind_bounded _ _ _ trivial fun _ _ => ?_
    refine bind_bounded _ _ _ trivial fun _ _ => bind_bounded _ _ _ trivial fun _ _ => ?_
    refine bind_bounded _ _ _ trivial fun size read => bind_bounded _ _ _ trivial fun _ checked => ?_
    obtain rfl := Except.ok.inj read
    have long : UInt64.ofNat (x.acct lpMint).data.size = 82 := beq_iff_eq.mp (Query.check_ok.mp checked)
    have m : ∀ (o : UInt64) (w : Nat), o.toNat + w ≤ 82 → Fits x lpMint o w := fun o w h => fits_of_size long h
    refine bind_bounded _ _ _ (m _ _ (by decide)) fun _ _ => bind_bounded _ _ _ trivial fun _ _ => m _ _ (by decide)
  unfold readPump keyEqConst
  repeat' first
    | with_reducible exact vaults.1
    | with_reducible exact vaults.2
    | with_reducible exact lp
    | exact trivial
    | exact ⟨trivial, trivial⟩
    | exact p _ _ (by decide) (by decide)
    | exact q _ _ (by decide) (by decide)
    | exact r _ _ (by decide) (by decide)
    | refine bind_bounded _ _ _ ?_ (fun _ _ => ?_)

/-- The configuration is read only behind a check of its size. -/
theorem checkConfig_bounded {n l : Nat} {x : Inputs (Fin n)} (needed : Bool) (config : Fin n) :
    (checkConfig (l := l) needed config).bounded x := by
  unfold checkConfig
  change (if needed then _ else _)
  split
  case isFalse => exact trivial
  unfold keyEqConst
  refine bind_bounded _ _ _ trivial fun _ _ => bind_bounded _ _ _ trivial fun _ _ => ?_
  refine bind_bounded _ _ _ trivial fun size read => bind_bounded _ _ _ trivial fun _ checked => ?_
  obtain rfl := Except.ok.inj read
  have long : Pump.flags < UInt64.ofNat (x.acct config).data.size := by
    simpa using Query.check_ok.mp checked
  have m : Fits x config Pump.flags 1 := by
    have := UInt64.lt_iff_toNat_lt.mp long
    unfold Fits AccountRegion.fits
    exact Nat.succ_le_of_lt this
  repeat' first
    | exact trivial
    | exact m
    | exact ⟨m, trivial⟩
    | refine bind_bounded _ _ _ ?_ (fun _ _ => ?_)

theorem readClmm_bounded {n l : Nat} {specs : List (Fin n × AccountSpec (Fin n))} {x : Inputs (Fin n)}
    (sat : ∀ p ∈ specs, p.2.Sat x p.1) (pool vaultA vaultB : Fin n) (time : UInt64)
    (at_ : PoolLeast specs pool vaultA vaultB) : (readClmm (l := l) pool vaultA vaultB time).bounded x := by
  by_cases size : UInt64.ofNat (x.acct pool).data.size = 1544
  case neg =>
    unfold readClmm
    refine bind_bounded _ _ _ ?_ fun _ _ => bind_bounded _ _ _ trivial fun _ _ => bind_bounded _ _ _ trivial
      fun v read => bind_bounded _ _ _ trivial fun _ checked => ?_
    · exact trivial
    · obtain rfl := Except.ok.inj read
      exact absurd (beq_iff_eq.mp (Query.check_ok.mp checked)) size
  have p : ∀ (o : UInt64) (w : Nat), 0 < w → o.toNat + w ≤ 1544 → Fits x pool o w :=
    fun o w _ h => fits_of_size size h
  have q : ∀ (o : UInt64) (w : Nat), 0 < w → o.toNat + w ≤ 165 → Fits x vaultA o w :=
    fun o w s h => fits_of_specs sat _ o w s (at_.coin ▸ h)
  have r : ∀ (o : UInt64) (w : Nat), 0 < w → o.toNat + w ≤ 165 → Fits x vaultB o w :=
    fun o w s h => fits_of_specs sat _ o w s (at_.pc ▸ h)
  have longA : 165 ≤ (UInt64.ofNat (x.acct vaultA).data.size).toNat := by
    have := q 0 165 (by decide) (by decide)
    simpa [Fits, AccountRegion.fits] using this
  have longB : 165 ≤ (UInt64.ofNat (x.acct vaultB).data.size).toNat := by
    have := r 0 165 (by decide) (by decide)
    simpa [Fits, AccountRegion.fits] using this
  have vaults : (checkVault (l := l) pool vaultA Clmm.vault0 Clmm.mint0).bounded x ∧
      (checkVault (l := l) pool vaultB Clmm.vault1 Clmm.mint1).bounded x :=
    ⟨checkVault_bounded _ _ _ _ longA (p _ _ (by decide) (by decide)) (p _ _ (by decide) (by decide)),
      checkVault_bounded _ _ _ _ longB (p _ _ (by decide) (by decide)) (p _ _ (by decide) (by decide))⟩
  unfold readClmm keyEqConst
  repeat' first
    | with_reducible exact vaults.1
    | with_reducible exact vaults.2
    | exact trivial
    | exact ⟨trivial, trivial⟩
    | exact p _ _ (by decide) (by decide)
    | exact q _ _ (by decide) (by decide)
    | exact r _ _ (by decide) (by decide)
    | refine bind_bounded _ _ _ ?_ (fun _ _ => ?_)

theorem readDamm_bounded {n l : Nat} {specs : List (Fin n × AccountSpec (Fin n))} {x : Inputs (Fin n)}
    (sat : ∀ p ∈ specs, p.2.Sat x p.1) (pool vaultA vaultB : Fin n)
    (at_ : PoolLeast specs pool vaultA vaultB) : (readDamm (l := l) pool vaultA vaultB).bounded x := by
  by_cases size : UInt64.ofNat (x.acct pool).data.size = 1112
  case neg =>
    unfold readDamm
    refine bind_bounded _ _ _ ?_ fun _ _ => bind_bounded _ _ _ trivial fun _ _ => bind_bounded _ _ _ trivial
      fun v read => bind_bounded _ _ _ trivial fun _ checked => ?_
    · exact trivial
    · obtain rfl := Except.ok.inj read
      exact absurd (beq_iff_eq.mp (Query.check_ok.mp checked)) size
  have p : ∀ (o : UInt64) (w : Nat), 0 < w → o.toNat + w ≤ 1112 → Fits x pool o w :=
    fun o w _ h => fits_of_size size h
  have q : ∀ (o : UInt64) (w : Nat), 0 < w → o.toNat + w ≤ 165 → Fits x vaultA o w :=
    fun o w s h => fits_of_specs sat _ o w s (at_.coin ▸ h)
  have r : ∀ (o : UInt64) (w : Nat), 0 < w → o.toNat + w ≤ 165 → Fits x vaultB o w :=
    fun o w s h => fits_of_specs sat _ o w s (at_.pc ▸ h)
  have longA : 165 ≤ (UInt64.ofNat (x.acct vaultA).data.size).toNat := by
    have := q 0 165 (by decide) (by decide)
    simpa [Fits, AccountRegion.fits] using this
  have longB : 165 ≤ (UInt64.ofNat (x.acct vaultB).data.size).toNat := by
    have := r 0 165 (by decide) (by decide)
    simpa [Fits, AccountRegion.fits] using this
  have vaults : (checkVault (l := l) pool vaultA Damm.vaultA Damm.mintA).bounded x ∧
      (checkVault (l := l) pool vaultB Damm.vaultB Damm.mintB).bounded x :=
    ⟨checkVault_bounded _ _ _ _ longA (p _ _ (by decide) (by decide)) (p _ _ (by decide) (by decide)),
      checkVault_bounded _ _ _ _ longB (p _ _ (by decide) (by decide)) (p _ _ (by decide) (by decide))⟩
  unfold readDamm keyEqConst
  repeat' first
    | with_reducible exact vaults.1
    | with_reducible exact vaults.2
    | exact trivial
    | exact ⟨trivial, trivial⟩
    | exact p _ _ (by decide) (by decide)
    | refine bind_bounded _ _ _ ?_ (fun _ _ => ?_)

/-- The places of the active bin and of its neighbours are inside a bin array. -/
theorem binAt_is (s : UInt64) : (56 + s % 70 * 144 : UInt64).toNat = 56 + (s % 70).toNat * 144 ∧ (s % 70).toNat < 70 := by
  have small : (s % 70).toNat < 70 := by
    rw [UInt64.toNat_mod]
    exact Nat.mod_lt _ (by decide)
  refine ⟨?_, small⟩
  rw [UInt64.toNat_add, UInt64.toNat_mul]
  simp only [UInt64.reduceToNat]
  omega

/-- A bin inside a bin array is read inside it. -/
theorem binSides_bounded {n l : Nat} {x : Inputs (Fin n)} (binArray : Fin n) (at_ : UInt64) (orders : Bool)
    (long : UInt64.ofNat (x.acct binArray).data.size = 10136) (inside : at_.toNat + 144 ≤ 10136) :
    (binSides (l := l) binArray at_ orders).bounded x := by
  have q : ∀ (o : UInt64) (w : Nat), o.toNat ≤ 140 → 0 < w → o.toNat + w ≤ 144 → Fits x binArray (at_ + o) w :=
    fun o w _ _ h => by
      refine fits_of_size long ?_
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      simp only [UInt64.reduceToNat]
      omega
  have first : Fits x binArray at_ 8 := fits_of_size long (by simp only [UInt64.reduceToNat]; omega)
  unfold binSides
  refine bind_bounded _ _ _ first fun _ _ => ?_
  refine bind_bounded _ _ _ (q _ _ (by decide) (by decide) (by decide)) fun _ _ => ?_
  refine bind_bounded _ _ _ (q _ _ (by decide) (by decide) (by decide)) fun _ _ => ?_
  refine bind_bounded _ _ _ (q _ _ (by decide) (by decide) (by decide)) fun _ _ => ?_
  exact bind_bounded _ _ _ (q _ _ (by decide) (by decide) (by decide)) fun _ _ => trivial

/-- The reads that say whether a DLMM pool takes limit orders are inside the pool. -/
theorem takesOrders_bounded {n l : Nat} {x : Inputs (Fin n)} (pool : Fin n)
    (size : UInt64.ofNat (x.acct pool).data.size = 904) : (takesOrders (l := l) pool).bounded x := by
  have p : ∀ (o : UInt64) (w : Nat), o.toNat + w ≤ 904 → Fits x pool o w :=
    fun o w h => fits_of_size size h
  unfold takesOrders pubkeyFieldEqConst
  repeat' first
    | exact trivial
    | exact p _ _ (by decide)
    | exact ⟨p _ _ (by decide), trivial⟩
    | refine bind_bounded _ _ _ ?_ (fun _ _ => ?_)

/-- The bin array is read only behind a check of its size. -/
theorem readDlmm_bounded {n l : Nat} {specs : List (Fin n × AccountSpec (Fin n))} {x : Inputs (Fin n)}
    (sat : ∀ p ∈ specs, p.2.Sat x p.1) (pool binArray : Fin n) (at_ : least specs pool = 287) :
    (readDlmm (l := l) pool binArray).bounded x := by
  have small : ∀ (o : UInt64) (w : Nat), 0 < w → o.toNat + w ≤ 287 → Fits x pool o w :=
    fun o w s h => fits_of_specs sat _ o w s (at_ ▸ h)
  by_cases size : UInt64.ofNat (x.acct pool).data.size = 904
  case neg =>
    unfold readDlmm keyEqConst
    refine bind_bounded _ _ _ trivial fun _ _ => bind_bounded _ _ _ trivial fun _ _ => bind_bounded _ _ _ trivial
      fun v read => bind_bounded _ _ _ trivial fun _ checked => ?_
    obtain rfl := Except.ok.inj read
    exact absurd (beq_iff_eq.mp (Query.check_ok.mp checked)) size
  have p : ∀ (o : UInt64) (w : Nat), 0 < w → o.toNat + w ≤ 904 → Fits x pool o w :=
    fun o w _ h => fits_of_size size h
  unfold readDlmm keyEqConst
  -- the pool's own reads, then the owner and the size of the bin array
  refine bind_bounded _ _ _ trivial fun _ _ => bind_bounded _ _ _ trivial fun _ _ => ?_
  refine bind_bounded _ _ _ trivial fun _ _ => bind_bounded _ _ _ trivial fun _ _ => ?_
  refine bind_bounded _ _ _ (p _ _ (by decide) (by decide)) fun _ _ => bind_bounded _ _ _ trivial fun _ _ => ?_
  refine bind_bounded _ _ _ (p _ _ (by decide) (by decide)) fun _ _ => bind_bounded _ _ _ trivial fun _ _ => ?_
  refine bind_bounded _ _ _ trivial fun _ _ => bind_bounded _ _ _ trivial fun _ _ => ?_
  refine bind_bounded _ _ _ trivial fun v read => bind_bounded _ _ _ trivial fun _ checked => ?_
  obtain rfl := Except.ok.inj read
  have long : UInt64.ofNat (x.acct binArray).data.size = 10136 := beq_iff_eq.mp (Query.check_ok.mp checked)
  have q : ∀ (o : UInt64) (w : Nat), 0 < w → o.toNat + w ≤ 10136 → Fits x binArray o w :=
    fun o w _ h => fits_of_size long h
  have at0 : ∀ s : UInt64, (56 + s % 70 * 144 : UInt64).toNat + 144 ≤ 10136 := fun s => by
    obtain ⟨is, small⟩ := binAt_is s
    omega
  have at_ : ∀ s o : UInt64, o.toNat ≤ 24 → Fits x binArray (56 + s % 70 * 144 + o) 8 := fun s o ho => by
    obtain ⟨is, small⟩ := binAt_is s
    refine q _ _ (by decide) ?_
    rw [UInt64.toNat_add, is, Nat.mod_eq_of_lt (by omega)]
    omega
  have up : ∀ s : UInt64,
      (pick (s % 70 < 70 - 1) (56 + s % 70 * 144 + 144) (56 + s % 70 * 144) : UInt64).toNat + 144 ≤ 10136 := fun s => by
    obtain ⟨is, small⟩ := binAt_is s
    by_cases above : s % 70 < 70 - 1
    · have lt : (s % 70).toNat < 69 := UInt64.lt_iff_toNat_lt.mp above
      rw [show decide (s % 70 < 70 - 1) = true from decide_eq_true above, show ∀ a b, pick true a b = a from fun _ _ => by
        simp [pick], UInt64.toNat_add, is]
      simp only [UInt64.reduceToNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [show decide (s % 70 < 70 - 1) = false from decide_eq_false above, show ∀ a b, pick false a b = b from
        fun _ _ => by simp [pick], is]
      omega
  have down : ∀ s : UInt64,
      (pick (s % 70 > 0) (56 + s % 70 * 144 - 144) (56 + s % 70 * 144) : UInt64).toNat + 144 ≤ 10136 := fun s => by
    obtain ⟨is, small⟩ := binAt_is s
    by_cases under : s % 70 > 0
    · have gt : 0 < (s % 70).toNat := UInt64.lt_iff_toNat_lt.mp under
      have le : (144 : UInt64) ≤ 56 + s % 70 * 144 := by
        rw [UInt64.le_iff_toNat_le, is]
        simp only [UInt64.reduceToNat]
        omega
      rw [show decide (s % 70 > 0) = true from decide_eq_true under, show ∀ a b, pick true a b = a from fun _ _ => by
        simp [pick], UInt64.toNat_sub_of_le _ _ le, is]
      simp only [UInt64.reduceToNat]
      omega
    · rw [show decide (s % 70 > 0) = false from decide_eq_false under, show ∀ a b, pick false a b = b from
        fun _ _ => by simp [pick], is]
      omega
  -- the array's discriminator and pool, the pool's active bin and the array's index
  refine bind_bounded _ _ _ (q _ _ (by decide) (by decide)) fun _ _ => bind_bounded _ _ _ trivial fun _ _ => ?_
  refine bind_bounded _ _ _ ⟨q _ _ (by decide) (by decide), trivial⟩ fun _ _ =>
    bind_bounded _ _ _ trivial fun _ _ => ?_
  refine bind_bounded _ _ _ (p _ _ (by decide) (by decide)) fun w _ => ?_
  refine bind_bounded _ _ _ (q _ _ (by decide) (by decide)) fun _ _ => bind_bounded _ _ _ trivial fun _ _ => ?_
  -- the limit orders, the active bin, its price and the neighbours
  refine bind_bounded _ _ _ (takesOrders_bounded _ size) fun _ _ =>
    bind_bounded _ _ _ (binSides_bounded _ _ _ long (at0 _)) fun _ _ => bind_bounded _ _ _ trivial fun _ _ => ?_
  refine bind_bounded _ _ _ (at_ _ _ (by decide)) fun _ _ => bind_bounded _ _ _ (at_ _ _ (by decide)) fun _ _ =>
    bind_bounded _ _ _ trivial fun _ _ => ?_
  exact bind_bounded _ _ _ (binSides_bounded _ _ _ long (up _)) fun _ _ =>
    bind_bounded _ _ _ (binSides_bounded _ _ _ long (down _)) fun _ _ => trivial

/-- The activation of a DLMM pool is read where `readVenue` read one: at its own size. -/
theorem checkActive_bounded {n l : Nat} {x : Inputs (Fin n)} (dlmm damm : Bool) (pool : Fin n) (slot time : UInt64)
    (one : dlmm = true → UInt64.ofNat (x.acct pool).data.size = 904)
    (two : damm = true → UInt64.ofNat (x.acct pool).data.size = 1112) :
    (checkActive (l := l) dlmm damm pool slot time).bounded x := by
  unfold checkActive
  change (if either dlmm damm then _ else _)
  split
  case isFalse => exact trivial
  next is =>
  cases da : damm
  case false =>
    have on : dlmm = true := by
      rw [da] at is
      cases d : dlmm
      · rw [d] at is; exact absurd is (by decide)
      · rfl
    have size := one on
    have p : ∀ (o : UInt64) (w : Nat), o.toNat + w ≤ 904 → Fits x pool o w := fun o w h => fits_of_size size h
    repeat' first
      | exact trivial
      | exact p _ _ (by decide)
      | exact ⟨p _ _ (by decide), trivial⟩
      | refine bind_bounded _ _ _ ?_ (fun _ _ => ?_)
  case true =>
    have size := two da
    have p : ∀ (o : UInt64) (w : Nat), o.toNat + w ≤ 1112 → Fits x pool o w := fun o w h => fits_of_size size h
    repeat' first
      | exact trivial
      | exact p _ _ (by decide)
      | exact ⟨p _ _ (by decide), trivial⟩
      | refine bind_bounded _ _ _ ?_ (fun _ _ => ?_)

theorem readVenue_bounded {n l : Nat} {specs : List (Fin n × AccountSpec (Fin n))} {x : Inputs (Fin n)}
    (sat : ∀ p ∈ specs, p.2.Sat x p.1) (venue : UInt64) (pool coinVault pcVault lpMint : Fin n) (time : UInt64)
    (at_ : PoolLeast specs pool coinVault pcVault) :
    (readVenue (l := l) venue pool coinVault pcVault lpMint time).bounded x := by
  change (if (venue == Venue.raydiumV4) then _ else _)
  split
  · exact readPool_bounded sat _ _ _ _ _ at_
  change (if (venue == Venue.raydiumCpmm) then _ else _)
  split
  · exact readCpmm_bounded sat _ _ _ _ _ at_
  change (if (venue == Venue.pumpSwap) then _ else _)
  split
  · exact readPump_bounded sat _ _ _ _ at_
  change (if (venue == Venue.meteoraDlmm) then _ else _)
  split
  · exact readDlmm_bounded sat _ _ at_.pool
  change (if (venue == Venue.raydiumClmm) then _ else _)
  split
  · exact readClmm_bounded sat _ _ _ _ at_
  change (if (venue == Venue.meteoraDamm) then _ else _)
  split
  · exact readDamm_bounded sat _ _ _ at_
  · exact bind_bounded _ _ _ trivial fun _ _ => readWhirl_bounded sat _ _ _ at_

theorem refresh_bounded (time : UInt64) : (refreshHandler time).toUpdateN.Bounded := by
  refine (refreshHandler time).bounded (show ∀ p ∈ (refreshHandler 0).specs, p.2.WellFormed by decide)
    (fun x _ sat _ => ?_)
  unfold refreshHandler at sat ⊢
  dsimp only at sat ⊢
  unfold readRefresh kindIs readState
  refine bind_bounded _ _ _ ?_ (fun _ _ => bind_bounded _ _ _ ?_ fun _ _ => bind_bounded _ _ _ ?_ fun _ _ =>
    bind_bounded _ _ _ ?_ fun _ _ =>
    bind_bounded _ _ _ (readVenue_bounded sat _ _ _ _ _ _ ⟨by decide, by decide, by decide⟩) fun _ _ => ?_)
  all_goals reads_inside sat
  all_goals exact checkConfig_bounded _ _

theorem refreshHop_bounded (time : UInt64) : (refreshHopHandler time).toUpdateN.Bounded := by
  refine (refreshHopHandler time).bounded (show ∀ p ∈ (refreshHopHandler 0).specs, p.2.WellFormed by decide)
    (fun x _ sat _ => ?_)
  unfold refreshHopHandler at sat ⊢
  dsimp only at sat ⊢
  unfold readRefreshHop kindIs readState
  refine bind_bounded _ _ _ ?_ (fun _ _ => bind_bounded _ _ _ ?_ fun _ _ => bind_bounded _ _ _ ?_ fun _ _ =>
    bind_bounded _ _ _ ?_ fun _ _ => bind_bounded _ _ _ ?_ fun _ _ => bind_bounded _ _ _ ?_ fun _ _ =>
    bind_bounded _ _ _ (readVenue_bounded sat _ _ _ _ _ _ ⟨by decide, by decide, by decide⟩) fun _ _ =>
    bind_bounded _ _ _ (readVenue_bounded sat _ _ _ _ _ _ ⟨by decide, by decide, by decide⟩) fun _ _ => ?_)
  all_goals reads_inside sat
  all_goals exact checkConfig_bounded _ _

theorem refreshPyth_bounded (time : UInt64) : (refreshPythHandler time).toUpdateN.Bounded := by
  refine (refreshPythHandler time).bounded (show ∀ p ∈ (refreshPythHandler 0).specs, p.2.WellFormed by decide)
    (fun x _ sat _ => ?_)
  unfold refreshPythHandler at sat ⊢
  dsimp only at sat ⊢
  unfold readRefreshPyth kindIs checkPyth
  reads_inside sat

/-- An AMM v4 pool and a CPMM pool that were read have their own sizes: the reads of `Init` beyond the smallest pool
rest on that. -/
theorem readVenue_long {n l : Nat} {x : Inputs (Fin n)} {venue : UInt64} {pool coinVault pcVault lpMint : Fin n}
    {time : UInt64} {p : PoolSeen} (h : (readVenue (l := l) venue pool coinVault pcVault lpMint time).eval x = .ok p) :
    (venue = Venue.raydiumV4 → UInt64.ofNat (x.acct pool).data.size = 752) ∧
      (venue = Venue.raydiumCpmm → UInt64.ofNat (x.acct pool).data.size = 637) ∧
      (venue = Venue.meteoraDlmm → UInt64.ofNat (x.acct pool).data.size = 904) ∧
      (venue = Venue.meteoraDamm → UInt64.ofNat (x.acct pool).data.size = 1112) := by
  change (if (venue == Venue.raydiumV4) then _ else _ : Except _ PoolSeen) = _ at h
  split at h
  · next is =>
    refine ⟨fun _ => ?_, fun other => absurd ((eq_of_beq is).symm.trans other) (by decide),
      fun other => absurd ((eq_of_beq is).symm.trans other) (by decide),
      fun other => absurd ((eq_of_beq is).symm.trans other) (by decide)⟩
    unfold readPool at h
    rw [Query.query_bind] at h
    obtain ⟨_, _, h⟩ := h
    rw [Query.query_bind] at h
    obtain ⟨_, _, h⟩ := h
    rw [Query.query_bind] at h
    obtain ⟨_, sized, h⟩ := h
    rw [Query.query_bind] at h
    obtain ⟨_, checked, _⟩ := h
    obtain rfl := Except.ok.inj sized
    exact beq_iff_eq.mp (Query.check_ok.mp checked)
  · next not =>
    refine ⟨fun is => absurd (beq_iff_eq.mpr is) not, fun is => ?_, fun is => ?_, fun is => ?_⟩
    case refine_3 =>
      subst is
      change (readDamm (l := l) pool coinVault pcVault).eval x = _ at h
      unfold readDamm at h
      rw [Query.query_bind] at h
      obtain ⟨_, _, h⟩ := h
      rw [Query.query_bind] at h
      obtain ⟨_, _, h⟩ := h
      rw [Query.query_bind] at h
      obtain ⟨_, sized, h⟩ := h
      rw [Query.query_bind] at h
      obtain ⟨_, checked, _⟩ := h
      obtain rfl := Except.ok.inj sized
      exact beq_iff_eq.mp (Query.check_ok.mp checked)
    case refine_2 =>
      subst is
      change (readDlmm (l := l) pool lpMint).eval x = _ at h
      unfold readDlmm at h
      rw [Query.query_bind] at h
      obtain ⟨_, _, h⟩ := h
      rw [Query.query_bind] at h
      obtain ⟨_, _, h⟩ := h
      rw [Query.query_bind] at h
      obtain ⟨_, sized, h⟩ := h
      rw [Query.query_bind] at h
      obtain ⟨_, checked, _⟩ := h
      obtain rfl := Except.ok.inj sized
      exact beq_iff_eq.mp (Query.check_ok.mp checked)
    change (if (venue == Venue.raydiumCpmm) then _ else _ : Except _ PoolSeen) = _ at h
    rw [show (venue == Venue.raydiumCpmm) = true from beq_iff_eq.mpr is, ite_eq_left rfl] at h
    unfold readCpmm at h
    rw [Query.query_bind] at h
    obtain ⟨_, _, h⟩ := h
    rw [Query.query_bind] at h
    obtain ⟨_, _, h⟩ := h
    rw [Query.query_bind] at h
    obtain ⟨_, sized, h⟩ := h
    rw [Query.query_bind] at h
    obtain ⟨_, checked, _⟩ := h
    obtain rfl := Except.ok.inj sized
    exact beq_iff_eq.mp (Query.check_ok.mp checked)

/-- A venue that is read is one of the seven. -/
theorem readVenue_known {n l : Nat} {x : Inputs (Fin n)} {venue : UInt64} {pool coinVault pcVault lpMint : Fin n}
    {time : UInt64} {p : PoolSeen} (h : (readVenue (l := l) venue pool coinVault pcVault lpMint time).eval x = .ok p)
    (v4 : venue ≠ Venue.raydiumV4) (c : (venue == Venue.raydiumCpmm) = false)
    (w : (venue == Venue.whirlpool) = false) (u : (venue == Venue.pumpSwap) = false)
    (m : (venue == Venue.meteoraDlmm) = false) (r : (venue == Venue.raydiumClmm) = false)
    (da : (venue == Venue.meteoraDamm) = false) : False := by
  change (if (venue == Venue.raydiumV4) then _ else _ : Except _ PoolSeen) = _ at h
  rw [show (venue == Venue.raydiumV4) = false from beq_eq_false_iff_ne.mpr v4] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  change (if (venue == Venue.raydiumCpmm) then _ else _ : Except _ PoolSeen) = _ at h
  rw [c] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  change (if (venue == Venue.pumpSwap) then _ else _ : Except _ PoolSeen) = _ at h
  rw [u] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  change (if (venue == Venue.meteoraDlmm) then _ else _ : Except _ PoolSeen) = _ at h
  rw [m] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  change (if (venue == Venue.raydiumClmm) then _ else _ : Except _ PoolSeen) = _ at h
  rw [r] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  change (if (venue == Venue.meteoraDamm) then _ else _ : Except _ PoolSeen) = _ at h
  rw [da] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [Query.query_bind] at h
  obtain ⟨_, known, _⟩ := h
  exact absurd (Query.check_ok.mp known) (by rw [w]; decide)

/-- The reads of a pool of `Init` that depend on its venue: the two mints, the two CPMM decimals and the token programs
that a CPMM pool names. -/
structure InitReads {n : Nat} (x : Inputs (Fin n)) (venue : UInt64) (pool : Fin n) : Prop where
  first : Fits x pool (firstMintAt venue) 32
  second : Fits x pool (secondMintAt venue) 32
  dec0 : Fits x pool (pick (venue == Venue.raydiumCpmm) Cpmm.dec0 0) 1
  dec1 : Fits x pool (pick (venue == Venue.raydiumCpmm) Cpmm.dec1 0) 1
  program : ∀ b : Bool,
    Fits x pool (pick (venue == Venue.raydiumCpmm) (pick b Cpmm.program1 Cpmm.program0) 0) 32

theorem initReads {n l : Nat} {specs : List (Fin n × AccountSpec (Fin n))} {x : Inputs (Fin n)}
    (sat : ∀ p ∈ specs, p.2.Sat x p.1) {venue : UInt64} {pool coinVault pcVault lpMint : Fin n} {time : UInt64}
    {p : PoolSeen} (at_ : least specs pool = 287)
    (h : (readVenue (l := l) venue pool coinVault pcVault lpMint time).eval x = .ok p) : InitReads x venue pool := by
  have long := readVenue_long h
  have small : ∀ (o : UInt64) (w : Nat), 0 < w → o.toNat + w ≤ 287 → Fits x pool o w :=
    fun o w s h => fits_of_specs sat _ o w s (at_ ▸ h)
  have mints : Fits x pool (firstMintAt venue) 32 ∧ Fits x pool (secondMintAt venue) 32 := by
    by_cases v4 : venue = Venue.raydiumV4
    · have size := long.1 v4
      subst v4
      exact ⟨fits_of_size size (by decide), fits_of_size size (by decide)⟩
    · have bound : (firstMintAt venue).toNat + 32 ≤ 287 ∧ (secondMintAt venue).toNat + 32 ≤ 287 := by
        unfold firstMintAt secondMintAt pick
        cases da : venue == Venue.meteoraDamm
        case true => simp [Damm.mintA, Damm.mintB]
        cases r : venue == Venue.raydiumClmm
        case true => simp [Clmm.mint0, Clmm.mint1]
        cases m : venue == Venue.meteoraDlmm
        case true => simp [Dlmm.mintX, Dlmm.mintY]
        cases u : venue == Venue.pumpSwap
        case true => simp [Pump.baseMint, Pump.quoteMint]
        cases w : venue == Venue.whirlpool
        case true => simp [Whirl.mintA, Whirl.mintB]
        cases c : venue == Venue.raydiumCpmm
        case true => simp [Cpmm.mint0, Cpmm.mint1]
        exact (readVenue_known h v4 c w u m r da).elim
      exact ⟨small _ _ (by decide) bound.1, small _ _ (by decide) bound.2⟩
  have cpmm : ∀ (o : UInt64) (w : Nat), 0 < w → w ≤ 32 → o.toNat + w ≤ 637 →
      Fits x pool (pick (venue == Venue.raydiumCpmm) o 0) w := by
    intro o w s narrow bound
    unfold pick
    cases c : venue == Venue.raydiumCpmm
    case true => exact fits_of_size (long.2.1 (eq_of_beq c)) bound
    exact small 0 w s (by rw [UInt64.toNat_zero]; omega)
  exact ⟨mints.1, mints.2, cpmm _ _ (by decide) (by decide) (by decide), cpmm _ _ (by decide) (by decide) (by decide),
    fun b => cpmm _ _ (by decide) (by decide) (by cases b <;> decide)⟩

/-- `reads_inside`, with the base mint's own reads and those that `InitReads` gives. They stand first: an offset that
depends on the venue is not inside by the specs. -/
macro "reads_inside_mint" sat:ident pool:ident hop:ident : tactic => `(tactic| repeat' first
  | with_reducible exact checkBaseMint_bounded $sat _ _ _ (by decide)
  | exact checkOpen_bounded $sat _ _ _ _ (by decide)
  | exact ⟨trivial, InitReads.program $pool _⟩
  | exact InitReads.program $pool _
  | exact InitReads.dec0 $pool
  | exact InitReads.dec1 $pool
  | exact ⟨trivial, InitReads.program $hop _⟩
  | exact InitReads.program $hop _
  | exact InitReads.dec0 $hop
  | exact InitReads.dec1 $hop
  | exact trivial
  | exact ⟨trivial, trivial⟩
  | exact fits_of_specs $sat _ _ _ (by decide) (by decide)
  | exact fits_of_specs $sat _ _ _ (by decide) (by unfold pick; split <;> decide)
  | exact ⟨trivial, fits_of_specs $sat _ _ _ (by decide) (by decide)⟩
  | exact ⟨trivial, fits_of_specs $sat _ _ _ (by decide) (by unfold pick; split <;> decide)⟩
  | exact ⟨fits_of_specs $sat _ _ _ (by decide) (by decide), fits_of_specs $sat _ _ _ (by decide) (by decide)⟩
  | refine bind_bounded _ _ _ ?_ (fun _ _ => ?_))

theorem init_bounded (slot time : UInt64) : (initHandler slot time).toUpdateN.Bounded := by
  refine (initHandler slot time).bounded (show ∀ p ∈ (initHandler 0 0).specs, p.2.WellFormed by decide)
    (fun x _ sat _ => ?_)
  unfold initHandler at sat ⊢
  dsimp only at sat ⊢
  unfold readInit initData decimalsOf
  refine bind_bounded _ _ _ ?_ (fun _ _ => bind_bounded _ _ _ trivial fun _ _ =>
    bind_bounded _ _ _ (readVenue_bounded sat _ _ _ _ _ _ ⟨by decide, by decide, by decide⟩) fun _ read => ?_)
  case refine_2 =>
    have pool := initReads sat (by decide) read
    refine bind_bounded _ _ _ (checkOpen_bounded sat _ 1 4 _ (by decide)) fun _ _ =>
      bind_bounded _ _ _ (checkActive_bounded _ _ 1 _ _ (fun is => (readVenue_long read).2.2.1 (eq_of_beq is))
        (fun is => (readVenue_long read).2.2.2 (eq_of_beq is))) fun _ _ =>
      bind_bounded _ _ _ (checkConfig_bounded _ 5) fun _ _ =>
      bind_bounded _ _ _ ⟨trivial, pool.first⟩ fun _ _ => bind_bounded _ _ _ ⟨trivial, pool.second⟩ fun _ _ =>
      bind_bounded _ _ _ pool.first fun _ _ => bind_bounded _ _ _ pool.second fun _ _ =>
      bind_bounded _ _ _ trivial fun _ _ =>
      bind_bounded _ _ _ (checkBaseMint_bounded sat _ _ 6 (by decide)) fun _ _ => ?_
    all_goals reads_inside_mint sat pool pool
  all_goals reads_inside sat

theorem initHop_bounded (slot time : UInt64) : (initHopHandler slot time).toUpdateN.Bounded := by
  refine (initHopHandler slot time).bounded (show ∀ p ∈ (initHopHandler 0 0).specs, p.2.WellFormed by decide)
    (fun x _ sat _ => ?_)
  unfold initHopHandler at sat ⊢
  dsimp only at sat ⊢
  unfold readInitHop initData decimalsOf
  refine bind_bounded _ _ _ ?_ (fun _ _ =>
    bind_bounded _ _ _ (readVenue_bounded sat _ _ _ _ _ _ ⟨by decide, by decide, by decide⟩) fun _ read =>
    bind_bounded _ _ _ (readVenue_bounded sat _ _ _ _ _ _ ⟨by decide, by decide, by decide⟩) fun _ hopRead => ?_)
  case refine_2 =>
    have pool := initReads sat (by decide) read
    have hop := initReads sat (by decide) hopRead
    refine bind_bounded _ _ _ (checkOpen_bounded sat _ 1 4 _ (by decide)) fun _ _ =>
      bind_bounded _ _ _ (checkOpen_bounded sat _ 5 8 _ (by decide)) fun _ _ =>
      bind_bounded _ _ _ (checkActive_bounded _ _ 1 _ _ (fun is => (readVenue_long read).2.2.1 (eq_of_beq is))
        (fun is => (readVenue_long read).2.2.2 (eq_of_beq is))) fun _ _ =>
      bind_bounded _ _ _ (checkActive_bounded _ _ 5 _ _ (fun is => (readVenue_long hopRead).2.2.1 (eq_of_beq is))
        (fun is => (readVenue_long hopRead).2.2.2 (eq_of_beq is))) fun _ _ =>
      bind_bounded _ _ _ trivial fun _ _ => bind_bounded _ _ _ (checkConfig_bounded _ 9) fun _ _ =>
      bind_bounded _ _ _ trivial fun _ _ => bind_bounded _ _ _ trivial fun _ _ =>
      bind_bounded _ _ _ trivial fun _ _ => bind_bounded _ _ _ trivial fun _ _ =>
      bind_bounded _ _ _ ⟨trivial, pool.first⟩ fun _ _ => bind_bounded _ _ _ ⟨trivial, pool.second⟩ fun _ _ =>
      bind_bounded _ _ _ pool.first fun _ _ => bind_bounded _ _ _ pool.second fun _ _ =>
      bind_bounded _ _ _ trivial fun _ _ => bind_bounded _ _ _ trivial fun _ _ =>
      bind_bounded _ _ _ trivial fun _ _ => bind_bounded _ _ _ trivial fun _ _ =>
      bind_bounded _ _ _ hop.first fun _ _ => bind_bounded _ _ _ hop.second fun _ _ =>
      bind_bounded _ _ _ hop.first fun _ _ => bind_bounded _ _ _ hop.second fun _ _ =>
      bind_bounded _ _ _ trivial fun _ _ =>
      bind_bounded _ _ _ (checkBaseMint_bounded sat _ _ 10 (by decide)) fun _ _ => ?_
    all_goals reads_inside_mint sat pool hop
  all_goals reads_inside sat

theorem initPyth_bounded : initPythHandler.toUpdateN.Bounded := by
  refine initPythHandler.bounded (by decide) (fun x _ sat _ => ?_)
  unfold initPythHandler at sat ⊢
  dsimp only at sat ⊢
  unfold readInitPyth readInitPyth.readFeed
  reads_inside sat

/-- A list of words whose places are all inside the price account. -/
theorem inside (fs : Contract.Words) (h : (fs.all fun f => decide (f.1.toNat + 8 ≤ 304)) = true) :
    Contract.Fits 304 fs := fun f member => of_decide_eq_true (List.all_eq_true.mp h f member)

theorem refresh_safe (time : UInt64) : (refreshHandler time).toUpdateN.Safe :=
  (refreshHandler time).safe (tSpecs := fun _ => priceSpec) (fun i j ne => absurd (Subsingleton.elim i j) ne)
    (fun _ => List.Mem.head _) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => inside _ rfl)
theorem refreshHop_safe (time : UInt64) : (refreshHopHandler time).toUpdateN.Safe :=
  (refreshHopHandler time).safe (tSpecs := fun _ => priceSpec) (fun i j ne => absurd (Subsingleton.elim i j) ne)
    (fun _ => List.Mem.head _) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => inside _ rfl)
theorem refreshPyth_safe (time : UInt64) : (refreshPythHandler time).toUpdateN.Safe :=
  (refreshPythHandler time).safe (tSpecs := fun _ => priceSpec) (fun i j ne => absurd (Subsingleton.elim i j) ne)
    (fun _ => List.Mem.head _) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => inside _ rfl)
theorem init_safe (slot time : UInt64) : (initHandler slot time).toUpdateN.Safe :=
  (initHandler slot time).safe (tSpecs := fun _ => freshSpec) (fun i j ne => absurd (Subsingleton.elim i j) ne)
    (fun _ => List.Mem.head _) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => inside _ rfl)
theorem initHop_safe (slot time : UInt64) : (initHopHandler slot time).toUpdateN.Safe :=
  (initHopHandler slot time).safe (tSpecs := fun _ => freshSpec) (fun i j ne => absurd (Subsingleton.elim i j) ne)
    (fun _ => List.Mem.head _) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => inside _ rfl)
theorem initPyth_safe : initPythHandler.toUpdateN.Safe :=
  initPythHandler.safe (tSpecs := fun _ => freshSpec) (fun i j ne => absurd (Subsingleton.elim i j) ne)
    (fun _ => List.Mem.head _) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => inside _ rfl)

/-! ### An accepted call -/

/-- What an accepted call of the handler `H` did, where the price account is the first of its accounts: it had exactly
the declared accounts, all different, and at least `len` bytes of data; its checks passed; it read `v` and calculated
`new`; it wrote the words of `new` into the data of the price account and changed nothing else, no balance, no owner, no
length and no other account; and it called no program. -/
structure Accepted {op : UInt8} {n : Nat} {len : UInt64} {α β : Type} (d : Attempt entry op (n + 1))
    (H : Handler 1 (Fin (n + 1)) len α β) (v : α) (new : β) : Prop where
  count : d.metas.length = n + 1
  distinct : d.Distinct
  long : len.toNat ≤ d.ix.size
  specs : ∀ p ∈ H.specs, p.2.Sat d.inputs p.1
  read : H.read.eval d.inputs = .ok v
  computed : (H.compute v d.c.slot).eval = .ok new
  live : (d.c.acctOrEmpty (d.key 0)).lamports ≠ 0
  owner : (d.c.acctOrEmpty (d.key 0)).owner = d.pid
  size : (d.c.acctOrEmpty (d.key 0)).data.size = 304
  data : (d.committed.acctOrEmpty (d.key 0)) = { d.c.acctOrEmpty (d.key 0) with
    data := applyWordsBytes (d.c.acctOrEmpty (d.key 0)).data (H.fields 0 v d.c.slot new).words }
  after : (d.after.acctOrEmpty (d.key 0)) = d.committed.acctOrEmpty (d.key 0)
  only : d.OnlyChanges [d.key 0]
  silent : d.calls = []

/-- The price account of a handler: owned by the program, 304 bytes, with lamports. -/
theorem held_of_sat {op : UInt8} {n : Nat} (d : Attempt entry op (n + 1)) (spec : AccountSpec (Fin (n + 1)))
    (owner : spec.owner = .program) (exact_ : spec.exactSize = some 304) (sat : spec.Sat d.inputs 0) :
    (d.c.acctOrEmpty (d.key 0)).lamports ≠ 0 ∧ (d.c.acctOrEmpty (d.key 0)).owner = d.pid ∧
      (d.c.acctOrEmpty (d.key 0)).data.size = 304 := by
  have small : (d.c.acctOrEmpty (d.key 0)).data.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
      (d.fits.2.1 (d.metas[0]'(Nat.lt_of_lt_of_le (Nat.succ_pos n) d.enough)) (List.getElem_mem _))
  refine ⟨sat.lamports (by rw [owner]; rfl), ?_, ?_⟩
  · have own := sat.owner
    rw [owner] at own
    exact own
  · have size := congrArg UInt64.toNat (sat.exactSize 304 exact_)
    rw [UInt64.toNat_ofNat'] at size
    exact (Nat.mod_eq_of_lt small).symm.trans size

theorem accepted {op : UInt8} {n : Nat} {len : UInt64} {α β : Type} (d : Attempt entry op (n + 1))
    (h : ClockNow → Handler 1 (Fin (n + 1)) len α β) (spec : AccountSpec (Fin (n + 1)))
    (member : (op, CheckedDispatch.exactly (n + 1) (Handler.entryTimed h getClockNow errAccounts)) ∈ rows)
    (safe : (h ⟨d.c.slot, d.c.unixTimestamp⟩).toUpdateN.Safe)
    (bound : (h ⟨d.c.slot, d.c.unixTimestamp⟩).toUpdateN.Bounded)
    (quiet : ∀ v slot new p, (h ⟨d.c.slot, d.c.unixTimestamp⟩).after v slot new p = Pure.pure ())
    (target : (h ⟨d.c.slot, d.c.unixTimestamp⟩).targets 0 = 0)
    (listed : (0, spec) ∈ (h ⟨d.c.slot, d.c.unixTimestamp⟩).specs)
    (owner : spec.owner = .program) (exact_ : spec.exactSize = some 304) (fits : n + 1 < 2 ^ 64) (ok : d.ok) :
    ∃ v new, Accepted d (h ⟨d.c.slot, d.c.unixTimestamp⟩) v new := by
  obtain ⟨count, ran⟩ := ran_timed d _ table member ok fits unique
  have long := long_of_ran (fun slot => h ⟨slot, d.c.unixTimestamp⟩) safe bound d.fits ran fits
  obtain ⟨_, distinct, specs, v, new, read, computed⟩ :=
    met_of_ran d (fun slot => h ⟨slot, d.c.unixTimestamp⟩) safe bound count ran fits
  obtain ⟨_, v', new', _, -, read', computed', -, silent, wrote⟩ :=
    Handler.ran_quiet (fun slot => h ⟨slot, d.c.unixTimestamp⟩) safe bound quiet d.fits ran fits
  obtain rfl : v' = v := Except.ok.inj (read'.symm.trans read)
  obtain rfl : new' = new := Except.ok.inj (computed'.symm.trans computed)
  obtain ⟨live, owned, size⟩ := held_of_sat d spec owner exact_ (specs _ listed)
  have mine : (d.key 0, ((h ⟨d.c.slot, d.c.unixTimestamp⟩).fields 0 v' d.c.slot new').words) ∈
      List.ofFn fun i : Fin 1 => (d.key ((h ⟨d.c.slot, d.c.unixTimestamp⟩).targets i),
        ((h ⟨d.c.slot, d.c.unixTimestamp⟩).fields i v' d.c.slot new').words) :=
    List.mem_ofFn.mpr ⟨0, by rw [target]⟩
  have data := d.newData ok wrote mine List.not_mem_nil live (R := ByteArray) id
  have stays : (d.after.acctOrEmpty (d.key 0)).lamports ≠ 0 := by
    change d.after.acctOrEmpty (d.key 0) = _ at data
    rw [data]
    exact live
  have same := committed_after d ok _ stays
  refine ⟨v', new', count, distinct, long, specs, read, computed, live, owned, size, ?_, same, ?_, silent⟩
  · rw [← same]
    change d.after.acctOrEmpty (d.key 0) = _ at data
    rw [data, afterWrites_data]
    rfl
  · refine d.onlyChanges wrote (fun p member => ?_) (fun _ m => nomatch m)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact List.mem_singleton.mpr (congrArg d.key target)

theorem init_accepted (d : Attempt entry 0 7) (ok : d.ok) :
    ∃ v b, Accepted d (initHandler d.c.slot d.c.unixTimestamp) v b :=
  accepted d (fun now => initHandler now.slot now.unixTime) freshSpec init_row (init_safe _ _) (init_bounded _ _)
    (fun _ _ _ _ => rfl) rfl (List.Mem.head _) rfl rfl (by decide) ok

theorem initHop_accepted (d : Attempt entry 1 11) (ok : d.ok) :
    ∃ v b, Accepted d (initHopHandler d.c.slot d.c.unixTimestamp) v b :=
  accepted d (fun now => initHopHandler now.slot now.unixTime) freshSpec initHop_row (initHop_safe _ _)
    (initHop_bounded _ _) (fun _ _ _ _ => rfl) rfl (List.Mem.head _) rfl rfl (by decide) ok

theorem refresh_accepted (d : Attempt entry 2 6) (ok : d.ok) :
    ∃ v r, Accepted d (refreshHandler d.c.unixTimestamp) v r :=
  accepted d (fun now => refreshHandler now.unixTime) priceSpec refresh_row (refresh_safe _) (refresh_bounded _)
    (fun _ _ _ _ => rfl) rfl (List.Mem.head _) rfl rfl (by decide) ok

theorem refreshHop_accepted (d : Attempt entry 3 10) (ok : d.ok) :
    ∃ v r, Accepted d (refreshHopHandler d.c.unixTimestamp) v r :=
  accepted d (fun now => refreshHopHandler now.unixTime) priceSpec refreshHop_row (refreshHop_safe _)
    (refreshHop_bounded _) (fun _ _ _ _ => rfl) rfl (List.Mem.head _) rfl rfl (by decide) ok

theorem initPyth_accepted (d : Attempt entry 4 2) (ok : d.ok) :
    ∃ v b, Accepted d initPythHandler v b :=
  accepted d (fun _ => initPythHandler) freshSpec initPyth_row initPyth_safe initPyth_bounded
    (fun _ _ _ _ => rfl) rfl (List.Mem.head _) rfl rfl (by decide) ok

theorem refreshPyth_accepted (d : Attempt entry 5 2) (ok : d.ok) :
    ∃ v r, Accepted d (refreshPythHandler d.c.unixTimestamp) v r :=
  accepted d (fun now => refreshPythHandler now.unixTime) priceSpec refreshPyth_row (refreshPyth_safe _)
    (refreshPyth_bounded _) (fun _ _ _ _ => rfl) rfl (List.Mem.head _) rfl rfl (by decide) ok

end PerpUpG0004.PriceRuns
