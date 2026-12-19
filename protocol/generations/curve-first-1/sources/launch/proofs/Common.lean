/-
  SPDX-License-Identifier: Apache-2.0
  Shared infrastructure for the curve-first-1 Launch proofs (no theorem about PerpUp behaviour lives here).

  Level (S): everything below is about the Lean source of `PerpUpCurveFirst.Launch` (sources/launch/Launch.lean,
  imported unchanged) under lean-svm 3a065765 source semantics (`SolanaM = SvmState → SvmStep`). Nothing here is
  about the compiled ELF.

  `launch% f` names the private definition `f` of Launch.lean (Launch.lean marks its handlers `private`); the
  same mechanism as upstream's `simplePrivate%` (percolator-lean Percolator/Verify/AbstractSimpleSpecs.lean).
-/
import Lean
import LeanSVM
import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.DoStep
import LeanSVM.Verify.UInt64ArithAuto
import LeanSVM.Verify.MathSpecs
import PerpUpCurveFirst.Launch

set_option synthInstance.maxSize 4096

namespace PerpUpCurveFirst.LaunchProofs

open Lean Elab Term Tactic Meta

/-- The private Launch definition `id` as a term. -/
elab "launch% " id:ident : term => do
  let n := mkPrivateNameCore `PerpUpCurveFirst.Launch (`PerpUpCurveFirst.Launch ++ id.getId)
  unless (← getEnv).contains n do throwError "launch%: no private definition {id.getId} in Launch.lean"
  pure (mkConst n)

/-- Unfold the private Launch definition `id` in hypothesis `h`. -/
elab "launch_unfold " id:ident " at " h:ident : tactic => withMainContext do
  let n := mkPrivateNameCore `PerpUpCurveFirst.Launch (`PerpUpCurveFirst.Launch ++ id.getId)
  let fvarId ← getFVarId h
  liftMetaTactic1 fun g => do
    let r ← unfoldLocalDecl g fvarId n
    pure (some r)

/-- Unfold the private Launch definition `id` in the goal. -/
elab "launch_unfold_goal " id:ident : tactic => withMainContext do
  let n := mkPrivateNameCore `PerpUpCurveFirst.Launch (`PerpUpCurveFirst.Launch ++ id.getId)
  liftMetaTactic1 fun g => do
    let r ← unfoldTarget g n
    pure (some r)

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel PerpUpCurveFirst.Launch PerpUpCurveFirst.LaunchTerms

/-! ### Runtime layout assumptions (explicit hypotheses, never proved here)

  `StackOk s`: `1024 ≤ stackSp ≤ 0x300000000` (STACK_MEM_HI); no lower bound of the stack region is imposed.
  `InInput p n`: the `n` bytes at `p` lie above the stack region (the serialized input region of Agave starts at
  `ACC_MEM_LO = 0x400000000`) without wrapping. Both hold for every pointer the loader hands to the program; they
  are hypotheses because the source semantics quantifies over arbitrary pointers. -/

/-- `1024 ≤ stackSp ≤ STACK_MEM_HI (0x300000000)`. -/
def StackOk (s : SvmState) : Prop := 1024 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat

/-- `n` bytes at `p` lie above the stack region, without wrapping. -/
def InInput (p : Ptr) (n : Nat) : Prop := STACK_MEM_HI.toNat ≤ p.toNat ∧ p.toNat + n < 2 ^ 64


/-- `nowTs` (Launch.lean) returns the Clock sysvar's `unix_timestamp` field of the state and only writes its
    40-byte stack buffer below the stack pointer. -/
theorem nowTs_spec {s s' : SvmState} {ts : UInt64} (hS : StackOk s)
    (h : (launch% nowTs) s = .ok ts s') :
    ts = s.unixTimestamp ∧
    s' = { s with stackSp := s.stackSp - 40, mem := s'.mem } ∧
    (∀ x : UInt64, (s.stackSp).toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  launch_unfold nowTs at h
  simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, loadU64, rawLoadU64_ok_iff] at h
  rcases h with ⟨buf, s1, ⟨hbuf, rfl⟩, rc, s2, hclk, _, s3, ⟨hrc, rfl⟩, rfl, rfl⟩
  have hAlign : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  rw [hAlign] at hbuf
  obtain ⟨hlo, hhi⟩ := hS
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    rw [u64_sub_toNat_noWrap (by rw [h40]; omega), h40]
  subst hbuf
  have hne : (s.stackSp - 40 == 0) = false := by
    apply beq_false_of_ne; intro h0; rw [h0] at hSub; simp at hSub; omega
  unfold sysGetClock at hclk
  rw [hne] at hclk; simp only [Bool.false_eq_true, ↓reduceIte] at hclk
  split at hclk
  · cases hclk
  · cases hclk
    refine ⟨by simp, rfl, ?_⟩
    intro x hx
    have hb := (s.stackSp - 40).toNat_lt
    have k8 : (8 : UInt64).toNat = 8 := rfl
    have k16 : (16 : UInt64).toNat = 16 := rfl
    have k24 : (24 : UInt64).toNat = 24 := rfl
    have k32 : (32 : UInt64).toNat = 32 := rfl
    have e8 : (s.stackSp - 40 + 8).toNat = (s.stackSp - 40).toNat + 8 := by rw [u64_add_toNat_noWrap (by rw [k8]; omega), k8]
    have e16 : (s.stackSp - 40 + 16).toNat = (s.stackSp - 40).toNat + 16 := by rw [u64_add_toNat_noWrap (by rw [k16]; omega), k16]
    have e24 : (s.stackSp - 40 + 24).toNat = (s.stackSp - 40).toNat + 24 := by rw [u64_add_toNat_noWrap (by rw [k24]; omega), k24]
    have e32 : (s.stackSp - 40 + 32).toNat = (s.stackSp - 40).toNat + 32 := by rw [u64_add_toNat_noWrap (by rw [k32]; omega), k32]
    rw [mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; rw [e32]; simp; omega),
      mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; rw [e24]; simp; omega),
      mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; rw [e16]; simp; omega),
      mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; rw [e8]; simp; omega),
      mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; simp; omega)]

/-! ### Read-only Launch helpers are pure (the state is unchanged by any successful run) -/

instance keyIs_pure (p : Ptr) (w0 w1 w2 w3 : UInt64) : PureOp ((launch% keyIs) p w0 w1 w2 w3) :=
  ⟨by launch_unfold_goal keyIs; exact PureOp.pureM⟩
instance requireKey_pure (a : AccountView) (w0 w1 w2 w3 : UInt64) :
    PureOp ((launch% requireKey) a w0 w1 w2 w3) := ⟨by launch_unfold_goal requireKey; exact PureOp.pureM⟩
instance sameKey_pure (a : AccountView) (k : Ptr) : PureOp ((launch% sameKey) a k) :=
  ⟨by launch_unfold_goal sameKey; exact PureOp.pureM⟩
instance requireProgram_pure (a : AccountView) (w0 w1 w2 w3 : UInt64) :
    PureOp ((launch% requireProgram) a w0 w1 w2 w3) := ⟨by launch_unfold_goal requireProgram; exact PureOp.pureM⟩
instance requireTokenProgram_pure (a : AccountView) : PureOp ((launch% requireTokenProgram) a) :=
  ⟨by launch_unfold_goal requireTokenProgram; exact PureOp.pureM⟩
instance requireTokenAccount_pure (a : AccountView) (m : Ptr) : PureOp ((launch% requireTokenAccount) a m) :=
  ⟨by launch_unfold_goal requireTokenAccount; exact PureOp.pureM⟩
instance loadCurve_pure (a : AccountView) (p : Ptr) : PureOp ((launch% loadCurve) a p) :=
  ⟨by launch_unfold_goal loadCurve; exact PureOp.pureM⟩
instance checkTradeAccounts_pure (c : Ptr) (a b d e f : AccountView) :
    PureOp ((launch% checkTradeAccounts) c a b d e f) :=
  ⟨by launch_unfold_goal checkTradeAccounts; exact PureOp.pureM⟩

/-- A successful pure step leaves the state unchanged: the existential intermediate state of a flattened run is
    the state the step started from. -/
theorem exists_pure_ok {α : Type} {m : SolanaM α} [hm : PureOp m] {s : SvmState} {P : α → SvmState → Prop} :
    (∃ a s1, m s = .ok a s1 ∧ P a s1) ↔ ∃ a, m s = .ok a s ∧ P a s := by
  constructor
  · rintro ⟨a, s1, h1, h2⟩
    have := hm.pureM s a s1 h1
    subst this
    exact ⟨a, h1, h2⟩
  · rintro ⟨a, h1, h2⟩
    exact ⟨a, s, h1, h2⟩

/-- A successful run of a two-armed `if` ran one of its arms. -/
theorem ite_ok_iff {α : Type} {c : Prop} [Decidable c] {f g : SolanaM α} {s t : SvmState} {r : α} :
    (if c then f else g) s = .ok r t ↔ (c ∧ f s = .ok r t) ∨ (¬ c ∧ g s = .ok r t) := by
  by_cases h : c <;> simp [h]

/-- Flattens a successful run `h : m s = .ok r t` into a conjunction of the facts of each step, eliminating the
    intermediate states of loads, stores, guards and pure Launch helpers. -/
macro "launch_flatten " "at " h:ident : tactic =>
  `(tactic| simp only [AccountView.isWritable, AccountView.isSigner, AccountView.isExecutable,
      AccountView.dataLen, AccountView.readDataU64, AccountView.readDataU8, AccountView.lamports, loadU64, loadU8,
      loadU32, storeU64, storeU8, bind_ok_iff, rawLoadU8_ok_iff, rawLoadU32_ok_iff, rawLoadU64_ok_iff,
      rawStoreU8_ok_iff, rawStoreU64_ok_iff, require_ok_iff, pure_ok_iff, pubkeyEq_ok_iff, checkedAdd64_ok_iff,
      exists_pure_ok, ite_ok_iff, and_assoc, exists_eq_left, exists_and_left, exists_const] at $h:ident)

/-! ### Memory frames -/

/-- Two states agree on every byte at or above the stack region's upper end. -/
def AgreeAbove (s1 s : SvmState) : Prop := ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s.mem x

theorem AgreeAbove.trans {s1 s2 s3 : SvmState} (h1 : AgreeAbove s1 s2) (h2 : AgreeAbove s2 s3) :
    AgreeAbove s1 s3 := fun x hx => (h1 x hx).trans (h2 x hx)

theorem AgreeAbove.readU64 {s1 s : SvmState} (h : AgreeAbove s1 s) {p : Ptr} (hp : InInput p 8) :
    s1.readU64 p = s.readU64 p :=
  readU64_eq_of_memEqRange (by have := hp.2; omega) fun x hx => h x (by
    have := hx.1; have := hp.1; omega)

theorem AgreeAbove.readU8 {s1 s : SvmState} (h : AgreeAbove s1 s) {p : Ptr} (hp : InInput p 1) :
    s1.readU8 p = s.readU8 p := h p hp.1

/-- `InInput` of a sub-span at a constant offset. -/
theorem InInput.sub {p : Ptr} {n : Nat} (h : InInput p n) (k m : Nat) (hk : k < 2 ^ 64) (hkm : k + m ≤ n) :
    InInput (p + UInt64.ofNat k) m := by
  have hk' : (UInt64.ofNat k).toNat = k := by simp; omega
  have e : (p + UInt64.ofNat k).toNat = p.toNat + k := by
    rw [u64_add_toNat_noWrap (by rw [hk']; have := h.2; omega), hk']
  exact ⟨by rw [e]; have := h.1; omega, by rw [e]; have := h.2; omega⟩

/-- `mulDiv64` (floor) as called by the Launch: the exact floor quotient, and no byte at or above the stack
    region changes. -/
theorem mulDiv64_run {a b d q : UInt64} {s s' : SvmState} (hS : MathSpecs.StackRoom s 8)
    (h : Math.mulDiv64 a b d s = .ok q s') :
    q.toNat = a.toNat * b.toNat / d.toNat ∧ 0 < d.toNat ∧ AgreeAbove s' s ∧
    MathSpecs.StackStep s s' 8 := by
  obtain ⟨hd, hq, -, -, hstep, hframe, -, -⟩ := MathSpecs.mulDiv64_full_spec a b d q s s' hS h
  exact ⟨hq, hd, fun x hx => hframe x (by omega), hstep⟩

/-- `mulDiv64Ceil` as called by the Launch: the exact ceiling quotient, and no byte at or above the stack
    region changes. -/
theorem mulDiv64Ceil_run {a b d q : UInt64} {s s' : SvmState} (hS : MathSpecs.StackRoom s 8)
    (h : Math.mulDiv64Ceil a b d s = .ok q s') :
    q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat ∧ 0 < d.toNat ∧ AgreeAbove s' s ∧
    MathSpecs.StackStep s s' 8 := by
  obtain ⟨hd, hq, -, -, -, hstep, hframe, -, -⟩ := MathSpecs.mulDiv64Ceil_full_spec a b d q s s' hS h
  refine ⟨?_, hd, fun x hx => hframe x (by omega), hstep⟩
  rw [hq]; rfl

/-- Reads after the three trailing curve stores of Sell and Buy (offsets 128, 112, 120). -/
theorem curveStores_read {u : SvmState} {c v1 v2 v3 : UInt64} (hc : InInput c 288) :
    let t := ((u.writeU64 (c + OFF_RESERVE) v1).writeU64 (c + OFF_VQUOTE) v2).writeU64 (c + OFF_VSHARES) v3
    t.readU64 (c + OFF_RESERVE) = v1 ∧ t.readU64 (c + OFF_VQUOTE) = v2 ∧ t.readU64 (c + OFF_VSHARES) = v3 ∧
    ∀ p : Ptr, p.toNat + 8 ≤ 2 ^ 64 → spansDisjoint c 288 p 8 → t.readU64 p = u.readU64 p := by
  intro t
  have hcl := hc.2
  have o128 : (c + OFF_RESERVE).toNat = c.toNat + 128 := by
    rw [u64_add_toNat_noWrap (by simp [OFF_RESERVE]; omega)]; rfl
  have o112 : (c + OFF_VQUOTE).toNat = c.toNat + 112 := by
    rw [u64_add_toNat_noWrap (by simp [OFF_VQUOTE]; omega)]; rfl
  have o120 : (c + OFF_VSHARES).toNat = c.toNat + 120 := by
    rw [u64_add_toNat_noWrap (by simp [OFF_VSHARES]; omega)]; rfl
  have k8 : (8 : UInt64).toNat = 8 := rfl
  have k288 : (288 : UInt64).toNat = 288 := rfl
  refine ⟨?_, ?_, readU64_writeU64_same' _ _ _, ?_⟩
  · show (((u.writeU64 _ v1).writeU64 _ v2).writeU64 _ v3).readU64 _ = v1
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega),
      readU64_writeU64_same']
  · show (((u.writeU64 _ v1).writeU64 _ v2).writeU64 _ v3).readU64 _ = v2
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega),
      readU64_writeU64_same']
  · intro p hp hd
    unfold spansDisjoint at hd
    rw [k288, k8] at hd
    show (((u.writeU64 _ v1).writeU64 _ v2).writeU64 _ v3).readU64 _ = _
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) hp (by unfold spansDisjoint; omega),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) hp (by unfold spansDisjoint; omega),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) hp (by unfold spansDisjoint; omega)]

/-- Reads after the three trailing curve stores of the purchase (`buyCore`: offsets 112, 120, 128). -/
theorem curveStoresBuy_read {u : SvmState} {c v1 v2 v3 : UInt64} (hc : InInput c 288) :
    let t := ((u.writeU64 (c + OFF_VQUOTE) v1).writeU64 (c + OFF_VSHARES) v2).writeU64 (c + OFF_RESERVE) v3
    t.readU64 (c + OFF_VQUOTE) = v1 ∧ t.readU64 (c + OFF_VSHARES) = v2 ∧ t.readU64 (c + OFF_RESERVE) = v3 ∧
    ∀ p : Ptr, p.toNat + 8 ≤ 2 ^ 64 → spansDisjoint c 288 p 8 → t.readU64 p = u.readU64 p := by
  intro t
  have hcl := hc.2
  have o128 : (c + OFF_RESERVE).toNat = c.toNat + 128 := by
    rw [u64_add_toNat_noWrap (by simp [OFF_RESERVE]; omega)]; rfl
  have o112 : (c + OFF_VQUOTE).toNat = c.toNat + 112 := by
    rw [u64_add_toNat_noWrap (by simp [OFF_VQUOTE]; omega)]; rfl
  have o120 : (c + OFF_VSHARES).toNat = c.toNat + 120 := by
    rw [u64_add_toNat_noWrap (by simp [OFF_VSHARES]; omega)]; rfl
  have k8 : (8 : UInt64).toNat = 8 := rfl
  have k288 : (288 : UInt64).toNat = 288 := rfl
  refine ⟨?_, ?_, readU64_writeU64_same' _ _ _, ?_⟩
  · show (((u.writeU64 _ v1).writeU64 _ v2).writeU64 _ v3).readU64 _ = v1
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega),
      readU64_writeU64_same']
  · show (((u.writeU64 _ v1).writeU64 _ v2).writeU64 _ v3).readU64 _ = v2
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega),
      readU64_writeU64_same']
  · intro p hp hd
    unfold spansDisjoint at hd
    rw [k288, k8] at hd
    show (((u.writeU64 _ v1).writeU64 _ v2).writeU64 _ v3).readU64 _ = _
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) hp (by unfold spansDisjoint; omega),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) hp (by unfold spansDisjoint; omega),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) hp (by unfold spansDisjoint; omega)]

/-- `loadCurve` returns the curve's data pointer and checks writable, size and magic, all in the given state. -/
theorem loadCurve_spec {curve program c : Ptr} {s s' : SvmState}
    (h : (launch% loadCurve) curve program s = .ok c s') :
    s' = s ∧ c = AccountView.dataPtr curve ∧
    s.readU64 (curve + ABI.accDataLenOffset) = CURVE_SIZE ∧
    s.readU64 (AccountView.dataPtr curve + OFF_MAGIC) = CURVE_MAGIC := by
  have hs := (loadCurve_pure curve program).pureM s c s' h
  subst hs
  launch_unfold loadCurve at h
  launch_flatten at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨rfl, h.2.2.1, h.1.2, h.2.1⟩

end PerpUpCurveFirst.LaunchProofs

