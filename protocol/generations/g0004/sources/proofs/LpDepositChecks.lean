/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Checks on the execution of a deposit (LpDepositValue.lean). The `#guard` lines execute `executeLpRequest` in states built from
  bytes, on every way that a deposit can end, and evaluate that the run is accepted and what `Delivered` and `Balances` say: tests
  by evaluation, not proofs. The Token program is the runtime's own model of it; Core is the stand-in of the earlier checks. That
  the premises of the theorem hold together is proved for one state (`deposit_met`).
-/
import PerpUpG0004.LpLeavingChecks
import PerpUpG0004.LpDepositValue

set_option autoImplicit false
set_option maxRecDepth 8000

namespace PerpUpG0004.LpDepositChecks

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpHistoryChecks (exit accepted)
open PerpUpG0004.LpLeavingChecks (byUser)
open PerpUpG0004.LpSteps (Usable tokenProgram)
open PerpUpG0004.LpAccounts (role held nameOf)
open PerpUpG0004.LpFigures (supplyOf)
open PerpUpG0004.LpRedeemSteps (ClosedRequest)
open PerpUpG0004.LpFeesSettled (capitalOf)
open PerpUpG0004.LpDepositValue (amountOf userOf Entry)
open PerpUpG0004.LpTokens (Exact exact_model)
open PerpUpG0004.LpRedeemChecks (all19 sizes apart base_at)
open PerpUpG0004.CallFrame (Sized Spaced)
open PerpUpG0004.CurveChecks (arr prog base putKey room sized_all put_mem)

/-! ### The state -/

/-- The runtime's model for calls to the Token program, the stand-in for calls to Core. -/
def answers (m : UInt64 → UInt8) (inv : CpiInvocation) : UInt64 × (UInt64 → UInt8) :=
  if memReadPubkey m inv.progKeyPtr = tokenProgram then defaultCpiHandler m inv
  else LpFeeChecks.adding LpLeavingChecks.minting m inv

/-- The accounts of LpRequestChecks.lean, with what the Token program reads: both mints are initialised, and the pool may mint
    shares. The kind of the request is written behind them. -/
def prepared : SvmState :=
  let s := LpRequestChecks.records 1
  let key (i : UInt64) := (s.readU64 (base i + 8), s.readU64 (base i + 16), s.readU64 (base i + 24), s.readU64 (base i + 32))
  let s := putKey ((s.writeU32 (base 2 + 88) 1).writeU8 (base 2 + 88 + 45) 1) (base 2 + 88 + 4) (key 1)
  ((s.writeU8 (base 2 + 88 + 44) 6).writeU8 (base 10 + 88 + 44) 6).writeU8 (base 10 + 88 + 45) 1
def asked : SvmState := prepared.writeU8 (base 13 + 88 + Req.kind) 0

/-- The first word of the key of every account. Those that are identities follow the build. -/
def heads : List (UInt64 × UInt64) :=
  [(0, 22136), (1, 10004732527894595278), (2, 30583), (3, 8738), (4, 13107), (5, 17476), (6, 9228088767874066086), (7, 65535),
    (8, DEX_0), (9, VAULT_0), (10, QUOTE_MINT_0), (11, 10637895772709248262),
    (12, CORE_PROGRAM_0), (13, 3778967445974262913), (14, 43690), (15, 61166), (16, 52428), (17, 6168),
    (18, 6425)]
#guard heads.all fun w => (GraduationProofs.put asked LpRequestChecks.lasts).readU64 (base w.1 + 8) == w.2

/-- Written last, as in LpRequestChecks.lean: 540 are deposited for at least one share, and leaving at once
    may cost 4. -/
def lasts : List (UInt64 × UInt64) := LpRequestChecks.lasts ++ heads.map (fun w => (base w.1 + 8, w.2)) ++
  [(base 13 + 88 + Req.amount, 540), (base 13 + 88 + Req.minOut, 1), (base 13 + 88 + Req.maxForfeit, 4),
    (base 3 + 88 + Mkt.lastOracleSlot, 1000), (base 3 + 88 + Mkt.maxStaleness, 100), (base 5 + 88 + Price.settled, 1)]

/-- The state at the entry of the function. -/
def enter (s : SvmState) : SvmState := { LpRequestChecks.enter s with cpiHandler := answers }
def depositing : SvmState := enter (GraduationProofs.put asked lasts)

/-! ### The runs -/

/-- The same accounts, laid out so that they are evaluated faster. -/
def first : SvmState := { LpLeavingChecks.list depositing ((List.range 19).map UInt64.ofNat) with cpiHandler := answers }
def run (s : SvmState) : SvmStep Unit := executeLpRequest arr prog s

/-- The request is closed, byte by byte. -/
def gone (t : SvmState) : Bool := (List.range 32).all (fun k => t.mem (base 13 + 40 + UInt64.ofNat k) == 0) &&
  (List.range 216).all fun k => t.mem (base 13 + 80 + UInt64.ofNat k) == 0

/-- That is `ClosedRequest`. -/
theorem gone_closed {t : SvmState} (h : gone t = true) : ClosedRequest t (base 13) := by
  simp only [gone, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have e1 : (base 13 + 40).toNat = (base 13).toNat + 40 := by decide
  have e2 : (base 13 + 80).toNat = (base 13).toNat + 80 := by decide
  have at' {x y : UInt64} {n : Nat} (l : x.toNat ≤ y.toNat) (u : y.toNat < x.toNat + n)
      (z : ∀ k < n, t.mem (x + UInt64.ofNat k) = 0) : t.mem y = 0 := by
    have k := z (y.toNat - x.toNat) (by omega)
    rwa [← UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr l), UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel]
      at k
  rintro y (⟨l, u⟩ | ⟨l, u⟩)
  · exact at' (by omega) (by omega) h.1
  · exact at' (by omega) (by omega) h.2

/-- What a deposit that ends with these numbers leaves; `capital` is the pool's capital before the cost is added. -/
def leaves (s : SvmState) (capital minted cost owedQuote owedShares : UInt64) : Bool :=
  let r := run s
  let t := exit r s
  let more (f : SvmState → UInt64) (x : UInt64) : Bool := (f t).toNat == (f s).toNat + x.toNat
  let back := amountOf s arr - cost - owedQuote
  accepted r && more (supplyOf · (role s arr)) minted && capitalOf t (base 4) == capital + cost &&
    more (held · (base 15)) back && more (held · (base 16)) (minted - owedShares) && more (held · (base 18)) owedShares &&
    held t (base 17) == held s (base 17) - (amountOf s arr - owedQuote) &&
    (t.readU64 (base 1 + 88 + Pool.pendingDepositQuote)).toNat + (amountOf s arr).toNat ==
      (s.readU64 (base 1 + 88 + Pool.pendingDepositQuote)).toNat &&
    more (·.readU64 (base 1 + 88 + Pool.owedQuote)) owedQuote && more (·.readU64 (base 1 + 88 + Pool.owedShares)) owedShares &&
    decide (nameOf s arr 14 = userOf s arr) &&
    (back == 0 || decide (Usable s (base 15) (nameOf s arr 10) (userOf s arr))) &&
    (minted == 0 || owedShares != 0 || decide (Usable s (base 16) (nameOf s arr 2) (userOf s arr))) &&
    if owedQuote == 0 && owedShares == 0 then gone t
    else t.readU64 (base 13 + 80) != 0 && t.readU8 (base 13 + 88 + Req.state) == 3 && decide (userOf t arr = userOf s arr) &&
      t.readU64 (base 13 + 88 + Req.owedQuote) == owedQuote && t.readU64 (base 13 + 88 + Req.owedShares) == owedShares

/-- The user's quote account, or the user's share account, is frozen. -/
def frozen (s : SvmState) (x : UInt64) : SvmState := s.writeU8 (base x + 88 + Tok.state) 2

/- The pool is worth 5,880 for 900 shares behind the fee settlement: 82 shares cost 536. They go to the user, and so does the
   rest of 4. Who leaves at once gets 534 less the exit fee of 2, so this costs 4, as much as was signed. This is the state of which `deposit_met` proves the premises; the runs below start from its faster layout. -/
#guard leaves depositing 5803 82 536 0 0

/- The user's share account cannot take them: they go into the share escrow and are owed. -/
#guard leaves (frozen first 16) 5803 82 536 0 82

/- The user's quote account cannot take the rest: it stays in the deposit escrow and is owed. -/
#guard leaves (frozen first 15) 5803 82 536 4 0

/- Neither can: the receipt is for both. -/
#guard leaves (frozen (frozen first 15) 16) 5803 82 536 4 82

/-- The run is refused with 1473. -/
def waits (s : SvmState) : Bool := match run s with
  | .ok _ _ => false
  | .err c _ => c == errNotFree

/- The amount does not buy 100 shares: somebody else is refused. For the user it goes back behind the fee settlement, or it is
   owed. -/
#guard waits (first.writeU64 (base 13 + 88 + Req.minOut) 100)
#guard leaves (byUser (first.writeU64 (base 13 + 88 + Req.minOut) 100)) 5803 0 0 0 0
#guard leaves (byUser (frozen (first.writeU64 (base 13 + 88 + Req.minOut) 100) 15)) 5803 0 0 540 0

/- Leaving at once may cost less than these 4: the same. A higher limit changes nothing, and nor does the caller if the request can
   be filled. -/
#guard waits (first.writeU64 (base 13 + 88 + Req.maxForfeit) 3)
#guard waits (first.writeU64 (base 13 + 88 + Req.maxForfeit) 0)
#guard leaves (byUser (first.writeU64 (base 13 + 88 + Req.maxForfeit) 3)) 5803 0 0 0 0
#guard leaves (first.writeU64 (base 13 + 88 + Req.maxForfeit) 5) 5803 82 536 0 0
#guard leaves (byUser first) 5803 82 536 0 0

/-- The market is resolved: no deposit is priced, and it goes back whoever executes it. -/
def resolved : SvmState := first.writeU8 (base 3 + 88 + Mkt.status) 2
#guard leaves resolved 5000 0 0 0 0
#guard leaves (frozen resolved 15) 5000 0 0 540 0

/-- A Token program that lets one less arrive than a transfer orders. -/
def short (m : UInt64 → UInt8) (inv : CpiInvocation) : List (UInt64 × UInt64) :=
  (LpLeavingChecks.minting m inv).map fun w => if m inv.dataPtr == 12 && w.2 == 540 then (w.1, 539) else w

/- The program accepts it, so what the user's account receives rests on the premise about the Token program. -/
#guard (let s := { resolved with cpiHandler := LpFeeChecks.adding short }
  let r := run s
  accepted r && held (exit r s) (base 15) == held s (base 15) + 539)

/-! ### The premises can be met (proved) -/

/-- The first word of the key at every position, as a number. -/
def firsts : List Nat := heads.map fun w => w.2.toNat

theorem enter_is (s : SvmState) : (enter s).stackSp = 0x200004000 ∧ (∀ y, (enter s).callerSlotOrigDataLens y =
    some ((enter s).readU64 (y + 80))) ∧ (∀ a, (enter s).mem a = s.mem a) ∧ (enter s).cpiHandler = answers :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, rfl⟩

theorem depositing_is : depositing.stackSp = 0x200004000 ∧ (∀ y, depositing.callerSlotOrigDataLens y =
    some (depositing.readU64 (y + 80))) ∧ (∀ a, depositing.mem a = (GraduationProofs.put asked lasts).mem a) ∧
    depositing.cpiHandler = answers := by
  unfold depositing
  exact enter_is _

theorem small : ∀ w ∈ lasts, w.1.toNat + 8 < 2 ^ 64 := by decide +kernel

theorem depositing_kind : depositing.readU8 (base 13 + 88 + Req.kind) = 0 := by
  have step : (GraduationProofs.put asked lasts).mem (base 13 + 88 + Req.kind) = asked.mem (base 13 + 88 + Req.kind) := by
    refine put_mem lasts _ (fun w m => ?_) _
    have all : ∀ w ∈ lasts, w.1.toNat + 8 < 2 ^ 64 ∧ ((base 13 + 88 + Req.kind).toNat < w.1.toNat ∨ w.1.toNat + 8 ≤
      (base 13 + 88 + Req.kind).toNat) := by decide +kernel
    exact all w m
  have last (x : SvmState) (p : UInt64) (b : UInt8) : (x.writeU8 p b).mem p = b := by simp [SvmState.writeU8]
  have kind : asked.mem (base 13 + 88 + Req.kind) = 0 := by unfold asked; exact last _ _ _
  exact (depositing_is.2.2.1 _).trans (step.trans kind)

/-- The list that is written last names the accounts, with keys whose first words differ. -/
theorem seen_seats : ∀ i ∈ all19, GraduationProofs.seen (arr + 8 * i) lasts none = some (base i) ∧
    GraduationProofs.seen (base i + 8) lasts none = some (UInt64.ofNat (firsts.getD i.toNat 0)) ∧
    firsts.getD i.toNat 0 < 2 ^ 64 ∧ (base i + 8).toNat + 8 ≤ 2 ^ 64 := by
  intro i m
  simp only [all19, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem firsts_differ {i j : Nat} (li : i < 19) (lj : j < 19) (e : firsts.getD i 0 = firsts.getD j 0) : i = j := by
  have all : ((List.range 19).all fun i => (List.range 19).all fun j => i == j || firsts.getD i 0 != firsts.getD j 0) = true := by
    decide +kernel
  have q := List.all_eq_true.mp (List.all_eq_true.mp all i (List.mem_range.mpr li)) j (List.mem_range.mpr lj)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at q
  exact q.resolve_right fun q => q e

/-- The premises of `deposit_orders` hold together in the state above, and so does the one about the Token program that the
    balances need. That the run from it is accepted is what the first `#guard` evaluates. -/
theorem deposit_met : Entry room depositing arr prog ∧ Exact depositing.cpiHandler := by
  obtain ⟨sp', record, mem', handler⟩ := depositing_is
  have kind := depositing_kind
  generalize depositing = s at sp' record mem' handler kind ⊢
  refine ⟨?_, by rw [handler]; exact exact_model fun m inv e => by unfold answers; exact ite_eq_left e⟩
  have at' {q x : UInt64} (e : GraduationProofs.seen q lasts none = some x) (fits : q.toNat + 8 ≤ 2 ^ 64) : s.readU64 q = x :=
    (read64_same fits fun y _ _ => mem' y).trans (GraduationProofs.word e fits small)
  have sp : s.stackSp.toNat = 0x200004000 := by rw [sp']; rfl
  have mem (i : UInt64) (l : i.toNat < 19) : i ∈ all19 := by
    have all : ∀ k < 19, UInt64.ofNat k ∈ all19 := by decide
    have m := all i.toNat l
    rwa [UInt64.ofNat_toNat] at m
  have slot (i : UInt64) (l : i.toNat < 19) : role s arr i = base i :=
    at' (seen_seats i (mem i l)).1 (by
      have e : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
      have a : arr.toNat = 0x300000000 := rfl
      rw [plus (by omega), e, a]; omega)
  have names (i : UInt64) (l : i.toNat < 19) : (nameOf s arr i).w0.toNat = firsts.getD i.toNat 0 := by
    obtain ⟨-, e, f, fits⟩ := seen_seats i (mem i l)
    have r := at' e fits
    unfold nameOf
    rw [slot i l]
    exact (congrArg UInt64.toNat r).trans (UInt64.toNat_ofNat_of_lt' f)
  have sized : ∀ i ∈ all19, Sized room s (base i) := fun i m => by
    have all : ∀ i ∈ all19, i ∈ sizes.map Prod.fst := by simp [all19, sizes]
    obtain ⟨w, mw, rfl⟩ := List.mem_map.mp (all i m)
    exact sized_all (l := lasts) (sizes := sizes) record at' (by decide +kernel) w mw
  have acc (i : UInt64) (l : i.toNat < 32) : Account (base i) := by
    have e := base_at i l
    have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
    exact ⟨by omega, by omega⟩
  have spaced : Spaced room s arr 19 := fun i j li lj => by
    rw [show s.readU64 _ = _ from slot i li, show s.readU64 _ = _ from slot j lj]
    exact apart i j (by omega) (by omega)
  refine ⟨⟨by rw [sp]; decide, by decide, fun i l => ?_, fun i j li lj => (spaced i j li lj).1⟩, fun i l => ?_, spaced,
    by rw [sp]; decide, ⟨by rw [sp]; decide, by decide⟩, by rw [slot 13 (by decide)]; exact kind, fun i j li lj n e => ?_⟩
  · rw [show s.readU64 _ = _ from slot i l]; exact acc i (by omega)
  · rw [show s.readU64 _ = _ from slot i l]; exact sized i (mem i l)
  · have q := (names i li).symm.trans ((congrArg (fun k : Pubkey => k.w0.toNat) e).trans (names j lj))
    exact absurd (UInt64.toNat_inj.mp (firsts_differ li lj q)) n

end PerpUpG0004.LpDepositChecks
