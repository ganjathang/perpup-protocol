/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Checks on the step of the history for `RequestDeposit` and `RequestRedeem` (LpAsked.lean, LpLeaving.lean). Both are executed in
  states built from bytes, with a pool that has locked shares and an unpaid amount and that names its release escrow: a deposit, a
  redemption that reserves a lot, and one that excludes a lot. The `#guard` lines evaluate that the run is accepted, the premises
  of the step about marks, keys and the release escrow, and what the step concludes: tests by evaluation, not proofs. The premise
  about the System program (`Zeroes`) is proved for the stand-in with which these runs are made, in the state in which the
  redemption begins (`zeroes_met`). A stand-in that breaks the premise shows that the conclusion needs it.
-/
import PerpUpG0004.LpLeavingChecks

set_option autoImplicit false

namespace PerpUpG0004.LpAskedChecks

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Wrapper PerpUpG0004.LpBank PerpUpG0004.LpHistoryChecks
  PerpUpG0004.LpLeavingChecks
open PerpUpG0004.LpAsked (Zeroes)
open PerpUpG0004.LpCollected (role held)
open PerpUpG0004.LpCollectChecks (read)
open PerpUpG0004.LpFeeChecks (adding sums laid)
open PerpUpG0004.CurveChecks (Words arr prog base word putKey putWords account programId derived)

/-! ### A stand-in for the System program and the Token program -/

/-- The orders to the System program have 12 or 36 bytes of data, the transfer of the Token program has 10. -/
def acts (m : UInt64 → UInt8) (inv : CpiInvocation) : List (UInt64 × UInt64) :=
  if inv.dataLen == 12 || inv.dataLen == 36 then LpCohortChecks.acts m inv else LpRedeemChecks.acts m inv

/-- Where the new lot has the word of its shares: the lot is account 10. -/
def shares : UInt64 := base 10 + 88 + Lot.lock

/-- Adds what `acts` says, but refuses while a byte stands in the word of the new lot's shares, and writes nothing there. On the
    chain the runtime sees to it that the word is zero. -/
def programs (m : UInt64 → UInt8) (inv : CpiInvocation) : UInt64 × (UInt64 → UInt8) :=
  if word m shares = 0 then
    let l := sums m (acts m inv)
    (0, fun a => if shares.toNat ≤ a.toNat ∧ a.toNat < shares.toNat + 8 then m a else laid m a l)
  else (1, m)

/-- The same, but the allocation leaves the number 7 in the word of the new lot's shares. -/
def careless : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8) :=
  adding fun m inv => acts m inv ++ if inv.dataLen == 12 && m inv.dataPtr == 8 && word m (inv.dataPtr + 4) == lotSize then
    [(shares, 7)] else []

/-! ### The states. The accounts are those of the checks of the redemption, by their place there, and three more. -/

/-- The canonical address of a record of the pool and the user with this number. -/
def found (seeds : UInt64 → UInt64 → UInt64 → UInt32 → SolanaM Unit) (number : UInt32) : SolanaM Words := do
  let s ← stackAlloc recordBlock
  seeds s (base 1 + 8) (base 15 + 8) number
  let _ ← sysTryFindProgramAddress (s + 32) 4 prog (s + 176) (s + 224)
  read (s + 176)

/-- Account 22 stands at the address of the request with the nonce 6, account 23 at that of the lot 1. Both are unused, and the
    first has no lamports. Account 24 is the System program. -/
def open' : SvmState :=
  let request := derived (found requestSeeds 6) start
  let lot := derived (found lotSeeds 1) start
  let s := (account start 22 0 request (0, 0, 0, 0) 0).writeU64 (base 22 + 72) 0
  account (account s 23 0 lot (0, 0, 0, 0) 0) 24 0 (0, 0, 0, 0) (0, 0, 0, 0) 0

/-! ### RequestDeposit -/

/-- 30 for at least 1 share, nonce 6, and 5,000 lamports for the request. -/
def deposit : SvmState :=
  putWords { list open' [15, 1, 3, 18, 22, 16, 17, 2, 10, 11, 24] with cpiHandler := programs }
    [(data + 1, 30), (data + 9, 1), (data + 17, 6), (data + 21, 5000)]
def afterDeposit := requestDeposit arr data prog deposit

/- The user pays 30 of 40 into the escrow, and the request is there, pending. -/
#guard passes afterDeposit deposit 11 1 [4] [0, 3] [0, 3, 5] && unused (deposit, base 4) && apart deposit 1 [4] &&
  books (deposit, base 1) == (100, 7, 500) && held (exit afterDeposit deposit) (base 3) == 630 &&
  held (exit afterDeposit deposit) (base 5) == 10 && ownedBy programId (exit afterDeposit deposit, base 4) &&
  (exit afterDeposit deposit).readU64 (base 4 + 88) == requestMagic &&
  (exit afterDeposit deposit).readU64 (base 4 + 88 + Req.amount) == 30 && (exit afterDeposit deposit).readU64 (base 4 + 72) == 5000

/-! ### RequestRedeem -/

/-- 4 shares for at least 1, with these flags, lot 1, nonce 6, and 5,000 lamports for each new account. -/
def ready (flags : UInt64) : SvmState :=
  putWords (list open' [15, 1, 3, 19, 22, 17, 16, 2, 11, 24, 23]) [(data + 1, 4), (data + 9, 1), (data + 17, flags),
    (data + 18, 1), (data + 22, 6), (data + 26, 0), (data + 34, 5000), (data + 42, 0)]

/-- The place of the lot is written last. -/
def redeem (flags lot : UInt64) (h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)) : SvmState :=
  { (ready flags).writeU64 (arr + 8 * 10) lot with cpiHandler := h }
def afterRedeem (s : SvmState) := requestRedeem arr data prog s

/-- What a run does besides: the 4 shares are in the escrow, and the request is there. -/
def asked (s : SvmState) : Bool :=
  let t := exit (afterRedeem s) s
  books (s, base 1) == (100, 7, 500) && held t (base 3) == 704 && held t (base 5) == 1 && ownedBy programId (t, base 4) &&
    t.readU64 (base 4 + 88) == requestMagic && t.readU64 (base 4 + 88 + Req.amount) == 4

/-- The state with a lot. -/
def reserving : SvmState := redeem 0 (base 10) programs

/- The lot is there with its mark and without a share. -/
#guard passes (afterRedeem reserving) reserving 11 1 [4, 10] [0, 3] [0, 3, 5] && asked reserving && unused (reserving, base 4) &&
  unused (reserving, base 10) && apart reserving 1 [4, 10] && apart reserving 10 [0, 3, 4, 5] &&
  marked (exit (afterRedeem reserving) reserving, base 10) && lockOf (exit (afterRedeem reserving) reserving, base 10) == 0 &&
  (exit (afterRedeem reserving) reserving).readU64 (base 10 + 80) == lotSize

/-- The request excludes a lot: the list repeats the request in its place. -/
def without : SvmState := redeem flagNoLock (base 4) programs

#guard passes (afterRedeem without) without 11 1 [4, 10] [0, 3] [0, 3, 5] && asked without && unused (without, base 4) &&
  role without arr 10 == role without arr 4 && (exit (afterRedeem without) without).readU64 (base 10 + 80) == 0

/-- With the careless stand-in the same request is accepted, and the lot has 7 shares that the pool does not count. So that a
    reserved lot is empty rests on the System program and the runtime. -/
def false' : SvmState := redeem 0 (base 10) careless
#guard accepted (afterRedeem false') && lockOf (exit (afterRedeem false') false', base 10) == 7 &&
  books (exit (afterRedeem false') false', base 1) == (100, 7, 500)

/-! ### The premise about the System program can be met (proved) -/

/-- An accepted call was accepted by the called program. -/
theorem call_agreed {ix infos n seeds k rc : UInt64} {s t : SvmState} (h : sysInvokeSignedC ix infos n seeds k s = .ok rc t) :
    (s.cpiHandler s.mem (callOf s ix infos n seeds k)).1 = 0 := by
  unfold callOf
  unfold sysInvokeSignedC at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i no
          simpa using no

theorem agreed_zero {m : UInt64 → UInt8} {inv : CpiInvocation} (h : (programs m inv).1 = 0) : word m shares = 0 := by
  unfold programs at h
  split at h
  · assumption
  · cases h

theorem programs_kept {m : UInt64 → UInt8} {inv : CpiInvocation} {a : UInt64} (z : word m shares = 0)
    (l : shares.toNat ≤ a.toNat) (r : a.toNat < shares.toNat + 8) : (programs m inv).2 a = m a := by
  unfold programs
  split
  · exact ite_eq_left ⟨l, r⟩
  · contradiction

theorem word_is (s : SvmState) (p : UInt64) : word s.mem p = s.readU64 p := rfl
theorem shares_fit : shares.toNat + 8 ≤ 2 ^ 64 := by decide

/-- After an accepted call to the stand-in the word is zero. -/
theorem call_zero {ix infos n seeds k rc : UInt64} {s t : SvmState} (h : sysInvokeSignedC ix infos n seeds k s = .ok rc t)
    (e : s.cpiHandler = programs) : t.readU64 shares = 0 := by
  have yes := call_agreed h
  rw [e] at yes
  have z := agreed_zero yes
  refine (read64_same shares_fit fun a l r => ?_).trans ((word_is s shares).symm.trans z)
  exact call_same h (by rw [e]; exact programs_kept z l r)

/-! No step of the creation changes the called programs. -/

theorem fund_keeps {payer target system : AccountView} {fund : UInt64} {o : Unit} {s t : SvmState}
    (h : fundAddress payer target system fund s = .ok o t) : t.cpiHandler = s.cpiHandler := by
  unfold fundAddress at h
  obtain ⟨_, _, e0, h⟩ := bind_ok.mp h
  refine Eq.trans ?_ (setting_handler (setting_ok e0))
  split at h
  · unfold systemTransfer at h
    obtain ⟨_, _, e1, h⟩ := bind_ok.mp h
    obtain ⟨_, _, e2, h⟩ := bind_ok.mp h
    obtain ⟨_, _, e3, h⟩ := bind_ok.mp h
    obtain ⟨_, _, e4, h⟩ := bind_ok.mp h
    obtain ⟨_, _, e5, h⟩ := bind_ok.mp h
    obtain ⟨_, _, e6, h⟩ := bind_ok.mp h
    obtain ⟨_, _, e7, h⟩ := bind_ok.mp h
    obtain ⟨_, _, e8, h⟩ := bind_ok.mp h
    obtain ⟨_, _, e9, h⟩ := bind_ok.mp h
    exact setting_handler ((setting_ok h).trans <| (call_setting e9).trans <| (setting_ok e8).trans <| (setting_ok e7).trans <|
      (setting_ok e6).trans <| (setting_ok e5).trans <| (setting_ok e4).trans <| (setting_ok e3).trans <|
      (setting_ok e2).trans (setting_ok e1))
  · rw [(pure_ok.mp h).2]

theorem allocate_keeps {system target : AccountView} {size seeds : UInt64} {o : Unit} {s t : SvmState}
    (h : allocateSigned system target size seeds s = .ok o t) : t.cpiHandler = s.cpiHandler := by
  unfold allocateSigned at h
  obtain ⟨_, _, e1, h⟩ := bind_ok.mp h
  obtain ⟨_, _, e2, h⟩ := bind_ok.mp h
  obtain ⟨_, _, e3, h⟩ := bind_ok.mp h
  obtain ⟨_, _, e4, h⟩ := bind_ok.mp h
  obtain ⟨_, _, e5, h⟩ := bind_ok.mp h
  obtain ⟨_, _, e6, h⟩ := bind_ok.mp h
  obtain ⟨_, _, e7, h⟩ := bind_ok.mp h
  exact setting_handler ((setting_ok h).trans <| (call_setting e7).trans <| (setting_ok e6).trans <| (setting_ok e5).trans <|
    (setting_ok e4).trans <| (setting_ok e3).trans <| (setting_ok e2).trans (setting_ok e1))

/-- The last call of a creation is the assignment. -/
theorem assign_zero {system target : AccountView} {owner seeds : UInt64} {o : Unit} {s t : SvmState}
    (h : assignSigned system target owner seeds s = .ok o t) (e : s.cpiHandler = programs) : t.readU64 shares = 0 := by
  unfold assignSigned at h
  obtain ⟨_, _, e1, h⟩ := bind_ok.mp h
  obtain ⟨_, _, e2, h⟩ := bind_ok.mp h
  obtain ⟨_, _, e3, h⟩ := bind_ok.mp h
  obtain ⟨_, _, e4, h⟩ := bind_ok.mp h
  obtain ⟨_, _, e5, h⟩ := bind_ok.mp h
  obtain ⟨_, _, e6, h⟩ := bind_ok.mp h
  obtain ⟨_, _, e7, h⟩ := bind_ok.mp h
  obtain ⟨-, rfl⟩ := require_ok.mp h
  exact call_zero e7 (Eq.trans (setting_handler ((setting_ok e6).trans <| (setting_ok e5).trans <|
    (setting_ok e4).trans <| (setting_ok e3).trans <| (setting_ok e2).trans (setting_ok e1))) e)

theorem lot_is (flags lot : UInt64) (h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)) :
    role (redeem flags lot h) arr 10 = lot := by
  have other (y : SvmState) (q : UInt64) : ({ y with cpiHandler := h } : SvmState).readU64 q = y.readU64 q := rfl
  have all (x : SvmState) (q : UInt64) : ({ x.writeU64 q lot with cpiHandler := h } : SvmState).readU64 q = lot :=
    (other (x.writeU64 q lot) q).trans (SvmState.readU64_writeU64_same x q lot)
  exact all (ready flags) (arr + 8 * 10)

/-- In the state in which the redemption with a lot begins, the premise `Zeroes` holds. -/
theorem zeroes_met : Zeroes CurveChecks.room reserving arr 11 9 10 := by
  intro _ program fund seeds u v same _ _ _ run
  have lot : role reserving arr 10 = base 10 := lot_is 0 (base 10) programs
  have e : u.cpiHandler = programs := setting_handler same
  rw [lot] at run ⊢
  unfold createRecord at run
  obtain ⟨_, _, e1, run⟩ := bind_ok.mp run
  obtain ⟨_, _, e2, run⟩ := bind_ok.mp run
  exact assign_zero run ((allocate_keeps e2).trans ((fund_keeps e1).trans e))

end PerpUpG0004.LpAskedChecks
