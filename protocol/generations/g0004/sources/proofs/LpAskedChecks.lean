/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Checks on the step of the history for `RequestDeposit` and `RequestRedeem` (LpAsked.lean, LpLeaving.lean). Both are executed in
  states built from bytes, with a pool that names its release escrow and whose reserved words are not zero: a deposit, and a
  redemption with each of the two flags. The `#guard` lines evaluate that the run is accepted, the premises of the step about
  keys, and what the step concludes: tests by evaluation, not proofs.
-/
import PerpUpG0004.LpLeavingChecks

set_option autoImplicit false

namespace PerpUpG0004.LpAskedChecks

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Wrapper PerpUpG0004.LpStored PerpUpG0004.LpHistoryChecks
  PerpUpG0004.LpLeavingChecks
open PerpUpG0004.LpAccounts (role held)
open PerpUpG0004.LpAddressChecks (read)
open PerpUpG0004.LpFeeChecks (adding)
open PerpUpG0004.CurveChecks (Words arr prog base word putKey putWords account programId derived)

/-! ### A stand-in for the System program and the Token program -/

/-- The orders to the System program have 12 or 36 bytes of data, the transfer of the Token program has 10. -/
def acts (m : UInt64 → UInt8) (inv : CpiInvocation) : List (UInt64 × UInt64) :=
  if inv.dataLen == 12 || inv.dataLen == 36 then system m inv else LpRedeemChecks.acts m inv

def programs : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8) := adding acts

/-- The stand-in refuses no call. So a run below that is refused is refused by the program itself. -/
theorem programs_accept (m : UInt64 → UInt8) (inv : CpiInvocation) : (programs m inv).1 = 0 := rfl

/-! ### The states. The accounts are those of the checks of the redemption, by their place there, and two more. -/

/-- The canonical address of a record of the pool and the user with this number. -/
def found (seeds : UInt64 → UInt64 → UInt64 → UInt32 → SolanaM Unit) (number : UInt32) : SolanaM Words := do
  let s ← stackAlloc recordBlock
  seeds s (base 1 + 8) (base 14 + 8) number
  let _ ← sysTryFindProgramAddress (s + 32) 4 prog (s + 176) (s + 224)
  read (s + 176)

/-- Account 22 stands at the address of the request with the nonce 6. It is unused and has no lamports. Account 24 is the System
    program. -/
def open' : SvmState :=
  let request := derived (found requestSeeds 6) start
  account ((account start 22 0 request (0, 0, 0, 0) 0).writeU64 (base 22 + 72) 0) 24 0 (0, 0, 0, 0) (0, 0, 0, 0) 0

/-! ### RequestDeposit -/

/-- 30 for at least 1 share, nonce 6, 5,000 lamports for the request, and at most 3 lost by leaving at once. -/
def deposit : SvmState :=
  putWords { list open' [14, 1, 3, 17, 22, 15, 16, 2, 10, 11, 24] with cpiHandler := programs }
    [(data + 1, 30), (data + 9, 1), (data + 17, 6), (data + 21, 5000), (data + 29, 3)]
def afterDeposit := requestDeposit arr data prog deposit

/- The user pays 30 of 40 into the escrow, and the request is there, pending. -/
#guard passes afterDeposit deposit 11 1 [4] [0, 3] [0, 3, 5] && unused (deposit, base 4) && apart deposit 1 [4] &&
  books (deposit, base 1) == (100, 7, 500) && held (exit afterDeposit deposit) (base 3) == 630 &&
  held (exit afterDeposit deposit) (base 5) == 10 && ownedBy programId (exit afterDeposit deposit, base 4) &&
  (exit afterDeposit deposit).readU64 (base 4 + 88) == requestMagic &&
  (exit afterDeposit deposit).readU64 (base 4 + 88 + Req.amount) == 30 &&
  (exit afterDeposit deposit).readU64 (base 4 + 88 + Req.maxForfeit) == 3 && (exit afterDeposit deposit).readU64 (base 4 + 72) == 5000

/-! ### RequestRedeem -/

/-- 4 shares for at least 1, with these flags, nonce 6, at most 2 forfeited, and 5,000 lamports for the request. -/
def redeem (flags : UInt64) : SvmState :=
  { putWords (list open' [14, 1, 3, 18, 22, 16, 15, 2, 11, 24]) [(data + 1, 4), (data + 9, 1), (data + 17, flags), (data + 18, 6),
    (data + 22, 2), (data + 30, 5000)] with cpiHandler := programs }
def afterRedeem (s : SvmState) := requestRedeem arr data prog s

/-- The premises and conclusions of the step, and what the run does: the 4 shares are in the escrow, and the request is there with
    what it says. -/
def asks (flags : UInt64) : Bool :=
  let s := redeem flags
  let t := exit (afterRedeem s) s
  passes (afterRedeem s) s 10 1 [4] [0, 3] [0, 3, 5] && unused (s, base 4) && apart s 1 [4] &&
    books (s, base 1) == (100, 7, 500) && held t (base 3) == 704 && held t (base 5) == 1 && ownedBy programId (t, base 4) &&
    t.readU64 (base 4 + 88) == requestMagic && t.readU64 (base 4 + 88 + Req.amount) == 4 &&
    t.readU64 (base 4 + 88 + Req.minOut) == 1 && t.readU64 (base 4 + 88 + Req.maxForfeit) == 2 &&
    (t.readU8 (base 4 + 88 + Req.flags)).toUInt64 == flags && t.readU64 (base 4 + 72) == 5000

#guard asks 0 && asks flagTakeFree && asks flagAcceptZero

end PerpUpG0004.LpAskedChecks
