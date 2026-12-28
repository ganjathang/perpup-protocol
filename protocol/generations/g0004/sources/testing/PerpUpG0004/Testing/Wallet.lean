/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Test code for the harness, never deployed: a wallet that is a program. Its address is derived from
  an authority's key; with the authority's signature it sends one instruction on, signed by that
  address through `sol_invoke_signed_c`.

  Accounts: the authority (signer), the program to call, then the accounts of the instruction.
  Data: the bump of the wallet's address, the place of that address among the instruction's accounts,
  then the instruction's data. The other accounts keep the privileges that they came with.
-/
import LeanSVM

open LeanSVM LeanSVM.CPI

namespace PerpUpG0004.Testing.Wallet

/-- Room for the forwarded accounts. One less goes through, so that the mask below keeps the count;
    the harness's largest instruction has 15. -/
abbrev maxAccounts : UInt64 := 16

abbrev errMalformed : UInt64 := 1
abbrev errAccounts : UInt64 := 2
abbrev errAuthority : UInt64 := 3

/- Every offset below is a constant and every slot is written on every path: the compiler accepts a
   stack buffer and the pointers in it only then. So the steps are written out, one for each slot,
   and a slot past the last account repeats an earlier one, which the call does not read. -/

/-- Account `k` of the input behind account `k - 1`, if there is one; a repeated one is refused. -/
@[inline] def collect (arr : Ptr) (n k : UInt64) : SolanaM Unit := do
  let previous ← loadU64 arr (8 * (k - 1))
  let next ← if k < n then do
      let next ← AccountView.nextCursor previous
      SolanaM.require ((← rawLoadU8 next) == ABI.nonDupMarker) errAccounts
      pure next
    else pure previous
  storeU64 arr (8 * k) next

/-- The meta and the info of the forwarded account `i`, which is account `i + 2` of the input. -/
@[inline] def forward (arr buf : Ptr) (vault count i : UInt64) : SolanaM Unit := do
  let a ← if i < count then loadU64 arr (8 * (i + 2)) else loadU64 arr 16
  let writable : UInt8 := if (← AccountView.isWritable a) then 1 else 0
  let signer : UInt8 := if (← AccountView.isSigner a) || i == vault then 1 else 0
  writeMeta (buf + (40 + 16 * i)) a writable signer
  writeAccountInfo (buf + (40 + 16 * maxAccounts + 56 * i)) a

def entrypoint (raw : Ptr) : SolanaM Unit := do
  let (n, a0, ix, _) ← Input.parseIxOnly raw
  SolanaM.require (ix.len >= 2) errMalformed
  SolanaM.require (n >= 3 && n <= maxAccounts + 1) errAccounts
  SolanaM.require ((← rawLoadU8 a0) == ABI.nonDupMarker) errAccounts
  let arr ← stackAlloc (8 * (maxAccounts + 2))
  storeU64 arr 0 a0
  collect arr n 1
  collect arr n 2
  collect arr n 3
  collect arr n 4
  collect arr n 5
  collect arr n 6
  collect arr n 7
  collect arr n 8
  collect arr n 9
  collect arr n 10
  collect arr n 11
  collect arr n 12
  collect arr n 13
  collect arr n 14
  collect arr n 15
  collect arr n 16
  collect arr n 17
  SolanaM.require (← AccountView.isSigner a0) errAuthority
  -- the instruction @0, metas @40, infos behind them
  let buf ← stackAlloc (40 + 72 * maxAccounts)
  -- the mask changes nothing; it shows the compiler how long the lists below can be
  let count := (n - 2) &&& (maxAccounts - 1)
  let vault := (← loadU8 ix.ptr 1).toUInt64
  forward arr buf vault count 0
  forward arr buf vault count 1
  forward arr buf vault count 2
  forward arr buf vault count 3
  forward arr buf vault count 4
  forward arr buf vault count 5
  forward arr buf vault count 6
  forward arr buf vault count 7
  forward arr buf vault count 8
  forward arr buf vault count 9
  forward arr buf vault count 10
  forward arr buf vault count 11
  forward arr buf vault count 12
  forward arr buf vault count 13
  forward arr buf vault count 14
  forward arr buf vault count 15
  let target ← loadU64 arr 8
  writeInstruction buf (AccountView.keyPtr target) (buf + 40) count (ix.ptr + 2) (ix.len - 2)
  -- "vault" @0, the bump @5, three seeds @8, one signer @56
  let s ← stackAlloc 72
  storeU32 s 0 0x6c756176 -- "vaul"
  storeU8 s 4 0x74 -- "t"
  storeU8 s 5 (← loadU8 ix.ptr 0)
  storeU64 s 8 s
  storeU64 s 16 5
  storeU64 s 24 (AccountView.keyPtr a0)
  storeU64 s 32 32
  storeU64 s 40 (s + 5)
  storeU64 s 48 1
  storeU64 s 56 (s + 8)
  storeU64 s 64 3
  let rc ← sysInvokeSignedC buf (buf + (40 + 16 * maxAccounts)) count (s + 56) 1
  SolanaM.require (rc == 0) rc

end PerpUpG0004.Testing.Wallet
