/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Test program in the Verifier's place. It decides nothing about a market. It checks the call
  itself: account count and data length of the three assertions, no signer and no writable account
  (1329), and that data and account keys, in order, hash to the digest stored in a control account
  (1328). The control account is the preState (assertion 1) or the pool (2 and 3) and holds:
  failure code u64 @0, digest of assertion 1 @8, of 2 @40, of 3 @72. A failure code that is not
  zero is returned, so a case can see that errors of the Verifier arrive unchanged.
-/
import PerpUpG0003.Register.Support

open LeanSVM PerpUpG0003.Register

namespace PerpUpG0003.RegisterTest.Verifier

@[noinline] def entry (item slot data i count : UInt64) : SolanaM Unit := do
  if i < count then
    let a ← acc item 0
    SolanaM.require (!(← AccountView.isSigner a)) 1329
    SolanaM.require (!(← AccountView.isWritable a)) 1329
    part slot 0 (AccountView.keyPtr a) 32
  else
    part slot 0 data 0

@[noinline] def check (arr data len count : UInt64) (control : AccountView) : SolanaM Unit := do
  let buf ← stackAlloc 192
  part buf 0 data len
  entry (arr + 0) (buf + 16) data 0 count
  entry (arr + 8) (buf + 32) data 1 count
  entry (arr + 16) (buf + 48) data 2 count
  entry (arr + 24) (buf + 64) data 3 count
  entry (arr + 32) (buf + 80) data 4 count
  entry (arr + 40) (buf + 96) data 5 count
  entry (arr + 48) (buf + 112) data 6 count
  entry (arr + 56) (buf + 128) data 7 count
  entry (arr + 64) (buf + 144) data 8 count
  SolanaM.require ((← AccountView.dataLen control) == 104) 1327
  let c := AccountView.dataPtr control
  let failure ← loadU64 c 0
  SolanaM.require (failure == 0) failure
  let rc ← sysSha256 buf 10 (buf + 160)
  SolanaM.require (rc == 0) rc
  let op := (← loadU8 data 0).toUInt64
  SolanaM.require (← pubkeyEq (buf + 160) (c + 8 + 32 * (op - 1))) 1328

/-- `count` and `control` are literals at every use: the compiler bounds the list by them. -/
@[inline] def assertion (a0 arr : Ptr) (data len count control : UInt64) : SolanaM Unit := do
  collect a0 arr count 0
  check arr data len count (← acc arr control)

def entrypoint (raw : Ptr) : SolanaM Unit := do
  let (n, a0, ix, _) ← Input.parseIxOnly raw
  SolanaM.require (ix.len >= 1) 1327
  let arr ← stackAlloc 128
  let op ← loadU8 ix.ptr 0
  if op == 1 then
    SolanaM.require (ix.len == 12) 1327
    SolanaM.require (n == 5 + (← loadU8 ix.ptr 11).toUInt64) 1327
    if n == 5 then assertion a0 arr ix.ptr ix.len 5 4
    else if n == 6 then assertion a0 arr ix.ptr ix.len 6 4
    else if n == 7 then assertion a0 arr ix.ptr ix.len 7 4
    else if n == 8 then assertion a0 arr ix.ptr ix.len 8 4
    else
      SolanaM.require (n == 9) 1327
      assertion a0 arr ix.ptr ix.len 9 4
  else if op == 2 then
    SolanaM.require (ix.len == 1 && n == 8) 1327
    assertion a0 arr ix.ptr ix.len 8 7
  else
    SolanaM.require (op == 3 && ix.len == 1 && n == 3) 1327
    assertion a0 arr ix.ptr ix.len 3 2

end PerpUpG0003.RegisterTest.Verifier
