/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Test program in the place of the Verifier. It checks no market. For AssertGraduationV1 (opcode 0) it
  checks the call: no signer, no writable account (1329), and that data and account keys, in order,
  hash to the digest in the second tail account, which holds: failure code u64 @0, digest @8
  (1328 otherwise). A failure code other than zero is returned, so a case can see it arrive
  unchanged. AssertReleaseV1 (opcode 1) and AssertResolvedV1 (opcode 3) succeed: the Register's own
  cases cover these calls.
-/
import PerpUpG0003.CurveTest.Shared

open LeanSVM PerpUpG0003.Curve

namespace PerpUpG0003.CurveTest.Verifier

@[noinline] def entry (slot out data i count : UInt64) : SolanaM Unit := do
  if i < count then
    let a ← acc slot 0
    SolanaM.require (!(← AccountView.isSigner a)) 1329
    SolanaM.require (!(← AccountView.isWritable a)) 1329
    part out 0 (AccountView.keyPtr a) 32
  else
    part out 0 data 0

@[noinline] def assertGraduation (arr data len count : UInt64) : SolanaM Unit := do
  let vec ← stackAlloc 384
  part vec 0 data len
  entry (arr + 0) (vec + 16) data 0 count
  entry (arr + 8) (vec + 32) data 1 count
  entry (arr + 16) (vec + 48) data 2 count
  entry (arr + 24) (vec + 64) data 3 count
  entry (arr + 32) (vec + 80) data 4 count
  entry (arr + 40) (vec + 96) data 5 count
  entry (arr + 48) (vec + 112) data 6 count
  entry (arr + 56) (vec + 128) data 7 count
  entry (arr + 64) (vec + 144) data 8 count
  entry (arr + 72) (vec + 160) data 9 count
  entry (arr + 80) (vec + 176) data 10 count
  entry (arr + 88) (vec + 192) data 11 count
  entry (arr + 96) (vec + 208) data 12 count
  entry (arr + 104) (vec + 224) data 13 count
  entry (arr + 112) (vec + 240) data 14 count
  entry (arr + 120) (vec + 256) data 15 count
  entry (arr + 128) (vec + 272) data 16 count
  entry (arr + 136) (vec + 288) data 17 count
  entry (arr + 144) (vec + 304) data 18 count
  entry (arr + 152) (vec + 320) data 19 count
  entry (arr + 160) (vec + 336) data 20 count
  let control ← acc arr 6
  SolanaM.require ((← AccountView.dataLen control) == 40) 1327
  let failure ← loadU64 (AccountView.dataPtr control) 0
  SolanaM.require (failure == 0) failure
  let rc ← sysSha256 vec 22 (vec + 352)
  SolanaM.require (rc == 0) rc
  SolanaM.require (← pubkeyEq (vec + 352) (AccountView.dataPtr control + 8)) 1328

def entrypoint (raw : Ptr) : SolanaM Unit := do
  let (n, a0, ix, _) ← Input.parseIxOnly raw
  SolanaM.require (ix.len >= 1) 1327
  let op ← loadU8 ix.ptr 0
  if op == 1 then
    SolanaM.require (ix.len == 12) 1327
  else if op == 3 then
    SolanaM.require (ix.len == 1) 1327
  else
    SolanaM.require (op == 0 && n >= 7 && n <= 21) 1327
    let arr ← stackAlloc listSize
    collectAll a0 arr n
    assertGraduation arr ix.ptr ix.len n

end PerpUpG0003.CurveTest.Verifier
