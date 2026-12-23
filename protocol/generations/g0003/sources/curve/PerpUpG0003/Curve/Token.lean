/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Token program calls signed by the curve.
-/
import PerpUpG0003.Curve.Support

open LeanSVM LeanSVM.CPI

namespace PerpUpG0003.Curve

/-- InitializeMint2 with 6 decimals, mint authority `authority` and no freeze authority. -/
@[noinline] def initMint (token mint : AccountView) (authority : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 152
  storeU8 buf 112 20
  storeU8 buf 113 TOKEN_DECIMALS
  pubkeyCopy (buf + 114) authority
  storeU8 buf 146 0
  writeMeta (buf + 40) mint 1 0
  writeAccountInfo (buf + 56) mint
  writeInstruction buf (AccountView.keyPtr token) (buf + 40) 1 (buf + 112) 35
  let rc ← sysInvokeSignedC buf (buf + 56) 1 0 0
  SolanaM.require (rc == 0) rc

/-- TransferChecked of quote atoms; `args` holds the quote mint account @0 and the amount @8. -/
@[noinline] def transferByCurve (token source dest curve : AccountView) (args : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 528
  let mint : AccountView ← loadU64 args 0
  writeMeta (buf + 40) source 1 0
  writeAccountInfo (buf + 104) source
  writeMeta (buf + 56) mint 0 0
  writeAccountInfo (buf + 160) mint
  writeMeta (buf + 72) dest 1 0
  writeAccountInfo (buf + 216) dest
  writeMeta (buf + 88) curve 0 1
  writeAccountInfo (buf + 272) curve
  storeU8 buf 328 12
  storeU64 buf 329 (← loadU64 args 8)
  storeU8 buf 337 TOKEN_DECIMALS
  writeInstruction buf (AccountView.keyPtr token) (buf + 40) 4 (buf + 328) 10
  let seeds ← curveSigner (buf + 344) (AccountView.dataPtr curve)
  let rc ← sysInvokeSignedC buf (buf + 104) 4 seeds 1
  SolanaM.require (rc == 0) rc

@[noinline] def mintByCurve (token mint dest curve : AccountView) (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 456
  writeMeta (buf + 40) mint 1 0
  writeAccountInfo (buf + 88) mint
  writeMeta (buf + 56) dest 1 0
  writeAccountInfo (buf + 144) dest
  writeMeta (buf + 72) curve 0 1
  writeAccountInfo (buf + 200) curve
  storeU8 buf 256 7
  storeU64 buf 257 amount
  writeInstruction buf (AccountView.keyPtr token) (buf + 40) 3 (buf + 256) 9
  let seeds ← curveSigner (buf + 272) (AccountView.dataPtr curve)
  let rc ← sysInvokeSignedC buf (buf + 88) 3 seeds 1
  SolanaM.require (rc == 0) rc

/-- CloseAccount of an empty escrow; its lamports go to `dest`. -/
@[noinline] def closeByCurve (token account dest curve : AccountView) : SolanaM Unit := do
  let buf ← stackAlloc 456
  writeMeta (buf + 40) account 1 0
  writeAccountInfo (buf + 88) account
  writeMeta (buf + 56) dest 1 0
  writeAccountInfo (buf + 144) dest
  writeMeta (buf + 72) curve 0 1
  writeAccountInfo (buf + 200) curve
  storeU8 buf 256 9
  writeInstruction buf (AccountView.keyPtr token) (buf + 40) 3 (buf + 256) 1
  let seeds ← curveSigner (buf + 272) (AccountView.dataPtr curve)
  let rc ← sysInvokeSignedC buf (buf + 88) 3 seeds 1
  SolanaM.require (rc == 0) rc

/-- SetAuthority (MintTokens): the curve gives up the share mint to `authority`. -/
@[noinline] def giveMintByCurve (token mint curve : AccountView) (authority : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 424
  writeMeta (buf + 40) mint 1 0
  writeAccountInfo (buf + 72) mint
  writeMeta (buf + 56) curve 0 1
  writeAccountInfo (buf + 128) curve
  storeU8 buf 184 6
  storeU8 buf 185 0
  storeU8 buf 186 1
  pubkeyCopy (buf + 187) authority
  writeInstruction buf (AccountView.keyPtr token) (buf + 40) 2 (buf + 184) 35
  let seeds ← curveSigner (buf + 240) (AccountView.dataPtr curve)
  let rc ← sysInvokeSignedC buf (buf + 72) 2 seeds 1
  SolanaM.require (rc == 0) rc

/-- Raises a lifetime counter modulo 2^64: a total that nothing is paid from never refuses an
    instruction (section 5.2). -/
@[inline] def count (field : Ptr) (amount : UInt64) : SolanaM Unit := do
  storeU64 field 0 ((← loadU64 field 0) + amount)

/-- Raises a held counter of the ledger. -/
@[noinline] def credit (field : Ptr) (amount : UInt64) : SolanaM Unit := do
  storeU64 field 0 (← add (← loadU64 field 0) amount)

end PerpUpG0003.Curve
