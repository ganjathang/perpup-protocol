/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Faulty program at the address of the classic Token program. The Curve reads every balance, the
  supply and the authority back after its calls; no transaction with the real program can make those
  reads differ. TransferChecked does nothing up to the amount in the quote mint's supply field and
  moves the balances above it. SetAuthority depends on the decimals of the mint: 7 does nothing,
  8 also adds one share to the supply. Every other instruction succeeds and does nothing.
-/
import PerpUpG0003.CurveTest.Shared

open LeanSVM PerpUpG0003.Curve

namespace PerpUpG0003.CurveTest.Token

@[noinline] def transfer (arr amount : UInt64) : SolanaM Unit := do
  let source := AccountView.dataPtr (← acc arr 0)
  let mint := AccountView.dataPtr (← acc arr 1)
  let dest := AccountView.dataPtr (← acc arr 2)
  if amount > (← loadU64 mint Mint.supply) then
    storeU64 source Tok.amount ((← loadU64 source Tok.amount) - amount)
    storeU64 dest Tok.amount ((← loadU64 dest Tok.amount) + amount)

@[noinline] def setAuthority (mint : AccountView) (key : Ptr) : SolanaM Unit := do
  let d := AccountView.dataPtr mint
  let decimals ← loadU8 d 44
  if decimals != 7 then
    pubkeyCopy (d + Mint.authority) key
    if decimals == 8 then storeU64 d Mint.supply ((← loadU64 d Mint.supply) + 1)

def entrypoint (raw : Ptr) : SolanaM Unit := do
  let (n, a0, ix, _) ← Input.parseIxOnly raw
  SolanaM.require (n >= 1 && ix.len >= 1) 1096
  let op ← loadU8 ix.ptr 0
  if op == 12 then
    SolanaM.require (n == 4 && ix.len == 10) 1096
    let arr ← stackAlloc 256
    storeU64 arr 0 a0
    collectDistinct a0 arr 1 4
    transfer arr (← loadU64 ix.ptr 1)
  if op == 6 then
    SolanaM.require (ix.len == 35) 1096
    setAuthority a0 (ix.ptr + 3)

end PerpUpG0003.CurveTest.Token
