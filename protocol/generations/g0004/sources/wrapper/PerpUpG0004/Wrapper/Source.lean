/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The price account of a market start, as both stages take it: a record of the price program for the curve's mint with
  the compiled parameters, named by the number of the reservation. Its pools or its Pyth account, its unit and its
  parameters are fixed when it is opened.
-/
import PerpUpG0004.Policy
import PerpUpG0004.Wrapper.Support

open LeanSVM

namespace PerpUpG0004.Wrapper

/-- The reservation `number` is one of the price account `source`. -/
@[noinline] def requireSourceNumber (number : UInt64) (source : AccountView) : SolanaM Unit := do
  SolanaM.require ((number >>> 8) == ((← loadU64 (AccountView.keyPtr source) 0) >>> 8)) errEvidence

/-- The account is a price record of the price program for `mint`, with the compiled parameters. -/
@[noinline] def sourceRecord (evidence : AccountView) (mint : Ptr) : SolanaM Ptr := do
  SolanaM.require (← keyIs (AccountView.ownerPtr evidence) PRICE_PROGRAM_0 PRICE_PROGRAM_1 PRICE_PROGRAM_2 PRICE_PROGRAM_3) errEvidence
  SolanaM.require ((← AccountView.dataLen evidence) == priceSize) errEvidence
  let e := AccountView.dataPtr evidence
  SolanaM.require ((← Policy.recordDiff e) == 0) errEvidence
  SolanaM.require (← pubkeyEq (e + Price.feedId) mint) errEvidence
  return e

end PerpUpG0004.Wrapper
