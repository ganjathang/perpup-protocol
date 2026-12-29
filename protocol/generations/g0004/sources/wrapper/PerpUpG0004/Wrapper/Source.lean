/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The price account of a market start, as both stages take it: a record of the price program for the curve's mint with
  the compiled parameters, at the address that the curve's offer names. Its pools or its Pyth account, its unit and its
  parameters are fixed when it is opened.
-/
import PerpUpG0004.Policy
import PerpUpG0004.Wrapper.Support

open LeanSVM

namespace PerpUpG0004.Wrapper

/-- `source` is the price account of the offer of the curve at `c`, by its whole address. -/
@[noinline] def requireSourceKey (c : Ptr) (source : AccountView) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.keyPtr source) (c + Crv.priceKey)) errEvidence

/-- The account is a price record of the price program for `mint`, with the compiled parameters. -/
@[noinline] def sourceRecord (evidence : AccountView) (mint : Ptr) : SolanaM Ptr := do
  SolanaM.require (← keyIs (AccountView.ownerPtr evidence) PRICE_PROGRAM_0 PRICE_PROGRAM_1 PRICE_PROGRAM_2 PRICE_PROGRAM_3) errEvidence
  SolanaM.require ((← AccountView.dataLen evidence) == priceSize) errEvidence
  let e := AccountView.dataPtr evidence
  SolanaM.require ((← Policy.recordDiff e) == 0) errEvidence
  SolanaM.require (← pubkeyEq (e + Price.feedId) mint) errEvidence
  return e

end PerpUpG0004.Wrapper
