/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcodes 2 and 3: the assertions the released Register asks before it records a market as
  recommended, and as resolved.
-/
import PerpUpG0004.Verifier.Release
import PerpUpG0004.Verifier.Evidence
import PerpUpG0004.Verifier.Pool

open LeanSVM

namespace PerpUpG0004.Verifier

/-- The pool's matcher context, which its portfolio trades with, and money to trade on. The matcher
    stores no switch that could close it. -/
@[noinline] def checkQuoting (arr r : Ptr) : SolanaM Unit := do
  requireForm (← acc arr 3) (r + Rel.matcher) matcherSize matcherMagic errMatcherForm
  requireForm (← acc arr 2) (r + Rel.core) portfolioSize portfolioMagic errPortfolioForm
  let p ← dataAt arr 2
  requireSame (p + Pfl.matcher) (← keyAt arr 3) errPortfolioMatcher
  SolanaM.require ((← loadU64 p Pfl.capital) != 0) errNoCapital

/-- [0 release, 1 market, 2 portfolio, 3 matcher context, 4 adapter state, 5 price account, 6 mint
    reference, 7 pool]; data [2]. -/
@[noinline] def assertOperating (arr program : Ptr) : SolanaM Unit := do
  let clock ← stackAlloc 40
  let r ← releaseRecord (← acc arr 0) program
  let l ← poolRecord (← acc arr 7) (r + Rel.wrapper)
  requireSame (l + Pool.release) (← keyAt arr 0) errPoolRelease
  requireSame (l + Pool.market) (← keyAt arr 1) errPoolMarket
  requireSame (l + Pool.portfolio) (← keyAt arr 2) errPoolPortfolio
  requireSame (l + Pool.matcherCtx) (← keyAt arr 3) errPoolMatcher
  requireSame (l + Pool.adapter) (← keyAt arr 4) errPoolAdapter
  requireSame (l + Pool.feed) (← keyAt arr 5) errPoolFeed
  requireSame (l + Pool.mintRef) (← keyAt arr 6) errPoolReference
  readClock clock
  requireForm (← acc arr 1) (r + Rel.core) marketSize marketMagic errMarketForm
  let m ← dataAt arr 1
  SolanaM.require ((← loadU8 m Mkt.status) == 0) errNotActive
  let last ← loadU64 m Mkt.lastOracleSlot
  -- A slot ahead of the clock wraps to a large age.
  SolanaM.require ((← loadU64 clock 0) - last <= MARKET_MAX_AGE_SLOTS) errMarketStale
  checkQuoting arr r
  let e ← priceRecord (← acc arr 5) (← acc arr 6) (r + Rel.feedProgram) (l + Pool.mint)
  let f ← referenceRecord (← acc arr 6) (r + Rel.feedProgram) (l + Pool.mint)
  requireCurrentRound e f
  requireFresh e clock
  requireNotArmed f clock

/-- A market that ended: not Core's account any more, closed by Core, or resolved. -/
@[noinline] def requireTerminal (market : AccountView) (core : Ptr) : SolanaM Unit := do
  if (← pubkeyEq (AccountView.ownerPtr market) core) then
    let len ← AccountView.dataLen market
    SolanaM.require (len >= 4) errNotResolved
    let m := AccountView.dataPtr market
    let magic ← loadU32 m 0
    if magic == closedMagic then return ()
    SolanaM.require (magic == marketMagic && len == marketSize) errNotResolved
    SolanaM.require ((← loadU8 m Mkt.status) == 2) errNotResolved
  else return ()

/-- [0 release, 1 market, 2 pool]; data [3]. -/
@[noinline] def assertResolved (arr program : Ptr) : SolanaM Unit := do
  let r ← releaseRecord (← acc arr 0) program
  let l ← poolRecord (← acc arr 2) (r + Rel.wrapper)
  requireSame (l + Pool.market) (← keyAt arr 1) errPoolMarket
  requireSame (l + Pool.release) (← keyAt arr 0) errPoolRelease
  requireTerminal (← acc arr 1) (r + Rel.core)

end PerpUpG0004.Verifier
