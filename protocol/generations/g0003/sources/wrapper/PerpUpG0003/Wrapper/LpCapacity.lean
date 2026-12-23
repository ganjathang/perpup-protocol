/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcode 19, RefreshCapacity (INTERFACE.md sections 11.10 and 12.3): a new Matcher context for a flat
  pool whose risk base has changed.
-/
import PerpUpG0003.Wrapper.LpRecords
import PerpUpG0003.Wrapper.LpMarket

open LeanSVM LeanSVM.CPI

namespace PerpUpG0003.Wrapper

/-! [0 payer S W, 1 pool W, 2 market, 3 pool portfolio W, 4 adapter state, 5 price account, 6 mint
    reference, 7 new matcher context W, 8 Core, 9 Matcher program, 10 system program]; data 9: fund @1. -/

@[noinline] def checkCapacityAccounts (arr program : Ptr) : SolanaM Ptr := do
  requireSigned (← acc arr 0)
  requireWritable (← acc arr 0)
  requireWritable (← acc arr 1)
  requireWritable (← acc arr 3)
  requireWritable (← acc arr 7)
  let p ← lpPool (← acc arr 1) program
  requireKey (← acc arr 2) (p + Pool.market) errPosition
  requireKey (← acc arr 3) (p + Pool.portfolio) errPosition
  requireKey (← acc arr 4) (p + Pool.adapter) errPosition
  requireKey (← acc arr 5) (p + Pool.feed) errPosition
  requireKey (← acc arr 6) (p + Pool.mintRef) errPosition
  requireCore (← acc arr 8)
  SolanaM.require (← keyIs (← keyAt arr 9) MATCHER_PROGRAM_0 MATCHER_PROGRAM_1 MATCHER_PROGRAM_2 MATCHER_PROGRAM_3) errPosition
  requireSystem (← acc arr 10)
  return p

/-- The new capacity from the pool's equity and the depth of the evidence, in the words of
    `Policy.capacity`; the change has to reach the threshold. -/
@[noinline] def newCapacity (arr p out : Ptr) : SolanaM Unit := do
  let e ← dataAt arr 5
  let f ← dataAt arr 3
  let equity ← sum64 (← loadU64 f Pfl.capital) (← loadU64 f Pfl.lockedMm)
  let depth ← sum64 (← loadU64 e Price.depthA) (← loadU64 e Price.depthB)
  Policy.capacity equity depth (← loadU64 e Price.price) out
  SolanaM.require ((← loadU64 out Policy.Cap.inventory) != 0 && (← loadU64 out Policy.Cap.fill) != 0) errNoCapacity
  let next ← loadU64 out Policy.Cap.riskBase
  let last ← loadU64 p Pool.lastRiskBase
  let change := if next > last then next - last else last - next
  SolanaM.require (change >= quotient last Policy.LP_REFRESH_MIN_BPS Policy.BPS) errThreshold

/-- Three seeds: tag, pool, version. -/
@[inline] def contextSeeds (s pool : Ptr) (version : UInt32) : SolanaM Unit := do
  storeU32 s 216 version
  seedStart s matcherTag 0 pool
  part (s + 32) 2 (s + 216) 4

@[noinline] def checkContext (arr program : Ptr) (version : UInt32) : SolanaM UInt8 := do
  let s ← stackAlloc recordBlock
  let target ← acc arr 7
  contextSeeds s (← keyAt arr 1) version
  let bump ← canonicalBump s 3 program target errContext
  SolanaM.require (← absent target) errContext
  return bump

@[noinline] def createContext (arr : Ptr) (version : UInt32) (bump : UInt8) (fund : UInt64) : SolanaM Unit := do
  let s ← stackAlloc recordBlock
  contextSeeds s (← keyAt arr 1) version
  let seeds ← recordSigner s 3 bump
  createRecord (← acc arr 0) (← acc arr 10) (← acc arr 7) (← keyAt arr 9) fund matcherSize seeds

/-- Matcher InitOracleAmm, signed by the new context's address. -/
@[noinline] def initContext (arr cap : Ptr) (version : UInt32) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 864
  let d := buf + 472
  let p ← dataAt arr 1
  entry (buf + 40) (buf + 136) (← acc arr 7) 1 1
  entry (buf + 56) (buf + 192) (← acc arr 3) 0 0
  entry (buf + 72) (buf + 248) (← acc arr 8) 0 0
  entry (buf + 88) (buf + 304) (← acc arr 5) 0 0
  entry (buf + 104) (buf + 360) (← acc arr 2) 0 0
  entry (buf + 120) (buf + 416) (← acc arr 4) 0 0
  matcherPolicy d
  storeU64 d 72 (← loadU64 p Pool.marketId)
  storeU64 d 80 (min (← loadU64 cap Policy.Cap.inventory) Policy.OI_QUANTITY_MAX)
  storeU64 d 88 (← loadU64 cap Policy.Cap.fill)
  pubkeyCopy (d + 112) (p + Pool.mint)
  writeInstruction buf (← keyAt arr 9) (buf + 40) 6 d 152
  let s := buf + 632
  contextSeeds s (← keyAt arr 1) version
  let seeds ← recordSigner s 3 bump
  let rc ← sysInvokeSignedC buf (buf + 136) 6 seeds 1
  SolanaM.require (rc == 0) rc

/-- Core SetPortfolioMatcher, signed by the pool. -/
@[noinline] def bindContext (arr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 448
  let pool ← acc arr 1
  entry (buf + 40) (buf + 88) (← acc arr 3) 1 0
  entry (buf + 56) (buf + 144) pool 0 1
  entry (buf + 72) (buf + 200) (← acc arr 7) 0 0
  storeU8 buf 256 22
  writeInstruction buf (← keyAt arr 8) (buf + 40) 3 (buf + 256) 1
  let seeds ← poolSigns (buf + 264) pool
  let rc ← sysInvokeSignedC buf (buf + 88) 3 seeds 1
  SolanaM.require (rc == 0) rc
  SolanaM.require (← pubkeyEq ((← dataAt arr 3) + Pfl.matcher) (← keyAt arr 7)) errAccounting

@[noinline] def checkCapacityState (arr : Ptr) : SolanaM Unit := do
  let clock ← stackAlloc 40
  SolanaM.require ((← marketStatus (← acc arr 2)) == 0) errNotActive
  SolanaM.require ((← holdsPosition (← acc arr 3)) == 0) errNotFlat
  readClock clock
  SolanaM.require (← evidenceUsable (← acc arr 5) (← acc arr 6) clock) errCapacityEvidence

@[noinline] def refreshCapacity (arr data program : Ptr) : SolanaM Unit := do
  let cap ← stackAlloc Policy.Cap.block
  let p ← checkCapacityAccounts arr program
  checkCapacityState arr
  let version ← loadU32 p Pool.matcherVersion
  SolanaM.require (version != 0xffffffff) errVersions
  newCapacity arr p cap
  let next := version + 1
  let bump ← checkContext arr program next
  let fund ← loadU64 data 1
  requireFunded (← acc arr 7) fund
  createContext arr next bump fund
  initContext arr cap next bump
  bindContext arr
  -- The Verifier compares this binding with the context in use (9.3), so it moves with the version.
  pubkeyCopy (p + Pool.matcherCtx) (← keyAt arr 7)
  storeU32 p Pool.matcherVersion next
  storeU64 p Pool.lastRiskBase (← loadU64 cap Policy.Cap.riskBase)

end PerpUpG0003.Wrapper
