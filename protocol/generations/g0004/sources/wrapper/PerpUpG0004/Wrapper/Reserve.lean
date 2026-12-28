/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcode 24, ReserveMarket: an empty, unpriced market of Core for a pool that does not exist yet, at
  `["mrkt", pool, number]` under this program. Only this program can create it, with the terms of the
  policy, the trading fee of the curve and the ceiling of the price account of its mint. No token moves and neither the curve
  nor the pool is written; the payer pays the market's rent and gets it back when the market is closed.
  Every address is searched here, so no caller can reserve a market with a wrong reward address.
-/
import PerpUpG0004.Policy
import PerpUpG0004.Wrapper.Support

open LeanSVM LeanSVM.CPI

namespace PerpUpG0004.Wrapper

/-! Accounts: 0 payer S W, 1 market W, 2 DEX W, 3 quote mint, 4 price-key address, 5 curve,
    6 release, 7 price account, 8 Core, 9 system.
    Data: [24, number u64, rentBase u64, rentPerByte u64]. -/

/-! A search block (120 bytes): tag @0, seed vector @16 (three entries), found address @80, bump
    @112. Each search takes its own block and the count of seeds is a literal, which the certified
    build needs. -/
abbrev searchBlock : UInt64 := 120

/-- The canonical address of `[tag, key]` under `program` into `out`; returns its bump. -/
@[noinline] def findPair (tag : UInt32) (key program out : Ptr) : SolanaM UInt64 := do
  let s ← stackAlloc searchBlock
  storeU32 s 0 tag
  part (s + 16) 0 s 4
  part (s + 16) 1 key 32
  let rc ← sysTryFindProgramAddress (s + 16) 2 program (s + 80) (s + 112)
  SolanaM.require (rc == 0) errAddress
  pubkeyCopy out (s + 80)
  return (← loadU8 s 112).toUInt64

/-- The same for `[tag, key, number]`; `number` points at eight bytes. -/
@[noinline] def findNumbered (tag : UInt32) (key program number out : Ptr) : SolanaM UInt64 := do
  let s ← stackAlloc searchBlock
  storeU32 s 0 tag
  part (s + 16) 0 s 4
  part (s + 16) 1 key 32
  part (s + 16) 2 number 8
  let rc ← sysTryFindProgramAddress (s + 16) 3 program (s + 80) (s + 112)
  SolanaM.require (rc == 0) errAddress
  pubkeyCopy out (s + 80)
  return (← loadU8 s 112).toUInt64

/-- The canonical address of the curve's pool `["curv", curve, epoch]` into `out`. -/
@[noinline] def findPool (curve : AccountView) (program out : Ptr) : SolanaM Unit := do
  let s ← stackAlloc searchBlock
  storeU32 s 0 poolTag
  part (s + 16) 0 s 4
  part (s + 16) 1 (AccountView.keyPtr curve) 32
  part (s + 16) 2 (AccountView.dataPtr curve + Crv.epoch) 2
  let rc ← sysTryFindProgramAddress (s + 16) 3 program (s + 80) (s + 112)
  SolanaM.require (rc == 0) errAddress
  pubkeyCopy out (s + 80)

@[noinline] def storeKey (p w0 w1 w2 w3 : UInt64) : SolanaM Unit := do
  storeU64 p 0 w0
  storeU64 p 8 w1
  storeU64 p 16 w2
  storeU64 p 24 w3

@[noinline] def checkReserveFixed (arr : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner (← acc arr 0)) Err.missingRequiredSignature
  requireWritable (← acc arr 0)
  requireWritable (← acc arr 1)
  requireWritable (← acc arr 2)
  SolanaM.require (← keyIs (← keyAt arr 2) DEX_0 DEX_1 DEX_2 DEX_3) errPosition
  SolanaM.require (← keyIs (← keyAt arr 3) QUOTE_MINT_0 QUOTE_MINT_1 QUOTE_MINT_2 QUOTE_MINT_3) errPosition
  SolanaM.require (← keyIs (← keyAt arr 8) CORE_PROGRAM_0 CORE_PROGRAM_1 CORE_PROGRAM_2 CORE_PROGRAM_3) errPosition
  SolanaM.require (← systemKey (← keyAt arr 9)) errPosition

/-- The curve is one of the Curve program and bound to a release that names this program. -/
@[noinline] def checkReserveCurve (arr program : Ptr) : SolanaM Ptr := do
  let curve ← acc arr 5
  SolanaM.require (← keyIs (AccountView.ownerPtr curve) CURVE_PROGRAM_0 CURVE_PROGRAM_1 CURVE_PROGRAM_2 CURVE_PROGRAM_3) errCurve
  SolanaM.require ((← AccountView.dataLen curve) == curveSize) errCurve
  let c := AccountView.dataPtr curve
  SolanaM.require ((← loadU64 c 0) == curveMagic) errCurve
  let release ← acc arr 6
  SolanaM.require ((← AccountView.dataLen release) == releaseSize) errRelease
  requireKey release (c + Crv.release) errRelease
  SolanaM.require (← pubkeyEq (AccountView.dataPtr release + releaseWrapper) program) errRelease
  return c

/-- The ceiling of the price account's price and depth. Its age is not asked for: the graduation
    takes its own evidence and compares ceilings. -/
@[noinline] def reservedCeiling (arr c : Ptr) : SolanaM UInt64 := do
  let evidence ← acc arr 7
  SolanaM.require (← keyIs (AccountView.ownerPtr evidence) FEED_PROGRAM_0 FEED_PROGRAM_1 FEED_PROGRAM_2 FEED_PROGRAM_3) errEvidence
  SolanaM.require ((← AccountView.dataLen evidence) == priceSize) errEvidence
  let e := AccountView.dataPtr evidence
  SolanaM.require ((← loadU64 e 0) == priceMagic) errEvidence
  SolanaM.require (← pubkeyEq (e + Price.feedId) (c + Crv.mint)) errEvidence
  let price ← loadU64 e Price.price
  SolanaM.require (price >= Policy.PRICE_MIN && price <= Policy.PRICE_MAX) errEvidence
  let depthA ← loadU64 e Price.depthA
  let depth := depthA + (← loadU64 e Price.depthB)
  SolanaM.require (depth >= depthA) errOverflow
  let ceiling ← Policy.marketCeiling price depth
  SolanaM.require (ceiling != 0) errCapacity
  return (ceiling * Policy.RESERVATION_NUM + (Policy.RESERVATION_DEN - 1)) / Policy.RESERVATION_DEN

/-! `keys` (184 bytes): pool @0, reward @32, adapter @64, Adapter program @96, market bump @128,
    number @136, an address just searched @144. -/
namespace Keys
  abbrev pool    : UInt64 := 0
  abbrev reward  : UInt64 := 32
  abbrev adapter : UInt64 := 64
  abbrev program : UInt64 := 96
  abbrev bump    : UInt64 := 128
  abbrev number  : UInt64 := 136
  abbrev found   : UInt64 := 144
  abbrev block   : UInt64 := 184
end Keys

/-- The pool of the curve and its reward address. -/
@[noinline] def derivePool (curve : AccountView) (program keys : Ptr) : SolanaM Unit := do
  findPool curve program (keys + Keys.pool)
  let _ ← findPair rewardTag (keys + Keys.pool) program (keys + Keys.reward)

/-- The market passed is the pool's address of this number and still unused, and the price-key address
    passed is the one of that number's adapter. -/
@[noinline] def checkReserveAddresses (arr program keys : Ptr) : SolanaM Unit := do
  let pool := keys + Keys.pool
  let found := keys + Keys.found
  let bump ← findNumbered marketTag pool program (keys + Keys.number) found
  let market ← acc arr 1
  requireKey market found errAddress
  storeU8 keys Keys.bump bump.toUInt8
  SolanaM.require (← absent market) errAddress
  let _ ← findNumbered adapterTag pool program (keys + Keys.number) (keys + Keys.adapter)
  storeKey (keys + Keys.program) ADAPTER_PROGRAM_0 ADAPTER_PROGRAM_1 ADAPTER_PROGRAM_2 ADAPTER_PROGRAM_3
  let _ ← findPair oracleTag (keys + Keys.adapter) (keys + Keys.program) found
  requireKey (← acc arr 4) found errAddress

/-- Core CreateMarket with the ceiling and the trading fee given: no insurance key, the pool as the buffer's key, the payer to get the rent back. -/
@[noinline] def callCreateMarket (arr keys : Ptr) (maxOi fee : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 736
  let d := buf + 328
  writeMeta (buf + 40) (← acc arr 2) 1 0
  writeAccountInfo (buf + 104) (← acc arr 2)
  writeMeta (buf + 56) (← acc arr 1) 1 1
  writeAccountInfo (buf + 160) (← acc arr 1)
  writeMeta (buf + 72) (← acc arr 3) 0 0
  writeAccountInfo (buf + 216) (← acc arr 3)
  writeMeta (buf + 88) (← acc arr 4) 0 0
  writeAccountInfo (buf + 272) (← acc arr 4)
  storeU8 d 0 2
  storeU64 d 1 Policy.MARKET_IM_BPS
  storeU64 d 9 Policy.MARKET_MM_BPS
  storeU64 d 17 Policy.MARKET_LIQ_FEE_BPS
  storeU64 d 25 fee
  storeU64 d 33 Policy.MARKET_MAX_MOVE_BPS
  storeU64 d 41 maxOi
  storeU64 d 49 Policy.MARKET_MAX_STALENESS_SLOTS
  storeU64 d 57 Policy.MARKET_MIN_MM
  storeU64 d 65 Policy.MARKET_FUNDING_CFG
  storeU64 d 73 Policy.MARKET_MAX_FRONT_BPS
  pubkeyCopy (d + 81) (keys + Keys.reward)
  storeKey (d + 113) 0 0 0 0
  pubkeyCopy (d + 145) (keys + Keys.pool)
  pubkeyCopy (d + 177) (← keyAt arr 0)
  writeInstruction buf (← keyAt arr 8) (buf + 40) 4 d 209
  let s := buf + 544
  seedStart s marketTag (← loadU8 keys Keys.bump) (keys + Keys.pool)
  part (s + 32) 2 (keys + Keys.number) 8
  let seeds ← signerFor s 3
  let rc ← sysInvokeSignedC buf (buf + 104) 4 seeds 1
  SolanaM.require (rc == 0) rc

@[noinline] def createReserved (arr data keys : Ptr) : SolanaM Unit := do
  let market ← acc arr 1
  let system ← acc arr 9
  checkFunding data market marketSize
  let s ← stackAlloc seedBlock
  seedStart s marketTag (← loadU8 keys Keys.bump) (keys + Keys.pool)
  part (s + 32) 2 (keys + Keys.number) 8
  let seeds ← signerFor s 3
  fundAddress (← acc arr 0) market system ((← loadU64 data 9) + (← loadU64 data 17) * marketSize)
  allocateSigned system market marketSize seeds
  assignSigned system market (← keyAt arr 8) seeds

@[noinline] def reserveMarket (arr data program : Ptr) : SolanaM Unit := do
  let keys ← stackAlloc Keys.block
  storeU64 keys Keys.number (← loadU64 data 1)
  checkReserveFixed arr
  let c ← checkReserveCurve arr program
  let ceiling ← reservedCeiling arr c
  let fee ← loadU64 c Crv.tradingFeeBps
  derivePool (← acc arr 5) program keys
  checkReserveAddresses arr program keys
  createReserved arr data keys
  callCreateMarket arr keys ceiling fee

end PerpUpG0004.Wrapper
