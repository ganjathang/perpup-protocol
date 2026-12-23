/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The first ten steps of `Aggregate`: from two records to one validated round (INTERFACE.md
  section 8.3).
-/
import PerpUpG0003.Feed.Observe

open LeanSVM LeanSVM.CPI

namespace PerpUpG0003.Feed

/-! The validated round, in canonical leg order. Units are stored as `byte XOR 128`. -/
abbrev roundBlock : UInt64 := 144
namespace Rnd
  abbrev price : UInt64 := 0
  abbrev conf : UInt64 := 8
  abbrev depthA : UInt64 := 16
  abbrev depthB : UInt64 := 24
  abbrev unit : UInt64 := 32
  abbrev time : UInt64 := 40
  abbrev obsSlot : UInt64 := 48
  abbrev signedSlot : UInt64 := 56
  abbrev flags : UInt64 := 64
  abbrev venues : UInt64 := 72 -- venue A, venue B (u16 each)
  abbrev digest : UInt64 := 80
  abbrev wsolPrice : UInt64 := 104
  abbrev wsolConf : UInt64 := 112
  abbrev clock : UInt64 := 120 -- slot, time
end Rnd

/-- Step 2: mint, decimals, venues, pools, peers, times, unit, flags and digest. -/
@[noinline] def requireSameRound (a b : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (a + Rec.mint) (b + Rec.mint)) errRecord
  SolanaM.require ((← loadU16 a Rec.baseDecimals) == (← loadU16 b Rec.baseDecimals)) errRecord
  let venueA ← loadU16 a Rec.venue
  let venueB ← loadU16 b Rec.venue
  SolanaM.require (venueA != venueB) errSameVenue
  SolanaM.require (!(← pubkeyEq (a + Rec.pool) (b + Rec.pool))) errSamePool
  SolanaM.require ((← loadU16 a Rec.peerVenue) == venueB && (← loadU16 b Rec.peerVenue) == venueA) errNotSameRound
  SolanaM.require (← pubkeyEq (a + Rec.peerPool) (b + Rec.pool)) errNotSameRound
  SolanaM.require (← pubkeyEq (b + Rec.peerPool) (a + Rec.pool)) errNotSameRound
  SolanaM.require ((← loadU64 a Rec.obsSlot) == (← loadU64 b Rec.obsSlot)) errNotSameRound
  SolanaM.require ((← loadU64 a Rec.obsTime) == (← loadU64 b Rec.obsTime)) errNotSameRound
  SolanaM.require ((← loadU8 a Rec.unit) == (← loadU8 b Rec.unit)) errNotSameRound
  SolanaM.require ((← loadU8 a Rec.flags) == (← loadU8 b Rec.flags)) errNotSameRound
  SolanaM.require (← digestEq (a + Rec.pairDigest) (b + Rec.pairDigest)) errNotSameRound

/-- Step 4 of a two-hop round: the WSOL reference at unit 0. -/
@[noinline] def readWsol (a : AccountView) (program rnd : Ptr) : SolanaM Unit := do
  let q ← mintRefOf a program wsolReference
  SolanaM.require (← wsolKey (q + Ref.mint)) errWsolReference
  SolanaM.require ((← loadU8 q Ref.hasHistory) == 1) errWsolReference
  requireFresh (← loadU64 q Ref.refSignedSlot) (← loadU64 q Ref.refTime) (rnd + Rnd.clock)
  SolanaM.require (distance (← loadU64 rnd Rnd.obsSlot) (← loadU64 q Ref.refObsSlot) <= MAX_REF_SLOT_DISTANCE) errWsolReference
  let unit := ((← loadU8 q Ref.refUnit) ^^^ 128).toUInt64
  SolanaM.require (120 <= unit && unit <= 128) errWsolReference
  let factor := pow10 (128 - unit)
  let price ← loadU64 q Ref.refPrice
  let conf ← loadU64 q Ref.refConf
  SolanaM.require (price != 0 && price <= 1000000000000 / factor && conf <= price / 20) errWsolReference
  storeU64 rnd Rnd.wsolPrice (price * factor)
  storeU64 rnd Rnd.wsolConf (conf * factor)

/-- One leg of the pair digest, 75 bytes. -/
@[noinline] def writeLeg (leg r rnd : Ptr) : SolanaM Unit := do
  storeU16 leg 0 (← loadU16 r Rec.venue)
  pubkeyCopy (leg + 2) (r + Rec.pool)
  storeU8 leg 34 (← loadU8 r Rec.flags)
  storeU64 leg 35 (← loadU64 r Rec.price)
  storeU64 leg 43 (← loadU64 r Rec.conf)
  storeU64 leg 51 (← loadU64 r Rec.depth)
  storeU64 leg 59 (← loadU64 rnd Rnd.wsolPrice)
  storeU64 leg 67 (← loadU64 rnd Rnd.wsolConf)

/-- Step 5: the digest of `first` and `second` rebuilt and compared with the stored one. -/
@[noinline] def requireDigest (first second rnd : Ptr) : SolanaM Unit := do
  let b ← stackAlloc 256
  storeU64 b 0 0x505f505550524550 -- "PERPUP_P"
  storeU32 b 8 0x5f524941 -- "AIR_"
  storeU16 b 12 0x3156 -- "V1"
  storeU64 b 14 (← loadU64 first Rec.obsSlot)
  storeU64 b 22 (← loadU64 first Rec.obsTime)
  storeU8 b 30 (← loadU8 first Rec.unit)
  writeLeg (b + 31) first rnd
  writeLeg (b + 106) second rnd
  part (b + 184) 0 b 181
  let rc ← sysSha256 (b + 184) 1 (b + 200)
  SolanaM.require (rc == 0) rc
  SolanaM.require (← digestEq (b + 200) (first + Rec.pairDigest)) errDigest

/-- Step 6, price and confidence of one venue in quote atoms. -/
@[noinline] def venuePrice (r rnd out : Ptr) : SolanaM Unit := do
  let price ← loadU64 r Rec.price
  let conf ← loadU64 r Rec.conf
  if (← loadU64 rnd Rnd.flags) == 0 then
    storeU64 out 0 price
    storeU64 out 8 conf
  else
    let q ← loadU64 rnd Rnd.wsolPrice
    let dq ← loadU64 rnd Rnd.wsolConf
    SolanaM.require (convertible price q) errPrice
    SolanaM.require (conf <= price / 20) errConfidence
    let converted := convertPrice price q
    SolanaM.require (inBand converted) errPrice
    storeU64 out 0 converted
    storeU64 out 8 (convertConf price conf q dq)

/-- Step 6, depth of one venue in quote atoms. -/
@[noinline] def venueDepth (r rnd : Ptr) : SolanaM UInt64 := do
  let depth ← loadU64 r Rec.depth
  if (← loadU64 rnd Rnd.flags) == 0 then return depth
  else
    let low := satSub (← loadU64 rnd Rnd.wsolPrice) (← loadU64 rnd Rnd.wsolConf)
    SolanaM.require (depth <= MAX_DEPTH && depthConvertible depth low) errDepth
    let quote := convertDepth depth low
    SolanaM.require (quote <= MAX_DEPTH) errDepth
    return quote

/-- Steps 6 to 9. -/
@[noinline] def combine (first second rnd : Ptr) : SolanaM Unit := do
  let v ← stackAlloc 32
  venuePrice first rnd v
  venuePrice second rnd (v + 16)
  storeU64 rnd Rnd.depthA (← venueDepth first rnd)
  storeU64 rnd Rnd.depthB (← venueDepth second rnd)
  let pa ← loadU64 v 0
  let pb ← loadU64 v 16
  SolanaM.require (venuesAgree pa pb) errDisagree
  let price := meanOf pa pb
  SolanaM.require (inBand price) errPrice
  let conf := widenedConf pa pb (← loadU64 v 8) (← loadU64 v 24)
  SolanaM.require (conf <= price / 20) errConfidence
  storeU64 rnd Rnd.price price
  storeU64 rnd Rnd.conf conf

/-- Digest and numbers with the two records in canonical order. -/
@[noinline] def orderedRound (first second rnd : Ptr) : SolanaM Unit := do
  requireDigest first second rnd
  combine first second rnd
  storeU16 rnd Rnd.venues (← loadU16 first Rec.venue)
  storeU16 rnd (Rnd.venues + 2) (← loadU16 second Rec.venue)

/-- The order of the leading venue bytes; the venues differ, so it decides the order of the legs. -/
@[inline] def venueRank (venue : UInt16) : UInt64 :=
  (venue.toUInt64 &&& (255 : UInt64)) * 256 + (venue.toUInt64 >>> (8 : UInt64))

/-- Steps 2 to 10 for the records `a` and `b`; `wsol` is account 3. -/
@[noinline] def validateRound (a b : Ptr) (wsol : AccountView) (program rnd : Ptr) : SolanaM Unit := do
  requireSameRound a b
  readClock (rnd + Rnd.clock)
  let time ← loadU64 a Rec.obsTime
  let signedA ← loadU64 a Rec.signedSlot
  let signedB ← loadU64 b Rec.signedSlot
  requireFresh signedA time (rnd + Rnd.clock)
  requireFresh signedB time (rnd + Rnd.clock)
  let flags ← loadU8 a Rec.flags
  storeU64 rnd Rnd.unit ((← loadU8 a Rec.unit) ^^^ 128).toUInt64
  storeU64 rnd Rnd.time time
  storeU64 rnd Rnd.obsSlot (← loadU64 a Rec.obsSlot)
  storeU64 rnd Rnd.signedSlot (min signedA signedB)
  storeU64 rnd Rnd.flags flags.toUInt64
  digestCopy (rnd + Rnd.digest) (a + Rec.pairDigest)
  if flags == FLAG_TWO_HOP then
    SolanaM.require (!(← wsolKey (a + Rec.mint))) errTwoHopWsol
    readWsol wsol program rnd
  else
    requireSystem wsol
    storeU64 rnd Rnd.wsolPrice 0
    storeU64 rnd Rnd.wsolConf 0
  if venueRank (← loadU16 a Rec.venue) < venueRank (← loadU16 b Rec.venue) then orderedRound a b rnd
  else orderedRound b a rnd

/-! ### Publishers (8.3, step 10) -/

/-- Everything two records of one venue have to share. The signed slot, the signer and the bump are
    each record's own. -/
@[noinline] def requireSameReport (a c : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (a + Rec.mint) (c + Rec.mint)) errReports
  SolanaM.require (← pubkeyEq (a + Rec.pool) (c + Rec.pool)) errReports
  SolanaM.require (← pubkeyEq (a + Rec.peerPool) (c + Rec.peerPool)) errReports
  SolanaM.require (((← loadU64 a Rec.venue) <<< 8) == ((← loadU64 c Rec.venue) <<< 8)) errReports
  SolanaM.require ((← loadU64 a Rec.price) == (← loadU64 c Rec.price)) errReports
  SolanaM.require ((← loadU64 a Rec.conf) == (← loadU64 c Rec.conf)) errReports
  SolanaM.require ((← loadU64 a Rec.depth) == (← loadU64 c Rec.depth)) errReports
  SolanaM.require ((← loadU64 a Rec.obsSlot) == (← loadU64 c Rec.obsSlot)) errReports
  SolanaM.require ((← loadU64 a Rec.obsTime) == (← loadU64 c Rec.obsTime)) errReports
  SolanaM.require ((← loadU8 a Rec.flags) == (← loadU8 c Rec.flags)) errReports
  SolanaM.require (← digestEq (a + Rec.pairDigest) (c + Rec.pairDigest)) errReports

/-- The record `c` of the second report repeats `a`; its signed slot counts too. -/
@[noinline] def joinRecord (a c rnd : Ptr) : SolanaM Unit := do
  requireSameReport a c
  let signed ← loadU64 c Rec.signedSlot
  requireFresh signed (← loadU64 rnd Rnd.time) (rnd + Rnd.clock)
  storeU64 rnd Rnd.signedSlot (min (← loadU64 rnd Rnd.signedSlot) signed)

@[noinline] def signerOf (r : Ptr) : SolanaM UInt64 := do
  return (← loadU8 r Rec.signerMask).toUInt64

/-- Accounts 5 and 6: the report of a second publisher, in the order of accounts 1 and 2. -/
@[noinline] def joinReport (arr a b program rnd : Ptr) : SolanaM Unit := do
  let c ← recordOf (← acc arr 5) program
  let d ← recordOf (← acc arr 6) program
  SolanaM.require (twoSigners (← signerOf a) (← signerOf b) (← signerOf c) (← signerOf d)) errSigners
  joinRecord a c rnd
  joinRecord b d rnd

/-- `requireQuorum` knows two thresholds; a build with another one would ask for one signature. -/
theorem threshold_known : THRESHOLD = 1 ∨ THRESHOLD = 2 := by decide

/-- As many different publishers as the build demands signed this round. -/
@[noinline] def requireQuorum (arr a b program rnd : Ptr) : SolanaM Unit := do
  if THRESHOLD == 2 then joinReport arr a b program rnd
  else SolanaM.require (oneSigner (← signerOf a) (← signerOf b)) errSigners

end PerpUpG0003.Feed
