/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcode 1 `Aggregate`: the reference in force and the transition table (INTERFACE.md sections 8.3,
  step 11, 8.4, 8.5 and 8.6).
-/
import PerpUpG0003.Feed.Round

open LeanSVM LeanSVM.CPI

namespace PerpUpG0003.Feed

/-! The reference in force. `kind` is 0 for none, 1 for the own and 2 for an inherited reference.
    `selection` is a unit as `byte XOR 128`, or 0 for none. -/
abbrev baseBlock : UInt64 := 64
namespace Base
  abbrev kind : UInt64 := 0
  abbrev price : UInt64 := 8
  abbrev unit : UInt64 := 16
  abbrev time : UInt64 := 24
  abbrev selection : UInt64 := 32
  abbrev digest : UInt64 := 40
end Base

@[noinline] def takeBase (q base : Ptr) (kind : UInt64) : SolanaM Unit := do
  storeU64 base Base.kind kind
  storeU64 base Base.price (← loadU64 q Ref.refPrice)
  storeU64 base Base.unit ((← loadU8 q Ref.refUnit) ^^^ 128).toUInt64
  storeU64 base Base.time (← loadU64 q Ref.refTime)
  digestCopy (base + Base.digest) (q + Ref.refDigest)
  if (← loadU8 q Ref.selValid) == 1 then
    storeU64 base Base.selection ((← loadU8 q Ref.selUnit) ^^^ 128).toUInt64
  else storeU64 base Base.selection 0

/-- Account 4 while the mint has no own history and a predecessor is compiled in. The address is
    checked whether or not an account exists there. -/
@[noinline] def inherit (a : AccountView) (mint base : Ptr) : SolanaM Unit := do
  let s ← stackAlloc seedBlock
  let program ← stackAlloc 32
  storeKeyWords program PREDECESSOR_FEED_0 PREDECESSOR_FEED_1 PREDECESSOR_FEED_2 PREDECESSOR_FEED_3
  seedTag s mintRefTag
  part (s + 16) 1 mint 32
  findSeeds s 2 program errPredecessor
  SolanaM.require (← pubkeyEq (AccountView.keyPtr a) (s + 128)) errPredecessor
  if (← absent a) then return ()
  let q ← mintRefOf a program predecessorReference
  if (← loadU8 q Ref.hasHistory) == 1 then takeBase q base 2

@[inline] def hasPredecessor : Bool :=
  (PREDECESSOR_FEED_0 ||| PREDECESSOR_FEED_1 ||| PREDECESSOR_FEED_2 ||| PREDECESSOR_FEED_3) != 0

@[noinline] def referenceInForce (d : Ptr) (a : AccountView) (base : Ptr) : SolanaM Unit := do
  storeU64 base Base.kind 0
  storeU64 base Base.selection 0
  if (← loadU8 d Ref.hasHistory) == 1 then
    SolanaM.require (← zeroKey (AccountView.keyPtr a)) errPredecessor
    takeBase d base 1
  else if hasPredecessor then inherit a (d + Ref.mint) base
  else SolanaM.require (← zeroKey (AccountView.keyPtr a)) errPredecessor

@[noinline] def liveArming (d rnd base : Ptr) : SolanaM Bool := do
  return armingLive (← loadU8 d Ref.armed).toUInt64 (← loadU64 rnd (Rnd.clock + 8)) (← loadU64 d Ref.armedAt)
    (← loadU64 d Ref.armedRefTime) (← loadU64 base Base.time)

@[noinline] def confirmsCandidate (d rnd : Ptr) : SolanaM Bool := do
  let isRipe := ripe (← loadU64 rnd (Rnd.clock + 8)) (← loadU64 d Ref.armedAt) (← loadU64 d Ref.candTime)
    (← loadU64 rnd Rnd.clock) (← loadU64 d Ref.candSignedSlot)
  let unit := ((← loadU8 d Ref.candUnit) ^^^ 128).toUInt64
  return isRipe && agrees (← loadU64 rnd Rnd.price) (← loadU64 rnd Rnd.unit) (← loadU64 d Ref.candPrice) unit

@[noinline] def insideAllowance (rnd base : Ptr) : SolanaM Bool := do
  let time ← loadU64 rnd Rnd.time
  let since := satSub time (← loadU64 base Base.time)
  return inside (← loadU64 rnd Rnd.price) (← loadU64 rnd Rnd.unit) (← loadU64 base Base.price) (← loadU64 base Base.unit) since

/-- The row of the table in 8.4 for a round with a reference in force. -/
@[noinline] def judge (d rnd base : Ptr) (live : Bool) : SolanaM UInt64 := do
  let time ← loadU64 rnd Rnd.time
  let refTime ← loadU64 base Base.time
  let sameDigest ← digestEq (rnd + Rnd.digest) (base + Base.digest)
  let sameCandidate ← digestEq (rnd + Rnd.digest) (d + Ref.candDigest)
  let olderThanCandidate := time <= (← loadU64 d Ref.candTime)
  let isInside ← insideAllowance rnd base
  let confirms ← confirmsCandidate d rnd
  return firstRow false (sameDigest && time == refTime) (time <= refTime) live sameCandidate olderThanCandidate isInside confirms

/-- Stores the round as the reference and the selection `selection` (0 for none). -/
@[noinline] def storeReference (d rnd : Ptr) (selection : UInt64) : SolanaM Unit := do
  storeU8 d Ref.hasHistory 1
  storeU8 d Ref.refUnit ((← loadU64 rnd Rnd.unit).toUInt8 ^^^ 128)
  if selection == 0 then
    storeU8 d Ref.selValid 0
    storeU8 d Ref.selUnit 0
  else
    storeU8 d Ref.selValid 1
    storeU8 d Ref.selUnit (selection.toUInt8 ^^^ 128)
  storeU8 d Ref.flags (← loadU64 rnd Rnd.flags).toUInt8
  storeU64 d Ref.refPrice (← loadU64 rnd Rnd.price)
  storeU64 d Ref.refConf (← loadU64 rnd Rnd.conf)
  storeU64 d Ref.refTime (← loadU64 rnd Rnd.time)
  storeU64 d Ref.refPostedSlot (← loadU64 rnd Rnd.clock)
  storeU64 d Ref.refObsSlot (← loadU64 rnd Rnd.obsSlot)
  storeU64 d Ref.refSignedSlot (← loadU64 rnd Rnd.signedSlot)
  storeU64 d Ref.depthA (← loadU64 rnd Rnd.depthA)
  storeU64 d Ref.depthB (← loadU64 rnd Rnd.depthB)
  digestCopy (d + Ref.refDigest) (rnd + Rnd.digest)
  storeU16 d Ref.venueA (← loadU16 rnd Rnd.venues)
  storeU16 d Ref.venueB (← loadU16 rnd (Rnd.venues + 2))

@[noinline] def clearArming (d : Ptr) : SolanaM Unit := do
  storeU8 d Ref.armed 0
  storeU8 d Ref.candUnit 0
  storeU64 d Ref.armedAt 0
  storeU64 d Ref.candPrice 0
  storeU64 d Ref.candTime 0
  storeU64 d Ref.candDigest 0
  storeU64 d (Ref.candDigest + 8) 0
  storeU64 d (Ref.candDigest + 16) 0
  storeU64 d Ref.candSignedSlot 0
  storeU64 d Ref.candPostedSlot 0
  storeU64 d Ref.armedRefTime 0

@[noinline] def storeCandidate (d rnd : Ptr) : SolanaM Unit := do
  storeU8 d Ref.candUnit ((← loadU64 rnd Rnd.unit).toUInt8 ^^^ 128)
  storeU64 d Ref.candPrice (← loadU64 rnd Rnd.price)
  storeU64 d Ref.candTime (← loadU64 rnd Rnd.time)
  storeU64 d Ref.candSignedSlot (← loadU64 rnd Rnd.signedSlot)
  storeU64 d Ref.candPostedSlot (← loadU64 rnd Rnd.clock)
  digestCopy (d + Ref.candDigest) (rnd + Rnd.digest)

@[noinline] def acceptRound (d rnd base : Ptr) : SolanaM Unit := do
  let selection := selectUnit (← loadU64 rnd Rnd.price) (← loadU64 rnd Rnd.unit) (← loadU64 base Base.selection)
  storeReference d rnd selection
  clearArming d

/-- Rows 2 to 9. -/
@[noinline] def applyTable (d rnd base : Ptr) : SolanaM Unit := do
  let live ← liveArming d rnd base
  let row ← judge d rnd base live
  if row == 2 then
    if (← loadU64 base Base.kind) == 2 then
      storeReference d rnd (← loadU64 base Base.selection)
      if live then return () else clearArming d
    else return ()
  else if row == 3 || row == 5 then SolanaM.fail errNotNewer
  else if row == 4 then return ()
  else if row == 6 || row == 8 then acceptRound d rnd base
  else if row == 7 then
    storeU8 d Ref.armed 1
    storeU64 d Ref.armedAt (← loadU64 rnd (Rnd.clock + 8))
    storeU64 d Ref.armedRefTime (← loadU64 base Base.time)
    storeCandidate d rnd
  else storeCandidate d rnd

/-- [0 mintRef W, 1 record, 2 record, 3 WSOL reference or system, 4 predecessor reference or system,
    and with a threshold of two: 5 record, 6 record of a second publisher]. -/
@[noinline] def aggregate (arr program : Ptr) : SolanaM Unit := do
  let target ← acc arr 0
  requireWritable target
  let a ← recordOf (← acc arr 1) program
  let b ← recordOf (← acc arr 2) program
  let d ← mintRefOf target program ownReference
  SolanaM.require (← pubkeyEq (d + Ref.mint) (a + Rec.mint)) errAddress
  let rnd ← stackAlloc roundBlock
  let base ← stackAlloc baseBlock
  validateRound a b (← acc arr 3) program rnd
  requireQuorum arr a b program rnd
  referenceInForce d (← acc arr 4) base
  if (← loadU64 base Base.kind) == 0 then acceptRound d rnd base
  else applyTable d rnd base

end PerpUpG0003.Feed
