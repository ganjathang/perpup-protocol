/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcodes 3 `InitMintRef`, 4 `InitPrice` and 5 `Publish` (INTERFACE.md sections 5.3 and 8.3).
-/
import PerpUpG0003.Feed.Observe

open LeanSVM LeanSVM.CPI

namespace PerpUpG0003.Feed

/-- [0 payer S W, 1 mintRef W, 2 system]; data 41: mint @1, fund @33. -/
@[noinline] def initMintRef (arr data program : Ptr) : SolanaM Unit := do
  let payer ← acc arr 0
  let target ← acc arr 1
  let system ← acc arr 2
  requirePayer payer
  requireWritable target
  requireSystem system
  let s ← stackAlloc seedBlock
  let list ← stackAlloc 40
  seedTag s mintRefTag
  part (s + 16) 1 (data + 1) 32
  findSeeds s 2 program errAddress
  SolanaM.require (← pubkeyEq (AccountView.keyPtr target) (s + 128)) errAddress
  SolanaM.require (← absent target) errExists
  storeU64 list 0 payer
  storeU64 list 8 target
  storeU64 list 16 system
  storeU64 list 24 program
  let bump ← createAt list s 2 (← loadU64 data 33) mintRefSize
  let d := AccountView.dataPtr target
  storeU64 d 0 mintRefMagic
  storeU8 d Ref.bump bump
  pubkeyCopy (d + Ref.mint) (data + 1)

/-- The fields of a price account that never change. -/
@[noinline] def bindPrice (d reference program : Ptr) (unit bump : UInt8) : SolanaM Unit := do
  storeU64 d 0 priceDiscriminator
  pubkeyCopy (d + Price.authority) program
  storeU8 d Price.verification 1
  pubkeyCopy (d + Price.feedId) (AccountView.dataPtr reference + Ref.mint)
  storeU32 d Price.exponent EXPONENT_E6
  pubkeyCopy (d + Price.mintRef) (AccountView.keyPtr reference)
  storeU8 d Price.unit unit
  storeU8 d Price.bump bump
  storeU16 d Price.layoutVersion priceLayoutVersion

/-- [0 payer S W, 1 price W, 2 mintRef, 3 system]; data 10: unit @1, fund @2. -/
@[noinline] def initPrice (arr data program : Ptr) : SolanaM Unit := do
  let payer ← acc arr 0
  let target ← acc arr 1
  let reference ← acc arr 2
  let system ← acc arr 3
  requirePayer payer
  requireWritable target
  requireSystem system
  let unit ← loadU8 data 1
  requireUnit unit
  let q ← mintRefOf reference program ownReference
  let s ← stackAlloc seedBlock
  let list ← stackAlloc 40
  seedTag s priceTag
  part (s + 16) 1 (q + Ref.mint) 32
  part (s + 16) 2 (data + 1) 1
  findSeeds s 3 program errAddress
  SolanaM.require (← pubkeyEq (AccountView.keyPtr target) (s + 128)) errAddress
  SolanaM.require (← absent target) errExists
  storeU64 list 0 payer
  storeU64 list 8 target
  storeU64 list 16 system
  storeU64 list 24 program
  let bump ← createAt list s 3 (← loadU64 data 2) priceSize
  bindPrice (AccountView.dataPtr target) reference program unit bump

@[noinline] def requireCleanPrice (d : Ptr) : SolanaM Unit := do
  SolanaM.require (← zeroKey (d + Price.reservedA)) errReserved
  let a ← loadU64 d Price.reservedB
  let b ← loadU64 d (Price.reservedB + 8)
  let c ← loadU64 d (Price.reservedB + 16)
  let e ← loadU8 d (Price.reservedB + 24)
  SolanaM.require ((a ||| b ||| c) == 0 && e == 0) errReserved
  let f ← loadU64 d Price.reservedC
  let g ← loadU32 d (Price.reservedC + 8)
  let h ← loadU16 d (Price.reservedC + 12)
  SolanaM.require (f == 0 && g == 0 && h == 0) errReserved
  SolanaM.require ((← loadU8 d Price.flags) <= FLAG_TWO_HOP) errReserved

/-- A price account at the address of its own mint and unit. -/
@[noinline] def priceOf (a : AccountView) (program : Ptr) : SolanaM Ptr := do
  let d ← owned a program priceSize priceDiscriminator errAddress
  SolanaM.require ((← loadU16 d Price.layoutVersion) == priceLayoutVersion) errLayoutVersion
  let packed := packTag priceTag (← loadU8 d Price.bump)
  let diff ← unitSeedDiff packed (d + Price.feedId) (d + Price.unit) program (AccountView.keyPtr a)
  SolanaM.require (diff == 0) errAddress
  requireCleanPrice d
  return d

/-- Shows the reference `q`, multiplied by `factor`, in the price account `d`. -/
@[noinline] def showReference (d q : Ptr) (factor : UInt64) : SolanaM Unit := do
  let price := (← loadU64 q Ref.refPrice) * factor
  let conf := (← loadU64 q Ref.refConf) * factor
  storeU64 d Price.previousPublishTime (← loadU64 d Price.publishTime)
  storeU64 d Price.price price
  storeU64 d Price.conf conf
  storeU64 d Price.emaPrice price
  storeU64 d Price.emaConf conf
  storeU64 d Price.publishTime (← loadU64 q Ref.refTime)
  storeU64 d Price.postedSlot (← loadU64 q Ref.refPostedSlot)
  storeU64 d Price.obsSlot (← loadU64 q Ref.refObsSlot)
  storeU64 d Price.signedSlot (← loadU64 q Ref.refSignedSlot)
  storeU64 d Price.depthA (← loadU64 q Ref.depthA)
  storeU64 d Price.depthB (← loadU64 q Ref.depthB)
  storeU16 d Price.venueA (← loadU16 q Ref.venueA)
  storeU16 d Price.venueB (← loadU16 q Ref.venueB)
  storeU8 d Price.flags (← loadU8 q Ref.flags)
  digestCopy (d + Price.digest) (q + Ref.refDigest)

/-- [0 price W, 1 mintRef]. -/
@[noinline] def publish (arr program : Ptr) : SolanaM Unit := do
  let target ← acc arr 0
  let reference ← acc arr 1
  requireWritable target
  let q ← mintRefOf reference program ownReference
  let d ← priceOf target program
  SolanaM.require (← pubkeyEq (d + Price.mintRef) (AccountView.keyPtr reference)) errAddress
  SolanaM.require ((← loadU8 q Ref.hasHistory) == 1) errReference
  let unit := ((← loadU8 d Price.unit) ^^^ 128).toUInt64
  let refUnit := ((← loadU8 q Ref.refUnit) ^^^ 128).toUInt64
  SolanaM.require (refUnit <= unit) errPublishFiner
  SolanaM.require (publishable (← loadU64 q Ref.refPrice) (unit - refUnit)) errPublishDomain
  if (← digestEq (d + Price.digest) (q + Ref.refDigest)) then
    if (← loadU64 d Price.publishTime) == (← loadU64 q Ref.refTime) then return ()
  showReference d q (pow10 (unit - refUnit))

end PerpUpG0003.Feed
