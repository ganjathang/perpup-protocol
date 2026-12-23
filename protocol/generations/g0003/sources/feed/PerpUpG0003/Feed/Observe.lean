/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcode 0 `Observe`: one signed observation of one venue (INTERFACE.md sections 8.2 and 8.3).
-/
import PerpUpG0003.Feed.Support

open LeanSVM LeanSVM.CPI

namespace PerpUpG0003.Feed

/-! ### The Ed25519 instruction before this one: one signature over 256 bytes, all parts inline. -/
abbrev ED_HEADER_0 : UInt64 := 0x0010ffff00300001
abbrev ED_HEADER_1 : UInt64 := 0xffff01000070ffff
abbrev ED_DATA_LEN : UInt64 := 368
abbrev ED_INSTRUCTION_LEN : UInt64 := 404

/-- Writes the signer bit of the key at `key` to `signer`. -/
@[noinline] def writeSigner (key signer : Ptr) : SolanaM Unit := do
  let first ← keyIs key PUBLISHER_1_0 PUBLISHER_1_1 PUBLISHER_1_2 PUBLISHER_1_3
  let second ← keyIs key PUBLISHER_2_0 PUBLISHER_2_1 PUBLISHER_2_2 PUBLISHER_2_3
  let third ← keyIs key PUBLISHER_3_0 PUBLISHER_3_1 PUBLISHER_3_2 PUBLISHER_3_3
  let bit := signerBit PUBLISHER_COUNT first second third
  SolanaM.require (bit != 0) errPublisher
  storeU64 signer 0 bit

/-- The message signed by a publisher, whose bit goes to `signer`. -/
@[noinline] def signedMessage (instructions : AccountView) (signer : Ptr) : SolanaM Ptr := do
  SolanaM.require (← keyIs (AccountView.keyPtr instructions) INSTRUCTIONS_SYSVAR_0 INSTRUCTIONS_SYSVAR_1
    INSTRUCTIONS_SYSVAR_2 INSTRUCTIONS_SYSVAR_3) errSysvar
  let len ← AccountView.dataLen instructions
  let d := AccountView.dataPtr instructions
  SolanaM.require (len >= 4) errNoSignature
  let count := (← loadU16 d 0).toUInt64
  let current := (← loadU16 d (len - 2)).toUInt64
  SolanaM.require (current >= 1 && current < count && 2 + 2 * count + 2 <= len) errNoSignature
  let start := (← loadU16 d (2 * current)).toUInt64
  SolanaM.require (start + ED_INSTRUCTION_LEN + 2 <= len) errNoSignature
  let ix := d + start
  SolanaM.require ((← loadU16 ix 0) == 0) errNoSignature
  SolanaM.require (← keyIs (ix + 2) ED25519_PROGRAM_0 ED25519_PROGRAM_1 ED25519_PROGRAM_2 ED25519_PROGRAM_3) errNoSignature
  SolanaM.require ((← loadU16 ix 34).toUInt64 == ED_DATA_LEN) errNoSignature
  let e := ix + 36
  SolanaM.require ((← loadU64 e 0) == ED_HEADER_0 && (← loadU64 e 8) == ED_HEADER_1) errNoSignature
  writeSigner (e + 16) signer
  return e + 112

@[noinline] def requireDomain (m program : Ptr) : SolanaM Unit := do
  SolanaM.require ((← loadU64 m 0) == DOMAIN_0 && (← loadU64 m 8) == DOMAIN_1) errDomain
  SolanaM.require (← keyIs (m + Msg.genesis) GENESIS_HASH_0 GENESIS_HASH_1 GENESIS_HASH_2 GENESIS_HASH_3) errDomain
  SolanaM.require (← pubkeyEq (m + Msg.program) program) errDomain

@[noinline] def requirePair (m : Ptr) : SolanaM Unit := do
  let mint := m + Msg.mint
  SolanaM.require ((← loadU8 m Msg.quoteDecimals) == QUOTE_DECIMALS) errPair
  SolanaM.require (!(← zeroKey mint)) errPair
  SolanaM.require (!(← keyIs mint QUOTE_MINT_0 QUOTE_MINT_1 QUOTE_MINT_2 QUOTE_MINT_3)) errPair
  SolanaM.require (!(← keyIs mint SOURCE_QUOTE_MINT_0 SOURCE_QUOTE_MINT_1 SOURCE_QUOTE_MINT_2 SOURCE_QUOTE_MINT_3)) errPair
  if (← loadU8 m Msg.flags) == FLAG_TWO_HOP then SolanaM.require (!(← wsolKey mint)) errTwoHopWsol

@[noinline] def requireVenues (m : Ptr) : SolanaM Unit := do
  let venue ← loadU16 m Msg.venue
  let peer ← loadU16 m Msg.peerVenue
  SolanaM.require (venueRegistered venue && venueRegistered peer && venue != peer) errVenue
  SolanaM.require (!(← zeroKey (m + Msg.pool))) errVenue
  SolanaM.require (!(← zeroKey (m + Msg.peerPool))) errVenue
  SolanaM.require (!(← pubkeyEq (m + Msg.pool) (m + Msg.peerPool))) errVenue

@[noinline] def requireUnit (unit : UInt8) : SolanaM Unit :=
  SolanaM.require (UNIT_LOWEST <= unit ^^^ 128 && unit ^^^ 128 <= UNIT_HIGHEST) errUnit

@[noinline] def requireNumbers (m : Ptr) : SolanaM Unit := do
  requireUnit (← loadU8 m Msg.unit)
  let price ← loadU64 m Msg.price
  if (← loadU8 m Msg.flags) == FLAG_TWO_HOP then SolanaM.require (price != 0) errPrice
  else SolanaM.require (inBand price) errPrice
  SolanaM.require ((← loadU64 m Msg.conf) <= price / 20) errConfidence
  SolanaM.require ((← loadU64 m Msg.depth) <= MAX_DEPTH) errDepth

@[noinline] def requireMessage (m : Ptr) : SolanaM Unit := do
  SolanaM.require ((← loadU8 m Msg.flags) <= FLAG_TWO_HOP) errReserved
  let g0 ← loadU64 m Msg.pairDigest
  let g1 ← loadU64 m (Msg.pairDigest + 8)
  let g2 ← loadU64 m (Msg.pairDigest + 16)
  SolanaM.require ((g0 ||| g1 ||| g2) != 0) errNotSameRound
  requirePair m
  requireVenues m
  requireNumbers m
  let clock ← stackAlloc 16
  readClock clock
  requireFresh (← loadU64 m Msg.signedSlot) (← loadU64 m Msg.obsTime) clock

/-- In a build whose source cluster is the local one, a source slot is a local slot. -/
@[noinline] def requireSourceSlot (m : Ptr) : SolanaM Unit := do
  if SOURCE_IS_LOCAL == 1 then
    SolanaM.require ((← loadU64 m Msg.obsSlot) <= (← loadU64 m Msg.signedSlot)) errSourceSlot

/-- Everything except magic and bump. -/
@[noinline] def writeRecord (r m signer : Ptr) : SolanaM Unit := do
  pubkeyCopy (r + Rec.mint) (m + Msg.mint)
  pubkeyCopy (r + Rec.pool) (m + Msg.pool)
  pubkeyCopy (r + Rec.peerPool) (m + Msg.peerPool)
  storeU32 r Rec.venue (← loadU32 m Msg.venue)
  storeU16 r Rec.baseDecimals (← loadU16 m Msg.baseDecimals)
  storeU8 r Rec.unit (← loadU8 m Msg.unit)
  storeU64 r Rec.price (← loadU64 m Msg.price)
  storeU64 r Rec.conf (← loadU64 m Msg.conf)
  storeU64 r Rec.depth (← loadU64 m Msg.depth)
  storeU64 r Rec.obsSlot (← loadU64 m Msg.obsSlot)
  storeU64 r Rec.obsTime (← loadU64 m Msg.obsTime)
  storeU64 r Rec.signedSlot (← loadU64 m Msg.signedSlot)
  storeU8 r Rec.signerMask (← loadU8 signer 0)
  storeU8 r Rec.flags (← loadU8 m Msg.flags)
  digestCopy (r + Rec.pairDigest) (m + Msg.pairDigest)

/-- [0 payer S W, 1 record W, 2 instructions sysvar, 3 system]; data 9: fund @1. -/
@[noinline] def observe (arr data program : Ptr) : SolanaM Unit := do
  let payer ← acc arr 0
  let target ← acc arr 1
  let system ← acc arr 3
  requirePayer payer
  requireWritable target
  requireSystem system
  let signer ← stackAlloc 8
  let m ← signedMessage (← acc arr 2) signer
  requireDomain m program
  requireMessage m
  let s ← stackAlloc seedBlock
  let list ← stackAlloc 40
  seedTag s (recordTag + (← loadU16 m Msg.venue).toUInt32 * 65536)
  part (s + 16) 1 (m + Msg.mint) 32
  part (s + 16) 2 (m + Msg.pool) 32
  part (s + 16) 3 signer 1
  findSeeds s 4 program errAddress
  SolanaM.require (← pubkeyEq (AccountView.keyPtr target) (s + 128)) errAddress
  if (← absent target) then
    requireSourceSlot m
    storeU64 list 0 payer
    storeU64 list 8 target
    storeU64 list 16 system
    storeU64 list 24 program
    let bump ← createAt list s 4 (← loadU64 data 1) recordSize
    let r := AccountView.dataPtr target
    storeU64 r 0 recordMagic
    storeU8 r Rec.bump bump
    writeRecord r m signer
  else
    let r ← recordOf target program
    SolanaM.require ((← loadU64 m Msg.obsTime) > (← loadU64 r Rec.obsTime)) errNotNewer
    requireSourceSlot m
    writeRecord r m signer

end PerpUpG0003.Feed
