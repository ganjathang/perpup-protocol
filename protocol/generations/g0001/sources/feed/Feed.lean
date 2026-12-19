/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Generation 1 FEED. Observe records the compiled publisher's signed pool observation.
  Aggregate publishes mutually named observations from one round as Pyth PriceUpdateV2.
  SPEC.md sections 4, 7 and 16 define the wire formats, check order and effects.
-/
import LeanSVM
import Percolator.OracleAdapter
import PerpUpG0001.FeedConfig

open LeanSVM LeanSVM.Math LeanSVM.CPI PerpUpG0001.FeedConfig

namespace PerpUpG0001.Feed


namespace FErr
  abbrev badInstruction : UInt64 := 1000
  abbrev badAccounts    : UInt64 := 1001
  abbrev badSysvar      : UInt64 := 1002
  abbrev noSignature    : UInt64 := 1003
  abbrev badPublisher   : UInt64 := 1004
  abbrev badDomain      : UInt64 := 1005
  abbrev badPair        : UInt64 := 1006
  abbrev badVenue       : UInt64 := 1007
  abbrev badRecord      : UInt64 := 1008
  abbrev badPrice       : UInt64 := 1009
  abbrev stale          : UInt64 := 1010
  abbrev replayed       : UInt64 := 1011
  abbrev sameVenue      : UInt64 := 1012
  abbrev disagree       : UInt64 := 1013
  abbrev samePool       : UInt64 := 1014
  abbrev wideConfidence : UInt64 := 1015
  abbrev notSameRound   : UInt64 := 1017
  abbrev badDepth       : UInt64 := 1018
  abbrev badLot      : UInt64 := 1019
  abbrev badReserved   : UInt64 := 1020
end FErr

abbrev DOMAIN_0 : UInt64 := 0x465f505550524550
abbrev DOMAIN_1 : UInt64 := 0x3253424f5f444545
abbrev MSG_LEN : UInt64 := 256
namespace MsgOff
  abbrev genesis       : UInt64 := 16
  abbrev program       : UInt64 := 48
  abbrev mint          : UInt64 := 80
  abbrev pool          : UInt64 := 112
  abbrev peerPool      : UInt64 := 144
  abbrev venue         : UInt64 := 176
  abbrev peerVenue     : UInt64 := 178
  abbrev baseDecimals  : UInt64 := 180
  abbrev quoteDecimals : UInt64 := 181
  abbrev lotExp        : UInt64 := 182
  abbrev signer        : UInt64 := 183
  abbrev price         : UInt64 := 184
  abbrev conf          : UInt64 := 192
  abbrev depth         : UInt64 := 200
  abbrev obsSlot       : UInt64 := 208
  abbrev obsTime       : UInt64 := 216
  abbrev signedSlot    : UInt64 := 224
  abbrev reserved      : UInt64 := 232
end MsgOff

abbrev RECORD_MAGIC : UInt64 := 0x3330444956455550 -- "PUEVID03"
abbrev RECORD_SIZE : UInt64 := 192
abbrev RECORD_TAG : UInt32 := 0x7665
namespace RecOff
  abbrev mint          : UInt64 := 8
  abbrev pool          : UInt64 := 40
  abbrev peerPool      : UInt64 := 72
  abbrev venue         : UInt64 := 104
  abbrev peerVenue     : UInt64 := 106
  abbrev baseDecimals  : UInt64 := 108
  abbrev quoteDecimals : UInt64 := 109
  abbrev lotExp        : UInt64 := 110
  abbrev bump          : UInt64 := 111
  abbrev price         : UInt64 := 112
  abbrev conf          : UInt64 := 120
  abbrev depth         : UInt64 := 128
  abbrev obsSlot       : UInt64 := 136
  abbrev obsTime       : UInt64 := 144
  abbrev signedSlot    : UInt64 := 152
  abbrev signerMask    : UInt64 := 160
end RecOff

abbrev FEED_TAG : UInt32 := 0x6465666d -- "mfed"
abbrev FEED_SIZE : UInt64 := 240
namespace FeedSrc
  abbrev recordA    : UInt64 := 136
  abbrev recordB    : UInt64 := 168
  abbrev obsSlot    : UInt64 := 200
  abbrev signedSlot : UInt64 := 208
  abbrev depthA     : UInt64 := 216
  abbrev depthB     : UInt64 := 224
  abbrev lotExp     : UInt64 := 232
  abbrev bump       : UInt64 := 233
  abbrev venueA     : UInt64 := 234
  abbrev venueB     : UInt64 := 236
end FeedSrc
abbrev EXPO_E6 : UInt32 := 0xFFFFFFFA             -- -6
namespace PythExtra
  abbrev writeAuthority : UInt64 := 8
  abbrev prevPublishTime : UInt64 := 101
  abbrev emaPrice : UInt64 := 109
  abbrev emaConf : UInt64 := 117
end PythExtra

-- Ed25519 precompile instruction as solana-ed25519-program builds it for one signature with every offset in the
-- instruction itself (index u16::MAX): header (16 bytes), public key at 16, signature at 48, message at 112.
abbrev ED_HEADER_0 : UInt64 := 0x0010ffff00300001 -- [1, 0, 48:u16, 0xFFFF, 16:u16, 0xFFFF]
abbrev ED_HEADER_1 : UInt64 := 0xffff01000070ffff -- [112:u16, 256:u16, 0xFFFF] (bytes 8..16)
abbrev ED_DATA_LEN : UInt64 := 368                -- 112 + MSG_LEN
abbrev ED_IX_LEN : UInt64 := 404                  -- 2 (no accounts) + 32 program + 2 length + data

/-! ### Small checks -/

@[noinline] def keyIs (p : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Bool := do
  let a ← loadU64 p 0
  let b ← loadU64 p 8
  let c ← loadU64 p 16
  let d ← loadU64 p 24
  return a == w0 && b == w1 && c == w2 && d == w3


/-- Both PDAs use [tag(4), mint(32), third]. The third seed is a pool pubkey for a record
    and one signed lot-exponent byte for a market feed. -/
@[noinline] def requirePda (target : AccountView) (program : Ptr) (tag : UInt32)
    (mint third : Ptr) (thirdLen : UInt64) : SolanaM UInt8 := do
  let buf ← stackAlloc 96
  storeU32 buf 0 tag
  storeU64 buf 8 buf
  storeU64 buf 16 4
  storeU64 buf 24 mint
  storeU64 buf 32 32
  storeU64 buf 40 third
  storeU64 buf 48 thirdLen
  let rc ← sysTryFindProgramAddress (buf + 8) 3 program (buf + 56) (buf + 88)
  SolanaM.require (rc == 0) FErr.badRecord
  SolanaM.require (← pubkeyEq (AccountView.keyPtr target) (buf + 56)) FErr.badRecord
  loadU8 buf 88

/-- Computes the supported runtime rent thresholds (1.0 or 2.0) without floating-point operations. -/
@[noinline] def rentExempt (space : UInt64) : SolanaM UInt64 := do
  let rent ← stackAlloc 24
  let rc ← sysGetRent rent
  SolanaM.require (rc == 0) rc
  let rate ← loadU64 rent 0
  let bits ← loadU64 rent 8
  SolanaM.require (bits == 0x3ff0000000000000 || bits == 0x4000000000000000) FErr.badAccounts
  let bytes := space + 128
  let scaled := if bits == 0x4000000000000000 then 2 * bytes else bytes
  mulDiv64 rate scaled 1

/-- System Allocate followed by Assign, signed with the same three seeds used for the address and its bump. -/
@[inline] def allocateAndAssign (target sysProg : AccountView)
    (program : Ptr) (space : UInt64) (tag : UInt32) (mint third : Ptr)
    (thirdLen : UInt64) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 240
  let metas := buf + 40
  let info := buf + 56
  let data := buf + 112
  let tagPtr := buf + 232
  let bumpPtr := buf + 236
  storeU32 tagPtr 0 tag
  storeU8 bumpPtr 0 bump
  let signers ← writePdaSignerSeeds4 (buf + 152) tagPtr 4 mint 32 third thirdLen bumpPtr 1
  writeMeta metas target 1 1
  writeAccountInfo info target
  storeU32 data 0 8
  storeU64 data 4 space
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 12
  let rc ← sysInvokeSignedC buf info 1 signers 1
  SolanaM.require (rc == 0) rc
  -- Refresh the account info after Allocate changes the target's data length.
  writeAccountInfo info target
  storeU32 data 0 1
  pubkeyCopy (data + 4) program
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 36
  let rc ← sysInvokeSignedC buf info 1 signers 1
  SolanaM.require (rc == 0) rc

@[noinline] def createPda (payer target sysProg : AccountView) (program : Ptr) (space : UInt64)
    (tag : UInt32) (mint third : Ptr) (thirdLen : UInt64) (bump : UInt8) : SolanaM Unit := do
  SolanaM.require ((← AccountView.dataLen target) == 0 &&
    (← keyIs (AccountView.ownerPtr target) 0 0 0 0)) FErr.badRecord
  SolanaM.require (← AccountView.isWritable target) FErr.badAccounts
  let need ← rentExempt space
  let held ← AccountView.lamports target
  if held < need then systemTransfer sysProg payer target (need - held)
  allocateAndAssign target sysProg program space tag mint third thirdLen bump

@[noinline] def requireAgreement (a b : UInt64) : SolanaM Unit := do
  let lo := min a b
  let hi := max a b
  let band ← mulDiv64 lo PRICE_AGREEMENT_BPS BPS
  SolanaM.require (hi - lo <= band) FErr.disagree

@[noinline] def requireFresh (signedSlot obsTime slotNow tsNow : UInt64) : SolanaM Unit := do
  SolanaM.require (signedSlot <= slotNow && slotNow - signedSlot <= EVIDENCE_MAX_AGE_SLOTS) FErr.stale
  SolanaM.require ((tsNow >>> 63) == 0 && (obsTime >>> 63) == 0) FErr.stale
  if obsTime > tsNow then
    SolanaM.require (obsTime - tsNow <= MAX_CLOCK_SKEW_SECONDS) FErr.stale
  else
    SolanaM.require (tsNow - obsTime <= MAX_OBSERVATION_AGE_SECONDS) FErr.stale

/-! ### Observe (op 0) -/
/-- First seed of the record PDA of `venue` (a u16 read from the message): "ev" and the venue id, little endian.
    Distinct for distinct venue ids and never the market-feed tag (`FeedProofs.recordTag_injective`,
    `FeedProofs.recordTag_ne_feedTag`). -/
@[inline] def recordTag (venue : UInt64) : UInt32 := RECORD_TAG + venue.toUInt32 * 65536

/-- The 256-byte message of the Ed25519 precompile instruction immediately before the current one, after
    checking that the Instructions sysvar is the real one, that instruction is the Ed25519 program with no
    accounts and the canonical one-signature layout (all offsets inside itself), and its public key is
    PUBLISHER_0. The runtime has already verified that signature before any instruction ran. -/
@[noinline] def signedMessage (ixs : AccountView) : SolanaM Ptr := do
  -- Sysvar1nstructions1111111111111111111111111
  SolanaM.require (← keyIs (AccountView.keyPtr ixs) INSTRUCTIONS_SYSVAR_W0 INSTRUCTIONS_SYSVAR_W1
    INSTRUCTIONS_SYSVAR_W2 INSTRUCTIONS_SYSVAR_W3) FErr.badSysvar
  let len ← AccountView.dataLen ixs
  let d := AccountView.dataPtr ixs
  SolanaM.require (len >= 4) FErr.noSignature
  let count := (← loadU16 d 0).toUInt64
  let cur := (← loadU16 d (len - 2)).toUInt64
  SolanaM.require (cur >= 1 && cur < count && 2 + 2 * count + 2 <= len) FErr.noSignature
  let start := (← loadU16 d (2 * cur)).toUInt64   -- offset-table entry of instruction cur - 1
  SolanaM.require (start + ED_IX_LEN + 2 <= len) FErr.noSignature
  let ix := d + start
  SolanaM.require ((← loadU16 ix 0) == 0) FErr.noSignature
  -- Ed25519SigVerify111111111111111111111111111
  SolanaM.require (← keyIs (ix + 2) ED25519_PROGRAM_W0 ED25519_PROGRAM_W1 ED25519_PROGRAM_W2 ED25519_PROGRAM_W3)
    FErr.noSignature
  SolanaM.require ((← loadU16 ix 34).toUInt64 == ED_DATA_LEN) FErr.noSignature
  let e := ix + 36
  SolanaM.require ((← loadU64 e 0) == ED_HEADER_0 && (← loadU64 e 8) == ED_HEADER_1) FErr.noSignature
  SolanaM.require (← keyIs (e + 16) PUBLISHER_0_W0 PUBLISHER_0_W1 PUBLISHER_0_W2 PUBLISHER_0_W3) FErr.badPublisher
  return e + 112

/-- Domain separation: tag, this cluster's genesis hash, this program. -/
@[noinline] def requireDomain (m program : Ptr) : SolanaM Unit := do
  SolanaM.require ((← loadU64 m 0) == DOMAIN_0 && (← loadU64 m 8) == DOMAIN_1) FErr.badDomain
  SolanaM.require (← keyIs (m + MsgOff.genesis) GENESIS_HASH_W0 GENESIS_HASH_W1 GENESIS_HASH_W2 GENESIS_HASH_W3) FErr.badDomain
  SolanaM.require (← pubkeyEq (m + MsgOff.program) program) FErr.badDomain

@[noinline] def requireMessageFields (m : Ptr) : SolanaM Unit := do
  SolanaM.require ((← loadU8 m MsgOff.signer) == 0 && (← loadU64 m MsgOff.reserved) == 0 &&
    (← loadU64 m (MsgOff.reserved + 8)) == 0 &&
    (← loadU64 m (MsgOff.reserved + 16)) == 0) FErr.badReserved
  let mint := m + MsgOff.mint
  SolanaM.require ((← loadU8 m MsgOff.quoteDecimals) == QUOTE_DECIMALS &&
    !(← keyIs mint 0 0 0 0) &&
    !(← keyIs mint FEED_QUOTE_MINT_W0 FEED_QUOTE_MINT_W1 FEED_QUOTE_MINT_W2 FEED_QUOTE_MINT_W3)) FErr.badPair
  let venue ← loadU16 m MsgOff.venue
  let peer ← loadU16 m MsgOff.peerVenue
  SolanaM.require (venueRegistered venue && venueRegistered peer && venue != peer &&
    !(← keyIs (m + MsgOff.pool) 0 0 0 0) && !(← keyIs (m + MsgOff.peerPool) 0 0 0 0) &&
    !(← pubkeyEq (m + MsgOff.pool) (m + MsgOff.peerPool))) FErr.badVenue
  -- Flipping the sign bit maps signed i8 ordering to UInt8 ordering.
  let exp := (← loadU8 m MsgOff.lotExp) ^^^ 128
  SolanaM.require ((LOT_EXP_MIN ^^^ 128) <= exp && exp <= (LOT_EXP_MAX ^^^ 128)) FErr.badLot
  let price ← loadU64 m MsgOff.price
  SolanaM.require (MIN_PRICE <= price && price <= MAX_PRICE) FErr.badPrice
  SolanaM.require ((← loadU64 m MsgOff.conf) <= (← mulDiv64 price MAX_CONF_BPS BPS)) FErr.wideConfidence
  SolanaM.require ((← loadU64 m MsgOff.depth) <= MAX_DEPTH) FErr.badDepth

@[noinline] def recordData (rec : AccountView) (program : Ptr) : SolanaM Ptr := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr rec) program) FErr.badRecord
  SolanaM.require ((← AccountView.dataLen rec) == RECORD_SIZE) FErr.badRecord
  let d := AccountView.dataPtr rec
  SolanaM.require ((← loadU64 d 0) == RECORD_MAGIC) FErr.badRecord
  return d

@[noinline] def initRecord (r m : Ptr) (venue : UInt16) (bump : UInt8) : SolanaM Unit := do
  storeU64 r 0 RECORD_MAGIC
  pubkeyCopy (r + RecOff.mint) (m + MsgOff.mint)
  pubkeyCopy (r + RecOff.pool) (m + MsgOff.pool)
  storeU16 r RecOff.venue venue
  storeU8 r RecOff.baseDecimals (← loadU8 m MsgOff.baseDecimals)
  storeU8 r RecOff.quoteDecimals (← loadU8 m MsgOff.quoteDecimals)
  storeU8 r RecOff.bump bump

@[noinline] def isCurrentObservation (r m : Ptr) : SolanaM Bool := do
  return (← pubkeyEq (r + RecOff.peerPool) (m + MsgOff.peerPool)) &&
    (← loadU16 r RecOff.peerVenue) == (← loadU16 m MsgOff.peerVenue) &&
    (← loadU8 r RecOff.lotExp) == (← loadU8 m MsgOff.lotExp) &&
    (← loadU64 r RecOff.price) == (← loadU64 m MsgOff.price) &&
    (← loadU64 r RecOff.conf) == (← loadU64 m MsgOff.conf) &&
    (← loadU64 r RecOff.depth) == (← loadU64 m MsgOff.depth) &&
    (← loadU64 r RecOff.obsSlot) == (← loadU64 m MsgOff.obsSlot) &&
    (← loadU64 r RecOff.obsTime) == (← loadU64 m MsgOff.obsTime) &&
    (← loadU64 r RecOff.signedSlot) == (← loadU64 m MsgOff.signedSlot)

@[noinline] def requireRecordBinding (r m : Ptr) (venue : UInt16) : SolanaM Unit := do
  SolanaM.require ((← pubkeyEq (r + RecOff.mint) (m + MsgOff.mint)) &&
    (← pubkeyEq (r + RecOff.pool) (m + MsgOff.pool)) &&
    (← loadU16 r RecOff.venue) == venue) FErr.badRecord
  SolanaM.require ((← loadU8 r RecOff.baseDecimals) == (← loadU8 m MsgOff.baseDecimals)) FErr.badPair

@[noinline] def writeObservation (r m : Ptr) : SolanaM Unit := do
  pubkeyCopy (r + RecOff.peerPool) (m + MsgOff.peerPool)
  storeU16 r RecOff.peerVenue (← loadU16 m MsgOff.peerVenue)
  storeU8 r RecOff.lotExp (← loadU8 m MsgOff.lotExp)
  storeU64 r RecOff.price (← loadU64 m MsgOff.price)
  storeU64 r RecOff.conf (← loadU64 m MsgOff.conf)
  storeU64 r RecOff.depth (← loadU64 m MsgOff.depth)
  storeU64 r RecOff.obsSlot (← loadU64 m MsgOff.obsSlot)
  storeU64 r RecOff.obsTime (← loadU64 m MsgOff.obsTime)
  storeU64 r RecOff.signedSlot (← loadU64 m MsgOff.signedSlot)
  storeU8 r RecOff.signerMask 1

@[noinline] def handleObserve (payer record ixs sysProg : AccountView) (program : Ptr) : SolanaM Unit := do
  let m ← signedMessage ixs
  requireDomain m program
  requireMessageFields m
  let clock ← stackAlloc 40
  let rc ← sysGetClock clock
  SolanaM.require (rc == 0) rc
  requireFresh (← loadU64 m MsgOff.signedSlot) (← loadU64 m MsgOff.obsTime) (← loadU64 clock 0) (← loadU64 clock 32)
  let tag := recordTag ((← loadU32 m MsgOff.venue).toUInt64 &&& 65535)
  let venue ← loadU16 m MsgOff.venue
  let mint := m + MsgOff.mint
  let pool := m + MsgOff.pool
  let bump ← requirePda record program tag mint pool 32
  let r := AccountView.dataPtr record
  if (← AccountView.dataLen record) == 0 then
    createPda payer record sysProg program RECORD_SIZE tag mint pool 32 bump
    initRecord r m venue bump
  else
    let r ← recordData record program
    requireRecordBinding r m venue
    if (← isCurrentObservation r m) then return ()
    SolanaM.require ((← loadU64 m MsgOff.obsTime) > (← loadU64 r RecOff.obsTime) &&
      (← loadU64 m MsgOff.obsSlot) >= (← loadU64 r RecOff.obsSlot) &&
      (← loadU64 m MsgOff.signedSlot) >= (← loadU64 r RecOff.signedSlot)) FErr.replayed
  writeObservation r m

/-! ### Aggregate (op 1) -/

@[noinline] def requireSameRound (a b : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (a + RecOff.mint) (b + RecOff.mint)) FErr.badRecord
  let venueA ← loadU16 a RecOff.venue
  let venueB ← loadU16 b RecOff.venue
  SolanaM.require (venueA != venueB) FErr.sameVenue
  SolanaM.require (!(← pubkeyEq (a + RecOff.pool) (b + RecOff.pool))) FErr.samePool
  SolanaM.require ((← loadU8 a RecOff.baseDecimals) == (← loadU8 b RecOff.baseDecimals) &&
    (← loadU8 a RecOff.quoteDecimals) == (← loadU8 b RecOff.quoteDecimals)) FErr.badPair
  SolanaM.require ((← loadU64 a RecOff.obsSlot) == (← loadU64 b RecOff.obsSlot) &&
    (← loadU64 a RecOff.obsTime) == (← loadU64 b RecOff.obsTime) &&
    (← loadU8 a RecOff.lotExp) == (← loadU8 b RecOff.lotExp) &&
    (← pubkeyEq (a + RecOff.peerPool) (b + RecOff.pool)) &&
    (← loadU16 a RecOff.peerVenue) == venueB &&
    (← pubkeyEq (b + RecOff.peerPool) (a + RecOff.pool)) &&
    (← loadU16 b RecOff.peerVenue) == venueA) FErr.notSameRound

@[noinline] def initFeed (f mint program : Ptr) (lotExp bump : UInt8) : SolanaM Unit := do
  storeU64 f 0 Percolator.OracleAdapter.DISC_PYTH_V2
  pubkeyCopy (f + PythExtra.writeAuthority) program
  storeU8 f Percolator.OracleAdapter.PythOff.verLevel 1
  pubkeyCopy (f + Percolator.OracleAdapter.PythOff.feedId) mint
  storeU32 f Percolator.OracleAdapter.PythOff.expo EXPO_E6
  storeU8 f FeedSrc.lotExp lotExp
  storeU8 f FeedSrc.bump bump

@[noinline] def requireFeed (feed : AccountView) (program : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr feed) program) FErr.badRecord
  SolanaM.require ((← AccountView.dataLen feed) == FEED_SIZE) FErr.badRecord
  SolanaM.require ((← loadU64 (AccountView.dataPtr feed) 0) == Percolator.OracleAdapter.DISC_PYTH_V2) FErr.badRecord

@[inline] def meanOf (pa pb : UInt64) : UInt64 := min pa pb + (max pa pb - min pa pb) / 2

/-- The conservative upper half of the spread covers both prices. Each stored confidence is
    bounded by its price, so this sum fits u64 by the price ceiling. -/
@[inline] def widenedConf (pa pb ca cb : UInt64) : UInt64 :=
  max ca cb + ((max pa pb - min pa pb) - (max pa pb - min pa pb) / 2)

@[noinline] def isCurrentAggregate (f keyA keyB : Ptr) (publishTime : UInt64) : SolanaM Bool := do
  let a := f + FeedSrc.recordA
  let b := f + FeedSrc.recordB
  return (← loadU64 f Percolator.OracleAdapter.PythOff.publishTime) == publishTime &&
    (((← pubkeyEq a keyA) && (← pubkeyEq b keyB)) || ((← pubkeyEq a keyB) && (← pubkeyEq b keyA)))

@[noinline] def writeFeedPrices (f : Ptr) (price conf publishTime slotNow : UInt64) : SolanaM Unit := do
  let prev ← loadU64 f Percolator.OracleAdapter.PythOff.publishTime
  storeU64 f PythExtra.prevPublishTime prev
  storeU64 f Percolator.OracleAdapter.PythOff.price price
  storeU64 f Percolator.OracleAdapter.PythOff.conf conf
  storeU64 f PythExtra.emaPrice price
  storeU64 f PythExtra.emaConf conf
  storeU64 f Percolator.OracleAdapter.PythOff.publishTime publishTime
  storeU64 f Percolator.OracleAdapter.PythOff.postedSlot slotNow

@[noinline] def writeFeedSource (f : Ptr) (recA recB : AccountView) : SolanaM Unit := do
  let a := AccountView.dataPtr recA
  let b := AccountView.dataPtr recB
  pubkeyCopy (f + FeedSrc.recordA) (AccountView.keyPtr recA)
  pubkeyCopy (f + FeedSrc.recordB) (AccountView.keyPtr recB)
  storeU64 f FeedSrc.obsSlot (← loadU64 a RecOff.obsSlot)
  storeU64 f FeedSrc.signedSlot (min (← loadU64 a RecOff.signedSlot) (← loadU64 b RecOff.signedSlot))
  storeU64 f FeedSrc.depthA (← loadU64 a RecOff.depth)
  storeU64 f FeedSrc.depthB (← loadU64 b RecOff.depth)
  storeU16 f FeedSrc.venueA (← loadU16 a RecOff.venue)
  storeU16 f FeedSrc.venueB (← loadU16 b RecOff.venue)

@[noinline] def handleAggregate (payer feed recA recB sysProg : AccountView) (program : Ptr) : SolanaM Unit := do
  let a ← recordData recA program
  let b ← recordData recB program
  requireSameRound a b
  let clock ← stackAlloc 40
  let rc ← sysGetClock clock
  SolanaM.require (rc == 0) rc
  let slotNow ← loadU64 clock 0
  let tsNow ← loadU64 clock 32
  let publishTime ← loadU64 a RecOff.obsTime
  requireFresh (← loadU64 a RecOff.signedSlot) publishTime slotNow tsNow
  requireFresh (← loadU64 b RecOff.signedSlot) publishTime slotNow tsNow
  let pa ← loadU64 a RecOff.price
  let pb ← loadU64 b RecOff.price
  requireAgreement pa pb
  let mint := a + RecOff.mint
  let lotExp := a + RecOff.lotExp
  let bump ← requirePda feed program FEED_TAG mint lotExp 1
  let hasData := (← AccountView.dataLen feed) != 0
  if hasData then requireFeed feed program
  let price := meanOf pa pb
  let conf := widenedConf pa pb (← loadU64 a RecOff.conf) (← loadU64 b RecOff.conf)
  SolanaM.require (conf <= (← mulDiv64 price MAX_CONF_BPS BPS)) FErr.wideConfidence
  let f := AccountView.dataPtr feed
  let keyA := AccountView.keyPtr recA
  let keyB := AccountView.keyPtr recB
  if hasData then
    if (← isCurrentAggregate f keyA keyB publishTime) then return ()
    SolanaM.require (publishTime > (← loadU64 f Percolator.OracleAdapter.PythOff.publishTime) &&
      (← loadU64 a RecOff.obsSlot) >= (← loadU64 f FeedSrc.obsSlot)) FErr.replayed
  else
    createPda payer feed sysProg program FEED_SIZE FEED_TAG mint lotExp 1 bump
    initFeed f mint program (← loadU8 lotExp 0) bump
  writeFeedPrices f price conf publishTime slotNow
  writeFeedSource f recA recB

/-! ### Entry -/

/-- Payer writable signer, record or feed writable, System program, no duplicate account. -/
@[noinline] def requireShape (payer target sysProg : AccountView) : SolanaM Unit := do
  SolanaM.require ((← AccountView.isSigner payer) && (← AccountView.isWritable payer) &&
    (← AccountView.isWritable target)) FErr.badAccounts
  SolanaM.require (← keyIs (AccountView.keyPtr sysProg) 0 0 0 0) FErr.badAccounts

@[noinline] def runObserve (a0 program : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup a0 FErr.badAccounts
  let a1 ← AccountView.nextCursor a0
  AccountView.requireNonDup a1 FErr.badAccounts
  let a2 ← AccountView.nextCursor a1
  AccountView.requireNonDup a2 FErr.badAccounts
  let a3 ← AccountView.nextCursor a2
  AccountView.requireNonDup a3 FErr.badAccounts
  requireShape a0 a1 a3
  handleObserve a0 a1 a2 a3 program

@[noinline] def runAggregate (a0 program : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup a0 FErr.badAccounts
  let a1 ← AccountView.nextCursor a0
  AccountView.requireNonDup a1 FErr.badAccounts
  let a2 ← AccountView.nextCursor a1
  AccountView.requireNonDup a2 FErr.badAccounts
  let a3 ← AccountView.nextCursor a2
  AccountView.requireNonDup a3 FErr.badAccounts
  let a4 ← AccountView.nextCursor a3
  AccountView.requireNonDup a4 FErr.badAccounts
  requireShape a0 a1 a4
  handleAggregate a0 a1 a2 a3 a4 program

def process (input : Ptr) : SolanaM Unit := do
  let (count, a0, ix, program) ← Input.parseIxOnly input
  SolanaM.require (ix.len == 1) FErr.badInstruction
  let op ← loadU8 ix.ptr 0
  if op == 0 && count == 4 then runObserve a0 program
  else if op == 1 && count == 5 then runAggregate a0 program
  else SolanaM.fail FErr.badInstruction

/-- Run FEED with the LeanSVM entrypoint ABI. -/
def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (process input) s

end PerpUpG0001.Feed
