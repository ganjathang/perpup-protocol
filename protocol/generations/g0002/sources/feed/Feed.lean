/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Generation 2 FEED.
  - Domain "PERPUP_FEED_OBS3", 256-byte observation carrying flags (bit 0: two-hop WSOL) and 24-byte pairDigest.
  - Single market feed PDA ["mfed", mint] per mint; lotExp changes require Launch mintState.activeMarket == 0.
  - On-chain two-hop WSOL-to-USDC conversion verified against canonical ["mfed", WSOL_MINT] with outward confidence.
  - Time-scaled circuit breaker: Aggregate (op 1) reverts with 1021 on unconfirmed breach; ArmCircuitBreaker (op 2)
    records the pending breach without altering the published price.
  - Exact integer ceiling rent calculation supporting positive finite normal IEEE-754 binary64 thresholds.
-/
import LeanSVM
import Percolator.OracleAdapter
import PerpUpG0002.FeedConfig

open LeanSVM LeanSVM.Math LeanSVM.CPI PerpUpG0002.FeedConfig

namespace PerpUpG0002.Feed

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
  abbrev badLot         : UInt64 := 1019
  abbrev badReserved    : UInt64 := 1020
  abbrev circuitBreaker : UInt64 := 1021
  abbrev lotExpLocked   : UInt64 := 1022
  abbrev badRefFeed     : UInt64 := 1023
end FErr

abbrev DOMAIN_0 : UInt64 := 0x465f505550524550
abbrev DOMAIN_1 : UInt64 := 0x3353424f5f444545 -- "PERPUP_FEED_OBS3"
abbrev MSG_LEN : UInt64 := 256
abbrev OBS_FLAG_TWO_HOP_WSOL : UInt8 := 1
abbrev SCALE_E6 : UInt64 := 1_000_000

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
  abbrev flags         : UInt64 := 183
  abbrev price         : UInt64 := 184
  abbrev conf          : UInt64 := 192
  abbrev depth         : UInt64 := 200
  abbrev obsSlot       : UInt64 := 208
  abbrev obsTime       : UInt64 := 216
  abbrev signedSlot    : UInt64 := 224
  abbrev pairDigest    : UInt64 := 232
end MsgOff

abbrev RECORD_MAGIC : UInt64 := 0x3430444956455550 -- "PUEVID04"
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
  abbrev flags         : UInt64 := 161
  abbrev pairDigest    : UInt64 := 168
end RecOff

abbrev FEED_TAG : UInt32 := 0x6465666d -- "mfed"
abbrev FEED_SIZE : UInt64 := 288
abbrev MINT_STATE_TAG : UInt32 := 0x73746e6d -- "mnts"
abbrev MINT_STATE_MAGIC : UInt64 := 0x3130544e494d5550 -- "PUMINT01"
abbrev MINT_STATE_SIZE : UInt64 := 72
abbrev MINT_STATE_MINT_OFF : UInt64 := 16
abbrev MINT_STATE_ACTIVE_OFF : UInt64 := 48

namespace FeedSrc
  abbrev recordA             : UInt64 := 136
  abbrev recordB             : UInt64 := 168
  abbrev obsSlot             : UInt64 := 200
  abbrev signedSlot          : UInt64 := 208
  abbrev depthA              : UInt64 := 216
  abbrev depthB              : UInt64 := 224
  abbrev lotExp              : UInt64 := 232
  abbrev bump                : UInt64 := 233
  abbrev venueA              : UInt64 := 234
  abbrev venueB              : UInt64 := 236
  abbrev flags               : UInt64 := 238
  abbrev breakerState        : UInt64 := 239
  abbrev refObsSlot          : UInt64 := 240
  abbrev pendingBreakerPrice : UInt64 := 248
  abbrev pendingBreakerTime  : UInt64 := 256
  abbrev lastPairDigest      : UInt64 := 264
end FeedSrc

abbrev EXPO_E6 : UInt32 := 0xFFFFFFFA -- -6
namespace PythExtra
  abbrev writeAuthority : UInt64 := 8
  abbrev prevPublishTime : UInt64 := 101
  abbrev emaPrice : UInt64 := 109
  abbrev emaConf : UInt64 := 117
end PythExtra

abbrev ED_HEADER_0 : UInt64 := 0x0010ffff00300001
abbrev ED_HEADER_1 : UInt64 := 0xffff01000070ffff
abbrev ED_DATA_LEN : UInt64 := 368
abbrev ED_IX_LEN : UInt64 := 404

/-! ### Pure math helpers (proved in FeedProofs.lean) -/

@[inline] def satSub (a b : UInt64) : UInt64 := if a > b then a - b else 0

@[inline] def meanOf (pa pb : UInt64) : UInt64 := min pa pb + (max pa pb - min pa pb) / 2

@[inline] def widenedConf (pa pb ca cb : UInt64) : UInt64 :=
  max ca cb + ((max pa pb - min pa pb) - (max pa pb - min pa pb) / 2)

/-- Pure time-scaled circuit breaker allowance in bps, capped at `CIRCUIT_MAX_WINDOW_MOVE_BPS`. -/
@[inline] def circuitAllowedBps (dt : UInt64) : UInt64 :=
  let clamped := min dt 1000
  min CIRCUIT_MAX_WINDOW_MOVE_BPS (CIRCUIT_BASE_MOVE_BPS + clamped * CIRCUIT_MOVE_BPS_PER_SEC)

/-- Pure integer ceiling for IEEE-754 binary64 rent exemption thresholds.
    Returns `none` on non-normal/negative/unsupported exponents or overflow. -/
@[inline] def rentCeilPure (rate bytes bits : UInt64) : Option UInt64 :=
  let sign := bits >>> 63
  let expBits := (bits >>> 52) &&& 0x7ff
  let frac := bits &&& 0xfffffffffffff
  if sign != 0 || expBits < 1012 || expBits > 1086 then none
  else
    let base := rate * bytes
    if rate != 0 && base / rate != bytes then none
    else if base == 0 then some 0
    else
      let mant := ((1 : UInt64) <<< 52) ||| frac
      if expBits < 1075 then
        let rshift := 1075 - expBits
        let denom := (1 : UInt64) <<< rshift
        let prod := base.toNat * mant.toNat
        let q := (prod + denom.toNat - 1) / denom.toNat
        if q < 2^64 then some q.toUInt64 else none
      else
        let lshift := expBits - 1075
        let factor := mant <<< lshift
        let prod := base.toNat * factor.toNat
        if prod < 2^64 then some prod.toUInt64 else none

/-- Runtime integer ceiling for rent exemption without floating-point operations (sBPF v3). -/
@[noinline] def rentExemptCeil (space : UInt64) : SolanaM UInt64 := do
  let rent ← stackAlloc 24
  let rc ← sysGetRent rent
  SolanaM.require (rc == 0) rc
  let rate ← loadU64 rent 0
  let bits ← loadU64 rent 8
  let sign := bits >>> 63
  let expBits := (bits >>> 52) &&& 0x7ff
  let frac := bits &&& 0xfffffffffffff
  SolanaM.require (sign == 0 && expBits >= 1012 && expBits <= 1086) FErr.badAccounts
  let bytes ← checkedAdd64 space 128
  let base ← checkedMul64 rate bytes
  if base == 0 then return 0
  let mant := ((1 : UInt64) <<< 52) ||| frac
  if expBits < 1075 then
    let rshift := 1075 - expBits
    let denom := (1 : UInt64) <<< rshift
    mulDiv64Ceil base mant denom
  else
    let lshift := expBits - 1075
    let factor := mant <<< lshift
    checkedMul64 base factor

/-- Outward-rounded two-hop WSOL-to-USDC conversion on the common E6 scale.
    Reads `(pT, cT, dWsol)` from `recPtr` and `(r, dR)` from `refPtr`. -/
@[noinline] def twoHopConvert (recPtr refPtr out : Ptr) : SolanaM Unit := do
  let pT ← loadU64 recPtr RecOff.price
  let cT ← loadU64 recPtr RecOff.conf
  let dWsol ← loadU64 recPtr RecOff.depth
  let r ← loadU64 refPtr 0
  let dR ← loadU64 refPtr 8
  let pUsdc ← mulDiv64 pT r SCALE_E6
  let pHi ← checkedAdd64 pT cT
  let rHi ← checkedAdd64 r dR
  let hiProd ← mulDiv64Ceil pHi rHi SCALE_E6
  let loProd ← mulDiv64 (satSub pT cT) (satSub r dR) SCALE_E6
  let cUpper ← checkedSub64 hiProd pUsdc
  let cLower ← checkedSub64 pUsdc loProd
  let cUsdc := max cUpper cLower
  let depthUsdc ← mulDiv64 dWsol (satSub r dR) SCALE_E6
  storeU64 out 0 pUsdc
  storeU64 out 8 cUsdc
  storeU64 out 16 depthUsdc

/-! ### Small checks -/

@[noinline] def keyIs (p : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Bool := do
  let a ← loadU64 p 0
  let b ← loadU64 p 8
  let c ← loadU64 p 16
  let d ← loadU64 p 24
  return a == w0 && b == w1 && c == w2 && d == w3

@[noinline] def digestNonZero (p : Ptr) : SolanaM Bool := do
  let a ← loadU64 p 0
  let b ← loadU64 p 8
  let c ← loadU64 p 16
  return (a ||| b ||| c) != 0

@[noinline] def digestEq (a b : Ptr) : SolanaM Bool := do
  let a0 ← loadU64 a 0
  let b0 ← loadU64 b 0
  let a1 ← loadU64 a 8
  let b1 ← loadU64 b 8
  let a2 ← loadU64 a 16
  let b2 ← loadU64 b 16
  return a0 == b0 && a1 == b1 && a2 == b2

@[noinline] def digestCopy (dst src : Ptr) : SolanaM Unit := do
  storeU64 dst 0 (← loadU64 src 0)
  storeU64 dst 8 (← loadU64 src 8)
  storeU64 dst 16 (← loadU64 src 16)

@[noinline] def requireRecordPda (target : AccountView) (program : Ptr) (tag : UInt32)
    (mint pool : Ptr) : SolanaM UInt8 := do
  let buf ← stackAlloc 96
  storeU32 buf 0 tag
  storeU64 buf 8 buf
  storeU64 buf 16 4
  storeU64 buf 24 mint
  storeU64 buf 32 32
  storeU64 buf 40 pool
  storeU64 buf 48 32
  let rc ← sysTryFindProgramAddress (buf + 8) 3 program (buf + 56) (buf + 88)
  SolanaM.require (rc == 0) FErr.badRecord
  SolanaM.require (← pubkeyEq (AccountView.keyPtr target) (buf + 56)) FErr.badRecord
  loadU8 buf 88

@[noinline] def requireTwoSeedPda (target : AccountView) (program : Ptr) (tag : UInt32)
    (mint : Ptr) (err : UInt64) : SolanaM UInt8 := do
  let buf ← stackAlloc 80
  storeU32 buf 0 tag
  storeU64 buf 8 buf
  storeU64 buf 16 4
  storeU64 buf 24 mint
  storeU64 buf 32 32
  let rc ← sysTryFindProgramAddress (buf + 8) 2 program (buf + 40) (buf + 72)
  SolanaM.require (rc == 0) err
  SolanaM.require (← pubkeyEq (AccountView.keyPtr target) (buf + 40)) err
  loadU8 buf 72

@[inline] def recordTag (venue : UInt64) : UInt32 := RECORD_TAG + venue.toUInt32 * 65536

@[noinline] def allocateAndAssign3 (target sysProg : AccountView)
    (program m : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 240
  let metas := buf + 40
  let info := buf + 56
  let data := buf + 112
  let tagPtr := buf + 232
  let bumpPtr := buf + 236
  let tag := recordTag ((← loadU32 m MsgOff.venue).toUInt64 &&& 65535)
  let mint := m + MsgOff.mint
  let pool := m + MsgOff.pool
  storeU32 tagPtr 0 tag
  storeU8 bumpPtr 0 bump
  let signers ← writePdaSignerSeeds4 (buf + 152) tagPtr 4 mint 32 pool 32 bumpPtr 1
  writeMeta metas target 1 1
  writeAccountInfo info target
  storeU32 data 0 8
  storeU64 data 4 RECORD_SIZE
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 12
  let rc ← sysInvokeSignedC buf info 1 signers 1
  SolanaM.require (rc == 0) rc
  writeAccountInfo info target
  storeU32 data 0 1
  pubkeyCopy (data + 4) program
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 36
  let rc ← sysInvokeSignedC buf info 1 signers 1
  SolanaM.require (rc == 0) rc

@[noinline] def allocateAndAssign2 (target sysProg : AccountView)
    (program mint : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 232
  let metas := buf + 40
  let info := buf + 56
  let data := buf + 112
  let tagPtr := buf + 216
  let bumpPtr := buf + 220
  storeU32 tagPtr 0 FEED_TAG
  storeU8 bumpPtr 0 bump
  let signers ← writePdaSignerSeeds3 (buf + 152) tagPtr 4 mint 32 bumpPtr 1
  writeMeta metas target 1 1
  writeAccountInfo info target
  storeU32 data 0 8
  storeU64 data 4 FEED_SIZE
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 12
  let rc ← sysInvokeSignedC buf info 1 signers 1
  SolanaM.require (rc == 0) rc
  writeAccountInfo info target
  storeU32 data 0 1
  pubkeyCopy (data + 4) program
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 36
  let rc ← sysInvokeSignedC buf info 1 signers 1
  SolanaM.require (rc == 0) rc

@[noinline] def ensureRentAndBlank (payer target sysProg : AccountView) (space : UInt64) : SolanaM Unit := do
  SolanaM.require ((← AccountView.dataLen target) == 0 &&
    (← keyIs (AccountView.ownerPtr target) 0 0 0 0)) FErr.badRecord
  SolanaM.require (← AccountView.isWritable target) FErr.badAccounts
  let need ← rentExemptCeil space
  let held ← AccountView.lamports target
  if held < need then systemTransfer sysProg payer target (need - held)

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

@[noinline] def signedMessage (ixs : AccountView) : SolanaM Ptr := do
  SolanaM.require (← keyIs (AccountView.keyPtr ixs) INSTRUCTIONS_SYSVAR_W0 INSTRUCTIONS_SYSVAR_W1
    INSTRUCTIONS_SYSVAR_W2 INSTRUCTIONS_SYSVAR_W3) FErr.badSysvar
  let len ← AccountView.dataLen ixs
  let d := AccountView.dataPtr ixs
  SolanaM.require (len >= 4) FErr.noSignature
  let count := (← loadU16 d 0).toUInt64
  let cur := (← loadU16 d (len - 2)).toUInt64
  SolanaM.require (cur >= 1 && cur < count && 2 + 2 * count + 2 <= len) FErr.noSignature
  let start := (← loadU16 d (2 * cur)).toUInt64
  SolanaM.require (start + ED_IX_LEN + 2 <= len) FErr.noSignature
  let ix := d + start
  SolanaM.require ((← loadU16 ix 0) == 0) FErr.noSignature
  SolanaM.require (← keyIs (ix + 2) ED25519_PROGRAM_W0 ED25519_PROGRAM_W1 ED25519_PROGRAM_W2 ED25519_PROGRAM_W3)
    FErr.noSignature
  SolanaM.require ((← loadU16 ix 34).toUInt64 == ED_DATA_LEN) FErr.noSignature
  let e := ix + 36
  SolanaM.require ((← loadU64 e 0) == ED_HEADER_0 && (← loadU64 e 8) == ED_HEADER_1) FErr.noSignature
  SolanaM.require (← keyIs (e + 16) PUBLISHER_0_W0 PUBLISHER_0_W1 PUBLISHER_0_W2 PUBLISHER_0_W3) FErr.badPublisher
  return e + 112

@[noinline] def requireDomain (m program : Ptr) : SolanaM Unit := do
  SolanaM.require ((← loadU64 m 0) == DOMAIN_0 && (← loadU64 m 8) == DOMAIN_1) FErr.badDomain
  SolanaM.require (← keyIs (m + MsgOff.genesis) GENESIS_HASH_W0 GENESIS_HASH_W1 GENESIS_HASH_W2 GENESIS_HASH_W3) FErr.badDomain
  SolanaM.require (← pubkeyEq (m + MsgOff.program) program) FErr.badDomain

@[noinline] def requireMessageFields (m : Ptr) : SolanaM Unit := do
  let flags ← loadU8 m MsgOff.flags
  SolanaM.require (flags <= OBS_FLAG_TWO_HOP_WSOL) FErr.badReserved
  SolanaM.require (← digestNonZero (m + MsgOff.pairDigest)) FErr.badReserved
  let mint := m + MsgOff.mint
  SolanaM.require ((← loadU8 m MsgOff.quoteDecimals) == QUOTE_DECIMALS &&
    !(← keyIs mint 0 0 0 0) &&
    !(← keyIs mint FEED_QUOTE_MINT_W0 FEED_QUOTE_MINT_W1 FEED_QUOTE_MINT_W2 FEED_QUOTE_MINT_W3)) FErr.badPair
  if flags == OBS_FLAG_TWO_HOP_WSOL then
    SolanaM.require (!(← keyIs mint WSOL_MINT_W0 WSOL_MINT_W1 WSOL_MINT_W2 WSOL_MINT_W3)) FErr.badRefFeed
  let venue ← loadU16 m MsgOff.venue
  let peer ← loadU16 m MsgOff.peerVenue
  SolanaM.require (venueRegistered venue && venueRegistered peer && venue != peer &&
    !(← keyIs (m + MsgOff.pool) 0 0 0 0) && !(← keyIs (m + MsgOff.peerPool) 0 0 0 0) &&
    !(← pubkeyEq (m + MsgOff.pool) (m + MsgOff.peerPool))) FErr.badVenue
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
  if !(← pubkeyEq (r + RecOff.peerPool) (m + MsgOff.peerPool)) then return false
  if !(← digestEq (r + RecOff.pairDigest) (m + MsgOff.pairDigest)) then return false
  let pv0 ← loadU16 r RecOff.peerVenue
  let pv1 ← loadU16 m MsgOff.peerVenue
  let le0 ← loadU8 r RecOff.lotExp
  let le1 ← loadU8 m MsgOff.lotExp
  let fl0 ← loadU8 r RecOff.flags
  let fl1 ← loadU8 m MsgOff.flags
  if pv0 != pv1 || le0 != le1 || fl0 != fl1 then return false
  let p0 ← loadU64 r RecOff.price
  let p1 ← loadU64 m MsgOff.price
  let c0 ← loadU64 r RecOff.conf
  let c1 ← loadU64 m MsgOff.conf
  let d0 ← loadU64 r RecOff.depth
  let d1 ← loadU64 m MsgOff.depth
  if p0 != p1 || c0 != c1 || d0 != d1 then return false
  let s0 ← loadU64 r RecOff.obsSlot
  let s1 ← loadU64 m MsgOff.obsSlot
  let t0 ← loadU64 r RecOff.obsTime
  let t1 ← loadU64 m MsgOff.obsTime
  let g0 ← loadU64 r RecOff.signedSlot
  let g1 ← loadU64 m MsgOff.signedSlot
  return s0 == s1 && t0 == t1 && g0 == g1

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
  storeU8 r RecOff.flags (← loadU8 m MsgOff.flags)
  digestCopy (r + RecOff.pairDigest) (m + MsgOff.pairDigest)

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
  let bump ← requireRecordPda record program tag mint pool
  if (← AccountView.dataLen record) == 0 then
    ensureRentAndBlank payer record sysProg RECORD_SIZE
    allocateAndAssign3 record sysProg program m bump
    let r := AccountView.dataPtr record
    initRecord r m venue bump
    writeObservation r m
  else
    let r ← recordData record program
    requireRecordBinding r m venue
    if (← isCurrentObservation r m) then pure ()
    else
      SolanaM.require ((← loadU64 m MsgOff.obsTime) > (← loadU64 r RecOff.obsTime) &&
        (← loadU64 m MsgOff.obsSlot) >= (← loadU64 r RecOff.obsSlot) &&
        (← loadU64 m MsgOff.signedSlot) >= (← loadU64 r RecOff.signedSlot)) FErr.replayed
      writeObservation r m

/-! ### Aggregate (op 1) and ArmCircuitBreaker (op 2) -/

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
    (← loadU8 a RecOff.flags) == (← loadU8 b RecOff.flags) &&
    (← pubkeyEq (a + RecOff.peerPool) (b + RecOff.pool)) &&
    (← loadU16 a RecOff.peerVenue) == venueB &&
    (← pubkeyEq (b + RecOff.peerPool) (a + RecOff.pool)) &&
    (← loadU16 b RecOff.peerVenue) == venueA &&
    (← digestNonZero (a + RecOff.pairDigest)) &&
    (← digestEq (a + RecOff.pairDigest) (b + RecOff.pairDigest))) FErr.notSameRound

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

@[noinline] def checkMintStateUnlocked (mintState : AccountView) (mint : Ptr) : SolanaM Unit := do
  let launchKey ← stackAlloc 32
  storeU64 launchKey 0 LAUNCH_PROGRAM_W0
  storeU64 launchKey 8 LAUNCH_PROGRAM_W1
  storeU64 launchKey 16 LAUNCH_PROGRAM_W2
  storeU64 launchKey 24 LAUNCH_PROGRAM_W3
  let _ ← requireTwoSeedPda mintState launchKey MINT_STATE_TAG mint FErr.lotExpLocked
  let len ← AccountView.dataLen mintState
  if len == 0 then
    SolanaM.require (← keyIs (AccountView.ownerPtr mintState) 0 0 0 0) FErr.lotExpLocked
  else
    SolanaM.require (len == MINT_STATE_SIZE &&
      (← pubkeyEq (AccountView.ownerPtr mintState) launchKey)) FErr.lotExpLocked
    let d := AccountView.dataPtr mintState
    SolanaM.require ((← loadU64 d 0) == MINT_STATE_MAGIC &&
      (← pubkeyEq (d + MINT_STATE_MINT_OFF) mint) &&
      (← loadU8 d MINT_STATE_ACTIVE_OFF) == 0) FErr.lotExpLocked

@[noinline] def readSolUsdcRef (refFeed : AccountView) (program recA clock out : Ptr) : SolanaM Unit := do
  let mint := recA + RecOff.mint
  let obsSlot ← loadU64 recA RecOff.obsSlot
  let slotNow ← loadU64 clock 0
  let tsNow ← loadU64 clock 32
  SolanaM.require (!(← keyIs mint WSOL_MINT_W0 WSOL_MINT_W1 WSOL_MINT_W2 WSOL_MINT_W3)) FErr.badRefFeed
  let wsolKey ← stackAlloc 32
  storeU64 wsolKey 0 WSOL_MINT_W0
  storeU64 wsolKey 8 WSOL_MINT_W1
  storeU64 wsolKey 16 WSOL_MINT_W2
  storeU64 wsolKey 24 WSOL_MINT_W3
  let _ ← requireTwoSeedPda refFeed program FEED_TAG wsolKey FErr.badRefFeed
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr refFeed) program) FErr.badRefFeed
  SolanaM.require ((← AccountView.dataLen refFeed) == FEED_SIZE) FErr.badRefFeed
  let rf := AccountView.dataPtr refFeed
  SolanaM.require ((← loadU64 rf 0) == Percolator.OracleAdapter.DISC_PYTH_V2) FErr.badRefFeed
  SolanaM.require ((← loadU8 rf FeedSrc.lotExp) == 0) FErr.badRefFeed
  requireFresh (← loadU64 rf FeedSrc.signedSlot) (← loadU64 rf Percolator.OracleAdapter.PythOff.publishTime) slotNow tsNow
  let refObsSlot ← loadU64 rf FeedSrc.obsSlot
  let diff := max refObsSlot obsSlot - min refObsSlot obsSlot
  SolanaM.require (diff <= MAX_REF_SLOT_DELTA) FErr.badRefFeed
  let rPrice ← loadU64 rf Percolator.OracleAdapter.PythOff.price
  let rConf ← loadU64 rf Percolator.OracleAdapter.PythOff.conf
  SolanaM.require (MIN_PRICE <= rPrice && rPrice <= MAX_PRICE) FErr.badRefFeed
  SolanaM.require (rConf <= (← mulDiv64 rPrice MAX_CONF_BPS BPS)) FErr.badRefFeed
  storeU64 out 0 rPrice
  storeU64 out 8 rConf
  storeU64 out 16 refObsSlot

@[noinline] def isCurrentAggregate (f keyA keyB digest : Ptr) (publishTime : UInt64) : SolanaM Bool := do
  let ft ← loadU64 f Percolator.OracleAdapter.PythOff.publishTime
  if ft != publishTime then return false
  if !(← digestEq (f + FeedSrc.lastPairDigest) digest) then return false
  let a := f + FeedSrc.recordA
  let b := f + FeedSrc.recordB
  if (← pubkeyEq a keyA) then
    return (← pubkeyEq b keyB)
  if (← pubkeyEq a keyB) then
    return (← pubkeyEq b keyA)
  return false

@[noinline] def writeFeedPrices (f : Ptr) (price conf publishTime slotNow : UInt64) : SolanaM Unit := do
  let prev ← loadU64 f Percolator.OracleAdapter.PythOff.publishTime
  storeU64 f PythExtra.prevPublishTime prev
  storeU64 f Percolator.OracleAdapter.PythOff.price price
  storeU64 f Percolator.OracleAdapter.PythOff.conf conf
  storeU64 f PythExtra.emaPrice price
  storeU64 f PythExtra.emaConf conf
  storeU64 f Percolator.OracleAdapter.PythOff.publishTime publishTime
  storeU64 f Percolator.OracleAdapter.PythOff.postedSlot slotNow

@[noinline] def writeFeedSource (f : Ptr) (recA recB : AccountView) (vals : Ptr) : SolanaM Unit := do
  let a := AccountView.dataPtr recA
  let b := AccountView.dataPtr recB
  let depthA ← loadU64 vals 16
  let depthB ← loadU64 vals 40
  let refObsSlot ← loadU64 vals 48
  let flags ← loadU8 a RecOff.flags
  let digest := a + RecOff.pairDigest
  pubkeyCopy (f + FeedSrc.recordA) (AccountView.keyPtr recA)
  pubkeyCopy (f + FeedSrc.recordB) (AccountView.keyPtr recB)
  storeU64 f FeedSrc.obsSlot (← loadU64 a RecOff.obsSlot)
  storeU64 f FeedSrc.signedSlot (min (← loadU64 a RecOff.signedSlot) (← loadU64 b RecOff.signedSlot))
  storeU64 f FeedSrc.depthA depthA
  storeU64 f FeedSrc.depthB depthB
  storeU16 f FeedSrc.venueA (← loadU16 a RecOff.venue)
  storeU16 f FeedSrc.venueB (← loadU16 b RecOff.venue)
  storeU8 f FeedSrc.flags flags
  storeU64 f FeedSrc.refObsSlot refObsSlot
  digestCopy (f + FeedSrc.lastPairDigest) digest

@[noinline] def clearBreaker (f : Ptr) : SolanaM Unit := do
  storeU8 f FeedSrc.breakerState 0
  storeU64 f FeedSrc.pendingBreakerPrice 0
  storeU64 f FeedSrc.pendingBreakerTime 0

@[noinline] def handleEvalAggregate (count : UInt64) (arr program : Ptr) (armOnly : Bool) : SolanaM Unit := do
  let payer : AccountView ← loadU64 arr 0
  let feed : AccountView ← loadU64 arr 8
  let recA : AccountView ← loadU64 arr 16
  let recB : AccountView ← loadU64 arr 24
  let sysProg : AccountView ← loadU64 arr 32
  let opt0 : AccountView ← loadU64 arr 40
  let opt1 : AccountView ← loadU64 arr 48
  let a ← recordData recA program
  let b ← recordData recB program
  requireSameRound a b
  let flags ← loadU8 a RecOff.flags
  let isTwoHop := flags == OBS_FLAG_TWO_HOP_WSOL
  let clock ← stackAlloc 40
  let scratch ← stackAlloc 96
  let vals := scratch + 24
  let rc ← sysGetClock clock
  SolanaM.require (rc == 0) rc
  let slotNow ← loadU64 clock 0
  let tsNow ← loadU64 clock 32
  let publishTime ← loadU64 a RecOff.obsTime
  let obsSlot ← loadU64 a RecOff.obsSlot
  requireFresh (← loadU64 a RecOff.signedSlot) publishTime slotNow tsNow
  requireFresh (← loadU64 b RecOff.signedSlot) publishTime slotNow tsNow
  let mint := a + RecOff.mint
  let newLotExp ← loadU8 a RecOff.lotExp
  let bump ← requireTwoSeedPda feed program FEED_TAG mint FErr.badRecord
  let hasData := (← AccountView.dataLen feed) != 0
  if hasData then requireFeed feed program
  let f := AccountView.dataPtr feed
  let lotChanged ←
    if hasData then
      let curLotExp ← loadU8 f FeedSrc.lotExp
      pure (newLotExp != curLotExp)
    else pure false
  let expectedCount : UInt64 := 5 + (if isTwoHop then 1 else 0) + (if lotChanged then 1 else 0)
  if isTwoHop then
    SolanaM.require (count >= 6) FErr.badRefFeed
  SolanaM.require (count == expectedCount) (if lotChanged then FErr.lotExpLocked else FErr.badInstruction)
  if lotChanged then
    let mintState := if isTwoHop then opt1 else opt0
    checkMintStateUnlocked mintState mint
  if isTwoHop then
    readSolUsdcRef opt0 program a clock scratch
    storeU64 vals 48 (← loadU64 scratch 16)
    twoHopConvert a scratch vals
    twoHopConvert b scratch (vals + 24)
    let pa1 ← loadU64 vals 0
    let ca1 ← loadU64 vals 8
    let da1 ← loadU64 vals 16
    let pb1 ← loadU64 vals 24
    let cb1 ← loadU64 vals 32
    let db1 ← loadU64 vals 40
    SolanaM.require (MIN_PRICE <= pa1 && pa1 <= MAX_PRICE && MIN_PRICE <= pb1 && pb1 <= MAX_PRICE) FErr.badPrice
    SolanaM.require (ca1 <= (← mulDiv64 pa1 MAX_CONF_BPS BPS) &&
      cb1 <= (← mulDiv64 pb1 MAX_CONF_BPS BPS)) FErr.wideConfidence
    SolanaM.require (da1 <= MAX_DEPTH && db1 <= MAX_DEPTH) FErr.badDepth
  else
    storeU64 vals 0 (← loadU64 a RecOff.price)
    storeU64 vals 8 (← loadU64 a RecOff.conf)
    storeU64 vals 16 (← loadU64 a RecOff.depth)
    storeU64 vals 24 (← loadU64 b RecOff.price)
    storeU64 vals 32 (← loadU64 b RecOff.conf)
    storeU64 vals 40 (← loadU64 b RecOff.depth)
    storeU64 vals 48 0
  let pa ← loadU64 vals 0
  let ca ← loadU64 vals 8
  let pb ← loadU64 vals 24
  let cb ← loadU64 vals 32
  requireAgreement pa pb
  let price := meanOf pa pb
  let conf := widenedConf pa pb ca cb
  SolanaM.require (conf <= (← mulDiv64 price MAX_CONF_BPS BPS)) FErr.wideConfidence
  let digest := a + RecOff.pairDigest
  let breakerMaxAge : UInt64 := CIRCUIT_COOLDOWN_SECONDS + CIRCUIT_CONFIRM_WINDOW_SECONDS
  if armOnly then
    SolanaM.require (hasData && !lotChanged) FErr.circuitBreaker
    let prevPrice ← loadU64 f Percolator.OracleAdapter.PythOff.price
    SolanaM.require (prevPrice > 0) FErr.circuitBreaker
    let prevTime ← loadU64 f Percolator.OracleAdapter.PythOff.publishTime
    SolanaM.require (publishTime > prevTime && obsSlot >= (← loadU64 f FeedSrc.obsSlot)) FErr.replayed
    let dt := publishTime - prevTime
    let maxDelta ← mulDiv64 prevPrice (circuitAllowedBps dt) BPS
    let delta := max price prevPrice - min price prevPrice
    SolanaM.require (delta > maxDelta) FErr.circuitBreaker
    let bState ← loadU8 f FeedSrc.breakerState
    if bState == 1 then
      let bTime ← loadU64 f FeedSrc.pendingBreakerTime
      let bPrice ← loadU64 f FeedSrc.pendingBreakerPrice
      if publishTime == bTime && price == bPrice then return ()
      SolanaM.require (publishTime > bTime && publishTime - bTime > breakerMaxAge) FErr.circuitBreaker
    storeU8 f FeedSrc.breakerState 1
    storeU64 f FeedSrc.pendingBreakerPrice price
    storeU64 f FeedSrc.pendingBreakerTime publishTime
    return ()
  let keyA := AccountView.keyPtr recA
  let keyB := AccountView.keyPtr recB
  if hasData then
    if (← isCurrentAggregate f keyA keyB digest publishTime) then return ()
    let prevTime ← loadU64 f Percolator.OracleAdapter.PythOff.publishTime
    SolanaM.require (publishTime > prevTime && obsSlot >= (← loadU64 f FeedSrc.obsSlot)) FErr.replayed
    let prevPrice ← loadU64 f Percolator.OracleAdapter.PythOff.price
    if prevPrice > 0 then
      let dt := publishTime - prevTime
      let maxDelta ← mulDiv64 prevPrice (circuitAllowedBps dt) BPS
      let delta := max price prevPrice - min price prevPrice
      if delta > maxDelta then
        SolanaM.require (!lotChanged) FErr.circuitBreaker
        let bState ← loadU8 f FeedSrc.breakerState
        let bTime ← loadU64 f FeedSrc.pendingBreakerTime
        let bPrice ← loadU64 f FeedSrc.pendingBreakerPrice
        SolanaM.require (bState == 1 && publishTime >= bTime &&
          publishTime - bTime >= CIRCUIT_COOLDOWN_SECONDS &&
          publishTime - bTime <= breakerMaxAge) FErr.circuitBreaker
        let lo := min price bPrice
        let hi := max price bPrice
        let band ← mulDiv64 lo PRICE_AGREEMENT_BPS BPS
        SolanaM.require (hi - lo <= band) FErr.circuitBreaker
    if lotChanged then storeU8 f FeedSrc.lotExp newLotExp
  else
    ensureRentAndBlank payer feed sysProg FEED_SIZE
    allocateAndAssign2 feed sysProg program mint bump
    initFeed f mint program newLotExp bump
  writeFeedPrices f price conf publishTime slotNow
  writeFeedSource f recA recB vals
  clearBreaker f

/-! ### Entry -/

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

@[noinline] def runAggregate (count : UInt64) (a0 program : Ptr) (armOnly : Bool) : SolanaM Unit := do
  SolanaM.require (count >= 5 && count <= 7) FErr.badInstruction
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
  let opt0 ← if count >= 6 then do
    let v ← AccountView.nextCursor a4
    AccountView.requireNonDup v FErr.badAccounts
    pure v
  else pure a4
  let opt1 ← if count == 7 then do
    let v ← AccountView.nextCursor opt0
    AccountView.requireNonDup v FErr.badAccounts
    pure v
  else pure opt0
  let arr ← stackAlloc 56
  storeU64 arr 0 a0
  storeU64 arr 8 a1
  storeU64 arr 16 a2
  storeU64 arr 24 a3
  storeU64 arr 32 a4
  storeU64 arr 40 opt0
  storeU64 arr 48 opt1
  handleEvalAggregate count arr program armOnly

def process (input : Ptr) : SolanaM Unit := do
  let (count, a0, ix, program) ← Input.parseIxOnly input
  SolanaM.require (ix.len == 1) FErr.badInstruction
  let op ← loadU8 ix.ptr 0
  if op == 0 && count == 4 then runObserve a0 program
  else if op == 1 then runAggregate count a0 program false
  else if op == 2 then runAggregate count a0 program true
  else SolanaM.fail FErr.badInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (process input) s

end PerpUpG0002.Feed
