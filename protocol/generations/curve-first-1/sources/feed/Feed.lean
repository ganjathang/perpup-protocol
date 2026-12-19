/-
  SPDX-License-Identifier: Apache-2.0
  PerpUp FEED, generation curve-first-1: the on-chain price evidence the curve-first Launch graduates on, and the
  market feed the unmodified upstream Oracle Adapter and OracleAmmMatcher read afterwards.
  The message format and the publisher's duties are defined by the code below and by the publisher service.

  TRUST. Nothing on Devnet can observe a Mainnet pool. Every price here is an Ed25519-signed statement of ONE
  PerpUp-operated publisher key (PUBLISHER, compiled from generation.json terms.feed.publishers), the single
  trusted service of this generation. What this program enforces is that a record holds exactly what that key signed for
  this cluster, this program, this mint, this quote token and this registered venue, that it is fresh and newer
  than what the record held, and that the market feed is derived from two such records of different venues in
  one instruction. It cannot check that the publisher read the pool honestly, that the pool is the one named,
  that the price is not inverted, or that two pools are economically independent: two records of different
  venues are two distinct pools on two distinct DEX programs, observed and signed by one trusted party. A
  compromised publisher key can write any price within these bounds.

  No admin, no upgrade path, no configuration instruction, no state other than the records and market feeds.

  Instructions (byte 0 of data; data length exactly 1):
    0 Observe   accounts: 0 payer (W,S), 1 record (W), 2 Instructions sysvar, 3 System program, 4 Rent sysvar.
                The instruction immediately before this one must be an Ed25519 precompile instruction with one
                signature over the 256-byte observation message (MsgOff below), public key PUBLISHER. Anyone may
                relay it. Creates the record PDA ["ev"+venue(u16), mint] on first use, then overwrites it only with
                an observation of the same pool with a strictly newer signed Mainnet time. Confidence above
                MAX_CONF_BPS of price is refused.
    1 Aggregate accounts: 0 payer (W,S), 1 market feed (W), 2 record A, 3 record B, 4 System program, 5 Rent.
                Two fresh records of the same mint, quote and decimals, different venues and different pools that
                agree within PRICE_AGREEMENT_BPS write the market feed PDA ["mfed", mint] in the Pyth
                PriceUpdateV2 layout: price = their mean, confidence = the larger confidence plus half their
                spread (refused above MAX_CONF_BPS), publish_time = the older Mainnet observation time,
                posted_slot = the current Devnet slot, plus the two record keys and observation times it came
                from. publish_time must advance, except that aggregating exactly the recorded pair at the recorded
                times again is a no-op (so Aggregate can always precede Graduate in one transaction).
-/
import LeanSVM
import Percolator.Layout
import Percolator.OracleAdapter
import PerpUpCurveFirst.FeedConfig

open LeanSVM LeanSVM.Math LeanSVM.CPI
open Percolator

namespace PerpUpCurveFirst.Feed

namespace FErr
  abbrev badInstruction : UInt64 := 1000
  abbrev badAccounts    : UInt64 := 1001
  abbrev badSysvar      : UInt64 := 1002  -- the Instructions sysvar account is not the real one
  abbrev noSignature    : UInt64 := 1003  -- previous instruction is not a canonical one-signature Ed25519 check
  abbrev badPublisher   : UInt64 := 1004  -- signed by a key other than PUBLISHER
  abbrev badDomain      : UInt64 := 1005  -- domain tag, genesis hash or program id differ
  abbrev badPair        : UInt64 := 1006  -- quote mint or decimals differ, base = quote, reserved bytes set
  abbrev badVenue       : UInt64 := 1007  -- venue not registered, DEX program not the venue's, or zero pool
  abbrev badRecord      : UInt64 := 1008  -- record or feed address, owner, size, magic, pool or mint mismatch
  abbrev badPrice       : UInt64 := 1009  -- price 0 or above upstream MAX_PRICE, or confidence above price
  abbrev stale          : UInt64 := 1010  -- signed Devnet slot or Mainnet observation time out of bounds
  abbrev replayed       : UInt64 := 1011  -- not strictly newer than the stored observation / feed
  abbrev sameVenue      : UInt64 := 1012
  abbrev disagree       : UInt64 := 1013
  abbrev samePool       : UInt64 := 1014  -- the two records name one pool
  abbrev wideConfidence : UInt64 := 1015  -- confidence above MAX_CONF_BPS of price (observation or market feed)
end FErr

/-! ### Fixed formats (not rule values) -/
abbrev BPS : UInt64 := 10_000
-- Signed message: domain tag "PERPUP_FEED_OBS1" as two little-endian words.
abbrev DOMAIN_0 : UInt64 := 0x465f505550524550
abbrev DOMAIN_1 : UInt64 := 0x3153424f5f444545
abbrev MSG_LEN : UInt64 := 256
namespace MsgOff
  abbrev genesis       : UInt64 := 16   -- [32] cluster genesis hash
  abbrev program       : UInt64 := 48   -- [32] this FEED program id
  abbrev mint          : UInt64 := 80   -- [32] base: the curve's Mainnet token mint
  abbrev quoteMint     : UInt64 := 112  -- [32] quote: QUOTE_MINT
  abbrev venue         : UInt64 := 144  -- u16 registered venue id
  abbrev baseDecimals  : UInt64 := 146  -- u8
  abbrev quoteDecimals : UInt64 := 147  -- u8, must be QUOTE_DECIMALS
  abbrev reserved      : UInt64 := 148  -- u32, must be 0
  abbrev dex           : UInt64 := 152  -- [32] Mainnet DEX program that owns the pool (must be the venue's)
  abbrev pool          : UInt64 := 184  -- [32] Mainnet pool account observed
  abbrev price         : UInt64 := 216  -- u64 quote per whole base token, E6
  abbrev conf          : UInt64 := 224  -- u64 E6
  abbrev obsSlot       : UInt64 := 232  -- u64 Mainnet slot of the observation
  abbrev obsTime       : UInt64 := 240  -- i64 Mainnet unix time of the observation
  abbrev signedSlot    : UInt64 := 248  -- u64 Devnet slot the publisher read when signing
end MsgOff

-- Evidence record, PDA ["ev" + venue (u16 LE), mint]. The Launch reads magic, mint, venue, price, obsTime, signedSlot.
abbrev RECORD_MAGIC : UInt64 := 0x3230444956455550 -- "PUEVID02"
abbrev RECORD_SIZE : UInt64 := 224
abbrev RECORD_TAG : UInt32 := 0x7665              -- "ev", venue id in the upper two bytes
namespace RecOff
  abbrev mint          : UInt64 := 8
  abbrev venue         : UInt64 := 40   -- u64
  abbrev dex           : UInt64 := 48
  abbrev pool          : UInt64 := 80
  abbrev price         : UInt64 := 112
  abbrev conf          : UInt64 := 120
  abbrev obsSlot       : UInt64 := 128
  abbrev obsTime       : UInt64 := 136
  abbrev signedSlot    : UInt64 := 144
  abbrev publisher     : UInt64 := 152
  abbrev quoteMint     : UInt64 := 184
  abbrev baseDecimals  : UInt64 := 216
  abbrev quoteDecimals : UInt64 := 217
  abbrev bump          : UInt64 := 218
end RecOff

-- Market feed, PDA ["mfed", mint]: Pyth PriceUpdateV2 (Anchor, VerificationLevel::Full) in its first 134 bytes as
-- Pyth's receiver lays them out; upstream reads the first 133 (OracleAdapter.lean PythOff) and accepts any larger
-- size (`dLen >= PythOff.minSize`, OracleAdapter.lean:430). Bytes 136 to 216 bind the feed to the two records it
-- was aggregated from (keys and their Mainnet observation times), so the Launch graduates on exactly this aggregate.
abbrev FEED_TAG : UInt32 := 0x6465666d            -- "mfed"
abbrev FEED_SIZE : UInt64 := 216
namespace FeedSrc
  abbrev recordA : UInt64 := 136
  abbrev recordB : UInt64 := 168
  abbrev obsTimeA : UInt64 := 200
  abbrev obsTimeB : UInt64 := 208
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

@[noinline] def nowSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) rc
  loadU64 buf 0

@[noinline] def nowTs : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) rc
  loadU64 buf 32

/-- Rent-exempt minimum for `space` bytes from the Rent sysvar account (lean-svm 3a065765 cannot certify
    `sol_get_rent_sysvar`; see sources/launch/certify-repro). -/
@[noinline] def rentExempt (rent : AccountView) (space : UInt64) : SolanaM UInt64 := do
  SolanaM.require (← keyIs (AccountView.keyPtr rent) 0x515c2c1917d5a706 0x7ff14a3d4cc98c21 0x44fda19b08eeda58
    0x000000008ad9dbe3) FErr.badAccounts
  SolanaM.require ((← AccountView.dataLen rent) == 17) FErr.badAccounts
  let d := AccountView.dataPtr rent
  let rate ← loadU64 d 0
  let bits ← loadU64 d 8
  SolanaM.require (bits == 0x3ff0000000000000 || bits == 0x4000000000000000) FErr.badAccounts
  let bytes := space + 128
  let scaled := if bits == 0x4000000000000000 then 2 * bytes else bytes
  mulDiv64 rate scaled 1

/-- Canonical PDA `[tag, key]` of `program`: `acc` must be it; returns the bump. -/
@[noinline] def requirePda (acc : AccountView) (tag : UInt32) (key program : Ptr) : SolanaM UInt8 := do
  let buf ← stackAlloc 96
  storeU32 buf 0 tag
  storeU64 buf 8 buf
  storeU64 buf 16 4
  storeU64 buf 24 key
  storeU64 buf 32 32
  let rc ← sysTryFindProgramAddress (buf + 8) 2 program (buf + 48) (buf + 80)
  SolanaM.require (rc == 0) FErr.badRecord
  SolanaM.require (← pubkeyEq (AccountView.keyPtr acc) (buf + 48)) FErr.badRecord
  loadU8 buf 80

/-- Creates PDA `target` (`[tag, key, bump]`) owned by this program: transfer if short, Allocate, Assign, so
    lamports sent to the address in advance cannot block it. -/
@[noinline] def createPda (payer target sysProg rent : AccountView) (program : Ptr) (space : UInt64)
    (tag : UInt32) (key : Ptr) (bump : UInt8) : SolanaM Unit := do
  SolanaM.require (← keyIs (AccountView.ownerPtr target) 0 0 0 0) FErr.badRecord
  let need ← rentExempt rent space
  let held ← AccountView.lamports target
  if held < need then systemTransfer sysProg payer target (need - held)
  systemAllocateSigned sysProg target space tag key bump
  systemAssignSigned sysProg target program tag key bump

/-- `a` and `b` agree within `PRICE_AGREEMENT_BPS` of the lower one (the Launch's rule). -/
@[noinline] def requireAgreement (a b : UInt64) : SolanaM Unit := do
  let lo := min a b
  let hi := max a b
  let band ← mulDiv64 lo PRICE_AGREEMENT_BPS BPS
  SolanaM.require (hi - lo <= band) FErr.disagree

/-- Freshness of one observation at Devnet slot `slotNow` and time `tsNow`: the Devnet slot the publisher signed
    is at most MAX_AGE_SLOTS old and not in the future, and the Mainnet observation time itself is at most
    MAX_OBSERVATION_AGE_SECONDS old and at most MAX_CLOCK_SKEW_SECONDS ahead of the Devnet clock. -/
@[noinline] def requireFresh (signedSlot obsTime slotNow tsNow : UInt64) : SolanaM Unit := do
  SolanaM.require (signedSlot <= slotNow && slotNow - signedSlot <= MAX_AGE_SLOTS) FErr.stale
  SolanaM.require ((obsTime >>> 63) == 0 && (tsNow >>> 63) == 0 &&
    obsTime <= tsNow + MAX_CLOCK_SKEW_SECONDS) FErr.stale
  SolanaM.require (obsTime > tsNow || tsNow - obsTime <= MAX_OBSERVATION_AGE_SECONDS) FErr.stale

/-! ### Observe (op 0) -/

/-- First seed of the record PDA of `venue` (a u16 read from the message): "ev" and the venue id, little endian.
    Distinct for distinct venue ids and never the market-feed tag (`FeedProofs.recordTag_injective`,
    `FeedProofs.recordTag_ne_feedTag`). -/
@[inline] def recordTag (venue : UInt64) : UInt32 := RECORD_TAG + venue.toUInt32 * 65536

/-- The 256-byte message of the Ed25519 precompile instruction immediately before the current one, after
    checking that the Instructions sysvar is the real one, that instruction is the Ed25519 program with no
    accounts and the canonical one-signature layout (all offsets inside itself), and its public key is
    PUBLISHER. The runtime has already verified that signature before any instruction ran. -/
@[noinline] def signedMessage (ixs : AccountView) : SolanaM Ptr := do
  -- Sysvar1nstructions1111111111111111111111111
  SolanaM.require (← keyIs (AccountView.keyPtr ixs) 0x66d17b1817d5a706 0xc0c2fd5504d4da35 0xa57556218fc624c1
    0x000000085fcbbadb) FErr.badSysvar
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
  SolanaM.require (← keyIs (ix + 2) 0xbefb937cd6467d03 0xff408d838f42f912 0x648af42749747005 0x000000804470cafc)
    FErr.noSignature
  SolanaM.require ((← loadU16 ix 34).toUInt64 == ED_DATA_LEN) FErr.noSignature
  let e := ix + 36
  SolanaM.require ((← loadU64 e 0) == ED_HEADER_0 && (← loadU64 e 8) == ED_HEADER_1) FErr.noSignature
  SolanaM.require (← keyIs (e + 16) PUBLISHER_W0 PUBLISHER_W1 PUBLISHER_W2 PUBLISHER_W3) FErr.badPublisher
  return e + 112

/-- Domain separation: tag, this cluster's genesis hash, this program. -/
@[noinline] def requireDomain (m program : Ptr) : SolanaM Unit := do
  SolanaM.require ((← loadU64 m 0) == DOMAIN_0 && (← loadU64 m 8) == DOMAIN_1) FErr.badDomain
  SolanaM.require (← keyIs (m + MsgOff.genesis) GENESIS_W0 GENESIS_W1 GENESIS_W2 GENESIS_W3) FErr.badDomain
  SolanaM.require (← pubkeyEq (m + MsgOff.program) program) FErr.badDomain

/-- Pair normalisation: the quote token and its decimals are the compiled ones, the base mint is nonzero and
    not the quote, and the reserved bytes are zero. -/
@[noinline] def requirePair (m : Ptr) : SolanaM Unit := do
  SolanaM.require (← keyIs (m + MsgOff.quoteMint) QUOTE_MINT_W0 QUOTE_MINT_W1 QUOTE_MINT_W2 QUOTE_MINT_W3) FErr.badPair
  SolanaM.require ((← loadU8 m MsgOff.quoteDecimals) == QUOTE_DECIMALS && (← loadU32 m MsgOff.reserved) == 0) FErr.badPair
  SolanaM.require (!(← keyIs (m + MsgOff.mint) 0 0 0 0)) FErr.badPair
  SolanaM.require (!(← pubkeyEq (m + MsgOff.mint) (m + MsgOff.quoteMint))) FErr.badPair

/-- The venue is registered, the signed DEX program is that venue's, and the pool is nonzero. -/
@[noinline] def requireVenue (m : Ptr) : SolanaM UInt64 := do
  let venue := (← loadU16 m MsgOff.venue).toUInt64
  SolanaM.require (← venueDexIs venue (m + MsgOff.dex)) FErr.badVenue
  SolanaM.require (!(← keyIs (m + MsgOff.pool) 0 0 0 0)) FErr.badVenue
  return venue

/-- Price in (0, MAX_PRICE] and confidence within MAX_CONF_BPS of it (at or below the adapter and matcher bounds,
    checked by feed-constants.mjs), so no observation FEED accepts is one upstream would refuse as wide. -/
@[noinline] def requirePrice (m : Ptr) : SolanaM Unit := do
  let price ← loadU64 m MsgOff.price
  let conf ← loadU64 m MsgOff.conf
  SolanaM.require (price > 0 && price <= MAX_PRICE) FErr.badPrice
  SolanaM.require (conf <= (← mulDiv64 price MAX_CONF_BPS BPS)) FErr.wideConfidence

/-- First write: the fields fixed for the record's life. -/
@[noinline] def initRecord (r m : Ptr) (venue : UInt64) (bump : UInt8) : SolanaM Unit := do
  storeU64 r 0 RECORD_MAGIC
  pubkeyCopy (r + RecOff.mint) (m + MsgOff.mint)
  storeU64 r RecOff.venue venue
  pubkeyCopy (r + RecOff.dex) (m + MsgOff.dex)
  pubkeyCopy (r + RecOff.pool) (m + MsgOff.pool)
  pubkeyCopy (r + RecOff.quoteMint) (m + MsgOff.quoteMint)
  storeU8 r RecOff.baseDecimals (← loadU8 m MsgOff.baseDecimals)
  storeU8 r RecOff.quoteDecimals (← loadU8 m MsgOff.quoteDecimals)
  storeU8 r RecOff.bump bump
  storeU64 r RecOff.publisher PUBLISHER_W0
  storeU64 r (RecOff.publisher + 8) PUBLISHER_W1
  storeU64 r (RecOff.publisher + 16) PUBLISHER_W2
  storeU64 r (RecOff.publisher + 24) PUBLISHER_W3

/-- A later write: same program-owned record of the same mint and pool with the same base decimals, a strictly
    newer Mainnet observation time and a signed Devnet slot that does not go back. Order is by the signed Mainnet
    time, not the Mainnet slot: the time is bounded above by the Devnet clock plus MAX_CLOCK_SKEW_SECONDS
    (`requireFresh`), so even a compromised publisher cannot push a record to the end of its sequence; the
    Mainnet slot is signed and stored but neither ordered nor authenticated. -/
@[noinline] def requireSuccessor (record : AccountView) (m program : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr record) program) FErr.badRecord
  SolanaM.require ((← AccountView.dataLen record) == RECORD_SIZE) FErr.badRecord
  let r := AccountView.dataPtr record
  SolanaM.require ((← loadU64 r 0) == RECORD_MAGIC) FErr.badRecord
  SolanaM.require (← pubkeyEq (r + RecOff.mint) (m + MsgOff.mint)) FErr.badRecord
  SolanaM.require (← pubkeyEq (r + RecOff.pool) (m + MsgOff.pool)) FErr.badRecord
  SolanaM.require ((← loadU8 r RecOff.baseDecimals) == (← loadU8 m MsgOff.baseDecimals)) FErr.badPair
  SolanaM.require ((← loadU64 m MsgOff.obsTime) > (← loadU64 r RecOff.obsTime) &&
    (← loadU64 m MsgOff.signedSlot) >= (← loadU64 r RecOff.signedSlot)) FErr.replayed

@[noinline] def writeObservation (r m : Ptr) : SolanaM Unit := do
  storeU64 r RecOff.price (← loadU64 m MsgOff.price)
  storeU64 r RecOff.conf (← loadU64 m MsgOff.conf)
  storeU64 r RecOff.obsSlot (← loadU64 m MsgOff.obsSlot)
  storeU64 r RecOff.obsTime (← loadU64 m MsgOff.obsTime)
  storeU64 r RecOff.signedSlot (← loadU64 m MsgOff.signedSlot)

@[noinline] def handleObserve (payer record ixs sysProg rent : AccountView) (program : Ptr) : SolanaM Unit := do
  let m ← signedMessage ixs
  requireDomain m program
  requirePair m
  let venue ← requireVenue m
  requirePrice m
  let slotNow ← nowSlot
  let tsNow ← nowTs
  requireFresh (← loadU64 m MsgOff.signedSlot) (← loadU64 m MsgOff.obsTime) slotNow tsNow
  let tag := recordTag venue
  let bump ← requirePda record tag (m + MsgOff.mint) program
  if (← AccountView.dataLen record) == 0 then
    createPda payer record sysProg rent program RECORD_SIZE tag (m + MsgOff.mint) bump
    initRecord (AccountView.dataPtr record) m venue bump
  else
    requireSuccessor record m program
  writeObservation (AccountView.dataPtr record) m

/-! ### Aggregate (op 1) -/

/-- A record written by this program; returns its data. -/
@[noinline] def recordData (rec : AccountView) (program : Ptr) : SolanaM Ptr := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr rec) program) FErr.badRecord
  SolanaM.require ((← AccountView.dataLen rec) == RECORD_SIZE) FErr.badRecord
  let d := AccountView.dataPtr rec
  SolanaM.require ((← loadU64 d 0) == RECORD_MAGIC) FErr.badRecord
  return d

/-- The fixed part of a new market feed: discriminator, write authority (this program), full verification,
    `feed_id` = the mint, exponent -6. -/
@[noinline] def initFeed (f mint program : Ptr) : SolanaM Unit := do
  storeU64 f 0 OracleAdapter.DISC_PYTH_V2
  pubkeyCopy (f + PythExtra.writeAuthority) program
  storeU8 f OracleAdapter.PythOff.verLevel 1
  pubkeyCopy (f + OracleAdapter.PythOff.feedId) mint
  storeU32 f OracleAdapter.PythOff.expo EXPO_E6

@[noinline] def requireFeed (feed : AccountView) (program : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr feed) program) FErr.badRecord
  SolanaM.require ((← AccountView.dataLen feed) == FEED_SIZE) FErr.badRecord
  SolanaM.require ((← loadU64 (AccountView.dataPtr feed) 0) == OracleAdapter.DISC_PYTH_V2) FErr.badRecord

/-- The market price of two venue prices: their mean rounded down, `min + (max - min) / 2` (no overflow;
    `FeedProofs.meanOf_between`). -/
@[inline] def meanOf (pa pb : UInt64) : UInt64 := min pa pb + (max pa pb - min pa pb) / 2

/-- The market confidence: the larger venue confidence plus the rest of the spread above the mean,
    `max ca cb + (spread - spread / 2)`, so `[mean - conf, mean + conf]` covers both venue prices
    (`FeedProofs.widenedConf_covers`). Each confidence is at most its price (Observe), so no overflow. -/
@[inline] def widenedConf (pa pb ca cb : UInt64) : UInt64 :=
  max ca cb + ((max pa pb - min pa pb) - (max pa pb - min pa pb) / 2)

/-- Writes a new aggregate; its publish time (the older observation) must be strictly newer than the stored one. -/
@[noinline] def storeAggregate (f keyA keyB : Ptr) (ta tb price conf slotNow : UInt64) : SolanaM Unit := do
  let publishTime := min ta tb
  let prev ← loadU64 f OracleAdapter.PythOff.publishTime
  SolanaM.require (publishTime > prev) FErr.replayed
  pubkeyCopy (f + FeedSrc.recordA) keyA
  pubkeyCopy (f + FeedSrc.recordB) keyB
  storeU64 f FeedSrc.obsTimeA ta
  storeU64 f FeedSrc.obsTimeB tb
  storeU64 f OracleAdapter.PythOff.price price
  storeU64 f OracleAdapter.PythOff.conf conf
  storeU64 f OracleAdapter.PythOff.publishTime publishTime
  storeU64 f PythExtra.prevPublishTime prev
  storeU64 f PythExtra.emaPrice price
  storeU64 f PythExtra.emaConf conf
  storeU64 f OracleAdapter.PythOff.postedSlot slotNow

/-- The feed already is the aggregate of exactly these two records (either order) at exactly their current
    observation times. Aggregating them again would write the same price, confidence and publish time, so it is a
    no-op rather than a refused replay: a client can always put Aggregate in front of Graduate in one transaction,
    whether or not someone aggregated these records first. Rollback stays impossible: any other pair or time
    still needs a strictly newer publish time (`storeAggregate`). -/
@[noinline] def isCurrentAggregate (f keyA keyB : Ptr) (ta tb : UInt64) : SolanaM Bool := do
  let fa ← loadU64 f FeedSrc.obsTimeA
  let fb ← loadU64 f FeedSrc.obsTimeB
  let direct := (← pubkeyEq (f + FeedSrc.recordA) keyA) && (← pubkeyEq (f + FeedSrc.recordB) keyB)
  let swapped := (← pubkeyEq (f + FeedSrc.recordA) keyB) && (← pubkeyEq (f + FeedSrc.recordB) keyA)
  return (direct && fa == ta && fb == tb) || (swapped && fa == tb && fb == ta)

/-- Price, confidence and publish time from two agreeing fresh records, written with the current Devnet slot,
    and the source binding (record keys, their observation times). A feed whose confidence would exceed
    MAX_CONF_BPS of its price is refused, so a live usable feed is never replaced by one upstream rejects. -/
@[noinline] def writeFeed (f a b : Ptr) (keyA keyB : Ptr) (slotNow : UInt64) : SolanaM Unit := do
  let pa ← loadU64 a RecOff.price
  let pb ← loadU64 b RecOff.price
  let price := meanOf pa pb
  let conf := widenedConf pa pb (← loadU64 a RecOff.conf) (← loadU64 b RecOff.conf)
  SolanaM.require (conf <= (← mulDiv64 price MAX_CONF_BPS BPS)) FErr.wideConfidence
  let ta ← loadU64 a RecOff.obsTime
  let tb ← loadU64 b RecOff.obsTime
  if (← isCurrentAggregate f keyA keyB ta tb) then pure ()
  else storeAggregate f keyA keyB ta tb price conf slotNow

/-- The two records describe one pair in one normalisation and two different pools: same quote mint, same quote
    and base decimals, different pool addresses (the venue ids, and so the DEX programs, differ already). -/
@[noinline] def requireSamePair (a b : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (a + RecOff.quoteMint) (b + RecOff.quoteMint)) FErr.badPair
  SolanaM.require ((← loadU8 a RecOff.baseDecimals) == (← loadU8 b RecOff.baseDecimals) &&
    (← loadU8 a RecOff.quoteDecimals) == (← loadU8 b RecOff.quoteDecimals)) FErr.badPair
  SolanaM.require (!(← pubkeyEq (a + RecOff.pool) (b + RecOff.pool))) FErr.samePool

@[noinline] def handleAggregate (payer feed recA recB sysProg rent : AccountView) (program : Ptr) : SolanaM Unit := do
  let a ← recordData recA program
  let b ← recordData recB program
  SolanaM.require (← pubkeyEq (a + RecOff.mint) (b + RecOff.mint)) FErr.badRecord
  SolanaM.require ((← loadU64 a RecOff.venue) != (← loadU64 b RecOff.venue)) FErr.sameVenue
  requireSamePair a b
  let slotNow ← nowSlot
  let tsNow ← nowTs
  requireFresh (← loadU64 a RecOff.signedSlot) (← loadU64 a RecOff.obsTime) slotNow tsNow
  requireFresh (← loadU64 b RecOff.signedSlot) (← loadU64 b RecOff.obsTime) slotNow tsNow
  requireAgreement (← loadU64 a RecOff.price) (← loadU64 b RecOff.price)
  let bump ← requirePda feed FEED_TAG (a + RecOff.mint) program
  if (← AccountView.dataLen feed) == 0 then
    createPda payer feed sysProg rent program FEED_SIZE FEED_TAG (a + RecOff.mint) bump
    initFeed (AccountView.dataPtr feed) (a + RecOff.mint) program
  else
    requireFeed feed program
  writeFeed (AccountView.dataPtr feed) a b (AccountView.keyPtr recA) (AccountView.keyPtr recB) slotNow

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
  let a4 ← AccountView.nextCursor a3
  AccountView.requireNonDup a4 FErr.badAccounts
  requireShape a0 a1 a3
  handleObserve a0 a1 a2 a3 a4 program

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
  let a5 ← AccountView.nextCursor a4
  AccountView.requireNonDup a5 FErr.badAccounts
  requireShape a0 a1 a4
  handleAggregate a0 a1 a2 a3 a4 a5 program

def process (input : Ptr) : SolanaM Unit := do
  let (count, a0, ix, program) ← Input.parseIxOnly input
  SolanaM.require (ix.len == 1) FErr.badInstruction
  let op ← loadU8 ix.ptr 0
  if op == 0 && count == 5 then runObserve a0 program
  else if op == 1 && count == 6 then runAggregate a0 program
  else SolanaM.fail FErr.badInstruction

/-- Run FEED with the LeanSVM entrypoint ABI. -/
def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (process input) s

end PerpUpCurveFirst.Feed
