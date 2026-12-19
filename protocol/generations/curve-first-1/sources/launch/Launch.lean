/-
  SPDX-License-Identifier: Apache-2.0
  PerpUp curve-first-1 Launch: a bonding curve that opens first and migrates into an unmodified
  upstream Percolator market (Core, Oracle Adapter, Vault, OracleAmmMatcher at percolator-lean f8be70ef).
  Account layouts, instruction data and the Graduate CPI chain are defined by this file and its tests; the
  protocol specification of the generation summarises them.
  Constant-product buy/sell formulas follow PerpUp's earlier v6 curve, adapted from
  aeyakovenko/lean-svm Examples/BondingCurve.lean.

  There is no admin, upgrade, parameter or PerpUp-signed instruction. Every rule value and address comes from
  PerpUpCurveFirst.LaunchTerms, generated from generation.json and identities.json.
-/
import LeanSVM
import PerpUpCurveFirst.LaunchTerms

open LeanSVM LeanSVM.Math LeanSVM.CPI
open PerpUpCurveFirst.LaunchTerms

namespace PerpUpCurveFirst.Launch

/-! ### Errors -/
abbrev badState       : UInt64 := 900
abbrev badAccount     : UInt64 := 901
abbrev badAmount      : UInt64 := 902
abbrev slippage       : UInt64 := 903
abbrev badAccounting  : UInt64 := 904
abbrev badEvidence    : UInt64 := 905
abbrev staleEvidence  : UInt64 := 906
abbrev sameVenue      : UInt64 := 907
abbrev priceDisagrees : UInt64 := 908
abbrev tooEarly       : UInt64 := 909
abbrev pendingWithdrawal : UInt64 := 910
abbrev dust           : UInt64 := 911  -- a sale or claim whose payout rounds to zero (dust rule)
abbrev CLAIM_FLAG_ACCEPT_ZERO : UInt8 := 1  -- Claim data byte 17: burn even if the redemption rounds to zero

/-! ### Fixed formats (not rule values) -/
abbrev BPS : UInt64 := 10_000
abbrev POS_SCALE : UInt64 := 1_000_000          -- upstream Core position scale (Layout.lean)
abbrev PHASE_OPEN : UInt8 := 0
abbrev PHASE_FROZEN : UInt8 := 1
abbrev PHASE_GRADUATED : UInt8 := 2

abbrev CURVE_MAGIC : UInt64 := 0x3145565255435550 -- "PUCURVE1"
abbrev CURVE_SIZE : UInt64 := 288
abbrev OFF_MAGIC : UInt64 := 0
abbrev OFF_PHASE : UInt64 := 8
abbrev OFF_BUMP : UInt64 := 9
abbrev OFF_REOPENED : UInt64 := 10
abbrev OFF_SPLIT_BUMP : UInt64 := 11   -- bump of the market's fee-splitter recipient PDA
abbrev OFF_MINT : UInt64 := 16
abbrev OFF_SHARES : UInt64 := 48
abbrev OFF_ESCROW : UInt64 := 80
abbrev OFF_VQUOTE : UInt64 := 112
abbrev OFF_VSHARES : UInt64 := 120
abbrev OFF_RESERVE : UInt64 := 128
abbrev OFF_FROZEN_AT : UInt64 := 136
abbrev OFF_GRADUATED_AT : UInt64 := 144
abbrev OFF_MARKET : UInt64 := 152
abbrev OFF_VAULT : UInt64 := 184
abbrev OFF_RECEIPT : UInt64 := 216
abbrev OFF_PORTFOLIO : UInt64 := 248
abbrev OFF_MARKET_ID : UInt64 := 280


abbrev EVIDENCE_MAGIC : UInt64 := 0x3230444956455550 -- "PUEVID02", FEED record (sources/feed/Feed.lean RecOff)
abbrev EVIDENCE_SIZE : UInt64 := 224
abbrev PYTH_DISC : UInt64 := 0xCDF47E9D6323F122 -- PriceUpdateV2 discriminator (OracleAdapter.lean DISC_PYTH_V2)
abbrev PYTH_MIN_SIZE : UInt64 := 133
abbrev PYTH_EXPO_E6 : UInt32 := 0xFFFFFFFA       -- exponent -6
abbrev FEED_PYTH_V2 : UInt8 := 1                 -- OracleAdapter feed type

abbrev TAG_CURVE : UInt32 := 0x76727563     -- "curv"
abbrev TAG_SHARES : UInt32 := 0x72616873    -- "shar"
abbrev TAG_ESCROW : UInt32 := 0x72637365    -- "escr"
abbrev TAG_MARKET : UInt32 := 0x746b726d    -- "mrkt"
abbrev TAG_ADAPTER : UInt32 := 0x74706461   -- "adpt"
abbrev TAG_VAULT : UInt32 := 0x5f746c76     -- "vlt_"
abbrev TAG_PORTFOLIO : UInt32 := 0x5f6c6670 -- "pfl_"
abbrev TAG_MATCHER : UInt32 := 0x7874636d   -- "mctx"
abbrev TAG_RECEIPT : UInt32 := 0x74706372   -- "rcpt"
abbrev TAG_VAULT_FEE : UInt32 := 0x65656676 -- "vfee"
abbrev TAG_SPLIT_ESCROW : UInt32 := 0x63736573 -- "sesc", the fee splitter's escrow token account
abbrev TAG_ORACLE : UInt32 := 0x6361726f    -- "orac", OracleAdapter TAG_ORAC_AUTH
abbrev TAG_VAULT_AUTH : UInt32 := 0x746c7670 -- "pvlt", PercolatorVault TAG_PV_AUTH

abbrev SIZE_MINT : UInt64 := 82
abbrev SIZE_TOKEN : UInt64 := 165
abbrev SIZE_MARKET : UInt64 := 464
abbrev SIZE_ADAPTER : UInt64 := 312
abbrev SIZE_VAULT : UInt64 := 304
abbrev SIZE_PORTFOLIO : UInt64 := 976
abbrev SIZE_MATCHER : UInt64 := 1856
abbrev SIZE_RECEIPT : UInt64 := 152
abbrev RECEIPT_SHARES : UInt64 := 72
abbrev RECEIPT_PENDING : UInt64 := 88
abbrev VAULT_TOTAL_PENDING : UInt64 := 296
abbrev MARKET_REWARD_RECIPIENT : UInt64 := 312
abbrev MAGIC_MARKET : UInt32 := 0x50544b4d -- Core Layout.lean MAGIC_MARKET ("MKTP")
-- Upstream bounds (percolator-lean Layout.lean:26-27): a market price and an OI quantity may not exceed them.
abbrev UPSTREAM_MAX_PRICE : UInt64 := 1_000_000_000_000
abbrev UPSTREAM_MAX_OI : UInt64 := 10_000_000_000_000

/-! ### Small checks -/

@[noinline] private def keyIs (p : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Bool := do
  let a ← loadU64 p 0
  let b ← loadU64 p 8
  let c ← loadU64 p 16
  let d ← loadU64 p 24
  return a == w0 && b == w1 && c == w2 && d == w3

private def requireKey (acc : AccountView) (w0 w1 w2 w3 : UInt64) : SolanaM Unit := do
  SolanaM.require (← keyIs (AccountView.keyPtr acc) w0 w1 w2 w3) badAccount

private def sameKey (acc : AccountView) (key : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.keyPtr acc) key) badAccount

private def requireProgram (acc : AccountView) (w0 w1 w2 w3 : UInt64) : SolanaM Unit := do
  requireKey acc w0 w1 w2 w3
  SolanaM.require (← AccountView.isExecutable acc) badAccount

/-- Classic SPL Token only (the generation pins it). -/
@[noinline] private def requireTokenProgram (acc : AccountView) : SolanaM Unit := do
  requireKey acc TOKEN_PROG_W0 TOKEN_PROG_W1 TOKEN_PROG_W2 TOKEN_PROG_W3
  SolanaM.require (← AccountView.isExecutable acc) badAccount

/-- An initialized classic SPL token account of `mint`, without delegate (COption at 72) or close authority
    (COption at 129; layout: mint 0, owner 32, amount 64, delegate 72, state 108, is_native 109, delegated_amount
    121, close_authority 129). -/
@[noinline] private def requireTokenAccount (acc : AccountView) (mint : Ptr) : SolanaM Unit := do
  SolanaM.require (← keyIs (AccountView.ownerPtr acc) TOKEN_PROG_W0 TOKEN_PROG_W1 TOKEN_PROG_W2 TOKEN_PROG_W3) badAccount
  SolanaM.require ((← AccountView.dataLen acc) == SIZE_TOKEN) badAccount
  let d := AccountView.dataPtr acc
  SolanaM.require (← pubkeyEq d mint) badAccount
  SolanaM.require ((← loadU8 d 108) == 1 && (← loadU32 d 72) == 0 && (← loadU32 d 129) == 0) badAccount

/-- Clock slot. -/
@[noinline] private def nowSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) rc
  loadU64 buf 0

/-- Clock unix timestamp (cluster time, seconds). -/
@[noinline] private def nowTs : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) rc
  loadU64 buf 32

/-- Rent-exempt minimum for `space` data bytes, read from the Rent sysvar account (exemption factor 1.0 or 2.0).
    The account, not `sol_get_rent_sysvar`, because lean-svm 3a065765 cannot certify that syscall
    (`certify-repro/RentSysvar.lean`). -/
@[noinline] private def rentExempt (rent : AccountView) (space : UInt64) : SolanaM UInt64 := do
  -- SysvarRent111111111111111111111111111111111 as four little-endian words.
  SolanaM.require (← keyIs (AccountView.keyPtr rent) 0x515c2c1917d5a706 0x7ff14a3d4cc98c21 0x44fda19b08eeda58
    0x000000008ad9dbe3) badAccount
  SolanaM.require ((← AccountView.dataLen rent) == 17) badAccount
  let d := AccountView.dataPtr rent
  let rate ← loadU64 d 0
  let bits ← loadU64 d 8
  SolanaM.require (bits == 0x3ff0000000000000 || bits == 0x4000000000000000) badAccount
  let bytes := space + 128
  let scaled := if bits == 0x4000000000000000 then 2 * bytes else bytes
  mulDiv64 rate scaled 1

/-- Canonical PDA `[tag, key]` of `program`: requires `acc` to be it and returns its bump. -/
@[noinline] private def requirePda (acc : AccountView) (tag : UInt32) (key program : Ptr) : SolanaM UInt8 := do
  let buf ← stackAlloc 96
  storeU32 buf 0 tag
  storeU64 buf 8 buf
  storeU64 buf 16 4
  storeU64 buf 24 key
  storeU64 buf 32 32
  let rc ← sysTryFindProgramAddress (buf + 8) 2 program (buf + 48) (buf + 80)
  SolanaM.require (rc == 0) badAccount
  SolanaM.require (← pubkeyEq (AccountView.keyPtr acc) (buf + 48)) badAccount
  loadU8 buf 80

/-- INTEGRATION POINT (fee splitter): the market's immutable `rewardRecipient` is the canonical PDA
    `[SPLITTER_SEED_TAG ("fees"), market, vault]` of the splitter program, the derivation of the sibling
    program `sources/fee-splitter/FeeSplitter.lean` (`requireRecipientPda`). Program id and seed tag are
    generation identities (identities.json). The vault is the curve's vault PDA, known before CreateMarket. -/
@[noinline] private def rewardRecipient (market vault : AccountView) (dst : Ptr) : SolanaM UInt8 := do
  let buf ← stackAlloc 136
  storeU32 buf 0 SPLITTER_SEED_TAG
  storeU64 buf 8 buf
  storeU64 buf 16 4
  storeU64 buf 24 (AccountView.keyPtr market)
  storeU64 buf 32 32
  storeU64 buf 40 (AccountView.keyPtr vault)
  storeU64 buf 48 32
  storeU64 buf 56 SPLITTER_W0
  storeU64 buf 64 SPLITTER_W1
  storeU64 buf 72 SPLITTER_W2
  storeU64 buf 80 SPLITTER_W3
  let rc ← sysTryFindProgramAddress (buf + 8) 3 (buf + 56) (buf + 88) (buf + 120)
  SolanaM.require (rc == 0) badAccount
  pubkeyCopy dst (buf + 88)
  loadU8 buf 120

/-- Signer seeds `[tag, key, bump]` in a caller buffer: seed bytes and slices at `s[0, 56)`, entry at `entry`. -/
@[inline] private def writeSigner (s entry : Ptr) (tag : UInt32) (key : Ptr) (bump : UInt8) : SolanaM Unit := do
  storeU32 s 0 tag
  storeU8 s 4 bump
  storeU64 s 8 s
  storeU64 s 16 4
  storeU64 s 24 key
  storeU64 s 32 32
  storeU64 s 40 (s + 4)
  storeU64 s 48 1
  storeU64 entry 0 (s + 8)
  storeU64 entry 8 3

/-! Token CPIs. lean-svm's inline token helpers allocate their CPI buffer in the caller's frame; strict
    lowering certification rejects such an allocation when it follows a branch or another conditional
    allocation in the same function ("replay stack allocation rejected"). Each token CPI therefore runs in a
    frame of its own. -/

/-- Token TransferChecked authorised by the transaction signer `authority`. -/
@[noinline] private def transferBySigner (tokProg src mint dst authority : AccountView) (amount : UInt64)
    (decimals : UInt8) : SolanaM Unit :=
  tokenTransferChecked tokProg src mint dst authority amount decimals

/-- Token TransferChecked authorised by the curve PDA (`c` is the curve's data). -/
@[noinline] private def transferByCurve (tokProg src mint dst curve : AccountView) (c : Ptr) (amount : UInt64)
    (decimals : UInt8) : SolanaM Unit := do
  let bump ← loadU8 c OFF_BUMP
  tokenTransferCheckedSigned tokProg src mint dst curve amount decimals TAG_CURVE (c + OFF_MINT) bump

/-- Token MintTo of share tokens authorised by the curve PDA. -/
@[noinline] private def mintByCurve (tokProg mint dst curve : AccountView) (c : Ptr) (amount : UInt64) :
    SolanaM Unit := do
  let bump ← loadU8 c OFF_BUMP
  tokenMintToSigned tokProg mint dst curve amount TAG_CURVE (c + OFF_MINT) bump

/-- Creates the PDA `target` (`[tag, key, bump]`) owned by `owner` with `space` bytes. Transfer, Allocate
    and Assign instead of CreateAccount, so lamports sent to the address in advance cannot block it. -/
@[noinline] private def createPda (payer target sysProg rent : AccountView) (owner : Ptr) (space : UInt64)
    (tag : UInt32) (key : Ptr) (bump : UInt8) : SolanaM Unit := do
  SolanaM.require ((← AccountView.dataLen target) == 0 &&
    (← keyIs (AccountView.ownerPtr target) 0 0 0 0)) badState
  SolanaM.require (← AccountView.isWritable target) badAccount
  let need ← rentExempt rent space
  let held ← AccountView.lamports target
  if held < need then systemTransfer sysProg payer target (need - held)
  systemAllocateSigned sysProg target space tag key bump
  systemAssignSigned sysProg target owner tag key bump

/-- SPL Token `InitializeMint2` (op 20): `decimals`, mint authority at `authority`, no freeze authority. -/
@[noinline] private def cpiInitMint (tokProg mint : AccountView) (authority : Ptr) (decimals : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 160
  let metas := buf + 40
  let infos := buf + 56
  let data := buf + 112
  storeU8 data 0 20
  storeU8 data 1 decimals
  pubkeyCopy (data + 2) authority
  storeU8 data 34 0
  writeMeta metas mint 1 0
  writeAccountInfo infos mint
  writeInstruction buf (AccountView.keyPtr tokProg) metas 1 data 35
  let rc ← sysInvokeSignedC buf infos 1 0 0
  SolanaM.require (rc == 0) rc

/-! ### Account list -/

/-- Collects exactly 9 accounts into `arr + 8 i`, straight-line so the compiler sees every account
    pointer, and refuses duplicate entries. -/
@[noinline] private def collect9 (a0 arr : Ptr) : SolanaM Unit := do
  storeU64 arr 0 a0
  let a1 ← AccountView.nextCursor a0
  storeU64 arr 8 a1
  let a2 ← AccountView.nextCursor a1
  storeU64 arr 16 a2
  let a3 ← AccountView.nextCursor a2
  storeU64 arr 24 a3
  let a4 ← AccountView.nextCursor a3
  storeU64 arr 32 a4
  let a5 ← AccountView.nextCursor a4
  storeU64 arr 40 a5
  let a6 ← AccountView.nextCursor a5
  storeU64 arr 48 a6
  let a7 ← AccountView.nextCursor a6
  storeU64 arr 56 a7
  let a8 ← AccountView.nextCursor a7
  storeU64 arr 64 a8
  SolanaM.require ((← rawLoadU8 a0) == ABI.nonDupMarker &&
    (← rawLoadU8 a1) == ABI.nonDupMarker &&
    (← rawLoadU8 a2) == ABI.nonDupMarker &&
    (← rawLoadU8 a3) == ABI.nonDupMarker &&
    (← rawLoadU8 a4) == ABI.nonDupMarker &&
    (← rawLoadU8 a5) == ABI.nonDupMarker &&
    (← rawLoadU8 a6) == ABI.nonDupMarker &&
    (← rawLoadU8 a7) == ABI.nonDupMarker &&
    (← rawLoadU8 a8) == ABI.nonDupMarker) badAccount

/-- Collects exactly 12 accounts into `arr + 8 i`, straight-line so the compiler sees every account
    pointer, and refuses duplicate entries. -/
@[noinline] private def collect12 (a0 arr : Ptr) : SolanaM Unit := do
  storeU64 arr 0 a0
  let a1 ← AccountView.nextCursor a0
  storeU64 arr 8 a1
  let a2 ← AccountView.nextCursor a1
  storeU64 arr 16 a2
  let a3 ← AccountView.nextCursor a2
  storeU64 arr 24 a3
  let a4 ← AccountView.nextCursor a3
  storeU64 arr 32 a4
  let a5 ← AccountView.nextCursor a4
  storeU64 arr 40 a5
  let a6 ← AccountView.nextCursor a5
  storeU64 arr 48 a6
  let a7 ← AccountView.nextCursor a6
  storeU64 arr 56 a7
  let a8 ← AccountView.nextCursor a7
  storeU64 arr 64 a8
  let a9 ← AccountView.nextCursor a8
  storeU64 arr 72 a9
  let a10 ← AccountView.nextCursor a9
  storeU64 arr 80 a10
  let a11 ← AccountView.nextCursor a10
  storeU64 arr 88 a11
  SolanaM.require ((← rawLoadU8 a0) == ABI.nonDupMarker &&
    (← rawLoadU8 a1) == ABI.nonDupMarker &&
    (← rawLoadU8 a2) == ABI.nonDupMarker &&
    (← rawLoadU8 a3) == ABI.nonDupMarker &&
    (← rawLoadU8 a4) == ABI.nonDupMarker &&
    (← rawLoadU8 a5) == ABI.nonDupMarker &&
    (← rawLoadU8 a6) == ABI.nonDupMarker &&
    (← rawLoadU8 a7) == ABI.nonDupMarker &&
    (← rawLoadU8 a8) == ABI.nonDupMarker &&
    (← rawLoadU8 a9) == ABI.nonDupMarker &&
    (← rawLoadU8 a10) == ABI.nonDupMarker &&
    (← rawLoadU8 a11) == ABI.nonDupMarker) badAccount

/-- Collects exactly 20 accounts into `arr + 8 i`, straight-line so the compiler sees every account
    pointer, and refuses duplicate entries. -/
@[noinline] private def collect20 (a0 arr : Ptr) : SolanaM Unit := do
  storeU64 arr 0 a0
  let a1 ← AccountView.nextCursor a0
  storeU64 arr 8 a1
  let a2 ← AccountView.nextCursor a1
  storeU64 arr 16 a2
  let a3 ← AccountView.nextCursor a2
  storeU64 arr 24 a3
  let a4 ← AccountView.nextCursor a3
  storeU64 arr 32 a4
  let a5 ← AccountView.nextCursor a4
  storeU64 arr 40 a5
  let a6 ← AccountView.nextCursor a5
  storeU64 arr 48 a6
  let a7 ← AccountView.nextCursor a6
  storeU64 arr 56 a7
  let a8 ← AccountView.nextCursor a7
  storeU64 arr 64 a8
  let a9 ← AccountView.nextCursor a8
  storeU64 arr 72 a9
  let a10 ← AccountView.nextCursor a9
  storeU64 arr 80 a10
  let a11 ← AccountView.nextCursor a10
  storeU64 arr 88 a11
  let a12 ← AccountView.nextCursor a11
  storeU64 arr 96 a12
  let a13 ← AccountView.nextCursor a12
  storeU64 arr 104 a13
  let a14 ← AccountView.nextCursor a13
  storeU64 arr 112 a14
  let a15 ← AccountView.nextCursor a14
  storeU64 arr 120 a15
  let a16 ← AccountView.nextCursor a15
  storeU64 arr 128 a16
  let a17 ← AccountView.nextCursor a16
  storeU64 arr 136 a17
  let a18 ← AccountView.nextCursor a17
  storeU64 arr 144 a18
  let a19 ← AccountView.nextCursor a18
  storeU64 arr 152 a19
  SolanaM.require ((← rawLoadU8 a0) == ABI.nonDupMarker &&
    (← rawLoadU8 a1) == ABI.nonDupMarker &&
    (← rawLoadU8 a2) == ABI.nonDupMarker &&
    (← rawLoadU8 a3) == ABI.nonDupMarker &&
    (← rawLoadU8 a4) == ABI.nonDupMarker &&
    (← rawLoadU8 a5) == ABI.nonDupMarker &&
    (← rawLoadU8 a6) == ABI.nonDupMarker &&
    (← rawLoadU8 a7) == ABI.nonDupMarker &&
    (← rawLoadU8 a8) == ABI.nonDupMarker &&
    (← rawLoadU8 a9) == ABI.nonDupMarker &&
    (← rawLoadU8 a10) == ABI.nonDupMarker &&
    (← rawLoadU8 a11) == ABI.nonDupMarker &&
    (← rawLoadU8 a12) == ABI.nonDupMarker &&
    (← rawLoadU8 a13) == ABI.nonDupMarker &&
    (← rawLoadU8 a14) == ABI.nonDupMarker &&
    (← rawLoadU8 a15) == ABI.nonDupMarker &&
    (← rawLoadU8 a16) == ABI.nonDupMarker &&
    (← rawLoadU8 a17) == ABI.nonDupMarker &&
    (← rawLoadU8 a18) == ABI.nonDupMarker &&
    (← rawLoadU8 a19) == ABI.nonDupMarker) badAccount

/-- Collects exactly 22 accounts into `arr + 8 i`, straight-line so the compiler sees every account
    pointer, and refuses duplicate entries. -/
@[noinline] private def collect22 (a0 arr : Ptr) : SolanaM Unit := do
  storeU64 arr 0 a0
  let a1 ← AccountView.nextCursor a0
  storeU64 arr 8 a1
  let a2 ← AccountView.nextCursor a1
  storeU64 arr 16 a2
  let a3 ← AccountView.nextCursor a2
  storeU64 arr 24 a3
  let a4 ← AccountView.nextCursor a3
  storeU64 arr 32 a4
  let a5 ← AccountView.nextCursor a4
  storeU64 arr 40 a5
  let a6 ← AccountView.nextCursor a5
  storeU64 arr 48 a6
  let a7 ← AccountView.nextCursor a6
  storeU64 arr 56 a7
  let a8 ← AccountView.nextCursor a7
  storeU64 arr 64 a8
  let a9 ← AccountView.nextCursor a8
  storeU64 arr 72 a9
  let a10 ← AccountView.nextCursor a9
  storeU64 arr 80 a10
  let a11 ← AccountView.nextCursor a10
  storeU64 arr 88 a11
  let a12 ← AccountView.nextCursor a11
  storeU64 arr 96 a12
  let a13 ← AccountView.nextCursor a12
  storeU64 arr 104 a13
  let a14 ← AccountView.nextCursor a13
  storeU64 arr 112 a14
  let a15 ← AccountView.nextCursor a14
  storeU64 arr 120 a15
  let a16 ← AccountView.nextCursor a15
  storeU64 arr 128 a16
  let a17 ← AccountView.nextCursor a16
  storeU64 arr 136 a17
  let a18 ← AccountView.nextCursor a17
  storeU64 arr 144 a18
  let a19 ← AccountView.nextCursor a18
  storeU64 arr 152 a19
  let a20 ← AccountView.nextCursor a19
  storeU64 arr 160 a20
  let a21 ← AccountView.nextCursor a20
  storeU64 arr 168 a21
  SolanaM.require ((← rawLoadU8 a0) == ABI.nonDupMarker &&
    (← rawLoadU8 a1) == ABI.nonDupMarker &&
    (← rawLoadU8 a2) == ABI.nonDupMarker &&
    (← rawLoadU8 a3) == ABI.nonDupMarker &&
    (← rawLoadU8 a4) == ABI.nonDupMarker &&
    (← rawLoadU8 a5) == ABI.nonDupMarker &&
    (← rawLoadU8 a6) == ABI.nonDupMarker &&
    (← rawLoadU8 a7) == ABI.nonDupMarker &&
    (← rawLoadU8 a8) == ABI.nonDupMarker &&
    (← rawLoadU8 a9) == ABI.nonDupMarker &&
    (← rawLoadU8 a10) == ABI.nonDupMarker &&
    (← rawLoadU8 a11) == ABI.nonDupMarker &&
    (← rawLoadU8 a12) == ABI.nonDupMarker &&
    (← rawLoadU8 a13) == ABI.nonDupMarker &&
    (← rawLoadU8 a14) == ABI.nonDupMarker &&
    (← rawLoadU8 a15) == ABI.nonDupMarker &&
    (← rawLoadU8 a16) == ABI.nonDupMarker &&
    (← rawLoadU8 a17) == ABI.nonDupMarker &&
    (← rawLoadU8 a18) == ABI.nonDupMarker &&
    (← rawLoadU8 a19) == ABI.nonDupMarker &&
    (← rawLoadU8 a20) == ABI.nonDupMarker &&
    (← rawLoadU8 a21) == ABI.nonDupMarker) badAccount

/-- Collects exactly 27 accounts into `arr + 8 i`, straight-line so the compiler sees every account
    pointer, and refuses duplicate entries. -/
@[noinline] private def collect27 (a0 arr : Ptr) : SolanaM Unit := do
  storeU64 arr 0 a0
  let a1 ← AccountView.nextCursor a0
  storeU64 arr 8 a1
  let a2 ← AccountView.nextCursor a1
  storeU64 arr 16 a2
  let a3 ← AccountView.nextCursor a2
  storeU64 arr 24 a3
  let a4 ← AccountView.nextCursor a3
  storeU64 arr 32 a4
  let a5 ← AccountView.nextCursor a4
  storeU64 arr 40 a5
  let a6 ← AccountView.nextCursor a5
  storeU64 arr 48 a6
  let a7 ← AccountView.nextCursor a6
  storeU64 arr 56 a7
  let a8 ← AccountView.nextCursor a7
  storeU64 arr 64 a8
  let a9 ← AccountView.nextCursor a8
  storeU64 arr 72 a9
  let a10 ← AccountView.nextCursor a9
  storeU64 arr 80 a10
  let a11 ← AccountView.nextCursor a10
  storeU64 arr 88 a11
  let a12 ← AccountView.nextCursor a11
  storeU64 arr 96 a12
  let a13 ← AccountView.nextCursor a12
  storeU64 arr 104 a13
  let a14 ← AccountView.nextCursor a13
  storeU64 arr 112 a14
  let a15 ← AccountView.nextCursor a14
  storeU64 arr 120 a15
  let a16 ← AccountView.nextCursor a15
  storeU64 arr 128 a16
  let a17 ← AccountView.nextCursor a16
  storeU64 arr 136 a17
  let a18 ← AccountView.nextCursor a17
  storeU64 arr 144 a18
  let a19 ← AccountView.nextCursor a18
  storeU64 arr 152 a19
  let a20 ← AccountView.nextCursor a19
  storeU64 arr 160 a20
  let a21 ← AccountView.nextCursor a20
  storeU64 arr 168 a21
  let a22 ← AccountView.nextCursor a21
  storeU64 arr 176 a22
  let a23 ← AccountView.nextCursor a22
  storeU64 arr 184 a23
  let a24 ← AccountView.nextCursor a23
  storeU64 arr 192 a24
  let a25 ← AccountView.nextCursor a24
  storeU64 arr 200 a25
  let a26 ← AccountView.nextCursor a25
  storeU64 arr 208 a26
  SolanaM.require ((← rawLoadU8 a0) == ABI.nonDupMarker &&
    (← rawLoadU8 a1) == ABI.nonDupMarker &&
    (← rawLoadU8 a2) == ABI.nonDupMarker &&
    (← rawLoadU8 a3) == ABI.nonDupMarker &&
    (← rawLoadU8 a4) == ABI.nonDupMarker &&
    (← rawLoadU8 a5) == ABI.nonDupMarker &&
    (← rawLoadU8 a6) == ABI.nonDupMarker &&
    (← rawLoadU8 a7) == ABI.nonDupMarker &&
    (← rawLoadU8 a8) == ABI.nonDupMarker &&
    (← rawLoadU8 a9) == ABI.nonDupMarker &&
    (← rawLoadU8 a10) == ABI.nonDupMarker &&
    (← rawLoadU8 a11) == ABI.nonDupMarker &&
    (← rawLoadU8 a12) == ABI.nonDupMarker &&
    (← rawLoadU8 a13) == ABI.nonDupMarker &&
    (← rawLoadU8 a14) == ABI.nonDupMarker &&
    (← rawLoadU8 a15) == ABI.nonDupMarker &&
    (← rawLoadU8 a16) == ABI.nonDupMarker &&
    (← rawLoadU8 a17) == ABI.nonDupMarker &&
    (← rawLoadU8 a18) == ABI.nonDupMarker &&
    (← rawLoadU8 a19) == ABI.nonDupMarker &&
    (← rawLoadU8 a20) == ABI.nonDupMarker &&
    (← rawLoadU8 a21) == ABI.nonDupMarker &&
    (← rawLoadU8 a22) == ABI.nonDupMarker &&
    (← rawLoadU8 a23) == ABI.nonDupMarker &&
    (← rawLoadU8 a24) == ABI.nonDupMarker &&
    (← rawLoadU8 a25) == ABI.nonDupMarker &&
    (← rawLoadU8 a26) == ABI.nonDupMarker) badAccount

/-- Collects exactly 8 accounts into `arr + 8 i`, straight-line so the compiler sees every account
    pointer, and refuses duplicate entries. -/
@[noinline] private def collect8 (a0 arr : Ptr) : SolanaM Unit := do
  storeU64 arr 0 a0
  let a1 ← AccountView.nextCursor a0
  storeU64 arr 8 a1
  let a2 ← AccountView.nextCursor a1
  storeU64 arr 16 a2
  let a3 ← AccountView.nextCursor a2
  storeU64 arr 24 a3
  let a4 ← AccountView.nextCursor a3
  storeU64 arr 32 a4
  let a5 ← AccountView.nextCursor a4
  storeU64 arr 40 a5
  let a6 ← AccountView.nextCursor a5
  storeU64 arr 48 a6
  let a7 ← AccountView.nextCursor a6
  storeU64 arr 56 a7
  SolanaM.require ((← rawLoadU8 a0) == ABI.nonDupMarker &&
    (← rawLoadU8 a1) == ABI.nonDupMarker &&
    (← rawLoadU8 a2) == ABI.nonDupMarker &&
    (← rawLoadU8 a3) == ABI.nonDupMarker &&
    (← rawLoadU8 a4) == ABI.nonDupMarker &&
    (← rawLoadU8 a5) == ABI.nonDupMarker &&
    (← rawLoadU8 a6) == ABI.nonDupMarker &&
    (← rawLoadU8 a7) == ABI.nonDupMarker) badAccount

/-- One account: refuses a duplicate entry. -/
@[noinline] private def collect1 (a0 arr : Ptr) : SolanaM Unit := do
  storeU64 arr 0 a0
  SolanaM.require ((← rawLoadU8 a0) == ABI.nonDupMarker) badAccount

/-- Curve state owned by this program, writable, with the curve magic. Returns its data pointer. -/
@[noinline] private def loadCurve (curve : AccountView) (program : Ptr) : SolanaM Ptr := do
  SolanaM.require ((← AccountView.isWritable curve) && (← pubkeyEq (AccountView.ownerPtr curve) program) &&
    (← AccountView.dataLen curve) == CURVE_SIZE) badAccount
  let c := AccountView.dataPtr curve
  SolanaM.require ((← loadU64 c OFF_MAGIC) == CURVE_MAGIC) badAccount
  return c

/-! ### Price evidence -/

/-- One FEED evidence record (layout `sources/feed/Feed.lean` RecOff: 0 magic, 8 mint, 40 venue id u64,
    112 price E6, 136 Mainnet observation unix time, 144 Devnet slot the publisher signed): owned by FEED (which
    writes only Ed25519-signed observations of a registered venue, quote token and cluster), bound to the curve's
    mint, a nonzero venue, a positive price, a signed Devnet slot at most `EVIDENCE_MAX_AGE_SLOTS` before
    `slotNow`, and a Mainnet observation at most `EVIDENCE_MAX_OBSERVATION_AGE_SECONDS` old and at most
    `EVIDENCE_MAX_CLOCK_SKEW_SECONDS` ahead of `ts`. Returns the price (E6). -/
@[noinline] private def evidencePrice (c : Ptr) (ev : AccountView) (slotNow ts : UInt64) : SolanaM UInt64 := do
  SolanaM.require (← keyIs (AccountView.ownerPtr ev) FEED_W0 FEED_W1 FEED_W2 FEED_W3) badEvidence
  SolanaM.require ((← AccountView.dataLen ev) == EVIDENCE_SIZE) badEvidence
  let d := AccountView.dataPtr ev
  SolanaM.require ((← loadU64 d 0) == EVIDENCE_MAGIC) badEvidence
  SolanaM.require (← pubkeyEq (d + 8) (c + OFF_MINT)) badEvidence
  SolanaM.require ((← loadU64 d 40) != 0) badEvidence
  let price ← loadU64 d 112
  let observed ← loadU64 d 136
  let signed ← loadU64 d 144
  SolanaM.require (price > 0 && price <= UPSTREAM_MAX_PRICE) badEvidence
  SolanaM.require (signed <= slotNow && slotNow - signed <= EVIDENCE_MAX_AGE_SLOTS) staleEvidence
  SolanaM.require ((observed >>> 63) == 0 && observed <= ts + EVIDENCE_MAX_CLOCK_SKEW_SECONDS &&
    (observed > ts || ts - observed <= EVIDENCE_MAX_OBSERVATION_AGE_SECONDS)) staleEvidence
  return price

/-- `a` and `b` agree within `PRICE_AGREEMENT_BPS` of the lower one. -/
@[noinline] private def requireAgreement (a b : UInt64) : SolanaM Unit := do
  let lo := min a b
  let hi := max a b
  let band ← mulDiv64 lo PRICE_AGREEMENT_BPS BPS
  SolanaM.require (hi - lo <= band) priceDisagrees

/-- The market feed: FEED-owned PythV2 layout, full verification, exponent -6, `feed_id` = the curve's mint,
    published at most `MATCHER_MAX_FEED_AGE_SECONDS` ago. Returns its price (E6). -/
@[noinline] private def marketFeedPrice (c : Ptr) (feed : AccountView) (slotNow ts : UInt64) : SolanaM UInt64 := do
  SolanaM.require (← keyIs (AccountView.ownerPtr feed) FEED_W0 FEED_W1 FEED_W2 FEED_W3) badEvidence
  SolanaM.require ((← AccountView.dataLen feed) >= PYTH_MIN_SIZE) badEvidence
  let d := AccountView.dataPtr feed
  SolanaM.require ((← loadU64 d 0) == PYTH_DISC && (← loadU8 d 40) == 1 &&
    (← loadU32 d 89) == PYTH_EXPO_E6) badEvidence
  SolanaM.require (← pubkeyEq (d + 41) (c + OFF_MINT)) badEvidence
  let price ← loadU64 d 73
  let conf ← loadU64 d 81
  let published ← loadU64 d 93
  let posted ← loadU64 d 125
  SolanaM.require (price > 0 && price <= UPSTREAM_MAX_PRICE) badEvidence
  -- The feed must be usable on the next Adapter crank and matcher quote: confidence within both bounds.
  let adapterBand ← mulDiv64 price ADAPTER_MAX_CONF_BPS BPS
  let matcherBand ← mulDiv64 price MATCHER_MAX_CONF_BPS BPS
  SolanaM.require (conf <= adapterBand && conf <= matcherBand) badEvidence
  -- publish_time is FEED's older Mainnet observation time: up to the clock skew ahead, as upstream accepts.
  SolanaM.require ((published >>> 63) == 0 && published <= ts + EVIDENCE_MAX_CLOCK_SKEW_SECONDS &&
    (published > ts || ts - published <= MATCHER_MAX_FEED_AGE_SECONDS) && posted <= slotNow) staleEvidence
  return price

/-- FEED market feed with its source binding (sources/feed/Feed.lean FeedSrc): 216 bytes, record keys at 136
    and 168, their Mainnet observation times at 200 and 208. -/
abbrev FEED_AGGREGATE_SIZE : UInt64 := 216

/-- The market feed is the aggregate of exactly these two records as they stand now: FEED recorded their keys
    (in either order) and the observation times it read from them, and those times still match the records. A
    record updated after the aggregate (for example to a wide or disagreeing observation) no longer matches. -/
@[noinline] private def requireAggregateOf (feed evA evB : AccountView) : SolanaM Unit := do
  SolanaM.require ((← AccountView.dataLen feed) == FEED_AGGREGATE_SIZE) badEvidence
  let f := AccountView.dataPtr feed
  let a := AccountView.keyPtr evA
  let b := AccountView.keyPtr evB
  let ta ← loadU64 (AccountView.dataPtr evA) 136
  let tb ← loadU64 (AccountView.dataPtr evB) 136
  let fa ← loadU64 f 200
  let fb ← loadU64 f 208
  let directKeys := (← pubkeyEq (f + 136) a) && (← pubkeyEq (f + 168) b)
  let swappedKeys := (← pubkeyEq (f + 136) b) && (← pubkeyEq (f + 168) a)
  SolanaM.require ((directKeys && fa == ta && fb == tb) || (swappedKeys && fa == tb && fb == ta)) badEvidence

/-- THE price-evidence check. Fresh, authenticated (FEED-owned) observations from two
    distinct venues that agree, and a fresh market feed that agrees with their mean. Returns the mean (E6).
    A change of evidence format touches only this function and the three helpers above. -/
@[noinline] private def checkPriceEvidence (c : Ptr) (evA evB feed : AccountView) : SolanaM UInt64 := do
  let slotNow ← nowSlot
  let ts ← nowTs
  let pa ← evidencePrice c evA slotNow ts
  let pb ← evidencePrice c evB slotNow ts
  SolanaM.require ((← loadU64 (AccountView.dataPtr evA) 40) != (← loadU64 (AccountView.dataPtr evB) 40)) sameVenue
  requireAgreement pa pb
  let lo := min pa pb
  let mean := lo + (max pa pb - lo) / 2
  let pf ← marketFeedPrice c feed slotNow ts
  requireAggregateOf feed evA evB
  requireAgreement mean pf
  return mean

/-! ### Open (op 0) -/

/-- Accounts: 0 payer (W,S), 1 curve (W), 2 share mint (W), 3 escrow (W), 4 quote mint, 5 Token, 6 System,
    7 Rent sysvar. Data: `[0, mint:32]`. -/
@[noinline] private def handleOpen (arr data program : Ptr) : SolanaM Unit := do
  let payer ← loadU64 arr 0
  let curve ← loadU64 arr 8
  let shares ← loadU64 arr 16
  let escrow ← loadU64 arr 24
  let quote ← loadU64 arr 32
  let tokProg ← loadU64 arr 40
  let sysProg ← loadU64 arr 48
  let rent ← loadU64 arr 56
  SolanaM.require ((← AccountView.isSigner payer) && (← AccountView.isWritable payer)) Err.missingRequiredSignature
  requireTokenProgram tokProg
  checkSystemProg sysProg
  requireKey quote QUOTE_MINT_W0 QUOTE_MINT_W1 QUOTE_MINT_W2 QUOTE_MINT_W3
  SolanaM.require (← keyIs (AccountView.ownerPtr quote) TOKEN_PROG_W0 TOKEN_PROG_W1 TOKEN_PROG_W2 TOKEN_PROG_W3) badAccount
  SolanaM.require ((← AccountView.dataLen quote) == SIZE_MINT && (← AccountView.readDataU8 quote 45) == 1 &&
    (← AccountView.readDataU8 quote 44) == QUOTE_DECIMALS_U8) badAccount
  let mintKey := data + 1
  let curveBump ← requirePda curve TAG_CURVE mintKey program
  let curveKey := AccountView.keyPtr curve
  let sharesBump ← requirePda shares TAG_SHARES curveKey program
  let escrowBump ← requirePda escrow TAG_ESCROW curveKey program
  -- One curve per mint per generation: the canonical address must still be empty.
  createPda payer curve sysProg rent program CURVE_SIZE TAG_CURVE mintKey curveBump
  createPda payer shares sysProg rent (AccountView.keyPtr tokProg) SIZE_MINT TAG_SHARES curveKey sharesBump
  cpiInitMint tokProg shares curveKey SHARE_DECIMALS_U8
  createPda payer escrow sysProg rent (AccountView.keyPtr tokProg) SIZE_TOKEN TAG_ESCROW curveKey escrowBump
  tokenInitializeAccount3 tokProg escrow quote curveKey
  let c := AccountView.dataPtr curve
  zeroWords c 0 (CURVE_SIZE >>> 3)
  storeU64 c OFF_MAGIC CURVE_MAGIC
  storeU8 c OFF_PHASE PHASE_OPEN
  storeU8 c OFF_BUMP curveBump
  pubkeyCopy (c + OFF_MINT) mintKey
  pubkeyCopy (c + OFF_SHARES) (AccountView.keyPtr shares)
  pubkeyCopy (c + OFF_ESCROW) (AccountView.keyPtr escrow)
  storeU64 c OFF_VQUOTE VIRTUAL_QUOTE
  storeU64 c OFF_VSHARES VIRTUAL_SHARES

/-! ### Buy and Sell (ops 1 and 3; 2 and 4 are unassigned because this generation has no locked lots) -/

/-- Shared trade accounts: share mint, quote mint, escrow, treasury and Token against the curve. -/
@[noinline] private def checkTradeAccounts (c : Ptr) (shares quote escrow treasury tokProg : AccountView) :
    SolanaM Unit := do
  requireTokenProgram tokProg
  sameKey shares (c + OFF_SHARES)
  sameKey escrow (c + OFF_ESCROW)
  requireKey quote QUOTE_MINT_W0 QUOTE_MINT_W1 QUOTE_MINT_W2 QUOTE_MINT_W3
  requireTokenAccount treasury (AccountView.keyPtr quote)
  SolanaM.require (← keyIs (AccountView.dataPtr treasury + 32)
    TREASURY_OWNER_W0 TREASURY_OWNER_W1 TREASURY_OWNER_W2 TREASURY_OWNER_W3) badAccount

@[noinline] private def freeze (c : Ptr) (ts : UInt64) : SolanaM Unit := do
  storeU8 c OFF_PHASE PHASE_FROZEN
  storeU64 c OFF_FROZEN_AT ts

/-- The purchase shared by all buy forms. Accounts: 0 buyer (S), 1 curve (W), 2 share mint (W), 3 buyer
    shares (W), 4 quote mint, 5 escrow (W), 6 buyer quote (W), 7 treasury quote (W), 8 Token. Data:
    `[op, amount:u64, minimumShares:u64]`. Mints the shares into `dest`. Returns the shares minted.
    Freezing is decided by the caller. -/
@[noinline] private def buyCore (arr data program : Ptr) (dest : AccountView) : SolanaM UInt64 := do
  let buyer ← loadU64 arr 0
  let curve ← loadU64 arr 8
  let shares ← loadU64 arr 16
  let quote ← loadU64 arr 32
  let escrow ← loadU64 arr 40
  let buyerQuote ← loadU64 arr 48
  let treasury ← loadU64 arr 56
  let tokProg ← loadU64 arr 64
  SolanaM.require (← AccountView.isSigner buyer) Err.missingRequiredSignature
  let c ← loadCurve curve program
  checkTradeAccounts c shares quote escrow treasury tokProg
  SolanaM.require ((← loadU8 c OFF_PHASE) == PHASE_OPEN) badState
  let reserve ← loadU64 c OFF_RESERVE
  SolanaM.require (reserve < TARGET_NET) badState
  let amount ← loadU64 data 1
  let minimum ← loadU64 data 9
  let budget ← mulDiv64 amount BPS (BPS + CURVE_FEE_BPS)
  -- The purchase that reaches the target is capped at the remaining amount.
  let spend := min budget (TARGET_NET - reserve)
  SolanaM.require (spend > 0) badAmount
  let vq ← loadU64 c OFF_VQUOTE
  let vs ← loadU64 c OFF_VSHARES
  let nextQuote ← checkedAdd64 vq spend
  let output ← mulDiv64 spend vs nextQuote
  SolanaM.require (output > 0 && output < vs && output >= minimum) slippage
  let fee ← mulDiv64Ceil spend CURVE_FEE_BPS BPS
  SolanaM.require ((← checkedAdd64 spend fee) <= amount) badAmount
  let escrowBefore ← AccountView.readDataU64 escrow 64
  let supplyBefore ← AccountView.readDataU64 shares 36
  SolanaM.require (escrowBefore >= reserve) badAccounting
  transferBySigner tokProg buyerQuote quote escrow buyer spend QUOTE_DECIMALS_U8
  -- spend > 0, so the rounded-up fee is at least one atom.
  transferBySigner tokProg buyerQuote quote treasury buyer fee QUOTE_DECIMALS_U8
  mintByCurve tokProg shares dest curve c output
  SolanaM.require ((← AccountView.readDataU64 escrow 64) == escrowBefore + spend &&
    (← AccountView.readDataU64 shares 36) == supplyBefore + output) badAccounting
  let newReserve := reserve + spend
  storeU64 c OFF_VQUOTE nextQuote
  storeU64 c OFF_VSHARES (vs - output)
  storeU64 c OFF_RESERVE newReserve
  return output

/-- At the target the curve freezes, except after a reopen: then only a buy carrying valid evidence
    (`handleBuyWithEvidence`) freezes it again. -/
@[noinline] private def freezeUnlessReopened (c : Ptr) : SolanaM Unit := do
  if (← loadU8 c OFF_REOPENED) == 0 then
    let ts ← nowTs
    freeze c ts

/-- Op 1 with 9 accounts: flexible buy into the buyer's share account (account 3). -/
@[noinline] private def handleBuy (arr data program : Ptr) : SolanaM Unit := do
  let _ ← buyCore arr data program (← loadU64 arr 24)
  let c := AccountView.dataPtr (← loadU64 arr 8)
  if (← loadU64 c OFF_RESERVE) == TARGET_NET then freezeUnlessReopened c

/-- Op 1 with 12 accounts: the buy that reaches the target after a reopen, carrying 9 evidence A,
    10 evidence B, 11 market feed; valid evidence freezes the curve again. -/
@[noinline] private def handleBuyWithEvidence (arr data program : Ptr) : SolanaM Unit := do
  let _ ← buyCore arr data program (← loadU64 arr 24)
  let c := AccountView.dataPtr (← loadU64 arr 8)
  SolanaM.require ((← loadU64 c OFF_RESERVE) == TARGET_NET && (← loadU8 c OFF_REOPENED) == 1) badAccount
  let _ ← checkPriceEvidence c (← loadU64 arr 72) (← loadU64 arr 80) (← loadU64 arr 88)
  let ts ← nowTs
  freeze c ts

/-- Accounts as Buy without evidence. Data: `[3, shares:u64, minimumQuote:u64, flags:u8]` (bit 0: accept a zero payout). -/
@[noinline] private def handleSell (arr data program : Ptr) : SolanaM Unit := do
  let seller ← loadU64 arr 0
  let curve ← loadU64 arr 8
  let shares ← loadU64 arr 16
  let sellerShares ← loadU64 arr 24
  let quote ← loadU64 arr 32
  let escrow ← loadU64 arr 40
  let sellerQuote ← loadU64 arr 48
  let treasury ← loadU64 arr 56
  let tokProg ← loadU64 arr 64
  SolanaM.require (← AccountView.isSigner seller) Err.missingRequiredSignature
  let c ← loadCurve curve program
  checkTradeAccounts c shares quote escrow treasury tokProg
  SolanaM.require ((← loadU8 c OFF_PHASE) == PHASE_OPEN) badState
  let amount ← loadU64 data 1
  let minimum ← loadU64 data 9
  let reserve ← loadU64 c OFF_RESERVE
  let supply ← AccountView.readDataU64 shares 36
  SolanaM.require (amount > 0 && amount <= supply) badAmount
  let vq ← loadU64 c OFF_VQUOTE
  let vs ← loadU64 c OFF_VSHARES
  -- The last outstanding share takes the whole reserve, so no reserve is stranded.
  let output ← if amount == supply then pure reserve else mulDiv64 amount vq (← checkedAdd64 vs amount)
  SolanaM.require (output <= reserve && output <= vq) badAccounting
  let nominalFee ← mulDiv64Ceil output CURVE_FEE_BPS BPS
  let fee := if output > 0 then min nominalFee (output - 1) else 0
  let net := output - fee
  -- Dust rule: a zero net payout is refused unless the seller sets flag bit 0 (shares burned for nothing).
  let flags ← loadU8 data 17
  SolanaM.require (flags <= CLAIM_FLAG_ACCEPT_ZERO) badAmount
  SolanaM.require (net > 0 || flags == CLAIM_FLAG_ACCEPT_ZERO) dust
  SolanaM.require (net >= minimum) slippage
  let escrowBefore ← AccountView.readDataU64 escrow 64
  SolanaM.require (escrowBefore >= reserve) badAccounting
  let bump ← loadU8 c OFF_BUMP
  tokenBurn tokProg sellerShares shares seller amount
  if net > 0 then
    transferByCurve tokProg escrow quote sellerQuote curve c net QUOTE_DECIMALS_U8
  if fee > 0 then
    transferByCurve tokProg escrow quote treasury curve c fee QUOTE_DECIMALS_U8
  SolanaM.require ((← AccountView.readDataU64 escrow 64) == escrowBefore - output &&
    (← AccountView.readDataU64 shares 36) == supply - amount) badAccounting
  storeU64 c OFF_RESERVE (reserve - output)
  storeU64 c OFF_VQUOTE (vq - output)
  storeU64 c OFF_VSHARES (← checkedAdd64 vs amount)

/-! ### Reopen (op 5) -/

/-- Accounts: 0 curve (W). Permissionless; moves no funds. -/
@[noinline] private def handleReopen (arr program : Ptr) : SolanaM Unit := do
  let c ← loadCurve (← loadU64 arr 0) program
  SolanaM.require ((← loadU8 c OFF_PHASE) == PHASE_FROZEN) badState
  let ts ← nowTs
  SolanaM.require (ts >= (← checkedAdd64 (← loadU64 c OFF_FROZEN_AT) REOPEN_DELAY_SECONDS)) tooEarly
  storeU8 c OFF_PHASE PHASE_OPEN
  storeU8 c OFF_REOPENED 1
  storeU64 c OFF_FROZEN_AT 0

/-! ### Graduate (op 6): CPIs against the unmodified upstream programs

  Account array indices: 0 payer, 1 curve, 2 System, 3 Token, 4 Core, 5 Adapter, 6 Vault, 7 Matcher,
  8 quote mint, 9 escrow, 10 share mint, 11 dex, 12 dex vault, 13 market, 14 oracle authority,
  15 adapter state, 16 vault, 17 portfolio, 18 vault authority, 19 vault fee account, 20 matcher context,
  21 vault receipt, 22 market feed, 23 evidence A, 24 evidence B, 25 Rent sysvar, 26 fee-splitter escrow. -/

/-- Core op 2 CreateMarket (Core/SimpleOps.lean:67): dex, market, quote mint, oracle authority; 121 bytes. -/
@[noinline] private def cpiCreateMarket (arr : Ptr) (price maxOi : UInt64) : SolanaM UInt8 := do
  let core ← loadU64 arr 32
  let quote ← loadU64 arr 64
  let dex ← loadU64 arr 88
  let market ← loadU64 arr 104
  let oracle ← loadU64 arr 112
  let buf ← stackAlloc 464
  let metas := buf + 40
  let infos := buf + 104
  let data := buf + 328
  writeMeta metas dex 1 0
  writeMeta (metas + 16) market 1 0
  writeMeta (metas + 32) quote 0 0
  writeMeta (metas + 48) oracle 0 0
  writeAccountInfo infos dex
  writeAccountInfo (infos + 56) market
  writeAccountInfo (infos + 112) quote
  writeAccountInfo (infos + 168) oracle
  storeU8 data 0 2
  storeU64 data 1 price
  storeU64 data 9 MARKET_IM_BPS
  storeU64 data 17 MARKET_MM_BPS
  storeU64 data 25 MARKET_LIQ_FEE_BPS
  storeU64 data 33 MARKET_TRADE_FEE_BPS
  storeU64 data 41 MARKET_MAX_MOVE_BPS
  storeU64 data 49 maxOi
  storeU64 data 57 MARKET_EXIT_WINDOW_SLOTS
  storeU64 data 65 MARKET_MAX_STALENESS_SLOTS
  storeU64 data 73 MARKET_MIN_MM
  let splitBump ← rewardRecipient market (← loadU64 arr 128) (data + 81)
  storeU64 data 113 MARKET_FUNDING_CFG
  writeInstruction buf (AccountView.keyPtr core) metas 4 data 121
  let rc ← sysInvokeSignedC buf infos 4 0 0
  SolanaM.require (rc == 0) rc
  return splitBump

/-- Adapter op 0 InitAdapter (OracleAdapter.lean:545): adapter state (W,S), admin (unused, the payer), Core,
    market, feed; PythV2 feed pinned to `feed_id` = mint. 60 bytes. -/
@[noinline] private def cpiInitAdapter (arr c : Ptr) (oracleBump adapterBump : UInt8) : SolanaM Unit := do
  let payer ← loadU64 arr 0
  let curve ← loadU64 arr 8
  let core ← loadU64 arr 32
  let adapterProg ← loadU64 arr 40
  let market ← loadU64 arr 104
  let adapter ← loadU64 arr 120
  let feed ← loadU64 arr 176
  let buf ← stackAlloc 544
  let metas := buf + 40
  let infos := buf + 120
  let data := buf + 400
  let s := buf + 464
  writeMeta metas adapter 1 1
  writeMeta (metas + 16) payer 0 0
  writeMeta (metas + 32) core 0 0
  writeMeta (metas + 48) market 0 0
  writeMeta (metas + 64) feed 0 0
  writeAccountInfo infos adapter
  writeAccountInfo (infos + 56) payer
  writeAccountInfo (infos + 112) core
  writeAccountInfo (infos + 168) market
  writeAccountInfo (infos + 224) feed
  storeU8 data 0 0
  storeU8 data 1 oracleBump
  storeU8 data 2 FEED_PYTH_V2
  storeU8 data 3 0
  storeU64 data 4 ADAPTER_MAX_FEED_AGE_SECONDS
  storeU64 data 12 ADAPTER_MAX_CONF_BPS
  storeU64 data 20 ADAPTER_FUNDING_BPS_PER_STEP
  pubkeyCopy (data + 28) (c + OFF_MINT)
  writeSigner s (s + 56) TAG_ADAPTER (AccountView.keyPtr curve) adapterBump
  writeInstruction buf (AccountView.keyPtr adapterProg) metas 5 data 60
  let rc ← sysInvokeSignedC buf infos 5 (s + 56) 1
  SolanaM.require (rc == 0) rc

/-- Vault op 0 InitVault (PercolatorVault.lean:1100): vault (W,S), payer, dex (W), portfolio (W), vault
    authority, vault fee account, Core, Matcher program; one allowed market, no withdraw delay. 36 bytes. -/
@[noinline] private def cpiInitVault (arr : Ptr) (vaultAuthBump vaultBump : UInt8) (marketId : UInt64) :
    SolanaM Unit := do
  let payer ← loadU64 arr 0
  let curve ← loadU64 arr 8
  let core ← loadU64 arr 32
  let vaultProg ← loadU64 arr 48
  let matcherProg ← loadU64 arr 56
  let dex ← loadU64 arr 88
  let vault ← loadU64 arr 128
  let portfolio ← loadU64 arr 136
  let vaultAuth ← loadU64 arr 144
  let vaultFee ← loadU64 arr 152
  let buf ← stackAlloc 744
  let metas := buf + 40
  let infos := buf + 168
  let data := buf + 616
  let s := buf + 664
  writeMeta metas vault 1 1
  writeMeta (metas + 16) payer 0 0
  writeMeta (metas + 32) dex 1 0
  writeMeta (metas + 48) portfolio 1 0
  writeMeta (metas + 64) vaultAuth 0 0
  writeMeta (metas + 80) vaultFee 0 0
  writeMeta (metas + 96) core 0 0
  writeMeta (metas + 112) matcherProg 0 0
  writeAccountInfo infos vault
  writeAccountInfo (infos + 56) payer
  writeAccountInfo (infos + 112) dex
  writeAccountInfo (infos + 168) portfolio
  writeAccountInfo (infos + 224) vaultAuth
  writeAccountInfo (infos + 280) vaultFee
  writeAccountInfo (infos + 336) core
  writeAccountInfo (infos + 392) matcherProg
  storeU8 data 0 0
  storeU8 data 1 vaultAuthBump
  storeU8 data 2 1
  storeU8 data 3 0
  storeU64 data 4 VAULT_LOCKUP_SLOTS
  storeU64 data 12 VAULT_DEPOSIT_CAP
  storeU64 data 20 VAULT_MIN_DEPOSIT
  storeU64 data 28 marketId
  storeU64 data 36 VAULT_WITHDRAW_DELAY_SLOTS
  writeSigner s (s + 56) TAG_VAULT (AccountView.keyPtr curve) vaultBump
  writeInstruction buf (AccountView.keyPtr vaultProg) metas 8 data 44
  let rc ← sysInvokeSignedC buf infos 8 (s + 56) 1
  SolanaM.require (rc == 0) rc

/-- Vault op 2 DepositVault (PercolatorVault.lean:1246), flat vault: vault (W), receipt (W,S), depositor =
    curve (S), escrow (W), dex (W), portfolio (W), quote mint, dex vault (W), Token, Core. `[2, amount]`. -/
@[noinline] private def cpiDeposit (arr c : Ptr) (amount : UInt64) (receiptBump : UInt8) : SolanaM Unit := do
  let curve ← loadU64 arr 8
  let tokProg ← loadU64 arr 24
  let core ← loadU64 arr 32
  let vaultProg ← loadU64 arr 48
  let quote ← loadU64 arr 64
  let escrow ← loadU64 arr 72
  let dex ← loadU64 arr 88
  let dexVault ← loadU64 arr 96
  let vault ← loadU64 arr 128
  let portfolio ← loadU64 arr 136
  let receipt ← loadU64 arr 168
  let buf ← stackAlloc 936
  let metas := buf + 40
  let infos := buf + 200
  let data := buf + 760
  let s1 := buf + 776
  let s2 := buf + 832
  let entries := buf + 888
  writeMeta metas vault 1 0
  writeMeta (metas + 16) receipt 1 1
  writeMeta (metas + 32) curve 0 1
  writeMeta (metas + 48) escrow 1 0
  writeMeta (metas + 64) dex 1 0
  writeMeta (metas + 80) portfolio 1 0
  writeMeta (metas + 96) quote 0 0
  writeMeta (metas + 112) dexVault 1 0
  writeMeta (metas + 128) tokProg 0 0
  writeMeta (metas + 144) core 0 0
  writeAccountInfo infos vault
  writeAccountInfo (infos + 56) receipt
  writeAccountInfo (infos + 112) curve
  writeAccountInfo (infos + 168) escrow
  writeAccountInfo (infos + 224) dex
  writeAccountInfo (infos + 280) portfolio
  writeAccountInfo (infos + 336) quote
  writeAccountInfo (infos + 392) dexVault
  writeAccountInfo (infos + 448) tokProg
  writeAccountInfo (infos + 504) core
  storeU8 data 0 2
  storeU64 data 1 amount
  writeSigner s1 entries TAG_RECEIPT (AccountView.keyPtr curve) receiptBump
  writeSigner s2 (entries + 16) TAG_CURVE (c + OFF_MINT) (← loadU8 c OFF_BUMP)
  writeInstruction buf (AccountView.keyPtr vaultProg) metas 10 data 9
  let rc ← sysInvokeSignedC buf infos 10 entries 2
  SolanaM.require (rc == 0) rc

/-- Matcher op 0 InitOracleAmm: context (W,S), LP portfolio, Core, then feed, market, adapter for the one
    market; 144 bytes; caps derived from the evidence price. -/
@[noinline] private def cpiInitMatcher (arr c : Ptr) (marketId maxInventory maxFill : UInt64) (ctxBump : UInt8) :
    SolanaM Unit := do
  let curve ← loadU64 arr 8
  let core ← loadU64 arr 32
  let matcherProg ← loadU64 arr 56
  let market ← loadU64 arr 104
  let adapter ← loadU64 arr 120
  let portfolio ← loadU64 arr 136
  let ctx ← loadU64 arr 160
  let feed ← loadU64 arr 176
  let buf ← stackAlloc 696
  let metas := buf + 40
  let infos := buf + 136
  let data := buf + 472
  let s := buf + 616
  writeMeta metas ctx 1 1
  writeMeta (metas + 16) portfolio 0 0
  writeMeta (metas + 32) core 0 0
  writeMeta (metas + 48) feed 0 0
  writeMeta (metas + 64) market 0 0
  writeMeta (metas + 80) adapter 0 0
  writeAccountInfo infos ctx
  writeAccountInfo (infos + 56) portfolio
  writeAccountInfo (infos + 112) core
  writeAccountInfo (infos + 168) feed
  writeAccountInfo (infos + 224) market
  writeAccountInfo (infos + 280) adapter
  storeU64 data 0 0
  storeU64 data 8 0
  storeU64 data 16 0
  storeU64 data 24 0
  storeU64 data 32 0
  storeU64 data 40 0
  storeU64 data 48 0
  storeU64 data 56 0
  storeU64 data 64 0
  storeU64 data 72 0
  storeU64 data 80 0
  storeU64 data 88 0
  storeU64 data 96 0
  storeU64 data 104 0
  storeU64 data 112 0
  storeU64 data 120 0
  storeU64 data 128 0
  storeU64 data 136 0
  storeU8 data 2 1
  storeU64 data 4 MATCHER_BASE_SPREAD_BPS
  storeU64 data 12 MATCHER_REDUCE_SPREAD_BPS
  storeU64 data 20 MATCHER_MAX_SKEW_BPS
  storeU64 data 28 MATCHER_IMPACT_BPS
  storeU64 data 36 MATCHER_CONF_MULT_BPS
  storeU64 data 44 MATCHER_MAX_UTIL_BPS
  storeU8 data 1 MATCHER_PAUSED_U8
  storeU16 data 52 MATCHER_CROSS_BETA_BPS_U16
  storeU16 data 54 MATCHER_TOXIC_FLOW_MAX_BPS_U16
  storeU16 data 56 MATCHER_BASIS_SURCHARGE_BPS_U16
  storeU16 data 58 MATCHER_QUAD_IMPACT_BPS_U16
  storeU16 data 60 MATCHER_VOL_MULT_BPS_U16
  storeU16 data 62 MATCHER_EWMA_DECAY_SLOTS_U16
  storeU8 data 66 MATCHER_CORR_GROUP_U8
  storeU8 data 64 FEED_PYTH_V2
  storeU8 data 65 1
  storeU64 data 72 marketId
  storeU64 data 80 maxInventory
  storeU64 data 88 maxFill
  storeU64 data 96 MATCHER_MAX_FEED_AGE_SECONDS
  storeU64 data 104 MATCHER_MAX_CONF_BPS
  pubkeyCopy (data + 112) (c + OFF_MINT)
  writeSigner s (s + 56) TAG_MATCHER (AccountView.keyPtr curve) ctxBump
  writeInstruction buf (AccountView.keyPtr matcherProg) metas 6 data 144
  let rc ← sysInvokeSignedC buf infos 6 (s + 56) 1
  SolanaM.require (rc == 0) rc

/-- Vault op 1 SetVaultMatcher (PercolatorVault.lean:1170): vault (W,S), payer, portfolio (W), vault
    authority, Core, matcher context. `[1]`. -/
@[noinline] private def cpiSetMatcher (arr : Ptr) (vaultBump : UInt8) : SolanaM Unit := do
  let payer ← loadU64 arr 0
  let curve ← loadU64 arr 8
  let core ← loadU64 arr 32
  let vaultProg ← loadU64 arr 48
  let vault ← loadU64 arr 128
  let portfolio ← loadU64 arr 136
  let vaultAuth ← loadU64 arr 144
  let ctx ← loadU64 arr 160
  let buf ← stackAlloc 560
  let metas := buf + 40
  let infos := buf + 136
  let data := buf + 472
  let s := buf + 480
  writeMeta metas vault 1 1
  writeMeta (metas + 16) payer 0 0
  writeMeta (metas + 32) portfolio 1 0
  writeMeta (metas + 48) vaultAuth 0 0
  writeMeta (metas + 64) core 0 0
  writeMeta (metas + 80) ctx 0 0
  writeAccountInfo infos vault
  writeAccountInfo (infos + 56) payer
  writeAccountInfo (infos + 112) portfolio
  writeAccountInfo (infos + 168) vaultAuth
  writeAccountInfo (infos + 224) core
  writeAccountInfo (infos + 280) ctx
  storeU8 data 0 1
  writeSigner s (s + 56) TAG_VAULT (AccountView.keyPtr curve) vaultBump
  writeInstruction buf (AccountView.keyPtr vaultProg) metas 6 data 1
  let rc ← sysInvokeSignedC buf infos 6 (s + 56) 1
  SolanaM.require (rc == 0) rc

/-- Binds every Graduate account that is not created here: programs, pinned identities and curve accounts. -/
@[noinline] private def checkGraduateBindings (arr c : Ptr) : SolanaM Unit := do
  checkSystemProg (← loadU64 arr 16)
  requireTokenProgram (← loadU64 arr 24)
  requireProgram (← loadU64 arr 32) CORE_W0 CORE_W1 CORE_W2 CORE_W3
  requireProgram (← loadU64 arr 40) ADAPTER_W0 ADAPTER_W1 ADAPTER_W2 ADAPTER_W3
  requireProgram (← loadU64 arr 48) VAULT_W0 VAULT_W1 VAULT_W2 VAULT_W3
  requireProgram (← loadU64 arr 56) MATCHER_W0 MATCHER_W1 MATCHER_W2 MATCHER_W3
  requireKey (← loadU64 arr 64) QUOTE_MINT_W0 QUOTE_MINT_W1 QUOTE_MINT_W2 QUOTE_MINT_W3
  sameKey (← loadU64 arr 72) (c + OFF_ESCROW)
  sameKey (← loadU64 arr 80) (c + OFF_SHARES)
  requireKey (← loadU64 arr 88) DEX_W0 DEX_W1 DEX_W2 DEX_W3

/-- Creates the seven migration accounts at canonical PDAs and initializes the vault fee account. The bumps
    that later CPIs sign with (adapter, vault, matcher context, receipt) are derived by the caller. -/
@[noinline] private def createMigrationAccounts (arr program : Ptr) (bAdapter bVault bCtx bReceipt : UInt8) :
    SolanaM Unit := do
  let payer ← loadU64 arr 0
  let curve ← loadU64 arr 8
  let sysProg ← loadU64 arr 16
  let tokProg ← loadU64 arr 24
  let core ← loadU64 arr 32
  let adapterProg ← loadU64 arr 40
  let vaultProg ← loadU64 arr 48
  let matcherProg ← loadU64 arr 56
  let quote ← loadU64 arr 64
  let rent ← loadU64 arr 200
  let curveKey := AccountView.keyPtr curve
  let market ← loadU64 arr 104
  let adapter ← loadU64 arr 120
  let vault ← loadU64 arr 128
  let portfolio ← loadU64 arr 136
  let vaultAuth ← loadU64 arr 144
  let vaultFee ← loadU64 arr 152
  let ctx ← loadU64 arr 160
  let receipt ← loadU64 arr 168
  let bMarket ← requirePda market TAG_MARKET curveKey program
  let bPortfolio ← requirePda portfolio TAG_PORTFOLIO curveKey program
  let bFee ← requirePda vaultFee TAG_VAULT_FEE curveKey program
  createPda payer market sysProg rent (AccountView.keyPtr core) SIZE_MARKET TAG_MARKET curveKey bMarket
  createPda payer adapter sysProg rent (AccountView.keyPtr adapterProg) SIZE_ADAPTER TAG_ADAPTER curveKey bAdapter
  createPda payer vault sysProg rent (AccountView.keyPtr vaultProg) SIZE_VAULT TAG_VAULT curveKey bVault
  createPda payer portfolio sysProg rent (AccountView.keyPtr core) SIZE_PORTFOLIO TAG_PORTFOLIO curveKey bPortfolio
  createPda payer ctx sysProg rent (AccountView.keyPtr matcherProg) SIZE_MATCHER TAG_MATCHER curveKey bCtx
  createPda payer receipt sysProg rent (AccountView.keyPtr vaultProg) SIZE_RECEIPT TAG_RECEIPT curveKey bReceipt
  createPda payer vaultFee sysProg rent (AccountView.keyPtr tokProg) SIZE_TOKEN TAG_VAULT_FEE curveKey bFee
  tokenInitializeAccount3 tokProg vaultFee quote (AccountView.keyPtr vaultAuth)

/-- Creates the fee splitter's escrow: a quote token account at the Launch PDA `["sesc", curve]` whose token
    owner is the market's `rewardRecipient`, so the splitter can always be cranked without any other party. -/
@[noinline] private def createSplitterEscrow (arr program : Ptr) : SolanaM Unit := do
  let payer ← loadU64 arr 0
  let curve ← loadU64 arr 8
  let sysProg ← loadU64 arr 16
  let tokProg ← loadU64 arr 24
  let quote ← loadU64 arr 64
  let market ← loadU64 arr 104
  let rent ← loadU64 arr 200
  let escrow ← loadU64 arr 208
  let curveKey := AccountView.keyPtr curve
  let bump ← requirePda escrow TAG_SPLIT_ESCROW curveKey program
  createPda payer escrow sysProg rent (AccountView.keyPtr tokProg) SIZE_TOKEN TAG_SPLIT_ESCROW curveKey bump
  tokenInitializeAccount3 tokProg escrow quote (AccountView.dataPtr market + MARKET_REWARD_RECIPIENT)

/-- Graduate: permissionless, one instruction, at the target, with fresh price evidence. -/
@[noinline] private def handleGraduate (arr program : Ptr) : SolanaM Unit := do
  let payer ← loadU64 arr 0
  let curve ← loadU64 arr 8
  SolanaM.require ((← AccountView.isSigner payer) && (← AccountView.isWritable payer)) Err.missingRequiredSignature
  let c ← loadCurve curve program
  let phase ← loadU8 c OFF_PHASE
  SolanaM.require ((phase == PHASE_OPEN || phase == PHASE_FROZEN) && (← loadU64 c OFF_RESERVE) == TARGET_NET) badState
  checkGraduateBindings arr c
  let price ← checkPriceEvidence c (← loadU64 arr 184) (← loadU64 arr 192) (← loadU64 arr 176)
  -- Quantity caps from notional caps; at very low prices they are clamped to upstream MAX_OI (a smaller
  -- exposure than the notional cap), at very high prices a cap of zero refuses the price.
  let maxOi := min (← mulDiv64 MARKET_MAX_OI_NOTIONAL POS_SCALE price) UPSTREAM_MAX_OI
  let maxInventory := min (← mulDiv64 MATCHER_MAX_INVENTORY_NOTIONAL POS_SCALE price) UPSTREAM_MAX_OI
  let maxFill := min (← mulDiv64 MATCHER_MAX_FILL_NOTIONAL POS_SCALE price) UPSTREAM_MAX_OI
  SolanaM.require (maxOi > 0 && maxInventory > 0 && maxFill > 0) badEvidence
  -- The oracle authority must be the Adapter's own PDA, or the market could never be cranked.
  let adapter ← loadU64 arr 120
  let vault ← loadU64 arr 128
  let oracleBump ← requirePda (← loadU64 arr 112) TAG_ORACLE (AccountView.keyPtr adapter)
    (AccountView.keyPtr (← loadU64 arr 40))
  let vaultAuthBump ← requirePda (← loadU64 arr 144) TAG_VAULT_AUTH (AccountView.keyPtr vault)
    (AccountView.keyPtr (← loadU64 arr 48))
  let curveKey := AccountView.keyPtr curve
  let bAdapter ← requirePda adapter TAG_ADAPTER curveKey program
  let bVault ← requirePda vault TAG_VAULT curveKey program
  let bCtx ← requirePda (← loadU64 arr 160) TAG_MATCHER curveKey program
  let bReceipt ← requirePda (← loadU64 arr 168) TAG_RECEIPT curveKey program
  createMigrationAccounts arr program bAdapter bVault bCtx bReceipt
  let splitBump ← cpiCreateMarket arr price maxOi
  createSplitterEscrow arr program
  let market ← loadU64 arr 104
  let marketId ← AccountView.readDataU64 market 8
  cpiInitAdapter arr c oracleBump bAdapter
  cpiInitVault arr vaultAuthBump bVault marketId
  let escrow ← loadU64 arr 72
  let funds ← AccountView.readDataU64 escrow 64
  SolanaM.require (funds >= TARGET_NET) badAccounting
  cpiDeposit arr c funds bReceipt
  cpiInitMatcher arr c marketId maxInventory maxFill bCtx
  cpiSetMatcher arr bVault
  let receipt ← loadU64 arr 168
  SolanaM.require ((← AccountView.readDataU64 escrow 64) == 0) badAccounting
  SolanaM.require ((← AccountView.readDataU64 receipt RECEIPT_PENDING) == 0) pendingWithdrawal
  let ts ← nowTs
  storeU8 c OFF_PHASE PHASE_GRADUATED
  storeU8 c OFF_SPLIT_BUMP splitBump
  storeU64 c OFF_FROZEN_AT 0
  storeU64 c OFF_GRADUATED_AT ts
  pubkeyCopy (c + OFF_MARKET) (AccountView.keyPtr market)
  pubkeyCopy (c + OFF_VAULT) (AccountView.keyPtr vault)
  pubkeyCopy (c + OFF_RECEIPT) (AccountView.keyPtr receipt)
  pubkeyCopy (c + OFF_PORTFOLIO) (AccountView.keyPtr (← loadU64 arr 136))
  storeU64 c OFF_MARKET_ID marketId

/-! ### Claim (op 7): the v6 claim mechanism on the unmodified Vault -/

/-- Vault op 3 WithdrawVault (PercolatorVault.lean:1356) for `burn` vault shares, owner = curve PDA, paid to
    the holder's quote account. `withLegs` adds market, matcher context and feed (`n = 11 + 2k`, k = 1). -/
@[noinline] private def cpiWithdraw (arr c : Ptr) (burn : UInt64) (withLegs : Bool) : SolanaM Unit := do
  let curve ← loadU64 arr 8
  let holderQuote ← loadU64 arr 32
  let vaultProg ← loadU64 arr 40
  let vault ← loadU64 arr 48
  let receipt ← loadU64 arr 56
  let dex ← loadU64 arr 64
  let portfolio ← loadU64 arr 72
  let vaultAuth ← loadU64 arr 80
  let quote ← loadU64 arr 88
  let dexVault ← loadU64 arr 96
  let tokProg ← loadU64 arr 104
  let core ← loadU64 arr 112
  let buf ← stackAlloc 1144
  let metas := buf + 40
  let infos := buf + 264
  let data := buf + 1048
  let s := buf + 1064
  writeMeta metas vault 1 0
  writeMeta (metas + 16) receipt 1 0
  writeMeta (metas + 32) curve 1 1
  writeMeta (metas + 48) holderQuote 1 0
  writeMeta (metas + 64) dex 1 0
  writeMeta (metas + 80) portfolio 1 0
  writeMeta (metas + 96) vaultAuth 0 0
  writeMeta (metas + 112) quote 0 0
  writeMeta (metas + 128) dexVault 1 0
  writeMeta (metas + 144) tokProg 0 0
  writeMeta (metas + 160) core 0 0
  writeAccountInfo infos vault
  writeAccountInfo (infos + 56) receipt
  writeAccountInfo (infos + 112) curve
  writeAccountInfo (infos + 168) holderQuote
  writeAccountInfo (infos + 224) dex
  writeAccountInfo (infos + 280) portfolio
  writeAccountInfo (infos + 336) vaultAuth
  writeAccountInfo (infos + 392) quote
  writeAccountInfo (infos + 448) dexVault
  writeAccountInfo (infos + 504) tokProg
  writeAccountInfo (infos + 560) core
  storeU8 data 0 3
  storeU64 data 1 burn
  writeSigner s (s + 56) TAG_CURVE (c + OFF_MINT) (← loadU8 c OFF_BUMP)
  if withLegs then
    let market ← loadU64 arr 120
    let ctx ← loadU64 arr 160
    let feed ← loadU64 arr 168
    writeMeta (metas + 176) market 0 0
    writeMeta (metas + 192) ctx 0 0
    writeMeta (metas + 208) feed 0 0
    writeAccountInfo (infos + 616) market
    writeAccountInfo (infos + 672) ctx
    writeAccountInfo (infos + 728) feed
    writeInstruction buf (AccountView.keyPtr vaultProg) metas 14 data 9
    let rc ← sysInvokeSignedC buf infos 14 (s + 56) 1
    SolanaM.require (rc == 0) rc
  else
    writeInstruction buf (AccountView.keyPtr vaultProg) metas 11 data 9
    let rc ← sysInvokeSignedC buf infos 11 (s + 56) 1
    SolanaM.require (rc == 0) rc

/-- Fee splitter `Crank` (op 0, 11 accounts, `[0, bump]`; sources/fee-splitter/FeeSplitter.lean): settles the
    market's accrued trading fees into the vault portfolio's capital (80 %) and the treasury (20 %). Permissionless;
    with nothing accrued it moves nothing. -/
@[noinline] private def cpiSettleFees (arr c : Ptr) : SolanaM Unit := do
  let vault ← loadU64 arr 48
  let dex ← loadU64 arr 64
  let portfolio ← loadU64 arr 72
  let quote ← loadU64 arr 88
  let dexVault ← loadU64 arr 96
  let tokProg ← loadU64 arr 104
  let core ← loadU64 arr 112
  let market ← loadU64 arr 120
  let splitter ← loadU64 arr 128
  let recipient ← loadU64 arr 136
  let escrow ← loadU64 arr 144
  let treasury ← loadU64 arr 152
  let buf ← stackAlloc 840
  let metas := buf + 40
  let infos := buf + 216
  let data := buf + 832
  writeMeta metas market 1 0
  writeMeta (metas + 16) vault 0 0
  writeMeta (metas + 32) recipient 0 0
  writeMeta (metas + 48) escrow 1 0
  writeMeta (metas + 64) treasury 1 0
  writeMeta (metas + 80) dex 1 0
  writeMeta (metas + 96) portfolio 1 0
  writeMeta (metas + 112) quote 0 0
  writeMeta (metas + 128) dexVault 1 0
  writeMeta (metas + 144) tokProg 0 0
  writeMeta (metas + 160) core 0 0
  writeAccountInfo infos market
  writeAccountInfo (infos + 56) vault
  writeAccountInfo (infos + 112) recipient
  writeAccountInfo (infos + 168) escrow
  writeAccountInfo (infos + 224) treasury
  writeAccountInfo (infos + 280) dex
  writeAccountInfo (infos + 336) portfolio
  writeAccountInfo (infos + 392) quote
  writeAccountInfo (infos + 448) dexVault
  writeAccountInfo (infos + 504) tokProg
  writeAccountInfo (infos + 560) core
  storeU8 data 0 0
  storeU8 data 1 (← loadU8 c OFF_SPLIT_BUMP)
  writeInstruction buf (AccountView.keyPtr splitter) metas 11 data 2
  let rc ← sysInvokeSignedC buf infos 11 0 0
  SolanaM.require (rc == 0) rc

/-- The curve's own market (the caller passes the key stored in the curve, checked by the caller of this function)
    no longer exists as a Core market: closed by Core op 19 (tombstone magic, zero lamports) or garbage-collected
    (zero lamports, System-owned, empty). A live market (Core-owned, 464 bytes, market magic) is never "closed". -/
@[noinline] private def marketClosed (market : AccountView) : SolanaM Bool := do
  let live := (← keyIs (AccountView.ownerPtr market) CORE_W0 CORE_W1 CORE_W2 CORE_W3) &&
    (← AccountView.lamports market) > 0 && (← AccountView.dataLen market) == SIZE_MARKET
  if live then
    return (← loadU32 (AccountView.dataPtr market) 0) != MAGIC_MARKET
  else
    return true

/-- Accounts: 0 holder (S), 1 curve (W), 2 share mint (W), 3 holder shares (W), 4 holder quote (W),
    5 Vault, 6 vault (W), 7 receipt (W), 8 dex (W), 9 portfolio (W), 10 vault authority, 11 quote mint,
    12 dex vault (W), 13 Token, 14 Core, 15 market (W), 16 fee splitter, 17 splitter recipient PDA,
    18 splitter escrow (W), 19 treasury quote (W) [, 20 matcher context, 21 market feed].
    Data: `[7, shares:u64, minimumQuote:u64, flags:u8]` (flags bit 0: accept a zero payout). First settles the market's accrued trading fees into the vault
    (settlement before an ownership change), then burns `shares` and redeems the same fraction of the
    curve's vault receipt; the last holder redeems the rest. -/
@[noinline] private def handleClaim (arr : Ptr) (n : UInt64) (data program : Ptr) : SolanaM Unit := do
  let holder ← loadU64 arr 0
  let curve ← loadU64 arr 8
  let shares ← loadU64 arr 16
  let holderShares ← loadU64 arr 24
  let holderQuote ← loadU64 arr 32
  let vaultProg ← loadU64 arr 40
  let vault ← loadU64 arr 48
  let receipt ← loadU64 arr 56
  let portfolio ← loadU64 arr 72
  let quote ← loadU64 arr 88
  let tokProg ← loadU64 arr 104
  let core ← loadU64 arr 112
  SolanaM.require (← AccountView.isSigner holder) Err.missingRequiredSignature
  let c ← loadCurve curve program
  SolanaM.require ((← loadU8 c OFF_PHASE) == PHASE_GRADUATED) badState
  requireProgram (← loadU64 arr 128) SPLITTER_W0 SPLITTER_W1 SPLITTER_W2 SPLITTER_W3
  sameKey (← loadU64 arr 120) (c + OFF_MARKET)
  requireProgram vaultProg VAULT_W0 VAULT_W1 VAULT_W2 VAULT_W3
  requireProgram core CORE_W0 CORE_W1 CORE_W2 CORE_W3
  requireTokenProgram tokProg
  requireKey quote QUOTE_MINT_W0 QUOTE_MINT_W1 QUOTE_MINT_W2 QUOTE_MINT_W3
  sameKey shares (c + OFF_SHARES)
  sameKey vault (c + OFF_VAULT)
  sameKey receipt (c + OFF_RECEIPT)
  sameKey portfolio (c + OFF_PORTFOLIO)
  requireTokenAccount holderQuote (AccountView.keyPtr quote)
  let amount ← loadU64 data 1
  let minimum ← loadU64 data 9
  let supply ← AccountView.readDataU64 shares 36
  let held ← AccountView.readDataU64 receipt RECEIPT_SHARES
  SolanaM.require (amount > 0 && amount <= supply) badAmount
  let burn ← if amount == supply then pure held else mulDiv64 amount held supply
  -- Dust rule: a claim that redeems zero Vault shares, or pays zero quote, is refused
  -- unless the holder sets flag bit 0 (`acceptZeroPayout`); then the shares are burned for nothing on purpose,
  -- which lets any dust holder leave without cooperation, and the last holder sweeps the whole receipt.
  let flags ← loadU8 data 17
  SolanaM.require (flags <= CLAIM_FLAG_ACCEPT_ZERO) badAmount
  let acceptZero := flags == CLAIM_FLAG_ACCEPT_ZERO
  SolanaM.require (burn > 0 || acceptZero) dust
  -- The curve's own receipt never carries a pending request (only WithdrawVault is used); other depositors'
  -- requests in the same Vault are theirs and do not affect this claim.
  SolanaM.require ((← AccountView.readDataU64 receipt RECEIPT_PENDING) == 0) pendingWithdrawal
  -- Fee settlement needs a live market. Core lets anyone close a drained resolved market (CloseAccount op 19,
  -- which requires rewardAccrued = 0, so nothing is left to settle); after that the claim must still work.
  if !(← marketClosed (← loadU64 arr 120)) then cpiSettleFees arr c
  let before ← AccountView.readDataU64 holderQuote 64
  tokenBurn tokProg holderShares shares holder amount
  if burn > 0 then cpiWithdraw arr c burn (n == 22)
  let after ← AccountView.readDataU64 holderQuote 64
  SolanaM.require (after >= before) badAccounting
  let paid := after - before
  SolanaM.require (paid > 0 || acceptZero) dust
  SolanaM.require (paid >= minimum) slippage

/-! ### Entry -/

/-- Op 0 Open: 8 accounts, 33 bytes. -/
@[noinline] private def runOpen (n a0 d ixLen program : UInt64) : SolanaM Unit := do
  SolanaM.require (n == 8 && ixLen == 33) Err.invalidInstructionData
  let arr ← stackAlloc 224
  collect8 a0 arr
  handleOpen arr d program

/-- Op 1 Buy: 9 accounts, 17 bytes. -/
@[noinline] private def runBuy (n a0 d ixLen program : UInt64) : SolanaM Unit := do
  SolanaM.require (n == 9 && ixLen == 17) Err.invalidInstructionData
  let arr ← stackAlloc 224
  collect9 a0 arr
  handleBuy arr d program

/-- Op 1 Buy with evidence: 12 accounts, 17 bytes. -/
@[noinline] private def runBuyWithEvidence (n a0 d ixLen program : UInt64) : SolanaM Unit := do
  SolanaM.require (n == 12 && ixLen == 17) Err.invalidInstructionData
  let arr ← stackAlloc 224
  collect12 a0 arr
  handleBuyWithEvidence arr d program

/-- Op 3 Sell: 9 accounts, 18 bytes. -/
@[noinline] private def runSell (n a0 d ixLen program : UInt64) : SolanaM Unit := do
  SolanaM.require (n == 9 && ixLen == 18) Err.invalidInstructionData
  let arr ← stackAlloc 224
  collect9 a0 arr
  handleSell arr d program

/-- Op 5 Reopen: 1 account, 1 byte. -/
@[noinline] private def runReopen (n a0 _d ixLen program : UInt64) : SolanaM Unit := do
  SolanaM.require (n == 1 && ixLen == 1) Err.invalidInstructionData
  let arr ← stackAlloc 224
  collect1 a0 arr
  handleReopen arr program

/-- Op 6 Graduate: 27 accounts, 1 byte. -/
@[noinline] private def runGraduate (n a0 _d ixLen program : UInt64) : SolanaM Unit := do
  SolanaM.require (n == 27 && ixLen == 1) Err.invalidInstructionData
  let arr ← stackAlloc 224
  collect27 a0 arr
  handleGraduate arr program

/-- Op 7 Claim from a flat vault: 20 accounts, 18 bytes. -/
@[noinline] private def runClaim (n a0 d ixLen program : UInt64) : SolanaM Unit := do
  SolanaM.require (n == 20 && ixLen == 18) Err.invalidInstructionData
  let arr ← stackAlloc 224
  collect20 a0 arr
  handleClaim arr 20 d program

/-- Op 7 Claim while the vault holds a position: 22 accounts, 18 bytes. -/
@[noinline] private def runClaimWithLegs (n a0 d ixLen program : UInt64) : SolanaM Unit := do
  SolanaM.require (n == 22 && ixLen == 18) Err.invalidInstructionData
  let arr ← stackAlloc 224
  collect22 a0 arr
  handleClaim arr 22 d program

/-- Dispatch by opcode and account count. Each instruction has a fixed account count, tested with `n == K`
    before any account is collected, so the compiler's CPI safety check knows the accounts exist. -/
def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, program) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let d := ix.ptr
  let op ← loadU8 d 0
  if op == 0 then runOpen n a0 d ix.len program
  else if op == 1 && n == 9 then runBuy n a0 d ix.len program
  else if op == 1 && n == 12 then runBuyWithEvidence n a0 d ix.len program
  else if op == 3 then runSell n a0 d ix.len program
  else if op == 5 then runReopen n a0 d ix.len program
  else if op == 6 then runGraduate n a0 d ix.len program
  else if op == 7 && n == 20 then runClaim n a0 d ix.len program
  else if op == 7 && n == 22 then runClaimWithLegs n a0 d ix.len program
  else SolanaM.fail Err.invalidInstructionData

end PerpUpCurveFirst.Launch
