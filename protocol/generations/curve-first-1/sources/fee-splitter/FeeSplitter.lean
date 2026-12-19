/-
  SPDX-License-Identifier: Apache-2.0
  PerpUp trading-fee splitter, generation curve-first-1 (80 % to LP capital, 20 % to the treasury).

  Each market's immutable `rewardRecipient` is the PDA `["fees", market, vault, bump]` of this program. One
  permissionless instruction (`Crank`, op 0) claims the market's whole `rewardAccrued` from the unmodified
  Percolator Core and pays it out in the same transaction:
    treasury = floor(fee * 2000 / 10000)  -> a quote token account owned by the build-time TREASURY_OWNER
    lp       = fee - treasury             -> the PDA's escrow, then Core `DepositCollateral` of the escrow's
                                             whole balance into the vault's portfolio (`vault.vaultPortfolio`)
  The deposit raises the portfolio's free capital and so the uncapped NAV per Vault share (free capital plus
  locked margin over total shares); no share is minted. It does not raise every payout: a queued withdrawal is
  capped at its request-time snapshot (PercolatorVault.lean:894-902, :1427, :1865), integer payouts can stay
  equal through rounding, and with only dead shares (or none) the credit belongs to no LP (a documented limit).
  With `rewardAccrued == 0` the crank succeeds and moves nothing.

  No state account, no admin, no key, no configuration: every destination is fixed by the PDA seeds (market,
  vault), the vault's own data (portfolio), the market's owner (Core program) and three program constants
  (TREASURY_OWNER, VAULT_PROGRAM, SPL Token). The vault account must be owned by VAULT_PROGRAM.

  Accounts (11, fixed order, all distinct):
    0 market (W)  1 vault  2 recipient PDA  3 escrow token account (W)  4 treasury token account (W)
    5 dex (W)  6 vault portfolio (W)  7 quote mint  8 dex vault (W)  9 SPL Token program  10 Core program
  Data (2 bytes): [0, bump]
-/
import LeanSVM
import Percolator.Layout
import Percolator.PercolatorVault
import PerpUpCurveFirst.FeeSplitterConfig

open LeanSVM LeanSVM.CPI
open Percolator

namespace PerpUpCurveFirst.FeeSplitter

/-- Generation constants: 2,000 of 10,000 basis points to the treasury, the rest to LP capital. -/
def TREASURY_BPS : UInt64 := 2000
def BPS_DEN : UInt64 := 10000
def RECIPIENT_TAG : UInt32 := 0x73656566 -- "fees"
def ACCOUNT_COUNT : UInt64 := 11
def TOKEN_ACCOUNT_SIZE : UInt64 := 165
def EVT_CRANK : UInt64 := 0x53504c54 -- "TLPS"

namespace SErr
  def badInstruction  : UInt64 := 800
  def badAccounts     : UInt64 := 801
  def badTokenProgram : UInt64 := 802
  def badCoreProgram  : UInt64 := 803
  def badMarket       : UInt64 := 804
  def badVault        : UInt64 := 805
  def badRecipient    : UInt64 := 806
  def badEscrow       : UInt64 := 807
  def badTreasury     : UInt64 := 808
  def accounting      : UInt64 := 809
end SErr

/-- Treasury part of `fee`: exactly `floor(fee * TREASURY_BPS / BPS_DEN)`, computed without a 128-bit
    intermediate (`FeeSplitterProofs.treasuryShare_toNat`). The remainder goes to LP capital. -/
@[inline] def treasuryShare (fee : UInt64) : UInt64 :=
  fee / BPS_DEN * TREASURY_BPS + fee % BPS_DEN * TREASURY_BPS / BPS_DEN

/-- `TREASURY_OWNER` (four little-endian words, generated from generation.json) at `p`. -/
@[noinline] def isTreasuryOwner (p : Ptr) : SolanaM Bool := do
  return (← loadU64 p 0) == TREASURY_OWNER_W0 && (← loadU64 p 8) == TREASURY_OWNER_W1 &&
    (← loadU64 p 16) == TREASURY_OWNER_W2 && (← loadU64 p 24) == TREASURY_OWNER_W3

/-- `VAULT_PROGRAM` (four little-endian words, generated from generation.json) at `p`. -/
@[noinline] def isVaultProgram (p : Ptr) : SolanaM Bool := do
  return (← loadU64 p 0) == VAULT_PROGRAM_W0 && (← loadU64 p 8) == VAULT_PROGRAM_W1 &&
    (← loadU64 p 16) == VAULT_PROGRAM_W2 && (← loadU64 p 24) == VAULT_PROGRAM_W3

/-- `["fees"(4), market(32), vault(32), bump(1)]` as a one-signer `SolSignerSeedsC` list at `buffer`.
    Occupies `buffer[0, 88)`: tag and bump `[0, 8)`, four seed slices `[8, 72)`, the signer entry `[72, 88)`. -/
@[inline] def writeRecipientSeeds (buffer : Ptr) (market vault : AccountView) (bump : UInt8) : SolanaM Ptr := do
  let seeds := buffer + 8
  let list := buffer + 72
  storeU32 buffer 0 RECIPIENT_TAG
  storeU8 buffer 4 bump
  storeU64 seeds 0 buffer
  storeU64 seeds 8 4
  storeU64 seeds 16 (AccountView.keyPtr market)
  storeU64 seeds 24 32
  storeU64 seeds 32 (AccountView.keyPtr vault)
  storeU64 seeds 40 32
  storeU64 seeds 48 (buffer + 4)
  storeU64 seeds 56 1
  storeU64 list 0 seeds
  storeU64 list 8 4
  pure list

/-- `recipient` is `create_program_address(["fees", market, vault, [bump]], program)`:
    `SHA-256(seeds || program || "ProgramDerivedAddress")`. The runtime's off-curve check happens when the CPI
    signs with the same seeds. -/
@[noinline] def requireRecipientPda (market vault recipient : AccountView) (bump : UInt8) (program : Ptr) :
    SolanaM Unit := do
  let buf ← stackAlloc 160
  storeU32 buf 0 RECIPIENT_TAG
  storeU8 buf 4 bump
  storeU64 buf 8 0x446d6172676f7250  -- "ProgramD"
  storeU64 buf 16 0x6441646576697265 -- "erivedAd"
  storeU32 buf 24 0x73657264         -- "dres"
  storeU8 buf 28 0x73                -- "s"
  let vec := buf + 32
  storeU64 vec 0 buf;                           storeU64 vec 8 4
  storeU64 vec 16 (AccountView.keyPtr market);  storeU64 vec 24 32
  storeU64 vec 32 (AccountView.keyPtr vault);   storeU64 vec 40 32
  storeU64 vec 48 (buf + 4);                    storeU64 vec 56 1
  storeU64 vec 64 program;                      storeU64 vec 72 32
  storeU64 vec 80 (buf + 8);                    storeU64 vec 88 21
  let out := buf + 128
  let rc ← sysSha256 vec 6 out
  SolanaM.require (rc == 0) SErr.badRecipient
  SolanaM.require (← pubkeyEq out (AccountView.keyPtr recipient)) SErr.badRecipient

/-- PDA-signed Core `ClaimReward` (op 21) of `amount` from the dex vault to `dest`. -/
@[noinline] def cpiClaimReward (core dex market recipient mint dexVault dest tokenProgram vault : AccountView)
    (amount : UInt64) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 656
  let metas := buf + 40
  let infos := buf + 152
  let seeds := buf + 544
  let data := buf + 632
  storeU8 data 0 IxOp.claimReward
  storeU64 data 1 amount
  writeMeta metas dex 1 0
  writeMeta (metas + 16) market 1 0
  writeMeta (metas + 32) recipient 0 1
  writeMeta (metas + 48) mint 0 0
  writeMeta (metas + 64) dexVault 1 0
  writeMeta (metas + 80) dest 1 0
  writeMeta (metas + 96) tokenProgram 0 0
  writeAccountInfo infos dex
  writeAccountInfo (infos + 56) market
  writeAccountInfo (infos + 112) recipient
  writeAccountInfo (infos + 168) mint
  writeAccountInfo (infos + 224) dexVault
  writeAccountInfo (infos + 280) dest
  writeAccountInfo (infos + 336) tokenProgram
  let signers ← writeRecipientSeeds seeds market vault bump
  writeInstruction buf (AccountView.keyPtr core) metas 7 data 9
  let rc ← sysInvokeSignedC buf infos 7 signers 1
  SolanaM.require (rc == 0) rc

/-- PDA-signed Core `DepositCollateral` (op 6) of `amount` from the escrow into `portfolio`. -/
@[noinline] def cpiDepositCollateral (core dex portfolio recipient escrow mint dexVault tokenProgram market vault : AccountView)
    (amount : UInt64) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 656
  let metas := buf + 40
  let infos := buf + 152
  let seeds := buf + 544
  let data := buf + 632
  storeU8 data 0 IxOp.depositCollateral
  storeU64 data 1 amount
  writeMeta metas dex 1 0
  writeMeta (metas + 16) portfolio 1 0
  writeMeta (metas + 32) recipient 0 1
  writeMeta (metas + 48) escrow 1 0
  writeMeta (metas + 64) mint 0 0
  writeMeta (metas + 80) dexVault 1 0
  writeMeta (metas + 96) tokenProgram 0 0
  writeAccountInfo infos dex
  writeAccountInfo (infos + 56) portfolio
  writeAccountInfo (infos + 112) recipient
  writeAccountInfo (infos + 168) escrow
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) dexVault
  writeAccountInfo (infos + 336) tokenProgram
  let signers ← writeRecipientSeeds seeds market vault bump
  writeInstruction buf (AccountView.keyPtr core) metas 7 data 9
  let rc ← sysInvokeSignedC buf infos 7 signers 1
  SolanaM.require (rc == 0) rc

/-- An initialized legacy SPL token account of `mint`, owned by the SPL Token program. -/
@[noinline] def requireTokenAccount (account mint tokenProgram : AccountView) (err : UInt64) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr account) (AccountView.keyPtr tokenProgram)) err
  SolanaM.require ((← AccountView.dataLen account) == TOKEN_ACCOUNT_SIZE) err
  let data := AccountView.dataPtr account
  SolanaM.require (← pubkeyEq data (AccountView.keyPtr mint)) err
  SolanaM.require ((← loadU8 data 108) == 1) err

@[noinline] def requireTokenProgram (tokenProgram : AccountView) : SolanaM Unit := do
  let k := AccountView.keyPtr tokenProgram
  SolanaM.require ((← loadU64 k 0) == TOKEN_PROG_W0 && (← loadU64 k 8) == TOKEN_PROG_W1 &&
    (← loadU64 k 16) == TOKEN_PROG_W2 && (← loadU64 k 24) == TOKEN_PROG_W3) SErr.badTokenProgram

/-- Market, dex and vault bindings. Returns nothing; every check fails closed. -/
@[noinline] def requireBindings (market vault recipient dex portfolio mint dexVault core : AccountView) : SolanaM Unit := do
  let coreKey := AccountView.keyPtr core
  SolanaM.require (← AccountView.isExecutable core) SErr.badCoreProgram
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr market) coreKey) SErr.badCoreProgram
  SolanaM.require ((← AccountView.dataLen market) == Market.size) SErr.badMarket
  let mData := AccountView.dataPtr market
  SolanaM.require ((← Market.get_magic mData) == MAGIC_MARKET) SErr.badMarket
  SolanaM.require (← pubkeyEq (Market.ptr_dex mData) (AccountView.keyPtr dex)) SErr.badMarket
  SolanaM.require (← pubkeyEq (Market.ptr_rewardRecipient mData) (AccountView.keyPtr recipient)) SErr.badRecipient
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) coreKey) SErr.badMarket
  SolanaM.require ((← AccountView.dataLen dex) == Dex.size) SErr.badMarket
  let dData := AccountView.dataPtr dex
  SolanaM.require ((← Dex.get_magic dData) == MAGIC_DEX) SErr.badMarket
  SolanaM.require (← pubkeyEq (Dex.ptr_quoteMint dData) (AccountView.keyPtr mint)) SErr.badMarket
  SolanaM.require (← pubkeyEq (Dex.ptr_vaultPda dData) (AccountView.keyPtr dexVault)) SErr.badMarket
  SolanaM.require (← isVaultProgram (AccountView.ownerPtr vault)) SErr.badVault
  SolanaM.require ((← AccountView.dataLen vault) == PercolatorVault.PvOff.size) SErr.badVault
  let vData := AccountView.dataPtr vault
  SolanaM.require ((← loadU32 vData PercolatorVault.PvOff.magic) == PercolatorVault.MAGIC_PVAULT) SErr.badVault
  SolanaM.require (← pubkeyEq (vData + PercolatorVault.PvOff.percProg) coreKey) SErr.badVault
  SolanaM.require (← pubkeyEq (vData + PercolatorVault.PvOff.dex) (AccountView.keyPtr dex)) SErr.badVault
  SolanaM.require (← pubkeyEq (vData + PercolatorVault.PvOff.vaultPortfolio) (AccountView.keyPtr portfolio)) SErr.badVault

@[noinline] def requireAccountShape (market recipient escrow treasury dex portfolio mint dexVault tokenProgram : AccountView) :
    SolanaM Unit := do
  SolanaM.require ((← AccountView.isWritable market) && (← AccountView.isWritable escrow) &&
    (← AccountView.isWritable treasury) && (← AccountView.isWritable dex) &&
    (← AccountView.isWritable portfolio) && (← AccountView.isWritable dexVault)) SErr.badAccounts
  requireTokenAccount escrow mint tokenProgram SErr.badEscrow
  SolanaM.require (← pubkeyEq (AccountView.dataPtr escrow + 32) (AccountView.keyPtr recipient)) SErr.badEscrow
  -- Custody shape: no delegate, not native, no close authority (only the recipient could have set them).
  let escrowData := AccountView.dataPtr escrow
  SolanaM.require ((← loadU32 escrowData 72) == 0 && (← loadU32 escrowData 109) == 0 &&
    (← loadU32 escrowData 129) == 0) SErr.badEscrow
  requireTokenAccount treasury mint tokenProgram SErr.badTreasury
  SolanaM.require (← isTreasuryOwner (AccountView.dataPtr treasury + 32)) SErr.badTreasury

/-- The payout once every binding holds and `fee > 0`. -/
@[noinline] def payOut (market vault recipient escrow treasury dex portfolio mint dexVault tokenProgram core : AccountView)
    (fee : UInt64) (bump : UInt8) : SolanaM Unit := do
  let toTreasury := treasuryShare fee
  let toLp := fee - toTreasury
  let escrowData := AccountView.dataPtr escrow
  let treasuryData := AccountView.dataPtr treasury
  let escrowBefore ← loadU64 escrowData 64
  let treasuryBefore ← loadU64 treasuryData 64
  if toTreasury > 0 then
    cpiClaimReward core dex market recipient mint dexVault treasury tokenProgram vault toTreasury bump
  cpiClaimReward core dex market recipient mint dexVault escrow tokenProgram vault toLp bump
  let toCapital ← loadU64 escrowData 64
  SolanaM.require (toCapital == (← checkedAdd64 escrowBefore toLp)) SErr.accounting
  SolanaM.require ((← loadU64 treasuryData 64) == (← checkedAdd64 treasuryBefore toTreasury)) SErr.accounting
  cpiDepositCollateral core dex portfolio recipient escrow mint dexVault tokenProgram market vault toCapital bump
  SolanaM.require ((← loadU64 escrowData 64) == 0) SErr.accounting
  SolanaM.require ((← Market.get_rewardAccrued (AccountView.dataPtr market)) == 0) SErr.accounting
  log64 EVT_CRANK fee toTreasury toLp toCapital

def crank (input : Ptr) : SolanaM Unit := do
  let (count, market, ix, program) ← Input.parseIxOnly input
  SolanaM.require (count == ACCOUNT_COUNT && ix.len == 2) SErr.badInstruction
  SolanaM.require ((← loadU8 ix.ptr 0) == 0) SErr.badInstruction
  let bump ← loadU8 ix.ptr 1
  AccountView.requireNonDup market SErr.badAccounts
  let vault ← AccountView.nextCursor market
  AccountView.requireNonDup vault SErr.badAccounts
  let recipient ← AccountView.nextCursor vault
  AccountView.requireNonDup recipient SErr.badAccounts
  let escrow ← AccountView.nextCursor recipient
  AccountView.requireNonDup escrow SErr.badAccounts
  let treasury ← AccountView.nextCursor escrow
  AccountView.requireNonDup treasury SErr.badAccounts
  let dex ← AccountView.nextCursor treasury
  AccountView.requireNonDup dex SErr.badAccounts
  let portfolio ← AccountView.nextCursor dex
  AccountView.requireNonDup portfolio SErr.badAccounts
  let mint ← AccountView.nextCursor portfolio
  AccountView.requireNonDup mint SErr.badAccounts
  let dexVault ← AccountView.nextCursor mint
  AccountView.requireNonDup dexVault SErr.badAccounts
  let tokenProgram ← AccountView.nextCursor dexVault
  AccountView.requireNonDup tokenProgram SErr.badAccounts
  let core ← AccountView.nextCursor tokenProgram
  AccountView.requireNonDup core SErr.badAccounts
  requireTokenProgram tokenProgram
  requireBindings market vault recipient dex portfolio mint dexVault core
  requireRecipientPda market vault recipient bump program
  requireAccountShape market recipient escrow treasury dex portfolio mint dexVault tokenProgram
  let fee ← Market.get_rewardAccrued (AccountView.dataPtr market)
  if fee > 0 then
    payOut market vault recipient escrow treasury dex portfolio mint dexVault tokenProgram core fee bump

/-- Run the splitter with the LeanSVM entrypoint ABI. -/
def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (crank input) s

end PerpUpCurveFirst.FeeSplitter
