/-
  SPDX-License-Identifier: Apache-2.0
  Non-vacuity checks for the fee-splitter proofs, checked by build.sh. For every specification theorem
  of FeeSplitterProofs and FeeSplitterSource there is `negative_<name>`: a perturbed output on a concrete input
  for which its conclusion fails; for every theorem with a hypothesis there is `witness_<name>`: a concrete
  instance where every hypothesis holds. FeeSplitterAudit.lean fails the check when an entry is missing.

  The two source-semantics witnesses (`witness_crank_clears_reward`, `witness_payOut_spec`) are in
  FeeSplitterRunWitness.lean, which no build compiles by default (`build.sh --run-witness`; not machine-checked,
  proofs/README.md); the transaction they run is defined here. They run the real `FeeSplitter.crank` and `FeeSplitter.payOut` in the kernel
  (`decide +kernel`) on one transaction in lean-svm's serialized input layout (`inputMem`): 11 accounts, a market
  with 4,800,002 atoms of accrued fee, the recipient PDA of bump 253 and `standInCore` as CPI handler. The
  stand-in exists for these witnesses only; no theorem assumes it. Core is registered as a linked callee: under
  lean-svm's default `.direct` writeback a callee writes only data of accounts it owns, so token amounts could
  not change and no `payOut` with a positive fee could succeed.
-/
import PerpUpCurveFirst.FeeSplitterSource
import LeanSVM.Verify.World

namespace PerpUpCurveFirst.FeeSplitterSanity

open LeanSVM LeanSVM.CPI LeanSVM.Verify Percolator
open PerpUpCurveFirst.FeeSplitter

def programKey : Pubkey := ⟨0x5050505050505050, 0x5050505050505050, 0x5050505050505050, 0x0050505050505050⟩
def marketKey : Pubkey := ⟨101, 0, 0, 0⟩
def vaultKey : Pubkey := ⟨102, 0, 0, 0⟩
def escrowKey : Pubkey := ⟨104, 0, 0, 0⟩
def treasuryKey : Pubkey := ⟨105, 0, 0, 0⟩
def dexKey : Pubkey := ⟨106, 0, 0, 0⟩
def portfolioKey : Pubkey := ⟨107, 0, 0, 0⟩
def mintKey : Pubkey := ⟨108, 0, 0, 0⟩
def dexVaultKey : Pubkey := ⟨109, 0, 0, 0⟩
def coreKey : Pubkey := ⟨110, 0, 0, 0⟩
def treasuryOwnerKey : Pubkey := ⟨TREASURY_OWNER_W0, TREASURY_OWNER_W1, TREASURY_OWNER_W2, TREASURY_OWNER_W3⟩
def vaultProgramKey : Pubkey := ⟨VAULT_PROGRAM_W0, VAULT_PROGRAM_W1, VAULT_PROGRAM_W2, VAULT_PROGRAM_W3⟩

def bump : UInt8 := 253

def recipientSeeds : List UInt8 :=
  u32ToLeBytes RECIPIENT_TAG ++ pubkeyToBytes marketKey ++ pubkeyToBytes vaultKey ++ [bump]

/-- `create_program_address(["fees", market, vault, [253]], program)`, as 32 bytes (bump 253 is the first bump
    from 255 down whose address is off the Ed25519 curve; checked by `recipient_is_pda` below). -/
def recipientBytes : List UInt8 :=
  [196, 124, 176, 213, 195, 245, 50, 176, 188, 188, 80, 128, 146, 18, 206, 8, 113, 242, 174, 80, 57, 39, 45, 194,
    30, 125, 72, 173, 185, 11, 61, 174]

def le64 (bs : List UInt8) (i : Nat) : UInt64 :=
  (List.range 8).foldr (fun k acc => (acc <<< 8) ||| (bs.getD (i + k) 0).toUInt64) 0

def recipientKey : Pubkey := ⟨le64 recipientBytes 0, le64 recipientBytes 8, le64 recipientBytes 16, le64 recipientBytes 24⟩

def fee : UInt64 := 4800002
def dexVaultStart : UInt64 := 900000000

/-- One account of the transaction: its serialized header and its data as `(offset, bytes)` fields over zeros. -/
structure Account where
  key : Pubkey
  owner : Pubkey
  writable : Bool
  executable : Bool := false
  size : Nat
  fields : List (Nat × List UInt8) := []

def Account.dataByte (a : Account) (off : Nat) : UInt8 :=
  match a.fields.find? (fun f => f.1 ≤ off && off < f.1 + f.2.length) with
  | some (start, bytes) => bytes.getD (off - start) 0
  | none => 0

def Account.spec (a : Account) : SerializedAccSpec :=
  { isWritable := if a.writable then 1 else 0, isExecutable := if a.executable then 1 else 0,
    key := a.key, owner := a.owner, lamports := 1_000_000, dataLen := UInt64.ofNat a.size }

def tokenFields (owner : Pubkey) (amount : UInt64) : List (Nat × List UInt8) :=
  [(0, pubkeyToBytes mintKey), (32, pubkeyToBytes owner), (64, u64ToLeBytes amount), (108, [1])]

/-- The 11 accounts in `crank`'s order. -/
def accounts : List Account :=
  [ { key := marketKey, owner := coreKey, writable := true, size := 464,
      fields := [(0, u32ToLeBytes MAGIC_MARKET), (16, pubkeyToBytes dexKey), (304, u64ToLeBytes fee),
        (312, recipientBytes)] },
    { key := vaultKey, owner := vaultProgramKey, writable := false, size := 304,
      fields := [(0, u32ToLeBytes PercolatorVault.MAGIC_PVAULT), (8, pubkeyToBytes coreKey), (40, pubkeyToBytes dexKey),
        (72, pubkeyToBytes portfolioKey)] },
    { key := recipientKey, owner := systemProgId, writable := false, size := 0 },
    { key := escrowKey, owner := splTokenProgId, writable := true, size := 165, fields := tokenFields recipientKey 0 },
    { key := treasuryKey, owner := splTokenProgId, writable := true, size := 165,
      fields := tokenFields treasuryOwnerKey 0 },
    { key := dexKey, owner := coreKey, writable := true, size := 136,
      fields := [(0, u32ToLeBytes MAGIC_DEX), (8, pubkeyToBytes mintKey), (40, pubkeyToBytes dexVaultKey)] },
    { key := portfolioKey, owner := coreKey, writable := true, size := 976 },
    { key := mintKey, owner := splTokenProgId, writable := false, size := 82 },
    { key := dexVaultKey, owner := splTokenProgId, writable := true, size := 165,
      fields := tokenFields dexKey dexVaultStart },
    { key := splTokenProgId, owner := systemProgId, writable := false, executable := true, size := 0 },
    { key := coreKey, owner := systemProgId, writable := false, executable := true, size := 0 } ]

def specs : List SerializedAccSpec := accounts.map Account.spec
def ptr (i : Nat) : AccountView := accPtr ACC_MEM_LO specs i

/-- Byte `off` of one serialized account slot, in lean-svm's `slotByte` layout (non-duplicate entry). -/
def slotByteOf (a : Account) (off : Nat) : UInt8 :=
  let spec := a.spec
  if off == 0 then ABI.nonDupMarker
  else if off == 1 then spec.isSigner
  else if off == 2 then spec.isWritable
  else if off == 3 then spec.isExecutable
  else if off < 8 then 0
  else if off < 40 then pubkeyByte spec.key (off - 8)
  else if off < 72 then pubkeyByte spec.owner (off - 40)
  else if off < 80 then u64Byte spec.lamports (off - 72)
  else if off < 88 then u64Byte spec.dataLen (off - 80)
  else if off < 88 + a.size then a.dataByte (off - 88)
  else 0

def accountsByte : List Account → Nat → UInt8
  | [], _ => 0
  | a :: rest, rel => if rel < a.spec.stride.toNat then slotByteOf a rel else accountsByte rest (rel - a.spec.stride.toNat)

def instruction : List UInt8 := [0, bump]

/-- The program input at `ACC_MEM_LO` in the sBPF v1 layout of lean-svm's `serializeMem`, written directly because
    evaluating `serializeTx` in the kernel takes about 50 s per byte read. `specs_agree` checks that the account
    headers are the ones `txAccSpecs` derives for the same accounts and metas. -/
def inputMem (addr : UInt64) : UInt8 :=
  if addr.toNat < ACC_MEM_LO.toNat then 0
  else
    let r := addr.toNat - ACC_MEM_LO.toNat
    let total := totalAccsBytes specs
    if r < 8 then u64Byte 11 r
    else if r < 8 + total then accountsByte accounts (r - 8)
    else if r < 16 + total then u64Byte (UInt64.ofNat instruction.length) (r - (8 + total))
    else if r < 16 + total + instruction.length then instruction.getD (r - (16 + total)) 0
    else if r < 16 + total + instruction.length + 32 then pubkeyByte programKey (r - (16 + total + instruction.length))
    else 0

def chain : Chain :=
  { accts := fun k => (accounts.find? (fun a => a.key == k)).map fun a =>
      { key := a.key, owner := a.owner, lamports := 1_000_000, executable := a.executable,
        data := ⟨Array.ofFn fun i : Fin a.size => a.dataByte i.val⟩ }
    keysConsistent := by
      intro k a h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨acc, found, rfl⟩ := h
      simpa using List.find?_some found }

def metas : List TxAccMeta := accounts.map fun a => ⟨a.key, a.writable⟩

/-- The account headers of `inputMem` are the ones lean-svm's serializer derives for this chain and these metas. -/
theorem specs_agree : txAccSpecs chain metas [] = specs := by decide +kernel

/-- Stand-in for Core used only by this witness (not an assumption of any theorem): `ClaimReward` moves `amount`
    from the market's `rewardAccrued` and the dex vault to the destination token account; `DepositCollateral`
    moves `amount` from the source token account into the dex vault. Any other call fails. -/
def standInCore : VerifyCpiHandler := fun mem inv =>
  let op := mem inv.dataPtr
  let amount := memReadU64 mem (inv.dataPtr + 1)
  let dataAt (i : Nat) : UInt64 := ((inv.infos[i]?).map (·.dataPtr)).getD 0
  let add (m : UInt64 → UInt8) (p : UInt64) (sign : Bool) : UInt64 → UInt8 :=
    memWriteU64 m p (if sign then memReadU64 m p + amount else memReadU64 m p - amount)
  if op == IxOp.claimReward then
    (0, add (add (add mem (dataAt 1 + 304) false) (dataAt 4 + 64) false) (dataAt 5 + 64) true)
  else if op == IxOp.depositCollateral then
    (0, add (add mem (dataAt 3 + 64) false) (dataAt 5 + 64) true)
  else (1, mem)

/-- The transaction state: `inputMem`, the caller privileges and original data lengths as `serializeTx` sets them,
    `standInCore` as CPI handler and Core registered as a linked callee (committed writeback). -/
def start : SvmState :=
  { mem := inputMem
    stackSp := STACK_MEM_HI
    callerProgramId := pubkeyToBytes programKey
    cpiHandler := standInCore
    linkedCalleeProgs := [pubkeyToBytes coreKey]
    callerSlotPrivileges := pinCpiCallerSlots fun p =>
      ((List.range specs.length).find? fun i => p == accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset).bind fun i =>
        (specs[i]?).map fun spec => (spec.isSigner != 0, spec.isWritable != 0)
    callerSlotOrigDataLens := origDataLensOfSpecs ACC_MEM_LO specs }


/-- Treasury +960,000 (`floor(20 %)`), escrow 0, `rewardAccrued` 0, dex vault -960,000 net, three CPIs. -/
def runFacts (t : SvmState) : Bool :=
  t.readU64 ((ptr 4).dataPtr + 64) == 960000 && t.readU64 ((ptr 3).dataPtr + 64) == 0 &&
  t.readU64 ((ptr 0).dataPtr + Market.rewardAccruedOff) == 0 &&
  t.readU64 ((ptr 8).dataPtr + 64) == dexVaultStart - 960000 && t.cpiTrace.length == 3

def checkRun : SvmStep Unit → Bool
  | .ok () t => runFacts t
  | .err _ _ => false

theorem exists_of_checkRun {x : SvmStep Unit} (h : checkRun x = true) : ∃ t, x = .ok () t ∧ runFacts t = true := by
  cases x with
  | ok u t => cases u; exact ⟨t, rfl, h⟩
  | err _ _ => cases h

/-! ### Helpers -/

def isOk {α : Type} : SvmStep α → Bool
  | .ok _ _ => true
  | .err _ _ => false

theorem exists_of_isOk {α : Type} {x : SvmStep α} (h : isOk x = true) : ∃ a t, x = .ok a t := by
  cases x with
  | ok a t => exact ⟨a, t, rfl⟩
  | err _ _ => cases h


def stateOf {α : Type} : SvmStep α → SvmState
  | .ok _ t => t
  | .err _ t => t

/-- Output perturbation used by the negative controls: `t` with the `u64` at `p` replaced by `v`. -/
def perturb (t : SvmState) (p v : UInt64) : SvmState := t.writeU64 p v

theorem perturb_reads (t : SvmState) (p v : UInt64) : (perturb t p v).readU64 p = v :=
  SvmState.readU64_writeU64_same t p v

/-! ### Witnesses and negative controls: source definition and Nat model (FeeSplitterProofs) -/

section Proofs
open PerpUpCurveFirst.FeeSplitterProofs

theorem negative_constants : ¬ ((2001 : UInt64).toNat = 2000 ∧ FeeSplitter.BPS_DEN.toNat = 10000) := by decide

/-- A perturbed treasury amount (one atom more) on fee 4,800,002 fails Theorem 1. -/
theorem negative_treasuryShare_toNat : ¬ ((treasuryShare 4800002 + 1).toNat = treasuryNat (4800002 : UInt64).toNat) := by
  decide

/-- A perturbed function `fee + 1` fails Theorem 2 at fee 7. -/
theorem negative_treasuryShare_le : ¬ ((7 : UInt64) + 1 ≤ 7) := by decide

theorem negative_lpShare_toNat :
    ¬ ((4800002 - treasuryShare 4800002 + 1 : UInt64).toNat = lpNat (4800002 : UInt64).toNat) := by decide

theorem negative_split_sums_nat : ¬ (treasuryNat 4800002 + 1 + lpNat 4800002 = 4800002) := by decide

theorem negative_split_sums : ¬ ((treasuryShare 4800002 + 1) + (4800002 - treasuryShare 4800002) = (4800002 : UInt64)) := by
  decide

/-- The ceiling instead of the floor fails Theorem 4 at fee 1. -/
theorem negative_treasury_floor : ¬ ((1 * 2000 + 9999) / 10000 * 10000 ≤ 1 * 2000 ∧
    1 * 2000 < ((1 * 2000 + 9999) / 10000 + 1) * 10000) := by decide

theorem negative_lp_at_least_80_percent : ¬ (1 * 8000 ≤ (1 - (1 * 2000 + 9999) / 10000) * 10000 ∧
    (1 - (1 * 2000 + 9999) / 10000) * 10000 < 1 * 8000 + 10000) := by decide

theorem witness_lp_pos : 0 < (1 : Nat) ∧ 0 < lpNat 1 := ⟨by decide, lp_pos 1 (by decide)⟩

/-- Everything to the treasury (`lp = fee - fee`) fails Theorem 5 at fee 1. -/
theorem negative_lp_pos : ¬ (0 < (1 : Nat) - 1) := by decide

theorem negative_treasuryShare_boundaries : ¬ (treasuryShare 5 + 1 = 1) := by decide

def modelState : CrankModel := { dexVault := 10_000_000, rewards := 4800002, capital := 1000, escrow := 7, treasury := 3 }

/-- The model crank with one extra atom to the treasury: the perturbed output of the negative controls. -/
def perturbedCrank (s : CrankModel) : CrankModel := { crank s with treasury := (crank s).treasury + 1 }

theorem witness_model_conserves : Backed modelState := by unfold Backed; decide

theorem negative_model_conserves :
    ¬ ((perturbedCrank modelState).dexVault + (perturbedCrank modelState).escrow + (perturbedCrank modelState).treasury =
      modelState.dexVault + modelState.escrow + modelState.treasury) := by decide

theorem witness_model_pays : modelState.rewards ≠ 0 := by decide

theorem negative_model_pays :
    ¬ ((perturbedCrank modelState).treasury = modelState.treasury + modelState.rewards * 2000 / 10000) := by decide

theorem negative_model_idempotent : ¬ (perturbedCrank (perturbedCrank modelState) = perturbedCrank modelState) := by
  decide

theorem negative_model_capital_nondecreasing :
    ¬ (modelState.capital ≤ ({ crank modelState with capital := modelState.capital - 1 } : CrankModel).capital) := by
  decide

theorem witness_model_capital_rises : modelState.rewards ≠ 0 := by decide

theorem negative_model_capital_rises : ¬ (modelState.capital < ({ crank modelState with capital := modelState.capital } : CrankModel).capital) := by
  decide

end Proofs

/-! ### Witnesses and negative controls: source semantics (FeeSplitterSource) -/

open PerpUpCurveFirst.FeeSplitterSource

theorem witness_bind_ok : ((pure 2 >>= fun x => pure (x + 1)) : SolanaM Nat) start = .ok 3 start := rfl
theorem witness_load_ok : loadU64 ACC_MEM_LO 0 start = .ok (start.readU64 (ACC_MEM_LO + 0)) start := rfl
theorem witness_require_ok : SolanaM.require true 1 start = .ok () start := rfl
theorem witness_checkedAdd_ok : checkedAdd64 1 2 start = .ok 3 start := rfl
theorem witness_readU64_congr : ({ start with logs := ["other"] } : SvmState).mem = start.mem := rfl

theorem witness_parse_first : ∃ count market ix program s',
    Input.parseIxOnly ACC_MEM_LO start = .ok (count, market, ix, program) s' := by
  obtain ⟨⟨count, market, ix, program⟩, s', h⟩ :=
    exists_of_isOk (x := Input.parseIxOnly ACC_MEM_LO start) (by decide +kernel)
  exact ⟨count, market, ix, program, s', h⟩

def rewardPtr : UInt64 := (Input.firstAccount ACC_MEM_LO).dataPtr + Market.rewardAccruedOff

/-- The same run with `rewardAccrued` perturbed to 1 in the output fails S2. -/
theorem negative_crank_clears_reward :
    ¬ ((perturb (stateOf (FeeSplitter.crank ACC_MEM_LO start)) rewardPtr 1).readU64 rewardPtr = 0) := by
  rw [perturb_reads]
  decide

def payOutRun : SvmStep Unit :=
  payOut (ptr 0) (ptr 1) (ptr 2) (ptr 3) (ptr 4) (ptr 5) (ptr 6) (ptr 7) (ptr 8) (ptr 9) (ptr 10) fee bump start

def escrowAmountPtr : UInt64 := (ptr 3).dataPtr + 64

theorem perturbed_escrow : (perturb (stateOf payOutRun) escrowAmountPtr 1).readU64 escrowAmountPtr = 1 :=
  perturb_reads _ _ _

/-- The same run with the escrow balance perturbed to 1 in the output fails S1. -/
theorem negative_payOut_spec :
    ¬ PayOutPost (ptr 0) (ptr 1) (ptr 2) (ptr 3) (ptr 4) (ptr 5) (ptr 6) (ptr 7) (ptr 8) (ptr 9) (ptr 10) fee bump start
      (perturb (stateOf payOutRun) escrowAmountPtr 1) := by
  rintro ⟨_, _, s₃, -, -, -, -, -, zero, -, sameMem, -⟩
  have h := Step.readU64_congr escrowAmountPtr sameMem
  rw [perturbed_escrow] at h
  unfold escrowAmountPtr at h
  rw [zero] at h
  exact absurd h (by decide)

end PerpUpCurveFirst.FeeSplitterSanity
