/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Checks on the statements that begin with the loader. An `AssertEmptiedV1` with four accounts, three of them stored, is built
  from bytes, loaded by the runtime model and run from the entry point. The `#guard` lines evaluate which instructions are
  accepted and which are refused: tests by evaluation, not proofs. That the premise `Small` holds of this instruction is proved.
-/
import PerpUpG0004.LoaderEmptied
import PerpUpG0004.LoaderWrapper

set_option autoImplicit false

namespace PerpUpG0004.LoaderChecks

open LeanSVM LeanSVM.Verify PerpUpG0004.Loader

/-- Data of `size` bytes with these bytes at these places and zeros elsewhere. -/
def written (size : Nat) (parts : List (UInt64 × List UInt8)) : ByteArray :=
  ⟨(Array.range size).map fun i =>
    ((parts.find? fun p => p.1.toNat ≤ i && i < p.1.toNat + p.2.length).bind fun p => p.2[i - p.1.toNat]?).getD 0⟩

def named (n : UInt64) : Pubkey := ⟨n, 7, 7, 7⟩
def self : Pubkey := named 1
def pool : Pubkey := named 2
def wrapper : Pubkey := named 3
def release : Pubkey := named 4
def market : Pubkey := named 5
def mint : Pubkey := named 6

open PerpUpG0004.Verifier in
/-- What the chain stores: release, pool and share mint, with this many shares at `lockedShares`. The market is only a key here,
    which the Verifier accepts, because it does not check that account. -/
def stored (locked : UInt64) (k : Pubkey) : Option ChainAcct :=
  if k == release then some
    { key := k, owner := ⟨REGISTER_PROGRAM_0, REGISTER_PROGRAM_1, REGISTER_PROGRAM_2, REGISTER_PROGRAM_3⟩, lamports := 1
      data := written releaseSize.toNat [(0, u64ToLeBytes releaseMagic), (Rel.verifier, pubkeyToBytes self),
        (Rel.wrapper, pubkeyToBytes wrapper), (Rel.verifierIface, (u64ToLeBytes VERIFIER_INTERFACE.toUInt64).take 2),
        (Rel.schemaId, u64ToLeBytes SCHEMA), (Rel.componentCount, [COMPONENTS])] }
  else if k == pool then some
    { key := k, owner := wrapper, lamports := 2
      data := written poolSize.toNat [(0, u64ToLeBytes poolMagic), (Pool.market, pubkeyToBytes market),
        (Pool.release, pubkeyToBytes release), (Pool.shareMint, pubkeyToBytes mint), (Pool.lockedShares, u64ToLeBytes locked)] }
  else if k == mint then some
    { key := k, owner := ⟨TOKEN_PROGRAM_0, TOKEN_PROGRAM_1, TOKEN_PROGRAM_2, TOKEN_PROGRAM_3⟩, lamports := 3
      data := written mintSize.toNat [(Mnt.initialized, [1])] }
  else none

theorem stored_key (n : UInt64) (k : Pubkey) (a : ChainAcct) (h : stored n k = some a) : a.key = k := by
  unfold stored at h
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  · cases h

/-- The instruction: the accounts named, whether each may be written, who signs, the data and the shares locked. -/
def asked (accounts : List (Pubkey × Bool)) (signers : List Pubkey) (data : List UInt8) (locked : UInt64) : Instr where
  chain := { accts := stored locked, keysConsistent := stored_key locked }
  metas := accounts.map fun a => ⟨a.1, a.2⟩
  signers := signers
  data := ⟨data.toArray⟩
  program := self
  answers := defaultCpiHandler

def four : List (Pubkey × Bool) := [(release, false), (market, false), (pool, false), (mint, false)]

/-- The code with which the Verifier refuses the instruction, or none if it accepts it. -/
def answer (x : Instr) : Option UInt64 :=
  match Verifier.entrypoint ACC_MEM_LO x.state with
  | .ok _ _ => none
  | .err e _ => some e

/- The assertion about a pool without a share is accepted, from the state that the loader makes. -/
#guard answer (asked four [] [4] 0) == none
/- One locked share, a repeated account, one account less or more, one byte of data more, none, or another operation: refused. -/
#guard answer (asked four [] [4] 1) != none
#guard answer (asked (four.set 1 (release, false)) [] [4] 0) == some Verifier.errMalformed
#guard answer (asked (four.take 3) [] [4] 0) == some Verifier.errMalformed
#guard answer (asked (four ++ [(self, false)]) [] [4] 0) == some Verifier.errMalformed
#guard answer (asked four [] [4, 0] 0) == some Verifier.errMalformed
#guard answer (asked four [] [] 0) == some Verifier.errMalformed
#guard answer (asked four [] [5] 0) == some Err.invalidInstructionData
/- An account that may be written, first or later in the list, or that signs: refused. -/
#guard answer (asked (four.set 0 (release, true)) [] [4] 0) == some Verifier.errPrivilege
#guard answer (asked (four.set 3 (mint, true)) [] [4] 0) == some Verifier.errPrivilege
#guard answer (asked four [market] [4] 0) == some Verifier.errPrivilege

/-- What the Wrapper's walk with permitted pairs lists for the accounts of an instruction: for each position the entry of the
    input that it holds, or the code of the refusal. The list stands 512 bytes below the top of the stack. -/
def listed (accounts : List Pubkey) (aliases : UInt64) : List Nat ⊕ UInt64 :=
  let x := asked (accounts.map (·, false)) [] [0] 0
  let arr : UInt64 := UInt64.ofNat (TOP - 512)
  match Wrapper.collectPaired (x.slot 0) arr (UInt64.ofNat accounts.length) aliases x.state with
  | .ok _ s => .inl ((List.range accounts.length).map fun i =>
      ((List.range accounts.length).find? fun j => s.readU64 (arr + 8 * UInt64.ofNat i) == x.slot j).getD 99)
  | .err e _ => .inr e

/- With the pair (3, 1), position 3 may repeat position 1 and holds its entry. It need not, and no other repetition passes. -/
#guard listed [pool, market, mint, market] 0x0103 matches .inl [0, 1, 2, 1]
#guard listed [pool, market, mint, release] 0x0103 matches .inl [0, 1, 2, 3]
#guard listed [pool, market, mint, pool] 0x0103 matches .inr _
#guard listed [pool, market, market, mint] 0x0103 matches .inr _
#guard listed [pool, market, mint, market] 0 matches .inr _

/-- The premise `Small` holds of the accepted instruction. -/
theorem small_met : (asked four [] [4] 0).Small := by
  refine small_of_limits (by decide) (fun m l => ?_) (by decide)
  have sized (n : Nat) (p : List (UInt64 × List UInt8)) : (written n p).size = n := by simp [written, ByteArray.size]
  have known (k : Pubkey) : ((asked four [] [4] 0).chain.acctOrEmpty k).data.size ≤ 10485760 := by
    unfold Chain.acctOrEmpty
    show (match stored 0 k with | some a => a | none => _).data.size ≤ _
    unfold stored
    split
    · rename_i q
      split at q
      · cases q; simp only [sized]; decide
      split at q
      · cases q; simp only [sized]; decide
      split at q
      · cases q; simp only [sized]; decide
      · cases q
    · exact Nat.zero_le _
  exact known m.key

end PerpUpG0004.LoaderChecks
