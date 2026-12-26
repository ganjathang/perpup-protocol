/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  One operation of the Verifier told in terms of the chain alone, without a word about memory: what an accepted
  `AssertEmptiedV1` says about the accounts that the instruction names.
-/
import PerpUpG0004.EmptiedProofs
import PerpUpG0004.LoaderVerifier

set_option autoImplicit false

namespace PerpUpG0004.Loader.Verifier

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Loader PerpUpG0004.Verifier

variable {x : Instr}

/-- What an accepted `AssertEmptiedV1` says of the release (0), the pool (2) and the share mint (3) as the chain stores them, and of
    the key given for the market (1). The market's account is not checked: nothing is said of its owner, length or data, nor that
    the chain stores one. -/
structure EmptiedOnChain (x : Instr) : Prop where
  four : x.metas.length = 4
  different : Different x 4
  readOnly : ReadOnly x 4
  releaseSize : (x.account 0).data.size = releaseSize.toNat
  poolSize : (x.account 2).data.size = poolSize.toNat
  mintSize : (x.account 3).data.size = mintSize.toNat
  register : (x.account 0).owner = ⟨REGISTER_PROGRAM_0, REGISTER_PROGRAM_1, REGISTER_PROGRAM_2, REGISTER_PROGRAM_3⟩
  /-- The release names the program that runs as its Verifier. -/
  verifier : byteArrayReadPubkey (x.account 0).data Rel.verifier.toNat = x.program
  owner : (x.account 2).owner = byteArrayReadPubkey (x.account 0).data Rel.wrapper.toNat
  /-- The pool names the key that is given for the market. -/
  market : byteArrayReadPubkey (x.account 2).data Pool.market.toNat = x.key 1
  release : byteArrayReadPubkey (x.account 2).data Pool.release.toNat = x.key 0
  shareMint : byteArrayReadPubkey (x.account 2).data Pool.shareMint.toNat = x.key 3
  token : (x.account 3).owner = ⟨TOKEN_PROGRAM_0, TOKEN_PROGRAM_1, TOKEN_PROGRAM_2, TOKEN_PROGRAM_3⟩
  initialized : byteArrayRead (x.account 3).data Mnt.initialized.toNat = 1
  supply : byteArrayReadU64 (x.account 3).data Mnt.supply.toNat = 0
  locked : byteArrayReadU64 (x.account 2).data Pool.lockedShares.toNat = 0
  pending : byteArrayReadU64 (x.account 2).data Pool.pendingRedeem.toNat = 0
  owed : byteArrayReadU64 (x.account 2).data Pool.owedShares.toNat = 0

/-- **An accepted `AssertEmptiedV1`, from the loader's state.** If the entry point accepts an instruction whose data begins with
    the byte 4, the chain stores release, pool and share mint as `EmptiedOnChain` says: the pool that names this release, this
    share mint and the key given for the market has no share, neither minted nor locked, pending or owed. -/
theorem emptied_on_chain (b : x.Small) {u : Unit} {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok u t)
    (op : byteArrayRead x.data 0 = 4) : EmptiedOnChain x := by
  rcases from_loader b with r | r
  · exact absurd h (r u t)
  generalize entrypoint ACC_MEM_LO x.state = run at h r
  cases r with
  | graduation o _ => rw [op] at o; exact absurd o (by decide)
  | release o _ _ => rw [op] at o; exact absurd o (by decide)
  | operating o _ => rw [op] at o; exact absurd o (by decide)
  | resolved o _ => rw [op] at o; exact absurd o (by decide)
  | @emptied s arr _ g =>
    obtain ⟨-, e⟩ := EmptiedProofs.assert_emptied_reads h
    have s0 : Shows x s (s.readU64 (arr + 8 * 0)) 0 := g.handed.shows b 0 (by decide)
    have s1 : Shows x s (s.readU64 (arr + 8 * 1)) 1 := g.handed.shows b 1 (by decide)
    have s2 : Shows x s (s.readU64 (arr + 8 * 2)) 2 := g.handed.shows b 2 (by decide)
    have s3 : Shows x s (s.readU64 (arr + 8 * 3)) 3 := g.handed.shows b 3 (by decide)
    have z0 : releaseSize.toNat = (x.account 0).data.size := (congrArg UInt64.toNat e.releaseSize).symm.trans s0.size
    have z2 : poolSize.toNat = (x.account 2).data.size := (congrArg UInt64.toNat e.poolSize).symm.trans s2.size
    have z3 : mintSize.toNat = (x.account 3).data.size := (congrArg UInt64.toNat e.shares.size).symm.trans s3.size
    have c0 : releaseSize.toNat = 544 := rfl
    have c2 : poolSize.toNat = 640 := rfl
    have c3 : mintSize.toNat = 82 := rfl
    have in0 (o : UInt64) (l : o.toNat + 32 ≤ 544) := s0.name (o := o) (by rw [← z0, c0]; exact l)
    have in2 (o : UInt64) (l : o.toNat + 32 ≤ 640) := s2.name (o := o) (by rw [← z2, c2]; exact l)
    have word (o : UInt64) (l : o.toNat + 8 ≤ 640) := s2.word (o := o) (by rw [← z2, c2]; exact l)
    exact {
      four := g.all
      different := g.different
      readOnly := g.readOnly
      releaseSize := z0.symm
      poolSize := z2.symm
      mintSize := z3.symm
      register := s0.owner.symm.trans e.register
      verifier := ((in0 Rel.verifier (by decide)).symm.trans e.verifier).trans (g.handed.keeps.program_key b)
      owner := (s2.owner.symm.trans e.owner).trans (in0 Rel.wrapper (by decide))
      market := ((in2 Pool.market (by decide)).symm.trans e.market).trans s1.key
      release := ((in2 Pool.release (by decide)).symm.trans e.release).trans s0.key
      shareMint := ((in2 Pool.shareMint (by decide)).symm.trans e.shareMint).trans s3.key
      token := s3.owner.symm.trans e.shares.token
      initialized := (s3.byte (o := Mnt.initialized) (by rw [← z3, c3]; decide)).symm.trans e.shares.initialized
      supply := (s3.word (o := Mnt.supply) (by rw [← z3, c3]; decide)).symm.trans e.shares.supply
      locked := (word Pool.lockedShares (by decide)).symm.trans e.shares.locked
      pending := (word Pool.pendingRedeem (by decide)).symm.trans e.shares.pending
      owed := (word Pool.owedShares (by decide)).symm.trans e.shares.owed }

end PerpUpG0004.Loader.Verifier
