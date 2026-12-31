/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What an accepted `AssertResolvedV1` says about the accounts that the instruction names, in terms of the chain alone.
-/
import PerpUpG0004.ResolvedProofs
import PerpUpG0004.LoaderVerifier

set_option autoImplicit false

namespace PerpUpG0004.Loader.Verifier

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Loader PerpUpG0004.Verifier

variable {x : Instr}

theorem half_word {s : SvmState} {a : UInt64} {i : Nat} (h : Shows x s a i) {o : UInt64} (l : o.toNat + 4 ≤ (x.account i).data.size) :
    s.readU32 (a + 88 + o) = byteArrayReadU32 (x.account i).data o.toNat := MemBytes.readU32_byteArray_at_of_mem l h.bytes

/-- Account 1 holds the market that the pool, account 2, names by number, in the DEX of the release, account 0. -/
def MarketOfPool (x : Instr) : Prop :=
  byteArrayReadPubkey (x.account 1).data Mkt.dex.toNat = byteArrayReadPubkey (x.account 0).data Rel.preState.toNat ∧
    byteArrayReadU64 (x.account 1).data Mkt.marketId.toNat = byteArrayReadU64 (x.account 2).data Pool.marketId.toNat

/-- The four ways in which the market has ended, as the chain stores it. -/
inductive MarketEnded (x : Instr) : Prop
  /-- The account is not Core's any more. -/
  | left (owner : (x.account 1).owner ≠ byteArrayReadPubkey (x.account 0).data Rel.core.toNat)
  /-- Core has closed it. -/
  | closed (long : 4 ≤ (x.account 1).data.size) (marker : byteArrayReadU32 (x.account 1).data 0 = closedMagic)
  /-- Core keeps another market there. -/
  | replaced (size : (x.account 1).data.size = marketSize.toNat) (marker : byteArrayReadU32 (x.account 1).data 0 = marketMagic)
      (other : ¬ MarketOfPool x)
  /-- It is the pool's market and Core has resolved it. -/
  | resolved (size : (x.account 1).data.size = marketSize.toNat) (marker : byteArrayReadU32 (x.account 1).data 0 = marketMagic)
      (same : MarketOfPool x) (status : byteArrayRead (x.account 1).data Mkt.status.toNat = 2)

/-- What an accepted `AssertResolvedV1` says of the release (0), the market (1) and the pool (2) as the chain stores them. -/
structure ResolvedOnChain (x : Instr) : Prop where
  three : x.metas.length = 3
  different : Different x 3
  readOnly : ReadOnly x 3
  releaseSize : (x.account 0).data.size = releaseSize.toNat
  poolSize : (x.account 2).data.size = poolSize.toNat
  register : (x.account 0).owner = ⟨REGISTER_PROGRAM_0, REGISTER_PROGRAM_1, REGISTER_PROGRAM_2, REGISTER_PROGRAM_3⟩
  /-- The release names the program that runs as its Verifier. -/
  verifier : byteArrayReadPubkey (x.account 0).data Rel.verifier.toNat = x.program
  owner : (x.account 2).owner = byteArrayReadPubkey (x.account 0).data Rel.wrapper.toNat
  market : byteArrayReadPubkey (x.account 2).data Pool.market.toNat = x.key 1
  release : byteArrayReadPubkey (x.account 2).data Pool.release.toNat = x.key 0
  ended : MarketEnded x

/-- **An accepted `AssertResolvedV1`, from the loader's state.** If the entry point accepts an instruction whose data begins with
    the byte 3, the chain stores release, market and pool as `ResolvedOnChain` says: the market that the pool of this release
    names has ended. -/
theorem resolved_on_chain (b : x.Small) {u : Unit} {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok u t)
    (op : byteArrayRead x.data 0 = 3) : ResolvedOnChain x := by
  rcases from_loader b with r | r
  · exact absurd h (r u t)
  generalize entrypoint ACC_MEM_LO x.state = run at h r
  cases r with
  | graduation o _ => rw [op] at o; exact absurd o (by decide)
  | release o _ _ => rw [op] at o; exact absurd o (by decide)
  | emptied o _ => rw [op] at o; exact absurd o (by decide)
  | @resolved s arr _ g =>
    obtain ⟨-, e⟩ := ResolvedProofs.assert_resolved_reads h
    have s0 : Shows x s (s.readU64 (arr + 8 * 0)) 0 := g.handed.shows b 0 (by decide)
    have s1 : Shows x s (s.readU64 (arr + 8 * 1)) 1 := g.handed.shows b 1 (by decide)
    have s2 : Shows x s (s.readU64 (arr + 8 * 2)) 2 := g.handed.shows b 2 (by decide)
    have z0 : releaseSize.toNat = (x.account 0).data.size := (congrArg UInt64.toNat e.releaseSize).symm.trans s0.size
    have z2 : poolSize.toNat = (x.account 2).data.size := (congrArg UInt64.toNat e.poolSize).symm.trans s2.size
    have c0 : releaseSize.toNat = 544 := rfl
    have c2 : poolSize.toNat = 640 := rfl
    have c1 : marketSize.toNat = 456 := rfl
    have in0 (o : UInt64) (l : o.toNat + 32 ≤ 544) := s0.name (o := o) (by rw [← z0, c0]; exact l)
    have in2 (o : UInt64) (l : o.toNat + 32 ≤ 640) := s2.name (o := o) (by rw [← z2, c2]; exact l)
    have first (l : 4 ≤ (x.account 1).data.size) : s.readU32 (s.readU64 (arr + 8 * 1) + 88) = byteArrayReadU32 (x.account 1).data 0 := by
      have q := half_word s1 (o := 0) (by simpa using l)
      rwa [UInt64.add_zero] at q
    have same (l : (x.account 1).data.size = marketSize.toNat) :
        ResolvedProofs.OfPool s (s.readU64 (arr + 8 * 1)) (s.readU64 (arr + 8 * 0) + 88) (s.readU64 (arr + 8 * 2) + 88) ↔ MarketOfPool x := by
      unfold ResolvedProofs.OfPool MarketOfPool
      rw [s1.name (o := Mkt.dex) (by rw [l]; decide), in0 Rel.preState (by decide), s1.word (o := Mkt.marketId) (by rw [l]; decide),
        s2.word (o := Pool.marketId) (by rw [← z2]; decide)]
    exact {
      three := g.all
      different := g.different
      readOnly := g.readOnly
      releaseSize := z0.symm
      poolSize := z2.symm
      register := s0.owner.symm.trans e.register
      verifier := ((in0 Rel.verifier (by decide)).symm.trans e.verifier).trans (g.handed.keeps.program_key b)
      owner := (s2.owner.symm.trans e.owner).trans (in0 Rel.wrapper (by decide))
      market := ((in2 Pool.market (by decide)).symm.trans e.ofMarket).trans s1.key
      release := ((in2 Pool.release (by decide)).symm.trans e.ofRelease).trans s0.key
      ended := by
        cases e.ended with
        | left owner => exact .left fun q => owner ((s1.owner.trans q).trans (in0 Rel.core (by decide)).symm)
        | closed long marker =>
          have l : 4 ≤ (x.account 1).data.size := by
            rw [← s1.size]
            exact UInt64.le_iff_toNat_le.mp long
          exact .closed l ((first l).symm.trans marker)
        | replaced size marker other =>
          have z1 := s1.size.symm.trans (congrArg UInt64.toNat size)
          exact .replaced z1 ((first (by rw [z1, c1]; decide)).symm.trans marker) fun q => other ((same z1).mpr q)
        | resolved size marker pool status =>
          have z1 := s1.size.symm.trans (congrArg UInt64.toNat size)
          exact .resolved z1 ((first (by rw [z1, c1]; decide)).symm.trans marker) ((same z1).mp pool)
            ((s1.byte (o := Mkt.status) (by rw [z1, c1]; decide)).symm.trans status) }

end PerpUpG0004.Loader.Verifier
