/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The start of a pool's history, from the state that the runtime model's loader makes: the pool that an accepted
  `AssertGraduationV1` names is a fresh one (`LpHistory.Fresh`), told of the accounts as the chain stores them.
-/
import PerpUpG0004.LoaderVerifier
import PerpUpG0004.LpHistory
import PerpUpG0004.VerifierReads

set_option autoImplicit false

namespace PerpUpG0004.Loader.Verifier

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Loader PerpUpG0004.Verifier
open PerpUpG0004.LpBank PerpUpG0004.LpHistory PerpUpG0004.VerifierReads
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.LpAddress (Place)

variable {x : Instr}

/-- The accounts of the chain, by public key, as the statements about a pool's history read them. -/
def bankOf (c : Chain) : Bank := fun k =>
  { owner := (c.acctOrEmpty k).owner
    size := UInt64.ofNat (c.acctOrEmpty k).data.size
    word := fun o => if o.toNat + 8 ≤ (c.acctOrEmpty k).data.size ∧ o.toNat ≤ 4096 then
      byteArrayReadU64 (c.acctOrEmpty k).data o.toNat else 0 }

/-- An account that the loader wrote is seen as the chain stores it. -/
theorem shows_image {s : SvmState} {a : UInt64} {i : Nat} (h : Shows x s a i) : image s a = bankOf x.chain (x.key i) := by
  have size : s.readU64 (a + 80) = UInt64.ofNat (x.account i).data.size := by rw [← h.size, UInt64.ofNat_toNat]
  unfold image bankOf
  rw [h.owner, h.size]
  congr 1
  funext o
  by_cases l : o.toNat + 8 ≤ (x.account i).data.size ∧ o.toNat ≤ 4096
  · rw [ite_eq_left l]; exact (h.word l.1).trans (ite_eq_left l).symm
  · rw [ite_eq_right l]; exact (ite_eq_right l).symm

/-- An account above the stack is seen as before. -/
theorem image_later {s t : SvmState} {a : UInt64} {k : Nat} (w : Went k s t) (low : s.stackSp.toNat ≤ a.toNat) (high : a.toNat < 2 ^ 63) :
    image t a = image s a := by
  have p (o : UInt64) (l : o.toNat ≤ 5000) : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  have p40 := p 40 (by decide); have p80 := p 80 (by decide); have p88 := p 88 (by decide)
  have c40 : (40 : UInt64).toNat = 40 := rfl
  have c80 : (80 : UInt64).toNat = 80 := rfl
  have c88 : (88 : UInt64).toNat = 88 := rfl
  unfold image
  rw [w.key (by omega) (by omega), w.r64 (by omega) (by omega)]
  congr 1
  funext o
  by_cases l : o.toNat + 8 ≤ (s.readU64 (a + 80)).toNat ∧ o.toNat ≤ 4096
  · have q : (a + 88 + o).toNat = a.toNat + 88 + o.toNat := by rw [plus (by omega)]; omega
    rw [ite_eq_left l, ite_eq_left l, w.r64 (by omega) (by omega)]
  · rw [ite_eq_right l, ite_eq_right l]

/-- **The pool of an accepted graduation is a fresh one.** If the Verifier accepts an instruction whose data begins with the byte 0,
    then in the accounts that the chain stores, the pool (account 2) with the release escrow (account 12) and the program that the
    release (account 0) names as its Wrapper is `Fresh`: nothing locked, no epoch, nothing unpaid, the escrow the pool's own.

    Three things are premises, because the Verifier does not look at them: the share mint that the Curve names is not the release
    escrow, no lot of this pool holds shares yet, and no record of an epoch stands at an address of this pool. -/
theorem graduated_on_chain (b : x.Small) {u : Unit} {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok u t)
    (op : byteArrayRead x.data 0 = 0) (shares : byteArrayReadPubkey x.data Dat.shareMint.toNat ≠ x.key 12)
    (none : ∀ k, ¬ Live (byteArrayReadPubkey (x.account 0).data Rel.wrapper.toNat) (x.key 2) (bankOf x.chain k))
    (blank : ∀ n k, Place (byteArrayReadPubkey (x.account 0).data Rel.wrapper.toNat) (x.key 2) n k →
      ¬ Record (byteArrayReadPubkey (x.account 0).data Rel.wrapper.toNat) n (bankOf x.chain k)) :
    Fresh (byteArrayReadPubkey (x.account 0).data Rel.wrapper.toNat) (x.key 2) (x.key 12) (bankOf x.chain) := by
  rcases from_loader b with r | r
  · exact absurd h (r u t)
  generalize entrypoint ACC_MEM_LO x.state = run at h r
  cases r with
  | release o _ _ => rw [op] at o; exact absurd o (by decide)
  | operating o _ => rw [op] at o; exact absurd o (by decide)
  | resolved o _ => rw [op] at o; exact absurd o (by decide)
  | emptied o _ => rw [op] at o; exact absurd o (by decide)
  | @graduation s arr _ g =>
    have deep := g.handed.deep; have low := g.handed.low; have high := g.handed.high
    have top : TOP = 0x300000000 := rfl
    obtain ⟨sa, sb, sc, sd, C⟩ := graduation_checks h (by omega) (by omega)
    obtain ⟨wa, wb, wc, wd⟩ := C.before
    have listed {y : SvmState} (w : Went 3000 s y) (i : UInt64) (l : i.toNat < 14) : y.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := by
      have e : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; show 8 * i.toNat % 2 ^ 64 = _; omega
      have p : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by rw [plus (by omega), e]
      exact w.r64 (by omega) (by omega)
    have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have place (i : UInt64) (l : i.toNat < 14) : s.stackSp.toNat ≤ (s.readU64 (arr + 8 * i)).toNat ∧ (s.readU64 (arr + 8 * i)).toNat < 2 ^ 62 := by
      have acc := (g.handed.input b).acc i l
      exact ⟨by have := acc.1; omega, by have := acc.2; omega⟩
    have seen {y : SvmState} (w : Went 3000 s y) (i : UInt64) (l : i.toNat < 14) : image y (role y arr i) = bankOf x.chain (x.key i.toNat) := by
      show image y (y.readU64 (arr + 8 * i)) = _
      rw [listed w i l, image_later w (place i l).1 (by have := (place i l).2; omega)]
      exact shows_image (g.handed.shows b i l)
    have named {y : SvmState} (w : Went 3000 s y) (i : UInt64) (l : i.toNat < 14) : nameOf y arr i = x.key i.toNat := by
      have e : (s.readU64 (arr + 8 * i) + 8).toNat = (s.readU64 (arr + 8 * i)).toNat + 8 := plus (by have := (place i l).2; simp; omega)
      show readPubkey y (y.readU64 (arr + 8 * i) + 8) = _
      rw [listed w i l, w.key (by have := (place i l).1; omega) (by have := (place i l).2; omega)]
      exact (g.handed.shows b i l).key
    obtain ⟨r, rel⟩ := C.release
    obtain ⟨-, -, -, relSize, -⟩ := EmptiedProofs.release_read rel
    have a0 := g.handed.shows b 0 (by decide)
    have p0 := place 0 (by decide)
    have over (o : UInt64) (l : o.toNat ≤ 1000) : (s.readU64 (arr + 8 * 0) + o).toNat = (s.readU64 (arr + 8 * 0)).toNat + o.toNat := plus (by omega)
    have o80 := over 80 (by decide)
    have o88 : (s.readU64 (arr + 8 * 0) + 88).toNat = (s.readU64 (arr + 8 * 0)).toNat + 88 := over 88 (by decide)
    have c : Rel.wrapper.toNat ≤ 500 := by decide
    have c80 : (80 : UInt64).toNat = 80 := rfl
    rw [listed wa 0 (by decide), wa.r64 (by omega) (by omega)] at relSize
    have len0 : (x.account 0).data.size = 544 := a0.size.symm.trans (congrArg UInt64.toNat relSize)
    refine graduated_fresh (a := sa) (b := sb) (c := sc) (d := sd) (arr := arr) (data := x.dataAt) {
      record := ⟨sa, C.record⟩
      id := ?_
      shown := seen wa 2 (by decide)
      keys := ⟨(), sb, ?_⟩
      names := ⟨seen wb 2 (by decide), named wb 12 (by decide)⟩
      apart := ?_
      shares := ?_
      zeros := ⟨(), sc, ?_⟩
      still := seen wc 2 (by decide)
      escrow := ⟨(), sd, C.escrow⟩
      till := seen wd 12 (by decide)
      owner := named wd 2 (by decide)
      none := none
      blank := blank }
    · have e : (s.readU64 (arr + 8 * 0) + 88 + Rel.wrapper).toNat = (s.readU64 (arr + 8 * 0)).toNat + 88 + Rel.wrapper.toNat := by
        rw [plus (by omega), o88]
      rw [listed wa 0 (by decide), wa.key (by omega) (by omega)]
      exact a0.name (o := Rel.wrapper) (by rw [show (UInt64.toNat 0) = 0 from rfl, len0]; decide)
    · have := C.keys
      rwa [show sa.readU64 (arr + 8 * 2) = role sb arr 2 from (listed wa 2 (by decide)).trans (listed wb 2 (by decide)).symm] at this
    · intro j m
      have lj : j.toNat < 14 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl | rfl | rfl <;> decide
      have ne : (12 : UInt64).toNat ≠ j.toNat := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl | rfl | rfl <;> decide
      intro e
      exact g.different.keys (by decide) lj ne (((named wb 12 (by decide)).symm.trans e).trans (named wb j lj))
    · have d := data_place b
      have c : Dat.shareMint.toNat + 32 ≤ Dat.size.toNat := by decide
      have z := g.size
      have e : (x.dataAt + Dat.shareMint).toNat = x.dataAt.toNat + Dat.shareMint.toNat := plus (by omega)
      rw [wb.key (by omega) (by omega), g.handed.keeps.data_key b (o := Dat.shareMint) (by rw [g.size]; decide)]; exact shares
    · have := C.zeros
      rwa [show sa.readU64 (arr + 8 * 2) = role sc arr 2 from (listed wa 2 (by decide)).trans (listed wc 2 (by decide)).symm] at this

end PerpUpG0004.Loader.Verifier
