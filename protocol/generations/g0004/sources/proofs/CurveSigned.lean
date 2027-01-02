/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What the opener signed stays: no accepted instruction of the Curve but an opening changes a byte of the terms in the record of its
  curve, from the loader's state to the accounts as they are written back, and so no history that `Passed` describes does.
-/
import PerpUpG0004.CurveEndKeeps

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.CurveKeeps

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Loader PerpUpG0004.Curve
open PerpUpG0004.CurveOnce (curveAt curveOf in_use buy_record sell_record reopen_record sweep_record reset_record handover_record
  finalize_record)

/-! ### One accepted instruction -/

/-- The data of a record before and after: the same length, and the same bytes of the terms (`Term`). -/
structure Same (a b : ByteArray) : Prop where
  size : b.size = a.size
  terms : ∀ o : UInt64, Term o → byteArrayRead b o.toNat = byteArrayRead a o.toNat

theorem Same.refl (a : ByteArray) : Same a a := ⟨rfl, fun _ _ => rfl⟩
theorem Same.trans {a b c : ByteArray} (x : Same a b) (y : Same b c) : Same a c :=
  ⟨y.size.trans x.size, fun o m => (y.terms o m).trans (x.terms o m)⟩

/-- The data that the instruction `x`, with the state `t` at its end, leaves in the account under the key `k`. -/
def dataLeft (x : Instr) (t : SvmState) (k : Pubkey) : ByteArray := ((commitIx x.chain x.metas x.signers t).acctOrEmpty k).data

variable {x : Instr} {s t : SvmState} {arr : UInt64} {n : Nat}

theorem written_back (p : Laid x s arr n) {i : UInt64} (l : i.toNat < n) (few : i.toNat < x.metas.length)
    (size : (x.account i.toNat).data.size = curveSize.toNat) (stay : TermsStay (s.readU64 (arr + 8 * i)) s t) :
    Same (x.account i.toNat).data (dataLeft x t (x.key i.toNat)) := by
  have sh := p.shows i few
  have a := p.input.acc i l
  have a2 := a.2
  have n688 : curveSize.toNat = 688 := by decide
  cases w : metaIsWritable x.metas (x.key i.toNat) with
  | false =>
    have e : dataLeft x t (x.key i.toNat) = (x.account i.toNat).data := by
      unfold dataLeft Instr.account Chain.acctOrEmpty
      rw [commitIx_readOnly_eq _ _ _ _ w]
    rw [e]; exact .refl _
  | true =>
    obtain ⟨j, -, place, fj, key⟩ := p.place i few
    have stored : (commitIx x.chain x.metas x.signers t).accts (x.key i.toNat) = some (readChainAcctFromSlot t (x.key i.toNat)
        (s.readU64 (arr + 8 * i)) (x.chain.acctOrEmpty (x.key i.toNat)).executable) := by
      refine commitIx_slot t _ w _ fun j' hj key' nodup => ?_
      have hs : j' < x.specs.length := by rw [specs_length]; exact hj
      have q : j' = j := first_same ((first_iff hj hs).mp nodup) fj (((key_eq hj).trans key').trans key.symm)
      subst q; rw [place]; rfl
    generalize s.readU64 (arr + 8 * i) = y at sh a a2 stay stored
    have e80 : (y + 80).toNat = y.toNat + 80 := plus (n := 80) (by simp; omega)
    have long : t.readU64 (y + 80) = s.readU64 (y + 80) :=
      read64_same (by omega) fun z l1 l2 => stay z (.inl ⟨by omega, by omega⟩)
    have data : dataLeft x t (x.key i.toNat) = readByteArray t (y + 88) (s.readU64 (y + 80)).toNat := by
      unfold dataLeft Chain.acctOrEmpty
      rw [stored, ← long]
      rfl
    rw [data]
    refine ⟨(readByteArray_size _ _ _).trans sh.size, fun o m => ?_⟩
    have small := m.small
    have sz := sh.size
    rw [byteArrayRead_readByteArray t _ _ _ (by omega), UInt64.ofNat_toNat, stay _ (.inr ⟨o, m, rfl⟩)]
    have := sh.bytes o.toNat (by omega)
    rwa [UInt64.ofNat_toNat] at this

/-- **No accepted instruction of the Curve changes the terms of its curve.** Whatever instruction but `openCurve` the entry point
    accepts, with whatever accounts and whatever the called programs do, the curve account holds 688 bytes of data before and after
    it, and the same bytes of the coin, the target, both fees, the leverage, the price account, the kind, the offer and the epoch. -/
theorem accepted_keeps (b : x.Small) (h : entrypoint ACC_MEM_LO x.state = .ok () t) (later : byteArrayRead x.data 0 ≠ 0) :
    (curveOf x).data.size = curveSize.toNat ∧
      Same (curveOf x).data (dataLeft x t (x.key (curveAt (byteArrayRead x.data 0)))) := by
  have size := (CurveOnce.accepted_in_use b h later).size
  refine ⟨size, ?_⟩
  unfold curveOf at size ⊢
  cases Loader.Curve.accepted_ready b h with
  | opening o => exact absurd o.op later
  | @buying s arr o run p beside keys =>
    have room := p.room
    rw [o.op] at size ⊢
    exact written_back (i := 1) p (by decide) (by rw [o.accounts]; decide) size
      (buy_keeps p.input (by omega) p.top p.spaced p.lengths keys run)
  | @selling s arr o run p keys =>
    have room := p.room
    rw [o.op] at size ⊢
    exact written_back (i := 1) p (by decide) (by rw [o.accounts]; decide) size
      (sell_keeps p.input (by omega) p.top p.spaced p.lengths keys run)
  | @reopening s arr o run p =>
    have room := p.room
    rw [o.op] at size ⊢
    exact written_back (i := 0) p (by decide) (by rw [o.accounts]; decide) size
      (reopen_terms p.input (by omega) p.top p.spaced p.lengths run)
  | @sweeping s arr o run p keys =>
    have room := p.room
    rw [o.op] at size ⊢
    exact written_back (i := 0) p (by decide) (by rw [o.accounts]; decide) size
      (sweep_keeps p.input (by omega) p.top p.spaced p.lengths keys run)
  | @resetting s arr o run p keys =>
    have room := p.room
    rw [o.op] at size ⊢
    exact written_back (i := 0) p (by decide) (by rw [o.accounts]; decide) size
      (reset_keeps p.input (by omega) p.top p.spaced p.lengths keys run)
  | @handing s arr o run p pay keys =>
    have room := p.room
    rw [o.op] at size ⊢
    exact written_back (i := 0) p (by decide) (by rw [o.accounts]; decide) size
      (handover_keeps pay (by omega) p.spaced p.lengths keys run)
  | @finalizing s arr count o run tail p =>
    have room := p.room
    have least := tail.least
    have zero : (0 : UInt64).toNat = 0 := rfl
    have keys : CallRules.KeyApart s arr 0 commitWrites := by
      intro j m e
      have lj : j.toNat < 17 ∧ j.toNat ≠ 0 := by
        simp only [commitWrites, List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl <;> decide
      rw [(p.shows 0 (by rw [o.accounts]; omega)).key, (p.shows j (by rw [o.accounts]; omega)).key] at e
      exact tail.different.keys (by decide) lj.1 (fun q => lj.2 q.symm) e
    rw [o.op] at size ⊢
    exact written_back (i := 0) p (by omega) (by rw [o.accounts]; omega) size
      (finalize_keeps p.input (by omega) (by omega) p.top p.spaced p.lengths keys run)

/-! ### Any number of instructions after the opening -/

/-- **What happens to the data of the account `key` while the program `program` runs on it.** `Passed program key a d`: the data were
    `a` at first and are `d` now. A step is one accepted instruction from the loader's state, `openCurve` too, with `key` at the
    curve's position, or the one byte that an `openCurve` writes into the record of another curve (`markOvertaken`).

    What the steps leave out is a premise: the next instruction finds the data that the step before left. That transactions on a
    chain give such a history, also if the account is removed and made again, is not shown; the runtime lets only the program itself
    change the data of its account. -/
inductive Passed (program key : Pubkey) (a : ByteArray) : ByteArray → Prop
  | start : Passed program key a a
  | step {d : ByteArray} {x : Instr} {t : SvmState} : Passed program key a d → x.Small → x.program = program →
      x.key (curveAt (byteArrayRead x.data 0)) = key → (curveOf x).data = d → entrypoint ACC_MEM_LO x.state = .ok () t →
      Passed program key a (dataLeft x t key)
  | marked {d e : ByteArray} : Passed program key a d → e.size = d.size →
      (∀ i, i ≠ Crv.overtaken.toNat → byteArrayRead e i = byteArrayRead d i) → Passed program key a e

/-- **No history that `Passed` describes changes the terms of a curve**: a record in use keeps its length and the bytes of its terms. An
    `openCurve` is none of the steps, because it needs an account without data. -/
theorem terms_stay {program key : Pubkey} {a d : ByteArray} (used : a.size = curveSize.toNat) (h : Passed program key a d) :
    Same a d := by
  have big : curveSize.toNat = 688 := by decide
  induction h with
  | start => exact .refl _
  | @step d x t _ b _ here found run ih =>
    have size := ih.size
    by_cases op : byteArrayRead x.data 0 = 0
    · have empty := (CurveOnce.open_from_loader b run op).1
      unfold curveOf at found
      rw [op, show curveAt 0 = 1 from rfl] at found
      rw [← found] at size
      omega
    · have next := (accepted_keeps b run op).2
      rw [found, here] at next
      exact ih.trans next
  | @marked d e _ size same ih =>
    refine ih.trans ⟨size, fun o m => same _ fun q => ?_⟩
    have eleven : Crv.overtaken.toNat = 11 := rfl
    unfold Term at m
    omega

/-- A word and a key within the terms. -/
theorem Same.word {a b : ByteArray} (h : Same a b) {o : Nat} (z : o + 8 ≤ 688) (m : ∀ k : Fin 8, Term (UInt64.ofNat (o + k.val))) :
    byteArrayReadU64 b o = byteArrayReadU64 a o := by
  have e (k : Nat) (l : k < 8) : byteArrayRead b (o + k) = byteArrayRead a (o + k) := by
    have := h.terms _ (m ⟨k, l⟩)
    rwa [nat_off _ (show o + k < 4096 by omega)] at this
  have e0 := e 0 (by decide)
  rw [Nat.add_zero] at e0
  simp only [byteArrayReadU64, byteArrayReadU32, Nat.add_assoc, Nat.reduceAdd]
  rw [e0, e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide), e 6 (by decide), e 7 (by decide)]

theorem Same.key {a b : ByteArray} (h : Same a b) {o : Nat} (z : o + 32 ≤ 688) (m : ∀ k : Fin 32, Term (UInt64.ofNat (o + k.val))) :
    byteArrayReadPubkey b o = byteArrayReadPubkey a o := by
  have e (i : Nat) (l : i + 8 ≤ 32) : byteArrayReadU64 b (o + i) = byteArrayReadU64 a (o + i) :=
    h.word (by omega) fun k => by rw [Nat.add_assoc]; exact m ⟨i + k.val, by omega⟩
  have e0 := e 0 (by decide)
  rw [Nat.add_zero] at e0
  unfold byteArrayReadPubkey
  rw [e0, e 8 (by decide), e 16 (by decide), e 24 (by decide)]

/-- **A curve keeps the terms that its opener signed.** `x` is an accepted `Open`, `d` the data of its curve account after any
    number of accepted instructions of the Curve that follow (`Passed`). In `d` stand the coin, the target, the curve fee, the
    trading fee, the leverage, the price account and the kind that the data of `x` named at the bytes 1, 59, 67, 69, 71, 72 and 104.

    As in `opened_with_signed`, one thing is a premise: the System program gives the account the length that `x` orders. -/
theorem signed_terms_stay {x : Instr} {t : SvmState} {d : ByteArray} (b : x.Small) (sizes : CurveTerms.SystemSizes x)
    (h : entrypoint ACC_MEM_LO x.state = .ok () t) (op : byteArrayRead x.data 0 = 0)
    (later : Passed x.program (x.key 1) (dataLeft x t (x.key 1)) d) :
    byteArrayReadPubkey d Crv.mint.toNat = byteArrayReadPubkey x.data 1 ∧
      byteArrayReadU64 d Crv.target.toNat = byteArrayReadU64 x.data 59 ∧
      byteArrayReadU64 d Crv.feeBps.toNat = (byteArrayReadU16 x.data 67).toUInt64 ∧
      byteArrayReadU64 d Crv.tradingFeeBps.toNat = (byteArrayReadU16 x.data 69).toUInt64 ∧
      byteArrayReadU64 d Crv.leverage.toNat = (byteArrayRead x.data 71).toUInt64 ∧
      byteArrayReadPubkey d Crv.priceKey.toNat = byteArrayReadPubkey x.data 72 ∧
      byteArrayRead d Crv.kind.toNat = byteArrayRead x.data 104 := by
  obtain ⟨size, coin, target, fee, trading, leverage, -, price, kind, -⟩ := CurveTerms.opened_with_signed b sizes h op
  have same := terms_stay size later
  exact ⟨(same.key (by decide) (by decide)).trans coin, (same.word (by decide) (by decide)).trans target,
    (same.word (by decide) (by decide)).trans fee, (same.word (by decide) (by decide)).trans trading,
    (same.word (by decide) (by decide)).trans leverage, (same.key (by decide) (by decide)).trans price,
    (same.terms Crv.kind (by decide)).trans kind⟩

end PerpUpG0004.CurveKeeps
