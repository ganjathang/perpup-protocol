/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A curve hands its reserve over once. Every accepted instruction of the Curve is one of the turns of the phase below, and no
  sequence of such turns has two handovers. The same for the end of the handover.
-/
import PerpUpG0004.LoaderCurveJoined
import PerpUpG0004.CurvePlace

set_option autoImplicit false

namespace PerpUpG0004.CurveOnce

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Loader PerpUpG0004.Curve
open PerpUpG0004.MarketUse (seeds)

/-! ### Each instruction reads the record of its curve first -/

/-- An accepted run began by reading the record of the curve at position `i` of the list. -/
def Began (s : SvmState) (arr program i : UInt64) : Prop := ∃ c t, curveRecord (s.readU64 (arr + 8 * i)) program s = .ok c t

variable {arr data program : UInt64} {u : Unit} {s t : SvmState}

theorem began {i : UInt64} {k : UInt64 → UInt64 → SolanaM Unit}
    (h : (acc arr i >>= fun a => curveRecord a program >>= k a) s = .ok u t) : Began s arr program i := by
  obtain ⟨_, _, a, h1⟩ := bind_ok.mp h
  obtain ⟨rfl, q⟩ := LpSteps.acc_ok.mp a
  rw [q] at h1
  obtain ⟨c, w, r, -⟩ := bind_ok.mp h1
  exact ⟨c, w, r⟩

theorem buy_record (h : buy arr data program s = .ok u t) : Began s arr program 1 := by
  unfold buy at h
  past h
  exact began h
theorem sell_record (h : sell arr data program s = .ok u t) : Began s arr program 1 := by
  unfold sell at h
  past h
  past h
  past h
  exact began h
theorem reopen_record (h : reopen arr program s = .ok u t) : Began s arr program 0 := by
  unfold reopen at h
  obtain ⟨_, _, a, h1⟩ := bind_ok.mp h
  obtain ⟨rfl, q⟩ := LpSteps.acc_ok.mp a
  rw [q] at h1
  past h1
  obtain ⟨c, w, r, -⟩ := bind_ok.mp h1
  exact ⟨c, w, r⟩
theorem sweep_record (h : sweep arr program s = .ok u t) : Began s arr program 0 := by
  unfold sweep at h
  past h
  exact began h
theorem reset_record (h : recoveryReset arr program s = .ok u t) : Began s arr program 0 := by
  unfold recoveryReset at h
  obtain ⟨_, _, a, h1⟩ := bind_ok.mp h
  obtain ⟨rfl, q⟩ := LpSteps.acc_ok.mp a
  rw [q] at h1
  past h1
  past h1
  past h1
  past h1
  past h1
  past h1
  past h1
  past h1
  past h1
  obtain ⟨c, w, r, -⟩ := bind_ok.mp h1
  exact ⟨c, w, r⟩
theorem handover_record (h : handover arr data program s = .ok u t) : Began s arr program 0 := by
  unfold handover at h
  past h
  exact began h
theorem finalize_record {count : UInt64} (h : finalize arr data program count s = .ok u t) : Began s arr program 0 := by
  unfold finalize at h
  past h
  exact began h

/-! ### What an accepted instruction does to the phase -/

/-- The position of the curve account in the list of the instruction with this first byte. -/
def curveAt (op : UInt8) : Nat := if op = 0 ∨ op = 2 ∨ op = 3 then 1 else 0

/-- The phase byte that an account stores, or nothing where the account has no data. -/
def phaseOf (d : ByteArray) : Option UInt8 := if d.size = 0 then none else some (byteArrayRead d Crv.phase.toNat)

/-- The stored curve account of an instruction, and the phase byte in its data at the end `t` of the run. -/
def curveOf (x : Instr) : ChainAcct := x.account (curveAt (byteArrayRead x.data 0))
def phaseLeft (x : Instr) (t : SvmState) : UInt8 := t.readU8 (x.slot (curveAt (byteArrayRead x.data 0)) + 88 + Crv.phase)

/-- **The turns of the phase.** `Turn op p q`: the instruction with first byte `op` finds the phase `p` and leaves `q`. For the four
    that open a curve or trade on it `q` is not named. -/
inductive Turn : UInt8 → Option UInt8 → UInt8 → Prop
  | opened (q : UInt8) : Turn 0 none q
  | bought (q : UInt8) : Turn 2 (some phaseOpen) q
  | sold (q : UInt8) : Turn 3 (some phaseOpen) q
  | reopened : Turn 5 (some phaseFrozen) phaseOpen
  | swept (p : UInt8) : p ≠ phaseHandover → Turn 12 (some p) p
  | reset (q : UInt8) : Turn 13 (some phaseOpen) q
  | handed (p : UInt8) : p ≤ phaseFrozen → Turn 30 (some p) phaseHandover
  | finalized : Turn 31 (some phaseHandover) phaseGraduated

/-- **The record that every instruction but `openCurve` finds**: the account is the program's, has the length and the mark of a
    record, and its key is an address of the offer and the epoch that the record names. -/
structure InUse (program : Pubkey) (a : ChainAcct) (key : Pubkey) : Prop where
  owner : a.owner = program
  size : a.data.size = curveSize.toNat
  mark : byteArrayReadU64 a.data 0 = curveMagic
  place : MarketUse.At program (seeds curveTag (byteArrayReadPubkey a.data Crv.offer.toNat)
    [byteArrayRead a.data 12, byteArrayRead a.data 13]) key

variable {x : Instr}

theorem in_use {n : Nat} {i : UInt64} (p : Laid x s arr n) (few : n ≤ x.metas.length) (l : i.toNat < n)
    (r : Began s arr x.programAt i) : InUse x.program (x.account i.toNat) (x.key i.toNat) := by
  obtain ⟨c, w, r⟩ := r
  have room := p.room
  have sh := p.shows i (by omega)
  obtain ⟨own, size, mark, place⟩ := CurvePlace.record_at r (by omega) (near (p.input.acc i l) p.top).1 p.program
  have len : (x.account i.toNat).data.size = curveSize.toNat := by rw [← sh.size, size]
  have big : curveSize.toNat = 688 := by decide
  rw [p.id] at own place
  refine ⟨sh.owner.symm.trans own, len, ?_, ?_⟩
  · have := sh.word (o := 0) (by rw [len]; decide)
    rw [UInt64.add_zero] at this
    exact this.symm.trans mark
  · have offer : CurvePlace.offerAt s (s.readU64 (arr + 8 * i)) = _ := sh.name (o := Crv.offer) (by rw [len]; decide)
    have b0 := sh.byte (o := 12) (by rw [len]; decide)
    have b1 := sh.byte (o := 13) (by rw [len]; decide)
    have epoch : MarketUse.epochOf s (s.readU64 (arr + 8 * i)) =
        [byteArrayRead (x.account i.toNat).data 12, byteArrayRead (x.account i.toNat).data 13] := by
      rw [show (12 : UInt64).toNat = 12 from rfl] at b0
      rw [show (13 : UInt64).toNat = 13 from rfl] at b1
      rw [← b0, ← b1]
      simp only [MarketUse.epochOf, SvmState.readBytes, Wrapper.Crv.epoch, UInt64.add_assoc, UInt64.reduceAdd]
    rw [offer, epoch, sh.key] at place
    exact place

theorem stored_phase {n : Nat} {i : UInt64} (p : Laid x s arr n) (few : n ≤ x.metas.length) (l : i.toNat < n)
    (r : Began s arr x.programAt i) :
    phaseOf (x.account i.toNat).data = some (s.readU8 (s.readU64 (arr + 8 * i) + 88 + Crv.phase)) := by
  have len := (in_use p few l r).size
  have big : curveSize.toNat = 688 := by decide
  unfold phaseOf
  rw [ite_eq_right (by omega), (p.shows i (by omega)).byte (by rw [len]; decide)]

/-- **Reopening keeps the price account that the record names.** `Reopen` (opcode 5) reads no price account. After every
    accepted one, from the loader's state, every byte of the record from 240 on is as the instruction found it, the 32
    bytes of the price account at 656 among them: the market that the reopened curve can still start reads the account
    that `opened_on_source` speaks of. -/
theorem reopen_keeps (b : x.Small) (h : entrypoint ACC_MEM_LO x.state = .ok () t) (op : byteArrayRead x.data 0 = 5) :
    ∀ o : UInt64, 240 ≤ o.toNat → o.toNat < 688 →
      t.readU8 (x.slot 0 + 88 + o) = byteArrayRead (x.account 0).data o.toNat := by
  cases Loader.Curve.accepted_ready b h with
  | @reopening s arr o run p =>
    intro off low high
    have room := p.room
    obtain ⟨-, -, -, -, -, kept⟩ := (CurveHandlers.reopen_runs (program := x.programAt) p.input (by omega) p.top).2 () t run
    have few : 1 ≤ x.metas.length := by have := o.accounts; omega
    have len := (in_use (i := 0) p few (by decide) (reopen_record run)).size
    have big : curveSize.toNat = 688 := by decide
    have zero : (0 : UInt64).toNat = 0 := rfl
    have shown := (p.shows 0 (by omega)).bytes off.toNat (by omega)
    rw [UInt64.ofNat_toNat] at shown
    rw [← p.first (by decide), kept off low high]
    exact shown
  | opening o | buying o | selling o | sweeping o | resetting o | handing o | finalizing o =>
    rw [o.op] at op
    exact absurd op (by decide)

/-- **Every accepted instruction of the Curve is one of the turns**, from the loader's state. -/
theorem accepted_turn (b : x.Small) (h : entrypoint ACC_MEM_LO x.state = .ok () t) :
    Turn (byteArrayRead x.data 0) (phaseOf (curveOf x).data) (phaseLeft x t) := by
  unfold curveOf phaseLeft
  cases Loader.Curve.accepted_ready b h with
  | @opening s arr o run p _ =>
    have room := p.room
    have empty := (CurvePlace.open_place run p.input (by decide) (by omega) p.data p.program).1
    have size := (p.shows 1 (by rw [o.accounts]; decide)).size
    rw [empty] at size
    rw [o.op, show curveAt 0 = 1 from rfl]
    have none_ : phaseOf (x.account 1).data = none := by unfold phaseOf; exact ite_eq_left size.symm
    rw [none_]
    exact .opened _
  | @buying s arr o run p beside keys =>
    have room := p.room
    have r := (CurveHandlers.buy_pays (program := x.programAt) p.input p.data (by omega) p.top (.inr beside)).2 () t run
    have q := stored_phase p (Nat.le_of_eq o.accounts.symm) (by decide) (buy_record run)
    rw [o.op, show curveAt 2 = 1 from rfl]
    rw [r.2.2.2.1] at q
    exact q ▸ .bought _
  | @selling s arr o run p keys =>
    have room := p.room
    have r := (CurveHandlers.sell_pays (program := x.programAt) p.input p.data (by omega) p.top).2 () t run
    have q := stored_phase p (Nat.le_of_eq o.accounts.symm) (by decide) (sell_record run)
    rw [o.op, show curveAt 3 = 1 from rfl]
    rw [r.2.2.2.2.2.2.1] at q
    exact q ▸ .sold _
  | @reopening s arr o run p =>
    have room := p.room
    obtain ⟨a, -, -, c, -⟩ := (CurveHandlers.reopen_runs (program := x.programAt) p.input (by omega) p.top).2 () t run
    have q := stored_phase p (Nat.le_of_eq o.accounts.symm) (by decide) (reopen_record run)
    rw [o.op, show curveAt 5 = 0 from rfl, ← p.first (by decide), c]
    rw [a] at q
    exact q ▸ .reopened
  | @sweeping s arr o run p keys =>
    have room := p.room
    obtain ⟨a, c⟩ := CurvePhase.sweep_phase p.input (by omega) p.top p.spaced p.lengths keys run
    have q := stored_phase p (Nat.le_of_eq o.accounts.symm) (by decide) (sweep_record run)
    rw [o.op, show curveAt 12 = 0 from rfl, ← p.first (by decide), c]
    exact q ▸ .swept _ a
  | @resetting s arr o run p _ =>
    have room := p.room
    have r := (CurveHandlers.reset_pays (program := x.programAt) p.input (by omega) p.top).2 () t run
    have q := stored_phase p (Nat.le_of_eq o.accounts.symm) (by decide) (reset_record run)
    rw [o.op, show curveAt 13 = 0 from rfl]
    rw [r.1] at q
    exact q ▸ .reset _
  | @handing s arr o run p pay keys =>
    have room := p.room
    obtain ⟨a, c⟩ := (HandoverMoney.handover_whole run pay (by omega) p.spaced p.lengths keys).2.2.2.2.2.2.2.2
    have q := stored_phase p (Nat.le_of_eq o.accounts.symm) (by decide) (handover_record run)
    rw [HandoverMoney.nth] at a c
    rw [o.op, show curveAt 30 = 0 from rfl, ← p.first (by decide), c]
    exact q ▸ .handed _ a
  | @finalizing s arr count o run tail p =>
    have room := p.room
    have least := tail.least
    obtain ⟨a, c, -⟩ := CurvePhase.finalize_ends p.input (by omega) (by omega) p.top run
    have q := stored_phase p (Nat.le_of_eq o.accounts.symm) (by change 0 < _; omega) (finalize_record run)
    rw [o.op, show curveAt 31 = 0 from rfl, ← p.first (by omega), c]
    rw [a] at q
    exact q ▸ .finalized

/-- **Every accepted instruction but `openCurve` works on a record in use**, from the loader's state. -/
theorem accepted_in_use (b : x.Small) (h : entrypoint ACC_MEM_LO x.state = .ok () t) (later : byteArrayRead x.data 0 ≠ 0) :
    InUse x.program (curveOf x) (x.key (curveAt (byteArrayRead x.data 0))) := by
  unfold curveOf
  cases Loader.Curve.accepted_ready b h with
  | opening o => exact absurd o.op later
  | buying o run p => rw [o.op]; exact in_use p (Nat.le_of_eq o.accounts.symm) (i := 1) (by decide) (buy_record run)
  | selling o run p => rw [o.op]; exact in_use p (Nat.le_of_eq o.accounts.symm) (i := 1) (by decide) (sell_record run)
  | reopening o run p => rw [o.op]; exact in_use p (Nat.le_of_eq o.accounts.symm) (i := 0) (by decide) (reopen_record run)
  | sweeping o run p => rw [o.op]; exact in_use p (Nat.le_of_eq o.accounts.symm) (i := 0) (by decide) (sweep_record run)
  | resetting o run p => rw [o.op]; exact in_use p (Nat.le_of_eq o.accounts.symm) (i := 0) (by decide) (reset_record run)
  | handing o run p => rw [o.op]; exact in_use p (Nat.le_of_eq o.accounts.symm) (i := 0) (by decide) (handover_record run)
  | finalizing o run tail p =>
    have least := tail.least
    rw [o.op]; exact in_use p (Nat.le_of_eq o.accounts.symm) (i := 0) (by change 0 < _; omega) (finalize_record run)

/-- **An accepted `openCurve`, from the loader's state**: account 1 holds no data and stands at the canonical address of an
    offer and an epoch. The offer is the digest of the coin, the target, the curve fee, the trading fee, the leverage, the price account and the kind that the instruction names
    at the bytes 1, 59, 67, 69, 71, 72 and 104 of its data, the epoch stands at byte 33. -/
theorem open_from_loader (b : x.Small) (h : entrypoint ACC_MEM_LO x.state = .ok () t) (op : byteArrayRead x.data 0 = 0) :
    (x.account 1).data.size = 0 ∧ ∃ offer, CurvePlace.Offered (byteArrayReadPubkey x.data 1) (byteArrayReadU64 x.data 59)
        (byteArrayReadU16 x.data 67) (byteArrayReadU16 x.data 69) (byteArrayRead x.data 71) (byteArrayReadPubkey x.data 72) (byteArrayRead x.data 104) offer ∧
      CurvePlace.Place x.program offer [byteArrayRead x.data 33, byteArrayRead x.data 34] (x.key 1) := by
  cases Loader.Curve.accepted_ready b h with
  | @opening s arr o run p _ =>
    have room := p.room
    have sh := p.shows 1 (by rw [o.accounts]; decide)
    obtain ⟨empty, offer, offered, place⟩ := CurvePlace.open_place run p.input (by decide) (by omega) p.data p.program
    have size := sh.size
    rw [empty] at size
    have coin := p.keeps.data_key b (o := 1) (by rw [o.bytes]; decide)
    have target := p.keeps.data_word b (o := 59) (by rw [o.bytes]; decide)
    have fee := p.keeps.data_half b (o := 67) (by rw [o.bytes]; decide)
    have trading := p.keeps.data_half b (o := 69) (by rw [o.bytes]; decide)
    have leverage := p.keeps.data_byte b (o := 71) (by rw [o.bytes]; decide)
    have price := p.keeps.data_key b (o := 72) (by rw [o.bytes]; decide)
    have kind := p.keeps.data_byte b (o := 104) (by rw [o.bytes]; decide)
    have b0 := p.keeps.data_byte b (o := 33) (by rw [o.bytes]; decide)
    have b1 := p.keeps.data_byte b (o := 34) (by rw [o.bytes]; decide)
    have epoch : s.readBytes (x.dataAt + 33) 2 = [byteArrayRead x.data 33, byteArrayRead x.data 34] := by
      rw [← b0, ← b1]
      simp [SvmState.readBytes, SvmState.readU8, UInt64.add_assoc]
    rw [coin, target, fee, trading, show s.readU8 (x.dataAt + 71) = byteArrayRead x.data 71 from leverage, price,
      show s.readU8 (x.dataAt + 104) = byteArrayRead x.data 104 from kind] at offered
    rw [p.id, epoch, sh.key] at place
    exact ⟨size.symm, offer, offered, place⟩
  | buying o | selling o | reopening o | sweeping o | resetting o | handing o | finalizing o => exact (o.other op (by decide)).elim

/-! ### Many instructions, one after another -/

/-- **What happens to the phase byte of the account `key` while the program `program` runs on it.** `Lived program key p q h f`: the
    account stored `p` at first and stores `q` now, and in between `h` accepted handovers and `f` accepted finalizations had it as
    their curve. A step is one accepted instruction from the loader's state, with `key` at the curve's position; it finds the
    byte that the step before left.

    What the steps leave out is a premise: the next instruction finds an account with data and with the phase byte that the step
    before left. That transactions on a chain give such a history, also if the account is removed and made again, is not shown. The
    runtime lets only the program itself change the data of its account, and `openCurve` writes one byte, the mark `overtaken`,
    into a curve that stands at another position (`markOvertaken`); that byte is not the phase. -/
inductive Lived (program key : Pubkey) (p : Option UInt8) : Option UInt8 → Nat → Nat → Prop
  | start : Lived program key p p 0 0
  | step {q : Option UInt8} {h f : Nat} {x : Instr} {t : SvmState} : Lived program key p q h f → x.Small → x.program = program →
      x.key (curveAt (byteArrayRead x.data 0)) = key → phaseOf (curveOf x).data = q → entrypoint ACC_MEM_LO x.state = .ok () t →
      Lived program key p (some (phaseLeft x t)) (if byteArrayRead x.data 0 = 30 then h + 1 else h)
        (if byteArrayRead x.data 0 = 31 then f + 1 else f)

/-- **A curve hands its reserve over at most once, and ends its handover at most once**, whatever phase it begins with and whatever
    instructions follow. After a handover it is in the handover or graduated, and after the end it stays graduated. -/
theorem hands_over_once {program key : Pubkey} {p q : Option UInt8} {h f : Nat} (l : Lived program key p q h f) :
    h ≤ 1 ∧ f ≤ 1 ∧ (h = 1 → q = some phaseHandover ∨ q = some phaseGraduated) ∧ (f = 1 → q = some phaseGraduated) := by
  induction l with
  | start => exact ⟨by decide, by decide, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩
  | @step q h f x t _ b _ _ stored run ih =>
    obtain ⟨h1, f1, hh, ff⟩ := ih
    have turn := accepted_turn b run
    rw [stored] at turn
    clear stored run
    generalize phaseLeft x t = r at turn ⊢
    generalize byteArrayRead x.data 0 = op at turn ⊢
    -- a phase that is neither of the last two: nothing has been handed over
    have none_yet {p : UInt8} (e : q = some p) (n3 : p ≠ phaseHandover) (n2 : p ≠ phaseGraduated) : h = 0 ∧ f = 0 := by
      refine ⟨?_, ?_⟩ <;> apply Classical.byContradiction <;> intro bad
      · rcases hh (by omega) with w | w <;> rw [e] at w <;> first | exact n3 (Option.some.inj w) | exact n2 (Option.some.inj w)
      · have w := ff (by omega)
        rw [e] at w
        exact n2 (Option.some.inj w)
    cases turn with
    | opened =>
      have h0 : h = 0 := by
        apply Classical.byContradiction; intro bad
        rcases hh (by omega) with w | w <;> cases w
      have f0 : f = 0 := by
        apply Classical.byContradiction; intro bad
        have w := ff (by omega)
        cases w
      subst h0 f0
      exact ⟨by decide, by decide, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩
    | bought =>
      obtain ⟨rfl, rfl⟩ := none_yet rfl (by decide) (by decide)
      exact ⟨by decide, by decide, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩
    | sold =>
      obtain ⟨rfl, rfl⟩ := none_yet rfl (by decide) (by decide)
      exact ⟨by decide, by decide, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩
    | reset =>
      obtain ⟨rfl, rfl⟩ := none_yet rfl (by decide) (by decide)
      exact ⟨by decide, by decide, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩
    | reopened =>
      obtain ⟨rfl, rfl⟩ := none_yet rfl (by decide) (by decide)
      exact ⟨by decide, by decide, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩
    | swept => exact ⟨h1, f1, hh, ff⟩
    | handed p low =>
      have small : p.toNat ≤ 1 := UInt8.le_iff_toNat_le.mp low
      obtain ⟨rfl, rfl⟩ := none_yet rfl (fun e => by rw [e] at small; exact absurd small (by decide))
        (fun e => by rw [e] at small; exact absurd small (by decide))
      decide
    | finalized =>
      have f0 : f = 0 := by
        apply Classical.byContradiction; intro bad
        have w := ff (by omega)
        exact absurd w (by decide)
      subst f0
      exact ⟨h1, by decide, fun _ => .inr rfl, fun _ => rfl⟩

/-! ### One record for an offer and an epoch, from the loader's state -/

/-- **The record in use names the offer and epoch that it was opened for, and stands at their place.** `x` is an accepted `openCurve`
    and `y` an accepted instruction of another kind on the same account of the same program. The offer in the record is the digest
    of the coin and the terms that `x` named. The two lists of seeds have no common address unless they are the same (`Apart`). -/
theorem record_in_place {x y : Instr} {t t' : SvmState} (b : x.Small) (opened : entrypoint ACC_MEM_LO x.state = .ok () t)
    (op : byteArrayRead x.data 0 = 0) (b' : y.Small) (used : entrypoint ACC_MEM_LO y.state = .ok () t')
    (later : byteArrayRead y.data 0 ≠ 0) (one : y.program = x.program) (same : y.key (curveAt (byteArrayRead y.data 0)) = x.key 1)
    (apart : ∀ offer, CurvePlace.Offered (byteArrayReadPubkey x.data 1) (byteArrayReadU64 x.data 59) (byteArrayReadU16 x.data 67)
        (byteArrayReadU16 x.data 69) (byteArrayRead x.data 71) (byteArrayReadPubkey x.data 72) (byteArrayRead x.data 104) offer → MarketUse.Apart x.program
      (seeds curveTag (byteArrayReadPubkey (curveOf y).data Crv.offer.toNat)
        [byteArrayRead (curveOf y).data 12, byteArrayRead (curveOf y).data 13])
      (seeds curveTag offer [byteArrayRead x.data 33, byteArrayRead x.data 34])) :
    CurvePlace.Offered (byteArrayReadPubkey x.data 1) (byteArrayReadU64 x.data 59) (byteArrayReadU16 x.data 67)
        (byteArrayReadU16 x.data 69) (byteArrayRead x.data 71) (byteArrayReadPubkey x.data 72) (byteArrayRead x.data 104) (byteArrayReadPubkey (curveOf y).data Crv.offer.toNat) ∧
      [byteArrayRead (curveOf y).data 12, byteArrayRead (curveOf y).data 13] = [byteArrayRead x.data 33, byteArrayRead x.data 34] ∧
      CurvePlace.Place x.program (byteArrayReadPubkey (curveOf y).data Crv.offer.toNat)
        [byteArrayRead (curveOf y).data 12, byteArrayRead (curveOf y).data 13] (x.key 1) := by
  have place := (accepted_in_use b' used later).place
  rw [one, same] at place
  obtain ⟨-, offer, offered, opened⟩ := open_from_loader b opened op
  obtain ⟨rfl, e, p⟩ := CurvePlace.in_place opened place (apart offer offered)
  exact ⟨offered, e, p⟩

end PerpUpG0004.CurveOnce
