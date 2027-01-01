/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The statements about the Curve's functions, joined to its entry point: what the entry point hands to a function meets the
  premises about layout, recorded lengths, stack and different keys. What a statement says only of a phase of the curve, and what
  the called programs do, stays with the statement.
-/
import PerpUpG0004.LoaderCurve
import PerpUpG0004.CurveHandlers
import PerpUpG0004.CurvePhase

set_option autoImplicit false

namespace PerpUpG0004.Loader.Curve

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Loader PerpUpG0004.Curve
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Spaced Lengths roomOf)
open PerpUpG0004.CurveHandlers (tradeWrites)
open PerpUpG0004.HandoverMoney (held)

variable {x : Instr} {s : SvmState} {arr alias : UInt64} {n size : Nat}

theorem Given.laid (g : Given x s arr n size alias) (b : x.Small) : Laid x s arr n := g.handed.laid b (by decide) g.all

theorem Given.apart (g : Given x s arr n size noAlias) (b : x.Small) {i : UInt64} {js : List UInt64} (l : i.toNat < n)
    (h : js.all (fun j => decide (j.toNat < n) && j != i) = true) : KeyApart s arr i js :=
  g.handed.apart b g.permitted.different l h

/-- **An accepted run of the Curve with the premises of the statements about it.** Each case names the first byte of the
    instruction data, the count of accounts and the length of the data (`Sent`). `t` is the state at the end. The statements about
    `openCurve` and `finalize` are in `CurvePlace` and `CurvePhase`, and `CurveOnce` joins them. -/
inductive Ready (x : Instr) (t : SvmState) : Prop
  | opening {s : SvmState} {arr : UInt64} : Sent x 0 14 105 → openCurve arr x.dataAt x.programAt s = .ok () t →
      Laid x s arr 14 → Permitted x aliasNoLastMarket 14 → Ready x t
  /-- `buy`, with the premises of `buy_pays`: the data lie beside the curve account, and its key is none of those that the calls
      may write. -/
  | buying {s : SvmState} {arr : UInt64} : Sent x 2 10 35 → buy arr x.dataAt x.programAt s = .ok () t →
      Laid x s arr 10 → (s.readU64 (arr + 8 * 1)).toNat + extent ≤ x.dataAt.toNat → KeyApart s arr 1 tradeWrites → Ready x t
  | selling {s : SvmState} {arr : UInt64} : Sent x 3 9 18 → sell arr x.dataAt x.programAt s = .ok () t →
      Laid x s arr 9 → KeyApart s arr 1 tradeWrites → Ready x t
  | reopening {s : SvmState} {arr : UInt64} : Sent x 5 1 1 → reopen arr x.programAt s = .ok () t →
      Laid x s arr 1 → Ready x t
  | sweeping {s : SvmState} {arr : UInt64} : Sent x 12 7 1 → sweep arr x.programAt s = .ok () t →
      Laid x s arr 7 → KeyApart s arr 0 CurvePhase.swept → Ready x t
  | resetting {s : SvmState} {arr : UInt64} : Sent x 13 6 1 → recoveryReset arr x.programAt s = .ok () t →
      Laid x s arr 6 → KeyApart s arr 0 CurveHandlers.resetWrites → Ready x t
  /-- `handover`, with the premises of `handover_conserves`. -/
  | handing {s : SvmState} {arr : UInt64} : Sent x 30 15 10 → handover arr x.dataAt x.programAt s = .ok () t →
      Laid x s arr 15 → HandoverMoney.Paying s arr → KeyApart s arr 0 HandoverMoney.written → Ready x t
  /-- `finalize`, with 19 to 33 accounts and the second list (`Tailed`). -/
  | finalizing {s : SvmState} {arr count : UInt64} : Sent x 31 count.toNat (18 + (byteArrayRead x.data 17).toNat) →
      finalize arr x.dataAt x.programAt count s = .ok () t → Tailed x s arr count.toNat → Laid x s arr count.toNat → Ready x t

/-- **The Curve's accepted instructions, from the loader's state.** If the entry point accepts an instruction whose input is
    `Small`, the premises of the statements about that instruction hold as `Ready` lists them. -/
theorem accepted_ready (b : x.Small) {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok () t) : Ready x t := by
  rcases from_loader b with r | r
  · exact absurd h (r () t)
  generalize entrypoint ACC_MEM_LO x.state = run at h r
  cases r with
  | openCurve op g => exact .opening ⟨op, g.all, g.size⟩ h (g.laid b) g.permitted
  | @buy s arr op g =>
    refine .buying ⟨op, g.all, g.size⟩ h (g.laid b) ?_ (g.apart b (by decide) (by decide))
    have q := g.handed.before_data b 1 (by decide)
    have big : 10240 ≤ roomOf s (s.readU64 (arr + 8 * 1)) := Nat.le_add_left _ _
    have e : extent = 10328 := rfl
    omega
  | sell op g => exact .selling ⟨op, g.all, g.size⟩ h (g.laid b) (g.apart b (by decide) (by decide))
  | reopen op g => exact .reopening ⟨op, g.all, g.size⟩ h (g.laid b)
  | sweep op g => exact .sweeping ⟨op, g.all, g.size⟩ h (g.laid b) (g.apart b (by decide) (by decide))
  | recoveryReset op g => exact .resetting ⟨op, g.all, g.size⟩ h (g.laid b) (g.apart b (by decide) (by decide))
  | handover op g =>
    have p := g.laid b
    have room := p.room
    exact .handing ⟨op, g.all, g.size⟩ h p ⟨p.input, fun i j li lj e => Classical.byContradiction fun ne =>
      g.handed.different_words b g.permitted.different i j li lj ne e, by omega, p.top⟩ (g.apart b (by decide) (by decide))
  | finalize op g => exact .finalizing ⟨op, g.all, g.size⟩ h g (g.handed.laid b (by decide) g.all)

/-! ### The statements about the functions, from the loader's state

One for each case that a theorem speaks of. Numbers that the instruction names are read from its own data. -/

/-- **An accepted purchase, from the loader's state.** The run was the one of `buy` with ten different accounts, the buyer signed,
    and the price is the net amount that the instruction names at byte 1 of its data, or what the curve still needs, if that is
    less. Price, fee and entry together are at most the number at byte 9, and the shares at least the one at byte 17. The recorded
    reserve of the curve account rose by the price, and if its carry was a remainder, the counters of the fee escrow follow the
    payment (`BuyBooks`). -/
theorem buy_from_loader (b : x.Small) {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (op : byteArrayRead x.data 0 = 2) : ∃ s arr, Laid x s arr 10 ∧ buy arr x.dataAt x.programAt s = .ok () t ∧
      let curve := s.readU64 (arr + 8 * 1)
      let c := curve + 88
      let net := min (byteArrayReadU64 x.data 1) (s.readU64 (c + Crv.target) - s.readU64 (c + Crv.reserve))
      let minted := CurveHandlers.mintedAmount (s.readU8 (c + Crv.kind)) net (s.readU64 (c + Crv.virtualShares))
        (s.readU64 (c + Crv.virtualQuote))
      let fee := UInt64.ofNat ((net.toNat * (s.readU64 (c + Crv.feeBps)).toNat + BPS.toNat - 1) / BPS.toNat)
      let entry := CurveRecord.entryAmount s curve minted
      s.readU8 (s.readU64 (arr + 8 * 0) + 1) ≠ 0 ∧ s.readU8 (c + Crv.phase) = phaseOpen ∧ byteArrayReadU64 x.data 17 ≤ minted ∧
        net.toNat + (fee.toNat + entry.toNat) ≤ (byteArrayReadU64 x.data 9).toNat ∧
        (t.readU64 (c + Crv.reserve)).toNat = (s.readU64 (c + Crv.reserve)).toNat + net.toNat ∧
        (CurveRecord.Remainder s curve → CurveRecord.BuyBooks s t curve entry fee) := by
  cases accepted_ready b h with
  | @buying s arr o run p beside keys =>
    have room := p.room
    have r := (CurveHandlers.buy_pays (program := x.programAt) p.input p.data (by omega) p.top
      (.inr (Nat.le_trans (Nat.le_refl _) beside))).2 () t run
    have amount : s.readU64 (x.dataAt + 1) = byteArrayReadU64 x.data 1 := p.keeps.data_word b (by rw [o.bytes]; decide)
    have most : s.readU64 (x.dataAt + 9) = byteArrayReadU64 x.data 9 := p.keeps.data_word b (by rw [o.bytes]; decide)
    have least : s.readU64 (x.dataAt + 17) = byteArrayReadU64 x.data 17 := p.keeps.data_word b (by rw [o.bytes]; decide)
    rw [amount, most, least] at r
    obtain ⟨g0, -, -, g1, g2, -, -, -, -, g7, last⟩ := r
    exact ⟨s, arr, p, run, g0, g1, g2, g7, last _ p.spaced p.lengths keys⟩
  | opening o | selling o | reopening o | sweeping o | resetting o | handing o | finalizing o => exact (o.other op (by decide)).elim

/-- **An accepted sale, from the loader's state.** The run was the one of `sell` with nine different accounts, the seller signed,
    what the seller is paid, out of the reserve and out of the pot, reaches the minimum that the instruction names at byte 9 of its
    data, and the recorded reserve of the curve account fell by the payment and the fee. If the carry was a remainder and no more
    shares exist than the curve issued, the counters of the fee escrow follow the payments (`SaleBooks`). The shares stand at
    byte 1. -/
theorem sell_from_loader (b : x.Small) {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (op : byteArrayRead x.data 0 = 3) : ∃ s arr, Laid x s arr 9 ∧ sell arr x.dataAt x.programAt s = .ok () t ∧
      let curve := s.readU64 (arr + 8 * 1)
      let c := curve + 88
      let shares := byteArrayReadU64 x.data 1
      let supply := s.readU64 (s.readU64 (arr + 8 * 2) + 88 + Mint.supply)
      let out := CurveHandlers.saleOut (s.readU8 (c + Crv.kind)) shares supply (s.readU64 (c + Crv.reserve))
        (s.readU64 (c + Crv.virtualQuote)) (s.readU64 (c + Crv.virtualShares))
      let fee := CurveHandlers.saleFee out (s.readU64 (c + Crv.feeBps))
      let part := if CurveRecord.Fair s curve then 0 else
        CurveRecord.partAmount (CurveRecord.potAfter s curve fee) shares supply (CurveRecord.issuedOf s curve)
      s.readU8 (s.readU64 (arr + 8 * 0) + 1) ≠ 0 ∧ s.readU8 (c + Crv.phase) = phaseOpen ∧
        ((out - fee).toNat + part.toNat = 0 → byteArrayRead x.data 17 = ACCEPT_ZERO) ∧
        (byteArrayReadU64 x.data 9).toNat ≤ (out - fee).toNat + part.toNat ∧
        (out - fee).toNat + fee.toNat = out.toNat ∧
        (t.readU64 (c + Crv.reserve)).toNat + out.toNat = (s.readU64 (c + Crv.reserve)).toNat ∧
        (CurveRecord.Remainder s curve → supply.toNat ≤ (CurveRecord.issuedOf s curve).toNat →
          CurveRecord.SaleBooks s t curve shares supply fee part) := by
  cases accepted_ready b h with
  | @selling s arr o run p keys =>
    have room := p.room
    have r := (CurveHandlers.sell_pays (program := x.programAt) p.input p.data (by omega) p.top).2 () t run
    have shares : s.readU64 (x.dataAt + 1) = byteArrayReadU64 x.data 1 := p.keeps.data_word b (by rw [o.bytes]; decide)
    have least : s.readU64 (x.dataAt + 9) = byteArrayReadU64 x.data 9 := p.keeps.data_word b (by rw [o.bytes]; decide)
    have zero : s.readU8 (x.dataAt + 17) = byteArrayRead x.data 17 := p.keeps.data_byte b (o := 17) (by rw [o.bytes]; decide)
    rw [shares, least, zero] at r
    obtain ⟨g0, -, -, gz, g1, -, g3, -, -, -, g7, last⟩ := r
    exact ⟨s, arr, p, run, g0, g3, gz, g1, g7, last _ p.spaced p.lengths keys⟩
  | opening o | buying o | reopening o | sweeping o | resetting o | handing o | finalizing o => exact (o.other op (by decide)).elim

/-- **An accepted reopening, from the loader's state.** The run was the one of `reopen`, the curve was frozen, it is open now, and
    its recorded reserve is what it was. -/
theorem reopen_from_loader (b : x.Small) {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (op : byteArrayRead x.data 0 = 5) : ∃ s arr, Laid x s arr 1 ∧ reopen arr x.programAt s = .ok () t ∧
      let c := s.readU64 (arr + 8 * 0) + 88
      s.readU8 (c + Crv.phase) = phaseFrozen ∧ t.readU8 (c + Crv.phase) = phaseOpen ∧
        t.readU64 (c + Crv.reserve) = s.readU64 (c + Crv.reserve) := by
  cases accepted_ready b h with
  | @reopening s arr o run p =>
    have room := p.room
    obtain ⟨a, -, -, c, d⟩ := (CurveHandlers.reopen_runs (program := x.programAt) p.input (by omega) p.top).2 () t run
    exact ⟨s, arr, p, run, a, c, d.1⟩
  | opening o | buying o | selling o | sweeping o | resetting o | handing o | finalizing o => exact (o.other op (by decide)).elim

/-- **An accepted sweep, from the loader's state.** The run was the one of `sweep`. If the curve had not graduated, the account paid
    is one of the treasury, and the recorded reserve is what it was, and so are buffer, pot and part of the pool. -/
theorem sweep_from_loader (b : x.Small) {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (op : byteArrayRead x.data 0 = 12) : ∃ s arr, Laid x s arr 7 ∧ sweep arr x.programAt s = .ok () t ∧
      let c := s.readU64 (arr + 8 * 0) + 88
      (s.readU8 (c + Crv.phase) ≠ phaseGraduated → CurveHandlers.Treasury s (s.readU64 (arr + 8 * 4)) ∧
        t.readU64 (c + Crv.reserve) = s.readU64 (c + Crv.reserve) ∧ t.readU64 (c + Crv.buffer) = s.readU64 (c + Crv.buffer) ∧
        t.readU64 (c + Crv.pot) = s.readU64 (c + Crv.pot) ∧ t.readU64 (c + Crv.poolPart) = s.readU64 (c + Crv.poolPart)) := by
  cases accepted_ready b h with
  | @sweeping s arr o run p keys =>
    have room := p.room
    refine ⟨s, arr, p, run, fun phase => ?_⟩
    obtain ⟨-, -, -, a, -, -, -, c, -, -, d, e, f, -⟩ := CurveHandlers.sweep_pays p.input (by omega) p.top phase p.spaced p.lengths
      (fun j m => keys j (CurvePhase.sweep_writes m)) run
    exact ⟨a, c, UInt64.toNat_inj.mp d, UInt64.toNat_inj.mp e, UInt64.toNat_inj.mp f⟩
  | opening o | buying o | selling o | reopening o | resetting o | handing o | finalizing o => exact (o.other op (by decide)).elim

/-- **An accepted recovery reset, from the loader's state.** The run was the one of `recoveryReset`, the curve was open, no share
    existed, the recorded reserve and the pot are zero, and what the fee escrow owes grew by exactly that reserve. -/
theorem reset_from_loader (b : x.Small) {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (op : byteArrayRead x.data 0 = 13) : ∃ s arr, Laid x s arr 6 ∧ recoveryReset arr x.programAt s = .ok () t ∧
      let c := s.readU64 (arr + 8 * 0) + 88
      s.readU8 (c + Crv.phase) = phaseOpen ∧ s.readU64 (s.readU64 (arr + 8 * 1) + 88 + Mint.supply) = 0 ∧
        t.readU64 (c + Crv.reserve) = 0 ∧ t.readU64 (c + Crv.pot) = 0 ∧
        CurveRecord.owed t (s.readU64 (arr + 8 * 0)) =
          CurveRecord.owed s (s.readU64 (arr + 8 * 0)) + (s.readU64 (c + Crv.reserve)).toNat := by
  cases accepted_ready b h with
  | @resetting s arr o run p keys =>
    have room := p.room
    obtain ⟨a, c, -, -, -, -, -, d, e, last⟩ := (CurveHandlers.reset_pays (program := x.programAt) p.input (by omega) p.top).2 () t run
    exact ⟨s, arr, p, run, a, c, d, UInt64.toNat_inj.mp e, (last _ p.spaced p.lengths keys).1⟩
  | opening o | buying o | selling o | reopening o | sweeping o | handing o | finalizing o => exact (o.other op (by decide)).elim

/-- **An accepted handover, from the loader's state.** The run was the one of `handover` with fifteen different accounts, the
    recorded reserve was the target and the supply at least that, and the run has moved exactly the recorded reserve and the counted
    fees: `extra` of them, which is pot and part of the pool up to the supply above the target, and after a fair launch up to the fee
    rate of the target (`capitalNat`), to the reserve receiver, and the
    rest to the buffer receiver, as `handover_conserves` says. The record says the same (`Paid`). -/
theorem handover_from_loader (b : x.Small) {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (op : byteArrayRead x.data 0 = 30) : ∃ s arr, Laid x s arr 15 ∧ handover arr x.dataAt x.programAt s = .ok () t ∧
      let curve := HandoverMoney.nth s arr 0
      let c := curve + 88
      let extra := HandoverMoney.extraOf s arr
      s.readU64 (c + Crv.reserve) = s.readU64 (c + Crv.target) ∧
        extra.toNat = min (min (CurveRecord.at_ s curve Crv.pot + CurveRecord.at_ s curve Crv.poolPart)
          (HandoverMoney.capitalNat s curve)) ((HandoverMoney.supplyAt s (HandoverMoney.nth s arr 6)).toNat - (s.readU64 (c + Crv.target)).toNat) ∧
        (s.readU64 (c + Crv.target)).toNat ≤ (HandoverMoney.supplyAt s (HandoverMoney.nth s arr 6)).toNat ∧
        (held t (HandoverMoney.nth s arr 7)).toNat = (s.readU64 (c + Crv.reserve)).toNat + extra.toNat ∧
        (held t (HandoverMoney.nth s arr 4)).toNat + (s.readU64 (c + Crv.reserve)).toNat =
          (held s (HandoverMoney.nth s arr 4)).toNat ∧
        (held t (HandoverMoney.nth s arr 8)).toNat + extra.toNat = CurveRecord.kept s curve ∧
        (held t (HandoverMoney.nth s arr 5)).toNat + CurveRecord.kept s curve = (held s (HandoverMoney.nth s arr 5)).toNat ∧
        HandoverMoney.Paid s t curve extra := by
  cases accepted_ready b h with
  | @handing s arr _ run p pay keys =>
    have room := p.room
    obtain ⟨a, b, c, d, e, f, -, g⟩ := HandoverMoney.handover_conserves run pay (by omega) p.spaced p.lengths keys
    exact ⟨s, arr, p, run, CurveHandlers.handover_full p.input (by omega) p.top run, a, b, c, d, e, f, g⟩
  | opening o | buying o | selling o | reopening o | sweeping o | resetting o | finalizing o => exact (o.other op (by decide)).elim

end PerpUpG0004.Loader.Curve
