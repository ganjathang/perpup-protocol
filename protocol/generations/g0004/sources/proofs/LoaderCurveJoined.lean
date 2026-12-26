/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The statements about the Curve's functions, joined to its entry point: what the entry point hands to a function meets the
  premises about layout, recorded lengths, stack and different keys. What a statement says only of a phase of the curve, and what
  the called programs do, stays with the statement.
-/
import PerpUpG0004.LoaderCurve
import PerpUpG0004.CurveHandlers
import PerpUpG0004.HandoverMoney

set_option autoImplicit false

namespace PerpUpG0004.Loader.Curve

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Loader PerpUpG0004.Curve
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Spaced Lengths roomOf)
open PerpUpG0004.CurveHandlers (tradeWrites sweepWrites)
open PerpUpG0004.HandoverMoney (held)

variable {x : Instr} {s : SvmState} {arr alias : UInt64} {n size : Nat}

theorem Given.laid (g : Given x s arr n size alias) (b : x.Small) : Laid x s arr n := g.handed.laid b (by decide) g.all

theorem Given.apart (g : Given x s arr n size noAlias) (b : x.Small) {i : UInt64} {js : List UInt64} (l : i.toNat < n)
    (h : js.all (fun j => decide (j.toNat < n) && j != i) = true) : KeyApart s arr i js :=
  g.handed.apart b g.permitted.different l h

/-- **An accepted run of the Curve with the premises of the statements about it.** Each case names the first byte of the
    instruction data. `t` is the state at the end. About `openCurve` and `finalize` no theorem of this version speaks; the layout
    holds for them as well. -/
inductive Ready (x : Instr) (t : SvmState) : Prop
  | opening {s : SvmState} {arr : UInt64} : byteArrayRead x.data 0 = 0 → openCurve arr x.dataAt x.programAt s = .ok () t →
      Laid x s arr 13 → Permitted x aliasNoLastMarket 13 → Ready x t
  /-- `buy`, with the premises of `buy_pays`: the data lie beside the curve account, and its key is none of those that the calls
      may write. -/
  | buying {s : SvmState} {arr : UInt64} : byteArrayRead x.data 0 = 1 → buy arr x.dataAt x.programAt s = .ok () t →
      Laid x s arr 10 → (s.readU64 (arr + 8 * 1)).toNat + extent ≤ x.dataAt.toNat → KeyApart s arr 1 tradeWrites → Ready x t
  | selling {s : SvmState} {arr : UInt64} : byteArrayRead x.data 0 = 3 → sell arr x.dataAt x.programAt s = .ok () t →
      Laid x s arr 9 → KeyApart s arr 1 tradeWrites → Ready x t
  | reopening {s : SvmState} {arr : UInt64} : byteArrayRead x.data 0 = 5 → reopen arr x.programAt s = .ok () t →
      Laid x s arr 1 → Ready x t
  | sweeping {s : SvmState} {arr : UInt64} : byteArrayRead x.data 0 = 12 → sweep arr x.programAt s = .ok () t →
      Laid x s arr 7 → KeyApart s arr 0 sweepWrites → Ready x t
  | resetting {s : SvmState} {arr : UInt64} : byteArrayRead x.data 0 = 13 → recoveryReset arr x.programAt s = .ok () t →
      Laid x s arr 6 → Ready x t
  /-- `handover`, with the premises of `handover_conserves`. -/
  | handing {s : SvmState} {arr : UInt64} : byteArrayRead x.data 0 = 30 → handover arr x.dataAt x.programAt s = .ok () t →
      Laid x s arr 15 → HandoverMoney.Paying s arr → KeyApart s arr 0 HandoverMoney.written → Ready x t
  /-- `finalize`, with 19 to 33 accounts and the second list (`Tailed`). -/
  | finalizing {s : SvmState} {arr count : UInt64} : byteArrayRead x.data 0 = 31 →
      finalize arr x.dataAt x.programAt count s = .ok () t → Tailed x s arr count.toNat → Laid x s arr count.toNat → Ready x t

/-- **The Curve's accepted instructions, from the loader's state.** If the entry point accepts an instruction whose input is
    `Small`, the premises of the statements about that instruction hold as `Ready` lists them. -/
theorem accepted_ready (b : x.Small) {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok () t) : Ready x t := by
  rcases from_loader b with r | r
  · exact absurd h (r () t)
  generalize entrypoint ACC_MEM_LO x.state = run at h r
  cases r with
  | openCurve op g => exact .opening op h (g.laid b) g.permitted
  | @buy s arr op g =>
    refine .buying op h (g.laid b) ?_ (g.apart b (by decide) (by decide))
    have q := g.handed.before_data b 1 (by decide)
    have big : 10240 ≤ roomOf s (s.readU64 (arr + 8 * 1)) := Nat.le_add_left _ _
    have e : extent = 10328 := rfl
    omega
  | sell op g => exact .selling op h (g.laid b) (g.apart b (by decide) (by decide))
  | reopen op g => exact .reopening op h (g.laid b)
  | sweep op g => exact .sweeping op h (g.laid b) (g.apart b (by decide) (by decide))
  | recoveryReset op g => exact .resetting op h (g.laid b)
  | handover op g =>
    have p := g.laid b
    have room := p.room
    exact .handing op h p ⟨p.input, fun i j li lj e => Classical.byContradiction fun ne =>
      g.handed.different_words b g.permitted.different i j li lj ne e, by omega, p.top⟩ (g.apart b (by decide) (by decide))
  | finalize op g => exact .finalizing op h g (g.handed.laid b (by decide) g.all)

/-! ### Two of the statements, from the loader's state -/

/-- **An accepted purchase, from the loader's state.** The run was the one of `buy` with ten different accounts, the buyer signed,
    the shares reach the minimum in the data, and the recorded reserve of the curve account rose by the price. -/
theorem buy_from_loader (b : x.Small) {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (op : byteArrayRead x.data 0 = 1) : ∃ s arr, Laid x s arr 10 ∧ buy arr x.dataAt x.programAt s = .ok () t ∧
      let c := s.readU64 (arr + 8 * 1) + 88
      let bps := s.readU64 (c + Crv.feeBps)
      let net := min (UInt64.ofNat ((s.readU64 (x.dataAt + 1)).toNat * BPS.toNat / (BPS + bps).toNat))
        (s.readU64 (c + Crv.target) - s.readU64 (c + Crv.reserve))
      s.readU8 (s.readU64 (arr + 8 * 0) + 1) ≠ 0 ∧ s.readU8 (c + Crv.phase) = phaseOpen ∧
        s.readU64 (x.dataAt + 9) ≤ UInt64.ofNat
          (net.toNat * (s.readU64 (c + Crv.virtualShares)).toNat / (s.readU64 (c + Crv.virtualQuote) + net).toNat) ∧
        (t.readU64 (c + Crv.reserve)).toNat = (s.readU64 (c + Crv.reserve)).toNat + net.toNat := by
  cases accepted_ready b h with
  | @buying s arr _ run p beside keys =>
    have room := p.room
    have r := (CurveHandlers.buy_pays (program := x.programAt) p.input p.data (by omega) p.top (.inr beside)).2 () t run
    exact ⟨s, arr, p, run, r.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.2.2.2 _ p.spaced p.lengths keys⟩
  | opening o | selling o | reopening o | sweeping o | resetting o | handing o | finalizing o =>
    rw [op] at o; exact absurd o (by decide)

/-- **An accepted handover, from the loader's state.** The run was the one of `handover` with fifteen different accounts, and it
    has moved exactly the recorded reserve and the buffer, as `handover_conserves` says. -/
theorem handover_from_loader (b : x.Small) {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (op : byteArrayRead x.data 0 = 30) : ∃ s arr, Laid x s arr 15 ∧ handover arr x.dataAt x.programAt s = .ok () t ∧
      let c := HandoverMoney.nth s arr 0 + 88
      let due := s.readU64 (c + Crv.target) * BUFFER_SEED_BPS / BPS
      held t (HandoverMoney.nth s arr 7) = s.readU64 (c + Crv.reserve) ∧
        (held t (HandoverMoney.nth s arr 4)).toNat + (s.readU64 (c + Crv.reserve)).toNat =
          (held s (HandoverMoney.nth s arr 4)).toNat ∧
        held t (HandoverMoney.nth s arr 8) = due ∧
        (held t (HandoverMoney.nth s arr 5)).toNat + due.toNat = (held s (HandoverMoney.nth s arr 5)).toNat := by
  cases accepted_ready b h with
  | @handing s arr _ run p pay keys =>
    have room := p.room
    obtain ⟨a, b, c, d, -⟩ := HandoverMoney.handover_conserves run pay (by omega) p.spaced p.lengths keys
    exact ⟨s, arr, p, run, a, b, c, d⟩
  | opening o | buying o | selling o | reopening o | sweeping o | resetting o | finalizing o =>
    rw [op] at o; exact absurd o (by decide)

end PerpUpG0004.Loader.Curve
