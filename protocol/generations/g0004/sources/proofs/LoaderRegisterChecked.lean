/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Who signed and what was asked, for whole instructions of the Register from the loader's state: the operator's instructions,
  and `MarkResolved`.
-/
import PerpUpG0004.LoaderRegisterJoined
import PerpUpG0004.RegisterOperator
import PerpUpG0004.RegisterResolved
import PerpUpG0004.RegisterProposed
import PerpUpG0004.RegisterGoverned

set_option autoImplicit false

namespace PerpUpG0004.Loader.Register

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment
open PerpUpG0004.Loader PerpUpG0004.Register PerpUpG0004.RegisterSteps
open PerpUpG0004.RegisterHandlers (Acc)
open PerpUpG0004.RegisterOperator (ByOperator)

variable {x : Instr}

/-- Account 0 signed the instruction, account 1 is the config record of the program that runs, and it names account 0 as the
    operator. -/
structure OperatorSigned (x : Instr) : Prop where
  signed : x.key 0 ∈ x.signers
  owner : (x.account 1).owner = x.program
  size : (x.account 1).data.size = configSize.toNat
  marker : byteArrayReadU64 (x.account 1).data 0 = configMagic
  named : byteArrayReadPubkey (x.account 1).data Cfg.operator.toNat = x.key 0

theorem signed_on_chain (b : x.Small) {s : SvmState} {arr alias : UInt64} {n size : Nat} (g : Given x s arr n size alias) (two : 2 ≤ n)
    (o : ByOperator s (Acc s arr 0) (Acc s arr 1) x.programAt) : OperatorSigned x := by
  have s0 : Shows x s (Acc s arr 0) 0 := g.handed.shows b 0 (Nat.lt_of_lt_of_le (by decide) two)
  have s1 : Shows x s (Acc s arr 1) 1 := g.handed.shows b 1 (Nat.lt_of_lt_of_le (by decide) two)
  obtain ⟨owner, size, marker⟩ := o.record
  have z : (x.account 1).data.size = configSize.toNat := s1.size.symm.trans (congrArg UInt64.toNat size)
  have m := s1.word (o := 0) (by rw [z]; decide)
  rw [UInt64.add_zero] at m
  exact {
    signed := s0.signer.mp o.signed
    owner := (s1.owner.symm.trans owner).trans (g.handed.keeps.program_key b)
    size := z
    marker := m.symm.trans marker
    named := ((s1.name (o := Cfg.operator) (by rw [z]; decide)).symm.trans o.named.symm).trans s0.key }

/-- **Only the operator proposes a successor, activates a release or cancels either**, from the loader's state: if the entry point
    accepts an instruction whose first byte is 2, 4, 6 or 7, the operator that the config names has signed it. -/
theorem operator_from_loader (b : x.Small) {u : Unit} {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok u t)
    (op : byteArrayRead x.data 0 ∈ [(2 : UInt8), 4, 6, 7]) : OperatorSigned x := by
  rcases from_loader b with r | r
  · exact absurd h (r u t)
  generalize entrypoint ACC_MEM_LO x.state = run at h r
  cases r with
  | @proposeOperator s arr _ g => exact signed_on_chain b g (by decide) (RegisterOperator.propose_window h (premises b g).1).by_
  | @cancelOperator s arr _ g =>
    obtain ⟨e, deep⟩ := premises b g
    exact signed_on_chain b g (by decide) (RegisterOperator.cancelOperator_by h e.input (by omega))
  | @activateRelease s arr _ g =>
    obtain ⟨e, deep⟩ := premises b g
    exact signed_on_chain b g (by decide) (RegisterOperator.activateRelease_by h e.input (by omega))
  | @cancelRelease s arr _ g =>
    obtain ⟨e, deep⟩ := premises b g
    exact signed_on_chain b g (by decide) (RegisterOperator.cancelRelease_by h e.input (by omega))
  | _ o => rw [o] at op; exact absurd op (by decide)

/-- **The time of a proposal, from the loader's state.** An accepted `ProposeOperator` names a key that is neither zero nor the
    operator's own, and ends after the time of the clock, at most `OPERATOR_PROPOSAL_MAX_SECONDS` after it. Both times are
    compared as signed numbers, by the word with its sign bit flipped. -/
theorem proposal_from_loader (b : x.Small) {u : Unit} {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok u t)
    (op : byteArrayRead x.data 0 = 2) :
    byteArrayReadPubkey x.data 1 ≠ Pubkey.zero ∧ byteArrayReadPubkey x.data 1 ≠ x.key 0 ∧ ∃ now : UInt64,
      now ^^^ signBit < byteArrayReadU64 x.data 33 ^^^ signBit ∧
      (byteArrayReadU64 x.data 33 ^^^ signBit).toNat ≤ (now ^^^ signBit).toNat + OPERATOR_PROPOSAL_MAX_SECONDS.toNat ∧
      ∃ s arr, Given x s arr 2 41 noAlias ∧ proposeOperator arr x.dataAt x.programAt s = .ok u t ∧ now = s.unixTimestamp := by
  rcases from_loader b with r | r
  · exact absurd h (r u t)
  generalize entrypoint ACC_MEM_LO x.state = run at h r
  cases r with
  | @proposeOperator s arr _ g =>
    have p := RegisterOperator.propose_window h (premises b g).1
    have k := g.handed.keeps
    have key : readPubkey s (x.dataAt + 1) = byteArrayReadPubkey x.data 1 := k.data_key b (by rw [g.size]; decide)
    have time : s.readU64 (x.dataAt + 33) = byteArrayReadU64 x.data 33 := k.data_word b (by rw [g.size]; decide)
    have s0 : Shows x s (Acc s arr 0) 0 := g.handed.shows b 0 (by decide)
    refine ⟨fun z => p.some_ (key.trans z), fun z => p.other ?_, s.unixTimestamp, time ▸ p.later, time ▸ p.soon, s, arr, g, h, rfl⟩
    exact ((key.trans z).trans s0.key.symm).trans p.by_.named
  | _ o => rw [op] at o; exact absurd o (by decide)

/-- **An accepted `MarkResolved`, from the loader's state.** The market record, account 1, did not say resolved. It names release,
    market and pool by the keys that the instruction gives at the positions 3 to 5, and account 2 has the key that the release
    names as its Verifier. The Register's call of this program with exactly these accounts succeeded: in the state `v` of the call
    the accounts that it names still carry the keys of the instruction. The record says resolved only by the write behind the
    call. The statement does not tie this call to the one that the runtime records. -/
theorem resolved_from_loader (b : x.Small) {u : Unit} {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok u t)
    (op : byteArrayRead x.data 0 = 10) : ∃ s arr, Given x s arr 6 1 noAlias ∧ markResolved arr x.programAt s = .ok u t ∧
      (s.readU8 (Acc s arr 1 + 88 + Mkt.resolved) = 0 ∧ x.key 3 = readPubkey s (Acc s arr 1 + 88 + Mkt.release) ∧
        s.readU8 (Acc s arr 3 + 88 + Rel.status) = statusActivated ∧ x.key 2 = readPubkey s (Acc s arr 3 + 88 + Rel.verifier) ∧
        x.key 4 = readPubkey s (Acc s arr 1 + 88 + Mkt.market) ∧ x.key 5 = readPubkey s (Acc s arr 1 + 88 + Mkt.pool)) ∧
      ∃ buf v w w', sysInvokeSignedC buf (buf + 184) 3 0 0 v = .ok 0 w ∧
        RegisterResolved.Asked v buf (Acc s arr 2) (Acc s arr 3) (Acc s arr 4) (Acc s arr 5) ∧
        (∀ i : UInt64, i.toNat < 6 → readPubkey v (Acc s arr i + 8) = x.key i.toNat) ∧
        storeU8 (Acc s arr 1 + 88) Mkt.resolved 1 w = .ok () w' := by
  rcases from_loader b with r | r
  · exact absurd h (r u t)
  generalize entrypoint ACC_MEM_LO x.state = run at h r
  cases r with
  | @markResolved s arr _ g =>
    obtain ⟨e, deep⟩ := premises b g
    obtain ⟨⟨fresh, k3, act, k2, k4, k5⟩, buf, v, w, w', still, call, list, flag⟩ := RegisterResolved.resolved_asks h e.input (by omega)
    have key (i : UInt64) (l : i.toNat < 6) : x.key i.toNat = readPubkey s (Acc s arr i + 8) := (g.handed.shows b i l).key.symm
    refine ⟨s, arr, g, h, ⟨fresh, (key 3 (by decide)).trans k3, act, (key 2 (by decide)).trans k2, (key 4 (by decide)).trans k4,
      (key 5 (by decide)).trans k5⟩, buf, v, w, w', call, list, fun i l => ?_, flag⟩
    have a := e.input.acc i l
    have a1 := a.1
    have a2 := a.2
    have far : (Acc s arr i + 8).toNat = (Acc s arr i).toNat + 8 := plus (by unfold RegisterHandlers.Acc; simp; omega)
    have low := e.input.low
    have high := e.input.high
    rw [key i l]
    exact key_same (by unfold RegisterHandlers.Acc at far ⊢; omega) fun p q _ =>
      still p (by unfold RegisterHandlers.Acc at far q; omega)
  | _ o => rw [op] at o; exact absurd o (by decide)

/-- Account `p` is a program of the upgradeable loader, account `d` holds its code, and that account names no upgrade authority:
    its state is 3 (program data) and the mark behind the slot, byte 12, is zero. The code itself begins at byte 45. -/
structure Fixed (x : Instr) (p d : Nat) : Prop where
  owner : (x.account p).owner = RegisterProposed.loader
  size : (x.account p).data.size = programAccountSize.toNat
  program : byteArrayReadU32 (x.account p).data 0 = 2
  names : byteArrayReadPubkey (x.account p).data 4 = x.key d
  dataOwner : (x.account d).owner = RegisterProposed.loader
  code : programDataHeader.toNat < (x.account d).data.size
  data : byteArrayReadU32 (x.account d).data 0 = 3
  noAuthority : byteArrayRead (x.account d).data 12 = 0

theorem shows_quad {s : SvmState} {a : UInt64} {i : Nat} (h : Shows x s a i) {o : UInt64} (l : o.toNat + 4 ≤ (x.account i).data.size) :
    s.readU32 (a + 88 + o) = byteArrayReadU32 (x.account i).data o.toNat := MemBytes.readU32_byteArray_at_of_mem l h.bytes

theorem fixed_on_chain {s : SvmState} {a b : UInt64} {p d : Nat} (sa : Shows x s a p) (sb : Shows x s b d)
    (f : RegisterProposed.Frozen s a b) : Fixed x p d := by
  have z : (x.account p).data.size = 36 := sa.size.symm.trans (congrArg UInt64.toNat f.short)
  have y : 45 < (x.account d).data.size := sb.size ▸ UInt64.lt_iff_toNat_lt.mp f.long
  have q1 := shows_quad sa (o := 0) (by rw [z]; decide)
  have q2 := shows_quad sb (o := 0) (by have : (0 : UInt64).toNat = 0 := rfl; omega)
  rw [UInt64.add_zero] at q1 q2
  exact {
    owner := sa.owner.symm.trans f.loaded
    size := z
    program := q1.symm.trans f.program
    names := ((sa.name (o := 4) (by rw [z]; decide)).symm.trans f.names).trans sb.key
    dataOwner := sb.owner.symm.trans f.dataLoaded
    code := y
    data := q2.symm.trans f.data
    noAuthority := (sb.byte (o := 12) (by have : (12 : UInt64).toNat = 12 := rfl; omega)).symm.trans f.noAuthority }

/-- What an accepted `ProposeRelease` has shown about the instruction. The components are at the positions from 15 on. -/
structure Successor (x : Instr) : Prop where
  signed : x.key 0 ∈ x.signers
  config : (x.account 2).owner = x.program ∧ (x.account 2).data.size = configSize.toNat
  operator : byteArrayReadPubkey (x.account 2).data Cfg.operator.toNat = x.key 0
  alone : byteArrayReadPubkey (x.account 2).data Cfg.pendingRelease.toNat = Pubkey.zero
  other : x.key 5 ≠ x.program
  notCurve : x.key 5 ≠ ⟨CURVE_PROGRAM_0, CURVE_PROGRAM_1, CURVE_PROGRAM_2, CURVE_PROGRAM_3⟩
  wrapper : Fixed x 5 6
  verifier : Fixed x 7 8
  feed : Fixed x 9 10
  components : ∀ i < (components x).toNat, Fixed x (15 + 2 * i) (16 + 2 * i)
  mint : x.key 11 = ⟨QUOTE_MINT_0, QUOTE_MINT_1, QUOTE_MINT_2, QUOTE_MINT_3⟩
  token : x.key 12 = ⟨TOKEN_PROGRAM_0, TOKEN_PROGRAM_1, TOKEN_PROGRAM_2, TOKEN_PROGRAM_3⟩
  vaultOwner : (x.account 13).owner = ⟨TOKEN_PROGRAM_0, TOKEN_PROGRAM_1, TOKEN_PROGRAM_2, TOKEN_PROGRAM_3⟩
  vaultSize : (x.account 13).data.size = tokenAccountSize.toNat
  vaultMint : byteArrayReadPubkey (x.account 13).data 0 = ⟨QUOTE_MINT_0, QUOTE_MINT_1, QUOTE_MINT_2, QUOTE_MINT_3⟩
  usable : byteArrayRead (x.account 13).data 108 = 1

/-- **An accepted `ProposeRelease`, from the loader's state.** The operator that the config names has signed it, no release was
    pending, every program of the proposal is one that nobody can change any more, and the vault is a usable token account of the
    quote mint. That the loader lets nobody change a program without an upgrade authority is the loader's rule, not shown here. -/
theorem successor_from_loader (b : x.Small) {u : Unit} {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok u t)
    (op : byteArrayRead x.data 0 = 5) : Successor x := by
  rcases from_loader b with r | r
  · exact absurd h (r u t)
  generalize entrypoint ACC_MEM_LO x.state = run at h r
  cases r with
  | @proposeRelease s arr c _ count four g =>
    have p := RegisterProposed.proposal_ok h (premises b g).1 (Nat.le_refl _)
    have sh (i : UInt64) (l : i.toNat < 15) : Shows x s (Acc s arr i) i.toNat := g.handed.shows b i (Nat.lt_of_lt_of_le l (Nat.le_add_right ..))
    have more (i : UInt64) (l : i.toNat < 15 + 2 * c.toNat) : Shows x s (Acc s arr i) i.toNat := g.handed.shows b i l
    have own : readPubkey s x.programAt = x.program := g.handed.keeps.program_key b
    have s2 := sh 2 (by decide)
    obtain ⟨c1, c2, -⟩ := p.by_.record
    have cz : (x.account 2).data.size = configSize.toNat := s2.size.symm.trans (congrArg UInt64.toNat c2)
    have s13 := sh 13 (by decide)
    have vz : (x.account 13).data.size = tokenAccountSize.toNat := s13.size.symm.trans (congrArg UInt64.toNat p.collateral.sized)
    have v0 := s13.name (o := 0) (by rw [show (x.account (13 : UInt64).toNat).data.size = _ from vz]; decide)
    rw [UInt64.add_zero] at v0
    have k5 := (sh 5 (by decide)).key
    exact {
      signed := (sh 0 (by decide)).signer.mp p.by_.signed
      config := ⟨(s2.owner.symm.trans c1).trans own, cz⟩
      operator := ((s2.name (o := Cfg.operator) (by rw [show (x.account (2 : UInt64).toNat).data.size = _ from cz]; decide)).symm.trans
        p.by_.named.symm).trans (sh 0 (by decide)).key
      alone := (s2.name (o := Cfg.pendingRelease) (by rw [show (x.account (2 : UInt64).toNat).data.size = _ from cz]; decide)).symm.trans p.alone
      other := fun z => p.programs.other ((k5.trans z).trans own.symm)
      notCurve := fun z => p.programs.notCurve (k5.trans z)
      wrapper := fixed_on_chain (sh 5 (by decide)) (sh 6 (by decide)) p.programs.wrapper
      verifier := fixed_on_chain (sh 7 (by decide)) (sh 8 (by decide)) p.programs.verifier
      feed := fixed_on_chain (sh 9 (by decide)) (sh 10 (by decide)) p.programs.feed
      components := by
        have same : components x = c := count.symm
        rw [same]
        intro i l
        have lt (k : UInt64) (e : k.toNat = i) : k < c := UInt64.lt_iff_toNat_lt.mpr (e ▸ l)
        match i, l, lt with
        | 0, l, lt => exact fixed_on_chain (more 15 (by simp; omega)) (more 16 (by simp; omega)) (p.programs.first (lt 0 rfl))
        | 1, l, lt => exact fixed_on_chain (more 17 (by simp; omega)) (more 18 (by simp; omega)) (p.programs.second (lt 1 rfl))
        | 2, l, lt => exact fixed_on_chain (more 19 (by simp; omega)) (more 20 (by simp; omega)) (p.programs.third (lt 2 rfl))
        | 3, l, lt => exact fixed_on_chain (more 21 (by simp; omega)) (more 22 (by simp; omega)) (p.programs.fourth (lt 3 rfl))
        | i + 4, l, _ => omega
      mint := (sh 11 (by decide)).key.symm.trans p.collateral.mint
      token := (sh 12 (by decide)).key.symm.trans p.collateral.program
      vaultOwner := s13.owner.symm.trans p.collateral.owned
      vaultSize := vz
      vaultMint := v0.symm.trans p.collateral.holds
      usable := (s13.byte (o := 108) (by rw [show (x.account (13 : UInt64).toNat).data.size = _ from vz]; decide)).symm.trans p.collateral.usable }
  | _ o => rw [op] at o; exact absurd o (by decide)

end PerpUpG0004.Loader.Register
