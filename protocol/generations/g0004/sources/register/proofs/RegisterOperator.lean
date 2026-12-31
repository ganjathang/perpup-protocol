/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Who may govern the platform: an accepted proposal, activation or cancellation was signed by the operator that the config
  names, and a proposed operator has a limited time to accept.
-/
import PerpUpG0004.RegisterHandlers

set_option autoImplicit false

namespace PerpUpG0004.RegisterOperator

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Register PerpUpG0004.RegisterSteps
  PerpUpG0004.RegisterHandlers

/-- `operator` signed, `config` is this program's config record, and it names that operator. -/
structure ByOperator (s : SvmState) (operator config program : UInt64) : Prop where
  signed : s.readU8 (operator + 1) ≠ 0
  record : IsRecord s config program configSize configMagic
  named : readPubkey s (operator + 8) = readPubkey s (config + 88 + Cfg.operator)

theorem operator_ok {operator config program d : UInt64} {s t : SvmState} (h : operatorConfig operator config program s = .ok d t)
    (a0 : Account operator) (a1 : Account config) (room : 168 ≤ s.stackSp.toNat) (top : s.stackSp.toNat ≤ ACC_MEM_LO.toNat) :
    d = config + 88 ∧ ByOperator s operator config program ∧ Moved s.stackSp.toNat 168 Nowhere s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold operatorConfig at h
  obtain ⟨_, x1, h1, h⟩ := bind_ok.mp h
  obtain ⟨z1, signed⟩ := sign_ok h1
  rw [z1] at h
  obtain ⟨d', x2, h2, h⟩ := bind_ok.mp h
  obtain ⟨ed, rec, m⟩ := config_ok (top := s.stackSp.toNat) h2 room (Nat.le_refl _) (by omega)
  rw [ed] at h
  obtain ⟨c, x3, h3, h⟩ := bind_ok.mp h
  obtain ⟨ec, z3⟩ := (pubkeyEq_ok_iff ..).mp h3
  rw [z3] at h
  obtain ⟨_, x4, h4, h⟩ := bind_ok.mp h
  obtain ⟨c4, z4⟩ := require_ok.mp h4
  rw [z4] at h
  obtain ⟨e, z⟩ := pure_ok.mp h
  rw [ec, decide_eq_true_eq] at c4
  have b0 := a0.1; have b1 := a1.1
  have b0' := a0.2; have b1' := a1.2
  have p0 : (operator + 8).toNat = operator.toNat + 8 := acc_add a0 (by decide)
  have p1 : (config + (88 + Cfg.operator)).toNat = config.toNat + (88 + Cfg.operator).toNat := acc_add a1 (by decide)
  have small : (88 + Cfg.operator).toNat ≤ 1024 := by decide
  have k0 : readPubkey x2 (operator + 8) = readPubkey s (operator + 8) := m.key (by omega) (by omega) fun _ _ _ z => z
  have k1 : readPubkey x2 (config + 88 + Cfg.operator) = readPubkey s (config + 88 + Cfg.operator) := by
    rw [UInt64.add_assoc]; exact m.key (by omega) (by omega) fun _ _ _ z => z
  have q : readPubkey x2 (operator + 8) = readPubkey x2 (config + 88 + Cfg.operator) := c4
  rw [k0, k1] at q
  exact ⟨e, ⟨signed, rec, q⟩, z ▸ m⟩

/-! ### The functions that only the operator can use -/

section
variable {arr data program : UInt64} {u : Unit} {s t : SvmState}

theorem list_low {n : Nat} (i : Input s arr n) : s.stackSp.toNat ≤ ACC_MEM_LO.toNat := by
  have := i.low; have := i.high; omega

/-- `CancelOperator`, `ActivateRelease` and `CancelRelease` begin with the same check of accounts 0 and 1. -/
theorem cancelOperator_by (h : cancelOperator arr program s = .ok u t) (i : Input s arr 2) (room : 168 ≤ s.stackSp.toNat) :
    ByOperator s (Acc s arr 0) (Acc s arr 1) program := by
  unfold cancelOperator at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  rw [(acc_ok.mp h1).2] at h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  rw [(writableReq_ok h2).1] at h
  obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
  obtain ⟨e3, z3⟩ := acc_ok.mp h3
  rw [z3, e3] at h
  obtain ⟨_, _, h4, h⟩ := bind_ok.mp h
  obtain ⟨e4, z4⟩ := acc_ok.mp h4
  rw [z4, e4] at h
  obtain ⟨_, _, h5, -⟩ := bind_ok.mp h
  exact (operator_ok h5 (i.acc 0 (by decide)) (i.acc 1 (by decide)) room (list_low i)).2.1

theorem activateRelease_by (h : activateRelease arr program s = .ok u t) (i : Input s arr 3) (room : 168 ≤ s.stackSp.toNat) :
    ByOperator s (Acc s arr 0) (Acc s arr 1) program := by
  unfold activateRelease at h
  obtain ⟨_, _, h0, h⟩ := bind_ok.mp h
  rw [(acc_ok.mp h0).2] at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  rw [(acc_ok.mp h1).2] at h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  rw [(writableReq_ok h2).1] at h
  obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
  obtain ⟨e3, z3⟩ := acc_ok.mp h3
  rw [z3, e3] at h
  obtain ⟨_, _, h4, h⟩ := bind_ok.mp h
  obtain ⟨e4, z4⟩ := acc_ok.mp h4
  rw [z4, e4] at h
  obtain ⟨_, _, h5, -⟩ := bind_ok.mp h
  exact (operator_ok h5 (i.acc 0 (by decide)) (i.acc 1 (by decide)) room (list_low i)).2.1

theorem cancelRelease_by (h : cancelRelease arr program s = .ok u t) (i : Input s arr 3) (room : 168 ≤ s.stackSp.toNat) :
    ByOperator s (Acc s arr 0) (Acc s arr 1) program := by
  unfold cancelRelease at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  rw [(acc_ok.mp h1).2] at h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  rw [(writableReq_ok h2).1] at h
  obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
  obtain ⟨e3, z3⟩ := acc_ok.mp h3
  rw [z3, e3] at h
  obtain ⟨_, _, h4, h⟩ := bind_ok.mp h
  obtain ⟨e4, z4⟩ := acc_ok.mp h4
  rw [z4, e4] at h
  obtain ⟨_, _, h5, -⟩ := bind_ok.mp h
  exact (operator_ok h5 (i.acc 0 (by decide)) (i.acc 1 (by decide)) room (list_low i)).2.1
end

/-! ### The time in which a proposed operator can accept -/

/-- An accepted run of `f` leaves the time of the clock as it was. -/
class Timeless {α : Type} (f : SolanaM α) : Prop where
  time : ∀ (s : SvmState) (a : α) (t : SvmState), f s = .ok a t → t.unixTimestamp = s.unixTimestamp

instance timeless_bind {α β : Type} (m : SolanaM α) (f : α → SolanaM β) [i : Timeless m] [j : ∀ a, Timeless (f a)] : Timeless (m >>= f) := ⟨fun s a t h => by
  obtain ⟨x, u, h1, h2⟩ := bind_ok.mp h
  exact ((j x).time u a t h2).trans (i.time s x u h1)⟩
instance {α : Type} (c : Prop) [Decidable c] (f g : SolanaM α) [Timeless f] [Timeless g] : Timeless (if c then f else g) := by
  split <;> infer_instance
instance {α : Type} (a : α) : Timeless (pure a) := ⟨fun s b t h => by rw [(pure_ok.mp h).2]⟩
instance (c : Bool) (e : UInt64) : Timeless (SolanaM.require c e) := ⟨fun s a t h => by rw [(require_ok.mp h).2]⟩
instance (p o : UInt64) : Timeless (loadU8 p o) := ⟨fun s a t h => by rw [(load8_ok.mp h).2]⟩
instance (p o : UInt64) : Timeless (loadU64 p o) := ⟨fun s a t h => by rw [(load64_ok.mp h).2]⟩
instance (p : UInt64) : Timeless (AccountView.dataLen p) := ⟨fun s a t h => by rw [(len_ok.mp h).2]⟩
instance (p o : UInt64) (v : UInt8) : Timeless (storeU8 p o v) := ⟨fun s a t h => by rw [store8_ok.mp h]; rfl⟩
instance (p o : UInt64) (v : UInt32) : Timeless (storeU32 p o v) := ⟨fun s a t h => by cases h; rfl⟩
instance (p o v : UInt64) : Timeless (storeU64 p o v) := ⟨fun s a t h => by rw [store64_ok.mp h]; rfl⟩
instance (a b : UInt64) : Timeless (pubkeyEq a b) := ⟨fun s c t h => by rw [((pubkeyEq_ok_iff ..).mp h).2]⟩
instance (n : UInt64) : Timeless (stackAlloc n) := ⟨fun s a t h => by
  unfold stackAlloc rawStackAlloc at h
  cases h; rfl⟩
theorem bytes_time (bs : List UInt8) : ∀ (s : SvmState) (p : UInt64), (s.writeBytes p bs).unixTimestamp = s.unixTimestamp := by
  induction bs with
  | nil => intro s p; rfl
  | cons b bs ih => intro s p; exact (ih _ _).trans rfl
instance (v n o : UInt64) : Timeless (sysSha256 v n o) := ⟨fun s a t h => by
  unfold sysSha256 at h
  split at h
  · cases h
  simp only [SvmStep.ok.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact bytes_time ..⟩
instance (a i : UInt64) : Timeless (Register.acc a i) := ⟨fun s x t h => by rw [(acc_ok.mp h).2]⟩
instance (a : UInt64) : Timeless (Register.requireWritable a) := ⟨fun s x t h => by rw [(writableReq_ok h).1]⟩
instance (a : UInt64) : Timeless (Register.requireSignature a) := ⟨fun s x t h => by rw [(sign_ok h).1]⟩
instance (a : UInt64) : Timeless (zeroKey a) := ⟨fun s x t h => by rw [(zeroKey_ok h).1]⟩
instance (s i p l : UInt64) : Timeless (Register.part s i p l) := by unfold Register.part; infer_instance
instance (s : UInt64) (t : UInt32) (b : UInt8) : Timeless (addressTail s t b) := by unfold addressTail; infer_instance
instance (k s l p t : UInt64) : Timeless (seedDiff k s l p t) := by
  unfold seedDiff
  repeat first | infer_instance | refine @timeless_bind _ _ _ _ ?_ ?_ | intro _
instance (a p z m e : UInt64) : Timeless (Register.record a p z m e) := by unfold Register.record; infer_instance
instance (a p : UInt64) : Timeless (Register.configRecord a p) := by unfold Register.configRecord; infer_instance
instance (o c p : UInt64) : Timeless (operatorConfig o c p) := by unfold operatorConfig; infer_instance

theorem clock_time {b rc : UInt64} {s t : SvmState} (h : sysGetClock b s = .ok rc t) (z : rc = 0) :
    t.readU64 (b + 32) = s.unixTimestamp := by
  unfold sysGetClock at h
  split at h
  · cases h; simp at z
  · split at h
    · cases h
    · cases h
      exact SvmState.readU64_writeU64_same ..

/-- The clock's time with the sign bit flipped, so that the order of the words is the order of the times. -/
theorem now_ok {now : UInt64} {s t : SvmState} (h : nowOrdered s = .ok now t) (room : 40 ≤ s.stackSp.toNat) :
    now = s.unixTimestamp ^^^ signBit := by
  unfold nowOrdered readClock at h
  obtain ⟨b, x1, al, h⟩ := bind_ok.mp h
  obtain ⟨e, -, -⟩ := alloc_ok al (by decide) room
  have n : (40 : UInt64).toNat = 40 := rfl
  rw [n] at e
  have top := s.stackSp.toNat_lt
  have w : b.toNat + 40 < 2 ^ 64 := by omega
  obtain ⟨_, x2, h2, h⟩ := bind_ok.mp h
  obtain ⟨rc, x3, call, h3⟩ := bind_ok.mp h2
  obtain ⟨z, zx⟩ := require_ok.mp h3
  rw [zx] at h
  obtain ⟨v, x4, h4, h⟩ := bind_ok.mp h
  obtain ⟨e4, z4⟩ := load64_ok.mp h4
  rw [(pure_ok.mp h).1, e4]
  have before : x1.unixTimestamp = s.unixTimestamp := Timeless.time _ _ _ al
  rw [clock_time call (eq_of_beq z), before]

/-- What an accepted `ProposeOperator` has checked: the operator signed, the proposed key is neither zero nor the operator's own,
    and the proposal ends after the present time, at most `OPERATOR_PROPOSAL_MAX_SECONDS` after it. Times are compared with their
    sign bit flipped, which is the order of signed numbers. -/
structure Proposed (s : SvmState) (arr data program : UInt64) : Prop where
  by_ : ByOperator s (Acc s arr 0) (Acc s arr 1) program
  some_ : readPubkey s (data + 1) ≠ Pubkey.zero
  other : readPubkey s (data + 1) ≠ readPubkey s (Acc s arr 1 + 88 + Cfg.operator)
  later : s.unixTimestamp ^^^ signBit < s.readU64 (data + 33) ^^^ signBit
  soon : (s.readU64 (data + 33) ^^^ signBit).toNat ≤ (s.unixTimestamp ^^^ signBit).toNat + OPERATOR_PROPOSAL_MAX_SECONDS.toNat

theorem propose_window {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : proposeOperator arr data program s = .ok u t)
    (g : RegisterHandlers.Given s arr data program 2 41) : Proposed s arr data program := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have room := g.room
  have top := list_low g.input
  obtain ⟨d1, d2, -⟩ := g.data
  have a1 := g.input.acc 1 (by decide)
  unfold proposeOperator at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  rw [(acc_ok.mp h1).2] at h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  rw [(writableReq_ok h2).1] at h
  obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
  obtain ⟨e3, z3⟩ := acc_ok.mp h3
  rw [z3, e3] at h
  obtain ⟨_, _, h4, h⟩ := bind_ok.mp h
  obtain ⟨e4, z4⟩ := acc_ok.mp h4
  rw [z4, e4] at h
  obtain ⟨d, x5, h5, h⟩ := bind_ok.mp h
  obtain ⟨ed, by_, m⟩ := operator_ok h5 (g.input.acc 0 (by decide)) a1 (by omega) top
  have time : x5.unixTimestamp = s.unixTimestamp := Timeless.time _ _ _ h5
  rw [ed] at h
  have r5 := m.room
  have e1 : (data + 1).toNat = data.toNat + 1 := plus (by have : (1 : UInt64).toNat = 1 := rfl; omega)
  have e33 : (data + 33).toNat = data.toNat + 33 := plus (by have : (33 : UInt64).toNat = 33 := rfl; omega)
  have k1 : readPubkey x5 (data + 1) = readPubkey s (data + 1) := m.key (by omega) (by omega) fun _ _ _ z => z
  have k33 : x5.readU64 (data + 33) = s.readU64 (data + 33) := m.r64 (by omega) (by omega) fun _ _ _ z => z
  have b1 := a1.1; have b1' := a1.2
  have p1 : (s.readU64 (arr + 8 * 1) + (88 + Cfg.operator)).toNat = (s.readU64 (arr + 8 * 1)).toNat + (88 + Cfg.operator).toNat :=
    acc_add a1 (by decide)
  have small : (88 + Cfg.operator).toNat ≤ 1024 := by decide
  have kc : readPubkey x5 (s.readU64 (arr + 8 * 1) + 88 + Cfg.operator) = readPubkey s (s.readU64 (arr + 8 * 1) + 88 + Cfg.operator) := by
    rw [UInt64.add_assoc]; exact m.key (by omega) (by omega) fun _ _ _ z => z
  obtain ⟨zero, _, h6, h⟩ := bind_ok.mp h
  obtain ⟨z6, e6⟩ := zeroKey_ok h6
  rw [z6] at h
  obtain ⟨_, _, h7, h⟩ := bind_ok.mp h
  obtain ⟨c7, z7⟩ := require_ok.mp h7
  rw [z7] at h
  obtain ⟨same, _, h8, h⟩ := bind_ok.mp h
  obtain ⟨e8, z8⟩ := (pubkeyEq_ok_iff ..).mp h8
  rw [z8] at h
  obtain ⟨_, _, h9, h⟩ := bind_ok.mp h
  obtain ⟨c9, z9⟩ := require_ok.mp h9
  rw [z9] at h
  obtain ⟨expiry, _, h10, h⟩ := bind_ok.mp h
  obtain ⟨e10, z10⟩ := load64_ok.mp h10
  rw [z10] at h
  obtain ⟨now, x11, h11, h⟩ := bind_ok.mp h
  have e11 := now_ok h11 (by omega)
  obtain ⟨last, x12, h12, h⟩ := bind_ok.mp h
  unfold addTime at h12
  obtain ⟨_, _, h13, h14⟩ := bind_ok.mp h12
  obtain ⟨c13, z13⟩ := require_ok.mp h13
  obtain ⟨e14, -⟩ := pure_ok.mp h14
  obtain ⟨_, _, h15, -⟩ := bind_ok.mp h
  obtain ⟨c15, -⟩ := require_ok.mp h15
  rw [Bool.and_eq_true] at c15
  have l1 := of_decide_eq_true c15.1
  have l2 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true c15.2)
  have l3 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true c13)
  have full : (0xffffffffffffffff - OPERATOR_PROPOSAL_MAX_SECONDS).toNat + OPERATOR_PROPOSAL_MAX_SECONDS.toNat < 2 ^ 64 := by decide
  rw [e14, plus (by omega)] at l2
  rw [e10, k33, e11, time] at l1 l2
  refine ⟨by_, fun z => ?_, fun z => ?_, l1, l2⟩
  · rw [e6.mpr (k1.trans z)] at c7
    exact absurd c7 (by decide)
  · rw [e8, decide_eq_true (k1.trans (z.trans kc.symm))] at c9
    exact absurd c9 (by decide)

end PerpUpG0004.RegisterOperator
