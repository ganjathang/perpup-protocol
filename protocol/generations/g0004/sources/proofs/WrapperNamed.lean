/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The accounts that a reservation and a graduation accept: who signs, which programs and accounts stand at the fixed positions,
  and which release the curve belongs to. A check here only reads, so every statement is about the state in which it ran.
-/
import PerpUpG0004.EntryProofs
import PerpUpG0004.LpTerminal

set_option autoImplicit false

namespace PerpUpG0004.WrapperNamed

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Wrapper PerpUpG0004.EntryProofs

theorem step {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {b : β} {s t : SvmState} [i : Reads m] (h : (m >>= f) s = .ok b t) :
    ∃ a, m s = .ok a s ∧ f a s = .ok b t := by
  obtain ⟨a, u, h1, h2⟩ := bind_ok.mp h
  have e := i.same _ _ _ h1
  rw [e] at h1 h2
  exact ⟨a, h1, h2⟩

/-- Account `i` of the list at `arr` has this key. -/
def Names (s : SvmState) (arr i a b c d : UInt64) : Prop := readPubkey s (s.readU64 (arr + 8 * i) + 8) = ⟨a, b, c, d⟩

theorem acc_is {arr i v : UInt64} {s t : SvmState} (h : Wrapper.acc arr i s = .ok v t) : v = s.readU64 (arr + 8 * i) := (load64_ok.mp h).1
theorem key_at {arr i v : UInt64} {s t : SvmState} (h : Wrapper.keyAt arr i s = .ok v t) : v = s.readU64 (arr + 8 * i) + 8 := by
  unfold Wrapper.keyAt at h
  obtain ⟨_, h1, h⟩ := step h
  rw [(pure_ok.mp h).1, acc_is h1]; rfl
theorem named {arr i a b c d e v : UInt64} {o : Bool} {u : Unit} {s t : SvmState} (h1 : Wrapper.keyAt arr i s = .ok v s)
    (h2 : Wrapper.keyIs v a b c d s = .ok o s) (h3 : SolanaM.require o e s = .ok u t) : Names s arr i a b c d := by
  have q := (require_ok.mp h3).1
  rw [(GraduationProofs.key_is h2).1, key_at h1, decide_eq_true_eq] at q
  exact q
theorem signed {arr i e v : UInt64} {o : Bool} {u : Unit} {s t : SvmState} (h1 : Wrapper.acc arr i s = .ok v s)
    (h2 : AccountView.isSigner v s = .ok o s) (h3 : SolanaM.require o e s = .ok u t) : s.readU8 (s.readU64 (arr + 8 * i) + 1) ≠ 0 := by
  have q := (require_ok.mp h3).1
  rw [(signer_ok.mp h2).1, acc_is h1] at q
  simpa using q

/-- What a graduation has at its fixed positions: the payer signs, and every program, the DEX, its vault and the quote mint are
    the ones that this program was built for. -/
structure Fixed (s : SvmState) (arr : UInt64) : Prop where
  payer : s.readU8 (s.readU64 (arr + 8 * 0) + 1) ≠ 0
  system : Names s arr 2 0 0 0 0
  token : Names s arr 3 TOKEN_PROGRAM_0 TOKEN_PROGRAM_1 TOKEN_PROGRAM_2 TOKEN_PROGRAM_3
  core : Names s arr 4 CORE_PROGRAM_0 CORE_PROGRAM_1 CORE_PROGRAM_2 CORE_PROGRAM_3
  adapter : Names s arr 5 ADAPTER_PROGRAM_0 ADAPTER_PROGRAM_1 ADAPTER_PROGRAM_2 ADAPTER_PROGRAM_3
  matcher : Names s arr 6 MATCHER_PROGRAM_0 MATCHER_PROGRAM_1 MATCHER_PROGRAM_2 MATCHER_PROGRAM_3
  quote : Names s arr 7 QUOTE_MINT_0 QUOTE_MINT_1 QUOTE_MINT_2 QUOTE_MINT_3
  dex : Names s arr 10 DEX_0 DEX_1 DEX_2 DEX_3
  vault : Names s arr 11 VAULT_0 VAULT_1 VAULT_2 VAULT_3
  curve : Names s arr 23 CURVE_PROGRAM_0 CURVE_PROGRAM_1 CURVE_PROGRAM_2 CURVE_PROGRAM_3

theorem fixed_ok {arr : UInt64} {u : Unit} {s t : SvmState} (h : checkFixed arr s = .ok u t) : Fixed s arr := by
  unfold checkFixed at h
  obtain ⟨_, a0, h⟩ := step h
  obtain ⟨_, b0, h⟩ := step h
  obtain ⟨_, c0, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, a2, h⟩ := step h
  obtain ⟨_, b2, h⟩ := step h
  obtain ⟨_, c2, h⟩ := step h
  obtain ⟨_, a3, h⟩ := step h
  obtain ⟨_, b3, h⟩ := step h
  obtain ⟨_, c3, h⟩ := step h
  obtain ⟨_, a4, h⟩ := step h
  obtain ⟨_, b4, h⟩ := step h
  obtain ⟨_, c4, h⟩ := step h
  obtain ⟨_, a5, h⟩ := step h
  obtain ⟨_, b5, h⟩ := step h
  obtain ⟨_, c5, h⟩ := step h
  obtain ⟨_, a6, h⟩ := step h
  obtain ⟨_, b6, h⟩ := step h
  obtain ⟨_, c6, h⟩ := step h
  obtain ⟨_, a7, h⟩ := step h
  obtain ⟨_, b7, h⟩ := step h
  obtain ⟨_, c7, h⟩ := step h
  obtain ⟨_, a8, h⟩ := step h
  obtain ⟨_, b8, h⟩ := step h
  obtain ⟨_, c8, h⟩ := step h
  obtain ⟨_, a9, h⟩ := step h
  obtain ⟨_, b9, h⟩ := step h
  obtain ⟨_, c9, h⟩ := step h
  obtain ⟨_, a10, h⟩ := step h
  obtain ⟨_, b10, h⟩ := step h
  exact ⟨signed a0 b0 c0, named a2 b2 c2, named a3 b3 c3, named a4 b4 c4, named a5 b5 c5, named a6 b6 c6, named a7 b7 c7,
    named a8 b8 c8, named a9 b9 c9, named a10 b10 h⟩

/-- The same for a reservation. -/
structure ReserveFixed (s : SvmState) (arr : UInt64) : Prop where
  payer : s.readU8 (s.readU64 (arr + 8 * 0) + 1) ≠ 0
  dex : Names s arr 2 DEX_0 DEX_1 DEX_2 DEX_3
  quote : Names s arr 3 QUOTE_MINT_0 QUOTE_MINT_1 QUOTE_MINT_2 QUOTE_MINT_3
  core : Names s arr 8 CORE_PROGRAM_0 CORE_PROGRAM_1 CORE_PROGRAM_2 CORE_PROGRAM_3
  system : Names s arr 9 0 0 0 0

theorem reserve_fixed {arr : UInt64} {u : Unit} {s t : SvmState} (h : checkReserveFixed arr s = .ok u t) : ReserveFixed s arr := by
  unfold checkReserveFixed at h
  obtain ⟨_, a0, h⟩ := step h
  obtain ⟨_, b0, h⟩ := step h
  obtain ⟨_, c0, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, a2, h⟩ := step h
  obtain ⟨_, b2, h⟩ := step h
  obtain ⟨_, c2, h⟩ := step h
  obtain ⟨_, a3, h⟩ := step h
  obtain ⟨_, b3, h⟩ := step h
  obtain ⟨_, c3, h⟩ := step h
  obtain ⟨_, a4, h⟩ := step h
  obtain ⟨_, b4, h⟩ := step h
  obtain ⟨_, c4, h⟩ := step h
  obtain ⟨_, a5, h⟩ := step h
  obtain ⟨_, b5, h⟩ := step h
  exact ⟨signed a0 b0 c0, named a2 b2 c2, named a3 b3 c3, named a4 b4 c4, named a5 b5 h⟩

/-- The release that the curve record at `c` names, by its whole address, and it was made for the program whose id is at `program`. -/
structure OfRelease (s : SvmState) (release c program : UInt64) : Prop where
  sized : s.readU64 (release + 80) = releaseSize
  bound : readPubkey s (release + 8) = readPubkey s (c + Crv.release)
  wrapper : readPubkey s (release + 88 + releaseWrapper) = readPubkey s program

theorem release_ok {arr c program : UInt64} {u : Unit} {s t : SvmState} (h : checkRelease arr c program s = .ok u t) :
    OfRelease s (s.readU64 (arr + 8 * 27)) c program := by
  unfold checkRelease at h
  obtain ⟨_, a1, h⟩ := step h
  obtain rfl := acc_is a1
  obtain ⟨_, l1, h⟩ := step h
  obtain ⟨_, h1, h⟩ := step h
  obtain ⟨_, h2, h⟩ := step h
  obtain ⟨_, h3, h⟩ := step h
  unfold requireKey at h2
  obtain ⟨_, h4, h2⟩ := step h2
  refine ⟨?_, (GraduationProofs.equal_ok h4 h2).1, (GraduationProofs.equal_ok h3 h).1⟩
  rw [← (len_ok.mp l1).1]; exact eq_of_beq (require_ok.mp h1).1

/-- The curve of a reservation is a record of the Curve program that this program was built for, and belongs to such a release. -/
theorem reserve_curve {arr program c : UInt64} {s t : SvmState} (h : checkReserveCurve arr program s = .ok c t) :
    c = s.readU64 (arr + 8 * 5) + 88 ∧
      readPubkey s (s.readU64 (arr + 8 * 5) + 40) = ⟨CURVE_PROGRAM_0, CURVE_PROGRAM_1, CURVE_PROGRAM_2, CURVE_PROGRAM_3⟩ ∧
      s.readU64 (s.readU64 (arr + 8 * 5) + 80) = curveSize ∧ s.readU64 (s.readU64 (arr + 8 * 5) + 88) = curveMagic ∧
      OfRelease s (s.readU64 (arr + 8 * 6)) c program := by
  unfold checkReserveCurve at h
  obtain ⟨_, a1, h⟩ := step h
  obtain rfl := acc_is a1
  obtain ⟨_, k1, h⟩ := step h
  obtain ⟨_, h1, h⟩ := step h
  obtain ⟨_, l2, h⟩ := step h
  obtain ⟨_, h2, h⟩ := step h
  obtain ⟨_, l3, h⟩ := step h
  obtain ⟨_, h3, h⟩ := step h
  obtain ⟨_, a2, h⟩ := step h
  obtain rfl := acc_is a2
  obtain ⟨_, l4, h⟩ := step h
  obtain ⟨_, h4, h⟩ := step h
  obtain ⟨_, h5, h⟩ := step h
  obtain ⟨_, k6, h⟩ := step h
  obtain ⟨_, h6, h⟩ := step h
  have e := (pure_ok.mp h).1
  unfold requireKey at h5
  obtain ⟨_, k5, h5⟩ := step h5
  have q1 := (require_ok.mp h1).1
  rw [(GraduationProofs.key_is k1).1] at q1
  have q2 := eq_of_beq (require_ok.mp h2).1
  have q3 := eq_of_beq (require_ok.mp h3).1
  have q4 := eq_of_beq (require_ok.mp h4).1
  rw [(len_ok.mp l2).1] at q2
  rw [(load64_ok.mp l3).1, UInt64.add_zero] at q3
  rw [(len_ok.mp l4).1] at q4
  subst e
  exact ⟨rfl, of_decide_eq_true q1, q2, q3, q4, (GraduationProofs.equal_ok k5 h5).1, (GraduationProofs.equal_ok k6 h6).1⟩

/-- **The last redemption pays what was asked for**: at least the minimum in the instruction data, and nothing only if the holder
    said so in byte 17. -/
theorem payment_agreed {data v pay : UInt64} {s t : SvmState} (h : terminalPayment data v s = .ok pay t) :
    s.readU64 (data + 9) ≤ pay ∧ (pay ≠ 0 ∨ s.readU8 (data + 17) = 1) := by
  unfold terminalPayment at h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, l1, h⟩ := step h
  obtain ⟨_, h1, h⟩ := step h
  obtain ⟨_, l2, h⟩ := step h
  obtain ⟨_, h2, h⟩ := step h
  rw [(pure_ok.mp h).1]
  have q1 := (require_ok.mp h1).1
  have q2 := of_decide_eq_true (require_ok.mp h2).1
  rw [(load8_ok.mp l1).1] at q1
  rw [(load64_ok.mp l2).1] at q2
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at q1
  exact ⟨q2, q1⟩

end PerpUpG0004.WrapperNamed
