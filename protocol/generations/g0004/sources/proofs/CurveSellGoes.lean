/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The money of a sale. Its calls are accepted: the supply falls by the shares, the net amount goes to the designated payment account
  and the fee into the fee escrow, and the balances that the Curve reads back are the ones it expects (`Settled`). The payment of the
  seller's part out of the pot is accepted too (`part_paid`).
-/
import PerpUpG0004.CancelGoes
import PerpUpG0004.CurveBurns
import PerpUpG0004.CurvePays
import PerpUpG0004.CurvePhase
import PerpUpG0004.CurveRecordGoes

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.CurveSellGoes

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Curve PerpUpG0004.CurvePhase
open PerpUpG0004.LpSteps (Usable tokenProgram)
open PerpUpG0004.TokenTakes PerpUpG0004.TransferAccepts PerpUpG0004.CurveBurns PerpUpG0004.CurvePays
open PerpUpG0004.CurveRecordGoes (after store_word load_word)

/-! ### What a run leaves besides the memory -/

/-- What the next call needs to find as it was: who is called and by whom, what the caller may pass on, and the runtime's bounds. -/
structure Env (s t : SvmState) : Prop where
  handler : t.cpiHandler = s.cpiHandler
  caller : t.callerProgramId = s.callerProgramId
  privileges : t.callerSlotPrivileges = s.callerSlotPrivileges
  lens : t.callerSlotOrigDataLens = s.callerSlotOrigDataLens
  linked : t.linkedCalleeProgs = s.linkedCalleeProgs
  baseline : s.cpiBaselineMem = none → t.cpiBaselineMem = none
  allocated : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC → t.txDataAllocated ≤ MAX_TX_DATA_ALLOC

theorem Env.refl (s : SvmState) : Env s s := ⟨rfl, rfl, rfl, rfl, rfl, id, id⟩
theorem Env.trans {s t u : SvmState} (a : Env s t) (b : Env t u) : Env s u :=
  ⟨b.1.trans a.1, b.2.trans a.2, b.3.trans a.3, b.4.trans a.4, b.5.trans a.5, fun z => b.6 (a.6 z), fun z => b.7 (a.7 z)⟩

/-- Every accepted run of `m` leaves it. -/
class Leaves {α : Type} (m : SolanaM α) : Prop where
  leaves : ∀ (s : SvmState) (a : α) (t : SvmState), m s = .ok a t → Env s t

theorem left {α : Type} {m : SolanaM α} [i : Leaves m] {s t : SvmState} {a : α} (h : m s = .ok a t) : Env s t := i.leaves s a t h
theorem sunk {α : Type} {m : SolanaM α} {k : Nat} [i : Sinks m k] {s t : SvmState} {a : α} (r : k ≤ s.stackSp.toNat) (h : m s = .ok a t) :
    t.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ t.stackSp.toNat + k := i.sp s a t r h

theorem env_local {s t : SvmState} (h : CancelGoes.Local s t) : Env s t := by
  unfold CancelGoes.Local at h
  generalize t.mem = m at h
  generalize t.stackSp = p at h
  subst h
  exact ⟨rfl, rfl, rfl, rfl, rfl, id, id⟩

instance leaves_bind {α β : Type} (m : SolanaM α) (f : α → SolanaM β) [i : Leaves m] [j : ∀ a, Leaves (f a)] : Leaves (m >>= f) := ⟨fun s a t h => by
  obtain ⟨x, u, h1, h2⟩ := bind_ok.mp h
  exact (i.leaves s x u h1).trans ((j x).leaves u a t h2)⟩
instance (priority := low) {α : Type} (m : SolanaM α) [i : CancelGoes.Keeps m] : Leaves m := ⟨fun s a t h => env_local (i.keeps s a t h)⟩
instance (priority := low) {α : Type} (m : SolanaM α) [i : Reads m] : Leaves m := ⟨fun s a t h => by rw [i.same s a t h]; exact .refl s⟩
instance (p o : UInt64) (v : UInt16) : Leaves (storeU16 p o v) := ⟨fun s x t h => by cases h; exact env_local rfl⟩
instance (a b c d e : UInt64) : Leaves (sysInvokeSignedC a b c d e) := ⟨fun s rc t h => by
  unfold sysInvokeSignedC at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · rename_i big
                cases h
                refine ⟨rfl, rfl, rfl, rfl, rfl, fun z => ?_, fun _ => ?_⟩
                · show (if s.cpiBaselineMem.isSome then _ else s.cpiBaselineMem) = none
                  rw [z]; rfl
                · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at big
                  exact UInt64.not_lt.mp big.2⟩

/-- Shows that the functions named consist of such steps. -/
macro "leaves_" " [" ds:ident,* "]" : tactic =>
  `(tactic| (unfold $[$ds]*; (try dsimp only); repeat' (first | refine @leaves_bind _ _ _ _ ?_ (fun _ => ?_) | infer_instance | split)))

instance (p a : UInt64) (w g : UInt8) : Leaves (writeMeta p a w g) := ⟨fun s x t h => by cases h; exact env_local rfl⟩
instance (p a : UInt64) : Leaves (writeAccountInfo p a) := by leaves_ [writeAccountInfo, AccountView.dataLen]
instance (p a b c d e : UInt64) : Leaves (writeInstruction p a b c d e) := by leaves_ [writeInstruction]
instance (v i p l : UInt64) : CancelGoes.Keeps (Curve.part v i p l) := by keeps [Curve.part]
instance (a b : UInt64) : Leaves (curveSigner a b) := by leaves_ [curveSigner, Curve.seedKey, Curve.signerFor]
instance (a b c d e : UInt64) : Leaves (transferByCurve a b c d e) := by leaves_ [transferByCurve]
instance (a b c d e : UInt64) : Leaves (tokenBurn a b c d e) := by leaves_ [tokenBurn]
instance sinks_transfer (a b c d e : UInt64) : Sinks (transferByCurve a b c d e) 528 := by sinks [transferByCurve]
instance sinks_burn (a b c d e : UInt64) : Sinks (tokenBurn a b c d e) 272 := by sinks [tokenBurn]

/-! ### The nine accounts

    0 the seller, 1 the curve, 2 the share mint, 3 the seller's shares, 4 the quote mint, 5 the escrow, 6 the account that is paid,
    7 the fee escrow, 8 the Token program. -/

/-- The words that a sale may change outside the stack: with `pot`, the carry and the counters of the fees in the record; the supply of
    the share mint; and four balances. -/
def Touch (P : UInt64 → UInt64) (pot : Prop) (y : Nat) : Prop :=
  (pot ∧ (P 1).toNat + 696 ≤ y ∧ y < (P 1).toNat + 728) ∨ ((P 2).toNat + 124 ≤ y ∧ y < (P 2).toNat + 132) ∨
    ((P 3).toNat + 152 ≤ y ∧ y < (P 3).toNat + 160) ∨ ((P 5).toNat + 152 ≤ y ∧ y < (P 5).toNat + 160) ∨
    ((P 6).toNat + 152 ≤ y ∧ y < (P 6).toNat + 160) ∨ ((P 7).toNat + 152 ≤ y ∧ y < (P 7).toNat + 160)

/-- The `n` bytes from offset `o` of account `i` on are none of them. -/
def Free (i : UInt64) (o n : Nat) : Prop :=
  (i ≠ 1 ∨ o + n ≤ 696 ∨ 728 ≤ o) ∧ (i ≠ 2 ∨ o + n ≤ 124 ∨ 132 ≤ o) ∧ ((i ≠ 3 ∧ i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 7) ∨ o + n ≤ 152 ∨ 160 ≤ o)
instance (i : UInt64) (o n : Nat) : Decidable (Free i o n) :=
  inferInstanceAs (Decidable ((i ≠ 1 ∨ o + n ≤ 696 ∨ 728 ≤ o) ∧ (i ≠ 2 ∨ o + n ≤ 124 ∨ 132 ≤ o) ∧
    ((i ≠ 3 ∧ i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 7) ∨ o + n ≤ 152 ∨ 160 ≤ o)))

/-- Nine accounts of the instruction, each beside the others, above the stack. -/
structure Ground (P : UInt64 → UInt64) (s : SvmState) : Prop where
  acc : ∀ i : UInt64, i.toNat < 9 → Account (P i)
  apart : ∀ i j : UInt64, i.toNat < 9 → j.toNat < 9 → i ≠ j → (P i).toNat + 1000 ≤ (P j).toNat ∨ (P j).toNat + 1000 ≤ (P i).toNat
  top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat

/-- Above the stack, `t` is `s` but for those words. What the stack keeps is said where it is needed. -/
structure Moved (P : UInt64 → UInt64) (pot : Prop) (s t : SvmState) : Prop where
  env : Env s t
  low : t.stackSp.toNat ≤ s.stackSp.toNat
  mem : ∀ y : UInt64, ACC_MEM_LO.toNat ≤ y.toNat → ¬ Touch P pot y.toNat → t.mem y = s.mem y

section
variable {P : UInt64 → UInt64} {pot : Prop} {s t u : SvmState}

theorem Moved.refl (P : UInt64 → UInt64) (pot : Prop) (s : SvmState) : Moved P pot s s := ⟨.refl s, Nat.le_refl _, fun _ _ _ => rfl⟩
theorem Moved.trans (a : Moved P pot s t) (b : Moved P pot t u) : Moved P pot s u :=
  ⟨a.env.trans b.env, Nat.le_trans b.low a.low, fun y l f => (b.mem y l f).trans (a.mem y l f)⟩
theorem Moved.more (a : Moved P pot s t) : Moved P True s t :=
  ⟨a.env, a.low, fun y l f => a.mem y l fun h => f (h.imp (fun h => ⟨trivial, h.2⟩) id)⟩
theorem Ground.down (g : Ground P s) (m : Moved P pot s t) : Ground P t := ⟨g.acc, g.apart, Nat.le_trans m.low g.top⟩

theorem untouched (g : Ground P s) {i : UInt64} (l : i.toNat < 9) {y o n : Nat} (lo : (P i).toNat + o ≤ y) (hi : y < (P i).toNat + o + n)
    (small : o + n ≤ 1000) (f : Free i o n) : ¬ Touch P pot y := by
  obtain ⟨f1, f2, f3⟩ := f
  have gap (j : UInt64) (lj : j.toNat < 9) : i = j ∨ ((P i).toNat + 1000 ≤ (P j).toNat ∨ (P j).toNat + 1000 ≤ (P i).toNat) := by
    by_cases e : i = j
    · exact .inl e
    · exact .inr (g.apart i j l lj e)
  unfold Touch
  rintro (⟨-, h⟩ | h | h | h | h | h)
  · rcases gap 1 (by decide) with rfl | d
    · have := f1.resolve_left fun n => n rfl
      omega
    · omega
  · rcases gap 2 (by decide) with rfl | d
    · have := f2.resolve_left fun n => n rfl
      omega
    · omega
  · rcases gap 3 (by decide) with rfl | d
    · have := f3.resolve_left fun n => n.1 rfl
      omega
    · omega
  · rcases gap 5 (by decide) with rfl | d
    · have := f3.resolve_left fun n => n.2.1 rfl
      omega
    · omega
  · rcases gap 6 (by decide) with rfl | d
    · have := f3.resolve_left fun n => n.2.2.1 rfl
      omega
    · omega
  · rcases gap 7 (by decide) with rfl | d
    · have := f3.resolve_left fun n => n.2.2.2 rfl
      omega
    · omega

theorem Ground.head (g : Ground P s) {i : UInt64} (l : i.toNat < 9) {o : UInt64} (h : o.toNat ≤ 1000) : (P i + o).toNat = (P i).toNat + o.toNat :=
  plus (by have := (g.acc i l).2; omega)
theorem Ground.data (g : Ground P s) {i : UInt64} (l : i.toNat < 9) {o : UInt64} (h : o.toNat ≤ 1000) :
    (P i + 88 + o).toNat = (P i).toNat + (88 + o.toNat) := by
  have := (g.acc i l).2
  have e := g.head l (o := 88) (by decide)
  have n : (88 : UInt64).toNat = 88 := rfl
  rw [plus (by omega), e]; omega

theorem Moved.byte_ (m : Moved P pot s t) (g : Ground P s) {i : UInt64} (l : i.toNat < 9) {a : UInt64} {o n : Nat} (lo : (P i).toNat + o ≤ a.toNat)
    (hi : a.toNat < (P i).toNat + o + n) (small : o + n ≤ 1000) (f : Free i o n) : t.mem a = s.mem a := by
  have := (g.acc i l).1
  exact m.mem a (by omega) (untouched g l lo hi small f)

theorem Moved.key_ (m : Moved P pot s t) (g : Ground P s) {i : UInt64} (l : i.toNat < 9) {a : UInt64} {o : Nat} (e : a.toNat = (P i).toNat + o)
    (h : o + 32 ≤ 1000 ∧ Free i o 32) : readPubkey t a = readPubkey s a := by
  have := (g.acc i l).2
  exact key_same (by omega) fun x l1 l2 => m.byte_ g l (o := o) (n := 32) (by omega) (by omega) h.1 h.2
theorem Moved.word_ (m : Moved P pot s t) (g : Ground P s) {i : UInt64} (l : i.toNat < 9) {a : UInt64} {o : Nat} (e : a.toNat = (P i).toNat + o)
    (h : o + 8 ≤ 1000 ∧ Free i o 8) : t.readU64 a = s.readU64 a := by
  have := (g.acc i l).2
  exact read64_same (by omega) fun x l1 l2 => m.byte_ g l (o := o) (n := 8) (by omega) (by omega) h.1 h.2

theorem Moved.hkey (m : Moved P pot s t) (g : Ground P s) (i o : UInt64) (l : i.toNat < 9) (h : o.toNat + 32 ≤ 1000 ∧ Free i o.toNat 32) :
    readPubkey t (P i + o) = readPubkey s (P i + o) := m.key_ g l (g.head l (by omega)) h
theorem Moved.dkey (m : Moved P pot s t) (g : Ground P s) (i o : UInt64) (l : i.toNat < 9) (h : 88 + o.toNat + 32 ≤ 1000 ∧ Free i (88 + o.toNat) 32) :
    readPubkey t (P i + 88 + o) = readPubkey s (P i + 88 + o) := m.key_ g l (g.data l (by omega)) h
theorem Moved.hword (m : Moved P pot s t) (g : Ground P s) (i o : UInt64) (l : i.toNat < 9) (h : o.toNat + 8 ≤ 1000 ∧ Free i o.toNat 8) :
    t.readU64 (P i + o) = s.readU64 (P i + o) := m.word_ g l (g.head l (by omega)) h
theorem Moved.dword (m : Moved P pot s t) (g : Ground P s) (i o : UInt64) (l : i.toNat < 9) (h : 88 + o.toNat + 8 ≤ 1000 ∧ Free i (88 + o.toNat) 8) :
    t.readU64 (P i + 88 + o) = s.readU64 (P i + 88 + o) := m.word_ g l (g.data l (by omega)) h
theorem Moved.dbyte (m : Moved P pot s t) (g : Ground P s) (i o : UInt64) (l : i.toNat < 9) (h : 88 + o.toNat + 1 ≤ 1000 ∧ Free i (88 + o.toNat) 1) :
    t.readU8 (P i + 88 + o) = s.readU8 (P i + 88 + o) := by
  have e := g.data l (o := o) (by omega)
  exact m.byte_ g l (o := 88 + o.toNat) (n := 1) (by omega) (by omega) h.1 h.2
theorem Moved.dhalf (m : Moved P pot s t) (g : Ground P s) (i o : UInt64) (l : i.toNat < 9) (h : 88 + o.toNat + 4 ≤ 1000 ∧ Free i (88 + o.toNat) 4) :
    t.readU32 (P i + 88 + o) = s.readU32 (P i + 88 + o) := by
  have e := g.data l (o := o) (by omega)
  have := (g.acc i l).2
  have n4 : (4 : UInt64).toNat = 4 := rfl
  exact readU32_eq_of_memEqRange (s1 := t) (s2 := s) (by omega) fun x hx =>
    m.byte_ g l (o := 88 + o.toNat) (n := 4) (by have := hx.1; omega) (by have := hx.2; omega) h.1 h.2
theorem Moved.start (m : Moved P pot s t) (g : Ground P s) (i : UInt64) (l : i.toNat < 9) (h : Free i 88 32) :
    readPubkey t (P i + 88) = readPubkey s (P i + 88) := m.key_ g l (g.head l (by decide)) ⟨by decide, h⟩

/-! ### What the calls need of the accounts -/

/-- **The accounts of a sale are what they stand for:** the two mints, the seller's shares under the seller's name, both escrows under
    the curve's, and an account for the payment. -/
structure Tokens (P : UInt64 → UInt64) (s : SvmState) : Prop where
  token : readPubkey s (P 8 + 8) = tokenProgram
  quote : IsMint s (P 4)
  mint : IsMint s (P 2)
  shares : Usable s (P 3) (readPubkey s (P 2 + 8)) (readPubkey s (P 0 + 8))
  plain3 : s.readU32 (P 3 + 88 + 109) = 0
  free3 : ¬ (s.readU32 (P 3 + 88 + 72) = 1 ∧ readPubkey s (P 3 + 88 + 76) = readPubkey s (P 0 + 8))
  escrow : Usable s (P 5) (readPubkey s (P 4 + 8)) (readPubkey s (P 1 + 8))
  plain5 : s.readU32 (P 5 + 88 + 109) = 0
  free5 : s.readU32 (P 5 + 88 + 72) = 0
  dest : ∃ owner, Usable s (P 6) (readPubkey s (P 4 + 8)) owner
  plain6 : s.readU32 (P 6 + 88 + 109) = 0
  fees : Usable s (P 7) (readPubkey s (P 4 + 8)) (readPubkey s (P 1 + 8))
  plain7 : s.readU32 (P 7 + 88 + 109) = 0
  free7 : s.readU32 (P 7 + 88 + 72) = 0
  small0 : s.readU64 (P 0 + 80) ≤ MAX_ACCOUNT_DATA_LEN

/-- And the curve lies at its own address, and no two of the nine have one key. -/
structure Sound (P : UInt64 → UInt64) (s : SvmState) : Prop extends Tokens P s where
  small1 : s.readU64 (P 1 + 80) ≤ MAX_ACCOUNT_DATA_LEN
  own : OwnCurve s (P 1)
  names : ∀ i j : UInt64, i.toNat < 9 → j.toNat < 9 → i ≠ j → readPubkey s (P i + 8) ≠ readPubkey s (P j + 8)

theorem name_free {i : UInt64} : Free i 8 32 := ⟨.inr (.inl (by decide)), .inr (.inl (by decide)), .inr (.inl (by decide))⟩
theorem Moved.name (m : Moved P pot s t) (g : Ground P s) (i : UInt64) (l : i.toNat < 9) : readPubkey t (P i + 8) = readPubkey s (P i + 8) :=
  m.hkey g i 8 l ⟨by decide, name_free⟩

theorem usable_moved {i : UInt64} {mint owner : Pubkey} (l : i.toNat < 9) (h : Usable s (P i) mint owner) (m : Moved P pot s t) (g : Ground P s)
    (f : Free i 40 32 ∧ Free i 80 8 ∧ Free i 88 32 ∧ Free i 120 32 ∧ Free i 196 1) : Usable t (P i) mint owner := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨(m.hkey g i 40 l ⟨by decide, f.1⟩).trans h1, (m.hword g i 80 l ⟨by decide, f.2.1⟩).trans h2, (m.start g i l f.2.2.1).trans h3,
    (m.dkey g i 32 l ⟨by decide, f.2.2.2.1⟩).trans h4, (m.dbyte g i 108 l ⟨by decide, f.2.2.2.2⟩).trans h5⟩

theorem mint_moved {i : UInt64} (l : i.toNat < 9) (h : IsMint s (P i)) (m : Moved P pot s t) (g : Ground P s)
    (f : Free i 40 32 ∧ Free i 80 8 ∧ Free i 133 1 ∧ Free i 132 1) : IsMint t (P i) :=
  ⟨(m.hkey g i 40 l ⟨by decide, f.1⟩).trans h.program, (m.hword g i 80 l ⟨by decide, f.2.1⟩).trans h.size,
    (m.dbyte g i 45 l ⟨by decide, f.2.2.1⟩).trans h.live, (m.dbyte g i 44 l ⟨by decide, f.2.2.2⟩).trans h.six⟩

theorem own_moved (own : OwnCurve s (P 1)) (m : Moved P pot s t) (g : Ground P s) : OwnCurve t (P 1) := by
  have l : (1 : UInt64).toNat < 9 := by decide
  have e := g.data l (o := Crv.epoch) (by decide)
  have big := (g.acc 1 l).2
  have n12 : Crv.epoch.toNat = 12 := rfl
  have bytes : t.readBytes (P 1 + 88 + Crv.epoch) 2 = s.readBytes (P 1 + 88 + Crv.epoch) 2 :=
    SvmState.readBytes_eq_of_mem_eq _ _ _ _ (by omega) fun x l1 l2 => m.byte_ g l (o := 100) (n := 2) (by omega) (by omega) (by decide) (by decide)
  unfold OwnCurve CurvePlace.offerAt at *
  rw [m.dkey g 1 Crv.offer l (by decide), bytes, m.dbyte g 1 Crv.bump l (by decide), m.name g 1 l, m.env.caller]
  exact own

theorem Sound.moved (k : Sound P s) (m : Moved P pot s t) (g : Ground P s) : Sound P t where
  token := (m.name g 8 (by decide)).trans k.token
  quote := mint_moved (by decide) k.quote m g (by decide)
  mint := mint_moved (by decide) k.mint m g (by decide)
  shares := by
    rw [m.name g 2 (by decide), m.name g 0 (by decide)]
    exact usable_moved (by decide) k.shares m g (by decide)
  plain3 := (m.dhalf g 3 109 (by decide) (by decide)).trans k.plain3
  free3 := by
    rw [m.dhalf g 3 72 (by decide) (by decide), m.dkey g 3 76 (by decide) (by decide), m.name g 0 (by decide)]
    exact k.free3
  escrow := by
    rw [m.name g 4 (by decide), m.name g 1 (by decide)]
    exact usable_moved (by decide) k.escrow m g (by decide)
  plain5 := (m.dhalf g 5 109 (by decide) (by decide)).trans k.plain5
  free5 := (m.dhalf g 5 72 (by decide) (by decide)).trans k.free5
  dest := by
    rw [m.name g 4 (by decide)]
    exact k.dest.imp fun _ d => usable_moved (by decide) d m g (by decide)
  plain6 := (m.dhalf g 6 109 (by decide) (by decide)).trans k.plain6
  fees := by
    rw [m.name g 4 (by decide), m.name g 1 (by decide)]
    exact usable_moved (by decide) k.fees m g (by decide)
  plain7 := (m.dhalf g 7 109 (by decide) (by decide)).trans k.plain7
  free7 := (m.dhalf g 7 72 (by decide) (by decide)).trans k.free7
  small0 := by rw [m.hword g 0 80 (by decide) (by decide)]; exact k.small0
  small1 := by rw [m.hword g 1 80 (by decide) (by decide)]; exact k.small1
  own := own_moved k.own m g
  names := fun i j li lj n => by rw [m.name g i li, m.name g j lj]; exact k.names i j li lj n

/-- The accounts may be passed on: every one of them is the caller's, those that are written may be written and hold no program, and
    the seller has signed. -/
structure Passes (P : UInt64 → UInt64) (s : SvmState) : Prop where
  callers : ∀ i : UInt64, i.toNat < 9 → CallerAccount s (P i)
  reads : ∀ i : UInt64, i = 0 ∨ i = 1 ∨ i = 4 → AgaveAuto.CallerSlotConsistent s (P i) false
  writes : ∀ i : UInt64, i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 6 ∨ i = 7 →
    AgaveAuto.CallerSlotConsistent s (P i) true ∧ SplTokenSpecs.accCallerWritable s (P i) = true
  signed : SplTokenSpecs.accCallerSigner s (P 0) = true
  linked : s.linkedCalleeProgs = []
  baseline : s.cpiBaselineMem = none
  allocated : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC
  prog : s.callerProgramId.length = 32

/-! ### One payment of the curve -/

/-- The stack in use is as it was. -/
def Stack (s t : SvmState) : Prop := ∀ y : UInt64, s.stackSp.toNat ≤ y.toNat → y.toNat < ACC_MEM_LO.toNat → t.mem y = s.mem y

/-- `amount` has gone from account `i` to account `j`; the other balances and the supply are the same. -/
structure Paid (P : UInt64 → UInt64) (i j amount : UInt64) (s t : SvmState) : Prop where
  moved : Moved P False s t
  stack : Stack s t
  room : s.stackSp.toNat ≤ t.stackSp.toNat + 528
  source : held t (P i) + amount.toNat = held s (P i)
  dest : held t (P j) = held s (P j) + amount.toNat
  other : ∀ q : UInt64, q = 5 ∨ q = 6 ∨ q = 7 → q ≠ i → q ≠ j → held t (P q) = held s (P q)
  supply : t.readU64 (P 2 + 88 + 36) = s.readU64 (P 2 + 88 + 36)

theorem pays {i j args amount : UInt64} (g : Ground P s) (k : Sound P s) (pass : Passes P s) (answers : TokenAnswers s.cpiHandler)
    (route : (i = 5 ∧ (j = 6 ∨ j = 7)) ∨ (i = 7 ∧ j = 6)) (hm : s.readU64 args = P 4) (hn : s.readU64 (args + 8) = amount)
    (enough : amount.toNat ≤ held s (P i)) (fits : held s (P j) + amount.toNat < 2 ^ 64) (room : 528 < s.stackSp.toNat)
    (arg : s.stackSp.toNat ≤ args.toNat ∧ args.toNat + 16 ≤ ACC_MEM_LO.toNat) :
    ∃ t, transferByCurve (P 8) (P i) (P j) (P 1) args s = .ok () t ∧ Paid P i j amount s t := by
  have side : i.toNat < 9 ∧ j.toNat < 9 ∧ i ≠ j ∧ i ≠ 4 ∧ i ≠ 1 ∧ i ≠ 2 ∧ j ≠ 4 ∧ j ≠ 1 ∧ j ≠ 2 := by
    rcases route with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨li, lj, nij, ni4, ni1, ni2, nj4, nj1, nj2⟩ := side
  have can : Can s ⟨P 8, P i, P 4, P j, P 1, amount⟩ := by
    rcases route with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨k.token, k.escrow, k.plain5, k.free5, k.quote, k.dest, k.plain6, enough, fits⟩
    · exact ⟨k.token, k.escrow, k.plain5, k.free5, k.quote, ⟨_, k.fees⟩, k.plain7, enough, fits⟩
    · exact ⟨k.token, k.fees, k.plain7, k.free7, k.quote, k.dest, k.plain6, enough, fits⟩
  have d1 := g.apart i j li lj nij
  have d2 := g.apart i 4 li (by decide) ni4; have d3 := g.apart i 1 li (by decide) ni1
  have d4 := g.apart j 4 lj (by decide) nj4; have d5 := g.apart j 1 lj (by decide) nj1
  have d6 := g.apart 4 1 (by decide) (by decide) (by decide)
  have four : Four s ⟨P 8, P i, P 4, P j, P 1, amount⟩ := by
    refine ⟨g.acc 8 (by decide), ?_, ?_, ?_, k.small1⟩
    · simp only [views, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨g.acc i li, g.acc 4 (by decide), g.acc j lj, g.acc 1 (by decide)⟩
    · simp only [views, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) n <;> first | exact absurd rfl n | omega
    · simp only [views, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
        List.nodup_nil, and_true]
      exact ⟨⟨k.names i 4 li (by decide) ni4, k.names i j li lj nij, k.names i 1 li (by decide) ni1⟩,
        ⟨k.names 4 j (by decide) lj nj4.symm, k.names 4 1 (by decide) (by decide) (by decide)⟩, k.names j 1 lj (by decide) nj1⟩
  have wi := pass.writes i (by rcases route with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide)
  have wj := pass.writes j (by rcases route with ⟨-, rfl | rfl⟩ | ⟨-, rfl⟩ <;> decide)
  have reach : Reach s ⟨P 8, P i, P 4, P j, P 1, amount⟩ := by
    refine ⟨?_, ?_, ⟨wi.2, wj.2⟩, pass.linked, pass.baseline, pass.allocated, pass.prog⟩
    · simp only [views, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pass.callers i li, pass.callers 4 (by decide), pass.callers j lj, pass.callers 1 (by decide)⟩
    · simp only [entries, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨wi.1, pass.reads 4 (by decide), wj.1, pass.reads 1 (by decide)⟩
  obtain ⟨t, run, far, shift⟩ := curve_pays hm hn can four reach k.own answers room g.top arg
  obtain ⟨low, deep⟩ := sunk (Nat.le_of_lt room) run
  have n64 : (64 : UInt64).toNat = 64 := rfl
  have n36 : (36 : UInt64).toNat = 36 := rfl
  have lo_ : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi_ : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have top := g.top
  have beyond {y : Nat} (f : ¬ Touch P False y) : (y < (P i).toNat + 152 ∨ (P i).toNat + 160 ≤ y) ∧ (y < (P j).toNat + 152 ∨ (P j).toNat + 160 ≤ y) := by
    unfold Touch at f
    simp only [false_and, false_or, not_or] at f
    obtain ⟨-, -, f5, f6, f7⟩ := f
    rcases route with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have c1 := shift.source
  have c2 := shift.dest
  dsimp only at c1 c2
  refine ⟨t, run, ⟨left run, low, fun y l f => far y (by omega) (beyond f)⟩, fun y l h => far y l ?_, deep, ?_, ?_, fun q hq n1 n2 => ?_, ?_⟩
  · have a1 := (g.acc i li).1; have a2 := (g.acc j lj).1
    unfold Beyond; dsimp only; omega
  · unfold held at *
    rw [c1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr enough)]; omega
  · unfold held at *
    rw [c2, plus fits]
  · have lq : q.toNat < 9 := by rcases hq with rfl | rfl | rfl <;> decide
    have e1 := g.apart q i lq li n1; have e2 := g.apart q j lq lj n2
    have p := g.data lq (o := 64) (by decide)
    have aq := g.acc q lq
    have b1 := aq.1; have b2 := aq.2
    exact congrArg UInt64.toNat (read64_same (by omega) fun x l1 l2 => far x (by omega) (by unfold Beyond; dsimp only; omega))
  · have e1 := g.apart 2 i (by decide) li ni2.symm; have e2 := g.apart 2 j (by decide) lj nj2.symm
    have p := g.data (i := 2) (by decide) (o := 36) (by decide)
    have aq := g.acc 2 (by decide)
    have b1 := aq.1; have b2 := aq.2
    exact read64_same (by omega) fun x l1 l2 => far x (by omega) (by unfold Beyond; dsimp only; omega)

/-! ### The burn -/

/-- The shares have left the supply; the three balances of the quote token are the same. -/
structure Burned (P : UInt64 → UInt64) (n : UInt64) (s t : SvmState) : Prop where
  moved : Moved P False s t
  stack : Stack s t
  room : s.stackSp.toNat ≤ t.stackSp.toNat + 272
  supply : t.readU64 (P 2 + 88 + 36) = s.readU64 (P 2 + 88 + 36) - n
  other : ∀ q : UInt64, q = 5 ∨ q = 6 ∨ q = 7 → held t (P q) = held s (P q)

theorem burns_ {n : UInt64} (g : Ground P s) (k : Sound P s) (pass : Passes P s) (answers : BurnAnswers s.cpiHandler)
    (enough : n.toNat ≤ held s (P 3)) (issued : n.toNat ≤ (s.readU64 (P 2 + 88 + 36)).toNat) (room : 272 < s.stackSp.toNat) :
    ∃ t, tokenBurn (P 8) (P 3) (P 2) (P 0) n s = .ok () t ∧ Burned P n s t := by
  have can : CanBurn s ⟨P 8, P 3, P 2, P 0, n⟩ := ⟨k.token, k.shares, k.plain3, k.free3, k.mint, enough, issued⟩
  have d1 := g.apart 3 2 (by decide) (by decide) (by decide)
  have d2 := g.apart 3 0 (by decide) (by decide) (by decide)
  have d3 := g.apart 2 0 (by decide) (by decide) (by decide)
  have three : Three s ⟨P 8, P 3, P 2, P 0, n⟩ := by
    refine ⟨g.acc 8 (by decide), ?_, ?_, ?_, k.small0⟩
    · simp only [burnt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨g.acc 3 (by decide), g.acc 2 (by decide), g.acc 0 (by decide)⟩
    · simp only [burnt, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) n <;> first | exact absurd rfl n | omega
    · simp only [burnt, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
        List.nodup_nil, and_true]
      exact ⟨⟨k.names 3 2 (by decide) (by decide) (by decide), k.names 3 0 (by decide) (by decide) (by decide)⟩,
        k.names 2 0 (by decide) (by decide) (by decide)⟩
  have w3 := pass.writes 3 (by decide)
  have w2 := pass.writes 2 (by decide)
  have reach : ReachBurn s ⟨P 8, P 3, P 2, P 0, n⟩ := by
    refine ⟨?_, ?_, ⟨w3.2, w2.2⟩, pass.signed, pass.linked, pass.baseline, pass.allocated⟩
    · simp only [burnt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pass.callers 3 (by decide), pass.callers 2 (by decide), pass.callers 0 (by decide)⟩
    · simp only [rows, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨w3.1, w2.1, pass.reads 0 (by decide)⟩
  obtain ⟨t, run, far, gone⟩ := burn_goes can three reach answers room g.top
  obtain ⟨low, deep⟩ := sunk (Nat.le_of_lt room) run
  have lo_ : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi_ : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have n64 : (64 : UInt64).toNat = 64 := rfl
  have top := g.top
  refine ⟨t, run, ⟨left run, low, fun y l f => far y (by omega) ?_⟩, fun y l h => far y l ?_, deep, gone.supply, fun q hq => ?_⟩
  · unfold Touch at f
    simp only [false_and, false_or, not_or] at f
    obtain ⟨f2, f3, -⟩ := f
    unfold CurveBurns.Aside; dsimp only; omega
  · have a1 := (g.acc 3 (by decide)).1; have a2 := (g.acc 2 (by decide)).1
    unfold CurveBurns.Aside; dsimp only; omega
  · have sq : q.toNat < 9 ∧ q ≠ 3 ∧ q ≠ 2 := by rcases hq with rfl | rfl | rfl <;> decide
    have e1 := g.apart q 3 sq.1 (by decide) sq.2.1; have e2 := g.apart q 2 sq.1 (by decide) sq.2.2
    have p := g.data sq.1 (o := 64) (by decide)
    have aq := g.acc q sq.1
    have b1 := aq.1; have b2 := aq.2
    exact congrArg UInt64.toNat (read64_same (by omega) fun x l1 l2 => far x (by omega) (by unfold CurveBurns.Aside; dsimp only; omega))

/-! ### Burn, payment and fee -/

/-- The list of the accounts lies in the stack in use. -/
structure Listed (P : UInt64 → UInt64) (arr : UInt64) (s : SvmState) : Prop where
  low : s.stackSp.toNat ≤ arr.toNat
  high : arr.toNat + 72 ≤ ACC_MEM_LO.toNat
  at_ : ∀ i : UInt64, i.toNat < 9 → s.readU64 (arr + 8 * i) = P i

theorem Listed.keep {arr : UInt64} (h : Listed P arr s) (low : t.stackSp.toNat ≤ s.stackSp.toNat) (k : Stack s t) : Listed P arr t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := h.low; have h2 := h.high
  refine ⟨Nat.le_trans low h1, h2, fun i l => (read64_same ?_ fun x l1 l2 => k x ?_ ?_).trans (h.at_ i l)⟩ <;>
  · have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have e2 : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by rw [plus (by omega), e1]
    omega

theorem Listed.get {arr : UInt64} (h : Listed P arr s) {i : UInt64} (l : i.toNat < 9) : Curve.acc arr i s = .ok (P i) s := load64_ok.mpr ⟨(h.at_ i l).symm, rfl⟩

/-- What a call of the sale finds at any moment after `s`. -/
structure Ready (P : UInt64 → UInt64) (s : SvmState) : Prop where
  ground : Ground P s
  sound : Sound P s
  pass : ∀ z, Moved P True s z → Passes P z
  token : TokenAnswers s.cpiHandler
  burn : BurnAnswers s.cpiHandler

theorem Ready.next (r : Ready P s) (m : Moved P pot s t) : Ready P t :=
  ⟨r.ground.down m, r.sound.moved m r.ground, fun z h => r.pass z (m.more.trans h), by rw [m.env.handler]; exact r.token, by rw [m.env.handler]; exact r.burn⟩

/-- A write into the stack touches no account. -/
theorem put_goes {a v : UInt64} (hi : a.toNat + 8 ≤ ACC_MEM_LO.toNat) :
    (∀ y : UInt64, y.toNat < a.toNat ∨ a.toNat + 8 ≤ y.toNat → (s.writeU64 a v).mem y = s.mem y) ∧ (s.writeU64 a v).readU64 a = v ∧
      Moved P False s (s.writeU64 a v) := by
  have n : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have w := (wrote64 s (p := a) (v := v) (by omega)).mem
  exact ⟨w, SvmState.readU64_writeU64_same _ _ _, env_local rfl, Nat.le_refl _, fun y l _ => w y (.inr (by omega))⟩

/-- The arguments of a payment lie in two fresh words of the stack. -/
structure Args (P : UInt64 → UInt64) (args arr : UInt64) (s : SvmState) : Prop where
  low : s.stackSp.toNat ≤ args.toNat
  below : args.toNat + 16 ≤ arr.toNat
  mint : s.readU64 args = P 4

theorem Args.keep {args arr : UInt64} (h : Args P args arr s) (l : Listed P arr s) (low : t.stackSp.toNat ≤ s.stackSp.toNat) (k : Stack s t) :
    Args P args arr t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := h.low; have h2 := h.below; have h3 := l.high
  exact ⟨Nat.le_trans low h1, h2, (read64_same (by omega) fun x l1 l2 => k x (by omega) (by omega)).trans h.mint⟩

/-- **A payment with its amount written first.** Of the stack in use only the word of the amount changes. -/
theorem step_goes {i j args arr amount : UInt64} (r : Ready P s) (route : (i = 5 ∧ (j = 6 ∨ j = 7)) ∨ (i = 7 ∧ j = 6)) (l : Listed P arr s)
    (q : Args P args arr s) (enough : amount.toNat ≤ held s (P i)) (fits : held s (P j) + amount.toNat < 2 ^ 64) (room : 528 < s.stackSp.toNat) :
    ∃ t, transferByCurve (P 8) (P i) (P j) (P 1) args (s.writeU64 (args + 8) amount) = .ok () t ∧ Moved P False s t ∧
      s.stackSp.toNat ≤ t.stackSp.toNat + 528 ∧
      (∀ y : UInt64, s.stackSp.toNat ≤ y.toNat → y.toNat < ACC_MEM_LO.toNat → y.toNat < args.toNat + 8 ∨ args.toNat + 16 ≤ y.toNat →
        t.mem y = s.mem y) ∧
      held t (P i) + amount.toNat = held s (P i) ∧ held t (P j) = held s (P j) + amount.toNat ∧
      (∀ q : UInt64, q = 5 ∨ q = 6 ∨ q = 7 → q ≠ i → q ≠ j → held t (P q) = held s (P q)) ∧
      t.readU64 (P 2 + 88 + 36) = s.readU64 (P 2 + 88 + 36) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have q1 := q.low; have q2 := q.below; have l1 := l.high
  have e8 : (args + 8).toNat = args.toNat + 8 := plus (n := 8) (by simp; omega)
  obtain ⟨w, same, mv⟩ := put_goes (P := P) (s := s) (a := args + 8) (v := amount) (by omega)
  generalize hv : s.writeU64 (args + 8) amount = v at w same mv ⊢
  have spv : v.stackSp = s.stackSp := by rw [← hv]; rfl
  have rv := r.next mv
  have ac (k : UInt64) (lk : k.toNat < 9) (o : UInt64) (ho : o.toNat ≤ 900) : v.readU64 (P k + 88 + o) = s.readU64 (P k + 88 + o) := by
    have a := r.ground.acc k lk
    have a1 := a.1; have a2 := a.2
    have e := r.ground.data lk (o := o) (by omega)
    exact read64_same (by omega) fun x h1 h2 => w x (.inr (by omega))
  have hb (k : UInt64) (lk : k.toNat < 9) : held v (P k) = held s (P k) := congrArg UInt64.toNat (ac k lk 64 (by decide))
  have side : i.toNat < 9 ∧ j.toNat < 9 := by rcases route with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hm : v.readU64 args = P 4 := (read64_same (by omega) fun x h1 h2 => w x (.inl (by omega))).trans q.mint
  obtain ⟨t, run, p⟩ := pays rv.ground rv.sound (rv.pass v (.refl P True v)) rv.token route hm same (by rw [hb i side.1]; exact enough)
    (by rw [hb j side.2]; exact fits) (by rw [spv]; exact room) ⟨by rw [spv]; exact q1, by omega⟩
  refine ⟨t, run, mv.trans p.moved, by have := p.room; rw [spv] at this; exact this, fun y h1 h2 h3 => ?_, by rw [p.source, hb i side.1],
    by rw [p.dest, hb j side.2], fun k hk n1 n2 => ?_, p.supply.trans (ac 2 (by decide) 36 (by decide))⟩
  · exact (p.stack y (by rw [spv]; exact h1) h2).trans (w y (by omega))
  · rw [p.other k hk n1 n2]
    exact hb k (by rcases hk with rfl | rfl | rfl <;> decide)

/-- What a payment step leaves: `amount` has gone from account `i` to account `j`, and of the stack in use only the word behind `args`
    may differ. -/
structure Went (P : UInt64 → UInt64) (args i j amount : UInt64) (s t : SvmState) : Prop where
  moved : Moved P False s t
  room : s.stackSp.toNat ≤ t.stackSp.toNat + 528
  stack : ∀ y : UInt64, s.stackSp.toNat ≤ y.toNat → y.toNat < ACC_MEM_LO.toNat → y.toNat < args.toNat + 8 ∨ args.toNat + 16 ≤ y.toNat →
    t.mem y = s.mem y
  source : held t (P i) + amount.toNat = held s (P i)
  dest : held t (P j) = held s (P j) + amount.toNat
  other : ∀ q : UInt64, q = 5 ∨ q = 6 ∨ q = 7 → q ≠ i → q ≠ j → held t (P q) = held s (P q)
  supply : t.readU64 (P 2 + 88 + 36) = s.readU64 (P 2 + 88 + 36)

theorem Went.none (P : UInt64 → UInt64) (args i j : UInt64) (s : SvmState) : Went P args i j 0 s s :=
  ⟨.refl P False s, by omega, fun _ _ _ _ => rfl, rfl, rfl, fun _ _ _ _ => rfl, rfl⟩

theorem went {i j args arr amount : UInt64} (r : Ready P s) (route : (i = 5 ∧ (j = 6 ∨ j = 7)) ∨ (i = 7 ∧ j = 6)) (l : Listed P arr s)
    (q : Args P args arr s) (enough : amount.toNat ≤ held s (P i)) (fits : held s (P j) + amount.toNat < 2 ^ 64) (room : 528 < s.stackSp.toNat) :
    ∃ t, transferByCurve (P 8) (P i) (P j) (P 1) args (s.writeU64 (args + 8) amount) = .ok () t ∧ Went P args i j amount s t := by
  obtain ⟨t, run, h1, h2, h3, h4, h5, h6, h7⟩ := step_goes r route l q enough fits room
  exact ⟨t, run, h1, h2, h3, h4, h5, h6, h7⟩

theorem Listed.past {args arr : UInt64} (h : Listed P arr s) (q : Args P args arr s) (low : t.stackSp.toNat ≤ s.stackSp.toNat)
    (k : ∀ y : UInt64, s.stackSp.toNat ≤ y.toNat → y.toNat < ACC_MEM_LO.toNat → y.toNat < args.toNat + 8 ∨ args.toNat + 16 ≤ y.toNat →
      t.mem y = s.mem y) : Listed P arr t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := h.low; have h2 := h.high; have q2 := q.below
  refine ⟨Nat.le_trans low h1, h2, fun i l => (read64_same ?_ fun x l1 l2 => k x ?_ ?_ ?_).trans (h.at_ i l)⟩ <;>
  · have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have e2 : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by rw [plus (by omega), e1]
    omega

theorem Went.args {args arr i j amount : UInt64} (w : Went P args i j amount s t) (l : Listed P arr s) (q : Args P args arr s) : Args P args arr t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := q.low; have h2 := q.below; have h3 := l.high
  exact ⟨Nat.le_trans w.moved.low h1, h2, (read64_same (by omega) fun x l1 l2 => w.stack x (by omega) (by omega) (by omega)).trans q.mint⟩

/-- Two fresh words of the stack. -/
theorem room_goes (s : SvmState) (room : 16 ≤ s.stackSp.toNat) :
    ∃ args t, stackAlloc 16 s = .ok args t ∧ args.toNat + 16 = s.stackSp.toNat ∧ t.stackSp = args ∧ (∀ y, t.mem y = s.mem y) ∧ Moved P False s t := by
  obtain ⟨args, t, al⟩ : ∃ a z, stackAlloc 16 s = .ok a z := ⟨_, _, rfl⟩
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have same : t.mem = s.mem := by
    change SvmStep.ok _ _ = _ at al
    cases al; rfl
  have n : (16 : UInt64).toNat = 16 := rfl
  exact ⟨args, t, al, e, sp, fun y => by rw [same], left al, by rw [sp]; omega, fun y _ _ => by rw [same]⟩

/-- The word behind a list of arguments is written. -/
theorem mint_goes {args arr : UInt64} (l : Listed P arr s) (low : s.stackSp.toNat ≤ args.toNat) (below : args.toNat + 16 ≤ arr.toNat) :
    Args P args arr (s.writeU64 args (P 4)) ∧ Listed P arr (s.writeU64 args (P 4)) ∧ Moved P False s (s.writeU64 args (P 4)) ∧
      (s.writeU64 args (P 4)).stackSp = s.stackSp ∧
      (∀ y : UInt64, y.toNat < args.toNat ∨ args.toNat + 8 ≤ y.toNat → (s.writeU64 args (P 4)).mem y = s.mem y) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := l.low; have h2 := l.high
  obtain ⟨w, same, mv⟩ := put_goes (P := P) (s := s) (a := args) (v := P 4) (by omega)
  refine ⟨⟨low, below, same⟩, ⟨h1, h2, fun i li => (read64_same ?_ fun x l1 l2 => w x ?_).trans (l.at_ i li)⟩, mv, rfl, w⟩ <;>
  · have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have e2 : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by rw [plus (by omega), e1]
    omega

theorem Listed.beside {args arr : UInt64} (h : Listed P arr s) (q : Args P args arr s) (v : UInt64) {k : UInt64} (lk : k.toNat < 9) :
    Curve.acc arr k (s.writeU64 (args + 8) v) = .ok (P k) (s.writeU64 (args + 8) v) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := q.below; have h2 := h.high
  have e8 : (args + 8).toNat = args.toNat + 8 := plus (n := 8) (by simp; omega)
  exact (h.past q (t := s.writeU64 (args + 8) v) (Nat.le_refl _) fun z _ _ h3 =>
    (put_goes (P := P) (s := s) (a := args + 8) (v := v) (by omega)).1 z (by omega)).get lk

/-- Equal bytes above the stack are equal balances and an equal supply. -/
theorem above (g : Ground P s) (h : ∀ y : UInt64, ACC_MEM_LO.toNat ≤ y.toNat → t.mem y = s.mem y) {k : UInt64} (lk : k.toNat < 9) (o : UInt64)
    (ho : o.toNat ≤ 900) : t.readU64 (P k + 88 + o) = s.readU64 (P k + 88 + o) := by
  have a := g.acc k lk
  have a1 := a.1; have a2 := a.2
  have e := g.data lk (o := o) (by omega)
  exact read64_same (by omega) fun x h1 h2 => h x (by omega)

/-- What the sale's calls leave: the shares gone from the supply, the net amount in the designated payment account, the fee in the
    fee escrow. -/
structure Settled (P : UInt64 → UInt64) (shares net fee : UInt64) (s t : SvmState) : Prop where
  moved : Moved P False s t
  stack : Stack s t
  room : s.stackSp.toNat ≤ t.stackSp.toNat + 1344
  escrow : held t (P 5) + net.toNat + fee.toNat = held s (P 5)
  dest : held t (P 6) = held s (P 6) + net.toNat
  fees : held t (P 7) = held s (P 7) + fee.toNat
  supply : t.readU64 (P 2 + 88 + 36) = s.readU64 (P 2 + 88 + 36) - shares

theorem transfers_go {arr shares net fee : UInt64} (r : Ready P s) (l : Listed P arr s) (room : 1344 < s.stackSp.toNat)
    (have3 : shares.toNat ≤ held s (P 3)) (have2 : shares.toNat ≤ (s.readU64 (P 2 + 88 + 36)).toNat)
    (have5 : net.toNat + fee.toNat ≤ held s (P 5)) (fits6 : held s (P 6) + net.toNat < 2 ^ 64) (fits7 : held s (P 7) + fee.toNat < 2 ^ 64) :
    ∃ t, sellTransfers arr shares net fee s = .ok () t ∧ Settled P shares net fee s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have l1 := l.low; have l2 := l.high
  obtain ⟨args, s0, al, e, sp0, m0, mv0⟩ := room_goes (P := P) s (by omega)
  have sp0n := congrArg UInt64.toNat sp0
  have r0 := r.next mv0
  have l0 : Listed P arr s0 := l.keep mv0.low fun y _ _ => m0 y
  have w0 {k : UInt64} (lk : k.toNat < 9) (o : UInt64) (ho : o.toNat ≤ 900) := above r.ground (fun y _ => m0 y) lk o ho
  have h0 {k : UInt64} (lk : k.toNat < 9) : held s0 (P k) = held s (P k) := congrArg UInt64.toNat (w0 lk 64 (by decide))
  -- the burn
  obtain ⟨u, run1, b⟩ := burns_ (n := shares) r0.ground r0.sound (r0.pass s0 (.refl P True s0)) r0.burn (by rw [h0 (by decide)]; exact have3)
    (by rw [w0 (by decide) 36 (by decide)]; exact have2) (by omega)
  have bl := b.moved.low; have br := b.room
  have ru := r0.next b.moved
  have lu : Listed P arr u := l0.keep bl b.stack
  -- the mint's place
  obtain ⟨qv, lv, mv, spv, wv⟩ := mint_goes lu (args := args) (by omega) (by omega)
  generalize hv' : u.writeU64 args (P 4) = v at qv lv mv spv wv
  have put : storeU64 args 0 (P 4) u = .ok () v := by rw [← hv']; exact store64_ok.mpr (by rw [UInt64.add_zero])
  have spvn := congrArg UInt64.toNat spv
  have rv := ru.next mv
  have hv {k : UInt64} (lk : k.toNat < 9) (o : UInt64) (ho : o.toNat ≤ 900) := above ru.ground (fun y h => wv y (.inr (by omega))) lk o ho
  have v5 : held v (P 5) = held s (P 5) := (congrArg UInt64.toNat (hv (k := 5) (by decide) 64 (by decide))).trans ((b.other 5 (by decide)).trans (h0 (by decide)))
  have v6 : held v (P 6) = held s (P 6) := (congrArg UInt64.toNat (hv (k := 6) (by decide) 64 (by decide))).trans ((b.other 6 (by decide)).trans (h0 (by decide)))
  have v7 : held v (P 7) = held s (P 7) := (congrArg UInt64.toNat (hv (k := 7) (by decide) 64 (by decide))).trans ((b.other 7 (by decide)).trans (h0 (by decide)))
  have v2 : v.readU64 (P 2 + 88 + 36) = s.readU64 (P 2 + 88 + 36) - shares :=
    (hv (k := 2) (by decide) 36 (by decide)).trans (b.supply.trans (by rw [w0 (by decide) 36 (by decide)]))
  have total : Moved P False s v := ((mv0.trans b.moved).trans mv)
  have stack : Stack s v := fun y h1 h2 => (wv y (.inr (by omega))).trans ((b.stack y (by omega) h2).trans (m0 y))
  -- the fee, after the payment
  have tail (y : SvmState) (w : Went P args 5 6 net v y) :
      ∃ t, (if fee > 0 then (do storeU64 args 8 fee; transferByCurve (P 8) (P 5) (← Curve.acc arr 7) (P 1) args) else pure ()) y = .ok () t ∧
        Settled P shares net fee s t := by
    have wl := w.moved.low; have wr := w.room
    have ry := rv.next w.moved
    have ly := lv.past qv wl w.stack
    have qy := w.args lv qv
    have y5 := w.source; have y6 := w.dest; have y7 := w.other 7 (by decide) (by decide) (by decide)
    have last (t : SvmState) (x : Went P args 5 7 fee y t) : Settled P shares net fee s t := by
      have xl := x.moved.low; have xr := x.room
      have t5 := x.source; have t7 := x.dest; have t6 := x.other 6 (by decide) (by decide) (by decide)
      exact ⟨(total.trans w.moved).trans x.moved,
        fun z h1 h2 => (x.stack z (by omega) h2 (.inr (by omega))).trans ((w.stack z (by omega) h2 (.inr (by omega))).trans (stack z h1 h2)),
        by omega, by omega, by omega, by omega, x.supply.trans (w.supply.trans v2)⟩
    by_cases z : fee > 0
    · obtain ⟨t, run, x⟩ := went (amount := fee) (i := 5) (j := 7) ry (.inl ⟨rfl, .inr rfl⟩) ly qy (by omega) (by omega) (by omega)
      refine ⟨t, ?_, last t x⟩
      rw [ite_eq_left z]
      exact (after (store_word _ _ _ _)).trans ((after (ly.beside qy fee (k := 7) (by decide))).trans run)
    · obtain rfl : fee = 0 := UInt64.le_zero_iff.mp (UInt64.not_lt.mp z)
      exact ⟨y, by rw [ite_eq_right z]; rfl, last y (.none P args 5 7 y)⟩
  unfold sellTransfers
  have at0 {k : UInt64} (lk : k.toNat < 9) : Curve.acc arr k s0 = .ok (P k) s0 := l0.get lk
  rw [after al, after (at0 (k := 8) (by decide)), after (at0 (k := 5) (by decide)), after (at0 (k := 1) (by decide)), after (at0 (k := 3) (by decide)),
    after (at0 (k := 2) (by decide)), after (at0 (k := 0) (by decide)), after run1, after (lu.get (i := 4) (by decide)), after put]
  by_cases z : net > 0
  · obtain ⟨y, run, w⟩ := went (amount := net) (i := 5) (j := 6) rv (.inl ⟨rfl, .inl rfl⟩) lv qv (by omega) (by omega) (by omega)
    rw [ite_eq_left z, after (store_word _ _ _ _), after (lv.beside qv net (k := 6) (by decide)), after run]
    exact tail y w
  · obtain rfl : net = 0 := UInt64.le_zero_iff.mp (UInt64.not_lt.mp z)
    rw [ite_eq_right z]
    exact tail v (.none P args 5 6 v)

/-- **The money of a sale moves**, and the balances read back are the expected ones. -/
theorem settle_goes {arr shares net fee : UInt64} (r : Ready P s) (l : Listed P arr s) (room : 1344 < s.stackSp.toNat)
    (have3 : shares.toNat ≤ held s (P 3)) (have2 : shares.toNat ≤ (s.readU64 (P 2 + 88 + 36)).toNat)
    (have5 : net.toNat + fee.toNat ≤ held s (P 5)) (fits6 : held s (P 6) + net.toNat < 2 ^ 64) (fits7 : held s (P 7) + fee.toNat < 2 ^ 64) :
    ∃ t, sellSettle arr shares net fee s = .ok () t ∧ Settled P shares net fee s t := by
  obtain ⟨t, run, d⟩ := transfers_go r l room have3 have2 have5 fits6 fits7
  have g {k : UInt64} (lk : k.toNat < 9) : Curve.acc arr k s = .ok (P k) s := l.get lk
  have h5 := d.escrow; have h7 := d.fees
  have small := (s.readU64 (P 5 + 88 + 64)).toNat_lt
  have both : (net + fee).toNat = net.toNat + fee.toNat := plus (by unfold held at have5; omega)
  have e5 : t.readU64 (P 5 + 88 + 64) = s.readU64 (P 5 + 88 + 64) - (net + fee) := by
    apply UInt64.toNat_inj.mp
    unfold held at h5 have5
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega
  have e7 : t.readU64 (P 7 + 88 + 64) = s.readU64 (P 7 + 88 + 64) + fee := by
    apply UInt64.toNat_inj.mp
    unfold held at h7 fits7
    rw [plus fits7]; exact h7
  refine ⟨t, ?_, d⟩
  unfold sellSettle
  rw [after (g (k := 5) (by decide)), after (g (k := 7) (by decide)), after (g (k := 2) (by decide))]
  refine bind_ok.mpr ⟨s.readU64 (P 5 + 88 + 64), s, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨s.readU64 (P 7 + 88 + 64), s, load64_ok.mpr ⟨rfl, rfl⟩,
    bind_ok.mpr ⟨_, s, CurveRecordGoes.add_goes s fits7, bind_ok.mpr ⟨s.readU64 (P 2 + 88 + 36), s, load64_ok.mpr ⟨rfl, rfl⟩,
      bind_ok.mpr ⟨(), t, run, ?_⟩⟩⟩⟩⟩
  refine bind_ok.mpr ⟨t.readU64 (P 5 + 88 + 64), t, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), t, require_ok.mpr ⟨by rw [e5, beq_self_eq_true], rfl⟩, ?_⟩⟩
  refine bind_ok.mpr ⟨t.readU64 (P 7 + 88 + 64), t, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), t, require_ok.mpr ⟨by rw [e7, beq_self_eq_true], rfl⟩, ?_⟩⟩
  exact bind_ok.mpr ⟨t.readU64 (P 2 + 88 + 36), t, load64_ok.mpr ⟨rfl, rfl⟩, require_ok.mpr ⟨by rw [d.supply, beq_self_eq_true], rfl⟩⟩

/-- **The payment of the seller's part of the pot is accepted**, including when it is zero, and every byte at or above the
    original stack pointer outside `Touch P False` is preserved. The resulting balances are unspecified. -/
theorem part_paid {arr part : UInt64} (r : Ready P s) (l : Listed P arr s) (room : 544 < s.stackSp.toNat)
    (have7 : part.toNat ≤ held s (P 7)) (fits6 : held s (P 6) + part.toNat < 2 ^ 64) :
    ∃ t, payPart arr part s = .ok () t ∧ Moved P False s t ∧ Stack s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have l1 := l.low; have l2 := l.high
  obtain ⟨args, s0, al, e, sp0, m0, mv0⟩ := room_goes (P := P) s (by omega)
  have sp0n := congrArg UInt64.toNat sp0
  have r0 := r.next mv0
  have l0 : Listed P arr s0 := l.keep mv0.low fun y _ _ => m0 y
  obtain ⟨qv, lv, mv, spv, wv⟩ := mint_goes l0 (args := args) (by omega) (by omega)
  generalize hv' : s0.writeU64 args (P 4) = v at qv lv mv spv wv
  have put : storeU64 args 0 (P 4) s0 = .ok () v := by rw [← hv']; exact store64_ok.mpr (by rw [UInt64.add_zero])
  have spvn := congrArg UInt64.toNat spv
  have rv := r0.next mv
  have hv {k : UInt64} (lk : k.toNat < 9) : v.readU64 (P k + 88 + 64) = s.readU64 (P k + 88 + 64) :=
    above r.ground (fun y h => (wv y (.inr (by omega))).trans (m0 y)) lk 64 (by decide)
  have v6 : held v (P 6) = held s (P 6) := congrArg UInt64.toNat (hv (by decide))
  have v7 : held v (P 7) = held s (P 7) := congrArg UInt64.toNat (hv (by decide))
  have e8 : (args + 8).toNat = args.toNat + 8 := plus (n := 8) (by simp; omega)
  obtain ⟨w, same, mw⟩ := put_goes (P := P) (s := v) (a := args + 8) (v := part) (by omega)
  have at_ {k : UInt64} (lk : k.toNat < 9) := lv.beside qv part lk
  have rest {k : UInt64} (lk : k.toNat < 9) : (v.writeU64 (args + 8) part).readU64 (P k + 88 + 64) = v.readU64 (P k + 88 + 64) :=
    above rv.ground (fun y h => w y (.inr (by omega))) lk 64 (by decide)
  have stackv : Stack s v := fun y h1 h2 => (wv y (.inr (by omega))).trans (m0 y)
  unfold payPart
  rw [after al, after (l0.get (i := 4) (by decide)), after put, after (store_word _ _ _ _), after (at_ (k := 8) (by decide)), after (at_ (k := 7) (by decide)),
    after (at_ (k := 6) (by decide)), after (at_ (k := 1) (by decide))]
  unfold held at v6 v7 have7 fits6
  generalize hz : v.writeU64 (args + 8) part = z at w same mw rest
  -- what is read back after the payment
  have tail (t : SvmState) (x : Went P args 7 6 part v t) : ∃ t', (do
      SolanaM.require ((← balance (P 7)) == z.readU64 (P 7 + 88 + 64) - part) errLedger
      SolanaM.require ((← balance (P 6)) == z.readU64 (P 6 + 88 + 64) + part) errLedger) t = .ok () t' ∧ Moved P False s t' ∧ Stack s t' := by
    have x7 := x.source; have x6 := x.dest; have xl := x.moved.low
    unfold held at x6 x7
    have e7 : t.readU64 (P 7 + 88 + 64) = z.readU64 (P 7 + 88 + 64) - part := by
      apply UInt64.toNat_inj.mp
      rw [rest (by decide), UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega
    have e6 : t.readU64 (P 6 + 88 + 64) = z.readU64 (P 6 + 88 + 64) + part := by
      apply UInt64.toNat_inj.mp
      rw [rest (by decide), plus (by omega)]; exact x6
    refine ⟨t, ?_, (mv0.trans mv).trans x.moved, fun y h1 h2 => (x.stack y (by omega) h2 (.inr (by omega))).trans (stackv y h1 h2)⟩
    exact bind_ok.mpr ⟨_, t, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), t, require_ok.mpr ⟨beq_iff_eq.mpr e7, rfl⟩,
      bind_ok.mpr ⟨_, t, load64_ok.mpr ⟨rfl, rfl⟩, require_ok.mpr ⟨beq_iff_eq.mpr e6, rfl⟩⟩⟩⟩
  have start : ∀ {f : UInt64 → SolanaM Unit}, (loadU64 args 8 >>= f) z = f part z := after (load64_ok.mpr ⟨same.symm, rfl⟩)
  have bal (a : UInt64) : balance a z = .ok (z.readU64 (a + 88 + 64)) z := load64_ok.mpr ⟨rfl, rfl⟩
  unfold moveExactly
  rw [start, after (bal (P 7)), after (a := ()) (require_ok.mpr ⟨decide_eq_true (UInt64.le_iff_toNat_le.mpr (by rw [rest (by decide)]; omega)), rfl⟩), after (bal (P 6)),
    after (CurveRecordGoes.add_goes z (by rw [rest (by decide)]; omega))]
  by_cases c : part > 0
  · obtain ⟨t, run, x⟩ := went (amount := part) (i := 7) (j := 6) rv (.inr ⟨rfl, rfl⟩) lv qv (by unfold held; omega) (by unfold held; omega) (by omega)
    rw [hz] at run
    rw [ite_eq_left c, after run]
    exact tail t x
  · obtain rfl : part = 0 := UInt64.le_zero_iff.mp (UInt64.not_lt.mp c)
    rw [ite_eq_right c]
    exact ⟨z, bind_ok.mpr ⟨_, z, bal (P 7), bind_ok.mpr ⟨(), z, require_ok.mpr ⟨by simp, rfl⟩, bind_ok.mpr ⟨_, z, bal (P 6), require_ok.mpr ⟨by simp, rfl⟩⟩⟩⟩,
      (mv0.trans mv).trans mw, fun y h1 h2 => (w y (.inr (by omega))).trans (stackv y h1 h2)⟩
end

end PerpUpG0004.CurveSellGoes
