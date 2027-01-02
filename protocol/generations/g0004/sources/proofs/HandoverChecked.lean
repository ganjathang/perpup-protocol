/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What an accepted `handover` has found in the vault and in the price account before it writes its record or calls another
  program: both are the accounts that release and curve name, the vault belongs to the Token program and has the length of a token
  account, and the time and the slot at the places that the release declares are recent.
-/
import PerpUpG0004.FinalizeChecked

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.HandoverChecked

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Curve
  PerpUpG0004.CallFrame
open PerpUpG0004.CurveHandlers hiding held config_uses
open PerpUpG0004.HandoverMoney (grow off config_uses release_uses pool_uses next_uses nth)
open PerpUpG0004.FinalizeChecked (key_same_ok)

/-! ### The clock stands still while nobody is called -/

/-- Slot and time, as the runtime hands them out. -/
def clockOf (s : SvmState) : UInt64 × UInt64 := (s.slot, s.unixTimestamp)

/-- An accepted run of `f` leaves slot and time. -/
class Timed {α : Type} (f : SolanaM α) : Prop where
  same : ∀ (s : SvmState) (a : α) (t : SvmState), f s = .ok a t → clockOf t = clockOf s

theorem timed {α : Type} {f : SolanaM α} [i : Timed f] {s t : SvmState} {a : α} (h : f s = .ok a t) : clockOf t = clockOf s :=
  i.same s a t h

theorem bytes_clock (bs : List UInt8) : ∀ (s : SvmState) (p : UInt64), clockOf (s.writeBytes p bs) = clockOf s := by
  induction bs with
  | nil => intro s p; rfl
  | cons b r ih => intro s p; simp only [SvmState.writeBytes]; rw [ih]; rfl

instance timed_bind {α β : Type} (m : SolanaM α) (f : α → SolanaM β) [i : Timed m] [j : ∀ a, Timed (f a)] : Timed (m >>= f) :=
  ⟨fun s a t h => by
    obtain ⟨x, u, h1, h2⟩ := bind_ok.mp h
    exact ((j x).same u a t h2).trans (i.same s x u h1)⟩
instance {α : Type} (c : Prop) [Decidable c] (f g : SolanaM α) [i : Timed f] [j : Timed g] : Timed (if c then f else g) := by
  split <;> assumption
instance (priority := low) {α : Type} (f : SolanaM α) [i : Reads f] : Timed f := ⟨fun s a t e => by rw [i.same s a t e]⟩
instance (n : UInt64) : Timed (stackAlloc n) := ⟨fun _ _ _ e => by unfold stackAlloc rawStackAlloc at e; cases e; rfl⟩
instance (p o : UInt64) (v : UInt8) : Timed (storeU8 p o v) := ⟨fun _ _ _ e => by cases e; rfl⟩
instance (p o : UInt64) (v : UInt16) : Timed (storeU16 p o v) := ⟨fun _ _ _ e => by cases e; rfl⟩
instance (p o : UInt64) (v : UInt32) : Timed (storeU32 p o v) := ⟨fun _ _ _ e => by cases e; rfl⟩
instance (p o v : UInt64) : Timed (storeU64 p o v) := ⟨fun _ _ _ e => by cases e; rfl⟩
instance (v n o : UInt64) : Timed (sysSha256 v n o) := ⟨fun s a t h => by
  unfold sysSha256 at h
  split at h <;> cases h <;> first | rfl | exact bytes_clock _ _ _⟩

/-- Shows that the functions named leave the clock. -/
macro "keeps_time" " [" ds:ident,* "]" : tactic =>
  `(tactic| (unfold $[$ds]*; repeat' (first | refine @timed_bind _ _ _ _ ?_ (fun _ => ?_) | infer_instance | split)))

instance (p : UInt64) (t : UInt32) (b : UInt8) : Timed (addressTail p t b) := by keeps_time [addressTail]
instance (v i p l : UInt64) : Timed (Curve.part v i p l) := by keeps_time [Curve.part]
instance (k q : UInt64) (i : UInt16) (p t : UInt64) : Timed (indexedDiff k q i p t) := by keeps_time [indexedDiff]
instance (b : UInt8) (p t : UInt64) : Timed (configDiff b p t) := by keeps_time [configDiff]
instance (a o z m e : UInt64) : Timed (record a o z m e) := ⟨fun _ _ _ h => by rw [(record_ok h).2]⟩
instance (a p : UInt64) : Timed (curveRecord a p) := by keeps_time [curveRecord]
instance (a e : UInt64) : Timed (configRecord a e) := by keeps_time [configRecord]
instance (a d c : UInt64) : Timed (boundRelease a d c) := by keeps_time [boundRelease]
instance (a c r : UInt64) (b : UInt8) : Timed (signingPool a c r b) := by keeps_time [signingPool]
instance (a i o : UInt64) : Timed (instructionAt a i o) := by keeps_time [instructionAt]
instance (a p k : UInt64) : Timed (requireFinalizeNext a p k) := by keeps_time [requireFinalizeNext]

/-! ### The price account -/

/-- The place of the price's time, and of its slot, in the data of the account at `e`, as the release at `r` declares them. -/
def timeAt (s : SvmState) (e r : UInt64) : UInt64 := e + 88 + (s.readU16 (r + Rel.timeOffset)).toUInt64
def slotAt (s : SvmState) (e r : UInt64) : UInt64 := e + 88 + (s.readU16 (r + Rel.slotOffset)).toUInt64

/-- The account at `e` belongs to the feed program of the release at `r` and has at least the length that the release asks for. By
    the runtime's clock the time at the place that the release declares is at most 60 seconds old and at most 30 seconds ahead, and
    the slot at the other place is at most 286 slots old. Times are signed numbers, compared after flipping the sign bit. That the two
    places lie within the account, and what its program writes there, is not part of it. -/
structure Fresh (s : SvmState) (e r : UInt64) : Prop where
  owner : readPubkey s (e + 40) = readPubkey s (r + Rel.feedProgram)
  length : (s.readU32 (r + Rel.evidenceMinSize)).toNat ≤ (s.readU64 (e + 80)).toNat
  old : (s.unixTimestamp ^^^ signBit).toNat ≤ (s.readU64 (timeAt s e r) ^^^ signBit).toNat + 60
  ahead : (s.readU64 (timeAt s e r) ^^^ signBit).toNat ≤ (s.unixTimestamp ^^^ signBit).toNat + 30
  signed : (s.readU64 (slotAt s e r)).toNat ≤ s.slot.toNat
  slots : s.slot.toNat ≤ (s.readU64 (slotAt s e r)).toNat + 286

theorem half_same {k : Nat} {p : UInt64} {s t : SvmState} (us : Uses k s t) (l : s.stackSp.toNat ≤ p.toNat) (w : p.toNat + 2 < 2 ^ 64) :
    t.readU16 p = s.readU16 p := by
  have e : (p + 1).toNat = p.toNat + 1 := plus (by simp; omega)
  simp only [SvmState.readU16, us.mem p l, us.mem (p + 1) (by omega)]

/-- A place in the data of an account, as far as a half word reaches. -/
theorem reach {x : UInt64} (a : Account x) (w : UInt16) : (x + 88 + w.toUInt64).toNat = x.toNat + 88 + w.toNat := by
  have h := a.2
  have l := w.toNat_lt
  have e : (x + 88).toNat = x.toNat + 88 := off rfl (by omega)
  have q : w.toUInt64.toNat = w.toNat := by simp
  rw [plus (by omega), e, q]

theorem clock_read {c rc : UInt64} {s t : SvmState} (h : sysGetClock c s = .ok rc t) (z : rc = 0) :
    t.readU64 (c + 0) = s.slot ∧ t.readU64 (c + 32) = s.unixTimestamp := by
  have spec := sysGetClock_spec c s
  have ne : c ≠ 0 := fun q => by
    rw [spec.1 q] at h
    cases h
    exact absurd z (by decide)
  by_cases bad : c.toNat ≥ ACC_MEM_LO.toNat ∨ c.toNat % 8 ≠ 0
  · rw [sysGetClock_abort c s bad] at h; cases h
  · obtain ⟨y, run, slot, -, -, -, unix⟩ := spec.2 ne (by omega) (by omega)
    rw [run] at h
    cases h
    exact ⟨by rw [UInt64.add_zero]; exact slot, unix⟩

/-- **evidence_fresh.** The check of the price account passes only for such an account. -/
theorem evidence_fresh {e x : UInt64} {u : Unit} {s t : SvmState} (h : freshEvidence e (x + 88) s = .ok u t) (ae : Account e)
    (ax : Account x) (room : 40 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : Fresh s e (x + 88) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have e1 := ae.1; have e2 := ae.2
  have nx := (near ax top).2
  have x1 := nx.1; have x2 := nx.2
  unfold freshEvidence readClock at h
  bx a1 q1 at h
  obtain ⟨b1, z1⟩ := (pubkeyEq_ok_iff ..).mp q1
  rw [z1] at h
  bx a2 q2 at h
  obtain ⟨c2, z2⟩ := require_ok.mp q2
  rw [z2] at h
  rw [b1, decide_eq_true_eq] at c2
  bx a3 q3 at h
  obtain ⟨b3, z3⟩ := load32_ok.mp q3
  rw [z3] at h
  bx a4 q4 at h
  obtain ⟨b4, z4⟩ := len_ok.mp q4
  rw [z4] at h
  bx a5 q5 at h
  obtain ⟨c5, z5⟩ := require_ok.mp q5
  rw [z5] at h
  rw [b3, b4] at c5
  have next := bind_ok.mp h
  clear h
  obtain ⟨b, y0, al, h⟩ := next
  obtain ⟨eb, -, us⟩ := alloc_ok al (by decide) (show (40 : UInt64).toNat ≤ s.stackSp.toNat from room)
  have n : (40 : UInt64).toNat = 40 := rfl
  rw [n] at eb us
  have ck := timed al
  bx y1 q6 at h
  obtain ⟨rc, y2, c1, c3⟩ := bind_ok.mp q6
  obtain ⟨zero, z6⟩ := require_ok.mp c3
  subst z6
  have us := grow us (clock_wrote c1 (by omega)) (by omega)
  obtain ⟨slot, unix⟩ := clock_read c1 (eq_of_beq zero)
  have s1 : y0.slot = s.slot := congrArg Prod.fst ck
  have s2 : y0.unixTimestamp = s.unixTimestamp := congrArg Prod.snd ck
  rw [s1] at slot
  rw [s2] at unix
  have half (o : UInt64) (l : o.toNat ≤ 4096) : y1.readU16 (x + 88 + o) = s.readU16 (x + 88 + o) := by
    have q : (x + 88 + o).toNat = (x + 88).toNat + o.toNat := plus (by omega)
    exact half_same us (by omega) (by omega)
  have far (w : UInt16) : y1.readU64 (e + 88 + w.toUInt64) = s.readU64 (e + 88 + w.toUInt64) := by
    have q := reach ae w
    have l := w.toNat_lt
    exact us.r64 (by omega) (by omega)
  bx a7 q7 at h
  obtain ⟨b7, z7⟩ := load16_ok.mp q7
  rw [z7, b7, half _ (by decide)] at h
  lx time e8 at h
  replace e8 := e8.trans (far _)
  lx now e9 at h
  rw [unix] at e9
  subst e8 e9
  have parts : ((s.unixTimestamp ^^^ signBit).toNat ≤ (s.readU64 (timeAt s e (x + 88)) ^^^ signBit).toNat + 60 ∧
      (s.readU64 (timeAt s e (x + 88)) ^^^ signBit).toNat ≤ (s.unixTimestamp ^^^ signBit).toNat + 30) ∧
      (do
        let slot ← loadU64 b 0
        let signed ← loadU64 (AccountView.dataPtr e) (← loadU16 (x + 88) Rel.slotOffset).toUInt64
        SolanaM.require (signed <= slot && slot - signed <= EVIDENCE_MAX_AGE_SLOTS) errEvidenceSlot : SolanaM Unit) y1 = .ok u t := by
    unfold timeAt
    split at h
    · rename_i l
      have next := bind_ok.mp h
      clear h
      obtain ⟨_, a10, q10, h⟩ := next
      obtain ⟨c, z10⟩ := require_ok.mp q10
      rw [z10] at h
      refine ⟨?_, h⟩
      have l := UInt64.lt_iff_toNat_lt.mp l
      have c := UInt64.le_iff_toNat_le.mp (of_decide_eq_true c)
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))] at c
      have k : EVIDENCE_MAX_FUTURE_SECONDS.toNat = 30 := rfl
      omega
    · rename_i l
      have next := bind_ok.mp h
      clear h
      obtain ⟨_, a10, q10, h⟩ := next
      obtain ⟨c, z10⟩ := require_ok.mp q10
      rw [z10] at h
      refine ⟨?_, h⟩
      have l := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp l)
      have c := UInt64.le_iff_toNat_le.mp (of_decide_eq_true c)
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr l)] at c
      have k : EVIDENCE_MAX_AGE_SECONDS.toNat = 60 := rfl
      omega
  clear h
  obtain ⟨near_, h⟩ := parts
  lx now_ e11 at h
  rw [slot] at e11
  bx a12 q12 at h
  obtain ⟨b12, z12⟩ := load16_ok.mp q12
  rw [z12, b12, half _ (by decide)] at h
  lx at_ e13 at h
  replace e13 := e13.trans (far _)
  subst e11 e13
  have c := (require_ok.mp h).1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  have l1 := UInt64.le_iff_toNat_le.mp c.1
  have l2 := UInt64.le_iff_toNat_le.mp c.2
  rw [UInt64.toNat_sub_of_le _ _ c.1] at l2
  have k : EVIDENCE_MAX_AGE_SLOTS.toNat = 286 := rfl
  refine ⟨c2, ?_, near_.1, near_.2, l1, by unfold slotAt; omega⟩
  have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true c5)
  simpa using this

/-- What is fresh after steps that only took stack was fresh before them. -/
theorem Fresh.back {k : Nat} {e x : UInt64} {s y : SvmState} (f : Fresh y e (x + 88)) (us : Uses k s y) (ck : clockOf y = clockOf s)
    (ae : Account e) (ax : Account x) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : Fresh s e (x + 88) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have e1 := ae.1; have e2 := ae.2
  have ne := (near ae top).1
  have nx := (near ax top).2
  have x1 := nx.1; have x2 := nx.2
  have s1 : y.slot = s.slot := congrArg Prod.fst ck
  have s2 : y.unixTimestamp = s.unixTimestamp := congrArg Prod.snd ck
  have half (o : UInt64) (l : o.toNat ≤ 4096) : y.readU16 (x + 88 + o) = s.readU16 (x + 88 + o) := by
    have q : (x + 88 + o).toNat = (x + 88).toNat + o.toNat := plus (by omega)
    exact half_same us (by omega) (by omega)
  have far (w : UInt16) : y.readU64 (e + 88 + w.toUInt64) = s.readU64 (e + 88 + w.toUInt64) := by
    have q := reach ae w
    have l := w.toNat_lt
    exact us.r64 (by omega) (by omega)
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := f
  unfold timeAt at f3 f4
  unfold slotAt at f5 f6
  rw [us.name ne (by decide), us.name nx (by decide)] at f1
  rw [FinalizeChecked.quad_same us nx (by decide), us.word ne (by decide)] at f2
  rw [half _ (by decide), far, s2] at f3 f4
  rw [half _ (by decide), far, s1] at f5 f6
  exact ⟨f1, f2, f3, f4, f5, f6⟩

/-! ### The checks of the handover -/

/-- What `handover` has found at the state `s`, for the accounts at `arr`. The record of the curve, account 0, names release and
    price account; the release, account 2, names vault, snapshot and feed program. -/
structure Sound (s : SvmState) (arr : UInt64) : Prop where
  release : readPubkey s (nth s arr 2 + 8) = readPubkey s (nth s arr 0 + 88 + Crv.release)
  vault : readPubkey s (nth s arr 12 + 8) = readPubkey s (nth s arr 2 + 88 + Rel.vault)
  vaultOwner : KeyWords s (nth s arr 12 + 40) TOKEN_PROGRAM_0 TOKEN_PROGRAM_1 TOKEN_PROGRAM_2 TOKEN_PROGRAM_3
  vaultLength : s.readU64 (nth s arr 12 + 80) = tokenSize
  preState : readPubkey s (nth s arr 14 + 8) = readPubkey s (nth s arr 2 + 88 + Rel.preState)
  price : readPubkey s (nth s arr 13 + 8) = readPubkey s (nth s arr 0 + 88 + Crv.priceKey)
  fresh : Fresh s (nth s arr 13) (nth s arr 2 + 88)

/-- The release is account 2, and the curve names it, both as the state after the checks shows them. -/
theorem bound_release {arr data c r : UInt64} {s t : SvmState} (h : boundRelease arr data c s = .ok r t) :
    r = nth t arr 2 + 88 ∧ readPubkey t (nth t arr 2 + 8) = readPubkey t (c + Crv.release) := by
  unfold boundRelease configRecord at h
  simp only [Curve.acc, bind_assoc, pure_bind] at h
  bx a1 q1 at h
  rw [reads q1] at h
  bx a2 q2 at h
  rw [reads q2] at h
  bx a3 q3 at h
  rw [reads q3] at h
  bx a4 q4 at h
  rw [(record_ok q4).2] at h
  bx a5 q5 at h
  rw [reads q5] at h
  bx a6 q6 at h
  bx a7 q7 at h
  rw [reads q7] at h
  lx release e0 at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨r', a8, q8, h⟩ := next
  have z8 := reads q8
  unfold releaseRecord at q8
  bx b1 p1 at q8
  bx b2 p2 at q8
  have er := (record_ok q8).1
  rw [z8] at h
  lx release' e1 at h
  bx a9 q9 at h
  obtain ⟨z9, k⟩ := key_same_ok q9
  rw [z9] at h
  have last : r = r' ∧ t = a6 := by
    clear q9 k
    repeat
      (have next := bind_ok.mp h; clear h; obtain ⟨_, _, e, h⟩ := next; rw [reads e] at h)
    exact pure_ok.mp h
  obtain ⟨rfl, rfl⟩ := last
  subst e0 e1
  exact ⟨er, k⟩

theorem vault_ok {a : UInt64} {u : Unit} {s t : SvmState} (h : requireVault a s = .ok u t) :
    t = s ∧ KeyWords s (a + 40) TOKEN_PROGRAM_0 TOKEN_PROGRAM_1 TOKEN_PROGRAM_2 TOKEN_PROGRAM_3 ∧ s.readU64 (a + 80) = tokenSize := by
  unfold requireVault tokenKey at h
  bx x1 q1 at h
  obtain ⟨z1, words⟩ := key_words q1
  rw [z1] at h
  bx x2 q2 at h
  obtain ⟨good, z2⟩ := require_ok.mp q2
  rw [z2] at h
  bx x3 q3 at h
  obtain ⟨e3, z3⟩ := len_ok.mp q3
  rw [z3] at h
  obtain ⟨c, z4⟩ := require_ok.mp h
  exact ⟨z4, words good, e3.symm.trans (eq_of_beq c)⟩

/-- The checks of `handover`, begun in `x`, with what they read taken at the earlier state `s`. -/
theorem checks_sound {arr data program : UInt64} {n k : Nat} {u : Unit} {s x t : SvmState} (inp : Input s arr n) (all : 15 ≤ n)
    (us : Uses k s x) (ck : clockOf x = clockOf s) (room : 1000 ≤ x.stackSp.toNat)
    (h : handoverChecks arr data (nth s arr 0 + 88) program x = .ok u t) : Sound s arr := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by have := inp.low; have := inp.high; omega
  have slot {k : Nat} {y : SvmState} (us : Uses k s y) (i : UInt64) (l : i.toNat < 15) : nth y arr i = nth s arr i :=
    inp.same us.ran i (by omega)
  have acct (i : UInt64) (l : i.toNat < 15) : Account (nth s arr i) := inp.acc i (by omega)
  have name {k : Nat} {y : SvmState} (us : Uses k s y) (i : UInt64) (l : i.toNat < 15) :
      readPubkey y (nth s arr i + 8) = readPubkey s (nth s arr i + 8) := us.name (near (acct i l) top).1 (by decide)
  have field {k : Nat} {y : SvmState} (us : Uses k s y) (i o : UInt64) (l : i.toNat < 15) (m : o.toNat ≤ 4096) :
      readPubkey y (nth s arr i + 88 + o) = readPubkey s (nth s arr i + 88 + o) := us.name (near (acct i l) top).2 m
  unfold handoverChecks at h
  simp only [Curve.acc, keyAt, bind_assoc, pure_bind] at h
  bx a1 q1 at h
  rw [reads q1] at h
  bx a2 q2 at h
  rw [reads q2] at h
  bx a3 q3 at h
  rw [reads q3] at h
  bx a4 q4 at h
  rw [reads q4] at h
  bx m1 n1 at h
  rw [reads n1] at h
  bx m2 n2 at h
  rw [reads n2] at h
  bx m3 n3 at h
  rw [reads n3] at h
  bx m4 n4 at h
  rw [reads n4] at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨r, a5, q5, h⟩ := next
  have u1 := us.trans (release_uses q5 (by omega))
  have ck := (timed q5).trans ck
  have r1 := (release_uses q5 (by omega)).room
  obtain ⟨er, k2⟩ := bound_release q5
  rw [slot u1 2 (by decide)] at er k2
  rw [name u1 2 (by decide), field u1 0 Crv.release (by decide) (by decide)] at k2
  subst er
  bx a6 q6 at h
  rw [reads q6] at h
  bx a7 q7 at h
  rw [reads q7] at h
  bx a7' q7' at h
  rw [reads q7'] at h
  bx a8 q8 at h
  have p8 := pool_uses q8 (by omega)
  have u2 := u1.trans p8
  have r2 := p8.room
  have ck := (timed q8).trans ck
  bx b1 p1 at h
  rw [reads p1] at h
  bx b2 p2 at h
  rw [reads p2] at h
  bx b3 p3 at h
  rw [reads p3] at h
  bx b4 p4 at h
  rw [reads p4] at h
  bx b5 p5 at h
  rw [reads p5] at h
  bx b6 p6 at h
  rw [reads p6] at h
  bx b7 p7 at h
  rw [reads p7] at h
  bx b8 p8' at h
  have w8 := next_uses p8' (by omega)
  have u3 := u2.trans w8
  have r3 := w8.room
  have ck := (timed p8').trans ck
  lx a12 e12 at h
  replace e12 := e12.trans (slot u3 12 (by decide))
  bx c2 s2 at h
  obtain ⟨z2, k12⟩ := key_same_ok s2
  rw [z2] at h
  lx a14 e14 at h
  replace e14 := e14.trans (slot u3 14 (by decide))
  bx c4 s4 at h
  obtain ⟨z4, k14⟩ := key_same_ok s4
  rw [z4] at h
  lx a12' e12' at h
  replace e12' := e12'.trans (slot u3 12 (by decide))
  bx c6 s6 at h
  obtain ⟨z6, words, len⟩ := vault_ok s6
  rw [z6] at h
  lx a13 e13 at h
  replace e13 := e13.trans (slot u3 13 (by decide))
  bx c8 s8 at h
  obtain ⟨z8, k13⟩ := key_same_ok s8
  rw [z8] at h
  lx a13' e13' at h
  replace e13' := e13'.trans (slot u3 13 (by decide))
  bx c10 s10 at h
  clear h
  subst e12 e14 e12' e13 e13'
  have low := u3.low
  have f := (evidence_fresh s10 (acct 13 (by decide)) (acct 2 (by decide)) (by omega) (by omega)).back u3 ck
    (acct 13 (by decide)) (acct 2 (by decide)) top
  rw [name u3 12 (by decide), field u3 2 Rel.vault (by decide) (by decide)] at k12
  rw [name u3 14 (by decide), field u3 2 Rel.preState (by decide) (by decide)] at k14
  rw [name u3 13 (by decide), field u3 0 Crv.priceKey (by decide) (by decide)] at k13
  have n12 := (near (acct 12 (by decide)) top).1
  rw [u3.word n12 (by decide)] at len
  have w (o : UInt64) (l : o.toNat ≤ 24) : b8.readU64 (nth s arr 12 + 40 + o) = s.readU64 (nth s arr 12 + 40 + o) := by
    rw [UInt64.add_assoc]
    exact u3.word n12 (by rw [plus (by simp; omega)]; simp; omega)
  unfold KeyWords at words
  rw [w 0 (by decide), w 8 (by decide), w 16 (by decide), w 24 (by decide)] at words
  exact ⟨k2, k12, words, len, k14, k13, f⟩

/-- **handover_checked.** An accepted `handover` has found all this at its entry: release, vault and snapshot are the ones that
    curve and release name; the vault belongs to the Token program and has the length of a token account; the price account is the one
    that the curve's record names, and time and slot at the places that the release declares are recent (`Fresh`). -/
theorem handover_checked {arr data program : UInt64} {n : Nat} {u : Unit} {s t : SvmState} (inp : Input s arr n) (all : 15 ≤ n)
    (room : 2000 ≤ s.stackSp.toNat) (h : handover arr data program s = .ok u t) : Sound s arr := by
  unfold handover at h
  bx x0 q0 at h
  rw [reads q0] at h
  lx a0 e0 at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨c, x, q, h⟩ := next
  obtain ⟨ec, us, -⟩ := curve_ok q (by omega)
  have ck := timed q
  have r := us.room
  bx x1 q1 at h
  rw [reads q1] at h
  bx x2 q2 at h
  rw [reads q2] at h
  bx x3 q3 at h
  rw [reads q3] at h
  bx x4 q4 at h
  rw [reads q4] at h
  bx x5 q5 at h
  rw [reads q5] at h
  bx x6 q6 at h
  rw [reads q6] at h
  bx x7 q7 at h
  clear h
  rw [ec, e0] at q7
  exact checks_sound inp all us ck (by omega) q7

end PerpUpG0004.HandoverChecked
