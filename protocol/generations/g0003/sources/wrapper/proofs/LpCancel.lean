/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  CancelLpRequest, the whole answer to "do I get everything back?": who may cancel (the table of 11.3, on the accounts and
  the clock of the transaction), how much goes where, what the pool counts afterwards, the reserved lot, and collecting a
  refund that was recorded as owed. Every theorem is about the function that the program calls.
-/
import PerpUpG0003.LpDeposit
import PerpUpG0003.LpDistinct
import PerpUpG0003.LpRunning
import PerpUpG0003.LpDrawn
import PerpUpG0003.LpModel
import PerpUpG0003.LpRequests
import PerpUpG0003.Timeless

set_option autoImplicit false

namespace PerpUpG0003.LpCancel

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0003.LpHandlers
  PerpUpG0003.LpLots PerpUpG0003.LpReturn PerpUpG0003.LpExits PerpUpG0003.LpDistinct PerpUpG0003.LpRunning
  PerpUpG0003.LpDrawn PerpUpG0003.Wrapper

/-! ### The steps of this instruction leave the clock of the state as it is (`Timeless.lean`) -/

instance (a : UInt64) : Timeless (AccountView.isSigner a) := by timeless [AccountView.isSigner]
instance (a : UInt64) : Timeless (AccountView.isWritable a) := by timeless [AccountView.isWritable]
instance (a i : UInt64) : Timeless (acc a i) := by timeless [acc]
instance (a i : UInt64) : Timeless (keyAt a i) := by timeless [keyAt]
instance (p a b c d : UInt64) : Timeless (keyIs p a b c d) := by timeless [keyIs]
instance (a k e : UInt64) : Timeless (requireKey a k e) := by timeless [requireKey]
instance (a : UInt64) : Timeless (requireSigned a) := by timeless [requireSigned]
instance (a : UInt64) : Timeless (Wrapper.requireWritable a) := by timeless [Wrapper.requireWritable]
instance (a : UInt64) : Timeless (requireTokenProgram a) := by timeless [requireTokenProgram]
instance (a : UInt64) : Timeless (requireQuoteMint a) := by timeless [requireQuoteMint]
instance (a b c d : UInt64) : Timeless (part a b c d) := by timeless [part]
instance (s : UInt64) (t : UInt32) (b : UInt8) (k : UInt64) : Timeless (seedStart s t b k) := by timeless [seedStart]
instance (s a b : UInt64) (n : UInt32) : Timeless (requestSeeds s a b n) := by timeless [requestSeeds]
instance (s a b : UInt64) (n : UInt32) : Timeless (lotSeeds s a b n) := by timeless [lotSeeds]
instance (s n p t e : UInt64) : Timeless (requireStored s n p t e) := by timeless [requireStored]
instance (a b : UInt64) : Timeless (lpPool a b) := by timeless [lpPool, seedsDiff]
instance (a b c : UInt64) : Timeless (lpRequest a b c) := by timeless [lpRequest]
instance (a b c d : UInt64) : Timeless (reservedLot a b c d) := by timeless [reservedLot]
instance (r : UInt64) : Timeless (hasLot r) := by timeless [hasLot]
instance (a b c : UInt64) : Timeless (checkCancelAsset a b c) := by timeless [checkCancelAsset]
instance (a b c : UInt64) : Timeless (checkCancelAccounts a b c) := by timeless [checkCancelAccounts]

/-! ### What the check of a cancellation reads, as values of the state before the instruction -/

/-- The status that the market account `m` shows: 0 Active, 1 winding down, 2 resolved, 3 gone, 4 malformed. -/
def statusOf (s : SvmState) (m : UInt64) : UInt64 :=
  if ¬ readPubkey s (m + 40) = coreProgram then marketGone
  else if s.readU64 (m + 80) < 4 then marketMalformed
  else if s.readU32 (m + 88 + 0) == closedMagic then marketGone
  else if s.readU32 (m + 88 + 0) != marketMagic || s.readU64 (m + 80) != marketSize then marketMalformed
  else if (s.readU8 (m + 88 + Mkt.status)).toUInt64 > 2 then marketMalformed
  else (s.readU8 (m + 88 + Mkt.status)).toUInt64

/-- The test `qCancel` of 11.2 for the request at `r`, the price account at `p` and the mint reference at `f`. -/
def qCancel (s : SvmState) (r p f : UInt64) : Bool :=
  priceQualifies (s.readU64 (p + 88 + Price.postedSlot)) (s.readU64 (p + 88 + Price.publishTime))
      (s.readU64 (r + 88 + Req.requestSlot)) (s.readU64 (r + 88 + Req.requestTime)) ||
    referenceQualifies (s.readU8 (f + 88 + Ref.hasHistory)).toUInt64
      (priceQualifies (s.readU64 (f + 88 + Ref.postedSlot)) (s.readU64 (f + 88 + Ref.time))
        (s.readU64 (r + 88 + Req.requestSlot)) (s.readU64 (r + 88 + Req.requestTime)))
      (showable (s.readU64 (f + 88 + Ref.price)) ((s.readU8 (f + 88 + Ref.unit)) ^^^ 0x80).toUInt64
        ((s.readU8 (p + 88 + Price.unit)) ^^^ 0x80).toUInt64)

/-- Publication is interrupted for the mint reference at `f`, at the slot of the clock. -/
def outageAt (s : SvmState) (f : UInt64) : Bool :=
  outage (s.readU8 (f + 88 + Ref.hasHistory)).toUInt64 s.slot (s.readU64 (f + 88 + Ref.postedSlot))
    (s.readU8 (f + 88 + Ref.armed)).toUInt64 (s.readU64 (f + 88 + Ref.candPostedSlot))

/-- The movement limit of the mint reference at `f` is armed, at the time of the clock. -/
def armedAt (s : SvmState) (f : UInt64) : Bool :=
  limitArmed (s.readU8 (f + 88 + Ref.armed)).toUInt64 (s.readU64 (f + 88 + Ref.armedAt)) s.unixTimestamp

/-- Slots since the request was made, at the slot of the clock. -/
def ageNow (s : SvmState) (r : UInt64) : UInt64 := ageOf s.slot (s.readU64 (r + 88 + Req.requestSlot))

/-- **The rows of the table of 11.3 that permit a cancellation**: `active` the market's status is Active, `q` a qualifying
    round exists, `quiet` publication is interrupted, `owner` the signer is the request's user. C1; C6 and C7; C2 and C4. -/
def Permitted (active q quiet owner armed : Bool) (age : Nat) : Prop :=
  (active = false ∧ owner = true) ∨
  (active = true ∧ q = false ∧ (3429 ≤ age ∨ (286 ≤ age ∧ owner = true ∧ armed = false))) ∨
  (active = true ∧ q = true ∧ owner = true ∧ (411429 ≤ age ∨ (quiet = true ∧ 3429 ≤ age)))

theorem status_reads (s : SvmState) (m : UInt64) : marketStatus m s = .ok (statusOf s m) s := by
  have o : AccountView.ownerPtr m = m + 40 := rfl
  have d : AccountView.dataPtr m = m + 88 := rfl
  have k : ownedByCore m s = .ok (decide (readPubkey s (m + 40) = coreProgram)) s := by
    cases h : ownedByCore m s with
    | ok b t =>
      unfold ownedByCore at h
      obtain ⟨rfl, rfl⟩ := is_ok.mp h
      rw [o]
    | err e t => cases h
  have run {α β : Type} {f : SolanaM α} (g : α → SolanaM β) {x : α} (h : f s = .ok x s) : (f >>= g) s = g x s := by
    change SolanaM.bind f g s = _
    unfold SolanaM.bind
    rw [h]
  have len : AccountView.dataLen m s = .ok (s.readU64 (m + 80)) s := len_ok.mpr ⟨rfl, rfl⟩
  have magic : loadU32 (m + 88) 0 s = .ok (s.readU32 (m + 88 + 0)) s := rfl
  have status : loadU8 (m + 88) Mkt.status s = .ok (s.readU8 (m + 88 + Mkt.status)) s := rfl
  unfold marketStatus statusOf
  rw [d, run _ k]
  by_cases c : readPubkey s (m + 40) = coreProgram
  case neg =>
    simp only [c, decide_false, Bool.not_false, ite_true, not_false_eq_true]
    rfl
  simp only [c, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, not_true_eq_false]
  rw [run _ len]
  split
  · rfl
  rw [run _ magic]
  split
  · rfl
  split
  · rfl
  rw [run _ status]
  split <;> rfl

/-- The memory of the accounts is that of `s`. -/
def Above (s t : SvmState) : Prop := ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a

theorem above_u32 {s t : SvmState} (h : Above s t) {x o : UInt64} (ax : Account x) (l : o.toNat ≤ 4000) :
    t.readU32 (x + 88 + o) = s.readU32 (x + 88 + o) := by
  have x2 := ax.2; have x1 := ax.1
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have e : (x + 88 + o).toNat = x.toNat + 88 + o.toNat := data_word ax (by omega)
  have b : (x + 88 + o).toNat + 3 < 2 ^ 64 := by omega
  have at' (k : UInt64) (lk : k.toNat ≤ 3) : (x + 88 + o + k).toNat = (x + 88 + o).toNat + k.toNat := plus (by omega)
  have m (k : UInt64) (lk : k.toNat ≤ 3) : t.mem (x + 88 + o + k) = s.mem (x + 88 + o + k) := h _ (by rw [at' k lk]; omega)
  have m0 : t.mem (x + 88 + o) = s.mem (x + 88 + o) := h _ (by omega)
  have e2 : x + 88 + o + 1 + 1 = x + 88 + o + 2 := by rw [UInt64.add_assoc (x + 88 + o)]; rfl
  have e3 : x + 88 + o + 2 + 1 = x + 88 + o + 3 := by rw [UInt64.add_assoc (x + 88 + o)]; rfl
  simp only [SvmState.readU32, m0, m 1 (by decide), m 2 (by decide), m 3 (by decide)]

theorem status_same {s t : SvmState} (h : Above s t) {m : UInt64} (am : Account m) : statusOf t m = statusOf s m := by
  have o : readPubkey t (m + 40) = readPubkey s (m + 40) := above_key h am (o := 40) (by decide)
  have len : t.readU64 (m + 80) = s.readU64 (m + 80) := above_word h am (o := 80) (by decide)
  have magic : t.readU32 (m + 88 + 0) = s.readU32 (m + 88 + 0) := above_u32 h am (by decide)
  have st : t.readU8 (m + 88 + Mkt.status) = s.readU8 (m + 88 + Mkt.status) := above_record h am (by decide)
  unfold statusOf
  rw [o, len, magic, st]

/-- The clock that the program reads is that of the state. -/
theorem clock_read {c : UInt64} {u : Unit} {s t : SvmState} (h : readClock c s = .ok u t) (w : c.toNat + 40 < 2 ^ 64) :
    t.readU64 (c + 0) = s.slot ∧ t.readU64 (c + 32) = s.unixTimestamp ∧ Wrote c.toNat 40 s t := by
  unfold readClock at h
  obtain ⟨rc, t1, k, h1⟩ := bind_ok.mp h
  obtain ⟨_, t2, q, h2⟩ := bind_ok.mp h1
  obtain ⟨z, e2⟩ := require_ok.mp q
  subst t2
  have z : rc = 0 := by simpa using z
  subst z
  obtain ⟨_, t3, l3, h3⟩ := bind_ok.mp h2
  obtain ⟨-, e3⟩ := load64_ok.mp l3
  subst t3
  obtain ⟨-, e4⟩ := require_ok.mp h3
  subst t
  have wr := clock_wrote k w
  unfold sysGetClock at k
  split at k
  · cases k
  rename_i nz
  split at k
  · cases k
  cases k
  have at' (o : UInt64) (l : o.toNat ≤ 40) : (c + o).toNat = c.toNat + o.toNat := plus (by omega)
  have a8 : (c + 8).toNat = c.toNat + 8 := at' 8 (by decide)
  have a16 : (c + 16).toNat = c.toNat + 16 := at' 16 (by decide)
  have a24 : (c + 24).toNat = c.toNat + 24 := at' 24 (by decide)
  have a32 : (c + 32).toNat = c.toNat + 32 := at' 32 (by decide)
  refine ⟨?_, SvmState.readU64_writeU64_same .., wr⟩
  have c0 : c + 0 = c := by simp
  rw [c0, (wrote64 _ (p := c + 32) (by omega)).r64 (by omega) (by omega), (wrote64 _ (p := c + 24) (by omega)).r64 (by omega) (by omega),
    (wrote64 _ (p := c + 16) (by omega)).r64 (by omega) (by omega), (wrote64 _ (p := c + 8) (by omega)).r64 (by omega) (by omega)]
  exact SvmState.readU64_writeU64_same ..

/-- **The program's check of a cancellation, from the state before the instruction.** `t` differs from `s` in the stack
    alone and has its clock. If `checkCancellation` accepts, a row of the table permits it, on what `s` holds. -/
theorem check_permits {arr r : UInt64} {owner : Bool} {u : Unit} {s t v : SvmState} {k n : Nat} (h : checkCancellation arr (r + 88) owner t = .ok u v)
    (i : Input s arr n) (big : 4 < n) (used : Uses k s t) (slot : t.slot = s.slot) (time : t.unixTimestamp = s.unixTimestamp)
    (ar : Account r) (room : 40 ≤ t.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) :
    let a := fun j : UInt64 => s.readU64 (arr + 8 * j)
    Permitted (statusOf s (a 2) == 0) (qCancel s r (a 3) (a 4)) (outageAt s (a 4)) owner (armedAt s (a 4)) (ageNow s r).toNat := by
  intro a
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have am : Account (a 2) := i.acc 2 (by simp; omega)
  have ap : Account (a 3) := i.acc 3 (by simp; omega)
  have af : Account (a 4) := i.acc 4 (by simp; omega)
  have above : Above s t := fun x l => used.mem x (by omega)
  unfold checkCancellation at h
  obtain ⟨_, w1x, m1, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  obtain ⟨rfl, ew⟩ := acc_ok.mp m1
  subst w1x
  rw [i.same used.ran 2 (by simp; omega)] at h
  obtain ⟨st, w2x, k1, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  have read := reads k1
  subst w2x
  have status : st = statusOf s (a 2) := by
    unfold knownMarket at k1
    obtain ⟨x, w, e1, e2⟩ := bind_ok.mp k1
    rw [status_reads] at e1
    cases e1
    obtain ⟨_, w2, q, e3⟩ := bind_ok.mp e2
    obtain ⟨-, ew⟩ := require_ok.mp q
    subst w2
    rw [(pure_ok.mp e3).1]
    exact status_same above am
  subst status
  by_cases active : statusOf s (a 2) = 0
  case neg =>
    rw [ite_eq_left (show (statusOf s (a 2) != 0) = true by simpa using active)] at h
    obtain ⟨y, -⟩ := require_ok.mp h
    refine .inl ⟨beq_false_of_ne active, ?_⟩
    cases owner
    · exact absurd y (by decide)
    · rfl
  rw [ite_eq_right (show ¬ (statusOf s (a 2) != 0) = true by simp [active])] at h
  obtain ⟨clock, t1, al, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  obtain ⟨low, -, us1⟩ := alloc_ok al (by decide) room
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have w40 : clock.toNat + 40 < 2 ^ 64 := by have : t.stackSp.toNat < 2 ^ 64 := t.stackSp.toBitVec.isLt; omega
  have k40 := Timeless.keeps (f := stackAlloc 40) _ _ _ al
  obtain ⟨_, t2, rc, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  obtain ⟨cslot, ctime, wc⟩ := clock_read rc w40
  rw [k40.1, slot] at cslot
  rw [k40.2, time] at ctime
  have used2 : Uses 40 t t2 := us1.wrote wc (by omega)
  have ab : Above s t2 := fun x l => by
    have := used.low
    exact (used2.mem x (by omega)).trans (above x l)
  have acc2 (j : UInt64) (l : j.toNat < n) : t2.readU64 (arr + 8 * j) = a j := i.same (used.trans used2).ran j l
  obtain ⟨_, w3x, m3, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  obtain ⟨rfl, ew⟩ := acc_ok.mp m3
  subst w3x
  rw [acc2 3 (by simp; omega)] at h
  obtain ⟨e, wfe, fe, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  have feed {x size magic d : UInt64} {p q : SvmState} (h : feedRecord x size magic p = .ok d q) : d = x + 88 ∧ q = p := by
    have z := reads h
    subst z
    unfold feedRecord at h
    obtain ⟨_, _, _, h'⟩ := bind_ok.mp h
    clear h; revert h'; intro h
    obtain ⟨_, w4x, q, h'⟩ := bind_ok.mp h
    clear h; revert h'; intro h
    obtain ⟨-, ew⟩ := require_ok.mp q
    subst w4x
    obtain ⟨_, w5x, q, h'⟩ := bind_ok.mp h
    clear h; revert h'; intro h
    obtain ⟨-, ew⟩ := len_ok.mp q
    subst w5x
    obtain ⟨_, w6x, q, h'⟩ := bind_ok.mp h
    clear h; revert h'; intro h
    obtain ⟨-, ew⟩ := require_ok.mp q
    subst w6x
    obtain ⟨_, w7x, q, h'⟩ := bind_ok.mp h
    clear h; revert h'; intro h
    obtain ⟨-, ew⟩ := load64_ok.mp q
    subst w7x
    obtain ⟨_, w8x, q, h'⟩ := bind_ok.mp h
    clear h; revert h'; intro h
    obtain ⟨-, ew⟩ := require_ok.mp q
    subst w8x
    exact ⟨(pure_ok.mp h).1, rfl⟩
  obtain ⟨rfl, ew⟩ := feed fe
  subst wfe
  obtain ⟨_, w9x, m4, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  obtain ⟨rfl, ew⟩ := acc_ok.mp m4
  subst w9x
  rw [acc2 4 (by simp; omega)] at h
  obtain ⟨f, wff, ff, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  obtain ⟨rfl, ew⟩ := feed ff
  subst wff
  obtain ⟨_, w10x, m5, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  have z := reads m5
  subst w10x
  obtain ⟨_, w11x, q, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  have z := reads q
  subst w11x
  obtain ⟨_, w12x, q, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  have z := reads q
  subst w12x
  obtain ⟨now, w13x, q, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  obtain ⟨rfl, ew⟩ := load64_ok.mp q
  subst w13x
  obtain ⟨since, w14x, q, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  obtain ⟨rfl, ew⟩ := load64_ok.mp q
  subst w14x
  obtain ⟨quiet, _, q, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  have interrupted : ∀ w : SvmState, publicationInterrupted (a 4 + 88) clock w =
      .ok (outage (w.readU8 (a 4 + 88 + Ref.hasHistory)).toUInt64 (w.readU64 (clock + 0)) (w.readU64 (a 4 + 88 + Ref.postedSlot))
        (w.readU8 (a 4 + 88 + Ref.armed)).toUInt64 (w.readU64 (a 4 + 88 + Ref.candPostedSlot))) w := fun _ => rfl
  rw [interrupted] at q
  cases q
  obtain ⟨there, w15x, q, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  have z := reads q
  subst w15x
  have found : there = qCancel s r (a 3) (a 4) := by
    have same : roundExists (a 3 + 88) (a 4 + 88) (r + 88) t2 = .ok (qCancel t2 r (a 3) (a 4)) t2 := by
      unfold roundExists qCancel
      simp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64, loadU8, Pure.pure]
      split <;> rename_i c <;> simp [c, SolanaM.pure, SolanaM.bind, rawLoadU8, rawLoadU64]
    rw [same] at q
    cases q
    unfold qCancel
    rw [above_data ab ap (o := Price.postedSlot) (by decide), above_data ab ap (o := Price.publishTime) (by decide),
      above_data ab ar (o := Req.requestSlot) (by decide), above_data ab ar (o := Req.requestTime) (by decide),
      above_record ab af (o := Ref.hasHistory) (by decide), above_data ab af (o := Ref.postedSlot) (by decide),
      above_data ab af (o := Ref.time) (by decide), above_data ab af (o := Ref.price) (by decide),
      above_record ab af (o := Ref.unit) (by decide), above_record ab ap (o := Price.unit) (by decide)]
  subst found
  obtain ⟨armed, _, q, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  have limit : ∀ w : SvmState, limitIsArmed (a 4 + 88) clock w =
      .ok (limitArmed (w.readU8 (a 4 + 88 + Ref.armed)).toUInt64 (w.readU64 (a 4 + 88 + Ref.armedAt)) (w.readU64 (clock + 32))) w := fun _ => rfl
  rw [limit] at q
  cases q
  obtain ⟨code, -⟩ := require_ok.mp h
  have code := eq_of_beq code
  rw [cslot, ctime, above_data ab ar (o := Req.requestSlot) (by decide), above_record ab af (o := Ref.hasHistory) (by decide),
    above_data ab af (o := Ref.postedSlot) (by decide), above_record ab af (o := Ref.armed) (by decide),
    above_data ab af (o := Ref.candPostedSlot) (by decide), above_data ab af (o := Ref.armedAt) (by decide)] at code
  change cancelCode true (qCancel s r (a 3) (a 4)) (outageAt s (a 4)) owner (armedAt s (a 4)) (ageNow s r) = 0 at code
  have row := (LpModel.cancel_permitted ..).mp code
  have yes : (statusOf s (a 2) == 0) = true := by simp [active]
  rw [yes]
  rcases row with ⟨x, -⟩ | ⟨-, x⟩ | ⟨-, x⟩
  · cases x
  · exact .inr (.inl ⟨rfl, x⟩)
  · exact .inr (.inr ⟨rfl, x⟩)

/-! ### A run of the handler, up to the delivery -/

/-- The request at `r` is a redemption that may lock shares, so it reserved a lot. -/
def Reserved (s : SvmState) (r : UInt64) : Prop := s.readU8 (r + 88 + Req.kind) = 1 ∧ (s.readU8 (r + 88 + Req.flags)).toUInt64 &&& flagNoLock = 0

/-- `lot` is the lot that the request at `r` reserved: of this program, of this pool and user, with the request's nonce,
    and **it records no shares**. -/
structure ItsLot (s : SvmState) (lot pool r program : UInt64) : Prop where
  owned : readPubkey s (lot + 40) = readPubkey s program
  size : s.readU64 (lot + 80) = lotSize
  mark : s.readU64 (lot + 88) = lotMagic
  noShares : s.readU64 (lot + 88 + Lot.lock) = 0
  nonce : s.readU64 (lot + 88 + Lot.start) = (s.readU32 (r + 88 + Req.nonce)).toUInt64
  pool_ : readPubkey s (lot + 88 + Lot.pool) = readPubkey s (pool + 8)
  holder : readPubkey s (lot + 88 + Lot.holder) = readPubkey s (r + 88 + Req.user)

theorem lot_facts {lot pool r program : UInt64} {u : Unit} {s t : SvmState} (h : reservedLot lot pool (r + 88) program s = .ok u t) :
    ItsLot s lot pool r program := by
  have d : AccountView.dataPtr lot = lot + 88 := rfl
  have o : AccountView.ownerPtr lot = lot + 40 := rfl
  steps [reservedLot, lotSeeds, key_ok] at h
  rw [d, o] at h
  obtain ⟨owner, size, marked, number, start, rest⟩ := h
  rw [Bool.and_eq_true] at marked
  obtain ⟨pool', holder, -⟩ := rest
  refine ⟨of_decide_eq_true owner, eq_of_beq size, eq_of_beq marked.1, eq_of_beq marked.2, eq_of_beq start, pool'.symm, of_decide_eq_true holder⟩

/-- The three accounts that the check of a cancellation reads are those that the pool binds. -/
theorem bound_ok {arr program count p : UInt64} {s t : SvmState} {n : Nat} (h : checkCancelAccounts arr program count s = .ok p t)
    (i : Input s arr n) (big : 10 < n) (room : 184 ≤ s.stackSp.toNat) :
    let a := fun j : UInt64 => s.readU64 (arr + 8 * j)
    readPubkey s (a 2 + 8) = readPubkey s (a 1 + 88 + Pool.market) ∧ readPubkey s (a 3 + 8) = readPubkey s (a 1 + 88 + Pool.feed) ∧
      readPubkey s (a 4 + 8) = readPubkey s (a 1 + 88 + Pool.mintRef) := by
  intro a
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have fin (h : (do
      let p ← lpPool (← acc arr 1) program
      requireKey (← acc arr 2) (p + Pool.market) errPosition
      requireKey (← acc arr 3) (p + Pool.feed) errPosition
      requireKey (← acc arr 4) (p + Pool.mintRef) errPosition
      requireTokenProgram (← acc arr 10)
      return p : SolanaM Ptr) s = .ok p t) :
      readPubkey s (a 2 + 8) = readPubkey s (a 1 + 88 + Pool.market) ∧ readPubkey s (a 3 + 8) = readPubkey s (a 1 + 88 + Pool.feed) ∧
        readPubkey s (a 4 + 8) = readPubkey s (a 1 + 88 + Pool.mintRef) := by
    obtain ⟨_, w16x, q, h'⟩ := bind_ok.mp h
    clear h; revert h'; intro h
    obtain ⟨rfl, ew⟩ := acc_ok.mp q
    subst w16x
    obtain ⟨v, s1, pl, h'⟩ := bind_ok.mp h
    clear h; revert h'; intro h
    obtain ⟨rfl, us, -⟩ := pool_ok pl room
    have same (j : UInt64) (l : j.toNat < n) : s1.readU64 (arr + 8 * j) = a j := i.same us.ran j l
    have k {j : UInt64} {o : UInt64} (l : j.toNat < n) (lo' : o.toNat ≤ 4000) :
        readPubkey s1 (a j + 88 + o) = readPubkey s (a j + 88 + o) := by
      have aj : Account (a j) := i.acc j l
      have big' : (a j).toNat < 2 ^ 62 := aj.2
      have e : (a j + 88 + o).toNat = (a j).toNat + 88 + o.toNat := data_word aj (by omega)
      exact key_same (by omega) fun x y _ => us.mem x (by have := aj.1; omega)
    have key {j : UInt64} (l : j.toNat < n) : readPubkey s1 (a j + 8) = readPubkey s (a j + 8) :=
      above_key (s := s) (t := s1) (fun x y => us.mem x (by omega)) (i.acc j l) (o := 8) (by decide)
    obtain ⟨_, w17x, q, h'⟩ := bind_ok.mp h
    clear h; revert h'; intro h
    obtain ⟨rfl, ew⟩ := acc_ok.mp q
    subst w17x
    rw [same 2 (by simp; omega)] at h
    obtain ⟨_, w18x, q, h'⟩ := bind_ok.mp h
    clear h; revert h'; intro h
    obtain ⟨k2, ew⟩ := key_ok.mp q
    subst w18x
    obtain ⟨_, w19x, q, h'⟩ := bind_ok.mp h
    clear h; revert h'; intro h
    obtain ⟨rfl, ew⟩ := acc_ok.mp q
    subst w19x
    rw [same 3 (by simp; omega)] at h
    obtain ⟨_, w20x, q, h'⟩ := bind_ok.mp h
    clear h; revert h'; intro h
    obtain ⟨k3, ew⟩ := key_ok.mp q
    subst w20x
    obtain ⟨_, w21x, q, h'⟩ := bind_ok.mp h
    clear h; revert h'; intro h
    obtain ⟨rfl, ew⟩ := acc_ok.mp q
    subst w21x
    rw [same 4 (by simp; omega)] at h
    obtain ⟨_, _, q, -⟩ := bind_ok.mp h
    obtain ⟨k4, -⟩ := key_ok.mp q
    have one : (1 : UInt64).toNat < n := by simp; omega
    exact ⟨(key (by simp; omega)).symm.trans (k2.trans (k one (by decide))),
      (key (by simp; omega)).symm.trans (k3.trans (k one (by decide))),
      (key (by simp; omega)).symm.trans (k4.trans (k one (by decide)))⟩
  unfold checkCancelAccounts at h
  simp only [bind_ok, acc_ok, signed_ok, writes_iff, and_assoc, exists_and_left, exists_eq_left] at h
  obtain ⟨-, -, -, -, -, -, _, _, _, _, _, _, h⟩ := h
  refine fin ?_
  split at h
  · obtain ⟨_, _, a1, h1⟩ := bind_ok.mp h
    obtain ⟨rfl, -⟩ := acc_ok.mp a1
    rw [reads a1] at h1
    obtain ⟨_, _, a2, h2⟩ := bind_ok.mp h1
    rw [writes_ok a2] at h2
    exact h2
  · exact h

/-- What a successful run has found, and where it is when the asset goes back: `t` is the state at the delivery. -/
structure Reached (s t : SvmState) (program count : UInt64) (arr way : UInt64) (x : Unit) (v : SvmState) : Prop where
  signed : s.readU8 (s.readU64 (arr + 8 * 0) + 1) ≠ 0
  bound : IsPool s (s.readU64 (arr + 8 * 1)) program ∧ IsRequest s (s.readU64 (arr + 8 * 5)) (s.readU64 (arr + 8 * 1)) program ∧
    (s.readU8 (s.readU64 (arr + 8 * 5) + 88 + Req.state)).toUInt64 = statePending
  feeds : readPubkey s (s.readU64 (arr + 8 * 2) + 8) = readPubkey s (s.readU64 (arr + 8 * 1) + 88 + Pool.market) ∧
    readPubkey s (s.readU64 (arr + 8 * 3) + 8) = readPubkey s (s.readU64 (arr + 8 * 1) + 88 + Pool.feed) ∧
    readPubkey s (s.readU64 (arr + 8 * 4) + 8) = readPubkey s (s.readU64 (arr + 8 * 1) + 88 + Pool.mintRef)
  owner : readPubkey s (s.readU64 (arr + 8 * 6) + 8) = readPubkey s (s.readU64 (arr + 8 * 5) + 88 + Req.user)
  token : readPubkey s (s.readU64 (arr + 8 * 10) + 8) = tokenProgram
  lot : Reserved s (s.readU64 (arr + 8 * 5)) → count = 12 ∧ ItsLot s (s.readU64 (arr + 8 * 11)) (s.readU64 (arr + 8 * 1)) (s.readU64 (arr + 8 * 5)) program
  permitted : Permitted (statusOf s (s.readU64 (arr + 8 * 2)) == 0)
    (qCancel s (s.readU64 (arr + 8 * 5)) (s.readU64 (arr + 8 * 3)) (s.readU64 (arr + 8 * 4))) (outageAt s (s.readU64 (arr + 8 * 4)))
    (decide (readPubkey s (s.readU64 (arr + 8 * 0) + 8) = readPubkey s (s.readU64 (arr + 8 * 5) + 88 + Req.user)))
    (armedAt s (s.readU64 (arr + 8 * 4))) (ageNow s (s.readU64 (arr + 8 * 5))).toNat
  here : Uses 1024 s t
  handler : t.cpiHandler = s.cpiHandler
  plain : ¬ Reserved s (s.readU64 (arr + 8 * 5)) → count = 11
  party : Party t way (s.readU64 (arr + 8 * 10)) (s.readU64 (arr + 8 * 1)) (s.readU64 (arr + 8 * 6)) (s.readU64 (arr + 8 * 5)) (s.readU64 (arr + 8 * 11))
  delivered : giveAssetBack way (s.readU64 (arr + 8 * 7)) (s.readU64 (arr + 8 * 8)) (s.readU64 (arr + 8 * 9)) t = .ok x v

/-- **Every successful `cancelLpRequest`** passed a row of the table, and ends in `giveAssetBack` from a state that differs
    from the one before the instruction in the stack alone. -/
theorem reached {arr program count : UInt64} {s v : SvmState} {x : Unit} (h : cancelLpRequest arr program count s = .ok x v)
    (i : Input s arr 12) (own : Near s program) (room : 2048 ≤ s.stackSp.toNat) : ∃ way t, Reached s t program count arr way x v := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have in' (k : UInt64) (l : k.toNat < 12) : Account (s.readU64 (arr + 8 * k)) := i.acc k l
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have n0 := near (in' 0 (by decide)) top; have n1 := near (in' 1 (by decide)) top; have n5 := near (in' 5 (by decide)) top
  have n6 := near (in' 6 (by decide)) top; have n10 := near (in' 10 (by decide)) top
  unfold cancelLpRequest at h
  obtain ⟨p, t1, k1, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  have c1 := Timeless.keeps (f := checkCancelAccounts arr program count) _ _ _ k1
  have g1 := handler_ok k1
  have feeds := bound_ok k1 i (by decide) (by omega)
  obtain ⟨rfl, u1, signed, isPool, tok⟩ := caller_ok k1 i (by decide) (by omega)
  have q1 := u1.room
  obtain ⟨_, w22x, q, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  obtain ⟨rfl, ew⟩ := acc_ok.mp q
  subst w22x
  obtain ⟨_, w23x, q, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  obtain ⟨rfl, ew⟩ := acc_ok.mp q
  subst w23x
  rw [i.same u1.ran 1 (by decide), i.same u1.ran 5 (by decide)] at h
  obtain ⟨r, t2, k2, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  have c2 := Timeless.keeps (f := lpRequest _ _ _) _ _ _ k2
  have g2 := handler_ok k2
  obtain ⟨rfl, u2, isReq⟩ := request_ok k2 (by omega)
  have u := u1.trans u2
  have q := u.room; have q' := u.low
  obtain ⟨st, w24x, q2, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  obtain ⟨rfl, ew⟩ := load8_ok.mp q2
  subst w24x
  obtain ⟨_, w25x, q2, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  obtain ⟨pend, ew⟩ := require_ok.mp q2
  subst w25x
  obtain ⟨lotted, w26x, q2, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  have z := reads q2
  subst w26x
  have isLotted : lotted = true ↔ Reserved s (s.readU64 (arr + 8 * 5)) := by
    unfold hasLot at q2
    obtain ⟨k, w27x, a1, a2⟩ := bind_ok.mp q2
    obtain ⟨rfl, ew⟩ := load8_ok.mp a1
    subst w27x
    obtain ⟨fl, w28x, a3, a4⟩ := bind_ok.mp a2
    obtain ⟨rfl, ew⟩ := load8_ok.mp a3
    subst w28x
    rw [(pure_ok.mp a4).1]
    unfold Reserved
    rw [u.byte n5.2 (o := Req.kind) (by decide), u.byte n5.2 (o := Req.flags) (by decide), Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  obtain ⟨_, w29x, q2, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  obtain ⟨counted, ew⟩ := require_ok.mp q2
  subst w29x
  obtain ⟨_, w30x, q2, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  obtain ⟨rfl, ew⟩ := acc_ok.mp q2
  subst w30x
  rw [i.same u.ran 6 (by decide)] at h
  obtain ⟨_, w31x, q2, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  obtain ⟨user, ew⟩ := key_ok.mp q2
  subst w31x
  obtain ⟨_, t3, k3, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  have c3 := Timeless.keeps (f := checkCancelAsset _ _ _) _ _ _ k3
  have g3 := handler_ok k3
  have z := (kind_ok k3).1
  subst z
  obtain ⟨way, s0, al, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  have c4 := Timeless.keeps (f := stackAlloc _) _ _ _ al
  have g4 := handler_ok al
  obtain ⟨low, sp, v0, v1, v2, v3, v4, v5, w1, w2, w3, w4, w5⟩ := filled (a := s.readU64 (arr + 8 * 10)) (b := s.readU64 (arr + 8 * 1))
    (c := s.readU64 (arr + 8 * 6)) (d := s.readU64 (arr + 8 * 5)) (e := s.readU64 (arr + 8 * 11)) al (by omega)
  obtain ⟨_, w32x, q2, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  obtain ⟨rfl, ew⟩ := acc_ok.mp q2
  subst w32x
  rw [i.same (u.trans v0).ran 10 (by decide)] at h
  obtain ⟨_, _, st, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  have c5 := Timeless.keeps (f := storeU64 _ _ _) _ _ _ st
  have g5 := handler_ok st
  obtain rfl := store64_ok.mp st
  obtain ⟨_, _, st, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  have c6 := Timeless.keeps (f := storeU64 _ _ _) _ _ _ st
  have g6 := handler_ok st
  obtain rfl := store64_ok.mp st
  obtain ⟨_, w33x, q2, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  obtain ⟨rfl, ew⟩ := acc_ok.mp q2
  subst w33x
  rw [i.same (u.trans v2).ran 6 (by decide)] at h
  obtain ⟨_, _, st, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  have c7 := Timeless.keeps (f := storeU64 _ _ _) _ _ _ st
  have g7 := handler_ok st
  obtain rfl := store64_ok.mp st
  obtain ⟨_, _, st, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  have c8 := Timeless.keeps (f := storeU64 _ _ _) _ _ _ st
  have g8 := handler_ok st
  obtain rfl := store64_ok.mp st
  obtain ⟨_, w34x, q2, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  obtain ⟨rfl, ew⟩ := acc_ok.mp q2
  subst w34x
  rw [i.same (u.trans v4).ran 11 (by decide)] at h
  obtain ⟨_, t5, st, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  have c9 := Timeless.keeps (f := storeU64 _ _ _) _ _ _ st
  have g9 := handler_ok st
  have e5 := store64_ok.mp st
  clear st
  have u5 := u.trans v5
  rw [← e5] at u5
  have party : Party t5 way (s.readU64 (arr + 8 * 10)) (s.readU64 (arr + 8 * 1)) (s.readU64 (arr + 8 * 6)) (s.readU64 (arr + 8 * 5))
      (s.readU64 (arr + 8 * 11)) := by
    rw [e5]
    exact ⟨Nat.le_of_eq (congrArg UInt64.toNat sp), by omega, ⟨w1, w2, w3, w4, w5⟩,
      ⟨in' 1 (by decide), in' 6 (by decide), in' 5 (by decide), in' 11 (by decide)⟩, i.apart 11 5 (by decide) (by decide),
      i.apart 5 6 (by decide) (by decide), i.apart 11 6 (by decide) (by decide)⟩
  have hz : t5.cpiHandler = s.cpiHandler :=
    g9.trans (g8.trans (g7.trans (g6.trans (g5.trans (g4.trans (g3.trans (g2.trans g1)))))))
  have clock5 : t5.slot = s.slot ∧ t5.unixTimestamp = s.unixTimestamp :=
    ⟨c9.1.trans (c8.1.trans (c7.1.trans (c6.1.trans (c5.1.trans (c4.1.trans (c3.1.trans (c2.1.trans c1.1))))))),
      c9.2.trans (c8.2.trans (c7.2.trans (c6.2.trans (c5.2.trans (c4.2.trans (c3.2.trans (c2.2.trans c1.2)))))))⟩
  clear e5 w1 w2 w3 w4 w5 v0 v1 v2 v3 v4 v5 sp
  have last {k : Nat} {t6 : SvmState} (z : Uses k s t6) (kb : k ≤ 900) (pt : Party t6 way (s.readU64 (arr + 8 * 10)) (s.readU64 (arr + 8 * 1))
        (s.readU64 (arr + 8 * 6)) (s.readU64 (arr + 8 * 5)) (s.readU64 (arr + 8 * 11)))
      (clk : t6.slot = s.slot ∧ t6.unixTimestamp = s.unixTimestamp)
      (lotOk : Reserved s (s.readU64 (arr + 8 * 5)) → count = 12 ∧
        ItsLot s (s.readU64 (arr + 8 * 11)) (s.readU64 (arr + 8 * 1)) (s.readU64 (arr + 8 * 5)) program)
      (plain : ¬ Reserved s (s.readU64 (arr + 8 * 5)) → count = 11) (g : t6.cpiHandler = s.cpiHandler)
      (h : (do
        let byOwner ← pubkeyEq (← keyAt arr 0) (s.readU64 (arr + 8 * 5) + 88 + Req.user)
        checkCancellation arr (s.readU64 (arr + 8 * 5) + 88) byOwner
        returnCancelled arr way (s.readU64 (arr + 8 * 5) + 88) byOwner) t6 = .ok x v) : ∃ way t, Reached s t program count arr way x v := by
    have z1 := z.room; have z2 := z.low
    obtain ⟨_, _, k0, h'⟩ := bind_ok.mp h
    clear h; revert h'; intro h
    have m0 := handler_ok k0
    steps [keyAt, acc_ok] at k0
    obtain ⟨rfl, rfl⟩ := k0
    obtain ⟨byOwner, t7, k1, h'⟩ := bind_ok.mp h
    clear h; revert h'; intro h
    have m1 := handler_ok k1
    obtain ⟨b, rfl⟩ := (pubkeyEq_ok_iff ..).mp k1
    rw [i.same z.ran 0 (by decide)] at b
    change byOwner = decide (readPubkey _ (s.readU64 (arr + 8 * 0) + 8) = _) at b
    rw [z.name n0.1 (by decide), z.name n5.2 (by decide)] at b
    obtain ⟨_, t8, k2, h'⟩ := bind_ok.mp h
    clear h; revert h'; intro h
    have y := allowed_ok k2 (by omega)
    have m2 := handler_ok k2
    have gy := m2.trans (m1.trans (m0.trans g))
    have perm := check_permits (r := s.readU64 (arr + 8 * 5)) k2 i (by decide) z clk.1 clk.2 (in' 5 (by decide)) (by omega) top
    have zy := z.trans y
    have pt' := pt.keep y.ran
    unfold returnCancelled at h
    obtain ⟨_, w35x, q, h'⟩ := bind_ok.mp h
    clear h; revert h'; intro h
    obtain ⟨rfl, ew⟩ := acc_ok.mp q
    subst w35x
    obtain ⟨_, w36x, q, h'⟩ := bind_ok.mp h
    clear h; revert h'; intro h
    obtain ⟨rfl, ew⟩ := acc_ok.mp q
    subst w36x
    rw [i.same zy.ran 8 (by decide), i.same zy.ran 9 (by decide)] at h
    have done {j : Nat} {t9 : SvmState} (z9 : Uses j s t9) (jb : j ≤ 1024) (g9' : t9.cpiHandler = s.cpiHandler) (pt9 : Party t9 way (s.readU64 (arr + 8 * 10)) (s.readU64 (arr + 8 * 1))
          (s.readU64 (arr + 8 * 6)) (s.readU64 (arr + 8 * 5)) (s.readU64 (arr + 8 * 11)))
        (h : giveAssetBack way (s.readU64 (arr + 8 * 7)) (s.readU64 (arr + 8 * 8)) (s.readU64 (arr + 8 * 9)) t9 = .ok x v) :
        ∃ way t, Reached s t program count arr way x v :=
      ⟨way, t9, signed, ⟨isPool, isReq.same u1 n5 n1 own, by rw [← u.byte n5.2 (by decide)]; exact eq_of_beq pend⟩, feeds,
        (u.name n6.1 (by decide)).symm.trans (user.trans (u.name n5.2 (by decide))), (u1.name n10.1 (by decide)).symm.trans tok,
        lotOk, b ▸ perm, z9.more jb, g9', plain, pt9, h⟩
    split at h
    · obtain ⟨_, _, k3, h'⟩ := bind_ok.mp h
      clear h; revert h'; intro h
      steps [keyAt, acc_ok] at k3
      obtain ⟨rfl, rfl⟩ := k3
      obtain ⟨ok, _, k4, h'⟩ := bind_ok.mp h
      clear h; revert h'; intro h
      obtain ⟨rfl, -⟩ := usable_ok k4
      obtain ⟨_, w37x, q, h'⟩ := bind_ok.mp h
      clear h; revert h'; intro h
      obtain ⟨-, ew⟩ := require_ok.mp q
      subst w37x
      obtain ⟨_, w38x, q, h'⟩ := bind_ok.mp h
      clear h; revert h'; intro h
      obtain ⟨rfl, ew⟩ := acc_ok.mp q
      subst w38x
      rw [i.same zy.ran 7 (by decide)] at h
      exact done zy (by omega) gy pt' h
    · obtain ⟨_, wk, q, h'⟩ := bind_ok.mp h
      clear h; revert h'; intro h
      obtain ⟨-, ew⟩ := load8_ok.mp q
      subst wk
      obtain ⟨_, w39x, q, h'⟩ := bind_ok.mp h
      clear h; revert h'; intro h
      obtain ⟨-, ew⟩ := key_ok.mp q
      subst w39x
      obtain ⟨_, w40x, q, h'⟩ := bind_ok.mp h
      clear h; revert h'; intro h
      obtain ⟨rfl, ew⟩ := acc_ok.mp q
      subst w40x
      rw [i.same zy.ran 7 (by decide)] at h
      exact done zy (by omega) gy pt' h
  split at h
  · rename_i yes
    obtain ⟨_, w41x, q2, h'⟩ := bind_ok.mp h
    clear h; revert h'; intro h
    obtain ⟨rfl, ew⟩ := acc_ok.mp q2
    subst w41x
    rw [i.same u5.ran 11 (by decide)] at h
    obtain ⟨_, t6, k6, h'⟩ := bind_ok.mp h
    clear h; revert h'; intro h
    have c10 := Timeless.keeps (f := reservedLot _ _ _ _) _ _ _ k6
    have y := reserved_ok k6 (by have := u5.room; omega)
    have twelve : count = 12 := by
      rw [ite_eq_left yes] at counted
      exact eq_of_beq counted
    have mine : ItsLot s (s.readU64 (arr + 8 * 11)) (s.readU64 (arr + 8 * 1)) (s.readU64 (arr + 8 * 5)) program := by
      have al := in' 11 (by decide)
      have nl := near al top
      have f := lot_facts k6
      have ab : Above s t5 := fun a l => u5.mem a (by omega)
      have ar := in' 5 (by decide); have ap := in' 1 (by decide)
      have key32 (o : UInt64) (l : o.toNat ≤ 4000) {y : UInt64} (ay : Account y) : readPubkey t5 (y + 88 + o) = readPubkey s (y + 88 + o) := by
        have e : (y + 88 + o).toNat = y.toNat + 88 + o.toNat := data_word ay (by omega)
        have := ay.2
        exact key_same (by omega) fun a a1 _ => ab a (by have := ay.1; omega)
      have nonce : t5.readU32 (s.readU64 (arr + 8 * 5) + 88 + Req.nonce) = s.readU32 (s.readU64 (arr + 8 * 5) + 88 + Req.nonce) :=
        above_u32 ab ar (by decide)
      have prog := u5.name (o := 0) own (by decide)
      rw [UInt64.add_zero] at prog
      exact ⟨(u5.name nl.1 (by decide)).symm.trans (f.owned.trans prog),
        (above_word ab al (o := 80) (by decide)).symm.trans f.size, (above_word ab al (o := 88) (by decide)).symm.trans f.mark,
        (above_data ab al (o := Lot.lock) (by decide)).symm.trans f.noShares,
        (above_data ab al (o := Lot.start) (by decide)).symm.trans (f.nonce.trans (congrArg UInt32.toUInt64 nonce)),
        (key32 Lot.pool (by decide) al).symm.trans (f.pool_.trans (above_key ab ap (o := 8) (by decide))),
        (key32 Lot.holder (by decide) al).symm.trans (f.holder.trans (key32 Req.user (by decide) ar))⟩
    exact last (u5.trans y) (by omega) (party.keep y.ran) ⟨c10.1.trans clock5.1, c10.2.trans clock5.2⟩ (fun _ => ⟨twelve, mine⟩) (fun no => absurd (isLotted.mp yes) no)
      ((handler_ok k6).trans hz) h
  · rename_i no
    have eleven : count = 11 := by
      rw [ite_eq_right no] at counted
      exact eq_of_beq counted
    exact last u5 (by omega) party clock5 (fun r => absurd (isLotted.mpr r) no) (fun _ => eleven) hz h

/-! ### What the delivery leaves in the pool and in the lot -/

/-- The four counters of the pool that the end of a request writes. -/
structure Counters where
  pendingQuote : UInt64
  pendingShares : UInt64
  owedQuote : UInt64
  owedShares : UInt64

def countersOf (s : SvmState) (pool : UInt64) : Counters :=
  ⟨s.readU64 (pool + 88 + Pool.pendingDepositQuote), s.readU64 (pool + 88 + Pool.pendingRedeemShares),
    s.readU64 (pool + 88 + Pool.owedQuote), s.readU64 (pool + 88 + Pool.owedShares)⟩

/-- The counters after a request of `amount` ended with `owedQ` and `owedS` left in the escrows: the pending counter of its
    kind fell by the amount, the other one is as it was, and the owed counters rose by what stays, without wrapping. -/
structure Counted (before after : Counters) (deposit : Bool) (amount owedQ owedS : UInt64) : Prop where
  held : amount.toNat ≤ (if deposit then before.pendingQuote else before.pendingShares).toNat
  pendingQuote : after.pendingQuote = if deposit then before.pendingQuote - amount else before.pendingQuote
  pendingShares : after.pendingShares = if deposit then before.pendingShares else before.pendingShares - amount
  owedQuote : after.owedQuote.toNat = before.owedQuote.toNat + owedQ.toNat
  owedShares : after.owedShares.toNat = before.owedShares.toNat + owedS.toNat

theorem record_counts {way q h token pool owner request lot : UInt64} {u : Unit} {s t : SvmState} (e : recordEnd way q h s = .ok u t)
    (p : Party s way token pool owner request lot) (apart : request.toNat + extent ≤ pool.toNat ∨ pool.toNat + extent ≤ request.toNat) :
    Counted (countersOf s pool) (countersOf t pool) (s.readU8 (request + 88 + Req.kind) == 0) (s.readU64 (request + 88 + Req.amount)) q h := by
  have ap := p.accounts.1; have ar := p.accounts.2.2.1
  have x : extent = 10328 := rfl
  have pb := ap.2; have rb := ar.2
  have field (o : UInt64) (l : o.toNat ≤ 1000) : (pool + 88 + o).toNat = pool.toNat + 88 + o.toNat := data_word ap (by omega)
  have other (y : SvmState) (o o' v : UInt64) (l : o.toNat ≤ 1000) (l' : o'.toNat ≤ 1000) (d : o.toNat + 8 ≤ o'.toNat ∨ o'.toNat + 8 ≤ o.toNat) :
      (y.writeU64 (pool + 88 + o) v).readU64 (pool + 88 + o') = y.readU64 (pool + 88 + o') := by
    have a := field o l; have b := field o' l'
    exact (wrote64 y (p := pool + 88 + o) (by omega)).r64 (by omega) (by omega)
  have request' (y : SvmState) (o v o' : UInt64) (l : o.toNat ≤ 1000) (l' : o'.toNat ≤ 200) :
      (y.writeU64 (pool + 88 + o) v).readU64 (request + 88 + o') = y.readU64 (request + 88 + o') := by
    have a := field o l
    have b : (request + 88 + o').toNat = request.toNat + 88 + o'.toNat := data_word ar (by omega)
    exact (wrote64 y (p := pool + 88 + o) (by omega)).r64 (by omega) (by omega)
  have kind' (y : SvmState) (o v : UInt64) (l : o.toNat ≤ 1000) :
      (y.writeU64 (pool + 88 + o) v).readU8 (request + 88 + Req.kind) = y.readU8 (request + 88 + Req.kind) := by
    have a := field o l
    have b : (request + 88 + Req.kind).toNat = request.toNat + 88 + 9 := data_word ar (by decide)
    exact (wrote64 y (p := pool + 88 + o) (by omega)).mem _ (by omega)
  unfold recordEnd at e
  obtain ⟨_, _, a1, e1⟩ := bind_ok.mp e
  obtain ⟨rfl, k1⟩ := load64_ok.mp a1
  rw [k1] at e1
  obtain ⟨_, _, a2, e2⟩ := bind_ok.mp e1
  obtain ⟨rfl, k2⟩ := load64_ok.mp a2
  rw [k2, p.words.2.1, p.words.2.2.2.1] at e2
  obtain ⟨_, t1, r1, e3⟩ := bind_ok.mp e2
  obtain ⟨_, t2, r2, e4⟩ := bind_ok.mp e3
  obtain ⟨am, w42x, a3, e5⟩ := bind_ok.mp e4
  obtain ⟨rfl, ew⟩ := load64_ok.mp a3
  subst w42x
  obtain ⟨kd, w43x, a4, e6⟩ := bind_ok.mp e5
  obtain ⟨rfl, ew⟩ := load8_ok.mp a4
  subst w43x
  have dp' : AccountView.dataPtr pool = pool + 88 := rfl
  rw [dp'] at r1 r2
  obtain ⟨fits1, w1⟩ := PerpUpG0003.LpRequests.raise_fits r1
  obtain ⟨fits2, w2⟩ := PerpUpG0003.LpRequests.raise_fits r2
  have amount : t2.readU64 (request + 88 + Req.amount) = s.readU64 (request + 88 + Req.amount) := by
    rw [w2, request' _ _ _ _ (by decide) (by decide), w1, request' _ _ _ _ (by decide) (by decide)]
  have kind : t2.readU8 (request + 88 + Req.kind) = s.readU8 (request + 88 + Req.kind) := by
    rw [w2, kind' _ _ _ (by decide), w1, kind' _ _ _ (by decide)]
  have share : t1.readU64 (pool + 88 + Pool.owedShares) = s.readU64 (pool + 88 + Pool.owedShares) := by
    rw [w1]; exact other _ _ _ _ (by decide) (by decide) (by decide)
  rw [share] at fits2
  have c2 : countersOf t2 pool = ⟨(countersOf s pool).pendingQuote, (countersOf s pool).pendingShares,
      (countersOf s pool).owedQuote + q, (countersOf s pool).owedShares + h⟩ := by
    unfold countersOf
    rw [w2, share, w1]
    simp only [Counters.mk.injEq]
    refine ⟨?_, ?_, ?_, SvmState.readU64_writeU64_same ..⟩
    · rw [other _ _ _ _ (by decide) (by decide) (by decide), other _ _ _ _ (by decide) (by decide) (by decide)]
    · rw [other _ _ _ _ (by decide) (by decide) (by decide), other _ _ _ _ (by decide) (by decide) (by decide)]
    · rw [other _ _ _ _ (by decide) (by decide) (by decide)]; exact SvmState.readU64_writeU64_same ..
  have dp : AccountView.dataPtr request = request + 88 := rfl
  rw [dp, kind, amount] at e6
  -- one pending counter falls
  have fall : ∃ t3, Counted (countersOf s pool) (countersOf t3 pool) (s.readU8 (request + 88 + Req.kind) == 0)
        (s.readU64 (request + 88 + Req.amount)) q h ∧ (if (q != 0 || h != 0) = true then do
          storeU8 (request + 88) Req.state stateCollectible.toUInt8
          storeU64 (request + 88) Req.owedQuote q
          storeU64 (request + 88) Req.owedShares h
          else pure () : SolanaM Unit) t3 = .ok u t := by
    have c2q := congrArg Counters.pendingQuote c2
    have c2s := congrArg Counters.pendingShares c2
    have c2oq := congrArg Counters.owedQuote c2
    have c2os := congrArg Counters.owedShares c2
    simp only [countersOf] at c2q c2s c2oq c2os
    split at e6
    · rename_i k
      obtain ⟨_, t3, r3, e7⟩ := bind_ok.mp e6
      obtain ⟨le, w3⟩ := lower_ok r3
      refine ⟨t3, ?_, e7⟩
      have dpp : AccountView.dataPtr pool = pool + 88 := rfl
      rw [dpp, c2q] at le w3
      refine ⟨by simp only [k, ite_true]; exact UInt64.le_iff_toNat_le.mp le, ?_, ?_, ?_, ?_⟩ <;> simp only [countersOf, k, ite_true] <;> rw [w3]
      · exact SvmState.readU64_writeU64_same ..
      · rw [other _ _ _ _ (by decide) (by decide) (by decide)]; exact c2s
      · rw [other _ _ _ _ (by decide) (by decide) (by decide)]; rw [c2oq]; exact fits1
      · rw [other _ _ _ _ (by decide) (by decide) (by decide)]; rw [c2os]; exact fits2
    · rename_i k
      obtain ⟨_, t3, r3, e7⟩ := bind_ok.mp e6
      obtain ⟨le, w3⟩ := lower_ok r3
      refine ⟨t3, ?_, e7⟩
      have dpp : AccountView.dataPtr pool = pool + 88 := rfl
      rw [dpp, c2s] at le w3
      have k' : (s.readU8 (request + 88 + Req.kind) == 0) = false := by simpa using k
      refine ⟨by simp only [k', Bool.false_eq_true, ite_false]; exact UInt64.le_iff_toNat_le.mp le, ?_, ?_, ?_, ?_⟩ <;>
        simp only [countersOf, k', Bool.false_eq_true, ite_false] <;> rw [w3]
      · rw [other _ _ _ _ (by decide) (by decide) (by decide)]; exact c2q
      · exact SvmState.readU64_writeU64_same ..
      · rw [other _ _ _ _ (by decide) (by decide) (by decide)]; rw [c2oq]; exact fits1
      · rw [other _ _ _ _ (by decide) (by decide) (by decide)]; rw [c2os]; exact fits2
  obtain ⟨t3, counted, e⟩ := fall
  have same : countersOf t pool = countersOf t3 pool := by
    split at e
    · steps [bind_ok] at e
      subst e
      have keep (y : SvmState) (o v o' : UInt64) (l : o.toNat ≤ 192) (l' : o'.toNat ≤ 1000) :
          (y.writeU64 (request + 88 + o) v).readU64 (pool + 88 + o') = y.readU64 (pool + 88 + o') := by
        have a : (request + 88 + o).toNat = request.toNat + 88 + o.toNat := data_word ar (by omega)
        have b := field o' l'
        exact (wrote64 y (p := request + 88 + o) (by omega)).r64 (by omega) (by omega)
      have keep8 (y : SvmState) (v : UInt8) (o' : UInt64) (l' : o'.toNat ≤ 1000) :
          (y.writeU8 (request + 88 + Req.state) v).readU64 (pool + 88 + o') = y.readU64 (pool + 88 + o') := by
        have a : (request + 88 + Req.state).toNat = request.toNat + 88 + 11 := data_word ar (by decide)
        have b := field o' l'
        exact (wrote8 y (p := request + 88 + Req.state) (v := v)).r64 (by omega) (by omega)
      unfold countersOf
      simp only [Counters.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        rw [keep _ _ _ _ (by decide) (by decide), keep _ _ _ _ (by decide) (by decide), keep8 _ _ _ (by decide)]
    · obtain ⟨-, rfl⟩ := pure_ok.mp e
      rfl
  rw [same]
  exact counted

/-- What `closeEnded` leaves: the pool's counters, and the reserved lot gone. -/
theorem closed_counts {way token pool owner request lot : UInt64} {u : Unit} {s t : SvmState} (h : closeEnded way s = .ok u t)
    (p : Party s way token pool owner request lot) (ar' : request.toNat + extent ≤ pool.toNat ∨ pool.toNat + extent ≤ request.toNat)
    (al' : lot ≠ request → lot.toNat + extent ≤ pool.toNat ∨ pool.toNat + extent ≤ lot.toNat) (po : Apart pool owner) :
    countersOf t pool = countersOf s pool ∧ (lot ≠ request → t.readU64 (lot + 80) = 0 ∧ t.readU64 (lot + 88) = 0) := by
  obtain ⟨ap, ao, ar, al⟩ := p.accounts
  obtain ⟨d1, d2, d3⟩ := p.apart
  have x : extent = 10328 := rfl
  have pb := ap.2; have rb := ar.2; have ob := ao.2; have lb := al.2
  have pool' : pool.toNat = owner.toNat ∨ pool.toNat + extent ≤ owner.toNat ∨ owner.toNat + extent ≤ pool.toNat := po.imp (congrArg _) id
  have own : request.toNat = owner.toNat ∨ request.toNat + extent ≤ owner.toNat ∨ owner.toNat + extent ≤ request.toNat := d2.imp (congrArg _) id
  have field (o : UInt64) (l : o.toNat ≤ 1000) : (pool + 88 + o).toNat = pool.toNat + 88 + o.toNat := data_word ap (by omega)
  unfold closeEnded at h
  obtain ⟨_, _, a1, h1⟩ := bind_ok.mp h
  obtain ⟨rfl, k1⟩ := load64_ok.mp a1
  rw [k1] at h1
  obtain ⟨_, _, a2, h2⟩ := bind_ok.mp h1
  obtain ⟨rfl, k2⟩ := load64_ok.mp a2
  rw [k2] at h2
  obtain ⟨_, _, a3, h3⟩ := bind_ok.mp h2
  obtain ⟨rfl, k3⟩ := load64_ok.mp a3
  rw [k3, p.words.2.2.2.1, p.words.2.2.1, p.words.2.2.2.2] at h3
  dsimp only at h3
  have two : ∃ m, (countersOf m pool = countersOf s pool ∧ (lot ≠ request → m.readU64 (lot + 80) = 0 ∧ m.readU64 (lot + 88) = 0)) ∧
      (do if (← loadU8 (AccountView.dataPtr request) Req.state).toUInt64 == statePending then closeRequest request owner : SolanaM Unit) m = .ok u t := by
    split at h3
    · rename_i ne
      have ne : lot ≠ request := by simpa using ne
      obtain ⟨_, m, c, h4⟩ := bind_ok.mp h3
      have far : lot.toNat + extent ≤ request.toNat ∨ request.toNat + extent ≤ lot.toNat := d1.resolve_left ne
      have w := lot_rest c al ao
      refine ⟨m, ⟨?_, fun _ => ⟨?_, ?_⟩⟩, h4⟩
      · have apl := al' ne
        have keep (o : UInt64) (l : 560 ≤ o.toNat ∧ o.toNat ≤ 584) : m.readU64 (pool + 88 + o) = s.readU64 (pool + 88 + o) := by
          have e := field o (by omega)
          exact read64_same (by omega) fun a a1 a2 => w.mem a (by omega)
        unfold countersOf
        rw [keep _ (by decide), keep _ (by decide), keep _ (by decide), keep _ (by decide)]
      · unfold closeLot at c
        obtain ⟨_, _, -, c⟩ := bind_ok.mp c
        obtain ⟨_, _, -, c⟩ := bind_ok.mp c
        obtain ⟨_, _, -, c⟩ := bind_ok.mp c
        obtain ⟨_, _, -, c⟩ := bind_ok.mp c
        exact give_ok c al ao d3
      · exact mark_cleared c al ao d3
    · rename_i no
      exact ⟨s, ⟨rfl, fun ne => absurd (by simpa using ne) no⟩, h3⟩
  obtain ⟨m, ⟨counts, gone⟩, h⟩ := two
  obtain ⟨_, _, a, h'⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := load8_ok.mp a
  rw [k] at h'
  split at h'
  · have w := request_elsewhere h' ar ao
    refine ⟨?_, fun ne => ?_⟩
    · rw [← counts]
      have keep (o : UInt64) (l : 560 ≤ o.toNat ∧ o.toNat ≤ 584) : t.readU64 (pool + 88 + o) = m.readU64 (pool + 88 + o) := by
        have e := field o (by omega)
        exact read64_same (by omega) fun a a1 a2 => w.mem a (by unfold ClosedRegion; omega)
      unfold countersOf
      rw [keep _ (by decide), keep _ (by decide), keep _ (by decide), keep _ (by decide)]
    · have far : lot.toNat + extent ≤ request.toNat ∨ request.toNat + extent ≤ lot.toNat := d1.resolve_left ne
      have lo' : lot.toNat = owner.toNat ∨ lot.toNat + extent ≤ owner.toNat ∨ owner.toNat + extent ≤ lot.toNat := d3.imp (congrArg _) id
      have e80 : (lot + 80).toNat = lot.toNat + 80 := plus (by simp; omega)
      have e88 : (lot + 88).toNat = lot.toNat + 88 := plus (by simp; omega)
      have keep (y : UInt64) (e : y.toNat = lot.toNat + 80 ∨ y.toNat = lot.toNat + 88) : t.readU64 y = m.readU64 y :=
        read64_same (by omega) fun a a1 a2 => w.mem a (by unfold ClosedRegion; omega)
      exact ⟨(keep _ (.inl e80)).trans (gone ne).1, (keep _ (.inr e88)).trans (gone ne).2⟩
  · obtain ⟨-, rfl⟩ := pure_ok.mp h'
    exact ⟨counts, gone⟩

/-- **What a delivery leaves**: the counters of the pool, and the reserved lot, under the runtime rule that the Token
    program writes no data of the pool (`Shields`) and with a program id that is not the Token program's. -/
theorem back_counts {way escrow dest mint token pool owner request lot : UInt64} {x : Unit} {t v : SvmState}
    (h : giveAssetBack way escrow dest mint t = .ok x v) (p : Party t way token pool owner request lot)
    (room : 528 ≤ t.stackSp.toNat) (top : t.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account escrow) (a2 : Account dest) (a3 : Account mint)
    (tk : Account token) {key : Pubkey} (sh : Shields t key pool) (own : readPubkey t (pool + 40) = key)
    (other : readPubkey t (token + 8) ≠ key) (tp : Apart token pool) (tr : Apart token request)
    (ar : request.toNat + extent ≤ pool.toNat ∨ pool.toNat + extent ≤ request.toNat)
    (al : lot ≠ request → lot.toNat + extent ≤ pool.toNat ∨ pool.toNat + extent ≤ lot.toNat) (po : Apart pool owner)
    (beside : ∀ y ∈ [escrow, mint, dest], Aside y pool) :
    let amount := t.readU64 (request + 88 + Req.amount)
    let pay := paid t dest (readPubkey t (mint + 8)) (readPubkey t (owner + 8)) amount
    let deposit := t.readU8 (request + 88 + Req.kind) == 0
    Counted (countersOf t pool) (countersOf v pool) deposit amount (if deposit then amount - pay else 0) (if deposit then 0 else amount - pay) ∧
      (lot ≠ request → v.readU64 (lot + 80) = 0 ∧ v.readU64 (lot + 88) = 0) := by
  intro amount pay deposit
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have x10 : extent = 10328 := rfl
  have ap := p.accounts.1
  have pb := ap.2; have tb := tk.2
  unfold giveAssetBack at h
  obtain ⟨_, s1, q, h1⟩ := bind_ok.mp h
  obtain ⟨rfl, e1⟩ := load64_ok.mp q
  subst s1
  rw [p.words.2.2.2.1] at h1
  obtain ⟨am, s2, q2, h2⟩ := bind_ok.mp h1
  obtain ⟨rfl, e2⟩ := load64_ok.mp q2
  subst s2
  obtain ⟨owed, s3, q3, h3⟩ := bind_ok.mp h2
  obtain ⟨e3, ow⟩ := owed_ok q3 p
  subst s3
  obtain ⟨kd, s4, q4, h4⟩ := bind_ok.mp h3
  obtain ⟨rfl, e4⟩ := load8_ok.mp q4
  subst s4
  have pick : ∃ q h', q = (if deposit then amount - pay else 0) ∧ h' = (if deposit then 0 else amount - pay) ∧
      (do recordEnd way q h'
          payAsset way escrow dest mint (amount - (amount - pay))
          closeEnded way) t = .ok x v := by
    change owed = amount - pay at ow
    change (do
        if (t.readU8 (request + 88 + Req.kind) == 0) = true then recordEnd way owed 0 else recordEnd way 0 owed
        payAsset way escrow dest mint (amount - owed)
        closeEnded way) t = .ok x v at h4
    rw [ow] at h4
    by_cases k : (t.readU8 (request + 88 + Req.kind) == 0) = true
    · rw [ite_eq_left k] at h4
      have d : deposit = true := k
      exact ⟨amount - pay, 0, by simp [d], by simp [d], h4⟩
    · rw [ite_eq_right k] at h4
      have d : deposit = false := by simpa [deposit] using k
      exact ⟨0, amount - pay, by simp [d], by simp [d], h4⟩
  obtain ⟨q', h', eq, eh, h⟩ := pick
  obtain ⟨_, t1, r1, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  obtain ⟨_, t2, r2, h'⟩ := bind_ok.mp h
  clear h; revert h'; intro h
  have ran1 := (record_ok r1 p).1
  have p1 := p.keep ran1
  have c1 := record_counts r1 p ar
  have q1 := ran1.room; have q2 := ran1.low
  have h1 : t1.cpiHandler = t.cpiHandler := handler_ok r1
  have header (y o : UInt64) (ay : Account y) (l : o.toNat ≤ 40) (dp : Apart y pool) (dr : Apart y request) :
      readPubkey t1 (y + o) = readPubkey t (y + o) := by
    have yb := ay.2; have rb := p.accounts.2.2.1.2
    have e : (y + o).toNat = y.toNat + o.toNat := plus (by omega)
    have dp' : y.toNat = pool.toNat ∨ y.toNat + extent ≤ pool.toNat ∨ pool.toNat + extent ≤ y.toNat := dp.imp (congrArg _) id
    have dr' : y.toNat = request.toNat ∨ y.toNat + extent ≤ request.toNat ∨ request.toNat + extent ≤ y.toNat := dr.imp (congrArg _) id
    exact key_same (by omega) fun a b1 b2 => record_elsewhere r1 p a (by omega) (by omega)
  have own1 : readPubkey t1 (pool + 40) = key := (header pool 40 ap (by decide) (.inl rfl) (.inr (ar.symm))).trans own
  have other1 : readPubkey t1 (token + 8) ≠ key := by rw [header token 8 tk (by decide) tp tr]; exact other
  have k2 := asset_keeps r2 p1 (by omega) (by omega) a1 a2 a3 (sh.of h1) ap own1 tk other1
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨beside _ (by simp), beside _ (by simp), beside _ (by simp), .inl rfl⟩)
  have c2 : countersOf t2 pool = countersOf t1 pool := by
    unfold countersOf
    rw [k2.word pb (o := Pool.pendingDepositQuote) (by decide), k2.word pb (o := Pool.pendingRedeemShares) (by decide),
      k2.word pb (o := Pool.owedQuote) (by decide), k2.word pb (o := Pool.owedShares) (by decide)]
  have ran2 := (asset_runs (amount := amount - (amount - pay)) p1 (by omega) (by omega) a1 a2 a3).2 _ _ r2
  have c3 := closed_counts h (p1.keep ran2.1) ar al po
  refine ⟨?_, c3.2⟩
  rw [c3.1, c2, ← eq, ← eh]
  exact c1

/-! ### The answers -/

/-- The entry names the request's account in the lot's place when the instruction has 11 accounts (`runCancelLpRequest`). -/
def Entry (s : SvmState) (arr count : UInt64) : Prop := count = 11 → s.readU64 (arr + 8 * 11) = s.readU64 (arr + 8 * 5)

/-- **After a successful cancellation the books are exact, and the lot is gone.** The pending counter of the request's kind
    fell by exactly the recorded amount, the other one did not move, and the owed counters rose by what was not paid. A
    redemption's lot recorded no shares and is closed. -/
theorem cancel_books {arr program count : UInt64} {s v : SvmState} {x : Unit} (h : cancelLpRequest arr program count s = .ok x v)
    (i : Input s arr 12) (own : Near s program) (room : 2048 ≤ s.stackSp.toNat) (entry : Entry s arr count)
    (shield : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 1))) (ids : DistinctIds (readPubkey s program)) :
    let a := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let amount := s.readU64 (a 5 + 88 + Req.amount)
    let pay := paid s (a 8) (readPubkey s (a 9 + 8)) (readPubkey s (a 6 + 8)) amount
    let deposit := s.readU8 (a 5 + 88 + Req.kind) == 0
    Counted (countersOf s (a 1)) (countersOf v (a 1)) deposit amount (if deposit then amount - pay else 0) (if deposit then 0 else amount - pay) ∧
      (Reserved s (a 5) → s.readU64 (a 11 + 88 + Lot.lock) = 0 ∧ v.readU64 (a 11 + 80) = 0 ∧ v.readU64 (a 11 + 88) = 0) := by
  intro a amount pay deposit
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have x10 : extent = 10328 := rfl
  have h1 := i.low; have h2 := i.high
  have in' (k : UInt64) (l : k.toNat < 12) : Account (a k) := i.acc k l
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  obtain ⟨way, t, r⟩ := reached h i own room
  have u := r.here
  have q := u.room; have q' := u.low
  have n1 := near (in' 1 (by decide)) top; have n5 := near (in' 5 (by decide)) top; have n6 := near (in' 6 (by decide)) top
  have n8 := near (in' 8 (by decide)) top; have n9 := near (in' 9 (by decide)) top; have n10 := near (in' 10 (by decide)) top
  -- the accounts that are not the pool, by their sizes
  have bySize (j : UInt64) (l : j.toNat < 12) (size : s.readU64 (a j + 80) ≠ poolSize) :
      (a j).toNat + extent ≤ (a 1).toNat ∨ (a 1).toNat + extent ≤ (a j).toNat :=
    (i.apart j 1 l (by decide)).resolve_left fun e => size (by
      change s.readU64 (s.readU64 (arr + 8 * j) + 80) = poolSize
      rw [e]; exact r.bound.1.2.1)
  have request := bySize 5 (by decide) (by rw [r.bound.2.1.2.1]; decide)
  have lot (ne : a 11 ≠ a 5) : (a 11).toNat + extent ≤ (a 1).toNat ∨ (a 1).toNat + extent ≤ (a 11).toNat := by
    refine bySize 11 (by decide) ?_
    by_cases res : Reserved s (a 5)
    · rw [(r.lot res).2.size]; decide
    · exact absurd (entry (r.plain res)) ne
  have key : readPubkey t (a 1 + 40) = readPubkey s program := (u.name n1.1 (by decide)).trans r.bound.1.1
  have other : readPubkey t (a 10 + 8) ≠ readPubkey s program := by
    rw [u.name n10.1 (by decide), r.token]; exact fun e => ids.2 e.symm
  have counts := back_counts r.delivered r.party (by omega) (by omega) (in' 7 (by decide)) (in' 8 (by decide)) (in' 9 (by decide))
    (in' 10 (by decide)) (shield.of r.handler) key other (i.apart 10 1 (by decide) (by decide)) (i.apart 10 5 (by decide) (by decide))
    request lot (i.apart 1 6 (by decide) (by decide))
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨i.clear 1 (by decide) 7 (by decide), i.clear 1 (by decide) 9 (by decide), i.clear 1 (by decide) 8 (by decide)⟩)
  have amt : t.readU64 (a 5 + 88 + Req.amount) = amount := u.word n5.2 (by decide)
  have kind : t.readU8 (a 5 + 88 + Req.kind) = s.readU8 (a 5 + 88 + Req.kind) := u.byte n5.2 (by decide)
  have mint : readPubkey t (a 9 + 8) = readPubkey s (a 9 + 8) := u.name n9.1 (by decide)
  have owner : readPubkey t (a 6 + 8) = readPubkey s (a 6 + 8) := u.name n6.1 (by decide)
  have paid' : paid t (a 8) (readPubkey s (a 9 + 8)) (readPubkey s (a 6 + 8)) amount = pay := paid_same u n8
  have pool : countersOf t (a 1) = countersOf s (a 1) := by
    unfold countersOf
    rw [u.word n1.2 (o := Pool.pendingDepositQuote) (by decide), u.word n1.2 (o := Pool.pendingRedeemShares) (by decide),
      u.word n1.2 (o := Pool.owedQuote) (by decide), u.word n1.2 (o := Pool.owedShares) (by decide)]
  dsimp only at counts
  rw [amt, kind, mint, owner, paid', pool] at counts
  refine ⟨counts.1, fun res => ?_⟩
  have mine := (r.lot res).2
  have ne : a 11 ≠ a 5 := fun e => by
    have z : s.readU64 (a 11 + 80) = lotSize := mine.size
    rw [e] at z
    exact absurd (r.bound.2.1.2.1.symm.trans z) (by decide)
  exact ⟨mine.noShares, counts.2 ne⟩

/-- **The asset goes back whole, the books are exact and the lot is gone**, for every run of `cancelLpRequest`: it makes at
    most one call, the whole recorded amount of the request's asset to an account that its user controls; otherwise the
    whole amount stays recorded as owed. -/
theorem cancel_whole {arr program count : UInt64} {s : SvmState} (i : Input s arr 12) (own : Near s program) (room : 2048 ≤ s.stackSp.toNat)
    (entry : Entry s arr count) (shield : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 1)))
    (ids : DistinctIds (readPubkey s program)) :
    let a := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let amount := s.readU64 (a 5 + 88 + Req.amount)
    let pay := paid s (a 8) (readPubkey s (a 9 + 8)) (readPubkey s (a 6 + 8)) amount
    let deposit := s.readU8 (a 5 + 88 + Req.kind) == 0
    Runs (paidTo ⟨a 10, a 7, a 9, a 8, a 1, pay⟩ (readPubkey s (a 5 + 88 + Req.user)))
      (fun v => (pay = amount ∨ pay = 0) ∧ Returned s v program a (amount - pay) ∧
        Counted (countersOf s (a 1)) (countersOf v (a 1)) deposit amount (if deposit then amount - pay else 0) (if deposit then 0 else amount - pay) ∧
        (Reserved s (a 5) → s.readU64 (a 11 + 88 + Lot.lock) = 0 ∧ v.readU64 (a 11 + 80) = 0 ∧ v.readU64 (a 11 + 88) = 0))
      (cancelLpRequest arr program count) s := by
  intro a amount pay deposit
  have run := cancel_request (count := count) i own room
  refine ⟨run.1, fun x v e => ⟨paid_or, run.2 x v e, cancel_books e i own room entry shield ids⟩⟩

/-- **Who can cancel, and when.** A successful cancellation passed a row of the table of 11.3, for the accounts and the clock
    that this transaction read: the signer is `a 0`, the request `a 5`, the market `a 2`, the price `a 3` and the mint
    reference `a 4`, and these three are the ones the pool binds. -/
theorem cancel_eligible {arr program count : UInt64} {s v : SvmState} {x : Unit} (h : cancelLpRequest arr program count s = .ok x v)
    (i : Input s arr 12) (own : Near s program) (room : 2048 ≤ s.stackSp.toNat) :
    let a := fun i : UInt64 => s.readU64 (arr + 8 * i)
    s.readU8 (a 0 + 1) ≠ 0 ∧ IsPool s (a 1) program ∧ IsRequest s (a 5) (a 1) program ∧
      (s.readU8 (a 5 + 88 + Req.state)).toUInt64 = statePending ∧
      readPubkey s (a 2 + 8) = readPubkey s (a 1 + 88 + Pool.market) ∧ readPubkey s (a 3 + 8) = readPubkey s (a 1 + 88 + Pool.feed) ∧
      readPubkey s (a 4 + 8) = readPubkey s (a 1 + 88 + Pool.mintRef) ∧
      Permitted (statusOf s (a 2) == 0) (qCancel s (a 5) (a 3) (a 4)) (outageAt s (a 4))
        (decide (readPubkey s (a 0 + 8) = readPubkey s (a 5 + 88 + Req.user))) (armedAt s (a 4)) (ageNow s (a 5)).toNat := by
  intro a
  obtain ⟨way, t, r⟩ := reached h i own room
  exact ⟨r.signed, r.bound.1, r.bound.2.1, r.bound.2.2, r.feeds.1, r.feeds.2.1, r.feeds.2.2, r.permitted⟩

/-- **A request is cancelled once.** After a successful cancellation, no cancellation of the same request account
    succeeds, whoever signs and whatever else it names. -/
theorem cancel_once {arr arr' program program' count count' : UInt64} {s v w : SvmState} {x y : Unit}
    (h : cancelLpRequest arr program count s = .ok x v) (i : Input s arr 12) (own : Near s program) (room : 2048 ≤ s.stackSp.toNat)
    (i' : Input v arr' 12) (own' : Near v program') (room' : 2048 ≤ v.stackSp.toNat)
    (same : v.readU64 (arr' + 8 * 5) = s.readU64 (arr + 8 * 5)) : cancelLpRequest arr' program' count' v ≠ .ok y w := by
  intro again
  have done := ((cancel_request (count := count) i own room).2 x v h).kept.1
  obtain ⟨way, t, r⟩ := reached again i' own' room'
  have size := r.bound.2.1.2.1
  have pending := r.bound.2.2
  rw [same] at size pending
  rcases done with gone | not
  · exact absurd (size.symm.trans gone) (by decide)
  · exact not pending

/-- **What was recorded as owed is collected, exactly.** A cancellation that could not pay, then the user's
    `collectRequest` in any later state `w`. The request account there may lie anywhere and hold any lamports: it has the
    key of the cancelled request, and its user and its two owed amounts are those that the cancellation left. The one call
    pays the whole amount to an account of the user's, in the asset of the cancellation: the quote mint for a deposit, the
    pool's share mint for a redemption, which the pool of the collection still names (`minted`). -/
theorem cancel_then_collect {arr arr' program program' count : UInt64} {s v w : SvmState} {x : Unit}
    (h : cancelLpRequest arr program count s = .ok x v) (i : Input s arr 12) (own : Near s program) (room : 2048 ≤ s.stackSp.toNat)
    (i' : Input w arr' 10) (own' : Near w program') (room' : 2048 ≤ w.stackSp.toNat)
    (_key : readPubkey w (w.readU64 (arr' + 8 * 2) + 8) = readPubkey s (s.readU64 (arr + 8 * 5) + 8))
    (user : readPubkey w (w.readU64 (arr' + 8 * 2) + 88 + Req.user) = readPubkey v (s.readU64 (arr + 8 * 5) + 88 + Req.user))
    (quote : w.readU64 (w.readU64 (arr' + 8 * 2) + 88 + Req.owedQuote) = v.readU64 (s.readU64 (arr + 8 * 5) + 88 + Req.owedQuote))
    (shares : w.readU64 (w.readU64 (arr' + 8 * 2) + 88 + Req.owedShares) = v.readU64 (s.readU64 (arr + 8 * 5) + 88 + Req.owedShares))
    (minted : readPubkey w (w.readU64 (arr' + 8 * 1) + 88 + Pool.shareMint) = readPubkey s (s.readU64 (arr + 8 * 1) + 88 + Pool.shareMint))
    (owed : paid s (s.readU64 (arr + 8 * 8)) (readPubkey s (s.readU64 (arr + 8 * 9) + 8)) (readPubkey s (s.readU64 (arr + 8 * 6) + 8))
      (s.readU64 (s.readU64 (arr + 8 * 5) + 88 + Req.amount)) ≠ s.readU64 (s.readU64 (arr + 8 * 5) + 88 + Req.amount)) :
    let a := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let b := fun i : UInt64 => w.readU64 (arr' + 8 * i)
    let amount := s.readU64 (a 5 + 88 + Req.amount)
    let deposit := s.readU8 (a 5 + 88 + Req.kind) == 0
    Runs (paidTo (if deposit then ⟨b 9, b 3, b 7, b 5, b 1, amount⟩ else ⟨b 9, b 4, b 8, b 6, b 1, amount⟩)
        (readPubkey s (a 5 + 88 + Req.user)))
      (fun z => Collected w z program' b ∧ readPubkey w (b (if deposit then 7 else 8) + 8) = readPubkey s (a 9 + 8))
      (collectRequest arr' program') w := by
  intro a b amount deposit
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have x10 : extent = 10328 := rfl
  have h1 := i.low; have h2 := i.high
  have in' (k : UInt64) (l : k.toNat < 12) : Account (a k) := i.acc k l
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have n5 := near (in' 5 (by decide)) top; have n6 := near (in' 6 (by decide)) top
  have n8 := near (in' 8 (by decide)) top; have n9 := near (in' 9 (by decide)) top
  obtain ⟨way, t, r⟩ := reached h i own room
  have source := ((cancel_request (count := count) i own room).2 x v h).source.2
  have u := r.here
  have q := u.room; have q' := u.low
  have ar := in' 5 (by decide)
  have rb := ar.2
  have pay0 : paid s (a 8) (readPubkey s (a 9 + 8)) (readPubkey s (a 6 + 8)) amount = 0 := paid_or.resolve_left owed
  have some' : amount ≠ 0 := fun z => owed (pay0.trans z.symm)
  have pay0' : paid t (a 8) (readPubkey t (a 9 + 8)) (readPubkey t (a 6 + 8)) (t.readU64 (a 5 + 88 + Req.amount)) = 0 := by
    rw [u.name n9.1 (by decide), u.name n6.1 (by decide), u.word n5.2 (o := Req.amount) (by decide), paid_same u n8]
    exact pay0
  have back := (back_runs (escrow := a 7) (dest := a 8) (mint := a 9) r.party (by omega) (by omega) (in' 7 (by decide)) (in' 8 (by decide))
    (in' 9 (by decide)) (fun paying => absurd pay0' paying)).2 x v r.delivered
  dsimp only at back
  rw [pay0', UInt64.sub_zero, u.word n5.2 (o := Req.amount) (by decide), u.byte n5.2 (o := Req.kind) (by decide)] at back
  have apart : (a 5).toNat + extent ≤ (a 1).toNat ∨ (a 1).toNat + extent ≤ (a 5).toNat :=
    (i.apart 5 1 (by decide) (by decide)).resolve_left fun e => by
      have z : s.readU64 (a 5 + 80) = poolSize := by
        change s.readU64 (s.readU64 (arr + 8 * 5) + 80) = poolSize
        rw [e]; exact r.bound.1.2.1
      exact absurd (r.bound.2.1.2.1.symm.trans z) (by decide)
  have named := back.2 some' apart
  have recorded := back.1.2 some'
  have who : readPubkey w (b 2 + 88 + Req.user) = readPubkey s (a 5 + 88 + Req.user) :=
    user.trans ((named.keys ar).2.trans (u.name n5.2 (by decide)))
  have run := collect_request i' own' room'
  dsimp only at run
  change Runs (paidTo ⟨b 9, b 3, b 7, b 5, b 1, w.readU64 (b 2 + 88 + Req.owedQuote)⟩ (readPubkey w (b 2 + 88 + Req.user)) ++ _) _ _ _ at run
  rw [who, show w.readU64 (b 2 + 88 + Req.owedQuote) = v.readU64 (a 5 + 88 + Req.owedQuote) from quote,
    show w.readU64 (b 2 + 88 + Req.owedShares) = v.readU64 (a 5 + 88 + Req.owedShares) from shares] at run
  unfold OfKind at source
  by_cases kind : (s.readU8 (a 5 + 88 + Req.kind) == 0) = true
  · have d : deposit = true := kind
    rw [ite_eq_left kind] at recorded source
    rw [recorded.2.1, recorded.2.2, ite_eq_left rfl, List.append_nil] at run
    simp only [d, ite_true]
    exact ⟨run.1, fun y z e => ⟨run.2 y z e, (run.2 y z e).mints.1.trans source.2.symm⟩⟩
  · have d : deposit = false := by simpa [deposit] using kind
    rw [ite_eq_right kind] at recorded source
    rw [recorded.2.1, recorded.2.2, ite_eq_right some'] at run
    simp only [d, Bool.false_eq_true, ite_false]
    refine ⟨makes_weaker run.1 ?_, fun y z e => ⟨run.2 y z e, (run.2 y z e).mints.2.trans (minted.trans source.2.symm)⟩⟩
    unfold paidTo
    simp only [ite_true, List.nil_append, ite_eq_right some']
    exact .cons (fun m _ c => ⟨c.1, c.2 fun z => absurd rfl z⟩) .nil

/-! ### The destination, from the accounts that the entrypoint collected -/

/-- `CancelLpRequest`: position 6, the owner, may repeat 0. -/
theorem sound_cancel : Sound cancelAliases := by
  have only (i : UInt64) (p : 0 < i.toNat) (h : twin cancelAliases i ≠ 0xff) : i = 6 := by
    rcases twin_of _ _ h with e | e
    · exact e.symm.trans (by decide)
    · have : i = 0 := e.symm.trans (by decide)
      subst this; exact absurd p (by decide)
  refine ⟨fun i p h => ?_, fun i p h q => ?_, fun i j p q h e => ?_⟩
  · rw [only i p h]; decide
  · rw [only i p h] at q; exact absurd q (by decide)
  · rw [only i p h, only j q (e ▸ h)]

/-- **The destination is the ninth account of the input**, and at the order its token owner is the request's user. The list
    is the one `runCancelLpRequest` collects, with the request named a twelfth time when it has 11 accounts. -/
theorem cancel_listed {arr program count a0 : UInt64} {s0 mid s : SvmState} (up : Upward s0 a0 count.toNat)
    (counted : count = 11 ∨ count = 12) (collected : collectPaired a0 arr count cancelAliases s0 = .ok () mid)
    (entry : s = if count = 12 then mid else mid.writeU64 (arr + 8 * 11) (mid.readU64 (arr + 8 * 5)))
    (i : Input s arr 12) (own : Near s program) (room : 2048 ≤ s.stackSp.toNat) :
    let a := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let amount := s.readU64 (a 5 + 88 + Req.amount)
    let dest := walk s0 a0 8
    let pay := paid s dest (readPubkey s (a 9 + 8)) (readPubkey s (a 6 + 8)) amount
    Runs (paidTo ⟨a 10, a 7, a 9, dest, a 1, pay⟩ (readPubkey s (a 5 + 88 + Req.user))) (fun t => Returned s t program a (amount - pay))
      (cancelLpRequest arr program count) s := by
  intro a amount dest pay
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h2 := i.high
  have many : 11 ≤ count.toNat := by rcases counted with rfl | rfl <;> decide
  have fit : arr.toNat + 8 * count.toNat ≤ ACC_MEM_LO.toNat := by
    rcases counted with rfl | rfl
    · change arr.toNat + 8 * 11 ≤ _; omega
    · change arr.toNat + 8 * 12 ≤ _; omega
  have slot : mid.readU64 (arr + 8 * 8) = dest := by
    have h := collected
    unfold collectPaired at h
    obtain ⟨_, u, st, h⟩ := bind_ok.mp h
    obtain rfl := store64_ok.mp st
    have z : arr + 0 = arr + 8 * 0 := rfl
    rw [z] at h
    obtain ⟨here, -, input⟩ := slot_write (u := s0) (i := 0) (v := a0) fit (by simp; omega)
    obtain ⟨-, filled⟩ := paired_listed up sound_cancel fit (count.toNat - 1) 1 _ mid () (by simp) (by decide) input
      (fun k lk _ => by
        have : k = 0 := UInt64.toNat_inj.mp (by simp at lk ⊢; omega)
        subst this; exact .inl ⟨here, fun p => absurd p (by decide)⟩)
      (by rw [show (1 : UInt64).toNat - 1 = 0 from rfl]; exact h)
    rcases filled 8 (show 8 < count.toNat by omega) with ⟨e, -⟩ | ⟨-, d, -, -⟩
    · exact e
    · exact absurd (show twin cancelAliases 8 = 0xff by decide) d
  have nine : a 8 = dest := by
    change s.readU64 (arr + 8 * 8) = dest
    rw [entry]
    split
    · exact slot
    · have at' (k : UInt64) (l : k.toNat < 12) : (arr + 8 * k).toNat = arr.toNat + 8 * k.toNat := by
        have e : (8 * k).toNat = 8 * k.toNat := by rw [UInt64.toNat_mul]; simp; omega
        rw [plus (by omega), e]
      have e8 : (arr + 8 * 8).toNat = arr.toNat + 64 := at' 8 (by decide)
      have e11 : (arr + 8 * 11).toNat = arr.toNat + 88 := at' 11 (by decide)
      exact ((wrote64 _ (p := arr + 8 * 11) (by omega)).r64 (by omega) (by omega)).trans slot
  have run := cancel_request (count := count) i own room
  dsimp only at run
  change Runs (paidTo ⟨a 10, a 7, a 9, a 8, a 1, paid s (a 8) (readPubkey s (a 9 + 8)) (readPubkey s (a 6 + 8)) amount⟩
    (readPubkey s (a 5 + 88 + Req.user))) (fun t => Returned s t program a
    (amount - paid s (a 8) (readPubkey s (a 9 + 8)) (readPubkey s (a 6 + 8)) amount)) (cancelLpRequest arr program count) s at run
  rw [nine] at run
  exact run

/-! ### The hypotheses can be met -/

/-- Sixteen slots of accounts, apart, with the request named again in the twelfth place. -/
def sample : SvmState :=
  let at' (s : SvmState) (k v : UInt64) := s.writeU64 (0x200001000 + 8 * k) v
  at' (at' (at' (at' (at' (at' (at' (at' (at' (at' (at' (at'
    { mem := fun _ => 0, cpiHandler := defaultCpiHandler }
    0 0x400000000) 1 0x400004000) 2 0x400008000) 3 0x40000c000) 4 0x400010000) 5 0x400014000) 6 0x400018000)
    7 0x40001c000) 8 0x400020000) 9 0x400024000) 10 0x400028000) 11 0x400014000

/-- The state and the hypotheses above are not contradictory: a list, a program id, the stack, the runtime rule on the
    pool under the runtime's built-in programs, distinct ids and the entry's twelfth slot, together. -/
theorem assumptions_met : Input sample 0x200001000 12 ∧ Near sample 0x500000000 ∧ 2048 ≤ sample.stackSp.toNat ∧
    Entry sample 0x200001000 11 ∧ Shields sample (readPubkey sample 0x500000000) (sample.readU64 (0x200001000 + 8 * 1)) ∧
    DistinctIds (readPubkey sample 0x500000000) := by
  have slot (k : UInt64) (l : k.toNat < 12) : sample.readU64 (0x200001000 + 8 * k) =
      if k = 11 then 0x400014000 else 0x400000000 + 0x4000 * k := by
    have all : ∀ n < 12, sample.readU64 (0x200001000 + 8 * UInt64.ofNat n) =
        if UInt64.ofNat n = 11 then 0x400014000 else 0x400000000 + 0x4000 * UInt64.ofNat n := by decide
    have := all k.toNat l
    simpa using this
  have value (k : UInt64) (l : k.toNat < 12) : (sample.readU64 (0x200001000 + 8 * k)).toNat =
      0x400000000 + 0x4000 * (if k = 11 then 5 else k.toNat) := by
    rw [slot k l]
    split
    · rfl
    · have e : (0x4000 * k).toNat = 0x4000 * k.toNat := by rw [UInt64.toNat_mul]; simp; omega
      rw [plus (by simp [e]; omega), e]; rfl
  refine ⟨⟨by decide, by decide, fun k l => ?_, fun j k lj lk => ?_⟩, ⟨by decide, by decide⟩, by decide, fun _ => ?_, ?_, ?_⟩
  · have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
    unfold Account
    rw [value k l]
    have : (if k = 11 then 5 else k.toNat) < 12 := by split <;> omega
    omega
  · have x10 : extent = 10328 := rfl
    have a := value j lj; have b := value k lk
    rcases Nat.lt_trichotomy (if j = 11 then 5 else j.toNat) (if k = 11 then 5 else k.toNat) with c | c | c
    · exact .inr (.inl (by omega))
    · exact .inl (UInt64.toNat_inj.mp (by omega))
    · exact .inr (.inr (by omega))
  · rw [slot 11 (by decide), slot 5 (by decide)]; decide
  · exact shields_builtin rfl _ (by rw [slot 1 (by decide)]; decide) (by rw [slot 1 (by decide)]; decide)
  · have zero : readPubkey sample 0x500000000 = readPubkey ({ mem := fun _ => 0 } : SvmState) 0x500000000 := by decide +kernel
    rw [zero]
    exact ⟨by decide +kernel, by decide +kernel⟩

end PerpUpG0003.LpCancel
