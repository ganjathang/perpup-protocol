/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What steps 2 to 10 of `Aggregate` do, on the program's own handlers: which bytes each of them writes,
  what a passed age check says, and what the round block holds after `validateRound`.
  `FeedHandlers.lean` builds on this file.
-/
import PerpUpG0003.Feed.Program
import PerpUpG0003.Steps

namespace PerpUpG0003.FeedHandlers
open LeanSVM LeanSVM.Verify PerpUpG0003.Feed PerpUpG0003.Steps

/-- Takes the next step of the accepted run `h` if it only reads memory. -/
macro "ld " h:ident : tactic => `(tactic|
  (have next := bind_ok.mp $h:ident
   clear $h:ident
   obtain ⟨_, _, one, $h:ident⟩ := next
   simp only [load64_ok, load32_ok, load16_ok, load8_ok, len_ok, raw64_ok, pubkeyEq_ok_iff] at one
   obtain ⟨value, state⟩ := one
   rw [state, value] at $h:ident
   clear value state))

/-- Takes the next step of `h`, a test that passed, and keeps it as `c`. -/
macro "req " c:ident h:ident : tactic => `(tactic|
  (have next := bind_ok.mp $h:ident
   clear $h:ident
   obtain ⟨_, _, one, $h:ident⟩ := next
   obtain ⟨$c:ident, state⟩ := require_ok.mp one
   rw [state] at $h:ident
   clear state))

theorem store16_ok {p o : UInt64} {v : UInt16} {u : Unit} {s t : SvmState} : storeU16 p o v s = .ok u t ↔ t = s.writeU16 (p + o) v := by
  simp [storeU16, rawStoreU16, eq_comm]

/-- Takes the next step of `h`, a store. -/
macro "wr " h:ident : tactic => `(tactic|
  (have next := bind_ok.mp $h:ident
   clear $h:ident
   obtain ⟨_, _, one, $h:ident⟩ := next
   simp only [store64_ok, store32_ok, store16_ok, store8_ok, put64_ok] at one
   rw [one] at $h:ident
   clear one))

/-! ### What a step leaves alone -/

/-- `t` came from `s` by writing, from the stack pointer of `s` on, to the `n` bytes at `p` at most. The
    clock of the transaction is the same. -/
structure Frame (p n k : Nat) (s t : SvmState) : Prop where
  mem : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → x.toNat < p ∨ p + n ≤ x.toNat → t.mem x = s.mem x
  low : t.stackSp.toNat ≤ s.stackSp.toNat
  room : s.stackSp.toNat ≤ t.stackSp.toNat + k
  slot : t.slot = s.slot
  time : t.unixTimestamp = s.unixTimestamp

theorem Frame.refl (p n : Nat) (s : SvmState) : Frame p n 0 s s :=
  ⟨fun _ _ _ => rfl, Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩

theorem Frame.trans {p n j k : Nat} {s t u : SvmState} (a : Frame p n j s t) (b : Frame p n k t u) : Frame p n (j + k) s u :=
  ⟨fun x h o => (b.mem x (Nat.le_trans a.low h) o).trans (a.mem x h o), Nat.le_trans b.low a.low,
    by have := a.room; have := b.room; omega, b.slot.trans a.slot, b.time.trans a.time⟩

theorem Frame.more {p n j k : Nat} {s t : SvmState} (a : Frame p n j s t) (h : j ≤ k) : Frame p n k s t :=
  { a with room := Nat.le_trans a.room (by omega) }

/-- A step that only used new stack also leaves any block alone. -/
theorem Frame.any {k : Nat} {s t : SvmState} (a : Frame 0 0 k s t) (p n : Nat) : Frame p n k s t :=
  { a with mem := fun x h _ => a.mem x h (Or.inr (by omega)) }

/-- Writes inside the block. -/
theorem Frame.inside {p n k a m : Nat} {s t u : SvmState} (h : Frame p n k s t) (w : Wrote a m t u)
    (lo : p ≤ a) (hi : a + m ≤ p + n) (still : u.slot = t.slot ∧ u.unixTimestamp = t.unixTimestamp) : Frame p n k s u :=
  ⟨fun x hx o => (w.mem x (by omega)).trans (h.mem x hx o), by rw [w.sp]; exact h.low, by rw [w.sp]; exact h.room,
    still.1.trans h.slot, still.2.trans h.time⟩

/-- Writes into stack that was free in `s`. -/
theorem Frame.below {p n k a m : Nat} {s t u : SvmState} (h : Frame p n k s t) (w : Wrote a m t u)
    (hi : a + m ≤ s.stackSp.toNat) (still : u.slot = t.slot ∧ u.unixTimestamp = t.unixTimestamp) : Frame p n k s u :=
  ⟨fun x hx o => (w.mem x (Or.inr (by omega))).trans (h.mem x hx o), by rw [w.sp]; exact h.low, by rw [w.sp]; exact h.room,
    still.1.trans h.slot, still.2.trans h.time⟩

theorem Frame.put {p n k : Nat} {s t : SvmState} {q v : UInt64} (h : Frame p n k s t) (lo : p ≤ q.toNat)
    (hi : q.toNat + 8 ≤ p + n) (w : q.toNat + 8 < 2 ^ 64) : Frame p n k s (t.writeU64 q v) :=
  h.inside (wrote64 t w) lo hi ⟨rfl, rfl⟩

/-! ### The clock of the transaction -/

/-- The sysvars the program reads are those of `s`. -/
abbrev Still (s t : SvmState) : Prop := t.slot = s.slot ∧ t.unixTimestamp = s.unixTimestamp

theorem writeBytes_still (bs : List UInt8) : ∀ (s : SvmState) (p : UInt64), Still s (s.writeBytes p bs) := by
  induction bs with
  | nil => intro s p; exact ⟨rfl, rfl⟩
  | cons b bs ih => intro s p; exact ih (s.writeU8 p b) (p + 1)

theorem sha_still {v n o rc : UInt64} {s t : SvmState} (h : sysSha256 v n o s = .ok rc t) : Still s t := by
  unfold sysSha256 at h
  split at h
  · cases h
  simp only [SvmStep.ok.injEq] at h
  rw [← h.2]; exact writeBytes_still _ _ _

theorem result_still_clock {a b rc : UInt64} {s t : SvmState} {r : Option (List UInt8 × UInt8)} (h : applyPdaResult a b s r = .ok rc t) :
    Still s t := by
  unfold applyPdaResult at h
  cases r with
  | none => simp only [SvmStep.ok.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl⟩
  | some r =>
    obtain ⟨d, y⟩ := r
    dsimp only at h
    split at h
    · cases h
    simp only [SvmStep.ok.injEq] at h
    rw [← h.2]; exact writeBytes_still d (s.writeU8 b y) a

theorem find_still {v n g a b rc : UInt64} {s t : SvmState} (h : sysTryFindProgramAddress v n g a b s = .ok rc t) : Still s t := by
  unfold sysTryFindProgramAddress tryFindPdaDecoded at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · simp only [SvmStep.ok.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl⟩
  · exact result_still_clock h

/-! ### Reads of memory that kept its bytes -/

theorem Frame.r64 {p n k : Nat} {s t : SvmState} (f : Frame p n k s t) {x : UInt64} (h : s.stackSp.toNat ≤ x.toNat)
    (o : x.toNat + 8 ≤ p ∨ p + n ≤ x.toNat) (w : x.toNat + 8 ≤ 2 ^ 64) : t.readU64 x = s.readU64 x :=
  read64_same w (fun a a1 a2 => f.mem a (Nat.le_trans h a1) (by omega))

theorem Frame.r8 {p n k : Nat} {s t : SvmState} (f : Frame p n k s t) {x : UInt64} (h : s.stackSp.toNat ≤ x.toNat)
    (o : x.toNat < p ∨ p + n ≤ x.toNat) : t.readU8 x = s.readU8 x := f.mem x h o

/-- `x` is the address of an account the runtime passed: above the free stack, and far below the end of
    the address space. -/
def Acct (s : SvmState) (x : UInt64) : Prop := s.stackSp.toNat ≤ x.toNat ∧ x.toNat < 2 ^ 62

theorem at_ {x o : UInt64} {s : SvmState} (a : Acct s x) (h : o.toNat ≤ 4096) : (x + o).toNat = x.toNat + o.toNat :=
  plus (by have := a.2; omega)

theorem Acct.step {p n k : Nat} {s t : SvmState} {x : UInt64} (a : Acct s x) (f : Frame p n k s t) : Acct t x :=
  ⟨Nat.le_trans f.low a.1, a.2⟩

theorem word {k : Nat} {s t : SvmState} (f : Frame 0 0 k s t) {x o : UInt64} (a : Acct s x) (h : o.toNat ≤ 4096) :
    t.readU64 (x + o) = s.readU64 (x + o) := by
  have e := at_ a h
  have h1 := a.1; have h2 := a.2
  exact f.r64 (by omega) (Or.inr (by omega)) (by omega)

theorem byte {k : Nat} {s t : SvmState} (f : Frame 0 0 k s t) {x o : UInt64} (a : Acct s x) (h : o.toNat ≤ 4096) :
    t.readU8 (x + o) = s.readU8 (x + o) := by
  have e := at_ a h
  have h1 := a.1
  exact f.r8 (by omega) (Or.inr (by omega))

theorem half {k : Nat} {s t : SvmState} (f : Frame 0 0 k s t) {x o : UInt64} (a : Acct s x) (h : o.toNat ≤ 4096) :
    t.readU16 (x + o) = s.readU16 (x + o) := by
  have e := at_ a h
  have h1 := a.1; have h2 := a.2
  have e1 : (x + o + 1).toNat = x.toNat + o.toNat + 1 := by rw [plus (by simp; omega), e]; rfl
  simp only [SvmState.readU16, f.mem (x + o) (by omega) (Or.inr (by omega)), f.mem (x + o + 1) (by omega) (Or.inr (by omega))]

/-! ### Stack blocks -/

theorem alloc_frame {n p : UInt64} {s t : SvmState} (h : stackAlloc n s = .ok p t) (k : (n + 7) &&& 0xFFFFFFFFFFFFFFF8 = n)
    (room : n.toNat ≤ s.stackSp.toNat) : p.toNat + n.toNat = s.stackSp.toNat ∧ t.stackSp = p ∧ Frame 0 0 n.toNat s t := by
  obtain ⟨e, sp, u⟩ := alloc_ok h k room
  have still : Still s t := by
    simp only [stackAlloc, rawStackAlloc, SvmStep.ok.injEq] at h
    rw [← h.2]; exact ⟨rfl, rfl⟩
  exact ⟨e, sp, ⟨fun x hx _ => u.mem x hx, u.low, u.room, still.1, still.2⟩⟩

/-! ### The helpers that derive an address -/

theorem more64 {p o v : UInt64} {n : Nat} {s u : SvmState} (a : Wrote p.toNat n s u) (l : o.toNat + 8 ≤ n) (w : p.toNat + n < 2 ^ 64) :
    Wrote p.toNat n s (u.writeU64 (p + o) v) := a.also (in64 l w)
theorem more32 {p o : UInt64} {v : UInt32} {n : Nat} {s u : SvmState} (a : Wrote p.toNat n s u) (l : o.toNat + 4 ≤ n) (w : p.toNat + n < 2 ^ 64) :
    Wrote p.toNat n s (u.writeU32 (p + o) v) := a.also (in32 l w)
theorem more8 {p o : UInt64} {v : UInt8} {n : Nat} {s u : SvmState} (a : Wrote p.toNat n s u) (l : o.toNat + 1 ≤ n) (w : p.toNat + n < 2 ^ 64) :
    Wrote p.toNat n s (u.writeU8 (p + o) v) := a.also (in8 l w)
theorem more16 {p o : UInt64} {v : UInt16} {n : Nat} {s u : SvmState} (a : Wrote p.toNat n s u) (l : o.toNat + 2 ≤ n) (w : p.toNat + n < 2 ^ 64) :
    Wrote p.toNat n s (u.writeU16 (p + o) v) := by
  have e : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have e1 : (p + o + 1).toNat = p.toNat + o.toNat + 1 := by rw [plus (by rw [e]; simp; omega), e]; rfl
  exact (a.also ((wrote8 u (p := p + o)).wide (by omega) (by omega))).also ((wrote8 _ (p := p + o + 1)).wide (by omega) (by omega))

theorem Wrote.none (a n : Nat) (s : SvmState) : Wrote a n s s := ⟨fun _ _ => rfl, rfl, rfl⟩

/-- Closes `Wrote p n s t` for a `t` that is `s` after writes at offsets of `p`. -/
macro "writes" : tactic => `(tactic|
  (try simp only [UInt64.add_assoc]
   repeat (first
     | with_reducible exact Wrote.none _ _ _
     | with_reducible refine more64 ?_ (by decide) (by omega)
     | with_reducible refine more32 ?_ (by decide) (by omega)
     | with_reducible refine more16 ?_ (by decide) (by omega)
     | with_reducible refine more8 ?_ (by decide) (by omega))))

theorem seedDiff_frame {packed seed len program target v : UInt64} {s t : SvmState}
    (h : seedDiff packed seed len program target s = .ok v t) (room : 168 ≤ s.stackSp.toNat) : Frame 0 0 168 s t := by
  unfold seedDiff at h
  obtain ⟨p, u, al, h⟩ := bind_ok.mp h
  obtain ⟨e, _, a⟩ := alloc_frame al (by decide) room
  have e : p.toNat + 168 = s.stackSp.toNat := e
  have lim := s.stackSp.toNat_lt
  simp only [addressTail, part, bind_ok, store64_ok, store32_ok, store8_ok, exists_eq_left, exists_const] at h
  obtain ⟨rc, x, sha, _, y, req, b, z, eq, h⟩ := h
  obtain ⟨-, rfl⟩ := require_ok.mp req
  obtain ⟨-, rfl⟩ := (pubkeyEq_ok_iff ..).mp eq
  have same : t = z := by split at h <;> exact (pure_ok.mp h).2
  subst same
  have o : (p + 136).toNat = p.toNat + (136 : UInt64).toNat := plus (by simp; omega)
  have n : (136 : UInt64).toNat = 136 := rfl
  refine a.below (a := p.toNat) (m := 168) (Wrote.also ?_ (in_sha sha (by decide) (by omega))) (by omega) ?_
  · writes
  · exact ⟨(sha_still sha).1, (sha_still sha).2⟩

theorem recordDiff_frame {packed d program target v : UInt64} {s t : SvmState}
    (h : recordDiff packed d program target s = .ok v t) (room : 168 ≤ s.stackSp.toNat) : Frame 0 0 168 s t := by
  unfold recordDiff at h
  obtain ⟨p, u, al, h⟩ := bind_ok.mp h
  obtain ⟨e, _, a⟩ := alloc_frame al (by decide) room
  have e : p.toNat + 168 = s.stackSp.toNat := e
  have lim := s.stackSp.toNat_lt
  simp only [addressTail, part, bind_ok, store64_ok, store32_ok, store8_ok, exists_eq_left, exists_const] at h
  obtain ⟨rc, x, sha, _, y, req, b, z, eq, h⟩ := h
  obtain ⟨-, rfl⟩ := require_ok.mp req
  obtain ⟨-, rfl⟩ := (pubkeyEq_ok_iff ..).mp eq
  have same : t = z := by split at h <;> exact (pure_ok.mp h).2
  subst same
  have o : (p + 136).toNat = p.toNat + (136 : UInt64).toNat := plus (by simp; omega)
  have n : (136 : UInt64).toNat = 136 := rfl
  refine a.below (a := p.toNat) (m := 168) (Wrote.also ?_ (in_sha sha (by decide) (by omega))) (by omega) ?_
  · writes
  · exact ⟨(sha_still sha).1, (sha_still sha).2⟩

theorem unitSeedDiff_frame {packed mint unit program target v : UInt64} {s t : SvmState}
    (h : unitSeedDiff packed mint unit program target s = .ok v t) (room : 168 ≤ s.stackSp.toNat) : Frame 0 0 168 s t := by
  unfold unitSeedDiff at h
  obtain ⟨p, u, al, h⟩ := bind_ok.mp h
  obtain ⟨e, _, a⟩ := alloc_frame al (by decide) room
  have e : p.toNat + 168 = s.stackSp.toNat := e
  have lim := s.stackSp.toNat_lt
  simp only [addressTail, part, bind_ok, store64_ok, store32_ok, store8_ok, exists_eq_left, exists_const] at h
  obtain ⟨rc, x, sha, _, y, req, b, z, eq, h⟩ := h
  obtain ⟨-, rfl⟩ := require_ok.mp req
  obtain ⟨-, rfl⟩ := (pubkeyEq_ok_iff ..).mp eq
  have same : t = z := by split at h <;> exact (pure_ok.mp h).2
  subst same
  have o : (p + 136).toNat = p.toNat + (136 : UInt64).toNat := plus (by simp; omega)
  have n : (136 : UInt64).toNat = 136 := rfl
  refine a.below (a := p.toNat) (m := 168) (Wrote.also ?_ (in_sha sha (by decide) (by omega))) (by omega) ?_
  · writes
  · exact ⟨(sha_still sha).1, (sha_still sha).2⟩

/-! ### Accounts of this program -/

/-- Owner, exact size and magic, as the account stands in `s`. -/
def IsOf (s : SvmState) (program a size magic : UInt64) : Prop :=
  readPubkey s (a + 40) = readPubkey s program ∧ s.readU64 (a + 80) = size ∧ s.readU64 (a + 88) = magic

theorem owned_ok {a program size magic err d : UInt64} {s t : SvmState} (h : owned a program size magic err s = .ok d t) :
    t = s ∧ d = a + 88 ∧ IsOf s program a size magic := by
  unfold owned at h
  obtain ⟨b, x, eq, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := (pubkeyEq_ok_iff ..).mp eq
  simp only [bind_ok, require_ok, len_ok, load64_ok, pure_ok] at h
  obtain ⟨_, _, ⟨own, rfl⟩, len, _, ⟨rfl, rfl⟩, _, _, ⟨size_, rfl⟩, magic_, _, ⟨rfl, rfl⟩, _, _, ⟨mg, rfl⟩, rfl, rfl⟩ := h
  refine ⟨rfl, rfl, of_decide_eq_true own, ?_, ?_⟩
  · simpa using size_
  · have := mg; simp [AccountView.dataPtr, ABI.accDataOffset] at this; exact this

theorem recordOf_ok {a program d : UInt64} {s t : SvmState} (h : recordOf a program s = .ok d t) (room : 168 ≤ s.stackSp.toNat) :
    d = a + 88 ∧ IsOf s program a recordSize recordMagic ∧ Frame 0 0 168 s t := by
  unfold recordOf at h
  obtain ⟨_, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl, isof⟩ := owned_ok o
  simp only [bind_ok, load16_ok, load8_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, diff, u, run, h⟩ := h
  have f := recordDiff_frame run room
  simp only [require_ok, load64_ok, pure_ok] at h
  obtain ⟨_, _, ⟨-, rfl⟩, _, _, ⟨-, rfl⟩, _, _, ⟨-, rfl⟩, rfl, rfl⟩ := h
  exact ⟨rfl, isof, f⟩

theorem requireCleanRef_ok {d : UInt64} {u : Unit} {s t : SvmState} (h : requireCleanRef d s = .ok u t) : t = s := by
  unfold requireCleanRef at h
  simp only [bind_ok, require_ok, load64_ok, load32_ok, load8_ok] at h
  obtain ⟨_, _, ⟨-, rfl⟩, _, _, ⟨-, rfl⟩, _, _, ⟨-, rfl⟩, _, _, ⟨-, rfl⟩, -, rfl⟩ := h
  rfl

theorem mintRefOf_ok {a program errors d : UInt64} {s t : SvmState} (h : mintRefOf a program errors s = .ok d t)
    (room : 168 ≤ s.stackSp.toNat) : d = a + 88 ∧ IsOf s program a mintRefSize mintRefMagic ∧ Frame 0 0 168 s t := by
  unfold mintRefOf at h
  obtain ⟨_, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl, isof⟩ := owned_ok o
  simp only [bind_ok, load8_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, diff, u, run, h⟩ := h
  have f := seedDiff_frame run room
  simp only [require_ok, pure_ok] at h
  obtain ⟨_, _, ⟨-, rfl⟩, _, v, clean, rfl, rfl⟩ := h
  have := requireCleanRef_ok clean
  subst this
  exact ⟨rfl, isof, f⟩

/-! ### The age limit -/

/-- The bounds of `requireFresh` at slot `slot` and time `now`. -/
def Fresh (signed time slot now : UInt64) : Prop :=
  signed ≤ slot ∧ slot - signed ≤ MAX_AGE_SLOTS ∧ now >>> 63 = 0 ∧ time >>> 63 = 0 ∧
    if time > now then time - now ≤ MAX_AHEAD_SECONDS else now - time ≤ MAX_AGE_SECONDS

theorem requireFresh_ok {signed time clock : UInt64} {u : Unit} {s t : SvmState} (h : requireFresh signed time clock s = .ok u t) :
    t = s ∧ Fresh signed time (s.readU64 (clock + 0)) (s.readU64 (clock + 8)) := by
  unfold requireFresh at h
  simp only [bind_ok, require_ok, load64_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨age, rfl⟩, _, _, ⟨tops, rfl⟩, h⟩ := h
  rw [Bool.and_eq_true] at age tops
  have a1 := of_decide_eq_true age.1
  have a2 := of_decide_eq_true age.2
  have t1 := beq_iff_eq.mp tops.1
  have t2 := beq_iff_eq.mp tops.2
  split at h
  · next c =>
    obtain ⟨w, rfl⟩ := require_ok.mp h
    exact ⟨rfl, a1, a2, t1, t2, by rw [ite_eq_left c]; exact of_decide_eq_true w⟩
  · next c =>
    obtain ⟨w, rfl⟩ := require_ok.mp h
    exact ⟨rfl, a1, a2, t1, t2, by rw [ite_eq_right c]; exact of_decide_eq_true w⟩

theorem clock_reads {c : UInt64} {s t : SvmState} {rc : UInt64} (h : sysGetClock c s = .ok rc t) (z : rc = 0)
    (w : c.toNat + 40 < 2 ^ 64) : t.readU64 (c + 0) = s.slot ∧ t.readU64 (c + 32) = s.unixTimestamp ∧ Still s t := by
  unfold sysGetClock at h
  split at h
  · cases h; exact absurd z (by decide)
  split at h
  · cases h
  cases h
  have at' (o : UInt64) (l : o.toNat + 8 ≤ 40) : (c + o).toNat = c.toNat + o.toNat := plus (by omega)
  have a0 := at' 0 (by decide); have a8 := at' 8 (by decide); have a16 := at' 16 (by decide)
  have a24 := at' 24 (by decide); have a32 := at' 32 (by decide)
  have n0 : (0 : UInt64).toNat = 0 := rfl
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have n24 : (24 : UInt64).toNat = 24 := rfl
  have n32 : (32 : UInt64).toNat = 32 := rfl
  have e : c + 0 = c := UInt64.add_zero c
  have skip (u : SvmState) (q r v : UInt64) (hq : q.toNat + 8 < 2 ^ 64) (hr : r.toNat + 8 ≤ 2 ^ 64)
      (d : q.toNat + 8 ≤ r.toNat ∨ r.toNat + 8 ≤ q.toNat) : (u.writeU64 q v).readU64 r = u.readU64 r :=
    (wrote64 (p := q) (v := v) u (by omega)).r64 (by omega) (by omega)
  refine ⟨?_, ?_, rfl, rfl⟩
  · rw [e]
    rw [skip _ (c + 32) c _ (by omega) (by omega) (by omega), skip _ (c + 24) c _ (by omega) (by omega) (by omega),
      skip _ (c + 16) c _ (by omega) (by omega) (by omega), skip _ (c + 8) c _ (by omega) (by omega) (by omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  · exact SvmState.readU64_writeU64_same _ _ _

/-- `readClock` leaves the slot and time of the transaction at `out`. -/
theorem readClock_ok {out : UInt64} {u : Unit} {s t : SvmState} (h : readClock out s = .ok u t) (room : 40 ≤ s.stackSp.toNat)
    (above : s.stackSp.toNat ≤ out.toNat) (w : out.toNat + 16 < 2 ^ 62) :
    t.readU64 (out + 0) = s.slot ∧ t.readU64 (out + 8) = s.unixTimestamp ∧ Frame out.toNat 16 40 s t := by
  unfold readClock at h
  obtain ⟨c, s1, al, h⟩ := bind_ok.mp h
  obtain ⟨e, _, a⟩ := alloc_frame al (by decide) room
  have e : c.toNat + 40 = s.stackSp.toNat := e
  have lim := s.stackSp.toNat_lt
  obtain ⟨rc, s2, sys, h⟩ := bind_ok.mp h
  obtain ⟨_, s3, req, h⟩ := bind_ok.mp h
  obtain ⟨z, e3⟩ := require_ok.mp req
  subst s3
  simp only [bind_ok, load64_ok, store64_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, rfl, _, _, ⟨rfl, rfl⟩, rfl⟩ := h
  have z : rc = 0 := beq_iff_eq.mp z
  obtain ⟨r0, r32, st⟩ := clock_reads sys z (by omega)
  have wr := clock_wrote sys (by omega)
  have o0 : (out + 0).toNat = out.toNat := by rw [UInt64.add_zero]
  have o8 : (out + 8).toNat = out.toNat + 8 := plus (by simp; omega)
  have c32 : (c + 32).toNat = c.toNat + 32 := plus (by simp; omega)
  have first (x : SvmState) (v : UInt64) : (x.writeU64 (out + 0) v).readU64 (c + 32) = x.readU64 (c + 32) :=
    (wrote64 (p := out + 0) x (by omega)).r64 (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [(wrote64 (p := out + 8) _ (by omega)).r64 (p := out + 0) (by omega) (by omega)]
    exact (SvmState.readU64_writeU64_same _ _ _).trans (r0.trans a.slot)
  · rw [SvmState.readU64_writeU64_same, first]; exact r32.trans a.time
  · refine Frame.put (Frame.put ((a.any out.toNat 16).below wr (by omega) st) (by omega) (by omega) (by omega))
      (by omega) (by omega) (by omega)

/-! ### One round from two records -/

/-- The three words of a digest. -/
def digestAt (s : SvmState) (p : UInt64) : UInt64 × UInt64 × UInt64 := (s.readU64 p, s.readU64 (p + 8), s.readU64 (p + 16))

theorem digestEq_ok {a b : UInt64} {r : Bool} {s t : SvmState} (h : digestEq a b s = .ok r t) :
    t = s ∧ (r = true → digestAt s a = digestAt s b) := by
  unfold digestEq at h
  simp only [bind_ok, load64_ok, pure_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := h
  refine ⟨rfl, fun e => ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq, UInt64.add_zero] at e
  simp only [digestAt, Prod.mk.injEq]
  exact ⟨e.1.1, e.1.2, e.2⟩

/-- Two records of one round of two venues, as they stand in `s` at `a` and `b`. -/
structure SameRound (s : SvmState) (a b : UInt64) : Prop where
  mint : readPubkey s (a + Rec.mint) = readPubkey s (b + Rec.mint)
  venues : s.readU16 (a + Rec.venue) ≠ s.readU16 (b + Rec.venue)
  obsSlot : s.readU64 (a + Rec.obsSlot) = s.readU64 (b + Rec.obsSlot)
  obsTime : s.readU64 (a + Rec.obsTime) = s.readU64 (b + Rec.obsTime)
  unit : s.readU8 (a + Rec.unit) = s.readU8 (b + Rec.unit)
  flags : s.readU8 (a + Rec.flags) = s.readU8 (b + Rec.flags)
  digest : digestAt s (a + Rec.pairDigest) = digestAt s (b + Rec.pairDigest)

theorem requireSameRound_ok {a b : UInt64} {u : Unit} {s t : SvmState} (h : requireSameRound a b s = .ok u t) :
    t = s ∧ SameRound s a b := by
  unfold requireSameRound at h
  ld h; req mint h
  ld h; ld h; req decimals h
  ld h; ld h; req venues h
  ld h; req pools h
  ld h; ld h; req peers h
  ld h; req peerA h
  ld h; req peerB h
  ld h; ld h; req slot h
  ld h; ld h; req time h
  ld h; ld h; req unit h
  ld h; ld h; req flags h
  obtain ⟨_, _, one, h⟩ := bind_ok.mp h
  obtain ⟨dg, rfl⟩ := require_ok.mp h
  unfold digestEq at one
  ld one; ld one; ld one; ld one; ld one; ld one
  obtain ⟨value, state⟩ := pure_ok.mp one
  subst value state
  exact ⟨rfl, of_decide_eq_true mint, bne_iff_ne.mp venues, beq_iff_eq.mp slot, beq_iff_eq.mp time, beq_iff_eq.mp unit,
    beq_iff_eq.mp flags, by
      simp only [Bool.and_eq_true, beq_iff_eq, UInt64.add_zero] at dg
      simp only [digestAt, Prod.mk.injEq]
      exact ⟨dg.1.1, dg.1.2, dg.2⟩⟩

/-! ### The block of the round -/

theorem Frame.widen {p n k q m : Nat} {s t : SvmState} (f : Frame p n k s t) (lo : q ≤ p) (hi : p + n ≤ q + m) : Frame q m k s t :=
  { f with mem := fun x h o => f.mem x h (by omega) }

theorem Frame.u64 {p n k : Nat} {s t : SvmState} {q v : UInt64} (h : Frame p n k s t) (c : UInt64) (l : p ≤ q.toNat + c.toNat)
    (u : q.toNat + c.toNat + 8 ≤ p + n) (w : q.toNat + c.toNat + 8 < 2 ^ 64) : Frame p n k s (t.writeU64 (q + c) v) := by
  have e : (q + c).toNat = q.toNat + c.toNat := plus (by omega)
  exact h.put (by omega) (by omega) (by omega)

/-- `rnd` is a block of 144 bytes above the free stack. -/
def Block (s : SvmState) (rnd : UInt64) : Prop := s.stackSp.toNat ≤ rnd.toNat ∧ rnd.toNat + 144 < 2 ^ 62

/-- The data of a record lies past the block: the block is stack and the record is in an account. -/
def Past (rnd a : UInt64) : Prop := rnd.toNat + 144 ≤ a.toNat ∧ a.toNat < 2 ^ 62

theorem Block.step {p n k : Nat} {s t : SvmState} {rnd : UInt64} (b : Block s rnd) (f : Frame p n k s t) : Block t rnd :=
  ⟨Nat.le_trans f.low b.1, b.2⟩

theorem Block.at_ {s : SvmState} {rnd o : UInt64} (b : Block s rnd) (h : o.toNat ≤ 4096) : (rnd + o).toNat = rnd.toNat + o.toNat :=
  plus (by have := b.2; omega)

theorem Past.at_ {rnd a o : UInt64} (p : Past rnd a) (h : o.toNat ≤ 4096) : (a + o).toNat = a.toNat + o.toNat :=
  plus (by have := p.2; omega)

/-- A field of a record after steps that wrote into the block and into free stack. -/
theorem kept64 {p n k : Nat} {s t : SvmState} {rnd a o : UInt64} (f : Frame p n k s t) (b : Block s rnd) (q : Past rnd a)
    (_lo : rnd.toNat ≤ p) (hi : p + n ≤ rnd.toNat + 144) (h : o.toNat ≤ 4096) : t.readU64 (a + o) = s.readU64 (a + o) := by
  have e := q.at_ h
  have := q.1; have := q.2; have := b.1
  exact f.r64 (by omega) (Or.inr (by omega)) (by omega)

theorem kept8 {p n k : Nat} {s t : SvmState} {rnd a o : UInt64} (f : Frame p n k s t) (b : Block s rnd) (q : Past rnd a)
    (_lo : rnd.toNat ≤ p) (hi : p + n ≤ rnd.toNat + 144) (h : o.toNat ≤ 4096) : t.readU8 (a + o) = s.readU8 (a + o) := by
  have e := q.at_ h
  have := q.1; have := q.2; have := b.1
  exact f.r8 (by omega) (Or.inr (by omega))

/-- A word of the block after steps that wrote elsewhere: into free stack, or into another part of the block. -/
theorem held {p n k : Nat} {s t : SvmState} {rnd o : UInt64} (f : Frame p n k s t) (b : Block s rnd) (h : o.toNat + 8 ≤ 144)
    (d : rnd.toNat + o.toNat + 8 ≤ p ∨ p + n ≤ rnd.toNat + o.toNat) : t.readU64 (rnd + o) = s.readU64 (rnd + o) := by
  have e := b.at_ (o := o) (by omega)
  have := b.1; have := b.2
  exact f.r64 (by omega) (by omega) (by omega)

/-- Reading a word after writing another one of the same block. -/
theorem other {s : SvmState} {p i j v : UInt64} (w : p.toNat + 4096 < 2 ^ 64) (hi : i.toNat + 8 ≤ 4096) (hj : j.toNat + 8 ≤ 4096)
    (d : j.toNat + 8 ≤ i.toNat ∨ i.toNat + 8 ≤ j.toNat) : (s.writeU64 (p + i) v).readU64 (p + j) = s.readU64 (p + j) := by
  have ei : (p + i).toNat = p.toNat + i.toNat := plus (by omega)
  have ej : (p + j).toNat = p.toNat + j.toNat := plus (by omega)
  exact (wrote64 (p := p + i) (v := v) s (by omega)).r64 (by omega) (by omega)

theorem same {s : SvmState} {a v : UInt64} : (s.writeU64 a v).readU64 a = v := SvmState.readU64_writeU64_same s a v

theorem pubkeyCopy_wrote {dst src : UInt64} {u : Unit} {s t : SvmState} (h : pubkeyCopy dst src s = .ok u t)
    (w : dst.toNat + 32 < 2 ^ 64) : Wrote dst.toNat 32 s t ∧ Still s t := by
  unfold pubkeyCopy at h
  ld h; wr h; ld h; wr h; ld h; wr h; ld h
  obtain rfl := put64_ok.mp h
  refine ⟨?_, rfl, rfl⟩
  have e : dst = dst + 0 := (UInt64.add_zero dst).symm
  refine more64 (more64 (more64 ?_ (by decide) w) (by decide) w) (by decide) w
  have := in64 (p := dst) (o := 0) (n := 32) (s := s) (v := s.readU64 src) (by decide) w
  rwa [← e] at this

theorem writeLeg_wrote {leg r rnd : UInt64} {u : Unit} {s t : SvmState} (h : writeLeg leg r rnd s = .ok u t)
    (w : leg.toNat + 75 < 2 ^ 64) : Wrote leg.toNat 75 s t ∧ Still s t := by
  unfold writeLeg at h
  have l2 : (leg + 2).toNat = leg.toNat + 2 := plus (by simp; omega)
  ld h; wr h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, s2, pk, h⟩ := next
  obtain ⟨wk, still⟩ := pubkeyCopy_wrote pk (by omega)
  have first : Wrote leg.toNat 75 s s2 := by
    have a : Wrote leg.toNat 75 s (s.writeU16 (leg + 0) (s.readU16 (r + Rec.venue))) := more16 (o := 0) (Wrote.none _ _ _) (by decide) w
    exact a.also (wk.wide (by omega) (by omega))
  ld h; wr h; ld h; wr h; ld h; wr h; ld h; wr h; ld h; wr h; ld h
  obtain rfl := store64_ok.mp h
  refine ⟨?_, still.1, still.2⟩
  refine more64 (more64 (more64 (more64 (more64 (more8 first ?_ w) ?_ w) ?_ w) ?_ w) ?_ w) ?_ w <;> decide

theorem requireDigest_frame {first second rnd : UInt64} {u : Unit} {s t : SvmState} (h : requireDigest first second rnd s = .ok u t)
    (room : 256 ≤ s.stackSp.toNat) : Frame 0 0 256 s t := by
  unfold requireDigest at h
  obtain ⟨p, a0, al, h⟩ := bind_ok.mp h
  obtain ⟨e, _, a⟩ := alloc_frame al (by decide) room
  have e : p.toNat + 256 = s.stackSp.toNat := e
  have lim := s.stackSp.toNat_lt
  have w : p.toNat + 256 < 2 ^ 64 := by omega
  wr h; wr h; wr h; ld h; wr h; ld h; wr h; ld h; wr h
  have o31 : (p + 31).toNat = p.toNat + 31 := plus (by simp; omega)
  have o106 : (p + 106).toNat = p.toNat + 106 := plus (by simp; omega)
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, s7, leg1, h⟩ := next
  obtain ⟨w1, still1⟩ := writeLeg_wrote leg1 (by omega)
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, s8, leg2, h⟩ := next
  obtain ⟨w2, still2⟩ := writeLeg_wrote leg2 (by omega)
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, _, both, h⟩ := next
  simp only [part, bind_ok, store64_ok, UInt64.reduceMul, UInt64.zero_add, UInt64.add_zero, UInt64.add_assoc,
    UInt64.reduceAdd] at both
  obtain ⟨_, _, rfl, rfl⟩ := both
  have next := bind_ok.mp h
  clear h
  obtain ⟨rc, x, sha, h⟩ := next
  req sent h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, z, dg, h⟩ := next
  obtain ⟨ez, -⟩ := digestEq_ok dg
  obtain ⟨-, et⟩ := require_ok.mp h
  rw [et, ez]
  have o184 : (p + 184).toNat = p.toNat + 184 := plus (by simp; omega)
  have l3 : Wrote p.toNat 256 a0 x := by
    refine Wrote.also ?_ (in_sha sha (by decide) w)
    refine more64 (o := 192) (more64 (o := 184)
      (Wrote.also (Wrote.also ?_ (w1.wide (by omega) (by omega))) (w2.wide (by omega) (by omega))) (by decide) w) (by decide) w
    writes
  refine a.below l3 (by omega) ?_
  have st := sha_still sha
  exact ⟨st.1.trans (still2.1.trans still1.1), st.2.trans (still2.2.trans still1.2)⟩

/-! ### Reads of account data, whatever a step wrote below it -/

theorem Past.acct {s : SvmState} {rnd a : UInt64} (b : Block s rnd) (q : Past rnd a) : Acct s a :=
  ⟨Nat.le_trans b.1 (by have := q.1; omega), q.2⟩

theorem far64 {p n k : Nat} {s t : SvmState} (f : Frame p n k s t) {a o : UInt64} (q : Acct s a) (l : p + n ≤ a.toNat)
    (h : o.toNat ≤ 4096) : t.readU64 (a + o) = s.readU64 (a + o) := by
  have e := at_ q h
  have := q.1; have := q.2
  exact f.r64 (by omega) (Or.inr (by omega)) (by omega)

theorem far8 {p n k : Nat} {s t : SvmState} (f : Frame p n k s t) {a o : UInt64} (q : Acct s a) (l : p + n ≤ a.toNat)
    (h : o.toNat ≤ 4096) : t.readU8 (a + o) = s.readU8 (a + o) := by
  have e := at_ q h
  have := q.1
  exact f.r8 (by omega) (Or.inr (by omega))

theorem far16 {p n k : Nat} {s t : SvmState} (f : Frame p n k s t) {a o : UInt64} (q : Acct s a) (l : p + n ≤ a.toNat)
    (h : o.toNat ≤ 4096) : t.readU16 (a + o) = s.readU16 (a + o) := by
  have e := at_ q h
  have h1 := q.1; have h2 := q.2
  have e1 : (a + o + 1).toNat = a.toNat + o.toNat + 1 := by rw [plus (by simp; omega), e]; rfl
  simp only [SvmState.readU16, f.mem (a + o) (by omega) (Or.inr (by omega)), f.mem (a + o + 1) (by omega) (Or.inr (by omega))]

theorem meanOf_comm (a b : UInt64) : meanOf a b = meanOf b a := by
  have h1 : min a b = min b a := by
    simp only [Min.min]; split <;> split <;> first | rfl | (apply UInt64.toNat_inj.mp; simp only [UInt64.le_iff_toNat_le] at *; omega)
  have h2 : max a b = max b a := by
    simp only [Max.max]; split <;> split <;> first | rfl | (apply UInt64.toNat_inj.mp; simp only [UInt64.le_iff_toNat_le] at *; omega)
  simp only [meanOf, distance, h1, h2]

/-! ### Price and confidence of one round -/

theorem venuePrice_ok {r rnd out : UInt64} {u : Unit} {s t : SvmState} (h : venuePrice r rnd out s = .ok u t)
    (w : out.toNat + 16 < 2 ^ 64) : Wrote out.toNat 16 s t ∧ Still s t ∧
      (s.readU64 (rnd + Rnd.flags) = 0 → t.readU64 (out + 0) = s.readU64 (r + Rec.price)) ∧
      (s.readU64 (rnd + Rnd.flags) ≠ 0 →
        t.readU64 (out + 0) = convertPrice (s.readU64 (r + Rec.price)) (s.readU64 (rnd + Rnd.wsolPrice)) ∧
          s.readU64 (rnd + Rnd.wsolPrice) ≠ 0) := by
  unfold venuePrice at h
  ld h; ld h; ld h
  have o8 : (out + 8).toNat = out.toNat + 8 := plus (by simp; omega)
  have o0 : (out + 0).toNat = out.toNat := by rw [UInt64.add_zero]
  have two (x : SvmState) (v c : UInt64) : Wrote out.toNat 16 x ((x.writeU64 (out + 0) v).writeU64 (out + 8) c) ∧
      Still x ((x.writeU64 (out + 0) v).writeU64 (out + 8) c) ∧
      ((x.writeU64 (out + 0) v).writeU64 (out + 8) c).readU64 (out + 0) = v := by
    refine ⟨more64 (more64 (Wrote.none _ _ _) (by decide) w) (by decide) w, ⟨rfl, rfl⟩, ?_⟩
    rw [(wrote64 (p := out + 8) _ (by omega)).r64 (p := out + 0) (by omega) (by omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  split at h
  · next z =>
    wr h
    obtain rfl := store64_ok.mp h
    obtain ⟨a, b, c⟩ := two s (s.readU64 (r + Rec.price)) (s.readU64 (r + Rec.conf))
    exact ⟨a, b, fun _ => c, fun n => absurd (beq_iff_eq.mp z) n⟩
  · next f =>
    ld h; ld h; req c1 h; req c2 h; req c3 h; wr h
    obtain rfl := store64_ok.mp h
    obtain ⟨a, b, c⟩ := two s (convertPrice (s.readU64 (r + Rec.price)) (s.readU64 (rnd + Rnd.wsolPrice)))
      (convertConf (s.readU64 (r + Rec.price)) (s.readU64 (r + Rec.conf)) (s.readU64 (rnd + Rnd.wsolPrice))
        (s.readU64 (rnd + Rnd.wsolConf)))
    refine ⟨a, b, fun z => absurd (beq_iff_eq.mpr z) f, fun _ => ⟨c, fun q => ?_⟩⟩
    rw [q] at c3
    have zero : convertPrice (s.readU64 (r + Rec.price)) 0 = 0 := by
      unfold convertPrice
      rw [UInt64.mul_zero]
      rfl
    rw [zero] at c3
    exact absurd c3 (by decide)

theorem venueDepth_ok {r rnd v : UInt64} {s t : SvmState} (h : venueDepth r rnd s = .ok v t) : t = s := by
  unfold venueDepth at h
  ld h; ld h
  split at h
  · exact (pure_ok.mp h).2
  · ld h; ld h; req c1 h; req c2 h
    exact (pure_ok.mp h).2

/-- Steps 6 to 9: the confidence is at most a twentieth of the price. The price is the middle of the two
    records' prices, or with a second hop the middle of the two converted with the WSOL price of the block. -/
theorem combine_ok {a b rnd : UInt64} {u : Unit} {s t : SvmState} (h : combine a b rnd s = .ok u t)
    (room : 32 ≤ s.stackSp.toNat) (blk : Block s rnd) (pa : Past rnd a) (pb : Past rnd b) :
    Frame rnd.toNat 32 32 s t ∧ t.readU64 (rnd + Rnd.conf) ≤ t.readU64 (rnd + Rnd.price) / 20 ∧
      (s.readU64 (rnd + Rnd.flags) = 0 →
        t.readU64 (rnd + Rnd.price) = meanOf (s.readU64 (a + Rec.price)) (s.readU64 (b + Rec.price))) ∧
      (s.readU64 (rnd + Rnd.flags) ≠ 0 →
        t.readU64 (rnd + Rnd.price) = meanOf (convertPrice (s.readU64 (a + Rec.price)) (s.readU64 (rnd + Rnd.wsolPrice)))
            (convertPrice (s.readU64 (b + Rec.price)) (s.readU64 (rnd + Rnd.wsolPrice))) ∧
          s.readU64 (rnd + Rnd.wsolPrice) ≠ 0) := by
  unfold combine at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨v, s1, al, h⟩ := next
  obtain ⟨e, _, fa⟩ := alloc_frame al (by decide) room
  have e : v.toNat + 32 = s.stackSp.toNat := e
  have lim := s.stackSp.toNat_lt
  have rb := blk.1; have rt := blk.2
  have o16 : (v + 16).toNat = v.toNat + 16 := plus (by simp; omega)
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, s2, p1, h⟩ := next
  obtain ⟨w1, st1, m1, n1⟩ := venuePrice_ok p1 (by omega)
  have f2 : Frame rnd.toNat 32 32 s s2 := (fa.any _ _).below w1 (by omega) st1
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, s3, p2, h⟩ := next
  obtain ⟨w2, st2, m2, n2⟩ := venuePrice_ok p2 (by omega)
  have f3 : Frame rnd.toNat 32 32 s s3 := f2.below w2 (by omega) st2
  have next := bind_ok.mp h
  clear h
  obtain ⟨da, s4, d1, h⟩ := next
  have := venueDepth_ok d1
  subst s4
  wr h
  have next := bind_ok.mp h
  clear h
  obtain ⟨db, s5, d2, h⟩ := next
  have := venueDepth_ok d2
  subst s5
  wr h; ld h; ld h; req agreeing h; req banded h; ld h; ld h; req narrow h; wr h
  obtain rfl := store64_ok.mp h
  have o (i : UInt64) (l : i.toNat ≤ 4096) : (rnd + i).toNat = rnd.toNat + i.toNat := blk.at_ l
  have d16 := o 16 (by decide)
  have d24 := o 24 (by decide)
  have d0 := o 0 (by decide)
  have d8 := o 8 (by decide)
  have n0 : (0 : UInt64).toNat = 0 := rfl
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have n24 : (24 : UInt64).toNat = 24 := rfl
  have vw (x : SvmState) (j c i : UInt64) (hj : j.toNat + 8 ≤ 32) (hi : i.toNat + 8 ≤ 32) :
      (x.writeU64 (rnd + j) c).readU64 (v + i) = x.readU64 (v + i) := by
    have ej := o j (by omega)
    have ei : (v + i).toNat = v.toNat + i.toNat := plus (by omega)
    exact (wrote64 (p := rnd + j) (v := c) x (by omega)).r64 (by omega) (by omega)
  have priceA : s.readU64 (rnd + Rnd.flags) = 0 → s3.readU64 (v + 0) = s.readU64 (a + Rec.price) := by
    intro z
    have z1 : s1.readU64 (rnd + Rnd.flags) = 0 :=
      (far64 fa (o := Rnd.flags) ⟨blk.1, by omega⟩ (by omega) (by decide)).trans z
    have v0 : (v + 0).toNat = v.toNat := by rw [UInt64.add_zero]
    rw [w2.r64 (p := v + 0) (by omega) (by omega), m1 z1]
    exact far64 fa (pa.acct blk) (by omega) (by decide)
  have priceB : s.readU64 (rnd + Rnd.flags) = 0 → s3.readU64 (v + 16) = s.readU64 (b + Rec.price) := by
    intro z
    have df := o Rnd.flags (by decide)
    have nf : (Rnd.flags).toNat = 64 := rfl
    have z2 : s2.readU64 (rnd + Rnd.flags) = 0 := by
      rw [f2.r64 (x := rnd + Rnd.flags) (by omega) (Or.inr (by omega)) (by omega)]; exact z
    have v16 : (v + 16 + 0) = v + 16 := UInt64.add_zero _
    have := m2 z2
    rw [v16] at this
    rw [this]
    exact far64 f2 (pb.acct blk) (by have := pb.1; omega) (by decide)
  have flagsAt : (Rnd.flags).toNat = 64 := rfl
  have quoteAt : (Rnd.wsolPrice).toNat = 104 := rfl
  have df := o Rnd.flags (by decide)
  have dq := o Rnd.wsolPrice (by decide)
  have flags1 : s1.readU64 (rnd + Rnd.flags) = s.readU64 (rnd + Rnd.flags) :=
    far64 fa (o := Rnd.flags) ⟨blk.1, by omega⟩ (by omega) (by decide)
  have quote1 : s1.readU64 (rnd + Rnd.wsolPrice) = s.readU64 (rnd + Rnd.wsolPrice) :=
    far64 fa (o := Rnd.wsolPrice) ⟨blk.1, by omega⟩ (by omega) (by decide)
  have flags2 : s2.readU64 (rnd + Rnd.flags) = s.readU64 (rnd + Rnd.flags) :=
    f2.r64 (x := rnd + Rnd.flags) (by omega) (Or.inr (by omega)) (by omega)
  have quote2 : s2.readU64 (rnd + Rnd.wsolPrice) = s.readU64 (rnd + Rnd.wsolPrice) :=
    f2.r64 (x := rnd + Rnd.wsolPrice) (by omega) (Or.inr (by omega)) (by omega)
  have hops : s.readU64 (rnd + Rnd.flags) ≠ 0 →
      s3.readU64 (v + 0) = convertPrice (s.readU64 (a + Rec.price)) (s.readU64 (rnd + Rnd.wsolPrice)) ∧
        s3.readU64 (v + 16) = convertPrice (s.readU64 (b + Rec.price)) (s.readU64 (rnd + Rnd.wsolPrice)) ∧
        s.readU64 (rnd + Rnd.wsolPrice) ≠ 0 := by
    intro n
    have one := n1 (by rw [flags1]; exact n)
    have two_ := n2 (by rw [flags2]; exact n)
    have v0 : (v + 0).toNat = v.toNat := by rw [UInt64.add_zero]
    have v16 : (v + 16 + 0) = v + 16 := UInt64.add_zero _
    have pa1 : s1.readU64 (a + Rec.price) = s.readU64 (a + Rec.price) := far64 fa (pa.acct blk) (by omega) (by decide)
    have pb2 : s2.readU64 (b + Rec.price) = s.readU64 (b + Rec.price) :=
      far64 f2 (pb.acct blk) (by have := pb.1; omega) (by decide)
    refine ⟨?_, ?_, quote1 ▸ one.2⟩
    · rw [w2.r64 (p := v + 0) (by omega) (by omega), one.1, pa1, quote1]
    · have h2 := two_.1
      rw [v16] at h2
      rw [h2, pb2, quote2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Frame.put (Frame.put (Frame.put (Frame.put f3 ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_ <;>
      simp only [Rnd.depthA, Rnd.depthB, Rnd.price, Rnd.conf, d16, d24, d0, d8, n16, n24, n0, n8] <;> omega
  · simp only [Rnd.conf, Rnd.price]
    rw [same, other (i := 8) (j := 0) (by omega) (by decide) (by decide) (by decide), same]
    exact of_decide_eq_true narrow
  · intro z
    simp only [Rnd.price]
    rw [other (i := 8) (j := 0) (by omega) (by decide) (by decide) (by decide), same,
      ← priceA z, ← priceB z]
    simp only [Rnd.depthA, Rnd.depthB]
    rw [vw _ 24 _ 0 (by decide) (by decide), vw _ 16 _ 0 (by decide) (by decide),
      vw _ 24 _ 16 (by decide) (by decide), vw _ 16 _ 16 (by decide) (by decide)]
  · intro n
    obtain ⟨first, second, nonzero⟩ := hops n
    refine ⟨?_, nonzero⟩
    simp only [Rnd.price]
    rw [other (i := 8) (j := 0) (by omega) (by decide) (by decide) (by decide), same, ← first, ← second]
    simp only [Rnd.depthA, Rnd.depthB]
    rw [vw _ 24 _ 0 (by decide) (by decide), vw _ 16 _ 0 (by decide) (by decide),
      vw _ 24 _ 16 (by decide) (by decide), vw _ 16 _ 16 (by decide) (by decide)]

theorem orderedRound_ok {a b rnd : UInt64} {u : Unit} {s t : SvmState} (h : orderedRound a b rnd s = .ok u t)
    (room : 288 ≤ s.stackSp.toNat) (blk : Block s rnd) (pa : Past rnd a) (pb : Past rnd b) :
    Frame rnd.toNat 80 288 s t ∧ t.readU64 (rnd + Rnd.conf) ≤ t.readU64 (rnd + Rnd.price) / 20 ∧
      (s.readU64 (rnd + Rnd.flags) = 0 →
        t.readU64 (rnd + Rnd.price) = meanOf (s.readU64 (a + Rec.price)) (s.readU64 (b + Rec.price))) ∧
      (∀ i : UInt64, 32 ≤ i.toNat → i.toNat + 8 ≤ 72 → t.readU64 (rnd + i) = s.readU64 (rnd + i)) ∧
      (s.readU64 (rnd + Rnd.flags) ≠ 0 →
        t.readU64 (rnd + Rnd.price) = meanOf (convertPrice (s.readU64 (a + Rec.price)) (s.readU64 (rnd + Rnd.wsolPrice)))
            (convertPrice (s.readU64 (b + Rec.price)) (s.readU64 (rnd + Rnd.wsolPrice))) ∧
          s.readU64 (rnd + Rnd.wsolPrice) ≠ 0) := by
  unfold orderedRound at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, s1, dg, h⟩ := next
  have fd := requireDigest_frame dg (by omega)
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, s2, cm, h⟩ := next
  have rt := blk.2
  have rs : s1.stackSp.toNat ≤ rnd.toNat := (blk.step fd).1
  obtain ⟨fc, narrow, mid, far⟩ := combine_ok cm (by have := fd.room; omega) (blk.step fd) pa pb
  ld h; wr h; ld h
  obtain rfl := store16_ok.mp h
  have o (i : UInt64) (l : i.toNat ≤ 4096) : (rnd + i).toNat = rnd.toNat + i.toNat := blk.at_ l
  have c72 := o Rnd.venues (by decide)
  have c74 := o (Rnd.venues + 2) (by decide)
  have n72 : (Rnd.venues).toNat = 72 := rfl
  have n74 : (Rnd.venues + 2 : UInt64).toNat = 74 := rfl
  have f2 : Frame rnd.toNat 80 288 s s2 := ((fd.any _ _).trans (fc.widen (Nat.le_refl _) (by omega))).more (by omega)
  have vs (x : SvmState) (c : UInt16) (j : UInt64) (hj : j = Rnd.venues ∨ j = Rnd.venues + 2) : Wrote (rnd.toNat + 72) 4 x (x.writeU16 (rnd + j) c) := by
    have ej : (rnd + j).toNat = rnd.toNat + j.toNat := o j (by rcases hj with rfl | rfl <;> decide)
    have nj : j.toNat = 72 ∨ j.toNat = 74 := by rcases hj with rfl | rfl <;> simp [n72, n74]
    have e1 : (rnd + j + 1).toNat = rnd.toNat + j.toNat + 1 := by rw [plus (by rw [ej]; simp; omega), ej]; rfl
    exact ((wrote8 x (p := rnd + j)).wide (by omega) (by omega)).also ((wrote8 _ (p := rnd + j + 1)).wide (by omega) (by omega))
  have both := (vs s2 (s2.readU16 (a + Rec.venue)) Rnd.venues (.inl rfl)).also
    (vs _ ((s2.writeU16 (rnd + Rnd.venues) (s2.readU16 (a + Rec.venue))).readU16 (b + Rec.venue)) (Rnd.venues + 2) (.inr rfl))
  have keep (i : UInt64) (hi : i.toNat + 8 ≤ 72) := both.r64 (p := rnd + i) (by have := o i (by omega); omega)
    (by have := o i (by omega); omega)
  have second : s.readU64 (rnd + Rnd.flags) ≠ 0 →
      s2.readU64 (rnd + Rnd.price) = meanOf (convertPrice (s.readU64 (a + Rec.price)) (s.readU64 (rnd + Rnd.wsolPrice)))
          (convertPrice (s.readU64 (b + Rec.price)) (s.readU64 (rnd + Rnd.wsolPrice))) ∧
        s.readU64 (rnd + Rnd.wsolPrice) ≠ 0 := by
    intro n
    have df := o Rnd.flags (by decide)
    have nf : (Rnd.flags).toNat = 64 := rfl
    have dq := o Rnd.wsolPrice (by decide)
    have nq : (Rnd.wsolPrice).toNat = 104 := rfl
    have h1 := blk.1
    have z1 : s1.readU64 (rnd + Rnd.flags) = s.readU64 (rnd + Rnd.flags) :=
      fd.r64 (x := rnd + Rnd.flags) (by omega) (Or.inr (by omega)) (by omega)
    have q1 : s1.readU64 (rnd + Rnd.wsolPrice) = s.readU64 (rnd + Rnd.wsolPrice) :=
      fd.r64 (x := rnd + Rnd.wsolPrice) (by omega) (Or.inr (by omega)) (by omega)
    have out := far (by rw [z1]; exact n)
    rw [q1, far64 fd (pa.acct blk) (o := Rec.price) (by omega) (by decide),
      far64 fd (pb.acct blk) (o := Rec.price) (by omega) (by decide)] at out
    exact out
  refine ⟨f2.inside both (by omega) (by omega) ⟨rfl, rfl⟩, ?_, fun z => ?_, fun i lo hi => ?_, fun n => ?_⟩
  rotate_left 3
  · rw [keep Rnd.price (by decide)]; exact second n
  rotate_left 2
  · have df := o i (by omega)
    have h1 := blk.1
    rw [keep i (by omega), fc.r64 (x := rnd + i) (by omega) (Or.inr (by omega)) (by omega),
      fd.r64 (x := rnd + i) (by omega) (Or.inr (by omega)) (by omega)]
  · rw [keep Rnd.conf (by decide), keep Rnd.price (by decide)]; exact narrow
  · have df := o Rnd.flags (by decide)
    have nf : (Rnd.flags).toNat = 64 := rfl
    have z1 : s1.readU64 (rnd + Rnd.flags) = 0 := by
      rw [fd.r64 (x := rnd + Rnd.flags) (by have := blk.1; omega) (Or.inr (by omega)) (by omega)]; exact z
    rw [keep Rnd.price (by decide), mid z1, far64 fd (pa.acct blk) (by omega) (by decide),
      far64 fd (pb.acct blk) (by omega) (by decide)]

/-! ### Steps 2 to 10 -/

theorem keyIs_ok {p w0 w1 w2 w3 : UInt64} {b : Bool} {s t : SvmState} (h : keyIs p w0 w1 w2 w3 s = .ok b t) : t = s := by
  unfold keyIs at h
  ld h; ld h; ld h; ld h
  exact (pure_ok.mp h).2

theorem requireSystem_ok {a : UInt64} {u : Unit} {s t : SvmState} (h : requireSystem a s = .ok u t) : t = s := by
  unfold requireSystem zeroKey at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, _, k, h⟩ := next
  obtain rfl := keyIs_ok k
  exact (require_ok.mp h).2

theorem digestCopy_ok {dst src : UInt64} {u : Unit} {s t : SvmState} (h : digestCopy dst src s = .ok u t)
    (w : dst.toNat + 24 < 2 ^ 64) (far : dst.toNat + 24 ≤ src.toNat ∨ src.toNat + 24 ≤ dst.toNat)
    (top : src.toNat < 2 ^ 63) : Wrote dst.toNat 24 s t ∧ Still s t ∧ digestAt t dst = digestAt s src := by
  unfold digestCopy at h
  ld h; wr h; ld h; wr h; ld h
  obtain rfl := store64_ok.mp h
  have o (p i : UInt64) (l : p.toNat + i.toNat < 2 ^ 64) : (p + i).toNat = p.toNat + i.toNat := plus l
  have n0 : (0 : UInt64).toNat = 0 := rfl
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have s0 := o src 0 (by omega)
  have s8 := o src 8 (by omega)
  have s16 := o src 16 (by omega)
  have d0 := o dst 0 (by omega)
  have d8 := o dst 8 (by omega)
  have d16 := o dst 16 (by omega)
  have keep (x : SvmState) (v i j : UInt64) (hi : i = 0 ∨ i = 8 ∨ i = 16) (hj : j = 0 ∨ j = 8 ∨ j = 16) :
      (x.writeU64 (dst + i) v).readU64 (src + j) = x.readU64 (src + j) := by
    have ei : (dst + i).toNat = dst.toNat + i.toNat := by rcases hi with rfl | rfl | rfl <;> assumption
    have ej : (src + j).toNat = src.toNat + j.toNat := by rcases hj with rfl | rfl | rfl <;> assumption
    have li : i.toNat ≤ 16 := by rcases hi with rfl | rfl | rfl <;> decide
    have lj : j.toNat ≤ 16 := by rcases hj with rfl | rfl | rfl <;> decide
    exact (wrote64 (p := dst + i) (v := v) x (by omega)).r64 (by omega) (by omega)
  refine ⟨more64 (more64 (more64 (Wrote.none _ _ _) (by decide) w) (by decide) w) (by decide) w, ⟨rfl, rfl⟩, ?_⟩
  have z : dst + 0 = dst := UInt64.add_zero dst
  have z' : src + 0 = src := UInt64.add_zero src
  have rd (x : SvmState) (v i j : UInt64) (hi : i = 8 ∨ i = 16) (hj : j = 0 ∨ j = 8) (ne : j.toNat < i.toNat) :
      (x.writeU64 (dst + i) v).readU64 (dst + j) = x.readU64 (dst + j) := by
    have ei : (dst + i).toNat = dst.toNat + i.toNat := by rcases hi with rfl | rfl <;> assumption
    have ej : (dst + j).toNat = dst.toNat + j.toNat := by rcases hj with rfl | rfl <;> assumption
    have li : i.toNat ≤ 16 := by rcases hi with rfl | rfl <;> decide
    have lij : j.toNat + 8 ≤ i.toNat := by rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp_all <;> decide
    exact (wrote64 (p := dst + i) (v := v) x (by omega)).r64 (by omega) (by omega)
  simp only [digestAt, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · have e : ∀ x : SvmState, x.readU64 dst = x.readU64 (dst + 0) := fun x => by rw [z]
    rw [e, rd _ _ 16 0 (.inr rfl) (.inl rfl) (by decide), rd _ _ 8 0 (.inl rfl) (.inl rfl) (by decide), same, z']
  · rw [rd _ _ 16 8 (.inr rfl) (.inr rfl) (by decide), same, keep _ _ 0 8 (.inl rfl) (.inr (.inl rfl))]
  · rw [same, keep _ _ 8 16 (.inr (.inl rfl)) (.inr (.inr rfl)), keep _ _ 0 16 (.inl rfl) (.inr (.inr rfl))]

theorem digestCopy_wrote {dst src : UInt64} {u : Unit} {s t : SvmState} (h : digestCopy dst src s = .ok u t)
    (w : dst.toNat + 24 < 2 ^ 64) : Wrote dst.toNat 24 s t ∧ Still s t := by
  unfold digestCopy at h
  ld h; wr h; ld h; wr h; ld h
  obtain rfl := store64_ok.mp h
  exact ⟨more64 (more64 (more64 (Wrote.none _ _ _) (by decide) w) (by decide) w) (by decide) w, ⟨rfl, rfl⟩⟩

/-- The WSOL price a two-hop round converts with: that of the reference at `d`, brought to unit 0. -/
def wsolQuote (s : SvmState) (d : UInt64) : UInt64 :=
  s.readU64 (d + Ref.refPrice) * pow10 (128 - ((s.readU8 (d + Ref.refUnit)) ^^^ 128).toUInt64)

/-- What a two-hop round needs of the WSOL reference at `d`. -/
def WsolFresh (s : SvmState) (d : UInt64) : Prop :=
  Fresh (s.readU64 (d + Ref.refSignedSlot)) (s.readU64 (d + Ref.refTime)) s.slot s.unixTimestamp ∧
    s.readU64 (d + Ref.refConf) ≤ s.readU64 (d + Ref.refPrice) / 20

theorem readWsol_ok {a program rnd : UInt64} {u : Unit} {s t : SvmState} (h : readWsol a program rnd s = .ok u t)
    (room : 168 ≤ s.stackSp.toNat) (blk : Block s rnd) (q : Past rnd (a + 88))
    (slot : s.readU64 (rnd + Rnd.clock + 0) = s.slot) (time : s.readU64 (rnd + Rnd.clock + 8) = s.unixTimestamp) :
    Frame (rnd.toNat + 104) 16 168 s t ∧ IsOf s program a mintRefSize mintRefMagic ∧ WsolFresh s (a + 88) ∧
      t.readU64 (rnd + Rnd.wsolPrice) = wsolQuote s (a + 88) := by
  unfold readWsol at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨d, s1, mr, h⟩ := next
  obtain ⟨rfl, isof, f⟩ := mintRefOf_ok mr room
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, s2, ws, h⟩ := next
  unfold wsolKey at ws
  obtain rfl := keyIs_ok ws
  req c1 h; ld h; req c2 h; ld h; ld h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, s3, fresh, h⟩ := next
  obtain ⟨rfl, fr⟩ := requireFresh_ok fresh
  have rb := blk.1; have rt := blk.2
  have acct : Acct s (a + 88) := q.acct blk
  have ck : (rnd + Rnd.clock + 0).toNat = rnd.toNat + 120 := by
    rw [UInt64.add_zero]; exact blk.at_ (by decide)
  have ck8 : (rnd + Rnd.clock + 8).toNat = rnd.toNat + 128 := by
    rw [UInt64.add_assoc]; exact blk.at_ (by decide)
  have slot2 := (f.r64 (x := rnd + Rnd.clock + 0) (by omega) (Or.inr (by omega)) (by omega)).trans slot
  have time2 := (f.r64 (x := rnd + Rnd.clock + 8) (by omega) (Or.inr (by omega)) (by omega)).trans time
  rw [slot2, time2, word f acct (by decide), word f acct (by decide)] at fr
  ld h; ld h; req c3 h; ld h; req c4 h; ld h; ld h; req c5 h; wr h
  obtain rfl := store64_ok.mp h
  rw [Bool.and_eq_true, Bool.and_eq_true] at c5
  have narrow := of_decide_eq_true c5.2
  rw [word f acct (by decide), word f acct (by decide)] at narrow
  refine ⟨?_, isof, ⟨fr, narrow⟩, ?_⟩
  rotate_left
  · have o104 : (rnd + Rnd.wsolPrice).toNat = rnd.toNat + 104 := blk.at_ (by decide)
    have o112 : (rnd + Rnd.wsolConf).toNat = rnd.toNat + 112 := blk.at_ (by decide)
    rw [(wrote64 (p := rnd + Rnd.wsolConf) _ (by omega)).r64 (p := rnd + Rnd.wsolPrice) (by omega) (by omega), same]
    unfold wsolQuote
    rw [word f acct (o := Ref.refPrice) (by decide), byte f acct (o := Ref.refUnit) (by decide)]
  have o104 : (rnd + Rnd.wsolPrice).toNat = rnd.toNat + 104 := blk.at_ (by decide)
  have o112 : (rnd + Rnd.wsolConf).toNat = rnd.toNat + 112 := blk.at_ (by decide)
  exact Frame.put (Frame.put (f.any _ _) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)

/-- What `validateRound` establishes about the records at `a` and `b` and writes into the block. -/
structure Round (s t : SvmState) (a b rnd : UInt64) : Prop where
  pair : SameRound s a b
  freshA : Fresh (s.readU64 (a + Rec.signedSlot)) (s.readU64 (a + Rec.obsTime)) s.slot s.unixTimestamp
  freshB : Fresh (s.readU64 (b + Rec.signedSlot)) (s.readU64 (a + Rec.obsTime)) s.slot s.unixTimestamp
  time : t.readU64 (rnd + Rnd.time) = s.readU64 (a + Rec.obsTime)
  obsSlot : t.readU64 (rnd + Rnd.obsSlot) = s.readU64 (a + Rec.obsSlot)
  signed : t.readU64 (rnd + Rnd.signedSlot) = min (s.readU64 (a + Rec.signedSlot)) (s.readU64 (b + Rec.signedSlot))
  clock : t.readU64 (rnd + Rnd.clock + 0) = s.slot ∧ t.readU64 (rnd + Rnd.clock + 8) = s.unixTimestamp
  digest : digestAt t (rnd + Rnd.digest) = digestAt s (a + Rec.pairDigest)
  narrow : t.readU64 (rnd + Rnd.conf) ≤ t.readU64 (rnd + Rnd.price) / 20
  middle : s.readU8 (a + Rec.flags) = 0 →
    t.readU64 (rnd + Rnd.price) = meanOf (s.readU64 (a + Rec.price)) (s.readU64 (b + Rec.price))

theorem validateRound_ok {a b wsol program rnd : UInt64} {u : Unit} {s t : SvmState}
    (h : validateRound a b wsol program rnd s = .ok u t) (room : 512 ≤ s.stackSp.toNat) (blk : Block s rnd)
    (pa : Past rnd a) (pb : Past rnd b) (pw : Past rnd (wsol + 88)) :
    Frame rnd.toNat 144 512 s t ∧ Round s t a b rnd ∧
      (s.readU8 (a + Rec.flags) = FLAG_TWO_HOP → WsolFresh s (wsol + 88)) ∧
      (s.readU8 (a + Rec.flags) ≠ 0 → s.readU8 (a + Rec.flags) = FLAG_TWO_HOP ∧
        t.readU64 (rnd + Rnd.price) = meanOf (convertPrice (s.readU64 (a + Rec.price)) (wsolQuote s (wsol + 88)))
          (convertPrice (s.readU64 (b + Rec.price)) (wsolQuote s (wsol + 88)))) := by
  have rb := blk.1; have rt := blk.2
  have o (i : UInt64) (l : i.toNat ≤ 4096) : (rnd + i).toNat = rnd.toNat + i.toNat := blk.at_ l
  have acA : Acct s a := pa.acct blk
  have acB : Acct s b := pb.acct blk
  have la := pa.1
  have lb := pb.1
  unfold validateRound at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, s0, sr, h⟩ := next
  obtain ⟨rfl, pair⟩ := requireSameRound_ok sr
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, s1, rc, h⟩ := next
  have c120 := o Rnd.clock (by decide)
  have n120 : (Rnd.clock).toNat = 120 := rfl
  obtain ⟨slot, now, fc⟩ := readClock_ok rc (by omega) (by omega) (by omega)
  have f1 : Frame rnd.toNat 144 40 s0 s1 := fc.widen (by omega) (by omega)
  have s1a (i : UInt64) (l : i.toNat ≤ 4096) : s1.readU64 (a + i) = s0.readU64 (a + i) := far64 f1 acA (by omega) l
  have s1b (i : UInt64) (l : i.toNat ≤ 4096) : s1.readU64 (b + i) = s0.readU64 (b + i) := far64 f1 acB (by omega) l
  ld h; ld h; ld h
  rw [s1a _ (by decide), s1a _ (by decide), s1b _ (by decide)] at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, s2, fa, h⟩ := next
  obtain ⟨e2, freshA⟩ := requireFresh_ok fa
  subst s2
  rw [slot, now] at freshA
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, s3, fb, h⟩ := next
  obtain ⟨e3, freshB⟩ := requireFresh_ok fb
  subst s3
  rw [slot, now] at freshB
  have flags : s1.readU8 (a + Rec.flags) = s0.readU8 (a + Rec.flags) := far8 f1 acA (by omega) (by decide)
  ld h; ld h; wr h; wr h; ld h; wr h; wr h; wr h
  rw [flags] at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, s4, dc, h⟩ := next
  -- the six words of the block
  generalize unitWord : ((s1.readU8 (a + Rec.unit) ^^^ 128).toUInt64) = un at dc
  generalize seen : (((s1.writeU64 (rnd + Rnd.unit) un).writeU64 (rnd + Rnd.time) (s0.readU64 (a + Rec.obsTime))).readU64
    (a + Rec.obsSlot)) = os at dc
  generalize fw : (s0.readU8 (a + Rec.flags)).toUInt64 = fl at dc
  have n32 : (Rnd.unit).toNat = 32 := rfl
  have n40 : (Rnd.time).toNat = 40 := rfl
  have n48 : (Rnd.obsSlot).toNat = 48 := rfl
  have n56 : (Rnd.signedSlot).toNat = 56 := rfl
  have n64 : (Rnd.flags).toNat = 64 := rfl
  have n80 : (Rnd.digest).toNat = 80 := rfl
  have c32 := o Rnd.unit (by decide)
  have c40 := o Rnd.time (by decide)
  have c48 := o Rnd.obsSlot (by decide)
  have c56 := o Rnd.signedSlot (by decide)
  have c64 := o Rnd.flags (by decide)
  have c80 := o Rnd.digest (by decide)
  have eos : os = s0.readU64 (a + Rec.obsSlot) := by
    rw [← seen]
    have f : Frame rnd.toNat 144 40 s0 ((s1.writeU64 (rnd + Rnd.unit) un).writeU64 (rnd + Rnd.time) (s0.readU64 (a + Rec.obsTime))) :=
      Frame.put (Frame.put f1 (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
    exact far64 f acA (by omega) (by decide)
  have f2 : Frame rnd.toNat 144 40 s0 (((((s1.writeU64 (rnd + Rnd.unit) un).writeU64 (rnd + Rnd.time)
      (s0.readU64 (a + Rec.obsTime))).writeU64 (rnd + Rnd.obsSlot) os).writeU64 (rnd + Rnd.signedSlot)
      (min (s0.readU64 (a + Rec.signedSlot)) (s0.readU64 (b + Rec.signedSlot)))).writeU64 (rnd + Rnd.flags) fl) :=
    Frame.put (Frame.put (Frame.put (Frame.put (Frame.put f1 (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega))
      (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
  have cd8 : (a + Rec.pairDigest).toNat = a.toNat + 168 := at_ acA (by decide)
  obtain ⟨wd, std, dig⟩ := digestCopy_ok dc (by omega) (by omega) (by have := pa.2; have := acA.2; omega)
  have f3 := f2.inside wd (by omega) (by omega) std
  -- words of the block after the digest
  have kept (i : UInt64) (hi : i.toNat + 8 ≤ 80) := wd.r64 (p := rnd + i) (by have := o i (by omega); omega)
    (by have := o i (by omega); omega)
  have ck (j : UInt64) (hj : j = 0 ∨ j = 8) : (rnd + Rnd.clock + j).toNat = rnd.toNat + 120 + j.toNat := by
    rcases hj with rfl | rfl
    · rw [UInt64.add_zero]; exact c120
    · rw [UInt64.add_assoc]; exact o _ (by decide)
  have wtime : s4.readU64 (rnd + Rnd.time) = s0.readU64 (a + Rec.obsTime) := by
    rw [kept Rnd.time (by decide), other (i := Rnd.flags) (j := Rnd.time) (by omega) (by decide) (by decide) (by decide),
      other (i := Rnd.signedSlot) (j := Rnd.time) (by omega) (by decide) (by decide) (by decide),
      other (i := Rnd.obsSlot) (j := Rnd.time) (by omega) (by decide) (by decide) (by decide), same]
  have wobs : s4.readU64 (rnd + Rnd.obsSlot) = s0.readU64 (a + Rec.obsSlot) := by
    rw [kept Rnd.obsSlot (by decide), other (i := Rnd.flags) (j := Rnd.obsSlot) (by omega) (by decide) (by decide) (by decide),
      other (i := Rnd.signedSlot) (j := Rnd.obsSlot) (by omega) (by decide) (by decide) (by decide), same, eos]
  have wsig : s4.readU64 (rnd + Rnd.signedSlot) = min (s0.readU64 (a + Rec.signedSlot)) (s0.readU64 (b + Rec.signedSlot)) := by
    rw [kept Rnd.signedSlot (by decide), other (i := Rnd.flags) (j := Rnd.signedSlot) (by omega) (by decide) (by decide) (by decide),
      same]
  have wflags : s4.readU64 (rnd + Rnd.flags) = fl := by rw [kept Rnd.flags (by decide), same]
  have wclock (j : UInt64) (hj : j = 0 ∨ j = 8) : s4.readU64 (rnd + Rnd.clock + j) = s1.readU64 (rnd + Rnd.clock + j) := by
    have e := ck j hj
    have lj : j.toNat ≤ 8 := by rcases hj with rfl | rfl <;> decide
    rw [wd.r64 (p := rnd + Rnd.clock + j) (by omega) (by omega)]
    have far (x : SvmState) (i v : UInt64) (hi : i.toNat + 8 ≤ 80) :
        (x.writeU64 (rnd + i) v).readU64 (rnd + Rnd.clock + j) = x.readU64 (rnd + Rnd.clock + j) := by
      have ei := o i (by omega)
      exact (wrote64 (p := rnd + i) (v := v) x (by omega)).r64 (by omega) (by omega)
    rw [far _ Rnd.flags _ (by decide), far _ Rnd.signedSlot _ (by decide), far _ Rnd.obsSlot _ (by decide),
      far _ Rnd.time _ (by decide), far _ Rnd.unit _ (by decide)]
  have dig' : digestAt s4 (rnd + Rnd.digest) = digestAt s0 (a + Rec.pairDigest) := by
    rw [dig]
    have k (i : UInt64) (hi : i.toNat ≤ 16) : (a + Rec.pairDigest + i) = a + (Rec.pairDigest + i) := UInt64.add_assoc _ _ _
    simp only [digestAt, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · exact far64 f2 acA (by omega) (by decide)
    · rw [UInt64.add_assoc]; exact far64 f2 acA (by omega) (by decide)
    · rw [UInt64.add_assoc]; exact far64 f2 acA (by omega) (by decide)
  have rs4 : s4.stackSp.toNat ≤ rnd.toNat := Nat.le_trans f3.low blk.1
  -- the WSOL reference or the system program
  have wsolStep : ∃ s5 : SvmState, Frame (rnd.toNat + 104) 16 168 s4 s5 ∧
      (s0.readU8 (a + Rec.flags) = FLAG_TWO_HOP → WsolFresh s0 (wsol + 88)) ∧
      (s5.readU64 (rnd + Rnd.wsolPrice) ≠ 0 →
        s0.readU8 (a + Rec.flags) = FLAG_TWO_HOP ∧ s5.readU64 (rnd + Rnd.wsolPrice) = wsolQuote s0 (wsol + 88)) ∧
      ((do if venueRank (← loadU16 a Rec.venue) < venueRank (← loadU16 b Rec.venue) then orderedRound a b rnd
           else orderedRound b a rnd : SolanaM Unit)) s5 = .ok u t := by
    split at h
    · next two =>
      have next := bind_ok.mp h
      clear h
      obtain ⟨_, x, wk, h⟩ := next
      unfold wsolKey at wk
      have ex := keyIs_ok wk
      subst x
      req c1 h
      have next := bind_ok.mp h
      clear h
      obtain ⟨_, y, rw_, h⟩ := next
      have room4 : 168 ≤ s4.stackSp.toNat := by have := f3.room; omega
      have b4 : Block s4 rnd := ⟨rs4, blk.2⟩
      obtain ⟨fw_, _, fr, quoted⟩ := readWsol_ok rw_ room4 b4 pw ((wclock 0 (.inl rfl)).trans (slot.trans f3.slot.symm))
        ((wclock 8 (.inr rfl)).trans (now.trans f3.time.symm))
      have acQ : Acct s0 (wsol + 88) := pw.acct blk
      have lq := pw.1
      have sameQuote : wsolQuote s4 (wsol + 88) = wsolQuote s0 (wsol + 88) := by
        unfold wsolQuote
        rw [far64 f3 acQ (o := Ref.refPrice) (by omega) (by decide), far8 f3 acQ (o := Ref.refUnit) (by omega) (by decide)]
      refine ⟨y, fw_, fun _ => ?_, fun _ => ⟨beq_iff_eq.mp two, quoted.trans sameQuote⟩, h⟩
      have acW : Acct s0 (wsol + 88) := pw.acct blk
      have lw := pw.1
      have keep (i : UInt64) (l : i.toNat ≤ 4096) : s4.readU64 (wsol + 88 + i) = s0.readU64 (wsol + 88 + i) :=
        far64 f3 acW (by omega) l
      unfold WsolFresh at fr ⊢
      rw [keep _ (by decide), keep _ (by decide), keep _ (by decide), keep _ (by decide), f3.slot, f3.time] at fr
      exact fr
    · next one =>
      have next := bind_ok.mp h
      clear h
      obtain ⟨_, x, sys, h⟩ := next
      have ex := requireSystem_ok sys
      subst x
      wr h; wr h
      have c104 := o Rnd.wsolPrice (by decide)
      have c112 := o Rnd.wsolConf (by decide)
      have n104 : (Rnd.wsolPrice).toNat = 104 := rfl
      have n112 : (Rnd.wsolConf).toNat = 112 := rfl
      have zero : ((s4.writeU64 (rnd + Rnd.wsolPrice) 0).writeU64 (rnd + Rnd.wsolConf) 0).readU64 (rnd + Rnd.wsolPrice) = 0 := by
        rw [(wrote64 (p := rnd + Rnd.wsolConf) _ (by omega)).r64 (p := rnd + Rnd.wsolPrice) (by omega) (by omega), same]
      refine ⟨_, ?_, fun two => absurd (beq_iff_eq.mpr two) one, fun n => absurd zero n, h⟩
      exact Frame.put (Frame.put (Frame.refl _ _ _ |>.more (Nat.zero_le 168)) (by omega) (by omega) (by omega))
        (by omega) (by omega) (by omega)
  obtain ⟨s5, f5, wsolFresh, wsolUsed, h⟩ := wsolStep
  have f6 : Frame rnd.toNat 144 208 s0 s5 := ((f3.trans (f5.widen (by omega) (by omega)))).more (by omega)
  have b5 : Block s5 rnd := blk.step f6
  have k5 (i : UInt64) (hi : i.toNat + 8 ≤ 104 ∨ 120 ≤ i.toNat) (lt : i.toNat + 8 ≤ 144) :
      s5.readU64 (rnd + i) = s4.readU64 (rnd + i) := by
    have ei := o i (by omega)
    exact f5.r64 (x := rnd + i) (by omega) (by omega) (by omega)
  have flags5 : s5.readU64 (rnd + Rnd.flags) = fl := (k5 _ (by decide) (by decide)).trans wflags
  have recs (x : UInt64) (ac : Acct s0 x) (lx : rnd.toNat + 144 ≤ x.toNat) (i : UInt64) (l : i.toNat ≤ 4096) :
      s5.readU64 (x + i) = s0.readU64 (x + i) := far64 f6 ac (by omega) l
  ld h; ld h
  have finish (x y : UInt64) (or_ : orderedRound x y rnd s5 = .ok u t) (px : Past rnd x) (py : Past rnd y) :
      Frame rnd.toNat 80 288 s5 t ∧ t.readU64 (rnd + Rnd.conf) ≤ t.readU64 (rnd + Rnd.price) / 20 ∧
        (s5.readU64 (rnd + Rnd.flags) = 0 →
          t.readU64 (rnd + Rnd.price) = meanOf (s5.readU64 (x + Rec.price)) (s5.readU64 (y + Rec.price))) ∧
        (∀ i : UInt64, 32 ≤ i.toNat → i.toNat + 8 ≤ 72 → t.readU64 (rnd + i) = s5.readU64 (rnd + i)) ∧
        (s5.readU64 (rnd + Rnd.flags) ≠ 0 →
          t.readU64 (rnd + Rnd.price) = meanOf (convertPrice (s5.readU64 (x + Rec.price)) (s5.readU64 (rnd + Rnd.wsolPrice)))
              (convertPrice (s5.readU64 (y + Rec.price)) (s5.readU64 (rnd + Rnd.wsolPrice))) ∧
            s5.readU64 (rnd + Rnd.wsolPrice) ≠ 0) :=
    orderedRound_ok or_ (by have := f6.room; omega) b5 px py
  have done : Frame rnd.toNat 80 288 s5 t ∧ t.readU64 (rnd + Rnd.conf) ≤ t.readU64 (rnd + Rnd.price) / 20 ∧
      (fl = 0 → t.readU64 (rnd + Rnd.price) = meanOf (s0.readU64 (a + Rec.price)) (s0.readU64 (b + Rec.price))) ∧
      (∀ i : UInt64, 32 ≤ i.toNat → i.toNat + 8 ≤ 72 → t.readU64 (rnd + i) = s5.readU64 (rnd + i)) ∧
      (fl ≠ 0 → s0.readU8 (a + Rec.flags) = FLAG_TWO_HOP ∧
        t.readU64 (rnd + Rnd.price) = meanOf (convertPrice (s0.readU64 (a + Rec.price)) (wsolQuote s0 (wsol + 88)))
          (convertPrice (s0.readU64 (b + Rec.price)) (wsolQuote s0 (wsol + 88)))) := by
    split at h
    · obtain ⟨fr, narrow, mid, between, far⟩ := finish a b h pa pb
      refine ⟨fr, narrow, fun z => ?_, between, fun n => ?_⟩
      · rw [mid (flags5.trans z), recs a acA la _ (by decide), recs b acB lb _ (by decide)]
      · obtain ⟨price, nonzero⟩ := far (by rw [flags5]; exact n)
        obtain ⟨two, quote⟩ := wsolUsed nonzero
        refine ⟨two, ?_⟩
        rw [price, quote, recs a acA la _ (by decide), recs b acB lb _ (by decide)]
    · obtain ⟨fr, narrow, mid, between, far⟩ := finish b a h pb pa
      refine ⟨fr, narrow, fun z => ?_, between, fun n => ?_⟩
      · rw [mid (flags5.trans z), recs a acA la _ (by decide), recs b acB lb _ (by decide), meanOf_comm]
      · obtain ⟨price, nonzero⟩ := far (by rw [flags5]; exact n)
        obtain ⟨two, quote⟩ := wsolUsed nonzero
        refine ⟨two, ?_⟩
        rw [price, quote, recs a acA la _ (by decide), recs b acB lb _ (by decide), meanOf_comm]
  obtain ⟨fo, narrow, mid, between, far⟩ := done
  have f7 : Frame rnd.toNat 144 512 s0 t := ((f6.trans (fo.widen (Nat.le_refl _) (by omega)))).more (by omega)
  have keep (i : UInt64) (lo : 80 ≤ i.toNat) (hi : i.toNat + 8 ≤ 144) : t.readU64 (rnd + i) = s5.readU64 (rnd + i) := by
    have ei := o i (by omega)
    have := fo.low
    exact fo.r64 (x := rnd + i) (by have := b5.1; omega) (Or.inr (by omega)) (by omega)
  have keepLow (i : UInt64) (lo : 32 ≤ i.toNat) (hi : i.toNat + 8 ≤ 72) : t.readU64 (rnd + i) = s4.readU64 (rnd + i) :=
    (between i lo hi).trans (k5 i (.inl (by omega)) (by omega))
  have keepHigh (i : UInt64) (lo : 80 ≤ i.toNat) (hi : i.toNat + 8 ≤ 104) : t.readU64 (rnd + i) = s4.readU64 (rnd + i) :=
    (keep i lo (by omega)).trans (k5 i (.inl hi) (by omega))
  have clockWord (j : UInt64) (hj : j = 0 ∨ j = 8) : t.readU64 (rnd + Rnd.clock + j) = s1.readU64 (rnd + Rnd.clock + j) := by
    have e : rnd + Rnd.clock + j = rnd + (Rnd.clock + j) := UInt64.add_assoc _ _ _
    have lj : (Rnd.clock + j).toNat = 120 + j.toNat := by rcases hj with rfl | rfl <;> decide
    have lt : j.toNat ≤ 8 := by rcases hj with rfl | rfl <;> decide
    rw [← wclock j hj, e, keep _ (by omega) (by omega), k5 _ (.inr (by omega)) (by omega)]
  have round : Round s0 t a b rnd :=
    { pair, freshA, freshB
      time := (keepLow _ (by decide) (by decide)).trans wtime
      obsSlot := (keepLow _ (by decide) (by decide)).trans wobs
      signed := (keepLow _ (by decide) (by decide)).trans wsig
      clock := ⟨(clockWord 0 (.inl rfl)).trans slot, (clockWord 8 (.inr rfl)).trans now⟩
      digest := by
        rw [← dig']
        have e8 : rnd + Rnd.digest + 8 = rnd + (Rnd.digest + 8) := UInt64.add_assoc _ _ _
        have e16 : rnd + Rnd.digest + 16 = rnd + (Rnd.digest + 16) := UInt64.add_assoc _ _ _
        simp only [digestAt, Prod.mk.injEq, e8, e16]
        exact ⟨keepHigh _ (by decide) (by decide), keepHigh _ (by decide) (by decide), keepHigh _ (by decide) (by decide)⟩
      narrow
      middle := fun z => mid (by rw [← fw, z]; rfl) }
  refine ⟨f7, round, wsolFresh, fun n => far fun zero => n ?_⟩
  have : (s0.readU8 (a + Rec.flags)).toUInt64 = (0 : UInt8).toUInt64 := by rw [fw, zero]; rfl
  exact UInt8.toUInt64_inj.mp this

end PerpUpG0003.FeedHandlers
