/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Can an old price be used to graduate a market? What `checkEvidence`, the Verifier's handler for the price
  account of a graduation, requires: the round of the mint reference, a signed slot and a time within the
  policy's limits at the clock buffer, a confidence of at most five percent, and no armed movement limit.
-/
import PerpUpG0003.Verifier.Graduation
import PerpUpG0003.Payment
import PerpUpG0003.Timeless

namespace PerpUpG0003.VerifierFreshness

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Verifier PerpUpG0003.Steps PerpUpG0003.Payment

/-- What holds of the price account data at `e` and the mint reference data at `f` for the slot `slot` and
    the time `now`. Prices have six decimals; `conf * 10000 ≤ price * 500` is five percent. -/
structure Fresh (s : SvmState) (e f slot now : UInt64) : Prop where
  digest : s.readU64 (e + Price.digest) = s.readU64 (f + Ref.digest) ∧
    s.readU64 (e + 8 + Price.digest) = s.readU64 (f + 8 + Ref.digest) ∧
    s.readU64 (e + 16 + Price.digest) = s.readU64 (f + 16 + Ref.digest)
  round : s.readU64 (e + Price.publishTime) = s.readU64 (f + Ref.time)
  price : 10000000 ≤ s.readU64 (e + Price.price) ∧ s.readU64 (e + Price.price) ≤ 999999999
  confidence : (s.readU64 (e + Price.conf)).toNat * 10000 ≤ (s.readU64 (e + Price.price)).toNat * 500
  notArmed : s.readU8 (f + Ref.armed) = 0 ∨ 1200 ≤ now - s.readU64 (f + Ref.armedAt)
  signed : s.readU64 (e + Price.signedSlot) ≤ slot ∧ slot - s.readU64 (e + Price.signedSlot) ≤ 286
  time : if now - s.readU64 (e + Price.publishTime) < 0x8000000000000000
    then now - s.readU64 (e + Price.publishTime) ≤ 60
    else s.readU64 (e + Price.publishTime) - now ≤ 30

/-- Takes the next step of the accepted run `h`, a load. -/
macro "ld " h:ident : tactic => `(tactic|
  (have next := bind_ok.mp $h:ident
   clear $h:ident
   obtain ⟨_, _, one, $h:ident⟩ := next
   simp only [load64_ok, load8_ok] at one
   obtain ⟨value, state⟩ := one
   rw [state, value] at $h:ident
   clear value state))

/-- Takes the next step of the accepted run `h`, a passed `require` named `c`. -/
macro "req " c:ident h:ident : tactic => `(tactic|
  (have next := bind_ok.mp $h:ident
   clear $h:ident
   obtain ⟨_, _, one, $h:ident⟩ := next
   obtain ⟨$c:ident, state⟩ := require_ok.mp one
   rw [state] at $h:ident
   clear state))

instance (a : UInt64) : Reads (rawLoadU64 a) := ⟨fun _ _ _ h => (raw64_ok.mp h).2⟩
instance (a b e : UInt64) : Reads (requireSame a b e) := by only_reads [requireSame]
instance (a i : UInt64) : Reads (acc a i) := by only_reads [acc]
instance (a i : UInt64) : Reads (byteAt a i) := by only_reads [byteAt]
instance (a b : UInt64) : Reads (requireCurrentRound a b) := by only_reads [requireCurrentRound]
instance (a b : UInt64) : Reads (requireNotArmed a b) := by only_reads [requireNotArmed]
instance (a : UInt64) : Reads (requireEligible a) := by only_reads [requireEligible]
instance (a b : UInt64) : Reads (requireFresh a b) := by only_reads [requireFresh]

/-- Takes the next step of the accepted run `h`, a store into the block of `n` bytes at `v`, and extends
    `u`, the record that only new stack was written. -/
macro "st " h:ident u:ident v:ident n:num big:ident le:ident sp:ident top:ident : tactic => `(tactic|
  (have step := bind_ok.mp $h:ident
   clear $h:ident
   obtain ⟨_, next, one, $h:ident⟩ := step
   have pointer : next.stackSp = $top := by
     first
       | (rw [store64_ok] at one; rw [one]; exact $sp:ident)
       | (rw [store32_ok] at one; rw [one]; exact $sp:ident)
       | (rw [store8_ok] at one; rw [one]; exact $sp:ident)
   have grown := Uses.wrote (a := ($v:ident).toNat) (n := $n) (u := next) $u:ident
     (by first
          | (rw [store64_ok] at one; rw [one]; exact in64 (by decide) $big:ident)
          | (rw [store32_ok] at one; rw [one]; exact in32 (by decide) $big:ident)
          | (rw [store8_ok] at one; rw [one]; exact in8 (by decide) $big:ident)) $le:ident
   clear one $u:ident
   have $u:ident := grown
   have $sp:ident := pointer
   clear grown pointer))

theorem priceDiff_uses {e mint feed target d : UInt64} {s t : SvmState} (h : priceDiff e mint feed target s = .ok d t)
    (room : 160 ≤ s.stackSp.toNat) : Uses 160 s t := by
  unfold priceDiff seedsDiff part at h
  simp only [bind_next, UInt64.reduceMul, UInt64.reduceAdd] at h
  obtain ⟨v, s1, al, h⟩ := bind_ok.mp h
  have n104 : (104 : UInt64).toNat = 104 := rfl
  obtain ⟨ev, spv, u⟩ := alloc_ok al (by decide) (by rw [n104]; omega)
  rw [n104] at ev u
  have bigv : v.toNat + 104 < 2 ^ 64 := by have := s.stackSp.toNat_lt; omega
  have lev : v.toNat + 104 ≤ s.stackSp.toNat := by omega
  have sp := spv
  st h u v 104 bigv lev sp v
  st h u v 104 bigv lev sp v
  st h u v 104 bigv lev sp v
  st h u v 104 bigv lev sp v
  st h u v 104 bigv lev sp v
  st h u v 104 bigv lev sp v
  st h u v 104 bigv lev sp v
  obtain ⟨m, s2, am, h⟩ := bind_ok.mp h
  have n56 : (56 : UInt64).toNat = 56 := rfl
  obtain ⟨em, spm, um⟩ := alloc_ok am (by decide) (by rw [n56, sp]; omega)
  rw [n56] at em um
  rw [sp] at em
  replace sp := spm
  have u := Uses.trans u um
  have bigm : m.toNat + 56 < 2 ^ 64 := by have := s.stackSp.toNat_lt; omega
  have lem : m.toNat + 56 ≤ s.stackSp.toNat := by omega
  st h u m 56 bigm lem sp m
  st h u m 56 bigm lem sp m
  st h u m 56 bigm lem sp m
  st h u m 56 bigm lem sp m
  st h u v 104 bigv lev sp m
  st h u v 104 bigv lev sp m
  st h u v 104 bigv lev sp m
  st h u v 104 bigv lev sp m
  st h u v 104 bigv lev sp m
  st h u v 104 bigv lev sp m
  obtain ⟨rc, s3, sha, h⟩ := bind_ok.mp h
  have u := Uses.wrote u (in_sha sha (by decide) bigm) lem
  obtain ⟨_, _, need, h⟩ := bind_ok.mp h
  obtain ⟨-, ex⟩ := require_ok.mp need
  rw [ex] at h
  obtain ⟨_, _, eq, h⟩ := bind_ok.mp h
  have ex2 := reads eq
  rw [ex2] at h
  split at h <;>
  · rw [(pure_ok.mp h).2]
    exact u.more (by omega)

theorem referenceDiff_uses {f mint feed target d : UInt64} {s t : SvmState} (h : referenceDiff f mint feed target s = .ok d t)
    (room : 144 ≤ s.stackSp.toNat) : Uses 144 s t := by
  unfold referenceDiff seedsDiff part at h
  simp only [bind_next, UInt64.reduceMul, UInt64.reduceAdd] at h
  obtain ⟨v, s1, al, h⟩ := bind_ok.mp h
  have n88 : (88 : UInt64).toNat = 88 := rfl
  obtain ⟨ev, spv, u⟩ := alloc_ok al (by decide) (by rw [n88]; omega)
  rw [n88] at ev u
  have bigv : v.toNat + 88 < 2 ^ 64 := by have := s.stackSp.toNat_lt; omega
  have lev : v.toNat + 88 ≤ s.stackSp.toNat := by omega
  have sp := spv
  st h u v 88 bigv lev sp v
  st h u v 88 bigv lev sp v
  st h u v 88 bigv lev sp v
  st h u v 88 bigv lev sp v
  st h u v 88 bigv lev sp v
  obtain ⟨m, s2, am, h⟩ := bind_ok.mp h
  have n56 : (56 : UInt64).toNat = 56 := rfl
  obtain ⟨em, spm, um⟩ := alloc_ok am (by decide) (by rw [n56, sp]; omega)
  rw [n56] at em um
  rw [sp] at em
  replace sp := spm
  have u := Uses.trans u um
  have bigm : m.toNat + 56 < 2 ^ 64 := by have := s.stackSp.toNat_lt; omega
  have lem : m.toNat + 56 ≤ s.stackSp.toNat := by omega
  st h u m 56 bigm lem sp m
  st h u m 56 bigm lem sp m
  st h u m 56 bigm lem sp m
  st h u m 56 bigm lem sp m
  st h u v 88 bigv lev sp m
  st h u v 88 bigv lev sp m
  st h u v 88 bigv lev sp m
  st h u v 88 bigv lev sp m
  st h u v 88 bigv lev sp m
  st h u v 88 bigv lev sp m
  obtain ⟨rc, s3, sha, h⟩ := bind_ok.mp h
  have u := Uses.wrote u (in_sha sha (by decide) bigm) lem
  obtain ⟨_, _, need, h⟩ := bind_ok.mp h
  obtain ⟨-, ex⟩ := require_ok.mp need
  rw [ex] at h
  obtain ⟨_, _, eq, h⟩ := bind_ok.mp h
  have ex2 := reads eq
  rw [ex2] at h
  split at h <;>
  · rw [(pure_ok.mp h).2]
    exact u.more (by omega)

theorem priceRecord_ok {a b feed mint e : UInt64} {s t : SvmState} (h : priceRecord a b feed mint s = .ok e t)
    (room : 160 ≤ s.stackSp.toNat) : e = a + 88 ∧ Uses 160 s t := by
  unfold priceRecord at h
  obtain ⟨_, x1, a1, h⟩ := bind_ok.mp h
  have := reads a1; subst x1
  req _c h
  obtain ⟨_, x2, a2, h⟩ := bind_ok.mp h
  have := reads a2; subst x2
  req _c h
  ld h
  req _c h
  obtain ⟨_, x3, a3, h⟩ := bind_ok.mp h
  have := reads a3; subst x3
  req _c h
  obtain ⟨_, x4, a4, h⟩ := bind_ok.mp h
  have := reads a4; subst x4
  req _c h
  obtain ⟨_, x5, a5, h⟩ := bind_ok.mp h
  have := reads a5; subst x5
  req _c h
  obtain ⟨d, x6, diff, h⟩ := bind_ok.mp h
  have u := priceDiff_uses diff room
  req _c h
  obtain ⟨_, x7, a7, h⟩ := bind_ok.mp h
  have := reads a7; subst x7
  obtain ⟨_, x8, a8, h⟩ := bind_ok.mp h
  have := reads a8; subst x8
  obtain ⟨rfl, rfl⟩ := pure_ok.mp h
  exact ⟨rfl, u⟩

theorem referenceRecord_ok {a feed mint f : UInt64} {s t : SvmState} (h : referenceRecord a feed mint s = .ok f t)
    (room : 144 ≤ s.stackSp.toNat) : f = a + 88 ∧ Uses 144 s t := by
  unfold referenceRecord at h
  obtain ⟨_, x1, a1, h⟩ := bind_ok.mp h
  have := reads a1; subst x1
  req _c h
  obtain ⟨_, x2, a2, h⟩ := bind_ok.mp h
  have := reads a2; subst x2
  req _c h
  ld h
  req _c h
  obtain ⟨d, x3, diff, h⟩ := bind_ok.mp h
  have u := referenceDiff_uses diff room
  req _c h
  ld h
  req _c h
  obtain ⟨rfl, rfl⟩ := pure_ok.mp h
  exact ⟨rfl, u⟩

/-- The checks that follow the two records only read. -/
theorem checks_ok {e f data clock depthOut r : UInt64} {s t : SvmState}
    (h : (do
      SolanaM.require ((← loadU8 f Ref.selValid) == 1) errNoSelection
      SolanaM.require ((← byteAt f Ref.selUnit) == (← byteAt e Price.unit)) errOtherUnit
      requireCurrentRound e f
      requireEligible e
      requireNotArmed f clock
      let depthA ← loadU64 e Price.depthA
      let depthB ← loadU64 e Price.depthB
      SolanaM.require (depthA != 0 && depthB != 0) errDepth
      SolanaM.require (depthA + depthB >= depthA) errDepthOverflow
      requireFresh e clock
      SolanaM.require ((← loadU64 data Dat.unitId) == (← byteAt e Price.unit)) errUnitId
      storeU64 depthOut 0 (depthA + depthB)
      return e : SolanaM Ptr) s = .ok r t) : r = e ∧ Fresh s e f (s.readU64 (clock + 0)) (s.readU64 (clock + 32)) := by
  ld h
  req _c h
  obtain ⟨_, x1, a1, h⟩ := bind_ok.mp h
  have := reads a1; subst x1
  obtain ⟨_, x2, a2, h⟩ := bind_ok.mp h
  have := reads a2; subst x2
  req _c h
  obtain ⟨_, x3, round, h⟩ := bind_ok.mp h
  have := reads round; subst x3
  obtain ⟨_, x4, elig, h⟩ := bind_ok.mp h
  have := reads elig; subst x4
  obtain ⟨_, x5, armed, h⟩ := bind_ok.mp h
  have := reads armed; subst x5
  ld h; ld h
  req _c h
  req _c h
  obtain ⟨_, x6, fresh, h⟩ := bind_ok.mp h
  have := reads fresh; subst x6
  ld h
  obtain ⟨_, x7, a7, h⟩ := bind_ok.mp h
  have := reads a7; subst x7
  req _c h
  obtain ⟨_, _, _, h⟩ := bind_ok.mp h
  have re : r = e := (pure_ok.mp h).1
  refine ⟨re, ?_⟩
  unfold requireCurrentRound at round
  ld round; ld round; ld round; ld round; ld round; ld round
  req same round
  ld round; ld round
  obtain ⟨time, -⟩ := require_ok.mp round
  unfold requireEligible at elig
  ld elig
  req band elig
  ld elig
  obtain ⟨conf, -⟩ := require_ok.mp elig
  unfold requireNotArmed at armed
  ld armed; ld armed; ld armed
  obtain ⟨still, -⟩ := require_ok.mp armed
  unfold requireFresh at fresh
  ld fresh; ld fresh
  req ahead fresh
  req old fresh
  ld fresh; ld fresh
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at same time band conf still ahead old
  have low : (10000000 : UInt64) ≤ s.readU64 (e + Price.price) ∧ s.readU64 (e + Price.price) ≤ 999999999 := band
  have pn : (s.readU64 (e + Price.price)).toNat ≤ 999999999 := UInt64.le_iff_toNat_le.mp low.2
  have cn : (s.readU64 (e + Price.conf)).toNat ≤ (s.readU64 (e + Price.price)).toNat := UInt64.le_iff_toNat_le.mp conf.1
  refine ⟨⟨same.1.1, same.1.2, same.2⟩, time, low, ?_, still, ⟨ahead, old⟩, ?_⟩
  · have m := UInt64.le_iff_toNat_le.mp conf.2
    have b : Policy.BPS.toNat = 10000 := rfl
    have c : Policy.MAX_CONF_BPS.toNat = 500 := rfl
    rw [UInt64.toNat_mul, UInt64.toNat_mul, b, c, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at m
    exact m
  · split at fresh
    · next c => rw [ite_eq_left c]; exact of_decide_eq_true (require_ok.mp fresh).1
    · next c => rw [ite_eq_right c]; exact of_decide_eq_true (require_ok.mp fresh).1

/-- What is `Fresh` after writes to new stack only was fresh before them. -/
theorem Fresh.back {k : Nat} {s t : SvmState} {e f slot now : UInt64} (h : Fresh t e f slot now) (u : Uses k s t)
    (ne : Near s e) (nf : Near s f) : Fresh s e f slot now := by
  have we (o : UInt64) (l : o.toNat ≤ 4096) := u.word ne l
  have wf (o : UInt64) (l : o.toNat ≤ 4096) := u.word nf l
  have b := u.byte nf (o := Ref.armed) (by decide)
  have two (x y z : UInt64) : x + y + z = x + (y + z) := UInt64.add_assoc x y z
  obtain ⟨d, r, p, c, n, sl, tm⟩ := h
  simp (disch := decide) only [two, we, wf, b] at d r p c n sl tm
  refine ⟨?_, r, p, c, n, sl, tm⟩
  simp only [two]
  exact d

/-- **A graduation's price is current.** `checkEvidence` succeeds only if the price account (account 1)
    and the mint reference (account 9) were `Fresh` when it was entered. The account list, the data of
    both accounts and the clock buffer lie above the stack, as in every instruction of a program. -/
theorem checkEvidence_fresh {arr r data clock depthOut e : UInt64} {s t : SvmState}
    (h : checkEvidence arr r data clock depthOut s = .ok e t) (room : 304 ≤ s.stackSp.toNat)
    (list : Near s arr) (price : Near s (s.readU64 (arr + 8 * 1) + 88)) (ref : Near s (s.readU64 (arr + 8 * 9) + 88))
    (time : Near s clock) :
    e = s.readU64 (arr + 8 * 1) + 88 ∧
      Fresh s (s.readU64 (arr + 8 * 1) + 88) (s.readU64 (arr + 8 * 9) + 88) (s.readU64 (clock + 0)) (s.readU64 (clock + 32)) := by
  unfold checkEvidence at h
  obtain ⟨p, x1, a1, h⟩ := bind_ok.mp h
  unfold acc at a1
  obtain ⟨ep, ex⟩ := load64_ok.mp a1
  rw [ex] at h; clear ex
  obtain ⟨q, x2, a2, h⟩ := bind_ok.mp h
  unfold acc at a2
  obtain ⟨eq, ex⟩ := load64_ok.mp a2
  rw [ex] at h; clear ex
  obtain ⟨eAt, x3, rec1, h⟩ := bind_ok.mp h
  obtain ⟨e1, u1⟩ := priceRecord_ok rec1 (by omega)
  have l1 := u1.low
  have r1 := u1.room
  obtain ⟨q2, x4, a4, h⟩ := bind_ok.mp h
  unfold acc at a4
  obtain ⟨eq2, ex⟩ := load64_ok.mp a4
  rw [ex] at h; clear ex
  obtain ⟨fAt, x5, rec2, h⟩ := bind_ok.mp h
  obtain ⟨e2, u2⟩ := referenceRecord_ok rec2 (by omega)
  have u := Uses.trans u1 u2
  have same : x3.readU64 (arr + 8 * 9) = s.readU64 (arr + 8 * 9) := u1.word list (by decide)
  obtain ⟨res, fresh⟩ := checks_ok h
  rw [e1, ep] at res fresh
  rw [e2, eq2, same] at fresh
  have w0 := u.word time (o := 0) (by decide)
  have w32 := u.word time (o := 32) (by decide)
  have out := fresh.back u price ref
  rw [w0, w32] at out
  exact ⟨res, out⟩

/-- `readClock` leaves the slot and time of the transaction in the buffer and nothing else. -/
theorem readClock_ok {out : UInt64} {u : Unit} {s t : SvmState} (h : readClock out s = .ok u t) (w : out.toNat + 40 < 2 ^ 64) :
    t.readU64 (out + 0) = s.slot ∧ t.readU64 (out + 32) = s.unixTimestamp ∧ Wrote out.toNat 40 s t := by
  unfold readClock at h
  obtain ⟨rc, x1, sys, h⟩ := bind_ok.mp h
  obtain ⟨zero, ex⟩ := require_ok.mp h; subst t
  have z : rc = 0 := beq_iff_eq.mp zero
  refine ⟨?_, ?_, clock_wrote sys w⟩
  all_goals
    unfold sysGetClock at sys
    split at sys
    · cases sys; exact absurd z (by decide)
    split at sys
    · cases sys
    cases sys
    have at' (o : UInt64) (l : o.toNat + 8 ≤ 40) : (out + o).toNat = out.toNat + o.toNat := plus (by omega)
    have a0 := at' 0 (by decide); have a8 := at' 8 (by decide); have a16 := at' 16 (by decide)
    have a24 := at' 24 (by decide); have a32 := at' 32 (by decide)
    have n0 : (0 : UInt64).toNat = 0 := rfl
    have n8 : (8 : UInt64).toNat = 8 := rfl
    have n16 : (16 : UInt64).toNat = 16 := rfl
    have n24 : (24 : UInt64).toNat = 24 := rfl
    have n32 : (32 : UInt64).toNat = 32 := rfl
    have e : out + 0 = out := UInt64.add_zero out
    have skip (m : SvmState) (q p v : UInt64) (hq : q.toNat + 8 < 2 ^ 64) (hp : p.toNat + 8 ≤ 2 ^ 64)
        (d : q.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ q.toNat) : (m.writeU64 q v).readU64 p = m.readU64 p :=
      (wrote64 (p := q) (v := v) m hq).r64 (by omega) hp
  · rw [e]
    rw [skip _ (out + 32) out _ (by omega) (by omega) (by omega), skip _ (out + 24) out _ (by omega) (by omega) (by omega),
      skip _ (out + 16) out _ (by omega) (by omega) (by omega), skip _ (out + 8) out _ (by omega) (by omega) (by omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  · exact SvmState.readU64_writeU64_same _ _ _

/-! ### From the entry of the instruction to the evidence check

Before `checkEvidence` runs, `AssertGraduationV1` searches and compares the market's addresses. Those steps
write only new stack and leave the slot and time alone, so what the evidence check finds is what the
instruction was given. -/

instance (a i : UInt64) : Reads (keyAt a i) := by only_reads [keyAt, acc]
instance (a i : UInt64) : Reads (dataAt a i) := by only_reads [dataAt, acc]
instance (p a b c d : UInt64) : Reads (keyIs p a b c d) := by only_reads [keyIs]
instance (a o n : UInt64) (m : UInt32) (e : UInt64) : Reads (requireForm a o n m e) := by only_reads [requireForm]
instance (a b : UInt64) : Reads (releaseRecord a b) := by only_reads [releaseRecord, keyIs, requireSame]
instance (a b c : UInt64) : Reads (requireTailBump a b c) := by only_reads [requireTailBump, byteAt]

/-- `t` comes from `s` by writes to at most `k` bytes of new stack, at the same slot and time, with a stack
    pointer of at most `c`. -/
structure Stays (c k : Nat) (s t : SvmState) : Prop where
  uses : Uses k s t
  slot : t.slot = s.slot
  time : t.unixTimestamp = s.unixTimestamp
  under : t.stackSp.toNat ≤ c

theorem Stays.more {c j k : Nat} {s t : SvmState} (a : Stays c j s t) (h : j ≤ k) : Stays c k s t :=
  ⟨a.uses.more h, a.slot, a.time, a.under⟩

/-- A write into a block that was already taken. -/
theorem Stays.put {c k : Nat} {s y z : SvmState} {p o v : UInt64} (u : Stays c k s y) (d : storeU64 p o v y = .ok () z) {n : Nat}
    (l : o.toNat + 8 ≤ n) (top : p.toNat + n ≤ s.stackSp.toNat) : Stays c k s z := by
  have big : p.toNat + n < 2 ^ 64 := by have := s.stackSp.toNat_lt; omega
  have t := timeless_ok d
  have w : Wrote p.toNat n y z := by rw [store64_ok.mp d]; exact in64 l big
  exact ⟨u.uses.wrote w top, t.1.trans u.slot, t.2.trans u.time, by rw [w.sp]; exact u.under⟩

/-- Taking a new block from the stack. -/
theorem Stays.alloc {c k : Nat} {s y z : SvmState} {n p : UInt64} (u : Stays c k s y) (d : stackAlloc n y = .ok p z)
    (al : (n + 7) &&& 0xFFFFFFFFFFFFFFF8 = n) (room : k + n.toNat ≤ s.stackSp.toNat) :
    Stays c (k + n.toNat) s z ∧ p.toNat + n.toNat = y.stackSp.toNat ∧ z.stackSp = p := by
  have q := u.uses.room; have q' := u.uses.low; have q'' := u.under
  obtain ⟨e, sp, us⟩ := alloc_ok d al (by omega)
  have t := timeless_ok d
  refine ⟨⟨u.uses.trans us, t.1.trans u.slot, t.2.trans u.time, ?_⟩, by omega, sp⟩
  rw [sp]; omega

instance (p o v : UInt64) : Timeless (part p o v 0) := by timeless [part]
instance (p i q l : UInt64) : Timeless (part p i q l) := by timeless [part]
instance (s : UInt64) (tag : UInt32) (key : UInt64) : Timeless (seedStart s tag key) := by timeless [seedStart, part]

/-- A block of seeds is filled: tag, two or three entries, all inside the block of 120 bytes. -/
theorem part_wrote {base : SvmState} {c k : Nat} {y z : SvmState} {s vec i p len : UInt64} (u : Stays c k base y)
    (d : part vec i p len y = .ok () z) (at' : vec = s + 16) (il : i.toNat < 4) (top : s.toNat + 120 ≤ base.stackSp.toNat) :
    Stays c k base z := by
  have big : s.toNat + 120 < 2 ^ 64 := by have := base.stackSp.toNat_lt; omega
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have ev : vec.toNat = s.toNat + 16 := by rw [at', plus (by omega), n16]
  have mi : (16 * i).toNat = 16 * i.toNat := by rw [UInt64.toNat_mul, n16]; omega
  have mi8 : (16 * i + 8).toNat = 16 * i.toNat + 8 := by rw [plus (by omega), mi, n8]
  unfold part at d
  obtain ⟨_, x, a, b⟩ := bind_ok.mp d
  have one := u.put a (n := 64) (by omega) (by omega : vec.toNat + 64 ≤ base.stackSp.toNat)
  exact one.put b (n := 64) (by omega) (by omega)

/-- The search of an address writes into the block of 120 bytes only. -/
theorem search_stays {base : SvmState} {c k : Nat} {y z : SvmState} {s n program err : UInt64} (u : Stays c k base y)
    (d : search s n program err y = .ok () z) (top : s.toNat + 120 ≤ base.stackSp.toNat) : Stays c k base z := by
  have big : s.toNat + 120 < 2 ^ 64 := by have := base.stackSp.toNat_lt; omega
  unfold search at d
  obtain ⟨rc, x, a, b⟩ := bind_ok.mp d
  rw [(require_ok.mp b).2]
  have t := timeless_ok a
  have wr : Wrote s.toNat 120 y x := find_wrote a (by decide) big
  exact ⟨u.uses.wrote wr top, t.1.trans u.slot, t.2.trans u.time, by rw [wr.sp]; exact u.under⟩

theorem canonical_stays {tag : UInt32} {key program target err b : UInt64} {base y z : SvmState} {c k : Nat} (u : Stays c k base y)
    (d : canonical tag key program target err y = .ok b z) (room : k + 120 ≤ base.stackSp.toNat) : Stays c (k + 120) base z := by
  unfold canonical at d
  obtain ⟨s, x, al, d⟩ := bind_ok.mp d
  have n120 : seedBlock.toNat = 120 := rfl
  obtain ⟨u1, es, -⟩ := u.alloc al (by decide) (by rw [n120]; exact room)
  rw [n120] at u1 es
  have top : s.toNat + 120 ≤ base.stackSp.toNat := by have := u.uses.room; have := u.uses.low; omega
  have big : s.toNat + 120 < 2 ^ 64 := by have := base.stackSp.toNat_lt; omega
  obtain ⟨_, x1, st, d⟩ := bind_ok.mp d
  have u2 : Stays c (k + 120) base x1 := by
    unfold seedStart at st
    obtain ⟨_, a1, w, st⟩ := bind_ok.mp st
    have v1 : Stays c (k + 120) base a1 := by
      have t := timeless_ok w
      have wr : Wrote s.toNat 120 x a1 := by rw [store32_ok.mp w]; exact in32 (by decide) big
      exact ⟨u1.uses.wrote wr top, t.1.trans u1.slot, t.2.trans u1.time, by rw [wr.sp]; exact u1.under⟩
    obtain ⟨_, a2, p0, p1⟩ := bind_ok.mp st
    exact part_wrote (part_wrote v1 p0 rfl (by decide) top) p1 rfl (by decide) top
  obtain ⟨_, x2, se, d⟩ := bind_ok.mp d
  have u3 := search_stays u2 se top
  obtain ⟨_, x3, same, d⟩ := bind_ok.mp d
  have := reads same; subst x3
  have rd : Reads (byteAt s 112) := inferInstance
  rw [reads d]
  exact u3

theorem poolBump_stays {r data target b : UInt64} {base y z : SvmState} {c k : Nat} (u : Stays c k base y)
    (d : poolBump r data target y = .ok b z) (room : k + 120 ≤ base.stackSp.toNat) : Stays c (k + 120) base z := by
  unfold poolBump at d
  obtain ⟨s, x, al, d⟩ := bind_ok.mp d
  have n120 : seedBlock.toNat = 120 := rfl
  obtain ⟨u1, es, -⟩ := u.alloc al (by decide) (by rw [n120]; exact room)
  rw [n120] at u1 es
  have top : s.toNat + 120 ≤ base.stackSp.toNat := by have := u.uses.room; have := u.uses.low; omega
  have big : s.toNat + 120 < 2 ^ 64 := by have := base.stackSp.toNat_lt; omega
  obtain ⟨_, x1, st, d⟩ := bind_ok.mp d
  have u2 : Stays c (k + 120) base x1 := by
    unfold seedStart at st
    obtain ⟨_, a1, w, st⟩ := bind_ok.mp st
    have v1 : Stays c (k + 120) base a1 := by
      have t := timeless_ok w
      have wr : Wrote s.toNat 120 x a1 := by rw [store32_ok.mp w]; exact in32 (by decide) big
      exact ⟨u1.uses.wrote wr top, t.1.trans u1.slot, t.2.trans u1.time, by rw [wr.sp]; exact u1.under⟩
    obtain ⟨_, a2, p0, p1⟩ := bind_ok.mp st
    exact part_wrote (part_wrote v1 p0 rfl (by decide) top) p1 rfl (by decide) top
  obtain ⟨_, x2, p2, d⟩ := bind_ok.mp d
  have u3 := part_wrote u2 p2 rfl (by decide) top
  obtain ⟨_, x3, se, d⟩ := bind_ok.mp d
  have u4 := search_stays u3 se top
  obtain ⟨_, x4, same, d⟩ := bind_ok.mp d
  have := reads same; subst x4
  rw [reads d]
  exact u4

theorem matcherBump_stays {r pool target b : UInt64} {base y z : SvmState} {c k : Nat} (u : Stays c k base y)
    (d : matcherBump r pool target y = .ok b z) (room : k + 120 ≤ base.stackSp.toNat) : Stays c (k + 120) base z := by
  unfold matcherBump at d
  obtain ⟨s, x, al, d⟩ := bind_ok.mp d
  have n120 : seedBlock.toNat = 120 := rfl
  obtain ⟨u1, es, -⟩ := u.alloc al (by decide) (by rw [n120]; exact room)
  rw [n120] at u1 es
  have top : s.toNat + 120 ≤ base.stackSp.toNat := by have := u.uses.room; have := u.uses.low; omega
  have big : s.toNat + 120 < 2 ^ 64 := by have := base.stackSp.toNat_lt; omega
  have word {y z : SvmState} {j : Nat} {o : UInt64} {v : UInt32} (u : Stays c j base y) (d : storeU32 s o v y = .ok () z)
      (l : o.toNat + 4 ≤ 120) : Stays c j base z := by
    have t := timeless_ok d
    have wr : Wrote s.toNat 120 y z := by rw [store32_ok.mp d]; exact in32 l big
    exact ⟨u.uses.wrote wr top, t.1.trans u.slot, t.2.trans u.time, by rw [wr.sp]; exact u.under⟩
  obtain ⟨_, x0, w0, d⟩ := bind_ok.mp d
  have v0 := word u1 w0 (by decide)
  obtain ⟨_, x1, st, d⟩ := bind_ok.mp d
  have u2 : Stays c (k + 120) base x1 := by
    unfold seedStart at st
    obtain ⟨_, a1, w, st⟩ := bind_ok.mp st
    have v1 := word v0 w (by decide)
    obtain ⟨_, a2, p0, p1⟩ := bind_ok.mp st
    exact part_wrote (part_wrote v1 p0 rfl (by decide) top) p1 rfl (by decide) top
  obtain ⟨_, x2, p2, d⟩ := bind_ok.mp d
  have u3 := part_wrote u2 p2 rfl (by decide) top
  obtain ⟨_, x3, se, d⟩ := bind_ok.mp d
  have u4 := search_stays u3 se top
  obtain ⟨_, x4, same, d⟩ := bind_ok.mp d
  have := reads same; subst x4
  rw [reads d]
  exact u4

/-- Takes the next step of the run `h`, one that only reads. -/
macro "rd " h:ident : tactic => `(tactic|
  (have next := bind_ok.mp $h:ident
   clear $h:ident
   obtain ⟨_, _, one, $h:ident⟩ := next
   have same := reads one
   rw [same] at $h:ident
   clear one same))

theorem marketAddresses_stays {arr r data found : UInt64} {base y z : SvmState} {c k : Nat} (u : Stays c k base y)
    (d : checkMarketAddresses arr r data found y = .ok () z) (room : k + 480 ≤ base.stackSp.toNat)
    (top : found.toNat + 24 ≤ base.stackSp.toNat) : Stays c (k + 480) base z := by
  unfold checkMarketAddresses at d
  rd d
  rd d
  obtain ⟨_, x1, c1, d⟩ := bind_ok.mp d
  have u1 := canonical_stays u c1 (by omega)
  rd d; rd d
  obtain ⟨_, x2, c2, d⟩ := bind_ok.mp d
  have u2 := canonical_stays u1 c2 (by omega)
  rd d; rd d; rd d; rd d
  obtain ⟨_, x3, c3, d⟩ := bind_ok.mp d
  have u3 := canonical_stays u2 c3 (by omega)
  rd d
  obtain ⟨_, x4, p, d⟩ := bind_ok.mp d
  have u4 := u3.put p (n := 24) (by decide) top
  obtain ⟨_, x5, c4, d⟩ := bind_ok.mp d
  have u5 := canonical_stays u4 c4 (by omega)
  rd d
  exact (u5.put d (n := 24) (by decide) top).more (by omega)

theorem escrowAddresses_stays {arr r data : UInt64} {base y z : SvmState} {c k : Nat} (u : Stays c k base y)
    (d : checkEscrowAddresses arr r data y = .ok () z) (room : k + 600 ≤ base.stackSp.toNat) : Stays c (k + 600) base z := by
  unfold checkEscrowAddresses at d
  rd d
  rd d
  obtain ⟨_, x1, c1, d⟩ := bind_ok.mp d
  have u1 := canonical_stays u c1 (by omega)
  rd d; rd d
  obtain ⟨_, x2, c2, d⟩ := bind_ok.mp d
  have u2 := canonical_stays u1 c2 (by omega)
  rd d; rd d
  obtain ⟨_, x3, c3, d⟩ := bind_ok.mp d
  have u3 := canonical_stays u2 c3 (by omega)
  rd d; rd d
  obtain ⟨_, x4, c4, d⟩ := bind_ok.mp d
  have u4 := canonical_stays u3 c4 (by omega)
  rd d
  obtain ⟨_, x5, c5, d⟩ := bind_ok.mp d
  have u5 := canonical_stays u4 c5 (by omega)
  rd d
  rw [reads d]
  exact u5.more (by omega)

theorem addresses_stays {arr r data found : UInt64} {base y z : SvmState} {c k : Nat} (u : Stays c k base y)
    (d : checkAddresses arr r data found y = .ok () z) (room : k + 1440 ≤ base.stackSp.toNat)
    (top : found.toNat + 24 ≤ base.stackSp.toNat) : Stays c (k + 1440) base z := by
  unfold checkAddresses at d
  rd d
  obtain ⟨_, x1, c1, d⟩ := bind_ok.mp d
  have u1 := poolBump_stays u c1 (by omega)
  obtain ⟨_, x2, p, d⟩ := bind_ok.mp d
  have u2 := u1.put p (n := 24) (by decide) top
  obtain ⟨_, x3, c3, d⟩ := bind_ok.mp d
  have u3 := marketAddresses_stays u2 c3 (by omega) top
  rd d
  obtain ⟨_, x4, c4, d⟩ := bind_ok.mp d
  have u4 := canonical_stays u3 c4 (by omega)
  rd d; rd d
  obtain ⟨_, x5, c5, d⟩ := bind_ok.mp d
  have u5 := matcherBump_stays u4 c5 (by omega)
  rd d
  exact (escrowAddresses_stays u5 d (by omega)).more (by omega)

/-- **A graduation's price is current.** A successful `AssertGraduationV1` has judged the price account
    (account 1) and the mint reference (account 9), as the instruction found them, against the slot and time
    of its own transaction, and both passed every limit of `Fresh`. -/
theorem assertGraduation_fresh {arr data program : UInt64} {u : Unit} {s t : SvmState}
    (h : assertGraduation arr data program s = .ok u t) (i : Input s arr 14) (room : 4096 ≤ s.stackSp.toNat) :
    Fresh s (s.readU64 (arr + 8 * 1) + 88) (s.readU64 (arr + 8 * 9) + 88) s.slot s.unixTimestamp := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  unfold assertGraduation at h
  ld h
  req _c h
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have n24 : (24 : UInt64).toNat = 24 := rfl
  have n48 : (48 : UInt64).toNat = 48 := rfl
  obtain ⟨clock, s1, ac, h⟩ := bind_ok.mp h
  obtain ⟨u1, ec, sp1⟩ := (⟨Uses.refl s, rfl, rfl, Nat.le_refl _⟩ : Stays s.stackSp.toNat 0 s s).alloc ac (by decide) (by rw [n40]; omega)
  rw [n40] at u1 ec
  obtain ⟨found, s2, af, h⟩ := bind_ok.mp h
  obtain ⟨u2, ef, sp2⟩ := u1.alloc af (by decide) (by rw [n24]; omega)
  rw [n24] at u2 ef
  rw [sp1] at ef
  obtain ⟨values, s3, av, h⟩ := bind_ok.mp h
  obtain ⟨u3, ev, sp3⟩ := u2.alloc av (by decide) (by rw [n48]; omega)
  rw [n48] at u3 ev
  rw [sp2] at ev
  have ftop : found.toNat + 24 ≤ s.stackSp.toNat := by omega
  obtain ⟨_, s4, a0, h⟩ := bind_ok.mp h
  have := reads a0; subst s4
  obtain ⟨r, s5, rr, h⟩ := bind_ok.mp h
  have := reads rr; subst s5
  obtain ⟨_, s6, ki, h⟩ := bind_ok.mp h
  have := reads ki; subst s6
  req _c h
  obtain ⟨_, before, addr, h⟩ := bind_ok.mp h
  have u4 := addresses_stays (c := s3.stackSp.toNat) ⟨u3.uses, u3.slot, u3.time, Nat.le_refl _⟩ addr (by omega) ftop
  obtain ⟨_, after, clk, h⟩ := bind_ok.mp h
  have q := u4.uses.room; have q' := u4.uses.low
  have cbig : clock.toNat + 40 < 2 ^ 64 := by have := s.stackSp.toNat_lt; omega
  obtain ⟨atSlot, atTime, wrote⟩ := readClock_ok clk cbig
  have tc : Timeless (readClock clock) := by timeless [readClock]
  have tt := timeless_ok clk
  have u5 : Stays s3.stackSp.toNat (0 + 40 + 24 + 48 + 1440) s after :=
    ⟨u4.uses.wrote wrote (by omega), tt.1.trans u4.slot, tt.2.trans u4.time, by rw [wrote.sp]; exact u4.under⟩
  obtain ⟨slot, s8, l0, h⟩ := bind_ok.mp h
  obtain ⟨es, ex⟩ := load64_ok.mp l0
  rw [ex] at h; clear ex
  obtain ⟨_, during, put, h⟩ := bind_ok.mp h
  have u6 := u5.put put (n := 48) (by decide) (by omega : values.toNat + 48 ≤ s.stackSp.toNat)
  obtain ⟨e, done, judge, -⟩ := bind_ok.mp h
  have zero : values + 0 = values := UInt64.add_zero values
  have w : Wrote values.toNat 8 after during := by
    rw [store64_ok.mp put, zero]; exact wrote64 after (by have := s.stackSp.toNat_lt; omega)
  have off (o : UInt64) (l : o.toNat + 8 ≤ 40) : during.readU64 (clock + o) = after.readU64 (clock + o) := by
    have e : (clock + o).toNat = clock.toNat + o.toNat := plus (by omega)
    exact w.r64 (by omega) (by omega)
  have us := u6.uses
  have q6 := us.room; have q6' := us.low
  have m1 : during.readU64 (arr + 8 * 1) = s.readU64 (arr + 8 * 1) := i.same us.ran 1 (by decide)
  have m9 : during.readU64 (arr + 8 * 9) = s.readU64 (arr + 8 * 9) := i.same us.ran 9 (by decide)
  have nl : Near during arr := ⟨by omega, by omega⟩
  have np (j : UInt64) (l : j.toNat < 14) : Near s (s.readU64 (arr + 8 * j) + 88) := (near (i.acc j l) top).2
  have nd {x : UInt64} (n : Near s x) : Near during x := ⟨by have := n.1; omega, n.2⟩
  have s3v : s3.stackSp.toNat = values.toNat := by rw [sp3]
  have nc : Near during clock := by
    have := u6.under
    exact ⟨by omega, by omega⟩
  have dr : 304 ≤ during.stackSp.toNat := by omega
  have out := (checkEvidence_fresh judge dr nl (by rw [m1]; exact nd (np 1 (by decide)))
    (by rw [m9]; exact nd (np 9 (by decide))) nc).2
  rw [m1, m9, off 0 (by decide), off 32 (by decide), atSlot, atTime, u4.slot, u4.time] at out
  exact out.back us (np 1 (by decide)) (np 9 (by decide))

/-! ### The theorem is not empty, and it says something -/

theorem input_satisfiable : ∃ (s : SvmState) (arr : UInt64), Input s arr 14 ∧ 4096 ≤ s.stackSp.toNat := by
  let s : SvmState := { mem := fun a => if a.toNat % 8 = 4 then 4 else 0, stackSp := 0x2000 }
  have word (a : UInt64) (al : a.toNat % 8 = 0) (hi : a.toNat + 8 < 2 ^ 64) : s.readU64 a = ACC_MEM_LO := by
    have byte (k : UInt64) (l : k.toNat < 8) : s.mem (a + k) = if k.toNat = 4 then 4 else 0 := by
      have e : (a + k).toNat % 8 = k.toNat := by
        rw [plus (by omega)]; omega
      show (if (a + k).toNat % 8 = 4 then (4 : UInt8) else 0) = _
      rw [e]
    have b0 : s.mem a = 0 := by
      have := byte 0 (by decide)
      rwa [UInt64.add_zero] at this
    simp only [SvmState.readU64, SvmState.readU32, UInt64.add_assoc, UInt64.reduceAdd, b0, byte 1 (by decide), byte 2 (by decide),
      byte 3 (by decide), byte 4 (by decide), byte 5 (by decide), byte 6 (by decide), byte 7 (by decide)]
    decide
  have pointer (i : UInt64) (l : i.toNat < 14) : s.readU64 (0x3000 + 8 * i) = ACC_MEM_LO := by
    have m : (8 * i).toNat = 8 * i.toNat := by
      rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl]
      omega
    have c : (0x3000 : UInt64).toNat = 12288 := rfl
    have e : (0x3000 + 8 * i : UInt64).toNat = 12288 + 8 * i.toNat := by rw [plus (by omega), m, c]
    exact word _ (by omega) (by omega)
  refine ⟨s, 0x3000, ⟨by decide, by decide, fun i l => ?_, fun i j li lj => Or.inl ?_⟩, by decide⟩
  · rw [pointer i l]
    exact ⟨Nat.le_refl _, by decide⟩
  · rw [pointer i li, pointer j lj]

/-- A price signed more than 286 slots before the transaction is not `Fresh`, so no graduation succeeds with it. -/
theorem fresh_refuses_old {s : SvmState} {e f slot now : UInt64} (old : 286 < slot - s.readU64 (e + Price.signedSlot)) :
    ¬ Fresh s e f slot now := fun h =>
  absurd (UInt64.lt_of_lt_of_le old h.signed.2) (UInt64.lt_irrefl _)

end PerpUpG0003.VerifierFreshness
