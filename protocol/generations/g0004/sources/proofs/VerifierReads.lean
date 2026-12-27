/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The Verifier's graduation writes to its own stack only, also between its checks. So all its checks read the accounts as they
  stood when `assertGraduation` began, if these lie above the stack, as the loader puts them.
-/
import PerpUpG0004.LpStart
import PerpUpG0004.EmptiedProofs
import PerpUpG0004.Verifier.Graduation

set_option autoImplicit false

namespace PerpUpG0004.VerifierReads

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Verifier

/-- An accepted run of `f` that begins with the stack pointer at `B` or below writes nothing from `B` on, takes at most `k` bytes of
    stack and gives none back. -/
structure Below {α : Type} (B : Nat) (f : SolanaM α) (k : Nat) : Prop where
  run : ∀ (s : SvmState) (a : α) (t : SvmState), k ≤ s.stackSp.toNat → s.stackSp.toNat ≤ B → f s = .ok a t →
    t.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ t.stackSp.toNat + k ∧ ∀ x : UInt64, B ≤ x.toNat → t.mem x = s.mem x

variable {α β : Type} {B : Nat}

theorem Below.upto {f : SolanaM α} {j k : Nat} (i : Below B f j) (h : j ≤ k) : Below B f k := ⟨fun s a t r l e => by
  obtain ⟨p, q, m⟩ := i.run s a t (by omega) l e
  exact ⟨p, by omega, m⟩⟩
theorem below_step {m : SolanaM α} {f : α → SolanaM β} {j k : Nat} (i : Below B m j) (n : ∀ a, Below B (f a) k) :
    Below B (m >>= f) (j + k) := ⟨fun s a t r l e => by
  obtain ⟨x, u, h1, h2⟩ := bind_ok.mp e
  obtain ⟨p, q, w⟩ := i.run s x u (by omega) l h1
  obtain ⟨p', q', w'⟩ := (n x).run u a t (by omega) (by omega) h2
  exact ⟨by omega, by omega, fun y hy => (w' y hy).trans (w y hy)⟩⟩
theorem below_either {c : Prop} [Decidable c] {f g : SolanaM α} {j k : Nat} (i : Below B f j) (n : Below B g k) :
    Below B (if c then f else g) (j + k) := by
  split
  · exact i.upto (by omega)
  · exact n.upto (by omega)
theorem below_reads {f : SolanaM α} [i : Reads f] : Below B f 0 := ⟨fun s a t _ _ e => by
  rw [i.same s a t e]; exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl⟩⟩
/-- New stack lies below `B`, and what follows may write there. -/
theorem below_alloc {n : UInt64} {f : UInt64 → SolanaM β} {k : Nat} (whole : (n + 7) &&& 0xFFFFFFFFFFFFFFF8 = n)
    (h : ∀ p : UInt64, p.toNat + n.toNat ≤ B → Below B (f p) k) : Below B (stackAlloc n >>= f) (n.toNat + k) := ⟨fun s a t r l e => by
  obtain ⟨p, u, h1, h2⟩ := bind_ok.mp e
  obtain ⟨at_, sp, us⟩ := alloc_ok h1 whole (by omega)
  have low := us.low; have room := us.room
  obtain ⟨p', q', w'⟩ := (h p (by omega)).run u a t (by omega) (by omega) h2
  exact ⟨by omega, by omega, fun y hy => (w' y hy).trans (us.mem y (by omega))⟩⟩
theorem below_wrote {f : SolanaM α} (h : ∀ s a t, f s = .ok a t → ∃ p n, Wrote p n s t ∧ p + n ≤ B) : Below B f 0 := ⟨fun s a t _ _ e => by
  obtain ⟨p, n, w, l⟩ := h s a t e
  rw [w.sp]
  exact ⟨Nat.le_refl _, Nat.le_refl _, fun x hx => w.mem x (.inr (by omega))⟩⟩

/-! Where a write goes: `p` is the place itself, a sum of a block's address and an offset. -/

theorem below64 {p o v : UInt64} (h : (p + o).toNat + 8 ≤ B ∧ B < 2 ^ 63) : Below B (storeU64 p o v) 0 :=
  below_wrote fun s _ _ e => ⟨_, _, by rw [store64_ok.mp e]; exact wrote64 s (by omega), h.1⟩
theorem below32 {p o : UInt64} {v : UInt32} (h : (p + o).toNat + 4 ≤ B ∧ B < 2 ^ 63) : Below B (storeU32 p o v) 0 :=
  below_wrote fun s _ _ e => ⟨_, _, by rw [store32_ok.mp e]; exact wrote32 s (by omega), h.1⟩
theorem below8 {p o : UInt64} {v : UInt8} (h : (p + o).toNat + 1 ≤ B ∧ B < 2 ^ 63) : Below B (storeU8 p o v) 0 :=
  below_wrote fun s _ _ e => ⟨_, _, by rw [store8_ok.mp e]; exact wrote8 s, h.1⟩
theorem below_sha {v n p : UInt64} (h : p.toNat + 32 ≤ B ∧ B < 2 ^ 63) : Below B (sysSha256 v n p) 0 :=
  below_wrote fun s _ _ e => ⟨_, _, sha_wrote e (by omega), h.1⟩
theorem below_find {p v n g : UInt64} (h : p.toNat + 120 ≤ B ∧ B < 2 ^ 63) :
    Below B (sysTryFindProgramAddress v n g (p + 80) (p + 112)) 0 :=
  below_wrote fun s _ _ e => ⟨p.toNat, 120, find_wrote e (by decide) (by omega), h.1⟩
theorem below_clock {p : UInt64} (h : p.toNat + 40 ≤ B ∧ B < 2 ^ 63) : Below B (sysGetClock p) 0 :=
  below_wrote fun s a t e => by
    refine ⟨p.toNat, 40, ?_, h.1⟩
    unfold sysGetClock at e
    split at e
    · cases e; exact ⟨fun _ _ => rfl, rfl, rfl⟩
    split at e
    · cases e
    cases e
    have a8 : (p + 8).toNat = p.toNat + 8 := plus (by simp; omega)
    have a16 : (p + 16).toNat = p.toNat + 16 := plus (by simp; omega)
    have a24 : (p + 24).toNat = p.toNat + 24 := plus (by simp; omega)
    have a32 : (p + 32).toNat = p.toNat + 32 := plus (by simp; omega)
    refine ⟨fun y hy => ?_, rfl, rfl⟩
    refine ((wrote64 _ (by omega)).mem y (by omega)).trans (((wrote64 _ (by omega)).mem y (by omega)).trans
      (((wrote64 _ (by omega)).mem y (by omega)).trans (((wrote64 _ (by omega)).mem y (by omega)).trans
        ((wrote64 _ (by omega)).mem y (by omega)))))

/-- Shows that a place lies below `B`. -/
macro "sums" : tactic =>
  `(tactic| ((try simp only [seedBlock, Qty.block, Qty.risk, Qty.ceiling, Qty.base, Qty.maxOi, UInt64.reduceToNat, UInt64.toNat_add,
      UInt64.toNat_mul, UInt64.reduceMul, UInt64.reduceAdd] at *); omega))

/-- Shows that the functions named write below `B` only, with the stack that their steps take. The terms after `with` are for the
    functions they call that get a place to write to. -/
macro "belows" " [" ds:ident,* "]" " with" " [" ls:term,* "]" : tactic => do
  let calls ← ls.getElems.mapM fun l => `(tacticSeq| (with_reducible apply $l; sums))
  `(tactic| (unfold $[$ds]*; (try dsimp only); exact Below.upto (by
      repeat' (first
        | intro _
        | (with_reducible apply below_alloc; · decide)
        | with_reducible apply below_step
        | with_reducible apply below_either
        | exact below_reads
        $[| $calls:tacticSeq]*
        | (with_reducible apply below64; sums)
        | (with_reducible apply below32; sums)
        | (with_reducible apply below8; sums)
        | (with_reducible apply below_sha; sums)
        | (with_reducible apply below_find; sums)
        | (with_reducible apply below_clock; sums))) (by decide)))

/-! ### The functions of the graduation -/

local instance (p : UInt64) : Reads (rawLoadU64 p) :=
  ⟨fun s a t h => (load64_ok.mp (show loadU64 p 0 s = .ok a t by simpa [loadU64] using h)).2⟩
instance (p a b c d : UInt64) : Reads (Verifier.keyIs p a b c d) := by only_reads [Verifier.keyIs]
instance (a b e : UInt64) : Reads (Verifier.requireSame a b e) := by only_reads [Verifier.requireSame]
instance (p a v e : UInt64) : Reads (requireWord p a v e) := by only_reads [requireWord]
instance (a o s : UInt64) (m : UInt32) (e : UInt64) : Reads (requireForm a o s m e) := by only_reads [requireForm]
instance (p i n a : UInt64) : Reads (Verifier.orLoop p i n a) := ⟨fun _ _ _ h => LpStart.loop_same h⟩
instance (p n e : UInt64) : Reads (requireZero p n e) := by only_reads [requireZero]
instance (p a : UInt64) : Reads (byteAt p a) := by only_reads [byteAt]
instance (a i : UInt64) : Reads (Verifier.acc a i) := by only_reads [Verifier.acc]
instance (a i : UInt64) : Reads (Verifier.keyAt a i) := by only_reads [Verifier.keyAt]
instance (a i : UInt64) : Reads (Verifier.dataAt a i) := by only_reads [Verifier.dataAt]
instance (d i f : UInt64) : Reads (requireTailBump d i f) := by only_reads [requireTailBump]
instance (a p : UInt64) : Reads (releaseRecord a p) := ⟨fun _ _ _ h => (EmptiedProofs.release_read h).1⟩
instance (a w : UInt64) : Reads (poolRecord a w) := ⟨fun _ _ _ h => (EmptiedProofs.pool_read h).1⟩
instance (a l d : UInt64) : Reads (checkPoolKeys a l d) := by only_reads [checkPoolKeys]
instance (a l d v q : UInt64) : Reads (checkPoolValues a l d v q) := by only_reads [checkPoolValues]
instance (l : UInt64) : Reads (checkPoolZeros l) := by only_reads [checkPoolZeros]
instance (x m a e : UInt64) : Reads (checkEscrow x m a e) := by only_reads [checkEscrow]
instance (d c q v : UInt64) : Reads (dexRecord d c q v) := by only_reads [dexRecord]
instance (v q : UInt64) : Reads (checkVault v q) := by only_reads [checkVault]
instance (m : UInt64) : Reads (checkMarketTerms m) := by only_reads [checkMarketTerms]
instance (m c : UInt64) : Reads (checkCeiling m c) := by only_reads [checkCeiling]
instance (m p s b : UInt64) : Reads (checkFirstPrice m p s b) := by only_reads [checkFirstPrice]
instance (a r v : UInt64) : Reads (checkPortfolio a r v) := by only_reads [checkPortfolio]
instance (a r m : UInt64) : Reads (checkMatcherTerms a r m) := by only_reads [checkMatcherTerms]
instance (c q : UInt64) : Reads (checkMatcherQuantities c q) := by only_reads [checkMatcherQuantities]
instance (a r d v q : UInt64) : Reads (checkMarketSide a r d v q) := by only_reads [checkMarketSide]
instance (a r d o m : UInt64) : Reads (checkAdapterBinding a r d o m) := by only_reads [checkAdapterBinding]
instance (a e p s : UInt64) : Reads (checkAdapterState a e p s) := by only_reads [checkAdapterState]
instance (a r d f v : UInt64) : Reads (checkOracleSide a r d f v) := by only_reads [checkOracleSide]
instance (e f : UInt64) : Reads (requireCurrentRound e f) := by only_reads [requireCurrentRound]
instance (f c : UInt64) : Reads (requireNotArmed f c) := by only_reads [requireNotArmed]
instance (e c : UInt64) : Reads (Verifier.requireFresh e c) := by only_reads [Verifier.requireFresh]
instance (e : UInt64) : Reads (requireEligible e) := by only_reads [requireEligible]
instance (a b d : UInt64) : Reads (Math.mulDiv64 a b d) := ⟨fun _ _ _ h => ((Math.mulDiv64_ok_iff ..).mp h).2.2⟩

theorem canonical_below {g : UInt32} {k p t e : UInt64} (b : B < 2 ^ 63) : Below B (canonical g k p t e) 120 := by
  belows [canonical, seedStart, part, search] with []
theorem pool_bump_below {r d t : UInt64} (b : B < 2 ^ 63) : Below B (poolBump r d t) 120 := by
  belows [poolBump, seedStart, part, search] with []
theorem matcher_bump_below {r d t : UInt64} (b : B < 2 ^ 63) : Below B (matcherBump r d t) 120 := by
  belows [matcherBump, seedStart, part, search] with []
theorem numbered_bump_below {g : UInt32} {r p n t : UInt64} (b : B < 2 ^ 63) : Below B (numberedBump g r p n t) 120 := by
  belows [numberedBump, seedStart, part, search] with []
theorem price_diff_below {e m f t : UInt64} (b : B < 2 ^ 63) : Below B (priceDiff e m f t) 160 := by
  belows [priceDiff, seedsDiff, part] with []
theorem reference_diff_below {e m f t : UInt64} (b : B < 2 ^ 63) : Below B (referenceDiff e m f t) 160 := by
  belows [referenceDiff, seedsDiff, part] with []
theorem price_record_below {e r f m : UInt64} (b : B < 2 ^ 63) : Below B (priceRecord e r f m) 160 := by
  belows [priceRecord] with [price_diff_below]
theorem reference_record_below {r f m : UInt64} (b : B < 2 ^ 63) : Below B (referenceRecord r f m) 160 := by
  belows [referenceRecord] with [reference_diff_below]
theorem evidence_below {a r d c o : UInt64} (h : o.toNat + 8 ≤ B ∧ B < 2 ^ 63) : Below B (checkEvidence a r d c o) 320 := by
  obtain ⟨h, b⟩ := h
  belows [checkEvidence] with [price_record_below, reference_record_below]
theorem quantities_below {p d c q : UInt64} (h : q.toNat + 32 ≤ B ∧ B < 2 ^ 63) : Below B (deriveQuantities p d c q) 0 := by
  obtain ⟨h, b⟩ := h
  belows [deriveQuantities] with []
theorem read_clock_below {p : UInt64} (h : p.toNat + 40 ≤ B ∧ B < 2 ^ 63) : Below B (readClock p) 0 := by
  obtain ⟨h, b⟩ := h
  belows [readClock] with []
theorem market_addresses_below {a r d f l : UInt64} (h : f.toNat + 24 ≤ B ∧ B < 2 ^ 63) : Below B (checkMarketAddresses a r d f l) 480 := by
  obtain ⟨h, b⟩ := h
  belows [checkMarketAddresses] with [canonical_below, numbered_bump_below]
theorem escrow_addresses_below {a r d : UInt64} (b : B < 2 ^ 63) : Below B (checkEscrowAddresses a r d) 600 := by
  belows [checkEscrowAddresses] with [canonical_below]
theorem addresses_below {a r d f l : UInt64} (h : f.toNat + 24 ≤ B ∧ B < 2 ^ 63) : Below B (checkAddresses a r d f l) 1440 := by
  obtain ⟨h, b⟩ := h
  belows [checkAddresses] with [canonical_below, pool_bump_below, matcher_bump_below, market_addresses_below, escrow_addresses_below]
theorem dex_below {a r d : UInt64} (b : B < 2 ^ 63) : Below B (checkDex a r d) 48 := by
  belows [checkDex] with []

/-! ### The graduation -/

theorem acc_read {arr i v : UInt64} {s t : SvmState} (h : Verifier.acc arr i s = .ok v t) : v = s.readU64 (arr + 8 * i) ∧ t = s :=
  load64_ok.mp h

/-- `t` comes after `s`: the memory from the first stack pointer on is unchanged, and at most `n` bytes of stack are taken. -/
structure Went (n : Nat) (s t : SvmState) : Prop where
  low : t.stackSp.toNat ≤ s.stackSp.toNat
  room : s.stackSp.toNat ≤ t.stackSp.toNat + n
  mem : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x

section
variable {n k : Nat} {s t u : SvmState} {f : SolanaM α} {a : α}

theorem Went.next (w : Went n s t) (i : Below s.stackSp.toNat f k) (h : f t = .ok a u) (room : n + k ≤ s.stackSp.toNat) :
    Went (n + k) s u := by
  have r := w.room; have l := w.low
  obtain ⟨p, q, m⟩ := i.run t a u (by omega) l h
  exact ⟨by omega, by omega, fun x hx => (m x hx).trans (w.mem x hx)⟩
theorem Went.alloc {m p : UInt64} (w : Went n s t) (h : stackAlloc m t = .ok p u) (whole : (m + 7) &&& 0xFFFFFFFFFFFFFFF8 = m)
    (room : n + m.toNat ≤ s.stackSp.toNat) : p.toNat + m.toNat ≤ s.stackSp.toNat ∧ Went (n + m.toNat) s u := by
  have r := w.room; have l := w.low
  obtain ⟨at_, -, us⟩ := alloc_ok h whole (by omega)
  have := us.low; have := us.room
  exact ⟨by omega, by omega, by omega, fun x hx => (us.mem x (by omega)).trans (w.mem x hx)⟩
theorem Went.r64 (w : Went n s t) {p : UInt64} (h : s.stackSp.toNat ≤ p.toNat) (l : p.toNat + 8 ≤ 2 ^ 64) :
    t.readU64 p = s.readU64 p := read64_same l fun x hx _ => w.mem x (Nat.le_trans h hx)
theorem Went.key (w : Went n s t) {p : UInt64} (h : s.stackSp.toNat ≤ p.toNat) (l : p.toNat + 32 ≤ 2 ^ 64) :
    readPubkey t p = readPubkey s p := key_same l fun x hx _ => w.mem x (Nat.le_trans h hx)
end

/-- The checks of the graduation that say something of the pool's shares, each in the state in which it ran. `r` is the release's
    data: the account that the release names as the Wrapper must own the pool. -/
structure Checked (arr data program : UInt64) (s a b c d : SvmState) : Prop where
  before : Went 3000 s a ∧ Went 3000 s b ∧ Went 3000 s c ∧ Went 3000 s d
  release : ∃ r, releaseRecord (a.readU64 (arr + 8 * 0)) program a = .ok r a
  record : poolRecord (a.readU64 (arr + 8 * 2)) (a.readU64 (arr + 8 * 0) + 88 + Rel.wrapper) a = .ok (a.readU64 (arr + 8 * 2) + 88) a
  keys : checkPoolKeys arr (a.readU64 (arr + 8 * 2) + 88) data b = .ok () b
  zeros : checkPoolZeros (a.readU64 (arr + 8 * 2) + 88) c = .ok () c
  escrow : checkEscrow (d.readU64 (arr + 8 * 12)) (a.readU64 (arr + 8 * 0) + 88 + Rel.quoteMint) (d.readU64 (arr + 8 * 2) + 8)
    releaseEscrowErrors d = .ok () d

/-- **An accepted `assertGraduation` ran these checks**, and nothing that it wrote before one of them lies at or above the stack
    pointer that it was given. Where the accounts, the list and the data lie is not said here; the loader puts them above it. -/
theorem graduation_checks {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : assertGraduation arr data program s = .ok u t)
    (deep : 3000 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < 2 ^ 63) : ∃ a b c d, Checked arr data program s a b c d := by
  unfold assertGraduation at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok.mp h; rw [reads h1] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok.mp h; rw [reads h2] at h
  have w0 : Went 0 s s := ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl⟩
  obtain ⟨clock, s3, h3, h⟩ := bind_ok.mp h
  obtain ⟨p3, w3⟩ := w0.alloc h3 (by decide) (by simp; omega)
  obtain ⟨found, s4, h4, h⟩ := bind_ok.mp h
  obtain ⟨p4, w4⟩ := w3.alloc h4 (by decide) (by simp; omega)
  obtain ⟨values, s5, h5, h⟩ := bind_ok.mp h
  obtain ⟨p5, w5⟩ := w4.alloc h5 (by decide) (by simp; omega)
  obtain ⟨q, a, h6, h⟩ := bind_ok.mp h
  obtain ⟨p6, w6⟩ := w5.alloc h6 (by decide) (by simp [Qty.block]; omega)
  simp only [Qty.block, UInt64.reduceToNat] at p3 p4 p5 p6 w3 w4 w5 w6
  obtain ⟨r0, a7, h7, h⟩ := bind_ok.mp h; obtain ⟨e7, x7'⟩ := acc_read h7; rw [x7'] at h
  obtain ⟨r, a8, h8, h⟩ := bind_ok.mp h
  obtain ⟨x8, e8, -⟩ := EmptiedProofs.release_read h8
  rw [x8] at h h8
  obtain ⟨_, a9, h9, h⟩ := bind_ok.mp h; rw [reads h9] at h
  obtain ⟨_, a10, h10, h⟩ := bind_ok.mp h; rw [reads h10] at h
  obtain ⟨p0, a11, h11, h⟩ := bind_ok.mp h; obtain ⟨e11, x11⟩ := acc_read h11; rw [x11] at h
  obtain ⟨l, a12, h12, h⟩ := bind_ok.mp h
  have e12 := (LpStart.record_ok h12).1
  rw [reads h12] at h h12
  obtain ⟨_, b1, h13, h⟩ := bind_ok.mp h
  have w13 := w6.next (addresses_below ⟨p4, top⟩) h13 (by omega)
  obtain ⟨_, b2, h14, h⟩ := bind_ok.mp h; rw [reads h14] at h
  obtain ⟨_, b3, h15, h⟩ := bind_ok.mp h; rw [reads h15] at h
  obtain ⟨_, b4, h16, h⟩ := bind_ok.mp h; rw [reads h16] at h
  obtain ⟨_, b5, h17, h⟩ := bind_ok.mp h; rw [reads h17] at h
  obtain ⟨_, b6, h18, h⟩ := bind_ok.mp h; rw [reads h18] at h
  obtain ⟨_, b7, h19, h⟩ := bind_ok.mp h; rw [reads h19] at h
  obtain ⟨_, b8, h20, h⟩ := bind_ok.mp h
  have w20 := w13.next (read_clock_below ⟨p3, top⟩) h20 (by omega)
  obtain ⟨_, b9, h21, h⟩ := bind_ok.mp h; rw [reads h21] at h
  obtain ⟨_, b10, h22, h⟩ := bind_ok.mp h
  have w22 := w20.next (below64 ⟨by rw [UInt64.add_zero]; omega, top⟩) h22 (by omega)
  obtain ⟨_, b11, h23, h⟩ := bind_ok.mp h
  have w23 := w22.next (evidence_below ⟨by rw [plus (by simp; omega)]; simp; omega, top⟩) h23 (by omega)
  obtain ⟨_, b12, h24, h⟩ := bind_ok.mp h; rw [reads h24] at h
  obtain ⟨_, b13, h25, h⟩ := bind_ok.mp h; rw [reads h25] at h
  obtain ⟨_, b14, h26, h⟩ := bind_ok.mp h; rw [reads h26] at h
  obtain ⟨_, b15, h27, h⟩ := bind_ok.mp h
  have w27 := w23.next (quantities_below ⟨p6, top⟩) h27 (by omega)
  obtain ⟨_, b16, h28, h⟩ := bind_ok.mp h; rw [reads h28] at h
  obtain ⟨_, b17, h29, h⟩ := bind_ok.mp h; rw [reads h29] at h
  obtain ⟨_, b18, h30, h⟩ := bind_ok.mp h
  have w30 := w27.next (dex_below top) h30 (by omega)
  obtain ⟨_, b19, h31, h⟩ := bind_ok.mp h
  unfold checkPool at h31
  obtain ⟨_, c1, k1, h31⟩ := bind_ok.mp h31; rw [reads k1] at h31 k1
  obtain ⟨_, c2, k2, h31⟩ := bind_ok.mp h31; rw [reads k2] at h31
  rw [reads h31] at h h31
  obtain ⟨_, b20, h32, h⟩ := bind_ok.mp h
  unfold checkEscrows Verifier.keyAt at h32
  obtain ⟨_, d1, m1, h32⟩ := bind_ok.mp h32
  obtain ⟨_, d2, m2, m1⟩ := bind_ok.mp m1
  obtain ⟨e2, x2⟩ := acc_read m2; rw [x2] at m1
  obtain ⟨f2, y2⟩ := pure_ok.mp m1; rw [y2] at h32
  obtain ⟨_, d3, m3, h32⟩ := bind_ok.mp h32; rw [reads m3] at h32
  obtain ⟨_, d4, m4, h32⟩ := bind_ok.mp h32; rw [reads m4] at h32
  obtain ⟨_, d5, m5, h32⟩ := bind_ok.mp h32; rw [reads m5] at h32
  obtain ⟨_, d6, m6, h32⟩ := bind_ok.mp h32; rw [reads m6] at h32
  obtain ⟨_, d7, m7, h32⟩ := bind_ok.mp h32; obtain ⟨e7', x7⟩ := acc_read m7; rw [x7] at h32
  obtain ⟨_, d8, m8, h32⟩ := bind_ok.mp h32; rw [reads m8] at m8
  have more {n : Nat} {x : SvmState} (w : Went n s x) (l : n ≤ 3000) : Went 3000 s x := ⟨w.low, by have := w.room; omega, w.mem⟩
  subst e7 e8 e11 e12 e2 f2 e7'
  exact ⟨_, _, _, _, ⟨more w6 (by omega), more w30 (by omega), more w30 (by omega), more w30 (by omega)⟩, ⟨_, h8⟩, h12, k1, h31, m8⟩

end PerpUpG0004.VerifierReads
