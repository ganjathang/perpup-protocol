/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Can an old price be used against me, and can one person set it: what the FEED program itself does,
  on its own handlers.

  `aggregate_accepts`: a successful `Aggregate` read records of the program within the age limit, with
  as many signers as the build demands, and the reference afterwards holds either what it held before
  or exactly this round. `publish_shows`: a successful `Publish` shows the time and digest of that
  reference. A signer here is the signer bit a record carries; that only `Observe` writes it, from a
  signed message, is a matter of the other two lemmas of TH-33.
-/
import FeedRound

namespace PerpUpG0003.FeedHandlers

open LeanSVM LeanSVM.Verify PerpUpG0003.Feed PerpUpG0003.Steps

/-! ### The reference -/

/-- The words of the reference at `d` that a round sets: price, confidence, time, observed slot, signed
    slot and digest. -/
def refWords (s : SvmState) (d : UInt64) : List UInt64 :=
  [s.readU64 (d + 48), s.readU64 (d + 56), s.readU64 (d + 64), s.readU64 (d + 80), s.readU64 (d + 88),
    s.readU64 (d + 112), s.readU64 (d + 120), s.readU64 (d + 128)]

/-- The same words of the round block. -/
def roundWords (s : SvmState) (rnd : UInt64) : List UInt64 :=
  [s.readU64 (rnd + 0), s.readU64 (rnd + 8), s.readU64 (rnd + 40), s.readU64 (rnd + 48), s.readU64 (rnd + 56),
    s.readU64 (rnd + 80), s.readU64 (rnd + 88), s.readU64 (rnd + 96)]

theorem kept_words {s t : SvmState} {d : UInt64}
    (h : ∀ i : UInt64, 48 ≤ i.toNat → i.toNat + 8 ≤ 136 → t.readU64 (d + i) = s.readU64 (d + i)) : refWords t d = refWords s d := by
  simp only [refWords]
  rw [h 48 (by decide) (by decide), h 56 (by decide) (by decide), h 64 (by decide) (by decide), h 80 (by decide) (by decide),
    h 88 (by decide) (by decide), h 112 (by decide) (by decide), h 120 (by decide) (by decide), h 128 (by decide) (by decide)]

theorem storeReference_ok {d rnd sel : UInt64} {u : Unit} {s t : SvmState} (h : storeReference d rnd sel s = .ok u t)
    (blk : Block s rnd) (q : Past rnd d) : Wrote d.toNat 224 s t ∧ Still s t ∧ refWords t d = roundWords s rnd := by
  have rt := blk.2
  have q1 := q.1
  have q2 := q.2
  have at_d (j : UInt64) (l : j.toNat ≤ 4096) : (d + j).toNat = d.toNat + j.toNat := q.at_ l
  have at_r (j : UInt64) (l : j.toNat ≤ 4096) : (rnd + j).toNat = rnd.toNat + j.toNat := blk.at_ l
  have w : d.toNat + 224 < 2 ^ 64 := by omega
  have b8 {x y : SvmState} (a : Wrote d.toNat 224 x y ∧ Still x y) (o : UInt64) (v : UInt8) (l : o.toNat + 1 ≤ 224) :
      Wrote d.toNat 224 x (y.writeU8 (d + o) v) ∧ Still x (y.writeU8 (d + o) v) := ⟨more8 a.1 l w, a.2⟩
  have b64 {x y : SvmState} (a : Wrote d.toNat 224 x y ∧ Still x y) (o v : UInt64) (l : o.toNat + 8 ≤ 224) :
      Wrote d.toNat 224 x (y.writeU64 (d + o) v) ∧ Still x (y.writeU64 (d + o) v) := ⟨more64 a.1 l w, a.2⟩
  have old {y : SvmState} (a : Wrote d.toNat 224 s y) (i : UInt64) (l : i.toNat + 8 ≤ 144) :
      y.readU64 (rnd + i) = s.readU64 (rnd + i) := by
    have e := at_r i (by omega)
    exact a.r64 (by omega) (by omega)
  unfold storeReference at h
  have a0 : Wrote d.toNat 224 s s ∧ Still s s := ⟨Wrote.none _ _ _, ⟨rfl, rfl⟩⟩
  wr h; ld h; wr h
  have a2 := b8 (b8 a0 Ref.hasHistory 1 (by decide)) Ref.refUnit ((s.writeU8 (d + Ref.hasHistory) 1).readU64 (rnd + Rnd.unit)).toUInt8
    (by decide)
  -- the selection
  have sel_ : ∃ x : SvmState, (Wrote d.toNat 224 s x ∧ Still s x) ∧
      ((do storeU8 d Ref.flags (← loadU64 rnd Rnd.flags).toUInt8
           storeU64 d Ref.refPrice (← loadU64 rnd Rnd.price)
           storeU64 d Ref.refConf (← loadU64 rnd Rnd.conf)
           storeU64 d Ref.refTime (← loadU64 rnd Rnd.time)
           storeU64 d Ref.refPostedSlot (← loadU64 rnd Rnd.clock)
           storeU64 d Ref.refObsSlot (← loadU64 rnd Rnd.obsSlot)
           storeU64 d Ref.refSignedSlot (← loadU64 rnd Rnd.signedSlot)
           storeU64 d Ref.depthA (← loadU64 rnd Rnd.depthA)
           storeU64 d Ref.depthB (← loadU64 rnd Rnd.depthB)
           digestCopy (d + Ref.refDigest) (rnd + Rnd.digest)
           storeU16 d Ref.venueA (← loadU16 rnd Rnd.venues)
           storeU16 d Ref.venueB (← loadU16 rnd (Rnd.venues + 2)) : SolanaM Unit)) x = .ok u t := by
    split at h
    · wr h; wr h
      exact ⟨_, b8 (b8 (b8 a0 Ref.hasHistory 1 (by decide)) Ref.refUnit _ (by decide) |> fun a => b8 a Ref.selValid 0 (by decide))
        Ref.selUnit 0 (by decide), h⟩
    · wr h; wr h
      exact ⟨_, b8 (b8 (b8 a0 Ref.hasHistory 1 (by decide)) Ref.refUnit _ (by decide) |> fun a => b8 a Ref.selValid 1 (by decide))
        Ref.selUnit _ (by decide), h⟩
  clear h
  obtain ⟨x, a, h⟩ := sel_
  ld h
  have a := b8 a Ref.flags (x.readU64 (rnd + Rnd.flags)).toUInt8 (by decide)
  wr h; ld h
  rw [old a.1 Rnd.price (by decide)] at h
  have p48 := b64 a Ref.refPrice (s.readU64 (rnd + Rnd.price)) (by decide)
  wr h; ld h
  rw [old p48.1 Rnd.conf (by decide)] at h
  have p56 := b64 p48 Ref.refConf (s.readU64 (rnd + Rnd.conf)) (by decide)
  wr h; ld h
  rw [old p56.1 Rnd.time (by decide)] at h
  have p64 := b64 p56 Ref.refTime (s.readU64 (rnd + Rnd.time)) (by decide)
  wr h; ld h
  generalize posted : SvmState.readU64 _ (rnd + Rnd.clock) = ps at h
  have p72 := b64 p64 Ref.refPostedSlot ps (by decide)
  wr h; ld h
  rw [old p72.1 Rnd.obsSlot (by decide)] at h
  have p80 := b64 p72 Ref.refObsSlot (s.readU64 (rnd + Rnd.obsSlot)) (by decide)
  wr h; ld h
  rw [old p80.1 Rnd.signedSlot (by decide)] at h
  have p88 := b64 p80 Ref.refSignedSlot (s.readU64 (rnd + Rnd.signedSlot)) (by decide)
  wr h; ld h
  generalize first : SvmState.readU64 _ (rnd + Rnd.depthA) = da at h
  have p96 := b64 p88 Ref.depthA da (by decide)
  wr h; ld h
  generalize second : SvmState.readU64 _ (rnd + Rnd.depthB) = db at h
  have p104 := b64 p96 Ref.depthB db (by decide)
  wr h
  generalize before : SvmState.writeU64 _ (d + Ref.depthB) db = y at h p104
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, z, dc, h⟩ := next
  have n112 : (d + Ref.refDigest).toNat = d.toNat + 112 := at_d _ (by decide)
  have n80 : (rnd + Rnd.digest).toNat = rnd.toNat + 80 := at_r _ (by decide)
  obtain ⟨wd, std, dig⟩ := digestCopy_ok dc (by omega) (by omega) (by omega)
  ld h; wr h; ld h
  obtain rfl := store16_ok.mp h
  have nA : (d + Ref.venueA).toNat = d.toNat + 184 := at_d _ (by decide)
  have nB : (d + Ref.venueB).toNat = d.toNat + 186 := at_d _ (by decide)
  have two (c : UInt64) (v : UInt16) (m : SvmState) (hc : c = Ref.venueA ∨ c = Ref.venueB) : Wrote (d.toNat + 184) 4 m (m.writeU16 (d + c) v) := by
    have nc : (d + c).toNat = d.toNat + 184 ∨ (d + c).toNat = d.toNat + 186 := by
      rcases hc with rfl | rfl
      · exact .inl nA
      · exact .inr nB
    have one : Wrote (d + c).toNat 2 m (m.writeU16 (d + c) v) := by
      have := more16 (p := d + c) (o := 0) (v := v) (n := 2) (Wrote.none _ _ m) (by decide) (by omega)
      rwa [UInt64.add_zero] at this
    exact one.wide (by omega) (by omega)
  have venues := (two Ref.venueA (z.readU16 (rnd + Rnd.venues)) z (.inl rfl)).also
    (two Ref.venueB ((z.writeU16 (d + Ref.venueA) (z.readU16 (rnd + Rnd.venues))).readU16 (rnd + (Rnd.venues + 2))) _ (.inr rfl))
  have all : Wrote d.toNat 224 s _ := (p104.1.also (wd.wide (by omega) (by omega))).also (venues.wide (by omega) (by omega))
  have out (i : UInt64) (hi : i.toNat + 8 ≤ 112) := (venues.r64 (p := d + i) (by have := at_d i (by omega); omega)
    (by have := at_d i (by omega); omega)).trans (wd.r64 (p := d + i) (by have := at_d i (by omega); omega)
    (by have := at_d i (by omega); omega))
  refine ⟨all, ⟨(std.1.trans p104.2.1), (std.2.trans p104.2.2)⟩, ?_⟩
  have dg (i : UInt64) (hi : i.toNat + 8 ≤ 136) (lo : 112 ≤ i.toNat) := venues.r64 (p := d + i)
    (by have := at_d i (by omega); omega) (by have := at_d i (by omega); omega)
  have yrnd (i : UInt64) (l : i.toNat + 8 ≤ 144) : y.readU64 (rnd + i) = s.readU64 (rnd + i) := old p104.1 i l
  have e8 : d + Ref.refDigest + 8 = d + 120 := by rw [UInt64.add_assoc]; rfl
  have e16 : d + Ref.refDigest + 16 = d + 128 := by rw [UInt64.add_assoc]; rfl
  have r8 : rnd + Rnd.digest + 8 = rnd + 88 := by rw [UInt64.add_assoc]; rfl
  have r16 : rnd + Rnd.digest + 16 = rnd + 96 := by rw [UInt64.add_assoc]; rfl
  simp only [digestAt, Prod.mk.injEq, e8, e16, r8, r16] at dig
  obtain ⟨g0, g1, g2⟩ := dig
  simp only [refWords, roundWords, List.cons.injEq, and_true]
  have skip (m : SvmState) (v i j : UInt64)
      (h : i.toNat + 8 ≤ 4096 ∧ j.toNat + 8 ≤ 4096 ∧ (j.toNat + 8 ≤ i.toNat ∨ i.toNat + 8 ≤ j.toNat)) :
      (m.writeU64 (d + i) v).readU64 (d + j) = m.readU64 (d + j) := other (by omega) h.1 h.2.1 h.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, (dg 112 (by decide) (by decide)).trans (g0.trans (yrnd 80 (by decide))),
    (dg 120 (by decide) (by decide)).trans (g1.trans (yrnd 88 (by decide))),
    (dg 128 (by decide) (by decide)).trans (g2.trans (yrnd 96 (by decide)))⟩ <;>
  · rw [out _ (by decide), ← before]
    simp (disch := decide) only [Ref.refPrice, Ref.refConf, Ref.refTime, Ref.refPostedSlot, Ref.refObsSlot,
      Ref.refSignedSlot, Ref.depthA, Ref.depthB, skip, same, Rnd.price, Rnd.conf, Rnd.time, Rnd.obsSlot, Rnd.signedSlot]

/-! ### The writes that leave the words of the reference alone -/

/-- `t` came from `s` by writing to the reference account at `d` only, outside the words of the last
    accepted round. -/
def Spares (d : UInt64) (s t : SvmState) : Prop := Wrote d.toNat 224 s t ∧ Still s t ∧ refWords t d = refWords s d

theorem Spares.refl (d : UInt64) (s : SvmState) : Spares d s s := ⟨Wrote.none _ _ _, ⟨rfl, rfl⟩, rfl⟩

theorem Spares.trans {d : UInt64} {s t u : SvmState} (a : Spares d s t) (b : Spares d t u) : Spares d s u :=
  ⟨a.1.also b.1, ⟨b.2.1.1.trans a.2.1.1, b.2.1.2.trans a.2.1.2⟩, b.2.2.trans a.2.2⟩

theorem kept_ref {s t : SvmState} {d a n : UInt64} (w : Wrote (d + a).toNat n.toNat s t) (top : d.toNat + 4096 < 2 ^ 64)
    (at_ : (d + a).toNat = d.toNat + a.toNat) (out : a.toNat + n.toNat ≤ 48 ∨ 136 ≤ a.toNat) : refWords t d = refWords s d := by
  have read (i : UInt64) (l : i.toNat + 8 ≤ 136) (lo : 48 ≤ i.toNat) : t.readU64 (d + i) = s.readU64 (d + i) := by
    have e : (d + i).toNat = d.toNat + i.toNat := plus (by omega)
    exact w.r64 (by omega) (by omega)
  simp only [refWords]
  rw [read 48 (by decide) (by decide), read 56 (by decide) (by decide), read 64 (by decide) (by decide),
    read 80 (by decide) (by decide), read 88 (by decide) (by decide), read 112 (by decide) (by decide),
    read 120 (by decide) (by decide), read 128 (by decide) (by decide)]

theorem spare8 {d o : UInt64} {v : UInt8} (s : SvmState) (top : d.toNat + 4096 < 2 ^ 64) (in_ : o.toNat + 1 ≤ 224)
    (out : o.toNat + 1 ≤ 48 ∨ 136 ≤ o.toNat) : Spares d s (s.writeU8 (d + o) v) := by
  have e : (d + o).toNat = d.toNat + o.toNat := plus (by omega)
  have w : Wrote (d + o).toNat (1 : UInt64).toNat s (s.writeU8 (d + o) v) := wrote8 s
  exact ⟨in8 in_ (by omega), ⟨rfl, rfl⟩, kept_ref w top e out⟩

theorem spare64 {d o v : UInt64} (s : SvmState) (top : d.toNat + 4096 < 2 ^ 64) (in_ : o.toNat + 8 ≤ 224)
    (out : o.toNat + 8 ≤ 48 ∨ 136 ≤ o.toNat) : Spares d s (s.writeU64 (d + o) v) := by
  have e : (d + o).toNat = d.toNat + o.toNat := plus (by omega)
  have w : Wrote (d + o).toNat (8 : UInt64).toNat s (s.writeU64 (d + o) v) := wrote64 s (by omega)
  exact ⟨in64 in_ (by omega), ⟨rfl, rfl⟩, kept_ref w top e out⟩

theorem clearArming_ok {d : UInt64} {u : Unit} {s t : SvmState} (h : clearArming d s = .ok u t)
    (top : d.toNat + 4096 < 2 ^ 64) : Spares d s t := by
  unfold clearArming at h
  wr h; wr h; wr h; wr h; wr h; wr h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, x, one, h⟩ := next
  have e8 : d + (Ref.candDigest + 8) = d + 168 := rfl
  have e16 : d + (Ref.candDigest + 16) = d + 176 := rfl
  obtain rfl := store64_ok.mp one
  wr h; wr h; wr h
  obtain rfl := store64_ok.mp h
  have b (o : UInt64) (v : UInt8) (x : SvmState) (a : o.toNat + 1 ≤ 224 ∧ (o.toNat + 1 ≤ 48 ∨ 136 ≤ o.toNat)) :
      Spares d x (x.writeU8 (d + o) v) := spare8 x top a.1 a.2
  have w (o v : UInt64) (x : SvmState) (a : o.toNat + 8 ≤ 224 ∧ (o.toNat + 8 ≤ 48 ∨ 136 ≤ o.toNat)) :
      Spares d x (x.writeU64 (d + o) v) := spare64 x top a.1 a.2
  refine (Spares.trans ?_ (w _ _ _ (by decide)))
  refine (Spares.trans ?_ (w _ _ _ (by decide)))
  refine (Spares.trans ?_ (w _ _ _ (by decide)))
  refine (Spares.trans ?_ (w _ _ _ (by decide)))
  refine (Spares.trans ?_ (w _ _ _ (by decide)))
  refine (Spares.trans ?_ (w _ _ _ (by decide)))
  refine (Spares.trans ?_ (w _ _ _ (by decide)))
  refine (Spares.trans ?_ (w _ _ _ (by decide)))
  refine (Spares.trans ?_ (w _ _ _ (by decide)))
  refine (Spares.trans ?_ (b _ _ _ (by decide)))
  exact b _ _ _ (by decide)

theorem storeCandidate_ok {d rnd : UInt64} {u : Unit} {s t : SvmState} (h : storeCandidate d rnd s = .ok u t)
    (blk : Block s rnd) (q : Past rnd d) : Spares d s t := by
  have top : d.toNat + 4096 < 2 ^ 64 := by have := q.2; omega
  have b (o : UInt64) (v : UInt8) (x : SvmState) (a : o.toNat + 1 ≤ 224 ∧ (o.toNat + 1 ≤ 48 ∨ 136 ≤ o.toNat)) :
      Spares d x (x.writeU8 (d + o) v) := spare8 x top a.1 a.2
  have w (o v : UInt64) (x : SvmState) (a : o.toNat + 8 ≤ 224 ∧ (o.toNat + 8 ≤ 48 ∨ 136 ≤ o.toNat)) :
      Spares d x (x.writeU64 (d + o) v) := spare64 x top a.1 a.2
  unfold storeCandidate at h
  ld h; wr h; ld h; wr h; ld h; wr h; ld h; wr h; ld h; wr h
  generalize c1 : SvmState.writeU8 s (d + Ref.candUnit) _ = x1 at h
  have s1 : Spares d s x1 := c1 ▸ b _ _ _ (by decide)
  generalize c2 : SvmState.writeU64 x1 (d + Ref.candPrice) _ = x2 at h
  have s2 : Spares d s x2 := c2 ▸ s1.trans (w _ _ _ (by decide))
  generalize c3 : SvmState.writeU64 x2 (d + Ref.candTime) _ = x3 at h
  have s3 : Spares d s x3 := c3 ▸ s2.trans (w _ _ _ (by decide))
  generalize c4 : SvmState.writeU64 x3 (d + Ref.candSignedSlot) _ = x4 at h
  have s4 : Spares d s x4 := c4 ▸ s3.trans (w _ _ _ (by decide))
  generalize c5 : SvmState.writeU64 x4 (d + Ref.candPostedSlot) _ = x5 at h
  have s5 : Spares d s x5 := c5 ▸ s4.trans (w _ _ _ (by decide))
  have n160 : (d + Ref.candDigest).toNat = d.toNat + 160 := q.at_ (by decide)
  have n80 : (rnd + Rnd.digest).toNat = rnd.toNat + 80 := blk.at_ (by decide)
  have q1 := q.1
  have q2 := q.2
  obtain ⟨wd, std, -⟩ := digestCopy_ok h (by omega) (by omega) (by omega)
  refine s5.trans ⟨?_, std, ?_⟩
  · exact wd.wide (by omega) (by omega)
  · exact kept_ref (a := Ref.candDigest) (n := 24) wd top (q.at_ (by decide)) (by decide)

/-! ### The steps of the table that only read -/

theorem digestSame {a b : UInt64} {r : Bool} {s t : SvmState} (h : digestEq a b s = .ok r t) : t = s := by
  unfold digestEq at h
  ld h; ld h; ld h; ld h; ld h; ld h
  exact (pure_ok.mp h).2

theorem liveArming_ok {d rnd base : UInt64} {r : Bool} {s t : SvmState} (h : liveArming d rnd base s = .ok r t) : t = s := by
  unfold liveArming at h
  ld h; ld h; ld h; ld h; ld h
  exact (pure_ok.mp h).2

theorem judge_ok {d rnd base r : UInt64} {live : Bool} {s t : SvmState} (h : judge d rnd base live s = .ok r t) : t = s := by
  unfold judge at h
  ld h; ld h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, x, one, h⟩ := next
  have := digestSame one
  subst x
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, x, two, h⟩ := next
  have := digestSame two
  subst x
  ld h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, x, ins, h⟩ := next
  unfold insideAllowance at ins
  ld ins; ld ins; ld ins; ld ins; ld ins; ld ins
  have := (pure_ok.mp ins).2
  subst x
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, x, con, h⟩ := next
  unfold confirmsCandidate at con
  ld con; ld con; ld con; ld con; ld con; ld con; ld con; ld con; ld con
  have := (pure_ok.mp con).2
  subst x
  exact (pure_ok.mp h).2

/-! ### The table of 8.4 writes the words of the reference from the round, or not at all -/

theorem takeBase_wrote {q base kind : UInt64} {u : Unit} {s t : SvmState} (h : takeBase q base kind s = .ok u t)
    (w : base.toNat + 64 < 2 ^ 64) : Wrote base.toNat 64 s t ∧ Still s t := by
  unfold takeBase at h
  have o40 : (base + Base.digest).toNat = base.toNat + 40 :=
    plus (by have : (Base.digest).toNat = 40 := rfl; omega)
  have b64 {x y : SvmState} (a : Wrote base.toNat 64 x y ∧ Still x y) (o v : UInt64) (l : o.toNat + 8 ≤ 64) :
      Wrote base.toNat 64 x (y.writeU64 (base + o) v) ∧ Still x (y.writeU64 (base + o) v) := ⟨more64 a.1 l w, a.2⟩
  have a0 : Wrote base.toNat 64 s s ∧ Still s s := ⟨Wrote.none _ _ _, ⟨rfl, rfl⟩⟩
  wr h; ld h; wr h; ld h; wr h; ld h; wr h
  generalize c1 : SvmState.writeU64 s (base + Base.kind) kind = x1 at h
  have s1 : Wrote base.toNat 64 s x1 ∧ Still s x1 := c1 ▸ b64 a0 _ _ (by decide)
  generalize c2 : SvmState.writeU64 x1 (base + Base.price) _ = x2 at h
  have s2 : Wrote base.toNat 64 s x2 ∧ Still s x2 := c2 ▸ b64 s1 _ _ (by decide)
  generalize c3 : SvmState.writeU64 x2 (base + Base.unit) _ = x3 at h
  have s3 : Wrote base.toNat 64 s x3 ∧ Still s x3 := c3 ▸ b64 s2 _ _ (by decide)
  generalize c4 : SvmState.writeU64 x3 (base + Base.time) _ = x4 at h
  have s4 : Wrote base.toNat 64 s x4 ∧ Still s x4 := c4 ▸ b64 s3 _ _ (by decide)
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, x5, dc, h⟩ := next
  obtain ⟨wd, std⟩ := digestCopy_wrote dc (by omega)
  have s5 : Wrote base.toNat 64 s x5 ∧ Still s x5 :=
    ⟨s4.1.also (wd.wide (by omega) (by omega)), ⟨std.1.trans s4.2.1, std.2.trans s4.2.2⟩⟩
  ld h
  split at h
  · ld h
    obtain rfl := store64_ok.mp h
    exact b64 s5 _ _ (by decide)
  · obtain rfl := store64_ok.mp h
    exact b64 s5 _ _ (by decide)

theorem applyTable_ok {d rnd base : UInt64} {u : Unit} {s t : SvmState} (h : applyTable d rnd base s = .ok u t)
    (blk : Block s rnd) (q : Past rnd d) :
    Wrote d.toNat 224 s t ∧ Still s t ∧ (refWords t d = refWords s d ∨ refWords t d = roundWords s rnd) := by
  have top : d.toNat + 4096 < 2 ^ 64 := by have := q.2; omega
  have spared {t : SvmState} (a : Spares d s t) :
      Wrote d.toNat 224 s t ∧ Still s t ∧ (refWords t d = refWords s d ∨ refWords t d = roundWords s rnd) :=
    ⟨a.1, a.2.1, .inl a.2.2⟩
  have stored {sel : UInt64} {x y : SvmState} (st : storeReference d rnd sel s = .ok () x) (a : Spares d x y) :
      Wrote d.toNat 224 s y ∧ Still s y ∧ (refWords y d = refWords s d ∨ refWords y d = roundWords s rnd) := by
    obtain ⟨w, still, eq⟩ := storeReference_ok st blk q
    exact ⟨w.also a.1, ⟨a.2.1.1.trans still.1, a.2.1.2.trans still.2⟩, .inr (a.2.2.trans eq)⟩
  unfold applyTable at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨live, x, la, h⟩ := next
  have := liveArming_ok la
  subst x
  have next := bind_ok.mp h
  clear h
  obtain ⟨row, x, jd, h⟩ := next
  have := judge_ok jd
  subst x
  split at h
  · ld h
    split at h
    · ld h
      have next := bind_ok.mp h
      clear h
      obtain ⟨_, x, st, h⟩ := next
      split at h
      · obtain ⟨-, rfl⟩ := pure_ok.mp h
        exact stored st (.refl _ _)
      · exact stored st (clearArming_ok h top)
    · obtain ⟨-, rfl⟩ := pure_ok.mp h
      exact spared (.refl _ _)
  split at h
  · cases h
  split at h
  · obtain ⟨-, rfl⟩ := pure_ok.mp h
    exact spared (.refl _ _)
  split at h
  · unfold acceptRound at h
    ld h; ld h; ld h
    have next := bind_ok.mp h
    clear h
    obtain ⟨_, x, st, h⟩ := next
    exact stored st (clearArming_ok h top)
  split at h
  · have b := spare8 (d := d) (o := Ref.armed) (v := 1) s top (by decide) (by decide)
    wr h; ld h; wr h; ld h; wr h
    generalize c1 : SvmState.writeU8 s (d + Ref.armed) 1 = x1 at h b
    generalize c2 : SvmState.writeU64 x1 (d + Ref.armedAt) _ = x2 at h
    have s2 : Spares d s x2 := c2 ▸ b.trans (spare64 _ top (by decide) (by decide))
    generalize c3 : SvmState.writeU64 x2 (d + Ref.armedRefTime) _ = x3 at h
    have s3 : Spares d s x3 := c3 ▸ s2.trans (spare64 _ top (by decide) (by decide))
    have b3 : Block x3 rnd := by
      refine ⟨?_, blk.2⟩
      rw [s3.1.sp]; exact blk.1
    exact spared (s3.trans (storeCandidate_ok h b3 q))
  · exact spared (storeCandidate_ok h blk q)

/-! ### The reference in force writes its own block only -/

theorem pubkeyEq_same {a b : UInt64} {r : Bool} {s t : SvmState} (h : pubkeyEq a b s = .ok r t) : t = s :=
  ((pubkeyEq_ok_iff ..).mp h).2

theorem referenceInForce_frame {d a base : UInt64} {u : Unit} {s t : SvmState} (h : referenceInForce d a base s = .ok u t)
    (room : 376 ≤ s.stackSp.toNat) (above : s.stackSp.toNat ≤ base.toNat) (top : base.toNat + 64 < 2 ^ 64) :
    Frame base.toNat 64 376 s t := by
  have lim := s.stackSp.toNat_lt
  have at_ (o : UInt64) (l : o.toNat ≤ 64) : (base + o).toNat = base.toNat + o.toNat := plus (by omega)
  have taken {q kind : UInt64} {x y : SvmState} {k : Nat} (f : Frame base.toNat 64 k s x) (h : takeBase q base kind x = .ok () y) :
      Frame base.toNat 64 k s y := by
    obtain ⟨w, still⟩ := takeBase_wrote h top
    exact f.inside w (Nat.le_refl _) (Nat.le_refl _) still
  unfold referenceInForce at h
  wr h; wr h; ld h
  have f0 : Frame base.toNat 64 0 s ((s.writeU64 (base + Base.kind) 0).writeU64 (base + Base.selection) 0) := by
    have e0 : (base + Base.kind).toNat = base.toNat := by
      have : (Base.kind : UInt64) = 0 := rfl
      rw [this, UInt64.add_zero]
    have e32 : (base + Base.selection).toNat = base.toNat + 32 := at_ _ (by decide)
    exact Frame.put (Frame.put (Frame.refl _ _ _) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
  generalize x0 : (s.writeU64 (base + Base.kind) 0).writeU64 (base + Base.selection) 0 = x at h f0
  split at h
  · have next := bind_ok.mp h
    clear h
    obtain ⟨_, y, zk, h⟩ := next
    unfold zeroKey at zk
    have := keyIs_ok zk
    subst y
    req c h
    exact (taken f0 h).more (by omega)
  split at h
  rotate_left
  · have next := bind_ok.mp h
    clear h
    obtain ⟨_, y, zk, h⟩ := next
    unfold zeroKey at zk
    have := keyIs_ok zk
    subst y
    obtain ⟨-, ey⟩ := require_ok.mp h
    subst t
    exact f0.more (by omega)
  unfold inherit at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨p, x1, al1, h⟩ := next
  have room0 : 376 ≤ x.stackSp.toNat := by have := f0.room; omega
  obtain ⟨e1, sp1, a1⟩ := alloc_frame al1 (by decide) (by have : (seedBlock).toNat = 176 := rfl; omega)
  have e1 : p.toNat + 176 = x.stackSp.toNat := e1
  have next := bind_ok.mp h
  clear h
  obtain ⟨g, x2, al2, h⟩ := next
  have sp1' : x1.stackSp.toNat = p.toNat := by rw [sp1]
  obtain ⟨e2, _, a2⟩ := alloc_frame al2 (by decide) (by have : (32 : UInt64).toNat = 32 := rfl; omega)
  have e2 : g.toNat + 32 = x1.stackSp.toNat := e2
  have xs : x.stackSp.toNat ≤ s.stackSp.toNat := f0.low
  have xr : x.stackSp.toNat = s.stackSp.toNat := by have := f0.room; omega
  have limx := x.stackSp.toNat_lt
  have gw : g.toNat + 208 < 2 ^ 64 := by omega
  have gp : p.toNat = g.toNat + 32 := by omega
  have pw : p.toNat + 176 < 2 ^ 64 := by omega
  have fa : Frame base.toNat 64 208 s x2 := (f0.trans ((a1.trans a2).any _ _)).more (by
    have : (seedBlock).toNat = 176 := rfl
    have : (32 : UInt64).toNat = 32 := rfl
    omega)
  have below {m : Nat} {y z : SvmState} {q : Nat} (f : Frame base.toNat 64 m s y) (w : Wrote q 1 y z ∨ True) : True := trivial
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, x3, sk, h⟩ := next
  unfold storeKeyWords at sk
  wr sk; wr sk; wr sk
  obtain rfl := store64_ok.mp sk
  have g64 (o v : UInt64) (y : SvmState) (l : o.toNat + 8 ≤ 32) : Wrote g.toNat 208 y (y.writeU64 (g + o) v) :=
    in64 (by omega) gw
  have w3 := (((g64 0 PREDECESSOR_FEED_0 x2 (by decide)).also (g64 8 PREDECESSOR_FEED_1 _ (by decide))).also
    (g64 16 PREDECESSOR_FEED_2 _ (by decide))).also (g64 24 PREDECESSOR_FEED_3 _ (by decide))
  have f3 := fa.below w3 (by omega) ⟨rfl, rfl⟩
  generalize ((((x2.writeU64 (g + 0) PREDECESSOR_FEED_0).writeU64 (g + 8) PREDECESSOR_FEED_1).writeU64 (g + 16)
    PREDECESSOR_FEED_2).writeU64 (g + 24) PREDECESSOR_FEED_3) = y3 at h f3
  have p16 : (p + 16).toNat = p.toNat + 16 := plus (by have : (16 : UInt64).toNat = 16 := rfl; omega)
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, x4, st, h⟩ := next
  unfold seedTag part at st
  wr st; wr st
  obtain rfl := store64_ok.mp st
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, x5, pt, h⟩ := next
  unfold part at pt
  wr pt
  obtain rfl := store64_ok.mp pt
  have p64 (o v : UInt64) (y : SvmState) (l : o.toNat + 8 ≤ 176) : Wrote p.toNat 176 y (y.writeU64 (p + o) v) := in64 l pw
  have a16 (k : UInt64) (l : k.toNat ≤ 160) : (p + 16 + k).toNat = p.toNat + 16 + k.toNat := by
    rw [plus (by omega), p16]
  have q64 (k v : UInt64) (y : SvmState) (l : k.toNat ≤ 40) : Wrote p.toNat 176 y (y.writeU64 (p + 16 + k) v) := by
    have e := a16 k (by omega)
    exact (wrote64 (p := p + 16 + k) (v := v) y (by omega)).wide (by omega) (by omega)
  have w5 := ((((in32 (p := p) (o := 0) (v := mintRefTag) (n := 176) (s := y3) (by decide) pw).also
    (q64 (16 * 0) p _ (by decide))).also (q64 (16 * 0 + 8) 4 _ (by decide))).also
    (q64 (16 * 1) (d + Ref.mint) _ (by decide))).also (q64 (16 * 1 + 8) 32 _ (by decide))
  have f5 := f3.below w5 (by omega) ⟨rfl, rfl⟩
  generalize (((((y3.writeU32 (p + 0) mintRefTag).writeU64 (p + 16 + 16 * 0) p).writeU64 (p + 16 + (16 * 0 + 8)) 4).writeU64
    (p + 16 + 16 * 1) (d + Ref.mint)).writeU64 (p + 16 + (16 * 1 + 8)) 32) = y5 at h f5
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, x6, fs, h⟩ := next
  unfold findSeeds at fs
  have next := bind_ok.mp fs
  clear fs
  obtain ⟨rc, x7, find, fs⟩ := next
  obtain ⟨-, ey⟩ := require_ok.mp fs
  subst x6
  have f7 := f5.below (find_wrote find ⟨by decide, by decide⟩ pw) (by omega) (find_still find)
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, x8, pk, h⟩ := next
  have := pubkeyEq_same pk
  subst x8
  req c h
  have next := bind_ok.mp h
  clear h
  obtain ⟨gone, x9, ab, h⟩ := next
  unfold absent at ab
  ld ab
  have next := bind_ok.mp ab
  clear ab
  obtain ⟨_, x10, zk, ab⟩ := next
  unfold zeroKey at zk
  have := keyIs_ok zk
  subst x10
  have := (pure_ok.mp ab).2
  subst x9
  split at h
  · obtain ⟨-, ey⟩ := pure_ok.mp h
    subst t
    exact f7.more (by omega)
  have next := bind_ok.mp h
  clear h
  obtain ⟨q, x11, mr, h⟩ := next
  have low7 : x7.stackSp.toNat ≤ base.toNat := Nat.le_trans f7.low above
  have room7 : 168 ≤ x7.stackSp.toNat := by have := f7.room; omega
  obtain ⟨-, -, calm⟩ := mintRefOf_ok mr room7
  have f11 : Frame base.toNat 64 376 s x11 := (f7.trans (calm.any _ _)).more (by omega)
  ld h
  split at h
  · exact taken f11 h
  · obtain ⟨-, ey⟩ := pure_ok.mp h
    subst t
    exact f11

/-! ### As many publishers as the build demands -/

/-- What a second report of one record has to repeat. -/
structure SameReport (s : SvmState) (a c : UInt64) : Prop where
  mint : readPubkey s (a + Rec.mint) = readPubkey s (c + Rec.mint)
  pool : readPubkey s (a + Rec.pool) = readPubkey s (c + Rec.pool)
  peerPool : readPubkey s (a + Rec.peerPool) = readPubkey s (c + Rec.peerPool)
  venue : (s.readU64 (a + Rec.venue)) <<< 8 = (s.readU64 (c + Rec.venue)) <<< 8
  price : s.readU64 (a + Rec.price) = s.readU64 (c + Rec.price)
  conf : s.readU64 (a + Rec.conf) = s.readU64 (c + Rec.conf)
  depth : s.readU64 (a + Rec.depth) = s.readU64 (c + Rec.depth)
  obsSlot : s.readU64 (a + Rec.obsSlot) = s.readU64 (c + Rec.obsSlot)
  obsTime : s.readU64 (a + Rec.obsTime) = s.readU64 (c + Rec.obsTime)
  flags : s.readU8 (a + Rec.flags) = s.readU8 (c + Rec.flags)
  digest : digestAt s (a + Rec.pairDigest) = digestAt s (c + Rec.pairDigest)

theorem requireSameReport_ok {a c : UInt64} {u : Unit} {s t : SvmState} (h : requireSameReport a c s = .ok u t) :
    t = s ∧ SameReport s a c := by
  unfold requireSameReport at h
  ld h; req mint h
  ld h; req pool h
  ld h; req peer h
  ld h; ld h; req venue h
  ld h; ld h; req price h
  ld h; ld h; req conf h
  ld h; ld h; req depth h
  ld h; ld h; req slot h
  ld h; ld h; req time h
  ld h; ld h; req flags h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, x, one, h⟩ := next
  obtain ⟨dg, ex⟩ := require_ok.mp h
  subst t
  unfold digestEq at one
  ld one; ld one; ld one; ld one; ld one; ld one
  obtain ⟨value, ex⟩ := pure_ok.mp one
  subst x
  rw [value] at dg
  simp only [Bool.and_eq_true, beq_iff_eq, UInt64.add_zero] at dg
  exact ⟨rfl, of_decide_eq_true mint, of_decide_eq_true pool, of_decide_eq_true peer, beq_iff_eq.mp venue, beq_iff_eq.mp price,
    beq_iff_eq.mp conf, beq_iff_eq.mp depth, beq_iff_eq.mp slot, beq_iff_eq.mp time, beq_iff_eq.mp flags,
    by simp only [digestAt, Prod.mk.injEq]; exact ⟨dg.1.1, dg.1.2, dg.2⟩⟩

theorem joinRecord_ok {a c rnd : UInt64} {u : Unit} {s t : SvmState} (h : joinRecord a c rnd s = .ok u t)
    (blk : Block s rnd) :
    Frame (rnd.toNat + 56) 8 0 s t ∧ SameReport s a c ∧
      Fresh (s.readU64 (c + Rec.signedSlot)) (s.readU64 (rnd + Rnd.time)) (s.readU64 (rnd + Rnd.clock + 0))
        (s.readU64 (rnd + Rnd.clock + 8)) ∧
      t.readU64 (rnd + Rnd.signedSlot) = min (s.readU64 (rnd + Rnd.signedSlot)) (s.readU64 (c + Rec.signedSlot)) := by
  unfold joinRecord at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, x, sr, h⟩ := next
  obtain ⟨ex, rep⟩ := requireSameReport_ok sr
  subst x
  ld h; ld h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, x, fr, h⟩ := next
  obtain ⟨ex, fresh⟩ := requireFresh_ok fr
  subst x
  ld h
  obtain rfl := store64_ok.mp h
  have n56 : (rnd + Rnd.signedSlot).toNat = rnd.toNat + 56 := blk.at_ (by decide)
  have := blk.2
  exact ⟨Frame.put (Frame.refl _ _ _) (by omega) (by omega) (by omega), rep, fresh, same⟩

/-- The signer bit that a record at `a` carries. -/
def signerAt (s : SvmState) (a : UInt64) : UInt64 := (s.readU8 (a + Rec.signerMask)).toUInt64

theorem signerOf_ok {r v : UInt64} {s t : SvmState} (h : signerOf r s = .ok v t) : v = signerAt s r ∧ t = s := by
  unfold signerOf at h
  ld h
  exact pure_ok.mp h

/-- A second publisher's record in account `x`, of the same report as the record at `a`, signed within
    the age limit. -/
structure Second (s : SvmState) (program x a time : UInt64) : Prop where
  of_program : IsOf s program x recordSize recordMagic
  report : SameReport s a (x + 88)
  fresh : Fresh (s.readU64 (x + 88 + Rec.signedSlot)) time s.slot s.unixTimestamp

/-- An account pointer as the runtime passes it: above the free stack, far below the end of the address
    space. -/
def Account (s : SvmState) (x : UInt64) : Prop := s.stackSp.toNat ≤ x.toNat ∧ x.toNat < 2 ^ 61

theorem Account.past {s : SvmState} {x rnd : UInt64} (q : Account s x) (below : rnd.toNat + 144 ≤ s.stackSp.toNat) :
    Past rnd (x + 88) := by
  have e : (x + 88).toNat = x.toNat + 88 := plus (by have := q.2; have : (88 : UInt64).toNat = 88 := rfl; omega)
  have := q.1; have := q.2
  exact ⟨by omega, by omega⟩

/-- The signers that `Aggregate` demands, with the records of the accounts 5 and 6 when the build asks
    for two publishers. -/
def Quorum (s : SvmState) (program arr a b time : UInt64) : Prop :=
  if THRESHOLD = 2 then
    Second s program (s.readU64 (arr + 40)) a time ∧ Second s program (s.readU64 (arr + 48)) b time ∧
      twoSigners (signerAt s a) (signerAt s b) (signerAt s (s.readU64 (arr + 40) + 88)) (signerAt s (s.readU64 (arr + 48) + 88)) = true
  else oneSigner (signerAt s a) (signerAt s b) = true

theorem farKey {p n k : Nat} {s t : SvmState} (f : Frame p n k s t) {a o : UInt64} (q : Acct s a) (l : p + n ≤ a.toNat)
    (h : o.toNat ≤ 4096) : readPubkey t (a + o) = readPubkey s (a + o) := by
  have e := at_ q h
  have := q.1; have := q.2
  exact key_same (by omega) (fun z z1 _ => f.mem z (by omega) (Or.inr (by omega)))

theorem SameReport.back {p n k : Nat} {s t : SvmState} {a c : UInt64} (f : Frame p n k s t) (qa : Acct s a) (qc : Acct s c)
    (la : p + n ≤ a.toNat) (lc : p + n ≤ c.toNat) (h : SameReport t a c) : SameReport s a c := by
  have ka (o : UInt64) (l : o.toNat ≤ 4096) := farKey f qa la l
  have kc (o : UInt64) (l : o.toNat ≤ 4096) := farKey f qc lc l
  have wa (o : UInt64) (l : o.toNat ≤ 4096) := far64 f qa la l
  have wc (o : UInt64) (l : o.toNat ≤ 4096) := far64 f qc lc l
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ka _ (by decide), ← kc _ (by decide)]; exact h.mint
  · rw [← ka _ (by decide), ← kc _ (by decide)]; exact h.pool
  · rw [← ka _ (by decide), ← kc _ (by decide)]; exact h.peerPool
  · rw [← wa _ (by decide), ← wc _ (by decide)]; exact h.venue
  · rw [← wa _ (by decide), ← wc _ (by decide)]; exact h.price
  · rw [← wa _ (by decide), ← wc _ (by decide)]; exact h.conf
  · rw [← wa _ (by decide), ← wc _ (by decide)]; exact h.depth
  · rw [← wa _ (by decide), ← wc _ (by decide)]; exact h.obsSlot
  · rw [← wa _ (by decide), ← wc _ (by decide)]; exact h.obsTime
  · rw [← far8 f qa la (o := Rec.flags) (by decide), ← far8 f qc lc (o := Rec.flags) (by decide)]; exact h.flags
  · have d := h.digest
    have e8 (x : UInt64) : x + Rec.pairDigest + 8 = x + (Rec.pairDigest + 8) := UInt64.add_assoc _ _ _
    have e16 (x : UInt64) : x + Rec.pairDigest + 16 = x + (Rec.pairDigest + 16) := UInt64.add_assoc _ _ _
    simp only [digestAt, Prod.mk.injEq, e8, e16] at d ⊢
    rw [← wa _ (by decide), ← wa _ (by decide), ← wa _ (by decide), ← wc _ (by decide), ← wc _ (by decide), ← wc _ (by decide)]
    exact d

/-- The signed slot of the round after the quorum: the oldest of all signatures counted. -/
def oldest (s : SvmState) (arr signed : UInt64) : UInt64 :=
  if THRESHOLD = 2 then
    min (min signed (s.readU64 (s.readU64 (arr + 40) + 88 + Rec.signedSlot))) (s.readU64 (s.readU64 (arr + 48) + 88 + Rec.signedSlot))
  else signed

theorem IsOf.back {p n k : Nat} {s t : SvmState} {program x size magic : UInt64} (f : Frame p n k s t) (qx : Account s x)
    (qp : Account s program) (l : p + n ≤ s.stackSp.toNat) (h : IsOf t program x size magic) : IsOf s program x size magic := by
  have ax : Acct s x := ⟨qx.1, by have := qx.2; omega⟩
  have ap : Acct s program := ⟨qp.1, by have := qp.2; omega⟩
  have big := qx.2
  have e40 : (x + 40).toNat = x.toNat + 40 := at_ ax (by decide)
  have e88 : (x + 88).toNat = x.toNat + 88 := at_ ax (by decide)
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have key (y : UInt64) (hy : s.stackSp.toNat ≤ y.toNat) (top : y.toNat + 32 ≤ 2 ^ 64) : readPubkey t y = readPubkey s y :=
    key_same top (fun z z1 _ => f.mem z (by omega) (Or.inr (by omega)))
  have k1 := key (x + 40) (by have := qx.1; omega) (by omega)
  have k2 := key program qp.1 (by have := qp.2; omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [← k1, ← k2]; exact h.1
  · rw [← far64 f ax (by have := qx.1; omega) (o := 80) (by decide)]; exact h.2.1
  · rw [← far64 f ax (by have := qx.1; omega) (o := 88) (by decide)]; exact h.2.2

theorem requireQuorum_ok {arr a b program rnd : UInt64} {u : Unit} {s t : SvmState} (h : requireQuorum arr a b program rnd s = .ok u t)
    (room : 336 ≤ s.stackSp.toNat) (blk : Block s rnd) (pa : Past rnd a) (pb : Past rnd b) (qarr : Account s arr)
    (qp : Account s program) (q5 : THRESHOLD = 2 → Past rnd (s.readU64 (arr + 40) + 88) ∧ Past rnd (s.readU64 (arr + 48) + 88) ∧
      Account s (s.readU64 (arr + 40)) ∧ Account s (s.readU64 (arr + 48)))
    (slot : s.readU64 (rnd + Rnd.clock + 0) = s.slot) (time : s.readU64 (rnd + Rnd.clock + 8) = s.unixTimestamp) :
    Frame (rnd.toNat + 56) 8 336 s t ∧ Quorum s program arr a b (s.readU64 (rnd + Rnd.time)) ∧
      t.readU64 (rnd + Rnd.signedSlot) = oldest s arr (s.readU64 (rnd + Rnd.signedSlot)) := by
  unfold requireQuorum at h
  by_cases two : THRESHOLD = 2
  rotate_left
  · rw [ite_eq_right (fun c => two (beq_iff_eq.mp c))] at h
    have next := bind_ok.mp h
    clear h
    obtain ⟨_, x, m1, h⟩ := next
    obtain ⟨v1, ex⟩ := signerOf_ok m1
    subst x
    have next := bind_ok.mp h
    clear h
    obtain ⟨_, x, m2, h⟩ := next
    obtain ⟨v2, ex⟩ := signerOf_ok m2
    subst x
    rw [v1, v2] at h
    obtain ⟨one, ex⟩ := require_ok.mp h
    subst t
    exact ⟨(Frame.refl _ _ _).more (Nat.zero_le _), by rw [Quorum, ite_eq_right two]; exact one, by rw [oldest, ite_eq_right two]⟩
  rw [ite_eq_left (beq_iff_eq.mpr two)] at h
  obtain ⟨q5, q6, qc, qd⟩ := q5 two
  have rb := blk.1; have rt := blk.2
  have acArr : Acct s arr := ⟨qarr.1, by have := qarr.2; omega⟩
  unfold joinReport at h
  unfold acc at h
  have e5 : (8 * 5 : UInt64) = 40 := rfl
  have e6 : (8 * 6 : UInt64) = 48 := rfl
  rw [e5, e6] at h
  ld h
  have next := bind_ok.mp h
  clear h
  obtain ⟨c, x1, rc, h⟩ := next
  obtain ⟨ec, isc, f1⟩ := recordOf_ok rc (by omega)
  have arr48 : x1.readU64 (arr + 48) = s.readU64 (arr + 48) := word f1 acArr (by decide)
  ld h
  rw [arr48] at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨d, x2, rd, h⟩ := next
  obtain ⟨ed, isd, f2⟩ := recordOf_ok rd (by have := f1.room; omega)
  have f12 := f1.trans f2
  have pc : Past rnd c := by rw [ec]; exact q5
  have pd : Past rnd d := by rw [ed]; exact q6
  have acA : Acct s a := pa.acct blk
  have acB : Acct s b := pb.acct blk
  have acC : Acct s c := pc.acct blk
  have acD : Acct s d := pd.acct blk
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, y, m1, h⟩ := next
  obtain ⟨v1, ex⟩ := signerOf_ok m1
  subst y
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, y, m2, h⟩ := next
  obtain ⟨v2, ex⟩ := signerOf_ok m2
  subst y
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, y, m3, h⟩ := next
  obtain ⟨v3, ex⟩ := signerOf_ok m3
  subst y
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, y, m4, h⟩ := next
  obtain ⟨v4, ex⟩ := signerOf_ok m4
  subst y
  have mA := byte f12 acA (o := Rec.signerMask) (by decide)
  have mB := byte f12 acB (o := Rec.signerMask) (by decide)
  have mC := byte f12 acC (o := Rec.signerMask) (by decide)
  have mD := byte f12 acD (o := Rec.signerMask) (by decide)
  unfold signerAt at v1 v2 v3 v4
  rw [mA] at v1
  rw [mB] at v2
  rw [mC] at v3
  rw [mD] at v4
  rw [v1, v2, v3, v4] at h
  req signers h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, y, jn1, h⟩ := next
  have c56 : (rnd + Rnd.signedSlot).toNat = rnd.toNat + 56 := blk.at_ (by decide)
  have b2 : Block x2 rnd := blk.step f12
  obtain ⟨g1, rep1, fr1, sig1⟩ := joinRecord_ok jn1 b2
  obtain ⟨g2, rep2, fr2, sig2⟩ := joinRecord_ok h (b2.step g1)
  have n40 : (rnd + Rnd.time).toNat = rnd.toNat + 40 := blk.at_ (by decide)
  have n120 : (rnd + Rnd.clock + 0).toNat = rnd.toNat + 120 := by rw [UInt64.add_zero]; exact blk.at_ (by decide)
  have n128 : (rnd + Rnd.clock + 8).toNat = rnd.toNat + 128 := by rw [UInt64.add_assoc]; exact blk.at_ (by decide)
  -- words of the block that the quorum does not write
  have keep12 (w : UInt64) (hw : rnd.toNat ≤ w.toNat) (top : w.toNat + 8 ≤ rnd.toNat + 144) : x2.readU64 w = s.readU64 w :=
    f12.r64 (by omega) (Or.inr (by omega)) (by omega)
  have keepy (w : UInt64) (hw : rnd.toNat ≤ w.toNat) (top : w.toNat + 8 ≤ rnd.toNat + 144)
      (away : w.toNat + 8 ≤ rnd.toNat + 56 ∨ rnd.toNat + 64 ≤ w.toNat) : y.readU64 w = s.readU64 w := by
    have := b2.1
    exact (g1.r64 (x := w) (by omega) (by omega) (by omega)).trans (keep12 w hw top)
  -- words of the records and of the publishers' records
  have recA (w : UInt64) (l : w.toNat ≤ 4096) : x2.readU64 (a + w) = s.readU64 (a + w) := word f12 acA l
  have pastFar {m : SvmState} (g : Frame (rnd.toNat + 56) 8 0 x2 m) (z : UInt64) (az : Acct s z) (pz : Past rnd z)
      (w : UInt64) (l : w.toNat ≤ 4096) : m.readU64 (z + w) = s.readU64 (z + w) := by
    have := pz.1
    exact (far64 g (az.step f12) (by omega) l).trans (word f12 az l)
  have nc : (c + Rec.signedSlot).toNat = c.toNat + 152 := at_ acC (by decide)
  have nd : (d + Rec.signedSlot).toNat = d.toNat + 152 := at_ acD (by decide)
  have kt := keep12 (rnd + Rnd.time) (by omega) (by omega)
  have k0 := keep12 (rnd + Rnd.clock + 0) (by omega) (by omega)
  have k8 := keep12 (rnd + Rnd.clock + 8) (by omega) (by omega)
  have ks := keep12 (rnd + Rnd.signedSlot) (by omega) (by omega)
  have yt := keepy (rnd + Rnd.time) (by omega) (by omega) (by omega)
  have y0 := keepy (rnd + Rnd.clock + 0) (by omega) (by omega) (by omega)
  have y8 := keepy (rnd + Rnd.clock + 8) (by omega) (by omega) (by omega)
  rw [word f12 acC (by decide), kt, k0, k8, slot, time] at fr1
  rw [yt, y0, y8, pastFar g1 d acD pd _ (by decide), slot, time] at fr2
  rw [ks, word f12 acC (by decide)] at sig1
  rw [sig1, pastFar g1 d acD pd _ (by decide)] at sig2
  have lc := pc.1; have ld_ := pd.1; have la := pa.1; have lb := pb.1
  have same1 : SameReport s a c := rep1.back f12 acA acC (by omega) (by omega)
  have same2 : SameReport s b d :=
    SameReport.back f12 acB acD (by omega) (by omega)
      (rep2.back g1 (acB.step f12) (acD.step f12) (by omega) (by omega))
  have f : Frame (rnd.toNat + 56) 8 336 s t := ((f12.any _ _).trans (g1.trans g2)).more (by omega)
  have second (z x r : UInt64) (hz : z = x + 88) (io : IsOf s program x recordSize recordMagic)
      (same_ : SameReport s r z) (fr : Fresh (s.readU64 (z + Rec.signedSlot)) (s.readU64 (rnd + Rnd.time)) s.slot s.unixTimestamp) :
      Second s program x r (s.readU64 (rnd + Rnd.time)) := by
    subst hz; exact ⟨io, same_, fr⟩
  have isd' : IsOf s program (s.readU64 (arr + 48)) recordSize recordMagic := IsOf.back f1 qd qp (by omega) isd
  refine ⟨f, ?_, ?_⟩
  · rw [Quorum, ite_eq_left two]
    refine ⟨second c _ a ec isc same1 fr1, second d _ b ed isd' same2 fr2, ?_⟩
    rw [ec, ed] at signers
    exact signers
  · rw [oldest, ite_eq_left two, ← ec, ← ed]; exact sig2

/-! ### `Aggregate` as a whole -/

/-- Steps that wrote blocks below the free stack of `s0` left every byte above it alone. -/
theorem Frame.calm {p n j i : Nat} {s0 s t : SvmState} (g : Frame 0 0 i s0 s) (f : Frame p n j s t) (h : p + n ≤ s0.stackSp.toNat) :
    Frame 0 0 (i + j) s0 t :=
  ⟨fun x hx _ => (f.mem x (Nat.le_trans g.low hx) (Or.inr (by omega))).trans (g.mem x hx (Or.inr (by omega))),
    Nat.le_trans f.low g.low, by have := g.room; have := f.room; omega, f.slot.trans g.slot, f.time.trans g.time⟩

theorem Account.acct {s : SvmState} {x : UInt64} (q : Account s x) : Acct s x := ⟨q.1, by have := q.2; omega⟩

theorem Account.data {s : SvmState} {x : UInt64} (q : Account s x) : Acct s (x + 88) := by
  have e : (x + 88).toNat = x.toNat + 88 := plus (by have := q.2; have : (88 : UInt64).toNat = 88 := rfl; omega)
  have := q.1; have := q.2
  exact ⟨by omega, by omega⟩

theorem Account.step {p n k : Nat} {s t : SvmState} {x : UInt64} (q : Account s x) (f : Frame p n k s t) : Account t x :=
  ⟨Nat.le_trans f.low q.1, q.2⟩

theorem SameRound.back {k : Nat} {s t : SvmState} {a b : UInt64} (f : Frame 0 0 k s t) (qa : Acct s a) (qb : Acct s b)
    (h : SameRound t a b) : SameRound s a b := by
  have wa (o : UInt64) (l : o.toNat ≤ 4096) := word f qa l
  have wb (o : UInt64) (l : o.toNat ≤ 4096) := word f qb l
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← farKey f qa (by omega) (o := Rec.mint) (by decide), ← farKey f qb (by omega) (o := Rec.mint) (by decide)]; exact h.mint
  · rw [← half f qa (o := Rec.venue) (by decide), ← half f qb (o := Rec.venue) (by decide)]; exact h.venues
  · rw [← wa _ (by decide), ← wb _ (by decide)]; exact h.obsSlot
  · rw [← wa _ (by decide), ← wb _ (by decide)]; exact h.obsTime
  · rw [← byte f qa (o := Rec.unit) (by decide), ← byte f qb (o := Rec.unit) (by decide)]; exact h.unit
  · rw [← byte f qa (o := Rec.flags) (by decide), ← byte f qb (o := Rec.flags) (by decide)]; exact h.flags
  · have d := h.digest
    have e8 (x : UInt64) : x + Rec.pairDigest + 8 = x + (Rec.pairDigest + 8) := UInt64.add_assoc _ _ _
    have e16 (x : UInt64) : x + Rec.pairDigest + 16 = x + (Rec.pairDigest + 16) := UInt64.add_assoc _ _ _
    simp only [digestAt, Prod.mk.injEq, e8, e16] at d ⊢
    rw [← wa _ (by decide), ← wa _ (by decide), ← wa _ (by decide), ← wb _ (by decide), ← wb _ (by decide), ← wb _ (by decide)]
    exact d

theorem Second.back {k : Nat} {s t : SvmState} {program x a time : UInt64} (f : Frame 0 0 k s t) (qx : Account s x)
    (qp : Account s program) (qa : Acct s a) (h : Second t program x a time) : Second s program x a time := by
  refine ⟨IsOf.back f qx qp (by omega) h.of_program, h.report.back f qa qx.data (by omega) (by omega), ?_⟩
  have := h.fresh
  rwa [word f qx.data (by decide), f.slot, f.time] at this

theorem signerAt_back {k : Nat} {s t : SvmState} {a : UInt64} (f : Frame 0 0 k s t) (qa : Acct s a) : signerAt t a = signerAt s a := by
  unfold signerAt
  rw [byte f qa (by decide)]

theorem requireWritable_ok {a : UInt64} {u : Unit} {s t : SvmState} (h : Feed.requireWritable a s = .ok u t) : t = s := by
  unfold Feed.requireWritable at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, x, one, h⟩ := next
  obtain ⟨-, ex⟩ := writable_ok.mp one
  obtain ⟨-, et⟩ := require_ok.mp h
  exact et.trans ex

/-- The account whose pointer stands `i` bytes into the list the entry point built. -/
def accountAt (s : SvmState) (arr i : UInt64) : UInt64 := s.readU64 (arr + i)

/-- Its data. -/
def dataAt (s : SvmState) (arr i : UInt64) : UInt64 := accountAt s arr i + 88

theorem data64 {k : Nat} {s t : SvmState} {arr i o : UInt64} (f : Frame 0 0 k s t) (q : Account s (accountAt s arr i))
    (h : o.toNat ≤ 4096) : t.readU64 (dataAt s arr i + o) = s.readU64 (dataAt s arr i + o) := word f q.data h

theorem data8 {k : Nat} {s t : SvmState} {arr i o : UInt64} (f : Frame 0 0 k s t) (q : Account s (accountAt s arr i))
    (h : o.toNat ≤ 4096) : t.readU8 (dataAt s arr i + o) = s.readU8 (dataAt s arr i + o) := byte f q.data h

theorem dataSigner {k : Nat} {s t : SvmState} {arr i : UInt64} (f : Frame 0 0 k s t) (q : Account s (accountAt s arr i)) :
    signerAt t (dataAt s arr i) = signerAt s (dataAt s arr i) := signerAt_back f q.data

/-- What the accounts of an accepted `Aggregate` satisfy, at the slot and time of that transaction:
    account 0 is the reference, 1 and 2 the two records, 3 the WSOL reference, 5 and 6 the second report. -/
structure Accepted (s : SvmState) (arr program : UInt64) : Prop where
  reference : IsOf s program (accountAt s arr 0) mintRefSize mintRefMagic
  first : IsOf s program (accountAt s arr 8) recordSize recordMagic
  second : IsOf s program (accountAt s arr 16) recordSize recordMagic
  mint : readPubkey s (dataAt s arr 0 + Ref.mint) = readPubkey s (dataAt s arr 8 + Rec.mint)
  pair : SameRound s (dataAt s arr 8) (dataAt s arr 16)
  freshFirst : Fresh (s.readU64 (dataAt s arr 8 + Rec.signedSlot)) (s.readU64 (dataAt s arr 8 + Rec.obsTime)) s.slot s.unixTimestamp
  freshSecond : Fresh (s.readU64 (dataAt s arr 16 + Rec.signedSlot)) (s.readU64 (dataAt s arr 8 + Rec.obsTime)) s.slot s.unixTimestamp
  signers : Quorum s program arr (dataAt s arr 8) (dataAt s arr 16) (s.readU64 (dataAt s arr 8 + Rec.obsTime))
  wsol : s.readU8 (dataAt s arr 8 + Rec.flags) = FLAG_TWO_HOP → WsolFresh s (dataAt s arr 24)

/-- The words the reference holds afterwards are the round of the records: their observation time and
    slot, the oldest signed slot, their digest, and a price whose uncertainty is at most a twentieth of it.
    The price is the middle of the two records' prices; in a two-hop round it is the middle of the two
    converted with the price of the WSOL reference (account 3). -/
def Stored (s t : SvmState) (arr : UInt64) : Prop :=
  ∃ price conf : UInt64,
    refWords t (dataAt s arr 0) =
      [price, conf, s.readU64 (dataAt s arr 8 + Rec.obsTime), s.readU64 (dataAt s arr 8 + Rec.obsSlot),
        oldest s arr (min (s.readU64 (dataAt s arr 8 + Rec.signedSlot)) (s.readU64 (dataAt s arr 16 + Rec.signedSlot))),
        (digestAt s (dataAt s arr 8 + Rec.pairDigest)).1, (digestAt s (dataAt s arr 8 + Rec.pairDigest)).2.1,
        (digestAt s (dataAt s arr 8 + Rec.pairDigest)).2.2] ∧
    conf ≤ price / 20 ∧
    (s.readU8 (dataAt s arr 8 + Rec.flags) = 0 →
      price = meanOf (s.readU64 (dataAt s arr 8 + Rec.price)) (s.readU64 (dataAt s arr 16 + Rec.price))) ∧
    (s.readU8 (dataAt s arr 8 + Rec.flags) ≠ 0 → s.readU8 (dataAt s arr 8 + Rec.flags) = FLAG_TWO_HOP ∧
      price = meanOf (convertPrice (s.readU64 (dataAt s arr 8 + Rec.price)) (wsolQuote s (dataAt s arr 24)))
        (convertPrice (s.readU64 (dataAt s arr 16 + Rec.price)) (wsolQuote s (dataAt s arr 24))))

/-- **What an accepted round took.** After a successful `Aggregate`: two records of this program of one
    round, each signed at most 286 slots ago with a price time inside the window; as many signers as the
    build demands; the reference keeps the words of its last round or holds exactly this one; and no
    other byte above the stack changed. -/
theorem aggregate_accepts {arr program : UInt64} {u : Unit} {s t : SvmState} (h : aggregate arr program s = .ok u t)
    (room : 2048 ≤ s.stackSp.toNat) (qarr : Account s arr) (qp : Account s program)
    (accounts : ∀ i ∈ [0, 8, 16, 24, 32], Account s (accountAt s arr i))
    (publishers : THRESHOLD = 2 → Account s (accountAt s arr 40) ∧ Account s (accountAt s arr 48)) :
    Accepted s arr program ∧ (refWords t (dataAt s arr 0) = refWords s (dataAt s arr 0) ∨ Stored s t arr) ∧
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
        x.toNat < (dataAt s arr 0).toNat ∨ (dataAt s arr 0).toNat + 224 ≤ x.toNat → t.mem x = s.mem x) := by
  have q0 := accounts 0 (by simp)
  have q1 := accounts 8 (by simp)
  have q2 := accounts 16 (by simp)
  have q3 := accounts 24 (by simp)
  have acArr := qarr.acct
  have top : s.stackSp.toNat < 2 ^ 61 := by have := qarr.1; have := qarr.2; omega
  unfold aggregate at h
  unfold acc at h
  have e0 : (8 * 0 : UInt64) = 0 := rfl
  have e1 : (8 * 1 : UInt64) = 8 := rfl
  have e2 : (8 * 2 : UInt64) = 16 := rfl
  have e3 : (8 * 3 : UInt64) = 24 := rfl
  have e4 : (8 * 4 : UInt64) = 32 := rfl
  rw [e0, e1, e2, e3, e4] at h
  ld h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, x, wr_, h⟩ := next
  have := requireWritable_ok wr_
  subst x
  ld h
  have next := bind_ok.mp h
  clear h
  obtain ⟨a, x1, ra, h⟩ := next
  obtain ⟨ea, isa, f1⟩ := recordOf_ok ra (by omega)
  ld h
  rw [word f1 acArr (o := 16) (by decide)] at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨b, x2, rb, h⟩ := next
  obtain ⟨eb, isb, f2⟩ := recordOf_ok rb (by have := f1.room; omega)
  have f12 := f1.trans f2
  have next := bind_ok.mp h
  clear h
  obtain ⟨d, x3, mr, h⟩ := next
  obtain ⟨ed, isd, f3⟩ := mintRefOf_ok mr (by have := f12.room; omega)
  have f13 := f12.trans f3
  have ed : d = dataAt s arr 0 := ed
  have ea : a = dataAt s arr 8 := ea
  have eb : b = dataAt s arr 16 := eb
  have isa : IsOf s program (accountAt s arr 8) recordSize recordMagic := isa
  have isb : IsOf s program (accountAt s arr 16) recordSize recordMagic :=
    IsOf.back f1 q2 qp (by omega) isb
  have isd : IsOf s program (accountAt s arr 0) mintRefSize mintRefMagic := IsOf.back f12 q0 qp (by omega) isd
  subst a b d
  have next := bind_ok.mp h
  clear h
  obtain ⟨same_, x, pk, h⟩ := next
  have := pubkeyEq_same pk
  subst x
  have pkv := ((pubkeyEq_ok_iff ..).mp pk).1
  req mintEq h
  rw [pkv] at mintEq
  have mint : readPubkey s (dataAt s arr 0 + Ref.mint) = readPubkey s (dataAt s arr 8 + Rec.mint) := by
    have := of_decide_eq_true mintEq
    change readPubkey x3 (accountAt s arr 0 + 88 + Ref.mint) = readPubkey x3 (accountAt s arr 8 + 88 + Rec.mint) at this
    change readPubkey s (accountAt s arr 0 + 88 + Ref.mint) = readPubkey s (accountAt s arr 8 + 88 + Rec.mint)
    rwa [farKey f13 (o := Ref.mint) q0.data (by omega) (by decide), farKey f13 (o := Rec.mint) q1.data (by omega) (by decide)] at this
  -- the two blocks of the stack
  have next := bind_ok.mp h
  clear h
  obtain ⟨rnd, x4, al1, h⟩ := next
  have r3 : 208 ≤ x3.stackSp.toNat := by have := f13.room; omega
  obtain ⟨g1, sp1, a1⟩ := alloc_frame al1 (by decide) (by have : (roundBlock).toNat = 144 := rfl; omega)
  have g1 : rnd.toNat + 144 = x3.stackSp.toNat := g1
  have next := bind_ok.mp h
  clear h
  obtain ⟨base, x5, al2, h⟩ := next
  have s4 : x4.stackSp.toNat = rnd.toNat := by rw [sp1]
  obtain ⟨g2, sp2, a2⟩ := alloc_frame al2 (by decide) (by have : (baseBlock).toNat = 64 := rfl; omega)
  have g2 : base.toNat + 64 = x4.stackSp.toNat := g2
  have s5 : x5.stackSp.toNat = base.toNat := by rw [sp2]
  have f5 := f13.trans (a1.trans a2)
  have low3 := f13.low
  have below : rnd.toNat + 144 ≤ s.stackSp.toNat := by omega
  have k1 : (roundBlock).toNat = 144 := rfl
  have k2 : (baseBlock).toNat = 64 := rfl
  have room5 : s.stackSp.toNat ≤ x5.stackSp.toNat + 712 := by have := f5.room; omega
  have blk : Block x5 rnd := ⟨by omega, by omega⟩
  have past (y : UInt64) (q : Account s y) : Past rnd (y + 88) := by
    have e : (y + 88).toNat = y.toNat + 88 := plus (by have := q.2; have : (88 : UInt64).toNat = 88 := rfl; omega)
    have := q.1; have := q.2
    exact ⟨by omega, by omega⟩
  -- steps 2 to 10
  ld h
  rw [word f5 acArr (o := 24) (by decide)] at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, x6, vr, h⟩ := next
  obtain ⟨f6, round, wsolFresh, hops⟩ := validateRound_ok vr (by omega) blk (past _ q1) (past _ q2) (past _ q3)
  have pair : SameRound s (dataAt s arr 8) (dataAt s arr 16) := SameRound.back f5 q1.data q2.data round.pair
  have freshA := round.freshA
  have freshB := round.freshB
  have ws : s.readU8 (dataAt s arr 8 + Rec.flags) = FLAG_TWO_HOP → WsolFresh s (dataAt s arr 24) := by
    intro two
    have := wsolFresh ((data8 f5 q1 (by decide)).trans two)
    have q := q3.data
    unfold WsolFresh at this ⊢
    change Fresh (x5.readU64 (accountAt s arr 24 + 88 + Ref.refSignedSlot)) (x5.readU64 (accountAt s arr 24 + 88 + Ref.refTime))
      x5.slot x5.unixTimestamp ∧ x5.readU64 (accountAt s arr 24 + 88 + Ref.refConf) ≤
      x5.readU64 (accountAt s arr 24 + 88 + Ref.refPrice) / 20 at this
    rwa [word f5 q (by decide), word f5 q (by decide), word f5 q (by decide), word f5 q (by decide), f5.slot, f5.time] at this
  change Fresh (x5.readU64 (dataAt s arr 8 + Rec.signedSlot)) (x5.readU64 (dataAt s arr 8 + Rec.obsTime)) x5.slot x5.unixTimestamp
    at freshA
  change Fresh (x5.readU64 (dataAt s arr 16 + Rec.signedSlot)) (x5.readU64 (dataAt s arr 8 + Rec.obsTime)) x5.slot x5.unixTimestamp
    at freshB
  rw [data64 f5 q1 (by decide), data64 f5 q1 (by decide), f5.slot, f5.time] at freshA
  rw [data64 f5 q2 (by decide), data64 f5 q1 (by decide), f5.slot, f5.time] at freshB
  have c6 : Frame 0 0 _ s x6 := f5.calm f6 below
  have b6 : Block x6 rnd := blk.step f6
  -- the quorum
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, x7, rq, h⟩ := next
  have room6 : s.stackSp.toNat ≤ x6.stackSp.toNat + 1224 := by have := f6.room; omega
  have arr6 (o : UInt64) (l : o.toNat ≤ 4096) : x6.readU64 (arr + o) = s.readU64 (arr + o) := word c6 acArr l
  have now6 : x6.readU64 (rnd + Rnd.clock + 0) = x6.slot ∧ x6.readU64 (rnd + Rnd.clock + 8) = x6.unixTimestamp :=
    ⟨round.clock.1.trans f6.slot.symm, round.clock.2.trans f6.time.symm⟩
  obtain ⟨f7, quorum, signed7⟩ := requireQuorum_ok rq (by omega) b6 (past _ q1) (past _ q2) (qarr.step c6) (qp.step c6)
    (fun two => by
      obtain ⟨q5, q6⟩ := publishers two
      rw [arr6 40 (by decide), arr6 48 (by decide)]
      exact ⟨past _ q5, past _ q6, q5.step c6, q6.step c6⟩) now6.1 now6.2
  have time6 : x6.readU64 (rnd + Rnd.time) = s.readU64 (dataAt s arr 8 + Rec.obsTime) :=
    round.time.trans (data64 f5 q1 (by decide))
  have quorum' : Quorum s program arr (dataAt s arr 8) (dataAt s arr 16) (s.readU64 (dataAt s arr 8 + Rec.obsTime)) := by
    rw [time6] at quorum
    unfold Quorum at quorum ⊢
    split
    · next two =>
      rw [ite_eq_left two, arr6 40 (by decide), arr6 48 (by decide)] at quorum
      obtain ⟨q5, q6⟩ := publishers two
      obtain ⟨one, other_, signers⟩ := quorum
      refine ⟨one.back c6 q5 qp q1.data, other_.back c6 q6 qp q2.data, ?_⟩
      change twoSigners (signerAt x6 (dataAt s arr 8)) (signerAt x6 (dataAt s arr 16)) (signerAt x6 (accountAt s arr 40 + 88))
        (signerAt x6 (accountAt s arr 48 + 88)) = true at signers
      rwa [dataSigner c6 q1, dataSigner c6 q2, signerAt_back c6 q5.data, signerAt_back c6 q6.data] at signers
    · next one =>
      rw [ite_eq_right one] at quorum
      change oneSigner (signerAt x6 (dataAt s arr 8)) (signerAt x6 (dataAt s arr 16)) = true at quorum
      change oneSigner (signerAt s (dataAt s arr 8)) (signerAt s (dataAt s arr 16)) = true
      rwa [dataSigner c6 q1, dataSigner c6 q2] at quorum
  have accepted : Accepted s arr program :=
    ⟨isd, isa, isb, mint, pair, freshA, freshB, quorum', ws⟩
  have c7 : Frame 0 0 _ s x7 := c6.calm f7 (by
    have : (rnd + Rnd.signedSlot).toNat = rnd.toNat + 56 := b6.at_ (by decide)
    omega)
  have b7 : Block x7 rnd := b6.step f7
  have room7 : s.stackSp.toNat ≤ x7.stackSp.toNat + 1560 := by have := f7.room; omega
  -- the reference in force
  ld h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, x8, rf, h⟩ := next
  have low7 : x7.stackSp.toNat ≤ base.toNat := by
    have := f7.low
    have := f6.low
    omega
  have f8 := referenceInForce_frame rf (by omega) low7 (by omega)
  have c8 : Frame 0 0 _ s x8 := c7.calm f8 (by omega)
  have b8 : Block x8 rnd := b7.step f8
  have pd : Past rnd (dataAt s arr 0) := past _ q0
  -- the words of the round as the table reads them
  have keep8 (i : UInt64) (hi : i.toNat + 8 ≤ 144) : x8.readU64 (rnd + i) = x7.readU64 (rnd + i) := by
    have e := b7.at_ (o := i) (by omega)
    have := b7.1
    exact f8.r64 (by omega) (Or.inr (by omega)) (by have := blk.2; omega)
  have keep7 (i : UInt64) (hi : i.toNat + 8 ≤ 56 ∨ 64 ≤ i.toNat) (lt : i.toNat + 8 ≤ 144) :
      x7.readU64 (rnd + i) = x6.readU64 (rnd + i) := by
    have e := b6.at_ (o := i) (by omega)
    have e56 : (rnd + Rnd.signedSlot).toNat = rnd.toNat + 56 := b6.at_ (by decide)
    have := b6.1
    have : (rnd + 56).toNat = rnd.toNat + 56 := e56
    exact f7.r64 (by omega) (by omega) (by have := blk.2; omega)
  have ref8 : refWords x8 (dataAt s arr 0) = refWords s (dataAt s arr 0) := by
    have q := q0.data
    change refWords x8 (accountAt s arr 0 + 88) = refWords s (accountAt s arr 0 + 88)
    simp only [refWords]
    rw [word c8 q (by decide), word c8 q (by decide), word c8 q (by decide), word c8 q (by decide), word c8 q (by decide),
      word c8 q (by decide), word c8 q (by decide), word c8 q (by decide)]
  have roundW : ∃ price conf : UInt64,
      roundWords x8 rnd =
        [price, conf, s.readU64 (dataAt s arr 8 + Rec.obsTime), s.readU64 (dataAt s arr 8 + Rec.obsSlot),
          oldest s arr (min (s.readU64 (dataAt s arr 8 + Rec.signedSlot)) (s.readU64 (dataAt s arr 16 + Rec.signedSlot))),
          (digestAt s (dataAt s arr 8 + Rec.pairDigest)).1, (digestAt s (dataAt s arr 8 + Rec.pairDigest)).2.1,
          (digestAt s (dataAt s arr 8 + Rec.pairDigest)).2.2] ∧
      conf ≤ price / 20 ∧
      (s.readU8 (dataAt s arr 8 + Rec.flags) = 0 →
        price = meanOf (s.readU64 (dataAt s arr 8 + Rec.price)) (s.readU64 (dataAt s arr 16 + Rec.price))) ∧
      (s.readU8 (dataAt s arr 8 + Rec.flags) ≠ 0 → s.readU8 (dataAt s arr 8 + Rec.flags) = FLAG_TWO_HOP ∧
        price = meanOf (convertPrice (s.readU64 (dataAt s arr 8 + Rec.price)) (wsolQuote s (dataAt s arr 24)))
          (convertPrice (s.readU64 (dataAt s arr 16 + Rec.price)) (wsolQuote s (dataAt s arr 24)))) := by
    refine ⟨x6.readU64 (rnd + Rnd.price), x6.readU64 (rnd + Rnd.conf), ?_, round.narrow, fun z => ?_, fun n => ?_⟩
    rotate_left 2
    · obtain ⟨two, price⟩ := hops (show x5.readU8 (dataAt s arr 8 + Rec.flags) ≠ 0 from
        fun z => n ((data8 f5 q1 (by decide)).symm.trans z))
      refine ⟨(data8 f5 q1 (by decide)).symm.trans two, price.trans ?_⟩
      have quote : wsolQuote x5 (dataAt s arr 24) = wsolQuote s (dataAt s arr 24) := by
        unfold wsolQuote
        rw [data64 f5 q3 (by decide), data8 f5 q3 (by decide)]
      change meanOf (convertPrice (x5.readU64 (dataAt s arr 8 + Rec.price)) (wsolQuote x5 (dataAt s arr 24)))
          (convertPrice (x5.readU64 (dataAt s arr 16 + Rec.price)) (wsolQuote x5 (dataAt s arr 24))) = _
      rw [quote, data64 f5 q1 (by decide), data64 f5 q2 (by decide)]
    rotate_left
    · have := round.middle ((data8 f5 q1 (by decide)).trans z)
      exact this.trans (by
        change meanOf (x5.readU64 (dataAt s arr 8 + Rec.price)) (x5.readU64 (dataAt s arr 16 + Rec.price)) =
          meanOf (s.readU64 (dataAt s arr 8 + Rec.price)) (s.readU64 (dataAt s arr 16 + Rec.price))
        rw [show x5.readU64 (dataAt s arr 8 + Rec.price) = _ from data64 f5 q1 (by decide),
          show x5.readU64 (dataAt s arr 16 + Rec.price) = _ from data64 f5 q2 (by decide)])
    have old (i : UInt64) (hi : i.toNat + 8 ≤ 56 ∨ 64 ≤ i.toNat) (lt : i.toNat + 8 ≤ 144) :
        x8.readU64 (rnd + i) = x6.readU64 (rnd + i) := (keep8 i lt).trans (keep7 i hi lt)
    have signed : x8.readU64 (rnd + 56) =
        oldest s arr (min (s.readU64 (dataAt s arr 8 + Rec.signedSlot)) (s.readU64 (dataAt s arr 16 + Rec.signedSlot))) := by
      refine (keep8 56 (by decide)).trans (signed7.trans ?_)
      have rs : x6.readU64 (rnd + Rnd.signedSlot) =
          min (s.readU64 (dataAt s arr 8 + Rec.signedSlot)) (s.readU64 (dataAt s arr 16 + Rec.signedSlot)) := by
        refine round.signed.trans ?_
        change min (x5.readU64 (dataAt s arr 8 + Rec.signedSlot)) (x5.readU64 (dataAt s arr 16 + Rec.signedSlot)) = _
        rw [show x5.readU64 (dataAt s arr 8 + Rec.signedSlot) = _ from data64 f5 q1 (by decide),
          show x5.readU64 (dataAt s arr 16 + Rec.signedSlot) = _ from data64 f5 q2 (by decide)]
      rw [rs]
      unfold oldest
      split
      · next two =>
        obtain ⟨q5, q6⟩ := publishers two
        rw [arr6 40 (by decide), arr6 48 (by decide)]
        change min (min _ (x6.readU64 (accountAt s arr 40 + 88 + Rec.signedSlot)))
          (x6.readU64 (accountAt s arr 48 + 88 + Rec.signedSlot)) = _
        rw [word c6 q5.data (by decide), word c6 q6.data (by decide)]
        rfl
      · rfl
    have dig : digestAt x6 (rnd + Rnd.digest) = digestAt s (dataAt s arr 8 + Rec.pairDigest) := by
      refine round.digest.trans ?_
      have q := q1.data
      have e8 (y : UInt64) : y + Rec.pairDigest + 8 = y + (Rec.pairDigest + 8) := UInt64.add_assoc _ _ _
      have e16 (y : UInt64) : y + Rec.pairDigest + 16 = y + (Rec.pairDigest + 16) := UInt64.add_assoc _ _ _
      change digestAt x5 (accountAt s arr 8 + 88 + Rec.pairDigest) = digestAt s (accountAt s arr 8 + 88 + Rec.pairDigest)
      simp only [digestAt, Prod.mk.injEq, e8, e16]
      exact ⟨word f5 q (by decide), word f5 q (by decide), word f5 q (by decide)⟩
    have r8 : rnd + Rnd.digest + 8 = rnd + 88 := by rw [UInt64.add_assoc]; rfl
    have r16 : rnd + Rnd.digest + 16 = rnd + 96 := by rw [UInt64.add_assoc]; rfl
    have d0 : x6.readU64 (rnd + 80) = (digestAt s (dataAt s arr 8 + Rec.pairDigest)).1 := by rw [← dig]; rfl
    have d1 : x6.readU64 (rnd + 88) = (digestAt s (dataAt s arr 8 + Rec.pairDigest)).2.1 := by rw [← dig, ← r8]; rfl
    have d2 : x6.readU64 (rnd + 96) = (digestAt s (dataAt s arr 8 + Rec.pairDigest)).2.2 := by rw [← dig, ← r16]; rfl
    have time8 : x8.readU64 (rnd + 40) = s.readU64 (dataAt s arr 8 + Rec.obsTime) :=
      (old 40 (.inl (by decide)) (by decide)).trans time6
    have obs8 : x8.readU64 (rnd + 48) = s.readU64 (dataAt s arr 8 + Rec.obsSlot) :=
      (old 48 (.inl (by decide)) (by decide)).trans (round.obsSlot.trans (data64 f5 q1 (by decide)))
    simp only [roundWords]
    rw [old 0 (.inl (by decide)) (by decide), old 8 (.inl (by decide)) (by decide), time8, obs8, signed,
      old 80 (.inr (by decide)) (by decide), old 88 (.inr (by decide)) (by decide), old 96 (.inr (by decide)) (by decide),
      d0, d1, d2]
  -- what the table stores
  have finish : Wrote (dataAt s arr 0).toNat 224 x8 t ∧ Still x8 t ∧
      (refWords t (dataAt s arr 0) = refWords x8 (dataAt s arr 0) ∨
        refWords t (dataAt s arr 0) = roundWords x8 rnd) := by
    ld h
    split at h
    · unfold acceptRound at h
      ld h; ld h; ld h
      have next := bind_ok.mp h
      clear h
      obtain ⟨_, y, st, h⟩ := next
      obtain ⟨w, still, eq⟩ := storeReference_ok st b8 pd
      have top_ : (dataAt s arr 0).toNat + 4096 < 2 ^ 64 := by have := pd.2; omega
      have cl := clearArming_ok h top_
      exact ⟨w.also cl.1, ⟨cl.2.1.1.trans still.1, cl.2.1.2.trans still.2⟩, .inr (cl.2.2.trans eq)⟩
    · exact applyTable_ok h b8 pd
  obtain ⟨w, still, words⟩ := finish
  refine ⟨accepted, ?_, fun y hy o => (w.mem y o).trans (c8.mem y hy (Or.inr (by omega)))⟩
  obtain ⟨price, conf, rw_, narrow, mid, hop⟩ := roundW
  rcases words with words | words
  · exact .inl (words.trans ref8)
  · exact .inr ⟨price, conf, words.trans rw_, narrow, mid, hop⟩

/-- With a threshold of two, an accepted round carries two different signer bits, one for both records
    of each report, and each of the four signatures is within the age limit. -/
theorem accepted_two_signers {s : SvmState} {arr program : UInt64} (h : Accepted s arr program) (two : THRESHOLD = 2) :
    signerAt s (dataAt s arr 8) = signerAt s (dataAt s arr 16) ∧ signerAt s (dataAt s arr 40) = signerAt s (dataAt s arr 48) ∧
      signerAt s (dataAt s arr 8) ≠ 0 ∧ signerAt s (dataAt s arr 40) ≠ 0 ∧
      signerAt s (dataAt s arr 8) ≠ signerAt s (dataAt s arr 40) ∧
      (∀ i ∈ [8, 16, 40, 48], Fresh (s.readU64 (dataAt s arr i + Rec.signedSlot)) (s.readU64 (dataAt s arr 8 + Rec.obsTime))
        s.slot s.unixTimestamp) := by
  have q := h.signers
  unfold Quorum at q
  rw [ite_eq_left two] at q
  obtain ⟨c, d, signers⟩ := q
  simp only [twoSigners, oneSigner, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at signers
  obtain ⟨⟨⟨n1, e1⟩, ⟨n2, e2⟩⟩, ne⟩ := signers
  refine ⟨e1, e2, n1, n2, ne, fun i hi => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact h.freshFirst
  · exact h.freshSecond
  · exact c.fresh
  · exact d.fresh

/-! ### `Publish` -/

theorem requireCleanPrice_ok {d : UInt64} {u : Unit} {s t : SvmState} (h : requireCleanPrice d s = .ok u t) : t = s := by
  unfold requireCleanPrice at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, x, k, h⟩ := next
  unfold zeroKey at k
  have := keyIs_ok k
  subst x
  req c1 h; ld h; ld h; ld h; ld h; req c2 h; ld h; ld h; ld h; req c3 h; ld h
  exact (require_ok.mp h).2

theorem priceOf_ok {a program d : UInt64} {s t : SvmState} (h : priceOf a program s = .ok d t) (room : 168 ≤ s.stackSp.toNat) :
    d = a + 88 ∧ IsOf s program a priceSize priceDiscriminator ∧ Frame 0 0 168 s t := by
  unfold priceOf at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, x, o, h⟩ := next
  obtain ⟨ex, ed, isof⟩ := owned_ok o
  subst x
  subst ed
  ld h; req c1 h; ld h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, y, run, h⟩ := next
  have f := unitSeedDiff_frame run room
  req c2 h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, z, clean, h⟩ := next
  have := requireCleanPrice_ok clean
  subst z
  obtain ⟨ed, ey⟩ := pure_ok.mp h
  subst y
  exact ⟨ed, isof, f⟩

/-- The data of the price account at `p` and of the reference at `q` do not overlap. -/
def Apart (p q : UInt64) : Prop := p.toNat + 304 ≤ q.toNat ∨ q.toNat + 224 ≤ p.toNat

theorem showReference_ok {d q factor : UInt64} {u : Unit} {s t : SvmState} (h : showReference d q factor s = .ok u t)
    (pd : Acct s d) (pq : Acct s q) (apart : Apart d q) :
    Wrote d.toNat 304 s t ∧ Still s t ∧ t.readU64 (d + Price.price) = s.readU64 (q + Ref.refPrice) * factor ∧
      t.readU64 (d + Price.conf) = s.readU64 (q + Ref.refConf) * factor ∧
      t.readU64 (d + Price.publishTime) = s.readU64 (q + Ref.refTime) ∧
      t.readU64 (d + Price.signedSlot) = s.readU64 (q + Ref.refSignedSlot) ∧
      digestAt t (d + Price.digest) = digestAt s (q + Ref.refDigest) := by
  have qd := pd.2
  have qq := pq.2
  have at_d (j : UInt64) (l : j.toNat ≤ 4096) : (d + j).toNat = d.toNat + j.toNat := at_ pd l
  have at_q (j : UInt64) (l : j.toNat ≤ 4096) : (q + j).toNat = q.toNat + j.toNat := at_ pq l
  have w : d.toNat + 304 < 2 ^ 64 := by omega
  have b64 {x y : SvmState} (a : Wrote d.toNat 304 x y ∧ Still x y) (o v : UInt64) (l : o.toNat + 8 ≤ 304) :
      Wrote d.toNat 304 x (y.writeU64 (d + o) v) ∧ Still x (y.writeU64 (d + o) v) := ⟨more64 a.1 l w, a.2⟩
  have old {y : SvmState} (a : Wrote d.toNat 304 s y) (i : UInt64) (l : i.toNat + 8 ≤ 224) :
      y.readU64 (q + i) = s.readU64 (q + i) := by
    have e := at_q i (by omega)
    unfold Apart at apart
    exact a.r64 (by omega) (by omega)
  unfold showReference at h
  ld h; ld h; ld h
  have a0 : Wrote d.toNat 304 s s ∧ Still s s := ⟨Wrote.none _ _ _, ⟨rfl, rfl⟩⟩
  wr h
  generalize c0 : SvmState.writeU64 s (d + Price.previousPublishTime) _ = x0 at h
  have p0 : Wrote d.toNat 304 s x0 ∧ Still s x0 := c0 ▸ b64 a0 _ _ (by decide)
  wr h; wr h; wr h; wr h; ld h
  generalize price : s.readU64 (q + Ref.refPrice) * factor = pr at h ⊢
  generalize conf : s.readU64 (q + Ref.refConf) * factor = cf at h ⊢
  have p4 := b64 (b64 (b64 (b64 p0 Price.price pr (by decide)) Price.conf cf (by decide)) Price.emaPrice pr (by decide))
    Price.emaConf cf (by decide)
  rw [old p4.1 Ref.refTime (by decide)] at h
  have p5 := b64 p4 Price.publishTime (s.readU64 (q + Ref.refTime)) (by decide)
  wr h; ld h
  rw [old p5.1 Ref.refPostedSlot (by decide)] at h
  have p6 := b64 p5 Price.postedSlot (s.readU64 (q + Ref.refPostedSlot)) (by decide)
  wr h; ld h
  rw [old p6.1 Ref.refObsSlot (by decide)] at h
  have p7 := b64 p6 Price.obsSlot (s.readU64 (q + Ref.refObsSlot)) (by decide)
  wr h; ld h
  rw [old p7.1 Ref.refSignedSlot (by decide)] at h
  have p8 := b64 p7 Price.signedSlot (s.readU64 (q + Ref.refSignedSlot)) (by decide)
  wr h; ld h
  rw [old p8.1 Ref.depthA (by decide)] at h
  have p9 := b64 p8 Price.depthA (s.readU64 (q + Ref.depthA)) (by decide)
  wr h; ld h
  rw [old p9.1 Ref.depthB (by decide)] at h
  have p10 := b64 p9 Price.depthB (s.readU64 (q + Ref.depthB)) (by decide)
  have two (c : UInt64) (v : UInt16) (m : SvmState) (l : c.toNat + 2 ≤ 304) : Wrote d.toNat 304 m (m.writeU16 (d + c) v) :=
    more16 (Wrote.none _ _ m) l w
  wr h
  generalize c10 : SvmState.writeU64 _ (d + Price.depthB) _ = y10 at h
  have p11 : Wrote d.toNat 304 s y10 ∧ Still s y10 := c10 ▸ p10
  ld h; wr h
  generalize c11 : SvmState.writeU16 y10 (d + Price.venueA) _ = y11 at h
  have p12 : Wrote d.toNat 304 s y11 ∧ Still s y11 := c11 ▸ ⟨p11.1.also (two Price.venueA _ _ (by decide)), p11.2⟩
  ld h; wr h
  generalize c12 : SvmState.writeU16 y11 (d + Price.venueB) _ = y12 at h
  have p13 : Wrote d.toNat 304 s y12 ∧ Still s y12 := c12 ▸ ⟨p12.1.also (two Price.venueB _ _ (by decide)), p12.2⟩
  ld h; wr h
  generalize before : SvmState.writeU8 y12 (d + Price.flags) _ = y at h
  have wy : Wrote d.toNat 304 s y ∧ Still s y := before ▸ ⟨more8 p13.1 (by decide) w, p13.2⟩
  have n264 : (d + Price.digest).toNat = d.toNat + 264 := at_d _ (by decide)
  have n112 : (q + Ref.refDigest).toNat = q.toNat + 112 := at_q _ (by decide)
  obtain ⟨wd, std, dig⟩ := digestCopy_ok h (by omega) (by unfold Apart at apart; omega) (by omega)
  have out (i : UInt64) (hi : i.toNat + 8 ≤ 264) : t.readU64 (d + i) = y.readU64 (d + i) := by
    have e := at_d i (by omega)
    exact wd.r64 (by omega) (by omega)
  have skip (m : SvmState) (v i j : UInt64)
      (c : i.toNat + 8 ≤ 4096 ∧ j.toNat + 8 ≤ 4096 ∧ (j.toNat + 8 ≤ i.toNat ∨ i.toNat + 8 ≤ j.toNat)) :
      (m.writeU64 (d + i) v).readU64 (d + j) = m.readU64 (d + j) := other (by omega) c.1 c.2.1 c.2.2
  have skip8 (m : SvmState) (v : UInt8) (i j : UInt64)
      (c : i.toNat + 1 ≤ 4096 ∧ j.toNat + 8 ≤ 4096 ∧ (j.toNat + 8 ≤ i.toNat ∨ i.toNat + 1 ≤ j.toNat)) :
      (m.writeU8 (d + i) v).readU64 (d + j) = m.readU64 (d + j) := by
    have ei := at_d i (by omega)
    have ej := at_d j (by omega)
    exact (wrote8 m (p := d + i) (v := v)).r64 (by omega) (by omega)
  have skip16 (m : SvmState) (v : UInt16) (i j : UInt64)
      (c : i.toNat + 2 ≤ 4096 ∧ j.toNat + 8 ≤ 4096 ∧ (j.toNat + 8 ≤ i.toNat ∨ i.toNat + 2 ≤ j.toNat)) :
      (m.writeU16 (d + i) v).readU64 (d + j) = m.readU64 (d + j) := by
    have ei := at_d i (by omega)
    have ej := at_d j (by omega)
    have one : Wrote (d + i).toNat 2 m (m.writeU16 (d + i) v) := by
      have := more16 (p := d + i) (o := 0) (v := v) (n := 2) (Wrote.none _ _ m) (by decide) (by omega)
      rwa [UInt64.add_zero] at this
    exact one.r64 (by omega) (by omega)
  have still : Still s t := ⟨std.1.trans wy.2.1, std.2.trans wy.2.2⟩
  have e8 : d + Price.digest + 8 = d + (Price.digest + 8) := UInt64.add_assoc _ _ _
  refine ⟨wy.1.also (wd.wide (by omega) (by omega)), still, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  · rw [dig]
    have q8 : q + Ref.refDigest + 8 = q + (Ref.refDigest + 8) := UInt64.add_assoc _ _ _
    have q16 : q + Ref.refDigest + 16 = q + (Ref.refDigest + 16) := UInt64.add_assoc _ _ _
    simp only [digestAt, Prod.mk.injEq, q8, q16]
    exact ⟨old wy.1 _ (by decide), old wy.1 _ (by decide), old wy.1 _ (by decide)⟩
  all_goals
    rw [out _ (by decide), ← before, ← c12, ← c11, ← c10]
    simp (disch := decide) only [Price.price, Price.conf, Price.publishTime, Price.signedSlot, Price.emaPrice, Price.emaConf,
      Price.postedSlot, Price.obsSlot, Price.depthA, Price.depthB, Price.venueA, Price.venueB, Price.flags, skip, skip8,
      skip16, same]

/-- What `Publish` leaves in the price account `p` for the reference `q` it was given. -/
structure Shown (s t : SvmState) (p q : UInt64) : Prop where
  time : t.readU64 (p + Price.publishTime) = s.readU64 (q + Ref.refTime)
  digest : digestAt t (p + Price.digest) = digestAt s (q + Ref.refDigest)

/-- The unit of a price account or of a reference, as the program computes it from the stored byte. -/
def unitAt (s : SvmState) (p : UInt64) : UInt64 := ((s.readU8 p) ^^^ 128).toUInt64

/-- **What `Publish` shows.** After a successful `Publish` the price account belongs to the reference it
    was given, its time and digest are the ones of the reference, and either nothing above the stack
    changed or the account's unit is at least as fine as the reference's, price and confidence are the
    reference's times ten to the difference of the units, and the signed slot is the reference's.
    `Publish` checks no signature and no age: those are `Aggregate`'s. -/
theorem publish_shows {arr program : UInt64} {u : Unit} {s t : SvmState} (h : publish arr program s = .ok u t)
    (room : 1024 ≤ s.stackSp.toNat) (qarr : Account s arr) (qp : Account s program)
    (accounts : ∀ i ∈ [0, 8], Account s (accountAt s arr i)) (apart : Apart (dataAt s arr 0) (dataAt s arr 8)) :
    IsOf s program (accountAt s arr 8) mintRefSize mintRefMagic ∧ IsOf s program (accountAt s arr 0) priceSize priceDiscriminator ∧
      s.readU8 (dataAt s arr 8 + Ref.hasHistory) = 1 ∧ Shown s t (dataAt s arr 0) (dataAt s arr 8) ∧
      ((∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x) ∨
        (unitAt s (dataAt s arr 8 + Ref.refUnit) ≤ unitAt s (dataAt s arr 0 + Price.unit) ∧
          t.readU64 (dataAt s arr 0 + Price.price) = s.readU64 (dataAt s arr 8 + Ref.refPrice) *
            pow10 (unitAt s (dataAt s arr 0 + Price.unit) - unitAt s (dataAt s arr 8 + Ref.refUnit)) ∧
          t.readU64 (dataAt s arr 0 + Price.conf) = s.readU64 (dataAt s arr 8 + Ref.refConf) *
            pow10 (unitAt s (dataAt s arr 0 + Price.unit) - unitAt s (dataAt s arr 8 + Ref.refUnit)) ∧
          t.readU64 (dataAt s arr 0 + Price.signedSlot) = s.readU64 (dataAt s arr 8 + Ref.refSignedSlot) ∧
          ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
            x.toNat < (dataAt s arr 0).toNat ∨ (dataAt s arr 0).toNat + 304 ≤ x.toNat → t.mem x = s.mem x)) := by
  have q0 := accounts 0 (by simp)
  have q1 := accounts 8 (by simp)
  have acArr := qarr.acct
  unfold publish at h
  unfold acc at h
  have e0 : (8 * 0 : UInt64) = 0 := rfl
  have e1 : (8 * 1 : UInt64) = 8 := rfl
  rw [e0, e1] at h
  ld h; ld h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, x, wr_, h⟩ := next
  have := requireWritable_ok wr_
  subst x
  have next := bind_ok.mp h
  clear h
  obtain ⟨q, x1, mr, h⟩ := next
  obtain ⟨eq_, isq, f1⟩ := mintRefOf_ok mr (by omega)
  have next := bind_ok.mp h
  clear h
  obtain ⟨d, x2, po, h⟩ := next
  obtain ⟨ed, isd, f2⟩ := priceOf_ok po (by have := f1.room; omega)
  have f12 := f1.trans f2
  have eq_ : q = dataAt s arr 8 := eq_
  have ed : d = dataAt s arr 0 := ed
  have isq : IsOf s program (accountAt s arr 8) mintRefSize mintRefMagic := isq
  have isd : IsOf s program (accountAt s arr 0) priceSize priceDiscriminator := IsOf.back f1 q0 qp (by omega) isd
  subst q d
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, x, pk, h⟩ := next
  have := pubkeyEq_same pk
  subst x
  req sameRef h
  ld h; req history h
  have hist : s.readU8 (dataAt s arr 8 + Ref.hasHistory) = 1 :=
    (data8 f12 q1 (by decide)).symm.trans (beq_iff_eq.mp history)
  ld h; ld h; req finer h; ld h; req domain h
  have next := bind_ok.mp h
  clear h
  obtain ⟨equal, x, dg, h⟩ := next
  have := digestSame dg
  subst x
  have pd : Acct x2 (dataAt s arr 0) := q0.data.step f12
  have pq : Acct x2 (dataAt s arr 8) := q1.data.step f12
  have keep : ∀ y : UInt64, s.stackSp.toNat ≤ y.toNat → x2.mem y = s.mem y := fun y hy => f12.mem y hy (Or.inr (by omega))
  have shown {factor : UInt64} (sh : showReference (dataAt s arr 0) (dataAt s arr 8) factor x2 = .ok u t) :
      Shown s t (dataAt s arr 0) (dataAt s arr 8) ∧
          t.readU64 (dataAt s arr 0 + Price.price) = s.readU64 (dataAt s arr 8 + Ref.refPrice) * factor ∧
          t.readU64 (dataAt s arr 0 + Price.conf) = s.readU64 (dataAt s arr 8 + Ref.refConf) * factor ∧
          t.readU64 (dataAt s arr 0 + Price.signedSlot) = s.readU64 (dataAt s arr 8 + Ref.refSignedSlot) ∧
          ∀ y : UInt64, s.stackSp.toNat ≤ y.toNat →
            y.toNat < (dataAt s arr 0).toNat ∨ (dataAt s arr 0).toNat + 304 ≤ y.toNat → t.mem y = s.mem y := by
    obtain ⟨w, -, price, conf, time, signed, dig⟩ := showReference_ok sh pd pq apart
    have word' (o : UInt64) (l : o.toNat ≤ 4096) := data64 f12 q1 l
    have digs : digestAt x2 (dataAt s arr 8 + Ref.refDigest) = digestAt s (dataAt s arr 8 + Ref.refDigest) := by
      have e8 (y : UInt64) : y + Ref.refDigest + 8 = y + (Ref.refDigest + 8) := UInt64.add_assoc _ _ _
      have e16 (y : UInt64) : y + Ref.refDigest + 16 = y + (Ref.refDigest + 16) := UInt64.add_assoc _ _ _
      simp only [digestAt, Prod.mk.injEq, e8, e16]
      exact ⟨word' _ (by decide), word' _ (by decide), word' _ (by decide)⟩
    exact ⟨⟨time.trans (word' _ (by decide)), dig.trans digs⟩, price.trans (by rw [word' _ (by decide)]),
      conf.trans (by rw [word' _ (by decide)]), signed.trans (word' _ (by decide)),
      fun y hy o => (w.mem y o).trans (keep y hy)⟩
  refine ⟨isq, isd, hist, ?_⟩
  have own : ((x2.readU8 (dataAt s arr 0 + Price.unit)) ^^^ 128).toUInt64 = unitAt s (dataAt s arr 0 + Price.unit) := by
    unfold unitAt
    rw [data8 f12 q0 (by decide)]
  have of_ : ((x2.readU8 (dataAt s arr 8 + Ref.refUnit)) ^^^ 128).toUInt64 = unitAt s (dataAt s arr 8 + Ref.refUnit) := by
    unfold unitAt
    rw [data8 f12 q1 (by decide)]
  simp only [dataAt, accountAt] at own of_
  rw [own, of_] at h
  rw [own, of_] at finer
  have fits : unitAt s (dataAt s arr 8 + Ref.refUnit) ≤ unitAt s (dataAt s arr 0 + Price.unit) := of_decide_eq_true finer
  split at h
  · next same_ =>
    ld h; ld h
    split at h
    · next times =>
      obtain ⟨-, et⟩ := pure_ok.mp h
      subst t
      have digests : digestAt x2 (dataAt s arr 0 + Price.digest) = digestAt x2 (dataAt s arr 8 + Ref.refDigest) := by
        rw [same_] at dg
        exact (digestEq_ok dg).2 rfl
      have eqTime := beq_iff_eq.mp times
      have e8 (y : UInt64) : y + Ref.refDigest + 8 = y + (Ref.refDigest + 8) := UInt64.add_assoc _ _ _
      have e16 (y : UInt64) : y + Ref.refDigest + 16 = y + (Ref.refDigest + 16) := UInt64.add_assoc _ _ _
      refine ⟨⟨eqTime.trans (data64 f12 q1 (by decide)), digests.trans ?_⟩, .inl keep⟩
      simp only [digestAt, Prod.mk.injEq, e8, e16]
      exact ⟨data64 f12 q1 (by decide), data64 f12 q1 (by decide), data64 f12 q1 (by decide)⟩
    · exact ⟨(shown h).1, .inr ⟨fits, (shown h).2⟩⟩
  · exact ⟨(shown h).1, .inr ⟨fits, (shown h).2⟩⟩

end PerpUpG0003.FeedHandlers
