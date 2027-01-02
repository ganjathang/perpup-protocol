/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The terms of the offer at the end of the curve. The Curve hands the leverage and the price account of its record to the Verifier,
  and the Verifier accepts a graduation only with a market that has the margins of this leverage, with this price account, and with
  a matcher whose ceiling is the number in the market's record.
-/
import PerpUpG0004.VerifierReads
import PerpUpG0004.EntryProofs
import PerpUpG0004.ReservationProofs
import PerpUpG0004.Curve.Finalize

set_option autoImplicit false

namespace PerpUpG0004.VerifierTerms

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Verifier PerpUpG0004.VerifierReads

/-- **What `checkMarketTerms` accepts**: a leverage of 2 or 3 in the instruction data, and a market with the margins that the policy
    has for it. -/
theorem market_margins {m data : UInt64} {u : Unit} {s t : SvmState} (h : checkMarketTerms m data s = .ok u t) :
    (s.readU8 (data + Dat.leverage) = 2 ∨ s.readU8 (data + Dat.leverage) = 3) ∧
      s.readU64 (m + Mkt.imBps) = Policy.marketImBps (s.readU8 (data + Dat.leverage)).toUInt64 ∧
      s.readU64 (m + Mkt.mmBps) = Policy.marketMmBps (s.readU8 (data + Dat.leverage)).toUInt64 := by
  unfold checkMarketTerms at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨e1, x1⟩ := load8_ok.mp h1
  rw [x1] at h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  obtain ⟨c, x2⟩ := require_ok.mp h2
  rw [x2, e1] at h
  rw [e1] at c
  obtain ⟨_, _, h3, h⟩ := bind_ok.mp h; rw [reads h3] at h
  obtain ⟨_, _, h4, h⟩ := bind_ok.mp h; rw [reads h4] at h
  obtain ⟨_, _, h5, h⟩ := bind_ok.mp h; rw [reads h5] at h
  obtain ⟨_, _, h6, h⟩ := bind_ok.mp h; rw [reads h6] at h
  obtain ⟨_, _, h7, h⟩ := bind_ok.mp h; rw [reads h7] at h
  obtain ⟨_, _, h8, h⟩ := bind_ok.mp h; rw [reads h8] at h
  obtain ⟨_, _, h9, h⟩ := bind_ok.mp h; rw [reads h9] at h
  obtain ⟨_, _, h10, h⟩ := bind_ok.mp h; rw [reads h10] at h h10
  obtain ⟨_, _, h11, h⟩ := bind_ok.mp h
  refine ⟨?_, same_word h10, same_word h11⟩
  simp only [Bool.or_eq_true, beq_iff_eq] at c
  exact c.imp (fun q => UInt8.toNat_inj.mp ((UInt8.toNat_toUInt64 _).symm.trans (congrArg UInt64.toNat q)))
    (fun q => UInt8.toNat_inj.mp ((UInt8.toNat_toUInt64 _).symm.trans (congrArg UInt64.toNat q)))

/-- The margins are 5,000 and 2,500 basis points for a leverage of 2, and 3,334 and 1,667 for 3. -/
theorem margins_of (l : UInt64) (h : l = 2 ∨ l = 3) :
    Policy.marketImBps l = (if l = 2 then 5000 else 3334) ∧ Policy.marketMmBps l = (if l = 2 then 2500 else 1667) := by
  rcases h with rfl | rfl <;> decide

/-- The checks of the market's side, in the state in which they run. -/
theorem side_same {arr r data values q : UInt64} {u : Unit} {e t : SvmState} (h : checkMarketSide arr r data values q e = .ok u t) :
    let leverage := e.readU8 (data + Dat.leverage)
    let market := e.readU64 (arr + 8 * 5) + 88
    (leverage = 2 ∨ leverage = 3) ∧
      e.readU64 (market + Mkt.imBps) = Policy.marketImBps leverage.toUInt64 ∧
      e.readU64 (market + Mkt.mmBps) = Policy.marketMmBps leverage.toUInt64 ∧
      e.readU64 (e.readU64 (arr + 8 * 7) + 88 + Mtx.maxOi) = e.readU64 (market + Mkt.maxOi) := by
  unfold checkMarketSide at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h; rw [reads h1] at h
  obtain ⟨m, _, h2, h⟩ := bind_ok.mp h
  have e2 := (data_read h2).1
  rw [reads h2] at h
  obtain ⟨_, _, h3, h⟩ := bind_ok.mp h; rw [reads h3] at h
  obtain ⟨_, _, h4, h⟩ := bind_ok.mp h; rw [reads h4] at h
  obtain ⟨_, _, h5, h⟩ := bind_ok.mp h
  obtain ⟨which, im, mm⟩ := market_margins h5
  rw [reads h5] at h
  obtain ⟨_, _, h6, h⟩ := bind_ok.mp h; rw [reads h6] at h
  obtain ⟨_, _, h7, h⟩ := bind_ok.mp h; rw [reads h7] at h
  obtain ⟨_, _, h8, h⟩ := bind_ok.mp h; rw [reads h8] at h
  obtain ⟨_, _, h9, h⟩ := bind_ok.mp h; rw [reads h9] at h
  obtain ⟨_, _, h10, h⟩ := bind_ok.mp h; rw [reads h10] at h
  obtain ⟨_, _, h11, h⟩ := bind_ok.mp h; rw [reads h11] at h
  obtain ⟨_, _, h12, h⟩ := bind_ok.mp h; rw [reads h12] at h
  obtain ⟨_, _, h13, h⟩ := bind_ok.mp h; rw [reads h13] at h
  obtain ⟨_, _, h14, h⟩ := bind_ok.mp h; rw [reads h14] at h
  obtain ⟨_, _, h15, h⟩ := bind_ok.mp h; rw [reads h15] at h
  obtain ⟨_, _, h16, h⟩ := bind_ok.mp h; rw [reads h16] at h
  obtain ⟨_, _, h17, h⟩ := bind_ok.mp h; rw [reads h17] at h
  obtain ⟨_, _, h18, h⟩ := bind_ok.mp h; rw [reads h18] at h
  obtain ⟨_, _, h19, h⟩ := bind_ok.mp h; rw [reads h19] at h
  obtain ⟨_, _, h20, h⟩ := bind_ok.mp h; rw [reads h20] at h
  obtain ⟨_, _, h21, h⟩ := bind_ok.mp h; rw [reads h21] at h
  obtain ⟨c, _, h22, h⟩ := bind_ok.mp h
  have e3 := (data_read h22).1
  rw [reads h22] at h
  obtain ⟨most, _, h23, h⟩ := bind_ok.mp h
  obtain ⟨e4, x4⟩ := load64_ok.mp h23
  rw [x4] at h
  have same := same_word h
  rw [e2] at im mm
  rw [e3, e4, e2] at same
  exact ⟨which, im, mm, same⟩

/-- The price account that the evidence check reads is the one that the data name. -/
theorem evidence_named {arr r data clock out : UInt64} {v : UInt64} {e f : SvmState}
    (h : checkEvidence arr r data clock out e = .ok v f) :
    readPubkey e (e.readU64 (arr + 8 * 1) + 8) = readPubkey e (data + Dat.priceKey) := by
  unfold checkEvidence at h
  obtain ⟨k, _, h1, h⟩ := bind_ok.mp h
  have e1 : k = e.readU64 (arr + 8 * 1) + 8 := by
    obtain ⟨_, _, k1, k2⟩ := bind_ok.mp h1
    rw [(pure_ok.mp k2).1, (acc_read k1).1]; rfl
  rw [reads h1] at h
  obtain ⟨_, _, h2, -⟩ := bind_ok.mp h
  unfold requireSame at h2
  obtain ⟨_, _, k1, k2⟩ := bind_ok.mp h2
  have same := (GraduationProofs.equal_ok k1 k2).1
  rwa [e1] at same

/-- The price account at the entry is the one that the data name. -/
theorem price_same {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : assertGraduation arr data program s = .ok u t)
    (deep : 3000 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < 2 ^ 63)
    (list : s.stackSp.toNat ≤ arr.toNat ∧ arr.toNat + 104 ≤ 2 ^ 63) (at_ : s.stackSp.toNat ≤ data.toNat ∧ data.toNat + 281 ≤ 2 ^ 63)
    (account : ∀ i : UInt64, i = 1 ∨ i = 5 ∨ i = 7 →
      s.stackSp.toNat ≤ (s.readU64 (arr + 8 * i)).toNat ∧ (s.readU64 (arr + 8 * i)).toNat + 1000 ≤ 2 ^ 63) :
    readPubkey s (s.readU64 (arr + 8 * 1) + 8) = readPubkey s (data + Dat.priceKey) := by
  obtain ⟨_, _, _, _, C⟩ := graduation_checks h deep top
  have slot {e : SvmState} (w : Went 3000 s e) (i : UInt64) (l : i.toNat < 13) : e.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := by
    have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have e2 : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by rw [plus (by omega), e1]
    exact w.r64 (by omega) (by omega)
  obtain ⟨_, _, _, _, e, _, w, h⟩ := C.evidence
  have same := evidence_named h
  have := account 1 (.inl rfl)
  have a : (s.readU64 (arr + 8 * 1) + 8).toNat = (s.readU64 (arr + 8 * 1)).toNat + 8 := plus (show (s.readU64 (arr + 8 * 1)).toNat + 8 < _ by omega)
  have b : (data + Dat.priceKey).toNat = data.toNat + 239 := plus (show data.toNat + 239 < _ by omega)
  rwa [slot w 1 (by decide), w.key (by omega) (by omega), w.key (by omega) (by omega)] at same

/-- **One ceiling, the leverage and the price account.** If the Verifier accepts a graduation, the instruction data have a leverage
    of 2 or 3 and the market, account 5, the margins of it; the ceiling of the matcher account, 7, is the one in the market's
    record; and the price account, 1, is the one that the data name, by its whole address. The premises say that the list, the
    data and the three accounts lie above the stack in use, where the loader puts them. -/
theorem graduation_same {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : assertGraduation arr data program s = .ok u t)
    (deep : 3000 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < 2 ^ 63)
    (list : s.stackSp.toNat ≤ arr.toNat ∧ arr.toNat + 104 ≤ 2 ^ 63) (at_ : s.stackSp.toNat ≤ data.toNat ∧ data.toNat + 281 ≤ 2 ^ 63)
    (account : ∀ i : UInt64, i = 1 ∨ i = 5 ∨ i = 7 →
      s.stackSp.toNat ≤ (s.readU64 (arr + 8 * i)).toNat ∧ (s.readU64 (arr + 8 * i)).toNat + 1000 ≤ 2 ^ 63) :
    let leverage := s.readU8 (data + Dat.leverage)
    let market := s.readU64 (arr + 8 * 5) + 88
    (leverage = 2 ∨ leverage = 3) ∧
      s.readU64 (market + Mkt.imBps) = Policy.marketImBps leverage.toUInt64 ∧
      s.readU64 (market + Mkt.mmBps) = Policy.marketMmBps leverage.toUInt64 ∧
      s.readU64 (s.readU64 (arr + 8 * 7) + 88 + Mtx.maxOi) = s.readU64 (market + Mkt.maxOi) ∧
      readPubkey s (s.readU64 (arr + 8 * 1) + 8) = readPubkey s (data + Dat.priceKey) := by
  intro leverage market
  have named := price_same h deep top list at_ account
  obtain ⟨_, _, _, _, C⟩ := graduation_checks h deep top
  have slot {e : SvmState} (w : Went 3000 s e) (i : UInt64) (l : i.toNat < 13) : e.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := by
    have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have e2 : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by rw [plus (by omega), e1]
    exact w.r64 (by omega) (by omega)
  have start (i : UInt64) (l : i = 1 ∨ i = 5 ∨ i = 7) :
      (s.readU64 (arr + 8 * i) + 88).toNat = (s.readU64 (arr + 8 * i)).toNat + 88 := by
    have := account i l
    exact plus (show (s.readU64 (arr + 8 * i)).toNat + 88 < _ by omega)
  obtain ⟨r, values, q, e, w, h⟩ := C.market
  have byte : e.readU8 (data + Dat.leverage) = leverage := by
    have b : (data + Dat.leverage).toNat = data.toNat + 238 := plus (show data.toNat + 238 < _ by omega)
    exact w.mem _ (by omega)
  have word (i : UInt64) (l : i = 1 ∨ i = 5 ∨ i = 7) {o : UInt64} (lo : o.toNat ≤ 800) :
      e.readU64 (s.readU64 (arr + 8 * i) + 88 + o) = s.readU64 (s.readU64 (arr + 8 * i) + 88 + o) := by
    have a := start i l
    have := account i l
    have : (s.readU64 (arr + 8 * i) + 88 + o).toNat = (s.readU64 (arr + 8 * i)).toNat + 88 + o.toNat := by rw [plus (by omega), a]
    exact w.r64 (by omega) (by omega)
  obtain ⟨which, im, mm, same⟩ := side_same h
  rw [byte] at which
  rw [byte, slot w 5 (by decide), word 5 (by simp) (by decide)] at im mm
  rw [slot w 5 (by decide), slot w 7 (by decide), word 5 (by simp) (by decide), word 7 (by simp) (by decide)] at same
  exact ⟨which, im, mm, same, named⟩

/-! ### What the Curve hands over -/

/-- The copy of the tail writes behind the terms. -/
theorem copy_wrote {dst src n : UInt64} (fits : dst.toNat + 256 < 2 ^ 64) : ∀ (k : Nat) (i : UInt64) (u : Unit) (s t : SvmState),
    n.toNat - i.toNat = k → Curve.copyBytes dst src i n s = .ok u t → Wrote dst.toNat 256 s t := by
  intro k
  induction k with
  | zero =>
    intro i u s t e h
    unfold Curve.copyBytes at h
    split at h
    · rename_i l; have : i.toNat < n.toNat := l; omega
    · rw [(pure_ok.mp h).2]; exact ⟨fun _ _ => rfl, rfl, rfl⟩
  | succ k ih =>
    intro i u s t e h
    unfold Curve.copyBytes at h
    split at h
    · rename_i l
      have l' : i.toNat < n.toNat := l
      obtain ⟨b, _, h1, h⟩ := bind_ok.mp h
      rw [(load8_ok.mp h1).2] at h
      obtain ⟨_, v, h2, h⟩ := bind_ok.mp h
      have top := n.toBitVec.isLt
      have next : (i + 1).toNat = i.toNat + 1 := plus (show i.toNat + 1 < _ by have : n.toNat < 2 ^ 64 := top; omega)
      have low : (i &&& 255).toNat ≤ 255 := by rw [UInt64.toNat_and]; exact Nat.and_le_right
      refine Wrote.also ?_ (ih (i + 1) u v t (by omega) h)
      rw [store8_ok.mp h2]
      exact in8 (by omega) (by omega)
    · rw [(pure_ok.mp h).2]; exact ⟨fun _ _ => rfl, rfl, rfl⟩

theorem read16_same {s t : SvmState} {p : UInt64} (k : p.toNat + 2 ≤ 2 ^ 64)
    (h : ∀ a : UInt64, p.toNat ≤ a.toNat → a.toNat < p.toNat + 2 → t.mem a = s.mem a) : t.readU16 p = s.readU16 p := by
  have e : (p + 1).toNat = p.toNat + 1 := plus (show p.toNat + 1 < _ by omega)
  simp only [SvmState.readU16, h p (by omega) (by omega), h (p + 1) (by omega) (by omega)]

/-- A copied address is written where it is copied to, and nowhere else. -/
theorem copy_there {dst src : UInt64} {u : Unit} {s t : SvmState} (h : pubkeyCopy dst src s = .ok u t) (fits : dst.toNat + 32 < 2 ^ 64) :
    Wrote dst.toNat 32 s t :=
  CallFrame.copy_wrote (p := dst) (o := 0) (by rw [UInt64.add_zero]; exact h) (by decide) fits

/-- The data up to the leverage lie in the block; the leverage, the price account and the tail of bumps follow. The trading fee and
    the target stand there by then as the record has them. -/
theorem data_cut {arr data out : UInt64} {u : Unit} {s t : SvmState} (h : Curve.graduationData arr data out s = .ok u t)
    (room : out.toNat + 1000 ≤ (s.readU64 (arr + 8 * 0)).toNat) (top : (s.readU64 (arr + 8 * 0)).toNat + 1000 < 2 ^ 64) :
    ∃ y : SvmState, Wrote out.toNat 527 s y ∧
      y.readU16 (out + Dat.tradingFeeBps) = s.readU16 (s.readU64 (arr + 8 * 0) + 88 + Curve.Crv.tradingFeeBps) ∧
      y.readU64 (out + Dat.target) = s.readU64 (s.readU64 (arr + 8 * 0) + 88 + Curve.Crv.target) ∧ (do
      storeU8 out 238 (← loadU8 (s.readU64 (arr + 8 * 0) + 88) Curve.Crv.leverage)
      pubkeyCopy (out + 239) (s.readU64 (arr + 8 * 0) + 88 + Curve.Crv.priceKey)
      Curve.copyBytes (out + 271) (data + 18) 0 (← loadU8 data 17).toUInt64 : SolanaM Unit) y = .ok u t := by
  unfold Curve.graduationData at h
  obtain ⟨a, _, h0, h⟩ := bind_ok.mp h
  obtain ⟨ea, x0⟩ := load64_ok.mp (show loadU64 arr (8 * 0) s = _ from h0)
  rw [x0] at h
  have ed : AccountView.dataPtr a = s.readU64 (arr + 8 * 0) + 88 := by rw [ea]; rfl
  rw [ed] at h
  have w0 : Wrote out.toNat 527 s s := ⟨fun _ _ => rfl, rfl, rfl⟩
  have w64 {x : SvmState} {o v : UInt64} (l : o.toNat + 8 ≤ 527) : Wrote out.toNat 527 x (x.writeU64 (out + o) v) := in64 l (by omega)
  have w16 {x : SvmState} {o : UInt64} {v : UInt16} (l : o.toNat + 2 ≤ 527) : Wrote out.toNat 527 x (x.writeU16 (out + o) v) := GraduationMoney.in16 l (by omega)
  have w8 {x : SvmState} {o : UInt64} {v : UInt8} (l : o.toNat + 1 ≤ 527) : Wrote out.toNat 527 x (x.writeU8 (out + o) v) := in8 l (by omega)
  haveI : Reads (Curve.keyAt arr 0) := by only_reads [Curve.keyAt, Curve.acc]
  have key_part {x y : SvmState} {u : Unit} {src : UInt64} (o : UInt64) (l : o.toNat + 32 ≤ 527) (_ : o.toNat ≤ 527)
      (k : pubkeyCopy (out + o) src x = .ok u y) : Wrote out.toNat 527 x y := by
    exact CallFrame.copy_wrote k l (by omega)
  have w := w0
  obtain ⟨_, y1, k1, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  have w := w.also (u := y1) (by rw [store8_ok.mp k1]; exact w8 (by decide))
  obtain ⟨_, y2, k2, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  obtain rfl := Reads.same _ _ _ k2
  obtain ⟨_, y3, k3, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  have w := w.also (u := y3) (by rw [store64_ok.mp k3]; exact w64 (by decide))
  obtain ⟨_, y4, k4, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  obtain rfl := Reads.same _ _ _ k4
  obtain ⟨_, y5, k5, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  have w := w.also (u := y5) (by rw [store64_ok.mp k5]; exact w64 (by decide))
  obtain ⟨_, y6, k6, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  obtain rfl := Reads.same _ _ _ k6
  obtain ⟨_, y7, k7, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  have w := w.also (u := y7) (by rw [store64_ok.mp k7]; exact w64 (by decide))
  obtain ⟨_, y8, k8, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  have w := w.also (key_part 25 (by decide) (by decide) k8)
  obtain ⟨_, y9, k9, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  obtain rfl := Reads.same _ _ _ k9
  obtain ⟨_, y10, k10, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  have w := w.also (key_part 57 (by decide) (by decide) k10)
  obtain ⟨_, y11, k11, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  have w := w.also (key_part 89 (by decide) (by decide) k11)
  obtain ⟨_, y12, k12, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  obtain rfl := Reads.same _ _ _ k12
  obtain ⟨_, y13, k13, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  have w := w.also (u := y13) (by rw [GraduationMoney.store16_ok.mp k13]; exact w16 (by decide))
  obtain ⟨_, y14, k14, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  obtain rfl := Reads.same _ _ _ k14
  have record {o : UInt64} (l : o.toNat ≤ 800) : (s.readU64 (arr + 8 * 0) + 88 + o).toNat = (s.readU64 (arr + 8 * 0)).toNat + 88 + o.toNat := by
    have e : (s.readU64 (arr + 8 * 0) + 88).toNat = (s.readU64 (arr + 8 * 0)).toNat + 88 := plus (show (s.readU64 (arr + 8 * 0)).toNat + 88 < _ by omega)
    rw [plus (by omega), e]
  have at_ (o : UInt64) (l : o.toNat ≤ 527) : (out + o).toNat = out.toNat + o.toNat := plus (by omega)
  have n125 : (125 : UInt64).toNat = 125 := rfl
  have n157 : (157 : UInt64).toNat = 157 := rfl
  have n189 : (189 : UInt64).toNat = 189 := rfl
  have n221 : (221 : UInt64).toNat = 221 := rfl
  have n229 : (229 : UInt64).toNat = 229 := rfl
  have n230 : (230 : UInt64).toNat = 230 := rfl
  obtain ⟨_, y15, k15, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  have fee : y15.readU16 (out + Dat.tradingFeeBps) = s.readU16 (s.readU64 (arr + 8 * 0) + 88 + Curve.Crv.tradingFeeBps) := by
    rw [GraduationMoney.store16_ok.mp k15]
    refine (readU16_writeU16_same ..).trans ((load16_ok.mp k14).1.trans (read16_same ?_ fun x l r => w.mem x (.inr ?_)))
    · have := record (o := Curve.Crv.tradingFeeBps) (by decide)
      have : Curve.Crv.tradingFeeBps.toNat = 216 := rfl
      omega
    · have := record (o := Curve.Crv.tradingFeeBps) (by decide)
      omega
  have w := w.also (u := y15) (by rw [GraduationMoney.store16_ok.mp k15]; exact w16 (by decide))
  obtain ⟨_, y16, k16, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  have w := w.also (key_part 125 (by decide) (by decide) k16)
  have a125 := at_ 125 (by decide)
  have v : Wrote (out.toNat + 125) 113 y15 y16 := (copy_there k16 (by omega)).wide (by omega) (by omega)
  obtain ⟨_, y17, k17, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  have w := w.also (key_part 157 (by decide) (by decide) k17)
  have a157 := at_ 157 (by decide)
  have v := v.also ((copy_there k17 (by omega)).wide (by omega) (by omega))
  obtain ⟨_, y18, k18, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  have w := w.also (key_part 189 (by decide) (by decide) k18)
  have a189 := at_ 189 (by decide)
  have v := v.also ((copy_there k18 (by omega)).wide (by omega) (by omega))
  obtain ⟨_, y19, k19, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  obtain rfl := Reads.same _ _ _ k19
  obtain ⟨_, y20, k20, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  have a221 := at_ 221 (by decide)
  have v := v.also (u := y20) (by rw [store64_ok.mp k20]; exact (wrote64 _ (by omega)).wide (by omega) (by omega))
  have w := w.also (u := y20) (by rw [store64_ok.mp k20]; exact w64 (by decide))
  obtain ⟨_, y21, k21, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  obtain rfl := Reads.same _ _ _ k21
  obtain ⟨_, y22, k22, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  have a229 := at_ 229 (by decide)
  have v := v.also (u := y22) (by rw [store8_ok.mp k22]; exact (wrote8 _).wide (by omega) (by omega))
  have w := w.also (u := y22) (by rw [store8_ok.mp k22]; exact w8 (by decide))
  obtain ⟨_, y23, k23, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  obtain rfl := Reads.same _ _ _ k23
  obtain ⟨_, y24, k24, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  have a230 := at_ 230 (by decide)
  have v := v.also (u := y24) (by rw [store64_ok.mp k24]; exact (wrote64 _ (by omega)).wide (by omega) (by omega))
  have target : y24.readU64 (out + Dat.target) = s.readU64 (s.readU64 (arr + 8 * 0) + 88 + Curve.Crv.target) := by
    rw [store64_ok.mp k24]
    have := record (o := Curve.Crv.target) (by decide)
    have : Curve.Crv.target.toNat = 176 := rfl
    exact (SvmState.readU64_writeU64_same ..).trans ((load64_ok.mp k23).1.trans (w.r64 (.inr (by omega)) (by omega)))
  have w := w.also (u := y24) (by rw [store64_ok.mp k24]; exact w64 (by decide))
  have a123 : (out + Dat.tradingFeeBps).toNat = out.toNat + 123 := at_ 123 (by decide)
  exact ⟨_, w, (read16_same (by omega) fun x _ r => v.mem x (.inl (by omega))).trans fee, target, h⟩

/-- **The data for the Verifier have the record's leverage and price account.** `out` is the block of the instruction data below the
    curve account, which is account 0. -/
theorem data_terms {arr data out : UInt64} {u : Unit} {s t : SvmState} (h : Curve.graduationData arr data out s = .ok u t)
    (room : out.toNat + 1000 ≤ (s.readU64 (arr + 8 * 0)).toNat) (top : (s.readU64 (arr + 8 * 0)).toNat + 1000 < 2 ^ 64) :
    let c := s.readU64 (arr + 8 * 0) + 88
    t.readU8 (out + Dat.leverage) = s.readU8 (c + Curve.Crv.leverage) ∧
      readPubkey t (out + Dat.priceKey) = readPubkey s (c + Curve.Crv.priceKey) := by
  intro c
  have ec : c.toNat = (s.readU64 (arr + 8 * 0)).toNat + 88 := plus (show (s.readU64 (arr + 8 * 0)).toNat + 88 < _ by omega)
  obtain ⟨y, w, -, -, g⟩ := data_cut h room top
  clear h
  have h : (do
      storeU8 out 238 (← loadU8 c Curve.Crv.leverage)
      pubkeyCopy (out + 239) (c + Curve.Crv.priceKey)
      Curve.copyBytes (out + 271) (data + 18) 0 (← loadU8 data 17).toUInt64 : SolanaM Unit) y = .ok u t := g
  clear g
  have w8 {x : SvmState} {o : UInt64} {v : UInt8} (l : o.toNat + 1 ≤ 527) : Wrote out.toNat 527 x (x.writeU8 (out + o) v) := in8 l (by omega)
  have at_ (o : UInt64) (l : o.toNat ≤ 527) : (out + o).toNat = out.toNat + o.toNat := plus (by omega)
  obtain ⟨b, z, hb, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  obtain ⟨eb, rfl⟩ := load8_ok.mp hb
  obtain ⟨_, z1, h1, h⟩ := bind_ok.mp h
  have e1 := store8_ok.mp h1
  obtain ⟨_, z2, h2, h⟩ := bind_ok.mp h
  obtain ⟨n, z3, h3, g⟩ := bind_ok.mp h
  clear h; have h := g; clear g
  obtain rfl := Reads.same _ _ _ h3
  have tail := copy_wrote (by rw [at_ 271 (by decide)]; show out.toNat + 271 + 256 < _; omega) _ _ _ _ _ rfl h
  rw [at_ 271 (by decide)] at tail
  have a238 : (out + Dat.leverage).toNat = out.toNat + 238 := at_ 238 (by decide)
  have a239 : (out + Dat.priceKey).toNat = out.toNat + 239 := at_ 239 (by decide)
  have cl : (c + Curve.Crv.leverage).toNat = c.toNat + 648 := plus (show c.toNat + 648 < _ by omega)
  have ck : (c + Curve.Crv.priceKey).toNat = c.toNat + 656 := plus (show c.toNat + 656 < _ by omega)
  have n238 : (238 : UInt64).toNat = 238 := rfl
  have n239 : (239 : UInt64).toNat = 239 := rfl
  have n271 : (271 : UInt64).toNat = 271 := rfl
  have low : (out + Dat.priceKey).toNat + 32 < 2 ^ 64 := by omega
  have high : (c + Curve.Crv.priceKey).toNat + 32 < 2 ^ 64 := by omega
  have apart : (out + Dat.priceKey).toNat + 32 ≤ (c + Curve.Crv.priceKey).toNat ∨
      (c + Curve.Crv.priceKey).toNat + 32 ≤ (out + Dat.priceKey).toNat := by omega
  have copy := (ReservationProofs.copy_words h2 low high apart).2.2.2.2
  have key := ReservationProofs.copy_key h2 low high apart
  rw [a239] at copy
  have w1 := w.also (u := z1) (by rw [e1]; exact w8 (by decide))
  constructor
  · show t.mem (out + Dat.leverage) = _
    rw [tail.mem _ (by omega), copy.mem _ (by omega), e1]
    show (SvmState.writeU8 _ (out + 238) b).mem (out + 238) = _
    rw [show ∀ x : SvmState, (x.writeU8 (out + 238) b).mem (out + 238) = b from fun x => by simp [SvmState.writeU8], eb]
    exact w.mem _ (by omega)
  · refine (key_same (by omega) fun x l r => tail.mem x (by omega)).trans (key.trans ?_)
    exact key_same (by omega) fun x l r => w1.mem x (by omega)

/-- **They have the record's trading fee and target too**, which the Verifier compares with the market and with the depth that a
    trade of the opener needs. The same premises as for `data_terms`. -/
theorem data_fee_target {arr data out : UInt64} {u : Unit} {s t : SvmState} (h : Curve.graduationData arr data out s = .ok u t)
    (room : out.toNat + 1000 ≤ (s.readU64 (arr + 8 * 0)).toNat) (top : (s.readU64 (arr + 8 * 0)).toNat + 1000 < 2 ^ 64) :
    let c := s.readU64 (arr + 8 * 0) + 88
    t.readU16 (out + Dat.tradingFeeBps) = s.readU16 (c + Curve.Crv.tradingFeeBps) ∧
      t.readU64 (out + Dat.target) = s.readU64 (c + Curve.Crv.target) := by
  intro c
  obtain ⟨y, -, fee, target, g⟩ := data_cut h room top
  clear h
  have at_ (o : UInt64) (l : o.toNat ≤ 527) : (out + o).toNat = out.toNat + o.toNat := plus (by omega)
  have a123 : (out + Dat.tradingFeeBps).toNat = out.toNat + 123 := at_ 123 (by decide)
  have a230 : (out + Dat.target).toNat = out.toNat + 230 := at_ 230 (by decide)
  have a238 : (out + 238).toNat = out.toNat + 238 := at_ 238 (by decide)
  have a239 : (out + 239).toNat = out.toNat + 239 := at_ 239 (by decide)
  have a271 : (out + 271).toNat = out.toNat + 271 := at_ 271 (by decide)
  obtain ⟨b, z, hb, h⟩ := bind_ok.mp g
  clear g
  obtain ⟨-, rfl⟩ := load8_ok.mp hb
  obtain ⟨_, z1, h1, g⟩ := bind_ok.mp h
  clear h
  have v : Wrote (out.toNat + 238) 289 z z1 := by
    rw [store8_ok.mp h1]
    exact (wrote8 _).wide (by omega) (by omega)
  obtain ⟨_, z2, h2, h⟩ := bind_ok.mp g
  clear g
  have v := v.also ((copy_there h2 (by omega)).wide (by omega) (by omega))
  obtain ⟨n, z3, h3, g⟩ := bind_ok.mp h
  clear h
  obtain rfl := Reads.same _ _ _ h3
  have v := v.also ((copy_wrote (by omega) _ _ _ _ _ rfl g).wide (by omega) (by omega))
  exact ⟨(read16_same (by omega) fun x _ r => v.mem x (.inl (by omega))).trans fee, (v.r64 (.inl (by omega)) (by omega)).trans target⟩

end PerpUpG0004.VerifierTerms
