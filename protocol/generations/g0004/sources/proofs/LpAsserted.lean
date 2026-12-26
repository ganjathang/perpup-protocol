/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  `AssertPortfolio` in the words of Core's own audit. An accepted run has read a portfolio and a market of the release's DEX,
  the market with the signed number, and the portfolio's only position in that market, or found that there is none. Each selected
  condition holds of them, and the contracts of the position are counted as Core counts them (`contracts`).

  This is about the state in which the instruction runs. What a trade between two such runs did to other accounts, at which price
  it was filled, and what a condition says that was not selected, is not said here.
-/
import PerpUpG0004.LpFounded
import PerpUpG0004.MarketClosing
import Percolator.Core.Proofs.Words

set_option autoImplicit false

namespace PerpUpG0004.LpAsserted

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.MarketClosing (Handed)
open PerpUpG0004.LpCohortCalls (coreProgram)
open PerpUpG0004.LpFounded (dex)
open Percolator (Rec.Market Rec.Portfolio Rec.Leg SIDE_LONG)
open Percolator.Core.Audit (positionIn noPosition sideUnits sideContracts)
open Percolator.Core.Audit.Positions (contracts)

/-! ### What is said -/

/-- The mask of the instruction's data has this bit. -/
def Selected (s : SvmState) (data bit : UInt64) : Prop := (s.readU8 (data + Said.mask)).toUInt64 &&& bit ≠ 0

/-- `d` is the data of the account `x`, as long as the account says. -/
def Shown (d : ByteArray) (s : SvmState) (x : UInt64) : Prop := Handed d s (x + 88) (s.readU64 (x + 80)).toNat

/-- The account is a portfolio of the release's DEX in Core. -/
structure Portfolio (s : SvmState) (x : UInt64) (d : ByteArray) : Prop where
  owner : readPubkey s (x + 40) = coreProgram
  size : d.size = Rec.Portfolio.accountSize.toNat
  mark : byteArrayReadU32 d 0 = Rec.Portfolio.marker
  dex : (Rec.Portfolio.readBytes d).dex = dex

/-- The account is the market of the DEX with the number `id`. It is active, winding down or resolved. -/
structure Market (s : SvmState) (x : UInt64) (d : ByteArray) (id : UInt64) : Prop where
  owner : readPubkey s (x + 40) = coreProgram
  size : d.size = Rec.Market.size.toNat
  mark : byteArrayReadU32 d 0 = Rec.Market.marker
  dex : (Rec.Market.readBytes d).dex = dex
  number : (Rec.Market.readBytes d).marketId = id ∧ id ≠ 0
  status : (Rec.Market.readBytes d).status ≤ Percolator.STATUS_RESOLVED

/-- A place of the portfolio that is not in use, or whose position names another market by its key and by its number. -/
def Beside (key : Pubkey) (id : UInt64) (l : Rec.Leg) : Prop := l.active = 0 ∨ l.market ≠ key ∧ l.marketId ≠ id

/-- `l` is the position of the portfolio with the data `d` in the market with this key and this number, and its only one; or it
    has none there, and `l` is Core's empty place, with zeros in every field. -/
def PositionOf (d : ByteArray) (key : Pubkey) (id : UInt64) (l : Rec.Leg) : Prop :=
  (∃ i < 8, l = positionIn d i ∧ l.active ≠ 0 ∧ l.market = key ∧ l.marketId = id ∧
    ∀ j < 8, j ≠ i → Beside key id (positionIn d j)) ∨
  l = noPosition ∧ ∀ j < 8, Beside key id (positionIn d j)

/-- What each selected condition says of the portfolio's header `h`, the market `m` and the position `l`. -/
structure Holds (s : SvmState) (data : UInt64) (h : Rec.Portfolio) (m : Rec.Market) (l : Rec.Leg) : Prop where
  held : Selected s data 1 → l.side = s.readU8 (data + Said.side) ∧ l.rawBasis = s.readU64 (data + Said.raw)
  nothing : Selected s data 2 → contracts l m = 0
  profitMost : Selected s data 4 → l.posPnl ≤ s.readU64 (data + Said.profit)
  freeLeast : Selected s data 8 → s.readU64 (data + Said.free) ≤ h.capital
  profit : Selected s data 16 → l.posPnl = s.readU64 (data + Said.profit)
  free : Selected s data 32 → h.capital = s.readU64 (data + Said.free)
  /-- The sum itself, not its last 64 bits. -/
  backing : Selected s data 64 → h.capital.toNat + h.totalLockedMm.toNat = (s.readU64 (data + Said.backing)).toNat
  effective : Selected s data 128 → contracts l m = (s.readU64 (data + Said.effective)).toNat

/-! ### Step by step -/

section
variable {s t : SvmState} {u : Unit}

theorem portfolio_ok {a : UInt64} (h : requirePortfolio a s = .ok u t) :
    readPubkey s (a + 40) = coreProgram ∧ s.readU64 (a + 80) = portfolioSize ∧ s.readU32 (a + 88) = portfolioMagic ∧
      readPubkey s (a + 88 + Pfl.dex) = dex := by
  steps [requirePortfolio, LpSteps.is_ok] at h
  obtain ⟨_, _, own, rfl, size, mark, home, -⟩ := h
  obtain ⟨q, rfl⟩ := LpSteps.is_ok.mp own
  exact ⟨of_decide_eq_true q.symm, eq_of_beq size, eq_of_beq mark, of_decide_eq_true home⟩

theorem market_ok {a id : UInt64} (h : requireMarket a id s = .ok u t) :
    readPubkey s (a + 40) = coreProgram ∧ s.readU64 (a + 80) = marketSize ∧ s.readU32 (a + 88) = marketMagic ∧
      readPubkey s (a + 88 + Mkt.dex) = dex ∧ (s.readU64 (a + 88 + Mkt.marketId) = id ∧ id ≠ 0) ∧
      s.readU8 (a + 88 + Mkt.status) ≤ 2 := by
  steps [requireMarket, LpSteps.is_ok] at h
  obtain ⟨_, _, own, rfl, size, mark, home, number, status, -⟩ := h
  obtain ⟨q, rfl⟩ := LpSteps.is_ok.mp own
  rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at number
  exact ⟨of_decide_eq_true q.symm, eq_of_beq size, eq_of_beq mark, of_decide_eq_true home, ⟨number.2, number.1⟩,
    of_decide_eq_true status⟩

/-- The place at `leg` is not in use, or it names another market twice. -/
def Off (s : SvmState) (key id leg : UInt64) : Prop :=
  s.readU8 leg = 0 ∨ readPubkey s (leg + Leg.market) ≠ readPubkey s key ∧ s.readU64 (leg + Leg.marketId) ≠ id

/-- The place at `leg` is in use and names the market. -/
def On (s : SvmState) (key id leg : UInt64) : Prop :=
  s.readU8 leg ≠ 0 ∧ readPubkey s (leg + Leg.market) = readPubkey s key ∧ s.readU64 (leg + Leg.marketId) = id

theorem see_ok {leg key id found r : UInt64} (h : seeLeg leg key id found s = .ok r t) :
    (r = found ∧ Off s key id leg) ∨ (r = leg ∧ found = 0 ∧ On s key id leg) := by
  steps [seeLeg] at h
  split at h
  · rename_i z
    exact .inl ⟨(pure_ok.mp h).1, .inl (eq_of_beq z)⟩
  · rename_i z
    steps [and_true] at h
    split at h
    · rename_i c
      rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', decide_eq_false_iff_not, beq_eq_false_iff_ne] at c
      exact .inl ⟨(pure_ok.mp h).1, .inr c⟩
    · steps [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨a, b, c, rfl, -⟩ := h
      exact .inr ⟨rfl, c, fun q => z (beq_iff_eq.mpr q), a, b⟩

/-- The address of place `j` of the portfolio's account `x`. -/
def place (x : UInt64) (j : Nat) : UInt64 := x + 88 + Pfl.legs + UInt64.ofNat j * legSize

/-- After the first `n` places: `r` is the only one of them in the market, or 0 and there is none. -/
def Seen (s : SvmState) (x key id : UInt64) (n : Nat) (r : UInt64) : Prop :=
  (r = 0 ∧ ∀ j < n, Off s key id (place x j)) ∨
    ∃ i < n, r = place x i ∧ On s key id (place x i) ∧ ∀ j < n, j ≠ i → Off s key id (place x j)

theorem place_nat {x : UInt64} (a : Account x) {j : Nat} (l : j < 8) : (place x j).toNat = x.toNat + 224 + j * 96 := by
  have := a.2
  have e : Pfl.legs.toNat = 136 := rfl
  have e' : legSize.toNat = 96 := rfl
  have e2 : (88 : UInt64).toNat = 88 := rfl
  unfold place
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', e, e', e2]
  omega

theorem Seen.next {x key id found r : UInt64} {n : Nat} (a : Account x) (l : n < 8) (h : Seen s x key id n found)
    (e : seeLeg (place x n) key id found s = .ok r t) : Seen s x key id (n + 1) r := by
  rcases see_ok e with ⟨rfl, off⟩ | ⟨rfl, zero, on⟩
  · rcases h with ⟨z, all⟩ | ⟨i, li, q, on, all⟩
    · refine .inl ⟨z, fun j lj => ?_⟩
      by_cases c : j = n
      · exact c ▸ off
      · exact all j (by omega)
    · refine .inr ⟨i, by omega, q, on, fun j lj ne => ?_⟩
      by_cases c : j = n
      · exact c ▸ off
      · exact all j (by omega) ne
  · rcases h with ⟨-, all⟩ | ⟨i, li, q, -⟩
    · exact .inr ⟨n, by omega, rfl, on, fun j lj ne => all j (by omega)⟩
    · have := place_nat a (j := i) (by omega)
      have low := a.1
      have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
      rw [← q, zero] at this
      exact absurd this (by simp; omega)

theorem find_ok {x m id r : UInt64} (a : Account x) (h : findLeg x m id s = .ok r t) : Seen s x (m + 8) id 8 r := by
  unfold findLeg at h
  have p0 : place x 0 = x + 88 + Pfl.legs := by
    unfold place; rw [show UInt64.ofNat 0 * legSize = 0 from by decide, UInt64.add_zero]
  have start : Seen s x (m + 8) id 0 0 := .inl ⟨rfl, fun _ l => absurd l (Nat.not_lt_zero _)⟩
  take_step r0 v e0 at h
  obtain rfl := reads e0
  take_step r1 v e1 at h
  obtain rfl := reads e1
  take_step r2 v e2 at h
  obtain rfl := reads e2
  take_step r3 v e3 at h
  obtain rfl := reads e3
  take_step r4 v e4 at h
  obtain rfl := reads e4
  take_step r5 v e5 at h
  obtain rfl := reads e5
  take_step r6 v e6 at h
  obtain rfl := reads e6
  have q0 := start.next a (by decide) (by rw [p0]; exact e0)
  have q1 := q0.next a (by decide) e1
  have q2 := q1.next a (by decide) e2
  have q3 := q2.next a (by decide) e3
  have q4 := q3.next a (by decide) e4
  have q5 := q4.next a (by decide) e5
  have q6 := q5.next a (by decide) e6
  exact q6.next a (by decide) h

theorem worth_ok {m side raw e : UInt64} (h : worth m side raw s = .ok e t) :
    e.toNat = if (if side = 1 then s.readU64 (m + Mkt.rawLong) else s.readU64 (m + Mkt.rawShort)) ≤
        (if side = 1 then s.readU64 (m + Mkt.oiLong) else s.readU64 (m + Mkt.oiShort)) then raw.toNat
      else raw.toNat * (if side = 1 then s.readU64 (m + Mkt.oiLong) else s.readU64 (m + Mkt.oiShort)).toNat /
        (if side = 1 then s.readU64 (m + Mkt.rawLong) else s.readU64 (m + Mkt.rawShort)).toNat := by
  have count (units all : UInt64) (q : e = if units ≤ all then raw else quotient raw all units) :
      e.toNat = if units ≤ all then raw.toNat else raw.toNat * all.toNat / units.toNat := by
    subst q
    split
    · rfl
    · rename_i more
      have lt : all.toNat < units.toNat := by rw [UInt64.le_iff_toNat_le] at more; omega
      refine LpModel.quotient_exact _ _ _ (by omega) (Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul ?_) raw.toNat_lt)
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_of_lt lt)
  steps [worth] at h
  by_cases c : side = 1
  · subst c
    steps [beq_self_eq_true, ite_true] at h
    simp only [ite_true]
    exact count _ _ h.1
  · have c' : ¬ (side == 1) = true := fun q => c (eq_of_beq q)
    simp only [ite_eq_right c'] at h
    steps [and_true] at h
    simp only [ite_eq_right c]
    exact count _ _ h.1

/-! A selected condition is one that was checked. -/

theorem guard {b : Bool} {p o e : UInt64} {f : UInt64 → Bool} {k : Unit → SolanaM Unit}
    (h : (if b = true then loadU64 p o >>= fun v => SolanaM.require (f v) e >>= k else k ()) s = .ok u t) :
    (b = true → f (s.readU64 (p + o)) = true) ∧ k () s = .ok u t := by
  split at h
  · steps [and_true] at h
    obtain ⟨c, _, h⟩ := h
    exact ⟨fun _ => c, h⟩
  · rename_i no
    exact ⟨fun q => absurd q no, h⟩

theorem guard_last {b : Bool} {p o e : UInt64} {f : UInt64 → Bool}
    (h : (if b = true then loadU64 p o >>= fun v => SolanaM.require (f v) e else pure ()) s = .ok u t) :
    b = true → f (s.readU64 (p + o)) = true := fun q => by
  rw [ite_eq_left q] at h
  steps [and_true] at h
  exact h.1

theorem guard_two {b : Bool} {p o q r e : UInt64} {f : UInt64 → UInt64 → Bool} {k : Unit → SolanaM Unit}
    (h : (if b = true then loadU64 p o >>= fun v => loadU64 q r >>= fun w => SolanaM.require (f v w) e >>= k else k ()) s =
      .ok u t) : (b = true → f (s.readU64 (p + o)) (s.readU64 (q + r)) = true) ∧ k () s = .ok u t := by
  split at h
  · steps [and_true] at h
    obtain ⟨c, _, h⟩ := h
    exact ⟨fun _ => c, h⟩
  · rename_i no
    exact ⟨fun q => absurd q no, h⟩

theorem held_ok {data side raw effective : UInt64} (h : checkHeld data side raw effective s = .ok u t) :
    (Selected s data 1 → side = (s.readU8 (data + Said.side)).toUInt64 ∧ raw = s.readU64 (data + Said.raw)) ∧
      (Selected s data 2 → effective = 0) := by
  unfold Selected
  steps [checkHeld] at h
  constructor
  · intro q
    rw [ite_eq_left (bne_iff_ne.mpr q)] at h
    steps [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, h.2.1⟩
  · intro q
    rw [ite_eq_left (bne_iff_ne.mpr q)] at h
    split at h
    · steps [beq_iff_eq] at h
      exact h.2.1
    · steps [beq_iff_eq] at h
      exact h.1

theorem money_ok {data p profit effective : UInt64} (h : checkMoney data p profit effective s = .ok u t) :
    (Selected s data 4 → profit ≤ s.readU64 (data + Said.profit)) ∧
    (Selected s data 8 → s.readU64 (data + Said.free) ≤ s.readU64 (p + Pfl.capital)) ∧
    (Selected s data 16 → profit = s.readU64 (data + Said.profit)) ∧
    (Selected s data 32 → s.readU64 (p + Pfl.capital) = s.readU64 (data + Said.free)) ∧
    (Selected s data 64 → (s.readU64 (p + Pfl.capital)).toNat + (s.readU64 (p + Pfl.lockedMm)).toNat =
      (s.readU64 (data + Said.backing)).toNat) ∧
    (Selected s data 128 → effective = s.readU64 (data + Said.effective)) := by
  unfold checkMoney at h
  obtain ⟨_, _, q, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load8_ok.mp q
  rw [e] at h
  obtain ⟨_, _, q, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp q
  rw [e] at h
  dsimp only at h
  obtain ⟨c4, h⟩ := guard h
  obtain ⟨c8, h⟩ := guard h
  obtain ⟨c16, h⟩ := guard h
  obtain ⟨c32, h⟩ := guard h
  obtain ⟨c64, h⟩ := guard_two h
  have c128 := guard_last h
  refine ⟨fun q => of_decide_eq_true (c4 (bne_iff_ne.mpr q)), fun q => of_decide_eq_true (c8 (bne_iff_ne.mpr q)),
    fun q => eq_of_beq (c16 (bne_iff_ne.mpr q)), fun q => eq_of_beq (c32 (bne_iff_ne.mpr q)), fun q => ?_,
    fun q => eq_of_beq (c128 (bne_iff_ne.mpr q))⟩
  have c := c64 (bne_iff_ne.mpr q)
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.le_iff_toNat_le] at c
  have fl := (s.readU64 (p + Pfl.capital)).toNat_lt
  have m : (18446744073709551615 : UInt64).toNat = 18446744073709551615 := rfl
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), m] at c
  rw [← c.2, UInt64.toNat_add]
  omega
end

/-! ### The same bytes as Core reads them -/

section
variable {s : SvmState} {x : UInt64} {d : ByteArray} {n : Nat}

theorem at_offset (p o : UInt64) : UInt64.ofNat (p.toNat + o.toNat) = p + o := by
  refine UInt64.toNat_inj.mp ?_
  rw [UInt64.toNat_ofNat', UInt64.toNat_add]

theorem Shown.word (h : Handed d s x n) (o : UInt64) (l : o.toNat + 8 ≤ n) : byteArrayReadU64 d o.toNat = s.readU64 (x + o) := by
  rw [h.word l, at_offset]

theorem Shown.byte (h : Handed d s x n) (o : UInt64) (l : o.toNat < n) : byteArrayRead d o.toNat = s.readU8 (x + o) := by
  rw [h.2 _ l, UInt64.ofNat_toNat]; rfl

theorem Shown.half (h : Handed d s x n) (l : 4 ≤ n) : byteArrayReadU32 d 0 = s.readU32 x := by
  have e0 := h.2 0 (by omega); have e1 := h.2 1 (by omega); have e2 := h.2 2 (by omega); have e3 := h.2 3 (by omega)
  simp only [UInt64.reduceOfNat, UInt64.add_zero] at e0 e1 e2 e3
  simp only [byteArrayReadU32, SvmState.readU32, Nat.zero_add]
  rw [e0, e1, e2, e3]

theorem Shown.key (h : Handed d s x n) (o : UInt64) (l : o.toNat + 32 ≤ n) (small : o.toNat ≤ 4096) :
    byteArrayReadPubkey d o.toNat = readPubkey s (x + o) := by
  have e (k : UInt64) (q : k.toNat ≤ 24) : byteArrayReadU64 d (o.toNat + k.toNat) = s.readU64 (x + o + k) := by
    have p : (o + k).toNat = o.toNat + k.toNat := plus (by omega)
    rw [← p, Shown.word h _ (by omega), UInt64.add_assoc]
  unfold byteArrayReadPubkey readPubkey
  exact congr (congr (congr (congrArg Pubkey.mk (Shown.word h o (by omega))) (e 8 (by decide))) (e 16 (by decide)))
    (e 24 (by decide))

/-- The fields of place `j` that the program reads. -/
theorem fields (h : Handed d s (x + 88) portfolioSize.toNat) {j : Nat} (l : j < 8) :
    (positionIn d j).active = s.readU8 (place x j) ∧ (positionIn d j).side = s.readU8 (place x j + Leg.side) ∧
      (positionIn d j).marketId = s.readU64 (place x j + Leg.marketId) ∧
      (positionIn d j).market = readPubkey s (place x j + Leg.market) ∧
      (positionIn d j).rawBasis = s.readU64 (place x j + Leg.raw) ∧
      (positionIn d j).posPnl = s.readU64 (place x j + Leg.profit) := by
  have size : portfolioSize.toNat = 904 := rfl
  rw [size] at h
  have start : (Pfl.legs + UInt64.ofNat j * legSize).toNat = 136 + j * 96 := by
    have e : Pfl.legs.toNat = 136 := rfl
    have e' : legSize.toNat = 96 := rfl
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', e, e']
    omega
  have at_ : place x j = x + 88 + (Pfl.legs + UInt64.ofNat j * legSize) := UInt64.add_assoc _ _ _
  have off (o : UInt64) (q : o.toNat ≤ 96) : (Pfl.legs + UInt64.ofNat j * legSize + o).toNat = 136 + j * 96 + o.toNat := by
    rw [plus (by omega), start]
  have word (o : UInt64) (q : o.toNat ≤ 88) : byteArrayReadU64 d (136 + j * 96 + o.toNat) = s.readU64 (place x j + o) := by
    rw [← off o (by omega), Shown.word h _ (by rw [off o (by omega)]; omega), at_, UInt64.add_assoc (x + 88)]
  rw [Percolator.Core.Proofs.Words.positionIn_eq]
  refine ⟨?_, ?_, word 8 (by decide), ?_, word 48 (by decide), word 64 (by decide)⟩
  · refine (congrArg (byteArrayRead d) start.symm).trans ?_
    rw [Shown.byte h _ (by rw [start]; omega), at_]
  · refine (congrArg (byteArrayRead d) (off 1 (by decide)).symm).trans ?_
    rw [Shown.byte h _ (by rw [off 1 (by decide)]; simp; omega), at_, UInt64.add_assoc (x + 88)]
  · refine (congrArg (byteArrayReadPubkey d) (off 16 (by decide)).symm).trans ?_
    rw [Shown.key h _ (by rw [off 16 (by decide)]; simp; omega) (by rw [off 16 (by decide)]; simp; omega), at_,
      UInt64.add_assoc (x + 88)]

theorem beside (h : Handed d s (x + 88) portfolioSize.toNat) {j : Nat} (l : j < 8) {key id : UInt64}
    (o : Off s key id (place x j)) : Beside (readPubkey s key) id (positionIn d j) := by
  obtain ⟨f1, -, f3, f4, -⟩ := fields h l
  unfold Beside
  rw [f1, f3, f4]
  exact o

theorem side_long (b : UInt8) : (b.toUInt64 = 1) ↔ (b == SIDE_LONG) = true := by
  rw [beq_iff_eq, ← UInt64.toNat_inj, ← UInt8.toNat_inj, UInt8.toNat_toUInt64]
  exact Iff.rfl

/-- What `worth` counts is what Core counts. -/
theorem counted {m side raw e : UInt64} {t : SvmState} {dm : ByteArray} (h : Handed dm s (m + 88) marketSize.toNat)
    {l : Rec.Leg} (run : worth (m + 88) side raw s = .ok e t) (sd : l.side.toUInt64 = side) (rw_ : l.rawBasis = raw) :
    e.toNat = contracts l (Rec.Market.readBytes dm) := by
  have c := worth_ok run
  subst sd rw_
  have size : marketSize.toNat = 456 := rfl
  rw [size] at h
  have w1 : (Rec.Market.readBytes dm).oiLong = _ := Shown.word h 320 (by decide)
  have w2 : (Rec.Market.readBytes dm).oiShort = _ := Shown.word h 328 (by decide)
  have w3 : (Rec.Market.readBytes dm).rawBasisLong = _ := Shown.word h 336 (by decide)
  have w4 : (Rec.Market.readBytes dm).rawBasisShort = _ := Shown.word h 344 (by decide)
  unfold contracts sideUnits sideContracts
  rw [w1, w2, w3, w4, c]
  simp only [side_long]
end

/-! ### The whole run -/

section
variable {s t : SvmState} {u : Unit} {portfolio market data : UInt64} {dp dm : ByteArray}

/-- **What an accepted `AssertPortfolio` has checked.** `dp` and `dm` are the data of its two accounts. They are a portfolio and
    a market of the release's DEX, the market with the signed number in any state but closed. Among the portfolio's positions one
    at most names this market, by key and by number, and none names it by only one of them. With that position, or with Core's
    empty place if there is none, every selected condition holds, and the state is what it was. -/
theorem accepted_holds (h : assertPortfolio portfolio market data s = .ok u t) (a : Account portfolio)
    (p : Shown dp s portfolio) (m : Shown dm s market) :
    t = s ∧ Portfolio s portfolio dp ∧ Market s market dm (s.readU64 (data + Said.marketId)) ∧
      ∃ l, PositionOf dp (readPubkey s (market + 8)) (s.readU64 (data + Said.marketId)) l ∧
        Holds s data (Rec.Portfolio.readBytes dp) (Rec.Market.readBytes dm) l := by
  refine ⟨LpFounded.asserting_same h, ?_⟩
  steps [assertPortfolio] at h
  obtain ⟨_, _, r1, _, _, r2, leg, _, r3, h⟩ := h
  obtain rfl := reads r1
  obtain rfl := reads r2
  obtain rfl := reads r3
  obtain ⟨p1, p2, p3, p4⟩ := portfolio_ok r1
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := market_ok r2
  unfold Shown at p m
  rw [p2] at p
  rw [m2] at m
  have capital : (Rec.Portfolio.readBytes dp).capital = _ := Shown.word p 104 (by decide)
  have locked : (Rec.Portfolio.readBytes dp).totalLockedMm = _ := Shown.word p 112 (by decide)
  refine ⟨⟨p1, p.1, (Shown.half p (by decide)).trans p3, (Shown.key p 8 (by decide) (by decide)).trans p4⟩,
    ⟨m1, m.1, (Shown.half m (by decide)).trans m3, (Shown.key m 16 (by decide) (by decide)).trans m4,
      ⟨(Shown.word m 8 (by decide)).trans m5.1, m5.2⟩, ?_⟩, ?_⟩
  · have q : (Rec.Market.readBytes dm).status = _ := Shown.byte m 4 (by decide)
    rw [q]; exact m6
  · rcases find_ok a r3 with ⟨rfl, all⟩ | ⟨i, li, rfl, on, all⟩
    · refine ⟨noPosition, .inr ⟨rfl, fun j lj => beside p lj (all j lj)⟩, ?_⟩
      rw [ite_eq_left (by decide)] at h
      take_step _x v q1 at h
      obtain rfl := reads q1
      obtain ⟨c1, c2⟩ := held_ok q1
      obtain ⟨c4, c8, c16, c32, c64, c128⟩ := money_ok h
      have none_ (m : Rec.Market) : contracts noPosition m = 0 := by
        unfold contracts
        split
        · rfl
        · exact (congrArg (· / _) (Nat.zero_mul _)).trans (Nat.zero_div _)
      refine ⟨fun q => ?_, fun _ => none_ _, c4, fun q => ?_, c16, fun q => ?_, fun q => ?_, fun q => ?_⟩
      · obtain ⟨a, b⟩ := c1 q
        exact ⟨UInt8.toNat_inj.mp (by have := congrArg UInt64.toNat a; rwa [UInt8.toNat_toUInt64] at this), b⟩
      · rw [capital]; exact c8 q
      · rw [capital]; exact c32 q
      · rw [capital, locked]; exact c64 q
      · rw [none_, ← c128 q]; rfl
    · obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fields p li
      refine ⟨positionIn dp i, .inl ⟨i, li, rfl, by rw [f1]; exact on.1, f4.trans on.2.1, f3.trans on.2.2,
        fun j lj ne => beside p lj (all j lj ne)⟩, ?_⟩
      have nz : ¬ (place portfolio i == 0) = true := fun q => by
        have e := place_nat a li
        rw [eq_of_beq q] at e
        have z : (0 : UInt64).toNat = 0 := rfl
        omega
      rw [ite_eq_right nz] at h
      steps [and_true] at h
      obtain ⟨e, _, q0, _, _, q1, h⟩ := h
      obtain rfl := reads q0
      obtain rfl := reads q1
      obtain ⟨c1, c2⟩ := held_ok q1
      obtain ⟨c4, c8, c16, c32, c64, c128⟩ := money_ok h
      have n := counted m q0 (congrArg UInt8.toUInt64 f2) f5
      refine ⟨fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_⟩
      · obtain ⟨a, b⟩ := c1 q
        rw [f2, f5]
        have a := congrArg UInt64.toNat a
        rw [UInt8.toNat_toUInt64, UInt8.toNat_toUInt64] at a
        exact ⟨UInt8.toNat_inj.mp a, b⟩
      · rw [← n, c2 q]; rfl
      · rw [f6]; exact c4 q
      · rw [capital]; exact c8 q
      · rw [f6]; exact c16 q
      · rw [capital]; exact c32 q
      · rw [capital, locked]; exact c64 q
      · rw [← n, c128 q]
end

end PerpUpG0004.LpAsserted
