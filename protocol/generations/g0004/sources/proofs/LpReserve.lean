/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The reserve that a redemption leaves in the pool. `Wrapper.poolReserve` is the larger of a multiple of the value of the pool's
  own position and, while anything is open in an Active market, of `openReserve` of that market. A redemption that pays leaves at
  least that, in the figures that the run read after Core's refresh and the fee settlement. That later positions can always be
  closed is not a statement of this file.
-/
import PerpUpG0004.LpRedeemValue

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpReserve

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Wrapper PerpUpG0004.LpRedeemValue PerpUpG0004.LpExecuted
open PerpUpG0004.LpFigures (Reading marginOf)
open PerpUpG0004.LpFeeCalls (acct)
open PerpUpG0004.LpFeesSettled (capitalOf)
open PerpUpG0004.LpRedeemed (askedFor)
open PerpUpG0004.LpAccounts (role)
open PerpUpG0003.Payment (Account)

/-! ### The status of the market, from the words that are read -/

/-- `marketStatus` as a function of what it reads. -/
def statusFrom (owned : Bool) (len : UInt64) (magic : UInt32) (dex : Bool) (here there : UInt64) (status : UInt8) : UInt64 :=
  if !owned then marketGone else if len < 4 then marketMalformed else if magic == closedMagic then marketGone
  else if magic != marketMagic || len != marketSize then marketMalformed else if !dex then marketGone
  else if here != there then marketGone else if status.toUInt64 > 2 then marketMalformed else status.toUInt64

def keyWords (s : SvmState) (p w0 w1 w2 w3 : UInt64) : Bool :=
  s.readU64 (p + 0) == w0 && s.readU64 (p + 8) == w1 && s.readU64 (p + 16) == w2 && s.readU64 (p + 24) == w3

theorem status_is (a p : UInt64) (s : SvmState) : marketStatus a p s = .ok (statusFrom
    (keyWords s (a + 40) CORE_PROGRAM_0 CORE_PROGRAM_1 CORE_PROGRAM_2 CORE_PROGRAM_3) (s.readU64 (a + 80)) (s.readU32 (a + 88 + 0))
    (keyWords s (a + 88 + Mkt.dex) DEX_0 DEX_1 DEX_2 DEX_3) (s.readU64 (a + 88 + Mkt.marketId)) (s.readU64 (p + Pool.marketId))
    (s.readU8 (a + 88 + Mkt.status))) s := by
  have key (p w0 w1 w2 w3 : UInt64) (s : SvmState) : keyIs p w0 w1 w2 w3 s = .ok (keyWords s p w0 w1 w2 w3) s := rfl
  have len (s : SvmState) : AccountView.dataLen a s = .ok (s.readU64 (a + 80)) s := len_ok.mpr ⟨rfl, rfl⟩
  have go {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {y : β} (x : α) (h : m s = .ok x s) (n : f x s = .ok y s) :
      (m >>= f) s = .ok y s := bind_ok.mpr ⟨_, _, h, n⟩
  unfold marketStatus ownedByCore statusFrom
  refine go (keyWords s (a + 40) CORE_PROGRAM_0 CORE_PROGRAM_1 CORE_PROGRAM_2 CORE_PROGRAM_3) (key ..) ?_
  split
  · rfl
  refine go _ (len s) ?_
  split
  · rfl
  refine go (s.readU32 (a + 88 + 0)) (load32_ok.mpr ⟨rfl, rfl⟩) ?_
  split
  · rfl
  split
  · rfl
  refine go (keyWords s (a + 88 + Mkt.dex) DEX_0 DEX_1 DEX_2 DEX_3) (key ..) ?_
  split
  · rfl
  refine go (s.readU64 (a + 88 + Mkt.marketId)) (load64_ok.mpr ⟨rfl, rfl⟩) <|
    go (s.readU64 (p + Pool.marketId)) (load64_ok.mpr ⟨rfl, rfl⟩) ?_
  split
  · rfl
  exact go (s.readU8 (a + 88 + Mkt.status)) (load8_ok.mpr ⟨rfl, rfl⟩) rfl

/-! ### Reading in a state with the same accounts -/

section
variable {r m : SvmState}

/-- The two states have the same bytes from the first account on. -/
abbrev Alike (r m : SvmState) : Prop := ∀ y : UInt64, ACC_MEM_LO.toNat ≤ y.toNat → r.mem y = m.mem y

theorem alike_word (e : Alike r m) {a o : UInt64} (h : Account a) (l : o.toNat ≤ 4096) : r.readU64 (a + o) = m.readU64 (a + o) := by
  have b1 := h.1; have b2 := h.2
  have q : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  exact read64_same (by omega) fun y b _ => e y (by omega)

theorem alike_byte (e : Alike r m) {a o : UInt64} (h : Account a) (l : o.toNat ≤ 4096) : r.readU8 (a + o) = m.readU8 (a + o) := by
  have b1 := h.1; have b2 := h.2
  have q : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  exact e _ (by omega)

theorem alike_key (e : Alike r m) {a o : UInt64} (h : Account a) (l : o.toNat ≤ 4000) (w0 w1 w2 w3 : UInt64) :
    keyWords r (a + o) w0 w1 w2 w3 = keyWords m (a + o) w0 w1 w2 w3 := by
  have go (x : UInt64) (lx : x.toNat ≤ 24) : r.readU64 (a + o + x) = m.readU64 (a + o + x) := by
    have q : (o + x).toNat = o.toNat + x.toNat := plus (by omega)
    rw [UInt64.add_assoc]; exact alike_word e h (by omega)
  unfold keyWords
  rw [go 0 (by decide), go 8 (by decide), go 16 (by decide), go 24 (by decide)]

theorem alike_status (e : Alike r m) {a p x : UInt64} (ha : Account a) (hp : Account p) (h : marketStatus a (p + 88) m = .ok x m) :
    marketStatus a (p + 88) r = .ok x r := by
  have w {a : UInt64} (h : Account a) (o : UInt64) (l : (88 + o).toNat ≤ 4096) : r.readU64 (a + 88 + o) = m.readU64 (a + 88 + o) := by
    rw [UInt64.add_assoc]; exact alike_word e h l
  have k : r.readU32 (a + 88 + 0) = m.readU32 (a + 88 + 0) := by
    have b1 := ha.1; have b2 := ha.2
    have q : (a + 88 + 0).toNat = a.toNat + 88 := by rw [UInt64.add_zero]; exact plus (by simp; omega)
    exact read32_same (by omega) fun y b _ => e y (by omega)
  have b : r.readU8 (a + 88 + Mkt.status) = m.readU8 (a + 88 + Mkt.status) := by
    rw [UInt64.add_assoc]; exact alike_byte e ha (by decide)
  have d : keyWords r (a + 88 + Mkt.dex) DEX_0 DEX_1 DEX_2 DEX_3 = keyWords m (a + 88 + Mkt.dex) DEX_0 DEX_1 DEX_2 DEX_3 := by
    rw [UInt64.add_assoc]; exact alike_key e ha (by decide) ..
  rw [status_is] at h ⊢
  rw [alike_key e ha (by decide), alike_word e ha (by decide), k, d, w ha _ (by decide), w hp _ (by decide), b]
  simp only [SvmStep.ok.injEq, and_true] at h
  rw [h]
end

/-! ### The reserve that is read -/

/-- The larger open side of the market with data at `d`. -/
def sideOf (s : SvmState) (d : UInt64) : UInt64 :=
  if s.readU64 (d + Mkt.oiLong) < s.readU64 (d + Mkt.oiShort) then s.readU64 (d + Mkt.oiShort) else s.readU64 (d + Mkt.oiLong)

theorem side_max (s : SvmState) (d : UInt64) :
    (sideOf s d).toNat = max (s.readU64 (d + Mkt.oiLong)).toNat (s.readU64 (d + Mkt.oiShort)).toNat := by
  unfold sideOf
  simp only [UInt64.lt_iff_toNat_lt]
  split <;> omega

/-- What `poolReserve` returns: the part for the pool's position, and in an Active market with an open side the larger of it and
    `openReserve`. -/
theorem reserve_ok {block reserve : UInt64} {s t : SvmState} (h : poolReserve block s = .ok reserve t) :
    ∃ value status, positionValue block s = .ok value s ∧
      marketStatus (acct s block Blk.market) (acct s block Blk.pool + 88) s = .ok status s ∧
      let d := acct s block Blk.market + 88
      ((status ≠ 0 ∨ sideOf s d = 0) ∧ reserve = reserveFor value ∨
        status = 0 ∧ sideOf s d ≠ 0 ∧ (reserveFor value).toNat ≤ reserve.toNat ∧
          (openReserve (sideOf s d) (s.readU64 (d + Mkt.maxOi)) (s.readU64 (d + Mkt.markPrice))).toNat ≤ reserve.toNat) := by
  unfold poolReserve at h
  obtain ⟨value, _, hv, h⟩ := bind_ok.mp h
  obtain rfl := (reads hv).symm
  obtain ⟨_, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := LpRuns.acc_ok o
  obtain rfl := e.symm
  obtain ⟨_, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := LpRuns.dataAt_ok o
  obtain rfl := e.symm
  obtain ⟨status, _, hs, h⟩ := bind_ok.mp h
  obtain rfl := (reads hs).symm
  refine ⟨value, status, hv, hs, ?_⟩
  split at h
  · rename_i z
    exact .inl ⟨.inl (by simpa using z), (pure_ok.mp h).1⟩
  rename_i z
  have z : status = 0 := by simpa using z
  obtain ⟨_, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  obtain ⟨_, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  let d := acct s block Blk.market + 88
  have h : (if (sideOf s d == 0) = true then _ else _ : SolanaM UInt64) s = .ok reserve t := h
  by_cases q : (sideOf s d == 0) = true
  · rw [ite_eq_left q] at h
    exact .inl ⟨.inr (eq_of_beq q), (pure_ok.mp h).1⟩
  rw [ite_eq_right q] at h
  obtain ⟨_, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  obtain ⟨_, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  have k : reserve = if openReserve (sideOf s d) (s.readU64 (d + Mkt.maxOi)) (s.readU64 (d + Mkt.markPrice)) < reserveFor value then
      reserveFor value else openReserve (sideOf s d) (s.readU64 (d + Mkt.maxOi)) (s.readU64 (d + Mkt.markPrice)) := (pure_ok.mp h).1
  refine .inr ⟨z, fun y => q (beq_iff_eq.mpr y), ?_⟩
  show _ ∧ (openReserve (sideOf s d) (s.readU64 (d + Mkt.maxOi)) (s.readU64 (d + Mkt.markPrice))).toNat ≤ _
  generalize openReserve (sideOf s d) (s.readU64 (d + Mkt.maxOi)) (s.readU64 (d + Mkt.markPrice)) = o at k ⊢
  rw [k]
  split
  · rename_i n; exact ⟨Nat.le_refl _, Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp n)⟩
  · rename_i n; exact ⟨Nat.not_lt.mp fun l => n (UInt64.lt_iff_toNat_lt.mpr l), Nat.le_refl _⟩

/-! ### A pool without an open position -/

/-- The address of the pool's leg `i` in the portfolio `port`. -/
def legOf (port i : UInt64) : UInt64 := port + 88 + Pfl.legs + i * legSize

/-- None of the eight legs of the portfolio is both in use and on a side. -/
def Flat (s : SvmState) (port : UInt64) : Prop :=
  ∀ i : UInt64, i.toNat < 8 → s.readU8 (legOf port i + Leg.active) = 0 ∨ s.readU8 (legOf port i + Leg.side) = 0

theorem place_seen {leg key index found x : UInt64} {s t : SvmState} (h : seePlace leg key index found s = .ok x t) :
    x = found ∨ x = index ∧ s.readU8 (leg + Leg.active) ≠ 0 := by
  unfold seePlace at h
  obtain ⟨_, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load8_ok.mp o
  obtain rfl := e.symm
  split at h
  · exact .inl (pure_ok.mp h).1
  rename_i z
  obtain ⟨_, _, -, h⟩ := bind_ok.mp h
  obtain ⟨_, _, -, h⟩ := bind_ok.mp h
  obtain ⟨_, _, -, h⟩ := bind_ok.mp h
  exact .inr ⟨(pure_ok.mp h).1, fun y => z (beq_iff_eq.mpr y)⟩

theorem place_active {block place : UInt64} {s t : SvmState} (h : poolPlace block s = .ok place t) :
    place = legCount ∨ place.toNat < 8 ∧ s.readU8 (legOf (acct s block Blk.portfolio) place + Leg.active) ≠ 0 := by
  unfold poolPlace at h
  obtain ⟨_, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := LpRuns.acc_ok o
  obtain rfl := e.symm
  obtain ⟨_, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := LpRuns.acc_ok o
  obtain rfl := e.symm
  have one {i x found : UInt64} (l : i.toNat < 8)
      (old : found = legCount ∨ found.toNat < 8 ∧ s.readU8 (legOf (acct s block Blk.portfolio) found + Leg.active) ≠ 0)
      (new : x = found ∨ x = i ∧ s.readU8 (legOf (acct s block Blk.portfolio) i + Leg.active) ≠ 0) :
      x = legCount ∨ x.toNat < 8 ∧ s.readU8 (legOf (acct s block Blk.portfolio) x + Leg.active) ≠ 0 := by
    rcases new with rfl | ⟨rfl, n⟩
    · exact old
    · exact .inr ⟨l, n⟩
  have zero : legOf (acct s block Blk.portfolio) 0 = AccountView.dataPtr (acct s block Blk.portfolio) + Pfl.legs := by
    unfold legOf; rw [UInt64.zero_mul, UInt64.add_zero]; rfl
  obtain ⟨x0, _, o, h⟩ := bind_ok.mp h
  obtain rfl := (reads o).symm
  have k := one (i := 0) (by decide) (.inl rfl) (by rw [zero]; exact place_seen o)
  obtain ⟨x1, _, o, h⟩ := bind_ok.mp h
  obtain rfl := (reads o).symm
  have k := one (i := 1) (by decide) k (place_seen o)
  obtain ⟨x2, _, o, h⟩ := bind_ok.mp h
  obtain rfl := (reads o).symm
  have k := one (i := 2) (by decide) k (place_seen o)
  obtain ⟨x3, _, o, h⟩ := bind_ok.mp h
  obtain rfl := (reads o).symm
  have k := one (i := 3) (by decide) k (place_seen o)
  obtain ⟨x4, _, o, h⟩ := bind_ok.mp h
  obtain rfl := (reads o).symm
  have k := one (i := 4) (by decide) k (place_seen o)
  obtain ⟨x5, _, o, h⟩ := bind_ok.mp h
  obtain rfl := (reads o).symm
  have k := one (i := 5) (by decide) k (place_seen o)
  obtain ⟨x6, _, o, h⟩ := bind_ok.mp h
  obtain rfl := (reads o).symm
  have k := one (i := 6) (by decide) k (place_seen o)
  exact one (i := 7) (by decide) k (place_seen h)

/-- A flat pool holds nothing, so its position is worth nothing. -/
theorem flat_value {block value : UInt64} {s t : SvmState} (h : positionValue block s = .ok value t)
    (flat : Flat s (acct s block Blk.portfolio)) : value = 0 := by
  unfold positionValue at h
  obtain ⟨holds, _, o, h⟩ := bind_ok.mp h
  obtain rfl := (reads o).symm
  have none' : holds = 0 := by
    unfold holdsPosition at o
    obtain ⟨place, _, p, o⟩ := bind_ok.mp o
    obtain rfl := (reads p).symm
    split at o
    · exact (pure_ok.mp o).1
    rename_i small
    obtain ⟨_, _, l, o⟩ := bind_ok.mp o
    unfold legAt at l
    obtain ⟨_, _, a, l⟩ := bind_ok.mp l
    obtain ⟨rfl, e⟩ := LpRuns.acc_ok a
    obtain rfl := e.symm
    obtain ⟨rfl, e⟩ := pure_ok.mp l
    obtain rfl := e.symm
    obtain ⟨_, _, b, o⟩ := bind_ok.mp o
    obtain ⟨rfl, e⟩ := load8_ok.mp b
    obtain rfl := e.symm
    have side : s.readU8 (AccountView.dataPtr (acct s block Blk.portfolio) + Pfl.legs + place * legSize + Leg.side) = 0 := by
      rcases place_active p with rfl | ⟨l8, on⟩
      · exact absurd (by decide) small
      · exact (flat place l8).resolve_left on
    rw [ite_eq_left (beq_iff_eq.mpr side)] at o
    exact (pure_ok.mp o).1
  subst none'
  exact (pure_ok.mp h).1

/-! ### What a redemption leaves -/

section
variable {room : UInt64 → Nat} {s t : SvmState} {arr way clock profit reserve drop : UInt64} {g : Plan}

/-- The equity that a redemption leaves: the capital at the end, and the locked margin that the run read after the fee
    settlement. -/
def leftOf (s t : SvmState) (arr : UInt64) (g : Plan) : Nat :=
  (capitalOf t (role s arr 4)).toNat + (marginOf g.values (role s arr)).toNat

/-- The market, account 3, is Active for the pool, account 1, in the state `m`. -/
def Active (s m : SvmState) (arr : UInt64) : Prop := marketStatus (role s arr 3) (role s arr 1 + 88) m = .ok 0 m

theorem block_slot (s : SvmState) (arr : UInt64) : acct s (arr + 8) Blk.market = role s arr 3 ∧
    acct s (arr + 8) Blk.pool = role s arr 1 ∧ acct s (arr + 8) Blk.portfolio = role s arr 4 :=
  ⟨LpPoolBlock.acct_role s arr _, LpPoolBlock.acct_role s arr _, LpPoolBlock.acct_role s arr _⟩

/-- **A redemption that pays leaves the reserve in the pool.** `leftOf` is at least the reserve that the run computed. This covers
    3.33 times the value of the pool's own position, as `positionValue` computes it. And while the market is Active and has an open
    contract on either side, it covers four times the larger open side and two and a half times the ceiling per side, both at the
    market's mark, where 1,000,000 contracts cost the mark, and 1.025642 USDC. That is enough for the initial margin of a position up
    to the larger side and the fee for taking it: `LpModel.open_reserve_carries`. The market is read after the refresh and the fee settlement. -/
theorem reserve_left (i : PerpUpG0003.Payment.Input s arr 19) (w : Worth s arr g profit reserve drop) (x : Executed room s t arr g)
    (n : Numbers s arr g reserve drop) (pays : g.out.pay ≠ 0) :
    let d := role s arr 3 + 88
    let long := g.values.readU64 (d + Mkt.oiLong)
    let short := g.values.readU64 (d + Mkt.oiShort)
    let mark := (g.values.readU64 (d + Mkt.markPrice)).toNat
    reserve.toNat ≤ leftOf s t arr g ∧
      (∃ value, Reading positionValue s g.values (arr + 8) value ∧
        333 * value.toNat ≤ 100 * leftOf s t arr g) ∧
      (Active s g.values arr → long ≠ 0 ∨ short ≠ 0 →
        4 * (max long.toNat short.toNat * mark) ≤ leftOf s t arr g * 1000000 ∧
          5 * ((g.values.readU64 (d + Mkt.maxOi)).toNat * mark) ≤ 2 * (leftOf s t arr g * 1000000) ∧
          1025642 ≤ leftOf s t arr g) := by
  intro d long short mark
  have free := (paid_from_free n pays).2.2
  have pos : g.out.pay.toNat ≠ 0 := fun h => pays ((LpModel.zero_iff _).mpr h)
  have whole := (equityOf g.values (role s arr)).toNat_lt
  have eq := n.equity; have cap := x.capital
  have left : leftOf s t arr g + g.out.pay.toNat = (equityOf g.values (role s arr)).toNat := by unfold leftOf; omega
  have least : reserve.toNat ≤ leftOf s t arr g := by omega
  obtain ⟨r, alike, slots, run⟩ := w.reserved
  obtain ⟨e3, e1, -⟩ := block_slot s arr
  have a3 : Account (role s arr 3) := i.acc 3 (by decide)
  have a1 : Account (role s arr 1) := i.acc 1 (by decide)
  have word (o : UInt64) (l : (88 + o).toNat ≤ 4096) : r.readU64 (d + o) = g.values.readU64 (d + o) := by
    show r.readU64 (role s arr 3 + 88 + o) = _
    rw [UInt64.add_assoc]; exact alike_word alike a3 l
  obtain ⟨value, status, hv, hs, k⟩ := reserve_ok run
  rw [slots _ (by decide), slots _ (by decide), e3, e1] at hs
  rw [slots _ (by decide), e3] at k
  have own : (reserveFor value).toNat ≤ reserve.toNat := by
    rcases k with ⟨-, q⟩ | ⟨-, -, q, -⟩
    · rw [q]; exact Nat.le_refl _
    · exact q
  refine ⟨least, ⟨value, ⟨r, alike, slots, hv⟩, ?_⟩, fun active open' => ?_⟩
  · have q := LpModel.reserve_exact value
    unfold LpModel.reserveOf at q
    have c := LpModel.scaled_covers (a := value.toNat) (b := 33300) (d := 10000) (by decide) (by omega)
    omega
  · have z : status = 0 := by
      have q := hs.symm.trans (alike_status alike a3 a1 active)
      simpa using q
    have side : sideOf r d ≠ 0 := fun q => by
      have m := side_max r d
      rw [q, word _ (by decide), word _ (by decide)] at m
      have z0 : (0 : UInt64).toNat = 0 := rfl
      rcases open' with o | o
      · exact o ((LpModel.zero_iff _).mpr (by show (g.values.readU64 (d + Mkt.oiLong)).toNat = 0; omega))
      · exact o ((LpModel.zero_iff _).mpr (by show (g.values.readU64 (d + Mkt.oiShort)).toNat = 0; omega))
    rcases k with ⟨q | q, -⟩ | ⟨-, -, -, q⟩
    · exact absurd z q
    · exact absurd q side
    rw [LpModel.open_reserve_exact, side_max, word _ (by decide), word _ (by decide), word _ (by decide), word _ (by decide)] at q
    have c := LpModel.open_reserve_covers (Nat.lt_of_le_of_lt q (by omega))
    have m := Nat.mul_le_mul_right 1000000 (Nat.le_trans q least)
    exact ⟨Nat.le_trans c.1 m, Nat.le_trans c.2.1 (Nat.mul_le_mul_left 2 m), Nat.le_trans c.2.2 (Nat.le_trans q least)⟩

/-- **With nothing open and a flat pool there is no reserve.** Neither side of the market has an open contract and no leg of the
    pool's portfolio is on a side, in the state in which the values are read. -/
theorem no_reserve (i : PerpUpG0003.Payment.Input s arr 19) (w : Worth s arr g profit reserve drop)
    (long : g.values.readU64 (role s arr 3 + 88 + Mkt.oiLong) = 0) (short : g.values.readU64 (role s arr 3 + 88 + Mkt.oiShort) = 0)
    (flat : Flat g.values (role s arr 4)) : reserve = 0 := by
  obtain ⟨r, alike, slots, run⟩ := w.reserved
  obtain ⟨e3, -, e4⟩ := block_slot s arr
  have a3 : Account (role s arr 3) := i.acc 3 (by decide)
  have a4 : Account (role s arr 4) := i.acc 4 (by decide)
  have word (o : UInt64) (l : (88 + o).toNat ≤ 4096) : r.readU64 (role s arr 3 + 88 + o) = g.values.readU64 (role s arr 3 + 88 + o) := by
    rw [UInt64.add_assoc]; exact alike_word alike a3 l
  obtain ⟨value, status, hv, -, k⟩ := reserve_ok run
  rw [slots _ (by decide), e3] at k
  have none' : sideOf r (role s arr 3 + 88) = 0 := by
    unfold sideOf; rw [word _ (by decide), word _ (by decide), long, short]; rfl
  have zero : value = 0 := flat_value hv (by
    rw [slots _ (by decide), e4]
    intro j l
    have e : legOf (role s arr 4) j = role s arr 4 + (88 + Pfl.legs + j * legSize) := by
      unfold legOf; simp only [UInt64.add_assoc]
    have le : (j * legSize).toNat = j.toNat * 96 := by
      rw [UInt64.toNat_mul]; have : legSize.toNat = 96 := rfl; rw [this]; omega
    have byte (o : UInt64) (lo : o.toNat ≤ 1) : r.readU8 (legOf (role s arr 4) j + o) = g.values.readU8 (legOf (role s arr 4) j + o) := by
      have e224 : (88 + Pfl.legs).toNat = 224 := rfl
      have q1 : (88 + Pfl.legs + j * legSize).toNat = 224 + j.toNat * 96 := by rw [plus (by omega), le, e224]
      rw [e, UInt64.add_assoc]
      exact alike_byte alike a4 (by rw [plus (by omega), q1]; omega)
    rw [byte _ (by decide), byte _ (by decide)]
    exact flat j l)
  rcases k with ⟨-, q⟩ | ⟨-, q, -⟩
  · rw [q, zero]; decide
  · exact absurd none' q

/-- **An accepted redemption and its reserve**, for the plan and the values of the run itself: `reserve_left` and `no_reserve`
    hold for them, and while anything was open at the entry, the market's mark was the price in the price account, 5
    (`LpRuns.redemption_at_mark`). That Core's refresh leaves the mark is not shown. -/
theorem accepted_reserve (h : Accepted room s t arr way clock) (b : Takes s arr clock false)
    (some' : askedFor s arr ≤ LpFigures.supplyOf s (role s arr)) : ∃ g v z reserve, Follows s t arr way clock g v z ∧
      Worth s arr g (z.readU64 (v + PoolVal.profit)) reserve (z.readU64 (v + PoolVal.drop)) ∧ Numbers s arr g reserve (z.readU64 (v + PoolVal.drop)) ∧ Executed room s t arr g ∧
      (g.out.pay ≠ 0 → reserve.toNat ≤ leftOf s t arr g) ∧
      (s.readU64 (role s arr 3 + 88 + Mkt.oiLong) ≠ 0 ∨ s.readU64 (role s arr 3 + 88 + Mkt.oiShort) ≠ 0 →
        s.readU64 (role s arr 3 + 88 + Mkt.markPrice) = s.readU64 (role s arr 5 + 88 + Price.price)) := by
  obtain ⟨g, v, z, reserve, f, -, w, x⟩ := h.redeemed b
  have n := worth_numbers w fun _ => some'
  refine ⟨g, v, z, reserve, f, w, n, x, fun pays => (reserve_left h.start.input w x n pays).1, fun open' => ?_⟩
  have e3 : s.readU64 (arr + 8 + 8 * Blk.market) = role s arr 3 := (block_slot s arr).1
  have e5 : s.readU64 (arr + 8 + 8 * Blk.price) = role s arr 5 := LpPoolBlock.acct_role s arr _
  have q := LpRuns.redemption_at_mark h.run h.start.kind (by rw [e3]; exact open')
  rw [e3, e5] at q
  exact q
end

end PerpUpG0004.LpReserve
