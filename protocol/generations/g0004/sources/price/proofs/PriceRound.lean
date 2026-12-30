-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import PerpUpG0004.PriceSources
import PerpUpG0004.PriceInit
import PerpUpG0004.PriceHistory

/-!
# Reserves, burned shares and prices, and how each is rounded

Each result as a formula in whole numbers without overflow. Every division of a pool's price rounds down.
-/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith

namespace PerpUpG0004.PriceRound
open PerpUpG0004.Price PerpUpG0004.PriceStep PerpUpG0004.PriceSources PerpUpG0004.PriceCap PerpUpG0004.PriceHistory

/-- `pow10` is exact for every exponent that the program uses. -/
theorem pow10_is {k : UInt64} (small : k.toNat ≤ 19) : (pow10 k).toNat = 10 ^ k.toNat := by
  have all : ∀ j : Fin 20, (pow10 (UInt64.ofNat j.val)).toNat = 10 ^ j.val := by decide
  have here := all ⟨k.toNat, by omega⟩
  rw [UInt64.ofNat_toNat] at here
  exact here

/-- The exponent of a price is the decimals plus the unit: `ub` is the unit plus 128, so this is `dec + unit`, 0 to 19. -/
theorem exponent_is {dec ub : UInt64} (fits : exponentFits dec ub = true) :
    (exponentOf dec ub).toNat = dec.toNat + ub.toNat - 128 ∧ (exponentOf dec ub).toNat ≤ 19 := by
  have h := (exponent_iff dec ub).mp fits
  have sum : (dec + ub).toNat = dec.toNat + ub.toNat := by
    rw [UInt64.toNat_add]
    omega
  have low : (128 : UInt64).toNat = 128 := rfl
  have is : (exponentOf dec ub).toNat = dec.toNat + ub.toNat - 128 := by
    unfold exponentOf
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [sum, low]; omega)), sum, low]
  exact ⟨is, by omega⟩

/-- The exponent that a look uses on a sound state. -/
theorem exponent_of_state {now : UInt64} {s : State} (sound : Sound now s) : (exponentIn s).toNat ≤ 19 :=
  (exponent_is sound.exponent).2

/-- **Net reserves**: each vault's amount less what the pool owes to Raydium, exactly, and both above zero. -/
theorem reserves_are {n : Nat} {x : Inputs (Fin n)} {pool coinVault pcVault lpMint : Fin n} {time : UInt64}
    {p : PoolSeen} (h : PoolIs x pool coinVault pcVault lpMint time p) :
    p.coin.toNat = (byteArrayReadU64 (x.acct coinVault).data 64).toNat - (byteArrayReadU64 (x.acct pool).data 192).toNat ∧
    p.pc.toNat = (byteArrayReadU64 (x.acct pcVault).data 64).toNat - (byteArrayReadU64 (x.acct pool).data 200).toNat ∧
    0 < p.coin.toNat ∧ 0 < p.pc.toNat := by
  have coin := UInt64.lt_iff_toNat_lt.mp h.coinAbove
  have pc := UInt64.lt_iff_toNat_lt.mp h.pcAbove
  rw [h.seen]
  dsimp only
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt coin)),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt pc))]
  exact ⟨rfl, rfl, by omega, by omega⟩

/-- `netOf` is the amount less the three sums, exactly, where it is not zero. -/
theorem netOf_is {amount a b c : UInt64} (some_ : netOf amount a b c ≠ 0) :
    a.toNat + b.toNat + c.toNat < amount.toNat ∧
      (netOf amount a b c).toNat = amount.toNat - a.toNat - b.toNat - c.toNat := by
  unfold netOf at some_ ⊢
  split at some_
  · next fits =>
    rw [ite_eq_left fits]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at fits
    obtain ⟨⟨one, two⟩, three⟩ := fits
    have one_ := UInt64.le_iff_toNat_le.mp one
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ one] at two
    have ab : b ≤ amount - a := UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_sub_of_le _ _ one]; exact two)
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ ab, UInt64.toNat_sub_of_le _ _ one] at three
    have abc : c ≤ amount - a - b := UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_sub_of_le _ _ ab, UInt64.toNat_sub_of_le _ _ one]; exact three)
    have left : (amount - a - b - c).toNat = amount.toNat - a.toNat - b.toNat - c.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ abc, UInt64.toNat_sub_of_le _ _ ab, UInt64.toNat_sub_of_le _ _ one]
    have above : (amount - a - b - c).toNat ≠ 0 := fun zero => some_ (UInt64.toNat_inj.mp zero)
    exact ⟨by omega, left⟩
  · exact absurd rfl some_

/-- **Net reserves of a CPMM pool**: each vault's amount less the protocol's, the fund's and the creator's fees,
exactly, both above zero, and the fees at most the vault. -/
theorem cpmm_reserves_are {n : Nat} {x : Inputs (Fin n)} {pool coinVault pcVault lpMint : Fin n} {time : UInt64}
    {p : PoolSeen} (h : CpmmIs x pool coinVault pcVault lpMint time p) :
    p.coin.toNat = (byteArrayReadU64 (x.acct coinVault).data 64).toNat - (byteArrayReadU64 (x.acct pool).data 341).toNat
      - (byteArrayReadU64 (x.acct pool).data 357).toNat - (byteArrayReadU64 (x.acct pool).data 397).toNat ∧
    p.pc.toNat = (byteArrayReadU64 (x.acct pcVault).data 64).toNat - (byteArrayReadU64 (x.acct pool).data 349).toNat
      - (byteArrayReadU64 (x.acct pool).data 365).toNat - (byteArrayReadU64 (x.acct pool).data 405).toNat ∧
    0 < p.coin.toNat ∧ 0 < p.pc.toNat := by
  have coin := netOf_is h.coinSome
  have pc := netOf_is h.pcSome
  rw [h.seen]
  dsimp only
  exact ⟨coin.2, pc.2, by omega, by omega⟩

/-- **The burned share** of the pool's LP count in basis points, rounded down: what the count exceeds the mint's supply
by. It is 0 for a count of 0 and for a supply that is not below the count, and never above 10,000. -/
theorem burned_is {p : PoolSeen} {b : UInt64} (h : (burned p).eval = .ok b) :
    b.toNat = (p.lpCount.toNat - p.supply.toNat) * 10000 / p.lpCount.toNat ∧ b.toNat ≤ 10000 := by
  have formula : b.toNat = (p.lpCount.toNat - p.supply.toNat) * 10000 / p.lpCount.toNat := by
    unfold burned at h
    split at h
    · next zero =>
      obtain rfl := Except.ok.inj h
      rw [beq_iff_eq.mp zero, UInt64.toNat_zero, Nat.div_zero]
    · have q := (mulDivFloor_exact h).2.2.1
      rw [q]
      split
      · next less =>
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp less)))]
        rfl
      · next more =>
        rw [UInt64.lt_iff_toNat_lt] at more
        rw [show p.lpCount.toNat - p.supply.toNat = 0 by omega]
        rfl
  refine ⟨formula, ?_⟩
  rw [formula]
  refine Nat.div_le_of_le_mul ?_
  rw [Nat.mul_comm p.lpCount.toNat]
  rw [Nat.mul_comm 10000]
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

/-- The two sides of a pool, by the flag of its base: the base's reserve and the quote's. -/
def baseOf (p : PoolSeen) (onPc : Bool) : UInt64 := pick onPc p.pc p.coin
def quoteOf (p : PoolSeen) (onPc : Bool) : UInt64 := pick onPc p.coin p.pc
/-- What the vaults hold of the quote's side. -/
def quoteHeld (p : PoolSeen) (onPc : Bool) : UInt64 := pick onPc p.coinHeld p.pcHeld

/-- **One pool.** The price is `quote × 10^exp / base` rounded down, with the exponent of `exponent_is`; the reserve is
what the vaults hold of the quote; the burned share is that of `burned_is`. -/
theorem look_pool_is {p : PoolSeen} {flags exp : UInt64} {x : Looked} (h : (lookPool p flags exp).eval = .ok x)
    (small : exp.toNat ≤ 19) :
    x.spot.toNat = (quoteOf p (flags &&& 1 != 0)).toNat * 10 ^ exp.toNat / (baseOf p (flags &&& 1 != 0)).toNat ∧
    x.reserve = quoteHeld p (flags &&& 1 != 0) ∧ x.hopReserve = 0 ∧ (burned p).eval = .ok x.burnedBps := by
  unfold lookPool at h
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨spot, price, burnt, share_, rfl⟩ := h
  refine ⟨?_, rfl, rfl, share_⟩
  rw [← pow10_is small]
  exact (mulDivFloor_exact price).2.2.1

/-- Two divisions in a row, both rounded down, against the exact quotient `a × c / (d × b)`. -/
theorem two_floors {a b c d q z : Nat} (above : 0 < b) (low : q * b ≤ a) (up : a < (q + 1) * b) (lower : z * d ≤ q * c)
    (upper : q * c < (z + 1) * d) : z * (d * b) ≤ a * c ∧ a * c < (z + 1) * (d * b) + c * b := by
  constructor
  · calc z * (d * b) = z * d * b := (Nat.mul_assoc ..).symm
      _ ≤ q * c * b := Nat.mul_le_mul_right b lower
      _ = q * b * c := Nat.mul_right_comm ..
      _ ≤ a * c := Nat.mul_le_mul_right c low
  · calc a * c ≤ (q + 1) * b * c := Nat.mul_le_mul_right c (Nat.le_of_lt up)
      _ = q * c * b + c * b := by rw [Nat.mul_right_comm, Nat.add_mul, Nat.one_mul, Nat.add_mul]
      _ < (z + 1) * d * b + c * b := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right upper above) _
      _ = (z + 1) * (d * b) + c * b := by rw [Nat.mul_assoc]

/-- **Two pools.** The base's price in wSOL is rounded down, and that times the hop's price once more, so the result is
never above the exact quotient, and below it by less than `1 + usdc / sol`. The
first pool's reserve is what its vault holds of wSOL at the hop's price, rounded down; the hop's is what it holds of USDC. The low 16 bits of the shares
are the first pool's and the next 16 the hop's. -/
theorem look_hop_is {p q : PoolSeen} {flags exp : UInt64} {x : Looked} (h : (lookHop p q flags exp).eval = .ok x)
    (small : exp.toNat ≤ 19) :
    let base := (baseOf p (flags &&& 1 != 0)).toNat
    let inSol := (quoteOf p (flags &&& 1 != 0)).toNat
    let sol := (baseOf q (flags &&& 2 != 0)).toNat
    let usdc := (quoteOf q (flags &&& 2 != 0)).toNat
    x.spot.toNat = inSol * 10 ^ exp.toNat / base * usdc / sol ∧
    x.spot.toNat * (sol * base) ≤ inSol * 10 ^ exp.toNat * usdc ∧
    inSol * 10 ^ exp.toNat * usdc < (x.spot.toNat + 1) * (sol * base) + usdc * base ∧
    x.reserve.toNat = (quoteHeld p (flags &&& 1 != 0)).toNat * usdc / sol ∧
    x.hopReserve = quoteHeld q (flags &&& 2 != 0) ∧
    ∃ a b, (burned p).eval = .ok a ∧ (burned q).eval = .ok b ∧ x.burnedBps = a ||| (b <<< 16) := by
  unfold lookHop at h
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨perSol, one, spot, two, first, three, a, burntA, b, burntB, rfl⟩ := h
  have one := mulDivFloor_exact one
  have two := mulDivFloor_exact two
  have three := mulDivFloor_exact three
  rw [pow10_is small] at one
  dsimp only
  refine ⟨?_, ?_, ?_, three.2.2.1, rfl, a, b, burntA, burntB, rfl⟩
  · have := two.2.2.1
    rw [one.2.2.1] at this
    exact this
  · exact (two_floors one.1 one.2.2.2.1 one.2.2.2.2 two.2.2.2.1 two.2.2.2.2).1
  · exact (two_floors one.1 one.2.2.2.1 one.2.2.2.2 two.2.2.2.1 two.2.2.2.2).2

/-! ### Pyth -/

/-- The decimal places of a Pyth price: its exponent, an `i32` from -18 to 0, with the sign turned. -/
def placesOf (expo : UInt32) : UInt64 := pick (expo.toUInt64 == 0) 0 (0x100000000 - expo.toUInt64)

/-- `q` is `a / b` rounded up. -/
def Up (q a b : Nat) : Prop := a ≤ q * b ∧ q * b < a + b

theorem up_of_floor {a b q : Nat} (low : q * b ≤ a) (up : a < (q + 1) * b) :
    (q * b < a → Up (q + 1) a b) ∧ (¬ q * b < a → Up q a b) := by
  unfold Up
  rw [Nat.add_mul, Nat.one_mul] at *
  constructor
  · intro
    omega
  · intro
    omega

/-- The price down and the confidence up, whichever way the power of ten goes. -/
theorem converted {price conf ub need out down back : UInt64}
    (small : pick (decide (ub ≥ need)) (ub - need) (need - ub) ≤ MAX_EXP)
    (first : (Scalar.mulDiv price (pick (decide (ub ≥ need)) (pow10 (pick (decide (ub ≥ need)) (ub - need) (need - ub))) 1)
      (pick (decide (ub ≥ need)) 1 (pow10 (pick (decide (ub ≥ need)) (ub - need) (need - ub))))).eval = .ok out)
    (second : (Scalar.mulDiv conf (pick (decide (ub ≥ need)) (pow10 (pick (decide (ub ≥ need)) (ub - need) (need - ub))) 1)
      (pick (decide (ub ≥ need)) 1 (pow10 (pick (decide (ub ≥ need)) (ub - need) (need - ub))))).eval = .ok down)
    (third : (Scalar.mulDiv down (pick (decide (ub ≥ need)) 1 (pow10 (pick (decide (ub ≥ need)) (ub - need) (need - ub))))
      (pick (decide (ub ≥ need)) (pow10 (pick (decide (ub ≥ need)) (ub - need) (need - ub))) 1)).eval = .ok back) :
    (need.toNat ≤ ub.toNat → out.toNat = price.toNat * 10 ^ (ub.toNat - need.toNat) ∧
      (pick (decide (back < conf)) (down + 1) down).toNat = conf.toNat * 10 ^ (ub.toNat - need.toNat)) ∧
    (ub.toNat < need.toNat → out.toNat = price.toNat / 10 ^ (need.toNat - ub.toNat) ∧
      Up (pick (decide (back < conf)) (down + 1) down).toNat conf.toNat (10 ^ (need.toNat - ub.toNat))) := by
  have one : (1 : UInt64).toNat = 1 := rfl
  by_cases le : need ≤ ub
  · rw [show decide (ub ≥ need) = true from decide_eq_true le] at small first second third
    change ub - need ≤ MAX_EXP at small
    have scale := pow10_is (UInt64.le_iff_toNat_le.mp small)
    have first := mulDivFloor_exact first
    have second := mulDivFloor_exact second
    have third := mulDivFloor_exact third
    change _ ∧ _ ∧ _ = _ * (pow10 (ub - need)).toNat / (1 : UInt64).toNat ∧ _ at first
    change _ ∧ _ ∧ _ = _ * (pow10 (ub - need)).toNat / (1 : UInt64).toNat ∧ _ at second
    change _ ∧ _ ∧ _ = _ * (1 : UInt64).toNat / (pow10 (ub - need)).toNat ∧ _ at third
    rw [scale, UInt64.toNat_sub_of_le _ _ le, one, Nat.div_one] at first second
    rw [scale, UInt64.toNat_sub_of_le _ _ le, one, Nat.mul_one, second.2.2.1,
      Nat.mul_div_cancel _ (Nat.pow_pos (by decide))] at third
    have same : ¬ back < conf := fun less => by
      have := UInt64.lt_iff_toNat_lt.mp less
      omega
    refine ⟨fun _ => ⟨first.2.2.1, ?_⟩, fun less => absurd (UInt64.le_iff_toNat_le.mp le) (by omega)⟩
    rw [decide_eq_false same]
    exact second.2.2.1
  · have less : ub ≤ need := UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.le_iff_toNat_le] at le
      omega)
    rw [show decide (ub ≥ need) = false from decide_eq_false le] at small first second third
    change need - ub ≤ MAX_EXP at small
    have scale := pow10_is (UInt64.le_iff_toNat_le.mp small)
    have first := mulDivFloor_exact first
    have second := mulDivFloor_exact second
    have third := mulDivFloor_exact third
    change _ ∧ _ ∧ _ = _ * (1 : UInt64).toNat / (pow10 (need - ub)).toNat ∧ _ at first
    change 0 < (pow10 (need - ub)).toNat ∧ _ ∧ _ ∧ _ * (pow10 (need - ub)).toNat ≤ _ * (1 : UInt64).toNat ∧
      _ * (1 : UInt64).toNat < _ * (pow10 (need - ub)).toNat at second
    change _ ∧ _ ∧ _ = _ * (pow10 (need - ub)).toNat / (1 : UInt64).toNat ∧ _ at third
    rw [scale, UInt64.toNat_sub_of_le _ _ less, one, Nat.mul_one] at first second
    rw [scale, UInt64.toNat_sub_of_le _ _ less, one, Nat.div_one] at third
    refine ⟨fun more => absurd (UInt64.le_iff_toNat_le.mpr more) le, fun _ => ⟨first.2.2.1, ?_⟩⟩
    have up := up_of_floor second.2.2.2.1 second.2.2.2.2
    rw [← third.2.2.1] at up
    by_cases rest : back < conf
    · rw [decide_eq_true rest]
      have nat := UInt64.lt_iff_toNat_lt.mp rest
      have room : (down + 1).toNat = down.toNat + 1 := by
        rw [UInt64.toNat_add, one]
        have := Nat.le_mul_of_pos_right down.toNat second.1
        have := conf.toNat_lt
        omega
      change Up (down + 1).toNat _ _
      rw [room]
      exact up.1 nat
    · rw [decide_eq_false rest]
      exact up.2 (fun nat => rest (UInt64.lt_iff_toNat_lt.mpr nat))

/-- **Pyth.** With `ub` the unit plus 128 and `places` the decimals of Pyth's price, the program multiplies or divides by
the power of ten of `unit + 6 - places`. The price is rounded down and the confidence up; a multiplication is exact. The
price lies in the range of prices, and Pyth's own confidence is at most `confLimit` ten-thousandths of Pyth's price. The
publish time and the slot are Pyth's, and the publish time is neither older than the one stored nor older than
`maxAge`, nor further ahead of the cluster's clock than `Pyth.maxAhead`. -/
theorem pyth_is {s : PythSeen} {slot time : UInt64} {r : PythStep} (h : (pythStep s slot time).eval = .ok r) :
    let ub := (biasedWord (s.unit &&& 0xFF)).toNat
    let need := (122 + placesOf s.expo).toNat
    (need ≤ ub → r.price.toNat = s.price.toNat * 10 ^ (ub - need) ∧ r.conf.toNat = s.conf.toNat * 10 ^ (ub - need)) ∧
    (ub < need → r.price.toNat = s.price.toNat / 10 ^ (need - ub) ∧ Up r.conf.toNat s.conf.toNat (10 ^ (need - ub))) ∧
    priceFits r.price = true ∧ s.conf.toNat * 10000 ≤ s.price.toNat * s.confLimit.toNat ∧
    r.publishTime = s.publishTime ∧ r.postedSlot = s.postedSlot ∧ s.postedSlot ≤ slot ∧
    s.storedTime ≤ s.publishTime ∧ s.publishTime ≤ time + Pyth.maxAhead ∧ (time ≤ s.publishTime ∨ time - s.publishTime ≤ s.maxAge) := by
  unfold pythStep at h
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure, Scalar.eval_ok_require] at h
  obtain ⟨_, _, _, slots, _, ahead, _, age, _, newer, _, allowed, _, wide, _, _, _, small, out, first, _, fits, down,
    second, back, third, rfl⟩ := h
  have conversion := converted (of_decide_eq_true small) first second third
  have limit := (mulDivFloor_exact allowed).2.2.2.1
  have within := UInt64.le_iff_toNat_le.mp (of_decide_eq_true wide)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at slots ahead age newer
  exact ⟨conversion.1, conversion.2, fits, Nat.le_trans (Nat.mul_le_mul_right 10000 within) limit, rfl, rfl, slots.2,
    newer, ahead, age⟩

end PerpUpG0004.PriceRound
