-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors

/-!
# The price line, in natural numbers

What `Policy.curve` computes, as exact arithmetic, and what follows from it: the distance of a fill lies between the
half-spread and the ceiling, and cutting a fill saves less than a tick per contract.

`c` is the capacity, `h`, `k`, `s`, `β` the half-spread, the skew, the slope above the capacity and the ceiling, all in
basis points.
-/
set_option autoImplicit false

namespace PerpUpG0004.Matcher.Spec

/-- The position at which the line reaches the ceiling. -/
def reach (c h k s β : Nat) : Nat :=
  if β ≤ h then 0 else if β ≤ h + k then c * (β - h) / k else c + c * (β - h - k) / s

def unit (c : Nat) : Nat := if c = 0 then 1 else c

/-- `2 * unit c` times the sum of the distance over the first `x` contracts, in three pieces: up to the capacity,
above it, and from `reach` on. -/
def area (c h k s β x : Nat) : Nat :=
  let line := min x (reach c h k s β)
  let low := min line c
  let high := line - low
  2 * unit c * h * low + k * (low * low) + 2 * unit c * (h + k) * high + s * (high * high)
    + 2 * unit c * β * (x - line)

/-- `ceil (a / b)`. -/
def ceil (a b : Nat) : Nat := (a + b - 1) / b

/-- The distance, in ticks, of a fill of `q` contracts from the position `a`. -/
def delta (mark c h k s β a q : Nat) : Nat :=
  ceil (mark * (area c h k s β (a + q) - area c h k s β a)) (q * (2 * unit c * 10000))

theorem ceil_le_iff {a b n : Nat} (b0 : 0 < b) : ceil a b ≤ n ↔ a ≤ n * b := by
  unfold ceil
  rw [Nat.div_le_iff_le_mul b0]
  omega

theorem le_ceil_mul {a b : Nat} (b0 : 0 < b) : a ≤ ceil a b * b := (ceil_le_iff b0).mp (Nat.le_refl _)

theorem ceil_mul_lt {a b : Nat} (b0 : 0 < b) : ceil a b * b < a + b := by
  have := Nat.div_mul_le_self (a + b - 1) b
  unfold ceil
  omega

theorem ceil_mono {a a' b : Nat} (le : a ≤ a') : ceil a b ≤ ceil a' b :=
  Nat.div_le_div_right (by omega)

/-! ### Where the pieces end -/

theorem reach_low {c h k s β : Nat} (over : h < β) (under : β ≤ h + k) :
    reach c h k s β ≤ c ∧ k * reach c h k s β ≤ c * (β - h) := by
  unfold reach
  rw [ite_eq_right (by omega), ite_eq_left under]
  refine ⟨?_, Nat.mul_div_le _ _⟩
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm k]; exact Nat.mul_le_mul_left _ (by omega))

theorem reach_high {c h k s β : Nat} (over : h + k < β) :
    c ≤ reach c h k s β ∧ s * (reach c h k s β - c) ≤ c * (β - h - k) := by
  unfold reach
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  rw [Nat.add_sub_cancel_left]
  exact Nat.mul_div_le _ _

/-- Each piece of the line stays under the ceiling. -/
theorem pieces (c h k s β x : Nat) (over : h < β) :
    k * min (min x (reach c h k s β)) c ≤ c * (β - h) ∧
      (min x (reach c h k s β) - min (min x (reach c h k s β)) c ≠ 0 →
        h + k < β ∧ min (min x (reach c h k s β)) c = c ∧
          s * (min x (reach c h k s β) - min (min x (reach c h k s β)) c) ≤ c * (β - h - k)) := by
  generalize line : min x (reach c h k s β) = l
  have le : l ≤ reach c h k s β := by omega
  by_cases under : β ≤ h + k
  · have ⟨short, fits⟩ := reach_low (c := c) (s := s) over under
    refine ⟨Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) fits, fun some => absurd some (by omega)⟩
  · have over' : h + k < β := by omega
    have ⟨long, fits⟩ := reach_high (s := s) (c := c) over'
    refine ⟨?_, fun some => ?_⟩
    · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_right _ _))
        (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega))
    · have full : min l c = c := by omega
      exact ⟨over', full, Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) fits⟩

/-! ### The distance of one fill -/

theorem unit_pos (c : Nat) : 0 < unit c := by
  unfold unit
  split <;> omega

/-- What one piece adds, from `p` to `p + d` contracts, if its marginal value is `base + slope * position`. -/
theorem piece (base slope p d : Nat) :
    base * (p + d) + slope * ((p + d) * (p + d)) = base * p + slope * (p * p) + d * (base + slope * (2 * p + d)) := by
  grind

theorem piece_bounds (base slope p d lo hi : Nat) (low : lo ≤ base) (high : d ≠ 0 → base + slope * (2 * p + d) ≤ hi) :
    lo * d ≤ d * (base + slope * (2 * p + d)) ∧ d * (base + slope * (2 * p + d)) ≤ hi * d := by
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_comm lo]
    exact Nat.mul_le_mul_left _ (Nat.le_trans low (Nat.le_add_right _ _))
  · by_cases zero : d = 0
    · simp [zero]
    · rw [Nat.mul_comm hi]
      exact Nat.mul_le_mul_left _ (high zero)

/-- Between two positions the line stays between the half-spread and the ceiling. -/
theorem area_step (c h k s β x n : Nat) :
    area c h k s β x + 2 * unit c * min h β * n ≤ area c h k s β (x + n) ∧
      area c h k s β (x + n) ≤ area c h k s β x + 2 * unit c * β * n := by
  by_cases under : β ≤ h
  · have zero : reach c h k s β = 0 := by unfold reach; rw [ite_eq_left under]
    have less : min h β = β := Nat.min_eq_right under
    simp [area, zero, less, Nat.mul_add]
  have over : h < β := by omega
  have less : min h β = h := Nat.min_eq_left (by omega)
  obtain ⟨short1, long1⟩ := pieces c h k s β x over
  obtain ⟨short2, long2⟩ := pieces c h k s β (x + n) over
  -- the three pieces of both positions
  generalize l1 : min x (reach c h k s β) = a at short1 long1
  generalize l2 : min (x + n) (reach c h k s β) = b at short2 long2
  have order : a ≤ b ∧ b - a ≤ n ∧ a ≤ x ∧ b ≤ x + n ∧ x - a ≤ x + n - b := by
    simp only [Nat.min_def] at l1 l2
    split at l1 <;> split at l2 <;> omega
  have zeroCap : c = 0 → b = 0 := by
    intro none
    have : reach c h k s β = 0 := by
      subst none
      unfold reach
      simp
    simp only [this, Nat.min_def] at l2
    split at l2 <;> omega
  generalize p1 : min a c = lo1 at short1 long1
  generalize p2 : min b c = lo2 at short2 long2
  have split : lo1 ≤ lo2 ∧ lo1 ≤ a ∧ lo2 ≤ b ∧ a - lo1 ≤ b - lo2 := by
    simp only [Nat.min_def] at p1 p2
    split at p1 <;> split at p2 <;> omega
  obtain ⟨dLow, hLow⟩ : ∃ d, lo2 = lo1 + d := ⟨lo2 - lo1, by omega⟩
  obtain ⟨dHigh, hHigh⟩ : ∃ d, b - lo2 = (a - lo1) + d := ⟨(b - lo2) - (a - lo1), by omega⟩
  obtain ⟨dRest, hRest⟩ : ∃ d, x + n - b = (x - a) + d := ⟨(x + n - b) - (x - a), by omega⟩
  have total : n = dLow + dHigh + dRest := by omega
  have eval1 : area c h k s β x = 2 * unit c * h * lo1 + k * (lo1 * lo1) + 2 * unit c * (h + k) * (a - lo1)
      + s * ((a - lo1) * (a - lo1)) + 2 * unit c * β * (x - a) := by
    simp only [area, l1, p1]
  have eval2 : area c h k s β (x + n) = 2 * unit c * h * lo2 + k * (lo2 * lo2) + 2 * unit c * (h + k) * (b - lo2)
      + s * ((b - lo2) * (b - lo2)) + 2 * unit c * β * (x + n - b) := by
    simp only [area, l2, p2]
  have low := piece_bounds (2 * unit c * h) k lo1 dLow (2 * unit c * h) (2 * unit c * β) (Nat.le_refl _) (by
    intro some
    have pos : c ≠ 0 := fun none => by have := zeroCap none; omega
    have : unit c = c := by unfold unit; rw [ite_eq_right pos]
    have e : k * (2 * lo1 + dLow) = k * lo1 + k * lo2 := by rw [← Nat.mul_add, hLow]; congr 1; omega
    have : 2 * c * h + (c * (β - h) + c * (β - h)) = 2 * c * β := by
      obtain ⟨m, rfl⟩ : ∃ m, β = h + m := ⟨β - h, by omega⟩
      rw [Nat.add_sub_cancel_left]
      grind
    rw [‹unit c = c›]
    omega)
  have high := piece_bounds (2 * unit c * (h + k)) s (a - lo1) dHigh (2 * unit c * h) (2 * unit c * β)
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (by
    intro some
    obtain ⟨over', _, fits2⟩ := long2 (by omega)
    have pos : c ≠ 0 := fun none => by have := zeroCap none; omega
    have uc : unit c = c := by unfold unit; rw [ite_eq_right pos]
    have fits1 : s * (a - lo1) ≤ c * (β - h - k) := by
      by_cases z : a - lo1 = 0
      · simp [z]
      · exact (long1 z).2.2
    have e : s * (2 * (a - lo1) + dHigh) = s * (a - lo1) + s * (b - lo2) := by
      rw [← Nat.mul_add, hHigh]; congr 1; omega
    have : 2 * c * (h + k) + (c * (β - h - k) + c * (β - h - k)) = 2 * c * β := by
      obtain ⟨m, rfl⟩ : ∃ m, β = h + k + m := ⟨β - h - k, by omega⟩
      rw [show h + k + m - h - k = m by omega]
      grind
    rw [uc]
    omega)
  have rest : 2 * unit c * h * dRest ≤ 2 * unit c * β * dRest :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have e2 : area c h k s β (x + n) = area c h k s β x
      + dLow * (2 * unit c * h + k * (2 * lo1 + dLow))
      + dHigh * (2 * unit c * (h + k) + s * (2 * (a - lo1) + dHigh)) + 2 * unit c * β * dRest := by
    rw [eval1, eval2, hRest, hHigh, hLow, Nat.mul_add (2 * unit c * β)]
    have q1 := piece (2 * unit c * h) k lo1 dLow
    have q2 := piece (2 * unit c * (h + k)) s (a - lo1) dHigh
    omega
  have sum : ∀ m, m * n = m * dLow + m * dHigh + m * dRest := fun m => by rw [total, Nat.mul_add, Nat.mul_add]
  rw [less, e2, sum (2 * unit c * h), sum (2 * unit c * β)]
  omega

theorem area_mono (c h k s β x n : Nat) : area c h k s β x ≤ area c h k s β (x + n) :=
  Nat.le_trans (Nat.le_add_right _ _) (area_step c h k s β x n).1

/-- A fill is never dearer than the ceiling and never cheaper than a fill that reduces the pool. -/
theorem delta_bounds (mark c h k s β a q : Nat) (q0 : 0 < q) :
    ceil (mark * min h β) 10000 ≤ delta mark c h k s β a q ∧ delta mark c h k s β a q ≤ ceil (mark * β) 10000 := by
  have den : 0 < q * (2 * unit c * 10000) :=
    Nat.mul_pos q0 (Nat.mul_pos (Nat.mul_pos (by decide) (unit_pos c)) (by decide))
  have ⟨lower, upper⟩ := area_step c h k s β a q
  have key : ∀ m n : Nat, mark * (2 * unit c * m * q) ≤ n * (q * (2 * unit c * 10000)) ↔ mark * m ≤ n * 10000 := by
    intro m n
    have e1 : mark * (2 * unit c * m * q) = (mark * m) * (2 * unit c * q) := by grind
    have e2 : n * (q * (2 * unit c * 10000)) = (n * 10000) * (2 * unit c * q) := by grind
    rw [e1, e2]
    exact Nat.mul_le_mul_right_iff (Nat.mul_pos (Nat.mul_pos (by decide) (unit_pos c)) q0)
  refine ⟨?_, ?_⟩
  · rw [ceil_le_iff (by decide)]
    refine (key _ _).mp ?_
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (le_ceil_mul den)
  · unfold delta
    rw [ceil_le_iff den]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) ((key _ _).mpr (le_ceil_mul (by decide)))

/-- **Cutting a fill saves less than a tick per contract**, at the same mark and capacity. -/
theorem delta_split (mark c h k s β a q r : Nat) (q0 : 0 < q) (r0 : 0 < r) :
    delta mark c h k s β a (q + r) * (q + r) <
      delta mark c h k s β a q * q + delta mark c h k s β (a + q) r * r + (q + r) := by
  have D0 : 0 < 2 * unit c * 10000 := Nat.mul_pos (Nat.mul_pos (by decide) (unit_pos c)) (by decide)
  have first := le_ceil_mul (a := mark * (area c h k s β (a + q) - area c h k s β a)) (Nat.mul_pos q0 D0)
  have second := le_ceil_mul (a := mark * (area c h k s β (a + q + r) - area c h k s β (a + q))) (Nat.mul_pos r0 D0)
  have whole := ceil_mul_lt (a := mark * (area c h k s β (a + (q + r)) - area c h k s β a))
    (Nat.mul_pos (Nat.add_pos_left q0 r) D0)
  have m1 := area_mono c h k s β a q
  have m2 := area_mono c h k s β (a + q) r
  have sum : mark * (area c h k s β (a + (q + r)) - area c h k s β a) =
      mark * (area c h k s β (a + q) - area c h k s β a)
        + mark * (area c h k s β (a + q + r) - area c h k s β (a + q)) := by
    rw [← Nat.mul_add, ← Nat.add_assoc]
    congr 1
    omega
  unfold delta
  generalize ceil (mark * (area c h k s β (a + q) - area c h k s β a)) (q * (2 * unit c * 10000)) = x at first ⊢
  generalize ceil (mark * (area c h k s β (a + q + r) - area c h k s β (a + q))) (r * (2 * unit c * 10000)) = y
    at second ⊢
  generalize ceil (mark * (area c h k s β (a + (q + r)) - area c h k s β a)) ((q + r) * (2 * unit c * 10000)) = z
    at whole ⊢
  generalize 2 * unit c * 10000 = D at first second whole
  refine Nat.lt_of_mul_lt_mul_right (a := D) ?_
  have e : (x * q + y * r + (q + r)) * D = x * (q * D) + y * (r * D) + (q + r) * D := by grind
  have e' : z * (q + r) * D = z * ((q + r) * D) := Nat.mul_assoc _ _ _
  omega

/-! ### The two sums that the program takes -/

theorem ceil_cancel {a b m : Nat} (b0 : 0 < b) (m0 : 0 < m) : ceil (a * m) (b * m) = ceil a b := by
  have key : ∀ n, ceil (a * m) (b * m) ≤ n ↔ ceil a b ≤ n := by
    intro n
    rw [ceil_le_iff (Nat.mul_pos b0 m0), ceil_le_iff b0, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right_iff m0
  exact Nat.le_antisymm ((key _).mpr (Nat.le_refl _)) ((key _).mp (Nat.le_refl _))

/-- Past the end of the line every contract costs the ceiling. -/
theorem delta_past (mark c h k s β a q : Nat) (q0 : 0 < q) (past : reach c h k s β ≤ a) :
    delta mark c h k s β a q = ceil (mark * β) 10000 := by
  have line : min a (reach c h k s β) = reach c h k s β := by omega
  have line' : min (a + q) (reach c h k s β) = reach c h k s β := by omega
  have diff : area c h k s β (a + q) = area c h k s β a + 2 * unit c * β * q := by
    simp only [area, line, line']
    have : a + q - reach c h k s β = (a - reach c h k s β) + q := by omega
    rw [this, Nat.mul_add (2 * unit c * β) (a - reach c h k s β) q]
    omega
  have U := unit_pos c
  unfold delta
  rw [diff, Nat.add_sub_cancel_left]
  have e1 : mark * (2 * unit c * β * q) = (mark * β) * (2 * unit c * q) := by grind
  have e2 : q * (2 * unit c * 10000) = 10000 * (2 * unit c * q) := by grind
  rw [e1, e2]
  exact ceil_cancel (by decide) (Nat.mul_pos (Nat.mul_pos (by decide) U) q0)

/-- Below the end of the line, what a fill stays under the ceiling is the sum of its two pieces. -/
theorem area_gaps (c h k s β a q x p1 p2 : Nat) (before : a < reach c h k s β)
    (hx : x = min (a + q) (reach c h k s β)) (h1 : p1 = min a c) (h2 : p2 = min x c) :
    area c h k s β (a + q)
        + ((p2 - p1) * (2 * c * (β - h) - k * (p1 + p2))
          + (x - a - (p2 - p1)) * (2 * c * (β - h - k) - s * (a - p1 + (x - p2))))
      = area c h k s β a + 2 * c * β * q := by
  have over : h < β := by
    refine Nat.lt_of_not_le fun under => ?_
    have : reach c h k s β = 0 := by unfold reach; rw [ite_eq_left under]
    omega
  have c0 : c ≠ 0 := fun none => by
    have : reach c h k s β = 0 := by subst none; unfold reach; simp
    omega
  have uc : unit c = c := by unfold unit; rw [ite_eq_right c0]
  have la : min a (reach c h k s β) = a := by omega
  obtain ⟨short1, long1⟩ := pieces c h k s β a over
  obtain ⟨short2, long2⟩ := pieces c h k s β (a + q) over
  rw [la, ← h1] at short1 long1
  rw [← hx, ← h2] at short2 long2
  have order : a ≤ x ∧ x ≤ a + q ∧ p1 ≤ p2 ∧ p1 ≤ a ∧ p2 ≤ x ∧ a - p1 ≤ x - p2 := by
    subst h1 h2
    simp only [Nat.min_def] at hx ⊢
    split <;> split <;> split at hx <;> omega
  obtain ⟨d1, e1⟩ : ∃ d, p2 = p1 + d := ⟨p2 - p1, by omega⟩
  obtain ⟨d2, e2⟩ : ∃ d, x - p2 = (a - p1) + d := ⟨(x - p2) - (a - p1), by omega⟩
  have n1 : p2 - p1 = d1 := by omega
  have n2 : x - a - d1 = d2 := by omega
  have q3 : a + q - x = q - (d1 + d2) := by omega
  have qsum : q = d1 + d2 + (a + q - x) := by omega
  have at_a : area c h k s β a = 2 * c * h * p1 + k * (p1 * p1) + 2 * c * (h + k) * (a - p1)
      + s * ((a - p1) * (a - p1)) := by
    simp only [area, la, ← h1, uc, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  have at_b : area c h k s β (a + q) = 2 * c * h * p2 + k * (p2 * p2) + 2 * c * (h + k) * (x - p2)
      + s * ((x - p2) * (x - p2)) + 2 * c * β * (a + q - x) := by
    simp only [area, ← hx, ← h2, uc]
  -- each piece and its gap make the ceiling
  have g1 : d1 * (2 * c * h + k * (2 * p1 + d1)) + d1 * (2 * c * (β - h) - k * (p1 + p2)) = 2 * c * β * d1 := by
    have e : k * (2 * p1 + d1) = k * (p1 + p2) := by congr 1; omega
    have fits : k * (p1 + p2) ≤ 2 * c * (β - h) := by
      rw [Nat.mul_add, Nat.two_mul c, Nat.add_mul]
      exact Nat.add_le_add short1 short2
    have all : 2 * c * h + 2 * c * (β - h) = 2 * c * β := by
      rw [← Nat.mul_add]; congr 1; omega
    rw [e, ← Nat.mul_add, ← all, Nat.mul_comm _ d1]
    congr 1
    omega
  have g2 : d2 * (2 * c * (h + k) + s * (2 * (a - p1) + d2))
      + d2 * (2 * c * (β - h - k) - s * (a - p1 + (x - p2))) = 2 * c * β * d2 := by
    by_cases zero : d2 = 0
    · simp [zero]
    have some : x - p2 ≠ 0 := by omega
    obtain ⟨over', _, fits2⟩ := long2 some
    have fits1 : s * (a - p1) ≤ c * (β - h - k) := by
      by_cases z : a - p1 = 0
      · simp [z]
      · exact (long1 z).2.2
    have e : s * (2 * (a - p1) + d2) = s * (a - p1 + (x - p2)) := by congr 1; omega
    have fits : s * (a - p1 + (x - p2)) ≤ 2 * c * (β - h - k) := by
      rw [Nat.mul_add, Nat.two_mul c, Nat.add_mul]
      exact Nat.add_le_add fits1 fits2
    have all : 2 * c * (h + k) + 2 * c * (β - h - k) = 2 * c * β := by
      rw [← Nat.mul_add]; congr 1; omega
    rw [e, ← Nat.mul_add, ← all, Nat.mul_comm _ d2]
    congr 1
    omega
  have v1 := piece (2 * c * h) k p1 d1
  have v2 := piece (2 * c * (h + k)) s (a - p1) d2
  have split : 2 * c * β * q = 2 * c * β * d1 + 2 * c * β * d2 + 2 * c * β * (a + q - x) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← qsum]
  rw [n1, n2, at_a, at_b, show p2 = p1 + d1 from e1, show x - (p1 + d1) = a - p1 + d2 by omega]
  have r1 : k * (p1 + (p1 + d1)) = k * (p1 + p2) := by rw [e1]
  have r2 : s * (a - p1 + (a - p1 + d2)) = s * (a - p1 + (x - p2)) := by rw [e2]
  rw [r1, r2]
  omega

end PerpUpG0004.Matcher.Spec
