-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors

/-!
# The price line, in natural numbers

What `Policy.curve` computes, as exact arithmetic, and what follows from it: the distance of a fill is at most the
ceiling and at least the half-spread, and cutting a fill saves less than a tick per contract at one mark and capacity.

`c` is the capacity, `c0` the capacity at `Init`, `h`, `k`, `s`, `β` the half-spread, the skew, the slope above the
capacity and the ceiling, all in basis points. The distance at position `x` is the line, `h + k * x / c` up to `c` and
`h + k + s * (x - c) / max c c0` above it, or `β` where that is less.

Areas under the ceiling are whole numbers in the unit `full`, which the settings and the capacity fix, also where the
line meets the ceiling at a fraction of a contract.
-/
set_option autoImplicit false

namespace PerpUpG0004.Matcher.Spec

/-! ### One straight piece of the line

It starts `g` under the ceiling and rises by `m` per `w` contracts. -/

/-- The unit of an area of such a piece. -/
def unit (m w : Nat) : Nat := 2 * max w 1 * max m 1

/-- `unit m w` times the area between the ceiling and the piece over its first `y` contracts. -/
def under (g m w y : Nat) : Nat :=
  if w * g ≤ m * y then w * g * (w * g) else max m 1 * (2 * (w * g) * y - m * (y * y))

/-- The area from `y0` to `y1` as a fraction `(numerator, denominator)`, the way the program takes it. -/
def piece (g m w y0 y1 : Nat) : Nat × Nat :=
  if w * g ≤ m * y0 then (0, 1)
  else if w * g ≤ m * y1 then ((w * g - m * y0) * (w * g - m * y0), 2 * w * m)
  else ((y1 - y0) * (2 * (w * g) - m * (y0 + y1)), 2 * w)

theorem unit_pos (m w : Nat) : 0 < unit m w :=
  Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)

theorem piece_ok (g m w y0 y1 : Nat) (order : y0 ≤ y1) :
    0 < (piece g m w y0 y1).2 ∧
      under g m w y1 * (piece g m w y0 y1).2
        = under g m w y0 * (piece g m w y0 y1).2 + (piece g m w y0 y1).1 * unit m w ∧
      (piece g m w y0 y1).1 ≤ g * (y1 - y0) * (piece g m w y0 y1).2 := by
  have up : m * y0 ≤ m * y1 := Nat.mul_le_mul_left _ order
  unfold piece under
  by_cases none : w * g ≤ m * y0
  · rw [ite_eq_left none, ite_eq_left none, ite_eq_left (Nat.le_trans none up)]
    simp
  have some : 0 < w * g := by omega
  have w0 : 0 < w := Nat.pos_of_mul_pos_right some
  have wide : max w 1 = w := by omega
  rw [ite_eq_right none, ite_eq_right none]
  by_cases meets : w * g ≤ m * y1
  · have m0 : 0 < m := by
      refine Nat.pos_of_ne_zero fun z => ?_
      rw [z, Nat.zero_mul] at meets
      omega
    have steep : max m 1 = m := by omega
    rw [ite_eq_left meets, ite_eq_left meets]
    have U : unit m w = 2 * w * m := by unfold unit; rw [wide, steep]
    obtain ⟨r, hr⟩ : ∃ r, w * g = m * y0 + r := ⟨w * g - m * y0, by omega⟩
    have left : w * g - m * y0 = r := by omega
    refine ⟨Nat.mul_pos (Nat.mul_pos (by decide) w0) m0, ?_, ?_⟩
    · dsimp only
      rw [left, U, steep]
      have low : 2 * (w * g) * y0 - m * (y0 * y0) = m * (y0 * y0) + 2 * r * y0 := by
        have : 2 * (w * g) * y0 = m * (y0 * y0) + (m * (y0 * y0) + 2 * r * y0) := by rw [hr]; grind
        omega
      have top : w * g * (w * g) = m * (m * (y0 * y0) + 2 * r * y0) + r * r := by rw [hr]; grind
      rw [low, top, Nat.add_mul]
    · dsimp only
      rw [left]
      have most : r ≤ m * (y1 - y0) := by rw [Nat.mul_sub]; omega
      have under_ : r ≤ w * g := by omega
      have := Nat.mul_le_mul under_ most
      have e : w * g * (m * (y1 - y0)) = g * (y1 - y0) * (w * m) := by grind
      have : g * (y1 - y0) * (w * m) ≤ g * (y1 - y0) * (2 * w * m) :=
        Nat.mul_le_mul_left _ (by rw [Nat.mul_assoc 2]; omega)
      omega
  · rw [ite_eq_right meets, ite_eq_right meets]
    obtain ⟨d, hd⟩ : ∃ d, y1 = y0 + d := ⟨y1 - y0, by omega⟩
    obtain ⟨r, hr⟩ : ∃ r, w * g = m * (y0 + d) + r := ⟨w * g - m * y1, by rw [← hd]; omega⟩
    have len : y1 - y0 = d := by omega
    have height : 2 * (w * g) - m * (y0 + y1) = m * d + 2 * r := by
      have : 2 * (w * g) = m * (y0 + y1) + (m * d + 2 * r) := by rw [hr, hd]; grind
      omega
    refine ⟨Nat.mul_pos (by decide) w0, ?_, ?_⟩
    · dsimp only
      rw [len, height]
      have low : 2 * (w * g) * y0 - m * (y0 * y0) = m * (y0 * y0) + 2 * m * d * y0 + 2 * r * y0 := by
        have : 2 * (w * g) * y0 = m * (y0 * y0) + (m * (y0 * y0) + 2 * m * d * y0 + 2 * r * y0) := by
          rw [hr]; grind
        omega
      have top : 2 * (w * g) * y1 - m * (y1 * y1)
          = m * (y0 * y0) + 2 * m * d * y0 + 2 * r * y0 + d * (m * d + 2 * r) := by
        have : 2 * (w * g) * y1
            = m * (y1 * y1) + (m * (y0 * y0) + 2 * m * d * y0 + 2 * r * y0 + d * (m * d + 2 * r)) := by
          rw [hr, hd]; grind
        omega
      rw [low, top]
      unfold unit
      rw [wide]
      grind
    · dsimp only
      rw [len, height]
      have : m * d + 2 * r ≤ 2 * (w * g) := by
        rw [hr, Nat.mul_add m]; omega
      have := Nat.mul_le_mul_left d this
      have e : d * (2 * (w * g)) = g * d * (2 * w) := by grind
      omega

/-- The area over a piece grows with its length, at most by the gap at its start per contract. -/
theorem under_step (g m w y0 y1 : Nat) (order : y0 ≤ y1) :
    under g m w y0 ≤ under g m w y1 ∧ under g m w y1 ≤ under g m w y0 + g * (y1 - y0) * unit m w := by
  obtain ⟨den, same, most⟩ := piece_ok g m w y0 y1 order
  refine ⟨Nat.le_of_mul_le_mul_right (c := (piece g m w y0 y1).2) (by omega) den, ?_⟩
  refine Nat.le_of_mul_le_mul_right (c := (piece g m w y0 y1).2) ?_ den
  have := Nat.mul_le_mul_right (unit m w) most
  have e : g * (y1 - y0) * (piece g m w y0 y1).2 * unit m w
      = g * (y1 - y0) * unit m w * (piece g m w y0 y1).2 := by grind
  rw [same, Nat.add_mul]
  omega

theorem under_zero (g m w : Nat) : under g m w 0 = 0 := by
  unfold under
  split
  · rename_i le
    rw [show w * g = 0 by omega]
  · simp

/-! ### The distance of one fill -/

/-- The unit of an area of the whole line: that of its two pieces. -/
def full (c c0 k s : Nat) : Nat := unit k c * unit s (max c c0)

/-- What stays under the ceiling over the first `x` contracts, in the unit `full`. -/
def gap (c c0 h k s β x : Nat) : Nat :=
  under (β - h) k c (min x c) * unit s (max c c0) + under (β - h - k) s (max c c0) (x - c) * unit k c

/-- `full` times the sum of the distance over the first `x` contracts, in basis points. -/
def area (c c0 h k s β x : Nat) : Nat := β * full c c0 k s * x - gap c c0 h k s β x

/-- `ceil (a / b)`. -/
def ceil (a b : Nat) : Nat := (a + b - 1) / b

/-- The distance, in ticks, of a fill of `q` contracts from the position `a`. -/
def delta (mark c c0 h k s β a q : Nat) : Nat :=
  ceil (mark * (area c c0 h k s β (a + q) - area c c0 h k s β a)) (q * (full c c0 k s * 10000))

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

theorem ceil_cancel {a b m : Nat} (b0 : 0 < b) (m0 : 0 < m) : ceil (a * m) (b * m) = ceil a b := by
  have key : ∀ n, ceil (a * m) (b * m) ≤ n ↔ ceil a b ≤ n := by
    intro n
    rw [ceil_le_iff (Nat.mul_pos b0 m0), ceil_le_iff b0, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right_iff m0
  exact Nat.le_antisymm ((key _).mpr (Nat.le_refl _)) ((key _).mp (Nat.le_refl _))

theorem full_pos (c c0 k s : Nat) : 0 < full c c0 k s := Nat.mul_pos (unit_pos _ _) (unit_pos _ _)

theorem gap_step (c c0 h k s β x n : Nat) :
    gap c c0 h k s β x ≤ gap c c0 h k s β (x + n) ∧
      gap c c0 h k s β (x + n) ≤ gap c c0 h k s β x + (β - h) * full c c0 k s * n := by
  have o1 : min x c ≤ min (x + n) c := by omega
  have o2 : x - c ≤ x + n - c := by omega
  have len : min (x + n) c - min x c + (x + n - c - (x - c)) = n := by omega
  have low := under_step (β - h) k c _ _ o1
  have high := under_step (β - h - k) s (max c c0) _ _ o2
  unfold gap full
  refine ⟨Nat.add_le_add (Nat.mul_le_mul_right _ low.1) (Nat.mul_le_mul_right _ high.1), ?_⟩
  have a := Nat.mul_le_mul_right (unit s (max c c0)) low.2
  have b := Nat.mul_le_mul_right (unit k c) high.2
  have g2 : (β - h - k) * (x + n - c - (x - c)) ≤ (β - h) * (x + n - c - (x - c)) :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have c2 := Nat.mul_le_mul_right (unit k c * unit s (max c c0)) g2
  have sum : (β - h) * (unit k c * unit s (max c c0)) * n
      = (β - h) * (min (x + n) c - min x c) * (unit k c * unit s (max c c0))
        + (β - h) * (x + n - c - (x - c)) * (unit k c * unit s (max c c0)) := by
    rw [← Nat.add_mul, ← Nat.mul_add, len]; grind
  have e1 : (β - h) * (min (x + n) c - min x c) * unit k c * unit s (max c c0)
      = (β - h) * (min (x + n) c - min x c) * (unit k c * unit s (max c c0)) := Nat.mul_assoc _ _ _
  have e2 : (β - h - k) * (x + n - c - (x - c)) * unit s (max c c0) * unit k c
      = (β - h - k) * (x + n - c - (x - c)) * (unit k c * unit s (max c c0)) := by grind
  rw [Nat.add_mul] at a b
  omega

theorem gap_le (c c0 h k s β x : Nat) : gap c c0 h k s β x ≤ β * full c c0 k s * x := by
  have step := (gap_step c c0 h k s β 0 x).2
  have zero : gap c c0 h k s β 0 = 0 := by simp [gap, under_zero]
  rw [zero, Nat.zero_add, Nat.zero_add] at step
  exact Nat.le_trans step (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))

/-- What a fill adds to the area is at least the half-spread and at most the ceiling on each of its contracts. -/
theorem area_step (c c0 h k s β x n : Nat) :
    area c c0 h k s β x + min h β * full c c0 k s * n ≤ area c c0 h k s β (x + n) ∧
      area c c0 h k s β (x + n) ≤ area c c0 h k s β x + β * full c c0 k s * n := by
  have := gap_step c c0 h k s β x n
  have := gap_le c c0 h k s β x
  have := gap_le c c0 h k s β (x + n)
  have : β * full c c0 k s * (x + n) = β * full c c0 k s * x + β * full c c0 k s * n := Nat.mul_add _ _ _
  have split : β * full c c0 k s * n = min h β * full c c0 k s * n + (β - h) * full c c0 k s * n := by
    rw [← Nat.add_mul, ← Nat.add_mul, show min h β + (β - h) = β by omega]
  unfold area
  omega

theorem area_mono (c c0 h k s β x n : Nat) : area c c0 h k s β x ≤ area c c0 h k s β (x + n) :=
  Nat.le_trans (Nat.le_add_right _ _) (area_step c c0 h k s β x n).1

/-- A fill is never cheaper than the half-spread and never dearer than the ceiling. -/
theorem delta_bounds (mark c c0 h k s β a q : Nat) (q0 : 0 < q) :
    ceil (mark * min h β) 10000 ≤ delta mark c c0 h k s β a q ∧
      delta mark c c0 h k s β a q ≤ ceil (mark * β) 10000 := by
  have F := full_pos c c0 k s
  have D0 : 0 < full c c0 k s * 10000 := Nat.mul_pos F (by decide)
  have den : 0 < q * (full c c0 k s * 10000) := Nat.mul_pos q0 D0
  have step := area_step c c0 h k s β a q
  unfold delta
  constructor
  · have same : ceil (mark * min h β) 10000
        = ceil (mark * min h β * (full c c0 k s * q)) (10000 * (full c c0 k s * q)) :=
      (ceil_cancel (by decide) (Nat.mul_pos F q0)).symm
    have e1 : 10000 * (full c c0 k s * q) = q * (full c c0 k s * 10000) := by grind
    have e2 : mark * min h β * (full c c0 k s * q) = mark * (min h β * full c c0 k s * q) := by grind
    rw [same, e1, e2]
    exact ceil_mono (Nat.mul_le_mul_left mark (by omega))
  · rw [ceil_le_iff den]
    refine Nat.le_trans (Nat.mul_le_mul_left mark (show _ ≤ β * full c c0 k s * q by omega)) ?_
    have := Nat.mul_le_mul_right (full c c0 k s * q) (le_ceil_mul (a := mark * β) (show 0 < 10000 by decide))
    have e1 : mark * (β * full c c0 k s * q) = mark * β * (full c c0 k s * q) := by grind
    have e2 : ceil (mark * β) 10000 * (q * (full c c0 k s * 10000))
        = ceil (mark * β) 10000 * 10000 * (full c c0 k s * q) := by grind
    omega

/-- **Cutting a fill saves less than a tick per contract**, at the same mark and capacity. -/
theorem delta_split (mark c c0 h k s β a q r : Nat) (q0 : 0 < q) (r0 : 0 < r) :
    delta mark c c0 h k s β a (q + r) * (q + r) <
      delta mark c c0 h k s β a q * q + delta mark c c0 h k s β (a + q) r * r + (q + r) := by
  have D0 : 0 < full c c0 k s * 10000 := Nat.mul_pos (full_pos _ _ _ _) (by decide)
  have first := le_ceil_mul (a := mark * (area c c0 h k s β (a + q) - area c c0 h k s β a)) (Nat.mul_pos q0 D0)
  have second := le_ceil_mul (a := mark * (area c c0 h k s β (a + q + r) - area c c0 h k s β (a + q))) (Nat.mul_pos r0 D0)
  have whole := ceil_mul_lt (a := mark * (area c c0 h k s β (a + (q + r)) - area c c0 h k s β a))
    (Nat.mul_pos (Nat.add_pos_left q0 r) D0)
  have m1 := area_mono c c0 h k s β a q
  have m2 := area_mono c c0 h k s β (a + q) r
  have sum : mark * (area c c0 h k s β (a + (q + r)) - area c c0 h k s β a) =
      mark * (area c c0 h k s β (a + q) - area c c0 h k s β a)
        + mark * (area c c0 h k s β (a + q + r) - area c c0 h k s β (a + q)) := by
    rw [← Nat.mul_add, ← Nat.add_assoc]
    congr 1
    omega
  unfold delta
  generalize ceil (mark * (area c c0 h k s β (a + q) - area c c0 h k s β a)) (q * (full c c0 k s * 10000)) = x at first ⊢
  generalize ceil (mark * (area c c0 h k s β (a + q + r) - area c c0 h k s β (a + q))) (r * (full c c0 k s * 10000)) = y
    at second ⊢
  generalize ceil (mark * (area c c0 h k s β (a + (q + r)) - area c c0 h k s β a)) ((q + r) * (full c c0 k s * 10000)) = z
    at whole ⊢
  generalize full c c0 k s * 10000 = D at first second whole
  refine Nat.lt_of_mul_lt_mul_right (a := D) ?_
  have e : (x * q + y * r + (q + r)) * D = x * (q * D) + y * (r * D) + (q + r) * D := by grind
  have e' : z * (q + r) * D = z * ((q + r) * D) := Nat.mul_assoc _ _ _
  omega

/-! ### A wider half-spread -/

theorem under_square (g m w y : Nat) (m0 : 0 < m) :
    under g m w y + (w * g - m * y) * (w * g - m * y) = w * g * (w * g) := by
  unfold under
  generalize w * g = G
  split
  · rename_i le
    rw [show G - m * y = 0 by omega]; simp
  · rename_i lt
    obtain ⟨r, hr⟩ : ∃ r, G = m * y + r := ⟨G - m * y, by omega⟩
    rw [show G - m * y = r by omega, show max m 1 = m by omega]
    have : 2 * G * y - m * (y * y) = m * (y * y) + 2 * r * y := by
      have : 2 * G * y = m * (y * y) + (m * (y * y) + 2 * r * y) := by rw [hr]; grind
      omega
    rw [this, hr]; grind

/-- The area that a piece of the fill leaves under the ceiling is no smaller for a lower line. -/
theorem under_gain (g g' m w y0 y1 : Nat) (lower : g ≤ g') (order : y0 ≤ y1) :
    under g m w y1 + under g' m w y0 ≤ under g' m w y1 + under g m w y0 := by
  have G : w * g ≤ w * g' := Nat.mul_le_mul_left _ lower
  rcases Nat.eq_zero_or_pos m with rfl | m0
  · unfold under
    simp only [Nat.zero_mul, Nat.le_zero_eq, Nat.sub_zero, Nat.zero_max]
    generalize w * g = a at G ⊢
    generalize w * g' = b at G ⊢
    obtain ⟨d, rfl⟩ : ∃ d, y1 = y0 + d := ⟨y1 - y0, by omega⟩
    have := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 G)
    have ea : 2 * a * (y0 + d) = 2 * a * y0 + 2 * a * d := Nat.mul_add _ _ _
    have eb : 2 * b * (y0 + d) = 2 * b * y0 + 2 * b * d := Nat.mul_add _ _ _
    have z : a = 0 → 2 * a * y0 = 0 ∧ 2 * a * d = 0 := fun h => by simp [h]
    have z' : b = 0 → 2 * b * y0 = 0 ∧ 2 * b * d = 0 := fun h => by simp [h]
    split <;> split <;> (try simp only [Nat.one_mul]) <;> omega
  have a0 := under_square g m w y0 m0
  have a1 := under_square g m w y1 m0
  have b0 := under_square g' m w y0 m0
  have b1 := under_square g' m w y1 m0
  have up : m * y0 ≤ m * y1 := Nat.mul_le_mul_left _ order
  generalize w * g = a at G a0 a1
  generalize w * g' = b at G b0 b1
  generalize m * y0 = u at up a0 b0
  generalize m * y1 = v at up a1 b1
  -- the difference of two squares, factor by factor
  have squares : (a - u) * (a - u) + (b - v) * (b - v) ≤ (b - u) * (b - u) + (a - v) * (a - v) := by
    obtain ⟨p, hp⟩ : ∃ p, a - u = a - v + p := ⟨a - u - (a - v), by omega⟩
    obtain ⟨q, hq⟩ : ∃ q, b - u = b - v + q := ⟨b - u - (b - v), by omega⟩
    have pq : p ≤ q := by omega
    have base : a - v ≤ b - v := by omega
    rw [hp, hq]
    generalize a - v = s at base
    generalize b - v = t at base
    have one := Nat.mul_le_mul pq pq
    have two := Nat.mul_le_mul base pq
    have e1 : (s + p) * (s + p) = s * s + 2 * (s * p) + p * p := by grind
    have e2 : (t + q) * (t + q) = t * t + 2 * (t * q) + q * q := by grind
    rw [e1, e2]; omega
  omega

/-- **A wider half-spread never brings a fill closer to the mark.** -/
theorem delta_mono {mark c c0 h h' : Nat} (k s β a q : Nat) (wider : h ≤ h') :
    delta mark c c0 h k s β a q ≤ delta mark c c0 h' k s β a q := by
  have low := Nat.mul_le_mul_right (unit s (max c c0)) (under_gain (β - h') (β - h) k c (min a c) (min (a + q) c)
    (by omega) (by omega))
  have high := Nat.mul_le_mul_right (unit k c) (under_gain (β - h' - k) (β - h - k) s (max c c0) (a - c) (a + q - c)
    (by omega) (by omega))
  rw [Nat.add_mul, Nat.add_mul] at low high
  have gaps : gap c c0 h' k s β (a + q) + gap c c0 h k s β a ≤ gap c c0 h k s β (a + q) + gap c c0 h' k s β a := by
    unfold gap; omega
  unfold delta
  refine ceil_mono (Nat.mul_le_mul_left mark ?_)
  have := gap_le c c0 h k s β a
  have := gap_le c c0 h k s β (a + q)
  have := gap_le c c0 h' k s β a
  have := gap_le c c0 h' k s β (a + q)
  have := (gap_step c c0 h k s β a q).1
  have := (gap_step c c0 h' k s β a q).1
  have : β * full c c0 k s * (a + q) = β * full c c0 k s * a + β * full c c0 k s * q := Nat.mul_add _ _ _
  unfold area
  omega

/-! ### The sum that the program takes -/

/-- Dividing what is taken off first gives the same ticks. -/
theorem ceil_shift {M D X B : Nat} (D0 : 0 < D) (B0 : 0 < B) :
    ceil (M * D - X) (D * B) = ceil (M - X / D) B := by
  have key : ∀ n, ceil (M * D - X) (D * B) ≤ n ↔ ceil (M - X / D) B ≤ n := by
    intro n
    rw [ceil_le_iff (Nat.mul_pos D0 B0), ceil_le_iff B0]
    have q := Nat.le_div_iff_mul_le (x := M - n * B) (y := X) D0
    have : (M - n * B) * D = M * D - n * (D * B) := by
      rw [Nat.sub_mul]; congr 1; grind
    generalize (M - n * B) * D = z at q this
    generalize n * (D * B) = v at this ⊢
    generalize n * B = u at q this ⊢
    generalize M * D = w at this ⊢
    generalize X / D = y at q ⊢
    omega
  exact Nat.le_antisymm ((key _).mpr (Nat.le_refl _)) ((key _).mp (Nat.le_refl _))

/-- The distance from the two pieces of a fill: `n1 / d1` below the capacity and `n2 / d2` above it stay under the
ceiling, in basis points times contracts, and `mark` times their sum per contract is rounded down once. -/
theorem delta_pieces (mark c c0 h k s β a q n1 d1 n2 d2 : Nat) (q0 : 0 < q) (D1 : 0 < d1) (D2 : 0 < d2)
    (low : under (β - h) k c (min (a + q) c) * d1 = under (β - h) k c (min a c) * d1 + n1 * unit k c)
    (high : under (β - h - k) s (max c c0) (a + q - c) * d2
      = under (β - h - k) s (max c c0) (a - c) * d2 + n2 * unit s (max c c0)) :
    delta mark c c0 h k s β a q = ceil (mark * β - mark * (n1 * d2 + n2 * d1) / (q * (d1 * d2))) 10000 := by
  have F := full_pos c c0 k s
  have D : 0 < d1 * d2 := Nat.mul_pos D1 D2
  have gaps : gap c c0 h k s β (a + q) * (d1 * d2)
      = gap c c0 h k s β a * (d1 * d2) + full c c0 k s * (n1 * d2 + n2 * d1) := by
    have l := congrArg (· * (unit s (max c c0) * d2)) low
    have r := congrArg (· * (unit k c * d1)) high
    unfold gap full
    grind
  have areas : (area c c0 h k s β (a + q) - area c c0 h k s β a) * (d1 * d2)
      = full c c0 k s * (β * (q * (d1 * d2)) - (n1 * d2 + n2 * d1)) := by
    have g1 := gap_le c c0 h k s β a
    have g2 := gap_le c c0 h k s β (a + q)
    have mono := (gap_step c c0 h k s β a q).1
    have step := (gap_step c c0 h k s β a q).2
    have diff : area c c0 h k s β (a + q) - area c c0 h k s β a
        = β * full c c0 k s * q - (gap c c0 h k s β (a + q) - gap c c0 h k s β a) := by
      have : β * full c c0 k s * (a + q) = β * full c c0 k s * a + β * full c c0 k s * q := Nat.mul_add _ _ _
      unfold area
      omega
    have inner : (gap c c0 h k s β (a + q) - gap c c0 h k s β a) * (d1 * d2)
        = full c c0 k s * (n1 * d2 + n2 * d1) := by
      rw [Nat.sub_mul]; omega
    rw [diff, Nat.sub_mul, inner, Nat.mul_sub]
    congr 1
    grind
  have Dq : 0 < q * (d1 * d2) := Nat.mul_pos q0 D
  rw [← ceil_shift Dq (by decide)]
  unfold delta
  rw [← ceil_cancel (a := mark * (area c c0 h k s β (a + q) - area c c0 h k s β a))
    (Nat.mul_pos q0 (Nat.mul_pos F (by decide))) D]
  have top : mark * (area c c0 h k s β (a + q) - area c c0 h k s β a) * (d1 * d2)
      = (mark * β * (q * (d1 * d2)) - mark * (n1 * d2 + n2 * d1)) * full c c0 k s := by
    have e : mark * β * (q * (d1 * d2)) = mark * (β * (q * (d1 * d2))) := Nat.mul_assoc _ _ _
    rw [Nat.mul_assoc, areas, e, ← Nat.mul_sub]
    grind
  have bottom : q * (full c c0 k s * 10000) * (d1 * d2) = q * (d1 * d2) * 10000 * full c c0 k s := by grind
  rw [top, bottom, ceil_cancel (Nat.mul_pos Dq (by decide)) F]

end PerpUpG0004.Matcher.Spec
