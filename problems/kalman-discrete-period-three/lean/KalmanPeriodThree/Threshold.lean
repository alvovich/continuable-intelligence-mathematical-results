import KalmanPeriodThree.Statement

set_option autoImplicit false

/-!
# The threshold of `3`-periodic solutions

* `SlopeRestricted.sq_le`: the incremental form `(φ a - φ b)² ≤ κ (a - b)(φ a - φ b)`.
* `G1Periodic.eqs`, `G1Periodic.of_eqs`: the periodic equation as three linear equations.
* `G1Periodic.diff₀₁`, `G1Periodic.diff₁₂`, `G1Periodic.diff₂₀`: increments of `x` through those
  of `y`, `x_i - x_{i+1} = (34 (y_i - y_{i+1}) - 59 (y_{i+1} - y_{i+2})) / 73`.
* `period_three_threshold`: below `73/34` the only `3`-periodic solution is zero.
-/

namespace KalmanPeriodThree

theorem SlopeRestricted.sq_le {κ : ℝ} {φ : ℝ → ℝ} (h : SlopeRestricted κ φ) (a b : ℝ) :
    (φ a - φ b) ^ 2 ≤ κ * (a - b) * (φ a - φ b) := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · obtain ⟨h1, h2⟩ := h.2 a b hab
    nlinarith [mul_le_mul_of_nonneg_left h2 h1]
  · simp
  · obtain ⟨h1, h2⟩ := h.2 b a hab
    nlinarith [mul_le_mul_of_nonneg_left h2 h1]

theorem zmod3_cases (s : ZMod 3) : s = 0 ∨ s = 1 ∨ s = 2 := by
  revert s; decide

theorem funext3 {f g : ZMod 3 → ℝ} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) :
    f = g := by
  funext s
  rcases zmod3_cases s with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

theorem zmod3_sub : (0 : ZMod 3) - 1 = 2 ∧ (0 : ZMod 3) - 2 = 1 ∧ (1 : ZMod 3) - 1 = 0 ∧
    (1 : ZMod 3) - 2 = 2 ∧ (2 : ZMod 3) - 1 = 1 ∧ (2 : ZMod 3) - 2 = 0 := by decide

theorem G1Periodic.eqs {y x : ZMod 3 → ℝ} (h : G1Periodic y x) :
    x 0 + 9 / 5 * x 2 + 9 / 10 * x 1 = 11 / 10 * y 2 + 3 / 5 * y 1 ∧
    x 1 + 9 / 5 * x 0 + 9 / 10 * x 2 = 11 / 10 * y 0 + 3 / 5 * y 2 ∧
    x 2 + 9 / 5 * x 1 + 9 / 10 * x 0 = 11 / 10 * y 1 + 3 / 5 * y 0 := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := zmod3_sub
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [e1, e2] at h0
  rw [e3, e4] at h1
  rw [e5, e6] at h2
  exact ⟨h0, h1, h2⟩

theorem G1Periodic.of_eqs {y x : ZMod 3 → ℝ}
    (h0 : x 0 + 9 / 5 * x 2 + 9 / 10 * x 1 = 11 / 10 * y 2 + 3 / 5 * y 1)
    (h1 : x 1 + 9 / 5 * x 0 + 9 / 10 * x 2 = 11 / 10 * y 0 + 3 / 5 * y 2)
    (h2 : x 2 + 9 / 5 * x 1 + 9 / 10 * x 0 = 11 / 10 * y 1 + 3 / 5 * y 0) : G1Periodic y x := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := zmod3_sub
  intro s
  rcases zmod3_cases s with rfl | rfl | rfl
  · rw [e1, e2]; exact h0
  · rw [e3, e4]; exact h1
  · rw [e5, e6]; exact h2

theorem G1Periodic.diff₀₁ {y x : ZMod 3 → ℝ} (h : G1Periodic y x) :
    x 0 - x 1 = (34 * (y 0 - y 1) - 59 * (y 1 - y 2)) / 73 := by
  obtain ⟨E0, E1, E2⟩ := h.eqs
  linear_combination (10 / 73) * E0 + (80 / 73) * E1 + (-90 / 73) * E2

theorem G1Periodic.diff₁₂ {y x : ZMod 3 → ℝ} (h : G1Periodic y x) :
    x 1 - x 2 = (34 * (y 1 - y 2) - 59 * (y 2 - y 0)) / 73 := by
  obtain ⟨E0, E1, E2⟩ := h.eqs
  linear_combination (-90 / 73) * E0 + (10 / 73) * E1 + (80 / 73) * E2

theorem G1Periodic.diff₂₀ {y x : ZMod 3 → ℝ} (h : G1Periodic y x) :
    x 2 - x 0 = (34 * (y 2 - y 0) - 59 * (y 0 - y 1)) / 73 := by
  obtain ⟨E0, E1, E2⟩ := h.eqs
  linear_combination (80 / 73) * E0 + (-90 / 73) * E1 + (10 / 73) * E2

/-- `x = H y` with the `3`-periodised impulse response `(1980, 722, -1461) / 2701`. -/
theorem G1Periodic.x₀ {y x : ZMod 3 → ℝ} (h : G1Periodic y x) :
    x 0 = (1980 * y 0 - 1461 * y 1 + 722 * y 2) / 2701 := by
  obtain ⟨E0, E1, E2⟩ := h.eqs
  linear_combination (-620 / 2701) * E0 + (2340 / 2701) * E1 + (-990 / 2701) * E2

theorem G1Periodic.x₁ {y x : ZMod 3 → ℝ} (h : G1Periodic y x) :
    x 1 = (722 * y 0 + 1980 * y 1 - 1461 * y 2) / 2701 := by
  obtain ⟨E0, E1, E2⟩ := h.eqs
  linear_combination (-990 / 2701) * E0 + (-620 / 2701) * E1 + (2340 / 2701) * E2

theorem G1Periodic.x₂ {y x : ZMod 3 → ℝ} (h : G1Periodic y x) :
    x 2 = (-1461 * y 0 + 722 * y 1 + 1980 * y 2) / 2701 := by
  obtain ⟨E0, E1, E2⟩ := h.eqs
  linear_combination (2340 / 2701) * E0 + (-990 / 2701) * E1 + (-620 / 2701) * E2

theorem eq_zero_of_mul_sq_nonpos {ε x : ℝ} (hε : 0 < ε) (h : ε * x ^ 2 ≤ 0) : x = 0 := by
  have h2 : x ^ 2 ≤ 0 := by
    by_contra hp
    nlinarith [mul_pos hε (lt_of_not_ge hp)]
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h2 (sq_nonneg x))

/-- Three increments with sum zero, each in the double cone `ε a² ≤ r a b`, `ε > 0`, vanish. -/
theorem cone_zero {ε r a b c : ℝ} (hε : 0 < ε) (habc : a + b + c = 0)
    (q1 : ε * a ^ 2 ≤ r * (a * b)) (q2 : ε * b ^ 2 ≤ r * (b * c))
    (q3 : ε * c ^ 2 ≤ r * (c * a)) : a = 0 ∧ b = 0 ∧ c = 0 := by
  rcases lt_or_ge r 0 with hr | hr
  · have hab : a * b ≤ 0 := by
      by_contra hp
      nlinarith [mul_nonneg hε.le (sq_nonneg a), mul_neg_of_neg_of_pos hr (lt_of_not_ge hp)]
    have hbc : b * c ≤ 0 := by
      by_contra hp
      nlinarith [mul_nonneg hε.le (sq_nonneg b), mul_neg_of_neg_of_pos hr (lt_of_not_ge hp)]
    have hca : c * a ≤ 0 := by
      by_contra hp
      nlinarith [mul_nonneg hε.le (sq_nonneg c), mul_neg_of_neg_of_pos hr (lt_of_not_ge hp)]
    have hprod : (a * b * c) ^ 2 ≤ 0 := by
      have h1 : 0 ≤ (a * b) * (b * c) := mul_nonneg_of_nonpos_of_nonpos hab hbc
      have h2 : (a * b) * (b * c) * (c * a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 hca
      nlinarith [h2]
    have h0 : a * b * c = 0 :=
      pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm hprod (sq_nonneg _))
    rcases mul_eq_zero.1 h0 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · subst h
        have hc : c = 0 := eq_zero_of_mul_sq_nonpos hε (by simpa using q3)
        subst hc
        exact ⟨rfl, by linarith, rfl⟩
      · subst h
        have ha : a = 0 := eq_zero_of_mul_sq_nonpos hε (by simpa using q1)
        subst ha
        exact ⟨rfl, rfl, by linarith⟩
    · subst h
      have hb : b = 0 := eq_zero_of_mul_sq_nonpos hε (by simpa using q2)
      subst hb
      exact ⟨by linarith, rfl, rfl⟩
  · have hc : c = -a - b := by linarith
    subst hc
    have hS : ε * (a ^ 2 + b ^ 2 + (-a - b) ^ 2) ≤ 0 := by
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a + b)]
    have hS' : a ^ 2 + b ^ 2 + (-a - b) ^ 2 ≤ 0 := by
      by_contra hp
      nlinarith [mul_pos hε (lt_of_not_ge hp)]
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (-a - b)]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (-a - b)]
    subst ha; subst hb
    exact ⟨rfl, rfl, by ring⟩

/-- Below `73/34` the autonomous loop has no nonzero `3`-periodic solution, for any member of
`Δ₁(0, κ)`. -/
theorem period_three_threshold {κ : ℝ} (hκ : κ < 73 / 34) {φ : ℝ → ℝ} (hφ : SlopeRestricted κ φ)
    {x y : ZMod 3 → ℝ} (hp : G1Periodic y x) (hy : ∀ s, y s = φ (x s)) : x = 0 ∧ y = 0 := by
  have P01 := hφ.sq_le (x 0) (x 1)
  have P12 := hφ.sq_le (x 1) (x 2)
  have P20 := hφ.sq_le (x 2) (x 0)
  have Z0 := hφ.sq_le (x 0) 0
  rw [← hy 0, ← hy 1, hp.diff₀₁] at P01
  rw [← hy 1, ← hy 2, hp.diff₁₂] at P12
  rw [← hy 2, ← hy 0, hp.diff₂₀] at P20
  rw [← hy 0, hφ.1] at Z0
  have q1 : (73 - 34 * κ) * (y 0 - y 1) ^ 2 ≤ (-59 * κ) * ((y 0 - y 1) * (y 1 - y 2)) := by
    linear_combination 73 * P01
  have q2 : (73 - 34 * κ) * (y 1 - y 2) ^ 2 ≤ (-59 * κ) * ((y 1 - y 2) * (y 2 - y 0)) := by
    linear_combination 73 * P12
  have q3 : (73 - 34 * κ) * (y 2 - y 0) ^ 2 ≤ (-59 * κ) * ((y 2 - y 0) * (y 0 - y 1)) := by
    linear_combination 73 * P20
  obtain ⟨ha, hb, -⟩ := cone_zero (by linarith) (by ring) q1 q2 q3
  have y1 : y 1 = y 0 := by linarith
  have y2 : y 2 = y 0 := by linarith
  have hx0 := hp.x₀
  rw [y1, y2] at hx0
  rw [hx0] at Z0
  have hy0 : y 0 = 0 := by
    have : (37 - 17 * κ) * y 0 ^ 2 ≤ 0 := by linear_combination 37 * Z0
    have hpos : 0 < 37 - 17 * κ := by linarith
    nlinarith [sq_nonneg (y 0), mul_nonneg hpos.le (sq_nonneg (y 0))]
  have yz : y = 0 := funext3 hy0 (by rw [y1, hy0]; rfl) (by rw [y2, hy0]; rfl)
  subst yz
  have a0 := hp.x₀
  have a1 := hp.x₁
  have a2 := hp.x₂
  simp only [Pi.zero_apply, mul_zero, sub_zero, add_zero, zero_div] at a0 a1 a2
  exact ⟨funext3 a0 a1 a2, rfl⟩

end KalmanPeriodThree
