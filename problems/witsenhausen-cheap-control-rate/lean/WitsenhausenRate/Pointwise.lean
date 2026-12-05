import Mathlib

set_option autoImplicit false

namespace WitsenhausenRate

/-- Three-level first controller: `a` from `a/2` up, `-a` from `-a/2` down, `0` between. -/
noncomputable def threeF (a x : ℝ) : ℝ :=
  if a / 2 ≤ x then a else if x ≤ -(a / 2) then -a else 0

/-- Threshold estimator for the three levels: `a` from `z₀` up, `-a` from `-z₀` down,
`0` between. -/
noncomputable def threeG (a z₀ z : ℝ) : ℝ :=
  if z₀ ≤ z then a else if z ≤ -z₀ then -a else 0

theorem measurable_threeF (a : ℝ) : Measurable (threeF a) :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      measurable_const)

theorem measurable_threeG (a z₀ : ℝ) : Measurable (threeG a z₀) :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      measurable_const)

/-- The transport part: `(f(x) - x)² + 2a·1{|x| ≥ a/2 + 1} ≤ x²`. -/
theorem transport_le (a x : ℝ) (ha : 0 ≤ a) :
    (threeF a x - x) ^ 2 + 2 * a * (if a / 2 + 1 ≤ |x| then 1 else 0) ≤ x ^ 2 := by
  unfold threeF
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    split_ifs with h1 h2 h3 h4 h5 <;> nlinarith
  · rw [abs_of_nonpos hx]
    split_ifs with h1 h2 h3 h4 h5 <;> nlinarith

/-- The estimation part: the error of the threshold estimator on the three levels. -/
theorem estimation_le (a z₀ x n : ℝ) (hz : 0 ≤ z₀) (hza : z₀ ≤ a) :
    (threeF a x - threeG a z₀ (threeF a x + n)) ^ 2 ≤
      a ^ 2 * (if z₀ ≤ |n| then 1 else 0) +
        4 * a ^ 2 * ((if a / 2 ≤ |x| then 1 else 0) * (if a - z₀ ≤ |n| then 1 else 0)) := by
  have hxa : a / 2 ≤ x → a / 2 ≤ |x| := fun h ↦ h.trans (le_abs_self x)
  have hxb : x ≤ -(a / 2) → a / 2 ≤ |x| := fun h ↦ by have := neg_abs_le x; linarith
  have hn1 := le_abs_self n
  have hn2 := neg_abs_le n
  have h0 : 0 ≤ a ^ 2 * (if z₀ ≤ |n| then (1 : ℝ) else 0) := by
    split_ifs <;> positivity
  have h0' : 0 ≤ 4 * a ^ 2 * ((if a / 2 ≤ |x| then (1 : ℝ) else 0) *
      (if a - z₀ ≤ |n| then 1 else 0)) := by
    split_ifs <;> positivity
  unfold threeF
  by_cases h1 : a / 2 ≤ x
  · rw [if_pos h1, if_pos (hxa h1), one_mul]
    unfold threeG
    split_ifs with g1 g2 g3 g4 <;> nlinarith
  · rw [if_neg h1]
    by_cases h2 : x ≤ -(a / 2)
    · rw [if_pos h2, if_pos (hxb h2), one_mul]
      unfold threeG
      split_ifs with g1 g2 g3 g4 <;> nlinarith
    · rw [if_neg h2]
      unfold threeG
      split_ifs with g1 g2 g3 g4 <;> nlinarith

end WitsenhausenRate
