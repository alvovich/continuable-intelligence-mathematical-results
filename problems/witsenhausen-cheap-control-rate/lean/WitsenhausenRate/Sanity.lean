import WitsenhausenRate.Bounds

set_option autoImplicit false

/-!
# Sanity checks for the statement

The null pair costs `k² s²` (the first controller does nothing), the gap never
exceeds `s²`, `J*` is finite and the gap is positive, and the two exponents meet at
`s = (1 + √2) / 2`, where `θ₃ = 2`.
-/

namespace WitsenhausenRate

open MeasureTheory ProbabilityTheory Real

/-- Satisfiability of the side conditions of `Statement`: `s = k = 1` and `s = ε = 1`. -/
theorem main_witness :
    (∃ (s k : ℝ) (_ : 0 < s) (_ : 0 < k), True) ∧
      (∃ (s : ℝ) (_ : 1 / 2 < s) (ε : ℝ) (_ : 0 < ε), True) :=
  ⟨⟨1, 1, one_pos, one_pos, trivial⟩, ⟨1, by norm_num, 1, one_pos, trivial⟩⟩

/-- The null pair `f = 0`, `g = 0` costs exactly `k² s²`. -/
theorem cost_null (s k : ℝ) :
    cost s k (fun x ↦ 0 * x) (fun _ ↦ 0) = ENNReal.ofReal (k ^ 2 * s ^ 2) := by
  rw [cost_linear]
  congr 1
  ring

/-- `J*(k) ≤ k² s²`. -/
theorem Jstar_le_null (s k : ℝ) : Jstar s k ≤ ENNReal.ofReal (k ^ 2 * s ^ 2) :=
  (Jstar_le_cost s k (by fun_prop) measurable_const).trans (cost_null s k).le

/-- The gap is at most `s²`. -/
theorem Gstar_le_sq (s k : ℝ) : Gstar s k ≤ s ^ 2 := by
  unfold Gstar
  have : 0 ≤ (Jstar s k).toReal / k ^ 2 := div_nonneg ENNReal.toReal_nonneg (sq_nonneg k)
  linarith

/-- The gap is positive for `s > 0`, `k > 0`, so `ln (s² - J*/k²)` is defined. -/
theorem Gstar_pos (s k : ℝ) (hs : 0 < s) (hk : 0 < k) : 0 < Gstar s k :=
  lt_of_lt_of_le (by positivity) (gaussian_clause s k hs hk).2

/-- The crossover: `θ₃((1 + √2) / 2) = 2`. -/
theorem theta3_crossover : theta3 ((1 + √2) / 2) = 2 := by
  have ht : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hpos : 0 < √2 := sqrt_pos.mpr (by norm_num)
  unfold theta3
  have hden : (4 * ((1 + √2) / 2) ^ 2 - 1) ^ 2 ≠ 0 := by
    have : 4 * ((1 + √2) / 2) ^ 2 - 1 = 2 + 2 * √2 := by linear_combination ht
    rw [this]
    positivity
  rw [div_eq_iff hden]
  linear_combination (-2 * √2 ^ 2 - 8 * √2 - 4) * ht

end WitsenhausenRate
