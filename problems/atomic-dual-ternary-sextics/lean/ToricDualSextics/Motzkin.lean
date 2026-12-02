import ToricDualSextics.Certificate
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Nonnegative form excluded by the certificate

The arithmetic-geometric mean inequality proves nonnegativity everywhere.
The separating functional therefore has no positive representing measure.
-/

open MvPolynomial

namespace ToricDualSextics

theorem eval_exponent (x y z : ℝ) (i j k : ℕ) (c : ℝ) :
    eval ![x, y, z] (monomial (exponent i j k) c) = c * (x ^ i * y ^ j * z ^ k) := by
  rw [eval_monomial]
  unfold exponent
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  simp [Finsupp.prod_single_index, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem eval_motzkin (x y z : ℝ) :
    eval ![x, y, z] motzkin = x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 + z ^ 6 -
      3 * (x ^ 2 * y ^ 2 * z ^ 2) := by
  simp [motzkin, eval_exponent]

theorem motzkin_nonnegative (x y z : ℝ) : 0 ≤ eval ![x, y, z] motzkin := by
  rw [eval_motzkin]
  let p := x ^ 4 * y ^ 2
  let q := x ^ 2 * y ^ 4
  let r := z ^ 6
  let g := x ^ 2 * y ^ 2 * z ^ 2
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hprod : p * q * r = g ^ 3 := by dsimp [p, q, r, g]; ring
  have hmean := Real.geom_mean_le_arith_mean3_weighted
    (w₁ := 1 / 3) (w₂ := 1 / 3) (w₃ := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) hp hq hr (by norm_num)
  rw [← Real.mul_rpow hp hq, ← Real.mul_rpow (mul_nonneg hp hq) hr, hprod] at hmean
  have hroot : (g ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = g := by
    simpa only [Nat.cast_ofNat, one_div] using
      Real.pow_rpow_inv_natCast hg (by decide : (3 : ℕ) ≠ 0)
  rw [hroot] at hmean
  change 0 ≤ p + q + r - 3 * g
  linarith

theorem motzkin_not_in_C4 : ¬ InC4 motzkin := by
  intro hm
  exact (not_lt_of_ge (separator_in_dual _ hm)) motzkin_value_negative

/-- No nonnegative finite sum of point evaluations represents the separator. -/
theorem no_positive_point_representation {ι : Type*} [Fintype ι]
    (nodes : ι → Fin 3 → ℝ) (weights : ι → ℝ) (hw : ∀ i, 0 ≤ weights i) :
    ¬ (∀ f : Form, separator f = ∑ i, weights i * eval (nodes i) f) := by
  intro he
  have hn : 0 ≤ separator motzkin := by
    rw [he]
    apply Finset.sum_nonneg
    intro i _
    have hcoords : ![nodes i 0, nodes i 1, nodes i 2] = nodes i := by
      ext j
      fin_cases j <;> rfl
    exact mul_nonneg (hw i) (hcoords ▸ motzkin_nonnegative _ _ _)
  exact (not_lt_of_ge hn) motzkin_value_negative

/-- A measure on any parameter space mapping to the original coordinates
cannot represent even the single Motzkin evaluation of the separator. -/
theorem no_positive_measure_representation {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (nodes : α → Fin 3 → ℝ) :
    separator motzkin ≠ ∫ x, eval (nodes x) motzkin ∂μ := by
  intro he
  have hn : 0 ≤ ∫ x, eval (nodes x) motzkin ∂μ := by
    apply MeasureTheory.integral_nonneg
    intro x
    have hcoords : ![nodes x 0, nodes x 1, nodes x 2] = nodes x := by
      ext j
      fin_cases j <;> rfl
    change 0 ≤ eval (nodes x) motzkin
    rw [← hcoords]
    exact motzkin_nonnegative _ _ _
  rw [← he] at hn
  exact (not_lt_of_ge hn) motzkin_value_negative

end ToricDualSextics
