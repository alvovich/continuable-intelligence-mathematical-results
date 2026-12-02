import WignerDilation.OperatorProofs.GaussianSquareTail

namespace WignerDilation.OperatorProofs

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

noncomputable section

variable {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
  {μ : Measure Ω} {Z : κ → Ω → ℝ}

private theorem gaussian_sq_mgf_le_exp (t : ℝ) (ht : t < 1 / 2) :
    (Real.sqrt (1 - 2 * t))⁻¹ ≤ Real.exp (t / (1 - 2 * t)) := by
  let r := 1 - 2 * t
  have hr : 0 < r := by dsimp [r]; linarith
  change (Real.sqrt r)⁻¹ ≤ _
  apply (Real.log_le_log_iff (inv_pos.mpr (Real.sqrt_pos.mpr hr)) (Real.exp_pos _)).mp
  rw [Real.log_inv, Real.log_sqrt hr.le, Real.log_exp]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at h
  have he : r⁻¹ - 1 = 2 * (t / r) := by
    field_simp
    dsimp [r]
    ring
  rw [he] at h
  linarith

/-- Uniform exponential tail for any number of Gaussian squares up to (2N), at the
upper threshold (2N(1+delta)). -/
theorem measure_sum_gaussian_sq_upperEdge (hi : iIndepFun Z μ)
    (hz : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ) (N : ℕ)
    (hCard : Fintype.card κ ≤ 2 * N) (δ : ℝ) (hδ : 0 < δ) :
    μ.real {ω | 2 * (N : ℝ) * (1 + δ) ≤ ∑ i, Z i ω ^ 2} ≤
      Real.exp (-(δ / (2 * (2 + δ)) * δ) * (N : ℝ)) := by
  let t := δ / (2 * (2 + δ))
  have hDen : 0 < 2 + δ := by linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t < 1 / 2 := by
    dsimp [t]
    apply (div_lt_iff₀ (by positivity : 0 < 2 * (2 + δ))).mpr
    linarith
  have hr : 0 < 1 - 2 * t := by linarith
  have he : t / (1 - 2 * t) = t * (1 + δ / 2) := by
    apply (div_eq_iff hr.ne').mpr
    dsimp [t]
    field_simp
    ring
  have hCard' : (Fintype.card κ : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hCard
  have hPow : ((Real.sqrt (1 - 2 * t))⁻¹) ^ Fintype.card κ ≤
      Real.exp ((2 * (N : ℝ)) * (t / (1 - 2 * t))) := by
    calc
      _ ≤ (Real.exp (t / (1 - 2 * t))) ^ Fintype.card κ :=
        pow_le_pow_left₀ (by positivity) (gaussian_sq_mgf_le_exp t ht') _
      _ = Real.exp ((Fintype.card κ : ℝ) * (t / (1 - 2 * t))) := by rw [Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCard' (by positivity))
  refine (measure_sum_gaussian_sq_ge_le hi hz _ t ht.le ht').trans ?_
  calc
    _ ≤ Real.exp (-t * (2 * (N : ℝ) * (1 + δ))) *
        Real.exp ((2 * (N : ℝ)) * (t / (1 - 2 * t))) :=
      mul_le_mul_of_nonneg_left hPow (by positivity)
    _ = _ := by rw [← Real.exp_add, he]; congr 1; ring

end

end WignerDilation.OperatorProofs
