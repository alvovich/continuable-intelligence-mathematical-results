import LowRankFiltering.Dynamics
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Exact norm and reduced-scalar bounds for the periodic filtering witness -/

namespace LowRankFiltering

open Matrix
open scoped Matrix.Norms.L2Operator

private theorem norm_fin_one (X : Matrix (Fin 1) (Fin 1) ℝ) : ‖X‖ = |X 0 0| := by
  have h : X = Matrix.diagonal (fun _ => X 0 0) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  calc
    ‖X‖ = ‖Matrix.diagonal (fun _ : Fin 1 => X 0 0)‖ := congrArg norm h
    _ = ‖fun _ : Fin 1 => X 0 0‖ := Matrix.l2_opNorm_diagonal _
    _ = |X 0 0| := by rw [pi_norm_const, Real.norm_eq_abs]

/-- The covariance equation with identity initial covariance forces this operator norm bound. -/
theorem covariance_opNorm_lower (V : ℝ → Mat3) (gain : ℝ → ℝ)
    (hV : ∀ t ≥ 0, EntryDerivative V
      (actualCovarianceRhs (plant t) (input * inputᵀ) observation (reducedGain (gain t))
        (V t)) t)
    (h₀ : V 0 = 1) (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (2 * t) ≤ ‖V t‖ := by
  let u := rotation t * unstableMode
  have hgram : uᵀ * u = unstableModeᵀ * unstableMode := by
    simp only [u, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rotation t)ᵀ,
      rotation_transpose_mul, Matrix.one_mul]
  have hadj : uᴴ = uᵀ := by ext; rfl
  have hu : ‖u‖ * ‖u‖ = 5 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hadj, hgram, norm_fin_one,
      unstable_mode_initial_variance, abs_of_nonneg (by norm_num)]
  have hnorm : modeVariance V t ≤ 5 * ‖V t‖ := by
    calc
      modeVariance V t ≤ ‖uᵀ * V t * u‖ := by
        rw [norm_fin_one]
        exact le_abs_self _
      _ ≤ ‖uᵀ * V t‖ * ‖u‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖uᵀ‖ * ‖V t‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = (‖u‖ * ‖u‖) * ‖V t‖ := by
        rw [← hadj, Matrix.l2_opNorm_conjTranspose]
        ring
      _ = 5 * ‖V t‖ := by rw [hu]
  exact le_of_mul_le_mul_left ((mode_variance_lower V gain hV h₀ t ht).trans hnorm) (by norm_num)

/-- A global scalar solution for the reduced Riccati equation, with value one at time zero. -/
noncomputable def reducedSolution (t : ℝ) : ℝ :=
  let z := Real.exp (-2 * Real.sqrt 2 * t)
  1 + Real.sqrt 2 * ((1 - z) / (1 + z))

theorem reduced_solution_zero : reducedSolution 0 = 1 := by simp [reducedSolution]

theorem reduced_solution_bounds (t : ℝ) (ht : 0 ≤ t) :
    1 ≤ reducedSolution t ∧ reducedSolution t ≤ 1 + Real.sqrt 2 := by
  let z := Real.exp (-2 * Real.sqrt 2 * t)
  have hz : 0 < z := Real.exp_pos _
  have hle : z ≤ 1 := Real.exp_le_one_iff.mpr (by
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by norm_num) (Real.sqrt_nonneg _)) ht)
  have hq0 : 0 ≤ (1 - z) / (1 + z) := div_nonneg (sub_nonneg.mpr hle) (by linarith)
  have hq1 : (1 - z) / (1 + z) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  change 1 ≤ 1 + Real.sqrt 2 * ((1 - z) / (1 + z)) ∧
    1 + Real.sqrt 2 * ((1 - z) / (1 + z)) ≤ 1 + Real.sqrt 2
  exact ⟨le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) hq0),
    add_le_add_right (mul_le_of_le_one_right (Real.sqrt_nonneg _) hq1) 1⟩

theorem reduced_solution_derivative (t : ℝ) :
    HasDerivAt reducedSolution (2 * reducedSolution t + 1 - (reducedSolution t) ^ 2) t := by
  let a := Real.sqrt 2
  let z (s : ℝ) := Real.exp (-2 * a * s)
  have hz : HasDerivAt z (z t * ((-2 * a) * 1)) t :=
    ((hasDerivAt_id t).const_mul (-2 * a)).exp
  have hden : 1 + z t ≠ 0 := by
    have hp : 0 < z t := Real.exp_pos _
    linarith
  have hq := ((hasDerivAt_const t (1 : ℝ)).sub hz).div
    ((hasDerivAt_const t (1 : ℝ)).add hz) hden
  have hd := (hasDerivAt_const t (1 : ℝ)).add (hq.const_mul a)
  refine hd.congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  change 0 + a * (((0 - z t * ((-2 * a) * 1)) * (1 + z t) -
    (1 - z t) * (0 + z t * ((-2 * a) * 1))) / (1 + z t) ^ 2) =
    2 * (1 + a * ((1 - z t) / (1 + z t))) + 1 -
      (1 + a * ((1 - z t) / (1 + z t))) ^ 2
  field_simp
  have ha : a ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (z t ^ 2 + 2 * z t + 1) * ha

/-- The covariance lifted from the scalar filter in its fixed leading line. -/
noncomputable def liftedSolution (t : ℝ) : Mat3 :=
  reducedSolution t • (dominant * dominantᵀ)

private theorem lifted_diagonal (t : ℝ) :
    liftedSolution t = Matrix.diagonal (fun i => if i = 0 then reducedSolution t else 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [liftedSolution, dominant, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.transpose_apply, Fin.sum_univ_one]

theorem lifted_rank_one (t : ℝ) (ht : 0 ≤ t) : (liftedSolution t).rank = 1 := by
  rw [lifted_diagonal, Matrix.rank_diagonal]
  have hp : reducedSolution t ≠ 0 :=
    ne_of_gt (zero_lt_one.trans_le (reduced_solution_bounds t ht).1)
  let S := {i : Fin 3 // (if i = 0 then reducedSolution t else 0) ≠ 0}
  have hindex (x : S) : x.val = 0 := by
    by_contra hn
    exact x.property (if_neg hn)
  let x₀ : S := ⟨0, by
    rw [if_pos rfl]
    exact hp⟩
  exact @Fintype.card_unique S ⟨⟨x₀⟩, fun x => Subtype.ext (hindex x)⟩ _

theorem lifted_opNorm_bound (t : ℝ) (ht : 0 ≤ t) :
    ‖liftedSolution t‖ ≤ 1 + Real.sqrt 2 := by
  rw [lifted_diagonal, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  split_ifs with hi
  · rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (reduced_solution_bounds t ht).1)]
    exact (reduced_solution_bounds t ht).2
  · simp only [norm_zero]
    positivity

end LowRankFiltering
