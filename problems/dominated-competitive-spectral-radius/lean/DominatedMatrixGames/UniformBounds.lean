import DominatedMatrixGames.MulticoneCertificate
import Mathlib.Analysis.Normed.Module.RCLike.Real

namespace DominatedMatrixGames

open Set ContinuousLinearMap
open scoped Matrix Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

/-- Compactness of an invertible family gives a common strictly positive lower bound on every
unit-vector image, in the Euclidean norm of the original matrix game. -/
theorem exists_uniform_vector_growth {K : Set (RealMatrix d)} (hK : IsCompact K)
    (hne : K.Nonempty) (hu : ∀ A ∈ K, IsUnit A) :
    ∃ m > 0, ∀ A ∈ K, ∀ x : EuclideanSpace ℝ d, m * ‖x‖ ≤ ‖act A x‖ := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ d) 1
  have hS : IsCompact S := isCompact_sphere _ _
  have hSne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hnorm : Continuous (fun p : RealMatrix d × EuclideanSpace ℝ d ↦ ‖act p.1 p.2‖) :=
    continuous_act.norm
  obtain ⟨⟨lo, x₀⟩, hp, hmin⟩ := (hK.prod hS).exists_isMinOn (hne.prod hSne) hnorm.continuousOn
  let m := ‖act lo x₀‖
  have hx₀ : ‖x₀‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hp.2
  have hp₀ : 0 < m := by
    apply norm_pos_iff.mpr
    intro hz
    have hz₀ : act lo 0 = 0 := by simp [act]
    have hx := act_injective_of_isUnit (hu lo hp.1) (hz.trans hz₀.symm)
    simp [hx] at hx₀
  refine ⟨m, hp₀, fun A hA x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx, act]
  · have hx' := norm_pos_iff.mpr hx
    have hxnorm : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx'.le), inv_mul_cancel₀ hx'.ne']
    have hmem : (A, ‖x‖⁻¹ • x) ∈ K ×ˢ S := by
      exact ⟨hA, by simpa [S, Metric.mem_sphere, dist_zero_right] using hxnorm⟩
    have h := hmin hmem
    change m ≤ ‖act A (‖x‖⁻¹ • x)‖ at h
    rw [act_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx'.le), inv_mul_eq_div] at h
    exact (le_div_iff₀ hx').mp h

omit [Nonempty d] in
private theorem norm_mul_left_lower {m : ℝ} (hm : 0 < m) {A : RealMatrix d}
    (hA : ∀ x : EuclideanSpace ℝ d, m * ‖x‖ ≤ ‖act A x‖) (P : RealMatrix d) :
    m * ‖P‖ ≤ ‖A * P‖ := by
  rw [mul_comm m]
  apply (le_div_iff₀ hm).mp
  rw [Matrix.cstar_norm_def]
  apply opNorm_le_bound _ (by positivity)
  intro x
  change ‖act P x‖ ≤ ‖A * P‖ / m * ‖x‖
  have h := hA (act P x)
  rw [← act_mul] at h
  have h' := h.trans ((Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ) (A * P)).le_opNorm x)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hm).mpr
  simpa only [mul_comm m, Matrix.cstar_norm_def] using h'

/-- Compact invertibility supplies a common lower factor for appended products on either side. -/
theorem exists_uniform_product_bounds {K : Set (RealMatrix d)} (hK : IsCompact K)
    (hne : K.Nonempty) (hu : ∀ A ∈ K, IsUnit A) :
    ∃ m > 0, ∃ L > 0, ∀ A ∈ K, ‖A‖ ≤ L ∧ ∀ P : RealMatrix d,
      m * ‖P‖ ≤ ‖A * P‖ ∧ m * ‖P‖ ≤ ‖P * A‖ := by
  obtain ⟨m₁, hm₁, hleft⟩ := exists_uniform_vector_growth hK hne hu
  have hT : Isometry (Matrix.transpose : RealMatrix d → RealMatrix d) := by
    apply Isometry.of_dist_eq
    intro A B
    rw [dist_eq_norm, dist_eq_norm, ← Matrix.transpose_sub, transpose_norm]
  obtain ⟨m₂, hm₂, hright⟩ := exists_uniform_vector_growth (hK.image hT.continuous)
    (hne.image Matrix.transpose) (by
      rintro _ ⟨A, hA, rfl⟩
      rw [Matrix.isUnit_transpose]
      exact hu A hA)
  obtain ⟨L, hL⟩ := hK.isBounded.exists_norm_le
  obtain ⟨lo, hlo⟩ := hne
  have hLp : 0 < L := (norm_pos_iff.mpr (hu lo hlo).ne_zero).trans_le (hL lo hlo)
  let m := min m₁ m₂
  have hm : 0 < m := lt_min hm₁ hm₂
  refine ⟨m, hm, L, hLp, fun A hA ↦ ⟨hL A hA, fun P ↦ ?_⟩⟩
  have hPl := norm_mul_left_lower hm₁ (hleft A hA) P
  have hPr := norm_mul_left_lower hm₂ (hright Aᵀ ⟨A, hA, rfl⟩) Pᵀ
  rw [← Matrix.transpose_mul, transpose_norm, transpose_norm] at hPr
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans hPl,
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans hPr⟩

end DominatedMatrixGames
