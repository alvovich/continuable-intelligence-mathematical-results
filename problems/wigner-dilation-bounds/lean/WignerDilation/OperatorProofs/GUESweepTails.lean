import WignerDilation.OperatorProofs.GUESweepEvents

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal

noncomputable section

private theorem measure_gaussianAbs_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) μ) (N : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    μ {ω | a * Real.sqrt N < |X ω|} ≤
      ENNReal.ofReal (Real.exp (-(a ^ 2 / 4) * (N : ℝ)) * (Real.sqrt (1 - 2 * (1 / 4)))⁻¹) := by
  let Z (ω : Ω) := X ω ^ 2
  have hi : Integrable (fun ω ↦ Real.exp ((1 / 4) * Z ω)) μ := by
    let f (x : ℝ) := Real.exp ((1 / 4) * x ^ 2)
    have hF : Integrable f (μ.map X) := by
      rw [hX.map_eq]
      exact integrable_exp_gaussian_sq (1 / 4) (by norm_num)
    exact hF.comp_aemeasurable hX.aemeasurable
  have hm : mgf Z μ (1 / 4) = (Real.sqrt (1 - 2 * (1 / 4)))⁻¹ := by
    rw [← mgf_gaussian_sq (1 / 4) (by norm_num)]
    exact hX.integral_comp (f := fun x : ℝ ↦ Real.exp ((1 / 4) * x ^ 2)) (by fun_prop)
  have hs : {ω | a * Real.sqrt N < |X ω|} ⊆ {ω | a ^ 2 * (N : ℝ) ≤ Z ω} := by
    intro ω hω
    have hPow := pow_le_pow_left₀ (by positivity : 0 ≤ a * Real.sqrt (N : ℝ)) hω.le 2
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (N : ℝ)), sq_abs] at hPow
    exact hPow
  apply (measure_mono hs).trans
  have h := measure_ge_le_exp_mul_mgf (X := Z) (a ^ 2 * (N : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 4) hi
  rw [hm] at h
  have hEq : -(1 / 4 : ℝ) * (a ^ 2 * N) = -(a ^ 2 / 4) * N := by ring
  rw [hEq] at h
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal h)

/-- For an original variance scale (N), every boundary of width at most (N)
has an exponential failure bound, uniform in its position in the sweep. -/
theorem measure_gueSafeBoundary_compl_le (N n : ℕ) (hn : n ≤ N) (a δ : ℝ)
    (ha : 0 ≤ a) (hδ : 0 < δ) :
    standardGaussianCoordinates (GUEBoundary n) (gueSafeBoundary N n a (1 + δ))ᶜ ≤
      ENNReal.ofReal (Real.exp (-(a ^ 2 / 4) * (N : ℝ)) * (Real.sqrt (1 - 2 * (1 / 4)))⁻¹) +
      ENNReal.ofReal (Real.exp (-(δ / (2 * (2 + δ)) * δ) * (N : ℝ))) := by
  let μ := standardGaussianCoordinates (GUEBoundary n)
  let : IsProbabilityMeasure μ := by unfold μ standardGaussianCoordinates; infer_instance
  let X (g : GUEBoundary n → ℝ) := g (gueDiagonalIndex n)
  have hX : HasLaw X (gaussianReal 0 1) μ := by
    have h := measurePreserving_eval (fun _ : GUEBoundary n ↦ gaussianReal 0 1) (gueDiagonalIndex n)
    exact ⟨h.measurable.aemeasurable, h.map_eq⟩
  let Y (g : GUEBoundary n → ℝ) := ∑ p : Fin n × Bool, g (gueEdgeIndex p) ^ 2
  have hSub : (gueSafeBoundary N n a (1 + δ))ᶜ ⊆
      {g | a * Real.sqrt N < |X g|} ∪ {g | 2 * (N : ℝ) * (1 + δ) ≤ Y g} := by
    intro g hg
    change ¬ (|X g| ≤ a * Real.sqrt N ∧ Y g ≤ 2 * (N : ℝ) * (1 + δ) ^ 2) at hg
    by_cases h : |X g| ≤ a * Real.sqrt N
    · have h' := (not_le.mp fun hY ↦ hg ⟨h, hY⟩).le
      have hb : 1 + δ ≤ (1 + δ) ^ 2 := by nlinarith [sq_nonneg δ]
      exact Or.inr ((mul_le_mul_of_nonneg_left hb (by positivity)).trans h')
    · exact Or.inl (not_le.mp h)
  have hCard : Fintype.card (Fin n × Bool) ≤ 2 * N := by
    simpa [Fintype.card_prod, mul_comm] using Nat.mul_le_mul_left 2 hn
  have hChi := measure_sum_gaussian_sq_upperEdge (gaussianLaw_gueEdgeCoordinates n).1
    (gaussianLaw_gueEdgeCoordinates n).2 N hCard δ hδ
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add
    (measure_gaussianAbs_tail hX N a ha) ?_))
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal hChi)

/-- The sum of the two boundary tail estimates, with a common original variance scale. -/
def gueSweepFailureCost (N : ℕ) (a δ : ℝ) : ℝ :=
  Real.exp (-(a ^ 2 / 4) * (N : ℝ)) * (Real.sqrt (1 - 2 * (1 / 4)))⁻¹ +
    Real.exp (-(δ / (2 * (2 + δ)) * δ) * (N : ℝ))

theorem gueSweepFailureCost_nonneg (N : ℕ) (a δ : ℝ) : 0 ≤ gueSweepFailureCost N a δ := by
  unfold gueSweepFailureCost
  positivity

/-- The measurable sweep fails with probability at most its dimension times the
uniform current-boundary failure estimate. This uses no independence across sizes. -/
theorem measure_gueSafeSweep_compl_le (N : ℕ) (a δ : ℝ) (ha : 0 ≤ a) (hδ : 0 < δ) :
    ∀ n : ℕ, n ≤ N →
      standardGaussianCoordinates (Fin n × Fin n) (gueSafeSweep N a (1 + δ) n)ᶜ ≤
        (n : ℝ≥0∞) * ENNReal.ofReal (gueSweepFailureCost N a δ)
  | 0, _ => by simp [gueSafeSweep]
  | 1, _ => by
    let μ := standardGaussianCoordinates (Fin 1 × Fin 1)
    let : IsProbabilityMeasure μ := by unfold μ standardGaussianCoordinates; infer_instance
    have hX : HasLaw (fun g : Fin 1 × Fin 1 → ℝ ↦ g (0, 0)) (gaussianReal 0 1) μ := by
      have h := measurePreserving_eval (fun _ : Fin 1 × Fin 1 ↦ gaussianReal 0 1) (0, 0)
      exact ⟨h.measurable.aemeasurable, h.map_eq⟩
    have hSet : (gueSafeSweep N a (1 + δ) 1)ᶜ = {g : Fin 1 × Fin 1 → ℝ |
        a * Real.sqrt N < |g (0, 0)|} := by
      ext g
      change (¬ |g (0, 0)| ≤ a * Real.sqrt N) ↔ a * Real.sqrt N < |g (0, 0)|
      exact not_le
    rw [hSet, Nat.cast_one, one_mul]
    refine (measure_gaussianAbs_tail hX N a ha).trans (ENNReal.ofReal_le_ofReal ?_)
    unfold gueSweepFailureCost
    exact le_add_of_nonneg_right (by positivity)
  | n + 2, hn => by
    have hn' : n + 1 ≤ N := by omega
    have hBoundary := measure_gueSafeBoundary_compl_le N (n + 1) hn' a δ ha hδ
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hBoundary
    have hTail := measure_gueSafeSweep_compl_le N a δ ha hδ (n + 1) hn'
    refine (measure_gueSafeSweep_compl_succ_le N n a (1 + δ)).trans ?_
    calc
      _ ≤ ENNReal.ofReal (gueSweepFailureCost N a δ) +
          ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (gueSweepFailureCost N a δ) :=
        add_le_add hBoundary hTail
      _ = _ := by
        rw [show (n + 2 : ℕ) = 1 + (n + 1) from by omega]
        simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]

end

end WignerDilation.OperatorProofs
