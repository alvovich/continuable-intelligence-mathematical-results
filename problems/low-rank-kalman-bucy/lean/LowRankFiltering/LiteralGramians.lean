import LowRankFiltering.GramianBounds
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef

/-! # Binding the uniform estimates to the actual observation and controllability matrices -/

namespace LowRankFiltering

open Matrix Set MeasureTheory intervalIntegral
open scoped Matrix.Norms.L2Operator

noncomputable def observationGramian (a l b : ℝ) : Mat3 :=
  ∫ s in 0..l, (observation * witnessTransition (a+s) b)ᵀ *
    (observation * witnessTransition (a+s) b)

noncomputable def controlGramian (a l b : ℝ) : Mat3 :=
  ∫ s in 0..l, (witnessTransition b (a+s) * input) *
    (witnessTransition b (a+s) * input)ᵀ

private noncomputable def sandwichEvaluation (z : Column) : Mat3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
  { toFun := fun M => (zᵀ * M * z) 0 0
    map_add' := by intros; simp [Matrix.mul_add,Matrix.add_mul]
    map_smul' := by intros; simp [Matrix.mul_smul,Matrix.smul_mul] }

private theorem sandwich_mul_transpose (F : Matrix (Fin 1) (Fin 3) ℝ) (z : Column) :
    (zᵀ * (Fᵀ * F) * z) 0 0 = ((F*z) 0 0)^2 := by
  have h : zᵀ * (Fᵀ * F) * z = (F*z)ᵀ * (F*z) := by
    rw [transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [h,Matrix.mul_apply,Fin.sum_univ_one,Matrix.transpose_apply,pow_two]

theorem observationGramian_quadratic (a l b : ℝ) (z : Column) :
    (zᵀ * observationGramian a l b * z) 0 0 = observationEnergy a l b z := by
  have hcont : Continuous (fun s =>
      (observation * witnessTransition (a+s) b)ᵀ * (observation * witnessTransition (a+s) b)) := by
    fun_prop
  change sandwichEvaluation z _ = _
  rw [observationGramian,← (sandwichEvaluation z).intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) 0 l), observationEnergy]
  apply intervalIntegral.integral_congr
  intro s _
  exact sandwich_mul_transpose (observation * witnessTransition (a+s) b) z

theorem controlGramian_quadratic (a l b : ℝ) (z : Column) :
    (zᵀ * controlGramian a l b * z) 0 0 = controlEnergy a l b z := by
  have hcont : Continuous (fun s =>
      (witnessTransition b (a+s) * input) * (witnessTransition b (a+s) * input)ᵀ) := by
    fun_prop
  change sandwichEvaluation z _ = _
  rw [controlGramian,← (sandwichEvaluation z).intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) 0 l), controlEnergy]
  apply intervalIntegral.integral_congr
  intro s _
  let u := witnessTransition b (a+s) * input
  have hu : uᵀ * z = (zᵀ * u)ᵀ := by
    symm
    rw [transpose_mul,transpose_transpose]
  have hg : controlFeature b z (a+s) = (zᵀ * u) 0 0 := by
    simp only [controlFeature,u,Matrix.mul_assoc]
  change (zᵀ * (u*uᵀ) * z) 0 0 = (controlFeature b z (a+s))^2
  rw [hg]
  have h : zᵀ * (u*uᵀ) * z = (zᵀ * u) * (uᵀ * z) := by
    simp only [Matrix.mul_assoc]
  rw [h, hu, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, pow_two]

theorem uniform_observabilityGramian {l : ℝ} (hl : 0 < l) (δ : ℝ) :
    ∃ m M : ℝ, 0 < m ∧ ∀ (a : ℝ) (z : Column),
      m * ‖z‖^2 ≤ (zᵀ * observationGramian a l (a+δ) * z) 0 0 ∧
        (zᵀ * observationGramian a l (a+δ) * z) 0 0 ≤ M * ‖z‖^2 := by
  simpa only [observationGramian_quadratic] using uniform_observation_windows hl δ

theorem uniform_controllabilityGramian {l : ℝ} (hl : 0 < l) :
    ∃ m M : ℝ, 0 < m ∧ ∀ (a : ℝ) (z : Column),
      m * ‖z‖^2 ≤ (zᵀ * controlGramian a l (a+l) * z) 0 0 ∧
        (zᵀ * controlGramian a l (a+l) * z) 0 0 ≤ M * ‖z‖^2 := by
  simpa only [controlGramian_quadratic] using uniform_control_windows hl

end LowRankFiltering
