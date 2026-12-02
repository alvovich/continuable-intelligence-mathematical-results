import LowRankFiltering.TrailingBounds
import LowRankFiltering.PositiveMatrixTrace

/-! # Bounded covariance of the actual minimum-mean-square filter -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set Filter Matrix
open scoped ProbabilityTheory ENNReal NNReal Topology InnerProductSpace Matrix.Norms.L2Operator

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {W N : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (hN : IsPreBrownianReal N P)
variable {T : ℝ} (hT : 0 ≤ T) (X : Fin 3 → Lp ℝ 2 P)

noncomputable def optimalError (i : Fin 3) : Lp ℝ 2 P :=
  plantState hW hT X T i -
    condExpL2 ℝ ℝ (observationHistory_le hW hN hT X) (plantState hW hT X T i)

private theorem optimalError_centered [IsProbabilityMeasure P] (i : Fin 3) :
    ∫ ω, optimalError hW hN hT X i ω ∂P = 0 := by
  let Z := plantState hW hT X T i
  let K : Lp ℝ 2 P := condExpL2 ℝ ℝ (observationHistory_le hW hN hT X) Z
  have hI := integral_condExpL2_eq (𝕜 := ℝ) (E' := ℝ)
    (observationHistory_le hW hN hT X) Z MeasurableSet.univ (measure_ne_top P univ)
  have hEq : (∫ ω, K ω ∂P) = ∫ ω, Z ω ∂P := by simpa using hI
  change ∫ ω, (Z-K) ω ∂P = 0
  rw [integral_congr_ae (Lp.coeFn_sub Z K), Pi.sub_def,integral_sub,
    hEq,sub_self]
  · exact (Lp.memLp Z).integrable (by norm_num)
  · exact (Lp.memLp K).integrable (by norm_num)

theorem optimalError_minimal (i : Fin 3) (z : Lp ℝ 2 P)
    (hz : z ∈ lpMeas ℝ ℝ (observationHistory hW hN hT X) 2 P) :
    ‖optimalError hW hN hT X i‖ ≤ ‖plantState hW hT X T i-z‖ := by
  let U := lpMeas ℝ ℝ (observationHistory hW hN hT X) 2 P
  let : Fact (observationHistory hW hN hT X ≤ ‹MeasurableSpace Ω›) :=
    ⟨observationHistory_le hW hN hT X⟩
  let x := plantState hW hT X T i
  change ‖x - U.starProjection x‖ ≤ ‖x-z‖
  rw [Submodule.starProjection_minimal]
  apply ciInf_le _ (⟨z,hz⟩ : U)
  exact ⟨0, fun w hw => by obtain ⟨v,rfl⟩ := hw; positivity⟩

noncomputable def optimalCovariance : Mat3 :=
  lpCovariance (optimalError hW hN hT X)

theorem optimalCovariance_gram [IsProbabilityMeasure P] (i j : Fin 3) :
    optimalCovariance hW hN hT X i j =
      ⟪optimalError hW hN hT X i, optimalError hW hN hT X j⟫_ℝ := by
  exact covariance_eq_inner_of_centered _ _ (optimalError_centered hW hN hT X i)
    (optimalError_centered hW hN hT X j)

private theorem lpGram_positive (E : Fin 3 → Lp ℝ 2 P) :
    (Matrix.of (fun i j => ⟪E i,E j⟫_ℝ)).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    change ⟪E j,E i⟫_ℝ = ⟪E i,E j⟫_ℝ
    exact real_inner_comm _ _
  · intro z
    have hz : star z = z := funext (fun _ => rfl)
    rw [hz]
    calc
      0 ≤ ⟪∑ j, z j • E j, ∑ j, z j • E j⟫_ℝ := real_inner_self_nonneg
      _ = _ := by
        simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,dotProduct,
          mulVec,Matrix.of_apply,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        rw [real_inner_comm (E k) (E j)]
        ring

theorem optimalCovariance_posSemidef [IsProbabilityMeasure P] :
    (optimalCovariance hW hN hT X).PosSemidef := by
  let E := optimalError hW hN hT X
  have he : optimalCovariance hW hN hT X = Matrix.of (fun i j => ⟪E i,E j⟫_ℝ) :=
    Matrix.ext (optimalCovariance_gram hW hN hT X)
  rw [he]
  exact lpGram_positive E

theorem uniform_optimalError (X : Fin 3 → Lp ℝ 2 P) (i : Fin 3) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {T : ℝ} (hT : 0 ≤ T), ‖optimalError hW hN hT X i‖ ≤ B := by
  obtain ⟨B,hB0,hB⟩ := uniform_trailingEstimator_error hW hN (l := 1) (by norm_num) i
  obtain ⟨D,hD0,hD⟩ := uniform_earlyPlantState hW (l := 1) (by norm_num) X i
  refine ⟨max B D,hB0.trans (le_max_left _ _),?_⟩
  intro T hT
  by_cases h : 1 ≤ T
  · apply (optimalError_minimal hW hN hT X i _ (trailingEstimator_past hW hN hT X 1 i)).trans
    rw [norm_sub_rev]
    exact (hB hT X h).trans (le_max_left _ _)
  · have hz : (0 : Lp ℝ 2 P) ∈ lpMeas ℝ ℝ (observationHistory hW hN hT X) 2 P :=
      Submodule.zero_mem _
    apply (optimalError_minimal hW hN hT X i 0 hz).trans
    rw [sub_zero]
    exact (hD hT (le_of_not_ge h)).trans (le_max_right _ _)

/-- The conditional covariance in the original stochastic model is uniformly bounded. -/
theorem uniform_optimalCovariance [IsProbabilityMeasure P] (X : Fin 3 → Lp ℝ 2 P) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {T : ℝ} (hT : 0 ≤ T), ‖optimalCovariance hW hN hT X‖ ≤ B := by
  choose C hC0 hC using fun i => uniform_optimalError hW hN X i
  refine ⟨∑ i, C i^2, Finset.sum_nonneg (fun i _ => sq_nonneg (C i)),?_⟩
  intro T hT
  have hp := optimalCovariance_posSemidef hW hN hT X
  apply (LowRankFiltering.PositiveMatrixTrace.norm_le_real_trace hp).trans
  change (optimalCovariance hW hN hT X).trace ≤ _
  unfold Matrix.trace
  apply Finset.sum_le_sum
  intro i _
  change optimalCovariance hW hN hT X i i ≤ C i^2
  rw [optimalCovariance_gram,real_inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC i hT) 2

theorem stochastic_witness_optimalCovariance_bounded {X₀ : Ω → StateSpace}
    (hLaw : HasLaw X₀ (multivariateGaussian 0 (1 : Mat3)) P) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {T : ℝ} (hT : 0 ≤ T),
      ‖optimalCovariance hW hN hT (gaussianInitialLp hLaw)‖ ≤ B := by
  let : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  exact uniform_optimalCovariance hW hN (gaussianInitialLp hLaw)

end LowRankFiltering
