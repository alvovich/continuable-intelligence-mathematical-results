import LowRankFiltering.GaussianProjection
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # The closed Gaussian span of true square-integrable Gaussian source variables -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set Filter Matrix
open scoped ProbabilityTheory ENNReal NNReal Topology InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem gaussianReal_norm_rescale {c : ℝ} :
    (gaussianReal 0 1).map (fun x => c * x) =
      gaussianReal 0 (c^2).toNNReal := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _)).symm

set_option maxHeartbeats 1000000 in
-- Match the two weak law limits from the L² variables and from their standard-Gaussian rescalings.
/-- Centered Gaussian variables retain their law under convergence in mean square. -/
theorem isClosed_centeredGaussian : IsClosed
    {x : Lp ℝ 2 P | P.map (x : Ω → ℝ) = gaussianReal 0 ((‖x‖) ^ 2).toNNReal} := by
  apply isSeqClosed_iff_isClosed.mp
  intro u x hu hx
  have hA := (tendstoInMeasure_of_tendsto_Lp hx).tendstoInDistribution
    (fun n => (Lp.stronglyMeasurable (u n)).measurable.aemeasurable)
  let Z (c : ℝ) (ω : ℝ) := c * ω
  have hZ : ∀ c : ℝ, AEMeasurable (Z c) (gaussianReal 0 1) := fun c =>
    (continuous_const.mul continuous_id).measurable.aemeasurable
  have hB := tendstoInDistribution_of_ae_tendsto
    (fun n => hZ ‖u n‖) (hZ ‖x‖)
    (.of_forall (fun ω => hx.norm.mul_const ω))
  have hL : (fun n => (⟨P.map (u n : Ω → ℝ),
      Measure.isProbabilityMeasure_map ((Lp.stronglyMeasurable (u n)).measurable.aemeasurable)⟩ :
        ProbabilityMeasure ℝ)) =
    (fun n => (⟨(gaussianReal 0 1).map (Z ‖u n‖),
      Measure.isProbabilityMeasure_map (hZ ‖u n‖)⟩ : ProbabilityMeasure ℝ)) := by
    funext n
    apply Subtype.ext
    change P.map (u n : Ω → ℝ) = (gaussianReal 0 1).map (fun ω => ‖u n‖ * ω)
    exact (hu n).trans gaussianReal_norm_rescale.symm
  have h := tendsto_nhds_unique hA.tendsto (hL ▸ hB.tendsto)
  change P.map (x : Ω → ℝ) = _
  exact (congrArg Subtype.val h).trans gaussianReal_norm_rescale

omit [IsProbabilityMeasure P] in
theorem centeredGaussian_of_gaussian {x : Lp ℝ 2 P}
    (hG : HasGaussianLaw (x : Ω → ℝ) P) (h₀ : ∫ ω, x ω ∂P = 0) :
    P.map (x : Ω → ℝ) = gaussianReal 0 ((‖x‖) ^ 2).toNNReal := by
  rw [hG.map_eq_gaussianReal,h₀]
  have hv : variance (x : Ω → ℝ) P = ‖x‖^2 := by
    rw [variance_eq_integral (Lp.stronglyMeasurable x).measurable.aemeasurable,
      h₀,← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    exact .of_forall (fun ω => by simp [pow_two])
  rw [hv]

omit [IsProbabilityMeasure P] in
theorem gaussian_of_centeredGaussian {x : Lp ℝ 2 P}
    (h : P.map (x : Ω → ℝ) = gaussianReal 0 ((‖x‖) ^ 2).toNNReal) :
    HasGaussianLaw (x : Ω → ℝ) P := by
  constructor
  rw [h]
  infer_instance

omit [IsProbabilityMeasure P] in
theorem gaussianProcess_of_gaussian_subspace {ι : Type*}
    (U : Submodule ℝ (Lp ℝ 2 P)) (X : ι → Lp ℝ 2 P)
    (hX : ∀ i, X i ∈ U)
    (hU : ∀ x ∈ U, HasGaussianLaw (x : Ω → ℝ) P) :
    IsGaussianProcess (fun i => (X i : Ω → ℝ)) P := by
  classical
  constructor
  intro I
  constructor
  apply isGaussian_of_isGaussian_map
  intro L
  let a (i : I) := L (Pi.single i 1)
  let z : Lp ℝ 2 P := ∑ i : I, a i • X i.val
  have hz : z ∈ U := U.sum_mem (fun i _ => U.smul_mem _ (hX i.val))
  have h₁ : AEMeasurable (fun (ω : Ω) (i : I) => X i.val ω) P :=
    (measurable_pi_lambda _ (fun (i : I) =>
      (Lp.stronglyMeasurable (X i.val)).measurable)).aemeasurable
  change IsGaussian ((P.map (fun (ω : Ω) (i : I) => X i.val ω)).map L)
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable h₁]
  have he : (L ∘ fun (ω : Ω) (i : I) => X i.val ω) =ᵐ[P] (z : Ω → ℝ) := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : I => a i • X i.val),
      ae_all_iff.mpr (fun i : I => Lp.coeFn_smul (a i) (X i.val))] with ω hsum hs
    rw [show z ω = ∑ i : I, (a i • X i.val : Lp ℝ 2 P) ω from by
      rw [hsum,Finset.sum_apply]]
    simp_rw [hs]
    change L (fun i : I => X i.val ω) = ∑ i : I, a i * X i.val ω
    have hX' : (∑ i : I, Pi.single i (X i.val ω)) = (fun i : I => X i.val ω) := by
      funext j
      simp only [Finset.sum_apply,Finset.sum_pi_single,Finset.mem_univ,if_true]
    conv_lhs => rw [← hX']
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have he' : Pi.single i (X i.val ω) = X i.val ω • Pi.single i (1 : ℝ) := by
      funext j
      by_cases h : j = i
      · subst j
        simp
      · simp [Pi.single_eq_of_ne h]
    rw [he', map_smul]
    exact mul_comm _ _
  rw [Measure.map_congr he]
  exact (hU z hz).isGaussian_map

end LowRankFiltering
