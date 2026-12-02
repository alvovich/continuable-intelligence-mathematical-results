import LowRankFiltering.WeightedObservation
import LowRankFiltering.TrailingKernels

/-! # Exact reconstruction and uniform error of the actual observation-only estimator -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set Filter Matrix intervalIntegral
open scoped ProbabilityTheory ENNReal NNReal Topology InnerProductSpace Matrix.Norms.L2Operator

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {W N : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (hN : IsPreBrownianReal N P)
variable {T : ℝ} (hT : 0 ≤ T) (X : Fin 3 → Lp ℝ 2 P)

noncomputable def observationProcessNoise (t s : ℝ) : Lp ℝ 2 P :=
  ∑ j, observation 0 j • plantNoise hW hT s s t j

noncomputable def trailingIntegral (l : ℝ) (i : Fin 3) : Lp ℝ 2 P :=
  weightedObservation hW hN hT X (windowKernel hT (fun s => trailingRow T s i)
    (continuous_trailingRow T i) (T-l) T)

noncomputable def trailingEstimator (l : ℝ) (i : Fin 3) : Lp ℝ 2 P :=
  initialLinear (trailingGram T l)⁻¹ (trailingIntegral hW hN hT X l) i

theorem trailingEstimator_past (l : ℝ) (i : Fin 3) :
    trailingEstimator hW hN hT X l i ∈ lpMeas ℝ ℝ (observationHistory hW hN hT X) 2 P := by
  unfold trailingEstimator initialLinear
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (weightedObservation_past_measurable hW hN hT X _)

set_option maxHeartbeats 1200000 in
-- Expand the finite matrix and Hilbert sums with bundled linearity.
theorem observationDrift_transport {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    observationDrift hW hT X s =
      (∑ j, trailingRow t s j • plantState hW hT X t j) -
        observationProcessNoise hW hT t s := by
  unfold observationDrift observationProcessNoise
  simp_rw [plantState_transport hW hT X hs hst, smul_sub, Finset.sum_sub_distrib]
  congr 1
  simp only [initialLinear, trailingRow,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]

private theorem continuousOn_plantNoise_left (j : Fin 3) :
    ContinuousOn (fun s => plantNoise hW hT s s T j) (Icc 0 T) := by
  have he (s : ℝ) (hs : s ∈ Icc 0 T) :
      plantNoise hW hT s s T j = initialLinear (witnessTransition s 0)
        (fun k => plantNoise hW hT 0 0 T k - plantNoise hW hT 0 0 s k) j := by
    rw [initialLinear_sub,plantNoise_change_frame,plantNoise_change_frame]
    rw [← plantNoise_add_adjacent hW hT s hs.1 hs.2, add_sub_cancel_left]
  apply ContinuousOn.congr _ he
  unfold initialLinear
  apply continuousOn_finsetSum
  intro k _
  apply (show Continuous (fun s => witnessTransition s 0 j k) by fun_prop).continuousOn.smul
  apply (continuousOn_const (c := plantNoise hW hT 0 0 T k)).sub
  exact (wienerIntegral hW hT).continuous.comp_continuousOn
    (continuousOn_windowKernel hT _ (continuous_processCoordinate 0 k))

private theorem continuousOn_observationProcessNoise :
    ContinuousOn (observationProcessNoise hW hT T) (Icc 0 T) := by
  unfold observationProcessNoise
  exact continuousOn_finsetSum _ (fun j _ => (continuousOn_const (c := observation 0 j)).smul
    (continuousOn_plantNoise_left hW hT j))

private noncomputable def matrixEntry (i j : Fin 3) : Mat3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem trailingGram_entry (l : ℝ) (i j : Fin 3) :
    trailingGram T l i j = ∫ s in T-l..T, trailingRow T s i * trailingRow T s j := by
  have hC : Continuous (fun s =>
      (observation * witnessTransition s T)ᵀ * (observation * witnessTransition s T)) := by
    fun_prop
  change matrixEntry i j (trailingGram T l) = _
  rw [trailingGram_interval, ← (matrixEntry i j).intervalIntegral_comp_comm
    (hC.intervalIntegrable (μ := volume) (T-l) T)]
  apply intervalIntegral.integral_congr
  intro s _
  let R := observation * witnessTransition s T
  change (Rᵀ * R) i j = R 0 i * R 0 j
  rw [Matrix.mul_apply,Fin.sum_univ_one,Matrix.transpose_apply]

noncomputable def trailingPerturbation (l : ℝ) (i : Fin 3) : Lp ℝ 2 P :=
  wienerIntegral hN hT (windowKernel hT (fun s => trailingRow T s i)
    (continuous_trailingRow T i) (T-l) T) -
  ∫ s in T-l..T, trailingRow T s i • observationProcessNoise hW hT T s

theorem trailingIntegral_decomposition {l : ℝ} (hl : 0 ≤ l) (hlT : l ≤ T) (i : Fin 3) :
    trailingIntegral hW hN hT X l i =
      initialLinear (trailingGram T l) (plantState hW hT X T) i +
        trailingPerturbation hW hN hT l i := by
  have ha : 0 ≤ T-l := sub_nonneg.mpr hlT
  have hb : T-l ≤ T := sub_le_self T hl
  have hsub : uIcc (T-l) T ⊆ Icc 0 T := by
    rw [uIcc_of_le hb]
    exact Icc_subset_Icc ha le_rfl
  let F (j : Fin 3) (s : ℝ) :=
    (trailingRow T s i * trailingRow T s j) • plantState hW hT X T j
  have hF (j : Fin 3) : Continuous (F j) := by
    unfold F
    fun_prop
  have hInt (j : Fin 3) : IntervalIntegrable (F j) volume (T-l) T :=
    (hF j).intervalIntegrable _ _
  have hsumInt : IntervalIntegrable (fun s => ∑ j, F j s) volume (T-l) T := by
    exact (continuous_finsetSum _ (fun j _ => hF j)).intervalIntegrable _ _
  have hnoise := ((continuous_trailingRow T i).continuousOn.smul
    (continuousOn_observationProcessNoise hW hT)).mono hsub
  have hnoiseInt : IntervalIntegrable (fun s => trailingRow T s i •
      observationProcessNoise hW hT T s) volume (T-l) T :=
    hnoise.intervalIntegrable
  unfold trailingIntegral trailingPerturbation
  rw [weightedObservation_window hW hN hT X _ _ ha hb le_rfl]
  have he : (∫ s in T-l..T, trailingRow T s i • observationDrift hW hT X s) =
      ∫ s in T-l..T, (∑ j, F j s) - trailingRow T s i • observationProcessNoise hW hT T s := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' := hsub hs
    dsimp only
    rw [observationDrift_transport hW hT X hs'.1 hs'.2,smul_sub,Finset.smul_sum]
    simp only [F,smul_smul]
  rw [he,intervalIntegral.integral_sub hsumInt hnoiseInt,
    intervalIntegral.integral_finsetSum (fun j _ => hInt j)]
  have hEval (j : Fin 3) : (∫ s in T-l..T, F j s) =
      trailingGram T l i j • plantState hW hT X T j := by
    let L : ℝ →L[ℝ] Lp ℝ 2 P :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (plantState hW hT X T j)
    rw [trailingGram_entry (T := T) l i j]
    change (∫ s in T-l..T, L (trailingRow T s i * trailingRow T s j)) = L _
    have hCoef : IntervalIntegrable (fun s => trailingRow T s i * trailingRow T s j)
        volume (T-l) T :=
      ((continuous_trailingRow T i).mul (continuous_trailingRow T j)).intervalIntegrable _ _
    exact L.intervalIntegral_comp_comm hCoef
  simp_rw [hEval]
  unfold initialLinear
  abel

theorem trailingEstimator_error {l : ℝ} (hl : 0 < l) (hlT : l ≤ T) (i : Fin 3) :
    trailingEstimator hW hN hT X l i - plantState hW hT X T i =
      initialLinear (trailingGram T l)⁻¹ (trailingPerturbation hW hN hT l) i := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (trailingGram_isUnit hl T)
  have he := trailingIntegral_decomposition hW hN hT X hl.le hlT
  have hef : trailingIntegral hW hN hT X l =
      (fun j => initialLinear (trailingGram T l) (plantState hW hT X T) j +
        trailingPerturbation hW hN hT l j) := funext he
  rw [trailingEstimator,hef,initialLinear_add,initialLinear_comp,
    Matrix.nonsing_inv_mul _ hdet,initialLinear_one,add_sub_cancel_left]

end LowRankFiltering
