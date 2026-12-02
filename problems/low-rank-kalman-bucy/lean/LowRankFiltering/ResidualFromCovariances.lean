import LowRankFiltering.ResidualExcess
import LowRankFiltering.ActualOptimalTrajectory
import LowRankFiltering.ImplementedCovariance
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # The checked certificate applies to the exact residual and the actual two covariances -/

namespace LowRankFiltering

open LowRankFiltering ProbabilityTheory MeasureTheory Set Filter intervalIntegral
open ContinuousLinearMap
open scoped ProbabilityTheory ENNReal NNReal Topology InnerProductSpace

variable {H Y : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

noncomputable def residualOfLift (A X Q S : ℝ → H →L[ℝ] H) (t : ℝ) :
    H →L[ℝ] H := deriv X t - A t * X t - X t * star (A t) - Q t + X t * S t * X t

theorem bounded_derivative_absCont {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T : ℝ} (hT : 0 ≤ T) {X Δ : ℝ → Z}
    (hX : ∀ t ∈ Icc 0 T, HasDerivAt X (Δ t) t)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ t ∈ Icc 0 T, ‖Δ t‖ ≤ M) :
    AbsolutelyContinuousOnInterval X 0 T := by
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := M.toNNReal)
  rw [uIcc_of_le hT]
  apply (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun t ht => (hX t ht).hasDerivWithinAt)
  intro t ht
  change ‖Δ t‖ ≤ (M.toNNReal : ℝ)
  rw [Real.coe_toNNReal _ hM0]
  exact hM t ht

private theorem derivative_continuousOn_absCont {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {T : ℝ} (hT : 0 ≤ T) {X Δ : ℝ → Z}
    (hX : ∀ t ∈ Icc 0 T, HasDerivAt X (Δ t) t)
    (hΔ : ContinuousOn Δ (Icc 0 T)) : AbsolutelyContinuousOnInterval X 0 T := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hΔ
  exact bounded_derivative_absCont hT hX (le_max_right M 0)
    (fun s hs => (hM s hs).trans (le_max_left _ _))

omit [FiniteDimensional ℝ H] in
private theorem residualOfLift_absCont (A X Q S : ℝ → H →L[ℝ] H) {T : ℝ}
    (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T))
    (hQ : ContinuousOn Q (Icc 0 T)) (hS : ContinuousOn S (Icc 0 T))
    (hX : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ X t)
    {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ t ∈ Icc 0 T, ‖residualOfLift A X Q S t‖ ≤ r) :
    AbsolutelyContinuousOnInterval X 0 T := by
  have hX' : ContinuousOn X (Icc 0 T) :=
    fun t ht => (hX t ht).continuousAt.continuousWithinAt
  let f (t : ℝ) := A t * X t + X t * star (A t) + Q t - X t * S t * X t
  have hF : ContinuousOn f (Icc 0 T) :=
    (((hA.mul hX').add (hX'.mul hA.star)).add hQ).sub ((hX'.mul hS).mul hX')
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  apply bounded_derivative_absCont hT (fun t ht => (hX t ht).hasDerivAt)
    (add_nonneg hr0 (le_max_right M 0))
  intro t ht
  have he : deriv X t = residualOfLift A X Q S t + f t := by
    unfold residualOfLift f
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (hr t ht)
    ((hM t ht).trans (le_max_left _ _)))

omit [FiniteDimensional ℝ H] in
private theorem residualOfLift_intervalIntegrable (A X Q S : ℝ → H →L[ℝ] H)
    {T : ℝ} (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T))
    (hQ : ContinuousOn Q (Icc 0 T)) (hS : ContinuousOn S (Icc 0 T))
    (hX : ContinuousOn X (Icc 0 T)) {r : ℝ}
    (hr : ∀ t ∈ Icc 0 T, ‖residualOfLift A X Q S t‖ ≤ r) :
    IntervalIntegrable (residualOfLift A X Q S) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  have hG : AEStronglyMeasurable (residualOfLift A X Q S)
      (volume.restrict (Icc 0 T)) := by
    have hA' := hA.aestronglyMeasurable (μ := volume) measurableSet_Icc
    have hX' := hX.aestronglyMeasurable (μ := volume) measurableSet_Icc
    have hQ' := hQ.aestronglyMeasurable (μ := volume) measurableSet_Icc
    have hS' := hS.aestronglyMeasurable (μ := volume) measurableSet_Icc
    unfold residualOfLift
    exact (((stronglyMeasurable_deriv X).aestronglyMeasurable.sub (hA'.mul hX')).sub
      (hX'.mul hA'.star)).sub hQ' |>.add ((hX'.mul hS').mul hX')
  apply memLp_one_iff_integrable.mp (MemLp.of_bound hG r ?_)
  exact (ae_restrict_mem measurableSet_Icc).mono (fun t ht => hr t ht)

omit [FiniteDimensional ℝ H] in
theorem residualFromCovariances_D_derivative
    (A X P Q S : ℝ → H →L[ℝ] H) {t : ℝ}
    (hX : DifferentiableAt ℝ X t) (hXX : IsSelfAdjoint (X t))
    (hSS : IsSelfAdjoint (S t)) (hP : HasDerivAt P
      (A t * P t + P t * star (A t) + Q t - P t * S t * P t) t) :
    let F := A t - X t * S t
    let D := X t - P t
    HasDerivAt (fun r => X r - P r)
      (F * D + D * star F + (D * S t * D + residualOfLift A X Q S t)) t := by
  dsimp only
  apply ((hX.hasDerivAt).sub hP).congr_deriv
  simp only [residualOfLift,star_sub,star_mul,hXX.star_eq,hSS.star_eq]
  noncomm_ring

theorem residualFromCovariances_E_derivative
    (A X P V Q : ℝ → H →L[ℝ] H) (C : ℝ → H →L[ℝ] Y) {t : ℝ}
    (hXX : IsSelfAdjoint (X t)) (hPP : IsSelfAdjoint (P t))
    (hP : HasDerivAt P (A t * P t + P t * star (A t) + Q t -
      P t * measurementGram (C t) * P t) t)
    (hV : HasDerivAt V ((A t - X t * measurementGram (C t)) * V t +
      V t * star (A t - X t * measurementGram (C t)) + Q t +
        processGram ((X t).comp (C t).adjoint)) t) :
    let F := A t - X t * measurementGram (C t)
    let D := X t - P t
    let E := V t - P t
    HasDerivAt (fun r => V r - P r) (F * E + E * star F + gainDifferenceGram D (C t)) t := by
  dsimp only
  apply (hV.sub hP).congr_deriv
  let S := measurementGram (C t)
  have hSS : star S = S := (measurementGram_selfAdjoint (C t)).star_eq
  have hXQ : processGram ((X t).comp (C t).adjoint) = X t * S * X t := by
    unfold processGram S measurementGram
    rw [adjoint_comp,adjoint_adjoint,← star_eq_adjoint,hXX.star_eq]
    rfl
  have hDQ : gainDifferenceGram (X t - P t) (C t) = (X t - P t) * S * (X t - P t) := by
    dsimp only [gainDifferenceGram,S,measurementGram]
    rw [adjoint_comp,adjoint_adjoint,← star_eq_adjoint,star_sub,hXX.star_eq,hPP.star_eq]
    rfl
  change _ = (A t - X t * S) * (V t - P t) + (V t - P t) * star (A t - X t * S) + _
  rw [hXQ,hDQ,show measurementGram (C t) = S from rfl]
  simp only [star_sub,star_mul,hXX.star_eq,hSS]
  noncomm_ring

set_option maxHeartbeats 2400000 in
-- All integral and absolute-continuity premises are derived from the original coefficient bounds.
theorem residualFromCovariances_exact
    (A X P V Q : ℝ → H →L[ℝ] H) (C : ℝ → H →L[ℝ] Y) {T M α rn sn cn : ℝ}
    (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T)) (hQ : ContinuousOn Q (Icc 0 T))
    (hC : ContinuousOn C (Icc 0 T)) (hX : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ X t)
    (hXX : ∀ t ∈ Icc 0 T, IsSelfAdjoint (X t))
    (hPP : ∀ t ∈ Icc 0 T, (P t).IsPositive)
    (hP : ∀ t ∈ Icc 0 T, HasDerivAt P
      (A t * P t + P t * star (A t) + Q t - P t * measurementGram (C t) * P t) t)
    (hV : ∀ t ∈ Icc 0 T, HasDerivAt V
      ((A t - X t * measurementGram (C t)) * V t +
        V t * star (A t - X t * measurementGram (C t)) + Q t +
          processGram ((X t).comp (C t).adjoint)) t)
    (sol : FundamentalSolution (fun s => -(A s - X s * measurementGram (C s))) 0 T)
    (hM : 1 ≤ M) (hα : 0 < α) (hrn : 0 ≤ rn) (hsn : 0 ≤ sn)
    (hStab : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 t,
      ‖sol.propagator t s‖ ≤ M * Real.exp (-α * (t - s)))
    (hRes : ∀ t ∈ Icc 0 T, ‖residualOfLift A X Q (fun r => measurementGram (C r)) t‖ ≤ rn)
    (hS : ∀ t ∈ Icc 0 T, ‖measurementGram (C t)‖ ≤ sn)
    (hCn : ∀ t ∈ Icc 0 T, ‖C t‖ ≤ cn)
    (hSmall : 4 * (expWindowMass M α T * sn) *
      (M ^ 2 * ‖X 0 - P 0‖ + expWindowMass M α T * rn) < 1) :
    let μ := expWindowMass M α T
    let h := M ^ 2 * ‖X 0 - P 0‖ + μ * rn
    let b := μ * sn
    let r := 2 * h / (1 + Real.sqrt (1 - 4 * b * h))
    (∀ t ∈ Icc 0 T, ‖X t - P t‖ ≤ r) ∧
      (V 0 = P 0 → ∀ t ∈ Icc 0 T, (V t - P t).IsPositive ∧
        ‖V t - P t‖ ≤ μ * cn ^ 2 * r ^ 2) := by
  let S (r : ℝ) := measurementGram (C r)
  let F (r : ℝ) := A r - X r * S r
  let D (r : ℝ) := X r - P r
  let E (r : ℝ) := V r - P r
  let R := residualOfLift A X Q S
  have hSc : ContinuousOn S (Icc 0 T) :=
    (adjoint.continuous.comp_continuousOn hC).clm_comp hC
  have hXc : ContinuousOn X (Icc 0 T) :=
    fun t ht => (hX t ht).continuousAt.continuousWithinAt
  have hFc : ContinuousOn F (Icc 0 T) := hA.sub (hXc.mul hSc)
  have hPc : ContinuousOn P (Icc 0 T) :=
    fun t ht => (hP t ht).continuousAt.continuousWithinAt
  have hVc : ContinuousOn V (Icc 0 T) :=
    fun t ht => (hV t ht).continuousAt.continuousWithinAt
  have hPX := derivative_continuousOn_absCont hT hP
    ((((hA.mul hPc).add (hPc.mul hA.star)).add hQ).sub ((hPc.mul hSc).mul hPc))
  have hVX := derivative_continuousOn_absCont hT hV
    (((hFc.mul hVc).add (hVc.mul hFc.star)).add hQ |>.add <| by
      have hK := hXc.clm_comp (adjoint.continuous.comp_continuousOn hC)
      exact hK.clm_comp (adjoint.continuous.comp_continuousOn hK))
  have hDD : AbsolutelyContinuousOnInterval D 0 T :=
    (residualOfLift_absCont A X Q S hT hA hQ hSc hX hrn hRes).sub hPX
  have hEI : AbsolutelyContinuousOnInterval E 0 T := hVX.sub hPX
  have hDc : ContinuousOn D (Icc 0 T) := hXc.sub hPc
  have hiR : IntervalIntegrable R volume 0 T :=
    residualOfLift_intervalIntegrable A X Q S hT hA hQ hSc hXc hRes
  have hDForce : IntervalIntegrable (fun s => D s * S s * D s + R s) volume 0 T := by
    apply IntervalIntegrable.add _ hiR
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact (hDc.mul hSc).mul hDc
  have hDD' : ∀ᵐ t, t ∈ Icc 0 T → HasDerivAt D
      (F t * D t + D t * star (F t) + (D t * S t * D t + R t)) t := .of_forall (fun t ht =>
        residualFromCovariances_D_derivative A X P Q S (hX t ht) (hXX t ht)
          (measurementGram_selfAdjoint (C t)) (hP t ht))
  have hDnorm := residual_exact_norm_bound sol hT hM hα hrn hsn hDD hDForce hDD'
    hStab hRes hS hSmall
  refine ⟨hDnorm,?_⟩
  intro hE0 t ht
  have hcD := hDc.clm_comp (adjoint.continuous.comp_continuousOn hC)
  have hEForce : IntervalIntegrable (fun s => gainDifferenceGram (D s) (C s)) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact hcD.clm_comp (adjoint.continuous.comp_continuousOn hcD)
  have hEE' : ∀ᵐ t, t ∈ Icc 0 T → HasDerivAt E
      (F t * E t + E t * star (F t) + gainDifferenceGram (D t) (C t)) t :=
    .of_forall (fun t ht => residualFromCovariances_E_derivative A X P V Q C
      (hXX t ht) (hPP t ht).isSelfAdjoint (hP t ht) (hV t ht))
  exact covariance_excess_positive_and_norm C sol hM hα (sub_eq_zero.mpr hE0)
    hEI hEForce hEE' hStab hDnorm hCn t ht

end LowRankFiltering
