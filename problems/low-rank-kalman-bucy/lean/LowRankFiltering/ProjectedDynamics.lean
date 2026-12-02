import LowRankFiltering.GeneralGaussianState
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Deterministic projection of stochastic convolutions against arbitrary L² tests -/

namespace LowRankFiltering

open LowRankFiltering ProbabilityTheory MeasureTheory Set Filter intervalIntegral
open ContinuousLinearMap
open scoped ProbabilityTheory ENNReal NNReal Topology InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {H D : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

omit [CompleteSpace H] [CompleteSpace D] in
theorem intervalIntegrable_continuous_operator {T : ℝ} (hT : 0 ≤ T)
    {A : ℝ → D →L[ℝ] H} (hA : ContinuousOn A (Icc 0 T))
    {x : ℝ → D} (hx : IntervalIntegrable x volume 0 T) :
    IntervalIntegrable (fun t => A t (x t)) volume 0 T := by
  obtain ⟨C,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT] at hx ⊢
  apply (hx.norm.const_mul C).mono'
    ((ContinuousLinearMap.id ℝ (D →L[ℝ] H)).aestronglyMeasurable_comp₂
      (hA.aestronglyMeasurable measurableSet_Icc) hx.aestronglyMeasurable)
  rw [ae_restrict_iff' measurableSet_Icc]
  exact .of_forall (fun s hs => ((A s).le_opNorm (x s)).trans
    (mul_le_mul_of_nonneg_right (hb s hs) (norm_nonneg _)))

private theorem absCont_of_continuous_derivative {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T : ℝ} (hT : 0 ≤ T)
    {f f' : ℝ → X} (hf : ∀ s ∈ Icc 0 T, HasDerivAt f (f' s) s)
    (hf' : ContinuousOn f' (Icc 0 T)) :
    AbsolutelyContinuousOnInterval f 0 T := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'
  rw [← uIcc_of_le hT] at hf hM
  apply LipschitzOnWith.absolutelyContinuousOnInterval
    (K := Real.toNNReal (max M 0))
  apply (convex_uIcc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun s hs => (hf s hs).hasDerivWithinAt)
  intro s hs
  change ‖f' s‖ ≤ ↑(Real.toNNReal (max M 0))
  rw [Real.coe_toNNReal _ (le_max_right _ _)]
  exact (hM s hs).trans (le_max_left _ _)

omit [CompleteSpace H] [CompleteSpace D] in
theorem absCont_clm_apply {T : ℝ}
    {A : ℝ → D →L[ℝ] H} {x : ℝ → D} (hA : AbsolutelyContinuousOnInterval A 0 T)
    (hx : AbsolutelyContinuousOnInterval x 0 T) :
    AbsolutelyContinuousOnInterval (fun s => A s (x s)) 0 T := by
  obtain ⟨C,hC⟩ := hA.exists_bound
  obtain ⟨B,hB⟩ := hx.exists_bound
  apply absolutelyContinuousOnInterval_of_dist_le (C := C) (D := B) hx hA
  intro s hs t ht
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm]
  have hsplit : A s (x s)-A t (x t) =
      A s (x s-x t)+(A s-A t) (x t) := by simp
  rw [hsplit]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact ((A s).le_opNorm (x s-x t)).trans
      (mul_le_mul_of_nonneg_right (hC s hs) (norm_nonneg _))
  · rw [mul_comm B]
    exact (A s-A t).le_opNorm_of_le (hB t ht)

noncomputable def forcedFrame (F : ℝ → H →L[ℝ] H) {T : ℝ}
    (E : ContinuousFrame F T) (x₀ : H) (X : ℝ → H) (s : ℝ) : H :=
  E.forward s (x₀ + ∫ r in 0..s, E.backward r (X r))

omit [CompleteSpace H] in
theorem forcedFrame_zero (F : ℝ → H →L[ℝ] H) {T : ℝ}
    (E : ContinuousFrame F T) (x₀ : H) (X : ℝ → H) :
    forcedFrame F E x₀ X 0 = x₀ := by simp [forcedFrame,E.forwardZero]

omit [CompleteSpace H] in
theorem forcedFrame_absCont {F : ℝ → H →L[ℝ] H} (hF : Continuous F) {T : ℝ}
    (hT : 0 ≤ T) (E : ContinuousFrame F T) (x₀ : H)
    {X : ℝ → H} (hX : IntervalIntegrable X volume 0 T) :
    AbsolutelyContinuousOnInterval (forcedFrame F E x₀ X) 0 T := by
  have hU := absCont_of_continuous_derivative hT E.derivative
    (hF.mul E.forwardContinuous).continuousOn
  have hI := intervalIntegrable_continuous_operator hT E.backwardContinuous.continuousOn hX
  have hi := absolutelyContinuousOnInterval_integral hI left_mem_uIcc
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => x₀) 0 T :=
    ((LipschitzWith.const x₀).lipschitzOnWith (s := uIcc 0 T)).absolutelyContinuousOnInterval
  exact absCont_clm_apply hU (hconst.add hi)

theorem forcedFrame_derivative_ae {F : ℝ → H →L[ℝ] H} {T : ℝ}
    (hT : 0 ≤ T) (E : ContinuousFrame F T) (x₀ : H)
    {X : ℝ → H} (hX : IntervalIntegrable X volume 0 T) :
    ∀ᵐ s, s ∈ Icc 0 T → HasDerivAt (forcedFrame F E x₀ X)
      (F s (forcedFrame F E x₀ X s) + X s) s := by
  have hI := intervalIntegrable_continuous_operator hT E.backwardContinuous.continuousOn hX
  filter_upwards [hI.ae_hasDerivAt_integral] with s hs ht
  have hs' : s ∈ uIcc 0 T := by simpa only [uIcc_of_le hT] using ht
  have hi := (hs hs' 0 left_mem_uIcc).const_add x₀
  have h := (E.derivative s ht).clm_apply hi
  have hInv : E.forward s (E.backward s (X s)) = X s :=
    congrArg (fun L : H →L[ℝ] H => L (X s)) (E.inverse s ht)
  apply h.congr_deriv
  change F s (forcedFrame F E x₀ X s) + E.forward s (E.backward s (X s)) = _
  rw [hInv]

omit [CompleteSpace H] in
theorem homogeneousFrame_unique_zero {F : ℝ → H →L[ℝ] H} (hF : Continuous F)
    {T : ℝ} (hT : 0 ≤ T) (E : ContinuousFrame F T) {Z : ℝ → H}
    (hZ : AbsolutelyContinuousOnInterval Z 0 T) (hZ0 : Z 0 = 0)
    (hDeriv : ∀ᵐ s, s ∈ Icc 0 T → HasDerivAt Z (F s (Z s)) s) :
    ∀ t ∈ Icc 0 T, Z t = 0 := by
  let J (s : ℝ) := E.backward s (Z s)
  have hU := absCont_of_continuous_derivative hT E.derivative'
    (E.backwardContinuous.mul hF).neg.continuousOn
  have hJ : AbsolutelyContinuousOnInterval J 0 T := absCont_clm_apply hU hZ
  have hD : ∀ᵐ s, s ∈ uIcc 0 T → HasDerivAt J 0 s := by
    filter_upwards [hDeriv] with s hs hs'
    rw [uIcc_of_le hT] at hs'
    have h := (E.derivative' s hs').clm_apply (hs hs')
    apply h.congr_deriv
    change -(E.backward s (F s (Z s))) + E.backward s (F s (Z s)) = 0
    exact neg_add_cancel _
  obtain ⟨L,hL⟩ := hJ.const_of_ae_hasDerivAt_zero hD
  have hL0 : L = 0 := by simpa [J,hZ0] using (hL 0 left_mem_uIcc).symm
  intro t ht
  have he := hL t (by rwa [uIcc_of_le hT])
  have hf := congrArg (fun x : H => E.forward t x) he
  rw [hL0,map_zero] at hf
  change (E.forward t * E.backward t) (Z t) = 0 at hf
  rwa [E.inverse t ht] at hf

end LowRankFiltering
