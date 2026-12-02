import LowRankFiltering.TrailingEstimator

/-! # The fixed-length trailing estimator has bounded quadratic error at all late times -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set Filter Matrix intervalIntegral
open scoped ProbabilityTheory ENNReal NNReal Topology InnerProductSpace Matrix.Norms.L2Operator

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {W N : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (hN : IsPreBrownianReal N P)

private theorem norm_initialLinear_le (A : Mat3) (X : Fin 3 → Lp ℝ 2 P) (i : Fin 3) :
    ‖initialLinear A X i‖ ≤ ∑ j, |A i j| * ‖X j‖ := by
  unfold initialLinear
  simpa only [norm_smul,Real.norm_eq_abs] using
    (norm_sum_le (s := Finset.univ) (f := fun j => A i j • X j))

theorem uniform_observationProcessNoise {l : ℝ} (hl : 0 ≤ l) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {T s : ℝ} (hT : 0 ≤ T), 0 ≤ s → s ≤ T → T-s ≤ l →
      ‖observationProcessNoise hW hT T s‖ ≤ B := by
  choose C hC0 hC using fun i => uniform_processCoordinate hl i
  let B := ∑ j : Fin 3, |observation 0 j| * (C j * Real.sqrt l)
  refine ⟨B,Finset.sum_nonneg (fun j _ =>
    mul_nonneg (abs_nonneg _) (mul_nonneg (hC0 j) (Real.sqrt_nonneg _))),?_⟩
  intro T s hT hs hsT hgap
  have hn (j : Fin 3) : ‖plantNoise hW hT s s T j‖ ≤ C j * Real.sqrt l := by
    exact (wienerIntegral_window_bound hW hT hs hsT le_rfl (hC0 j) _ _
      (fun r hr => hC j s r (sub_nonneg.mpr hr.1.le)
        ((sub_le_sub_right hr.2 s).trans hgap))).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgap) (hC0 j))
  calc
    _ ≤ ∑ j, ‖observation 0 j • plantNoise hW hT s s T j‖ := norm_sum_le _ _
    _ ≤ B := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hn j) (abs_nonneg _)

set_option maxHeartbeats 1300000 in
-- Elaborate the L² perturbation and finite dimensional matrix coefficients together.
theorem uniform_trailingPerturbation {l : ℝ} (hl : 0 ≤ l) (i : Fin 3) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {T : ℝ} (hT : 0 ≤ T), l ≤ T →
      ‖trailingPerturbation hW hN hT l i‖ ≤ B := by
  obtain ⟨C,hC0,hC⟩ := uniform_trailingRow hl i
  obtain ⟨D,hD0,hD⟩ := uniform_observationProcessNoise hW hl
  refine ⟨C * Real.sqrt l + (C*D)*l,by positivity,?_⟩
  intro T hT hTl
  have ha : 0 ≤ T-l := sub_nonneg.mpr hTl
  have hab : T-l ≤ T := sub_le_self T hl
  have hgap : T-(T-l) = l := by ring
  have h1 : ‖wienerIntegral hN hT (windowKernel hT (fun s => trailingRow T s i)
      (continuous_trailingRow T i) (T-l) T)‖ ≤ C * Real.sqrt l := by
    calc
      _ ≤ C * Real.sqrt (T-(T-l)) :=
        wienerIntegral_window_bound hN hT ha hab le_rfl hC0 (fun s => trailingRow T s i)
          (continuous_trailingRow T i) (fun s hs => hC s T (sub_nonneg.mpr hs.2)
            (by linarith [hs.1]))
      _ = _ := by rw [hgap]
  have h2 : ‖∫ s in T-l..T, trailingRow T s i •
      observationProcessNoise hW hT T s‖ ≤ (C*D)*l := by
    have hBd (s : ℝ) (hs : s ∈ uIoc (T-l) T) :
        ‖trailingRow T s i • observationProcessNoise hW hT T s‖ ≤ C*D := by
      rw [uIoc_of_le hab] at hs
      have hgap' : T-s ≤ l := by linarith [hs.1]
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (hC s T (sub_nonneg.mpr hs.2) hgap')
        (hD hT (ha.trans hs.1.le) hs.2 hgap') (norm_nonneg _) hC0
    simpa only [hgap,abs_of_nonneg hl] using norm_integral_le_of_norm_le_const hBd
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

theorem uniform_trailingEstimator_error {l : ℝ} (hl : 0 < l) (i : Fin 3) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {T : ℝ} (hT : 0 ≤ T) (X : Fin 3 → Lp ℝ 2 P), l ≤ T →
      ‖trailingEstimator hW hN hT X l i - plantState hW hT X T i‖ ≤ B := by
  choose A hA0 hA using fun j => uniform_trailingGram_inverse_entry hl i j
  choose E hE0 hE using fun j => uniform_trailingPerturbation hW hN hl.le j
  use ∑ j, A j * E j
  refine ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (hA0 j) (hE0 j)),?_⟩
  intro T hT X hTl
  rw [trailingEstimator_error hW hN hT X hl hTl]
  apply (norm_initialLinear_le _ _ _).trans
  exact Finset.sum_le_sum (fun j _ =>
    mul_le_mul (hA j T) (hE j hT hTl) (norm_nonneg _) (hA0 j))

theorem uniform_earlyPlantState {l : ℝ} (hl : 0 ≤ l) (X : Fin 3 → Lp ℝ 2 P) (i : Fin 3) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {T : ℝ} (hT : 0 ≤ T), T ≤ l →
      ‖plantState hW hT X T i‖ ≤ B := by
  choose C hC0 hC using fun j => uniform_processCoordinate hl j
  have hA (j : Fin 3) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ s ∈ Icc 0 l, |witnessTransition s 0 i j| ≤ B := by
    have hf : Continuous (fun s => |witnessTransition s 0 i j|) := by fun_prop
    obtain ⟨r,_,hr⟩ := isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,hl⟩ hf.continuousOn
    exact ⟨_,abs_nonneg _,fun s hs => hr hs⟩
  choose A hA0 hAb using hA
  let B := ∑ j, A j * (‖X j‖ + C j * Real.sqrt l)
  refine ⟨B,Finset.sum_nonneg (fun j _ => by exact mul_nonneg (hA0 j) (add_nonneg (norm_nonneg _)
    (mul_nonneg (hC0 j) (Real.sqrt_nonneg _)))),?_⟩
  intro T hT hTl
  unfold plantState
  apply (norm_initialLinear_le _ _ _).trans
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul (hAb j T ⟨hT,hTl⟩) _ (norm_nonneg _) (hA0 j)
  apply (norm_add_le _ _).trans
  apply add_le_add_right
  change ‖plantNoise hW hT 0 0 T j‖ ≤ C j * Real.sqrt l
  apply (wienerIntegral_window_bound hW hT le_rfl hT le_rfl (hC0 j) _ _ ?_).trans
  · have hs : T-0 ≤ l := by simpa using hTl
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) (hC0 j)
  · intro s hs
    simpa only [sub_zero] using hC j 0 s (by simpa using hs.1.le)
      (by simpa using hs.2.trans hTl)

end LowRankFiltering
