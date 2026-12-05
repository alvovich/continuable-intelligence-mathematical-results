import SubsampledGaussian.Call
import SubsampledGaussian.Density

/-!
# Implied volatility

Every value in `(0, 1)` is `E (1 - s exp (a Z - a²/2))₊` for some `a > 0`, for `s ≥ 1`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set

namespace SubsampledGaussian

theorem norm_put_le {s y : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) : ‖max (1 - s * y) 0‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [mul_nonneg hs hy]) zero_le_one

/-- `E (1 - s exp (a Z - a²/2))₊`. -/
noncomputable def put (s a : ℝ) : ℝ := ∫ z, max (1 - s * lik a z) 0 ∂gaussianReal 0 1

theorem continuous_put {s : ℝ} (hs : 0 ≤ s) : Continuous (put s) := by
  refine continuous_of_dominated (bound := fun _ => 1) (fun a => ?_)
    (fun a => Eventually.of_forall fun z => norm_put_le hs (lik_pos a z).le)
    (integrable_const 1) (Eventually.of_forall fun z => ?_)
  · have := lik_continuous a
    exact (by fun_prop : Continuous fun z => max (1 - s * lik a z) 0).aestronglyMeasurable
  · unfold lik
    fun_prop

theorem tendsto_lik (z : ℝ) : Tendsto (fun a => lik a z) atTop (nhds 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  have h : (fun a : ℝ => a * z - a ^ 2 / 2) = fun a => a * (z - a / 2) := by
    ext a; ring
  rw [h]
  refine tendsto_id.atTop_mul_atBot₀ ?_
  exact tendsto_atBot_add_const_left _ z
    (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const two_pos))

theorem tendsto_put {s : ℝ} (hs : 0 ≤ s) : Tendsto (put s) atTop (nhds 1) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := gaussianReal 0 1)
    (l := atTop) (F := fun a z => max (1 - s * lik a z) 0) (f := fun _ => 1) (fun _ => 1)
    (Eventually.of_forall fun a => by
      have := lik_continuous a
      exact (by fun_prop : Continuous fun z => max (1 - s * lik a z) 0).aestronglyMeasurable)
    (Eventually.of_forall fun a => Eventually.of_forall fun z => norm_put_le hs (lik_pos a z).le)
    (integrable_const 1)
    (Eventually.of_forall fun z => by
      have h1 := (((tendsto_lik z).const_mul s).const_sub 1).max
        (tendsto_const_nhds (x := (0 : ℝ)))
      simpa using h1)
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  exact h

theorem put_zero {s : ℝ} (hs : 1 ≤ s) : put s 0 = 0 := by
  have h : ∀ z, max (1 - s * lik 0 z) 0 = 0 := fun z => by
    simp only [lik]
    simp [hs]
  simp [put, h]

theorem exists_put_eq {s c : ℝ} (hs : 1 ≤ s) (h0 : 0 < c) (h1 : c < 1) :
    ∃ a, 0 < a ∧ put s a = c := by
  have hs0 := zero_le_one.trans hs
  obtain ⟨A, hA, hA0⟩ := (((tendsto_put hs0).eventually (lt_mem_nhds h1)).and
    (eventually_ge_atTop 0)).exists
  obtain ⟨a, ha, hac⟩ := intermediate_value_Icc hA0 (continuous_put hs0).continuousOn
    (show c ∈ Icc (put s 0) (put s A) from ⟨by rw [put_zero hs]; exact h0.le, hA.le⟩)
  refine ⟨a, lt_of_le_of_ne ha.1 ?_, hac⟩
  rintro rfl
  rw [put_zero hs] at hac
  exact h0.ne hac

end SubsampledGaussian
