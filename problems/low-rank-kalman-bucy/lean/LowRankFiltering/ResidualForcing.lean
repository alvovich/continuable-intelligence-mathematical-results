import LowRankFiltering.Transport
import LowRankFiltering.Residual
import LowRankFiltering.PositiveOperatorIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The exact small-defect bounds for the implemented transition -/

namespace LowRankFiltering

open LowRankFiltering
open LowRankFiltering.PositiveOperatorIntegral
open ContinuousLinearMap MeasureTheory Set Filter intervalIntegral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

noncomputable def expWindowMass (M α T : ℝ) : ℝ :=
  M ^ 2 * (1 - Real.exp (-2 * α * T)) / (2 * α)

private theorem expWindowMass_nonneg {M α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    0 ≤ expWindowMass M α T := by
  have h : Real.exp (-2 * α * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  unfold expWindowMass
  positivity

private theorem expWindowMass_mono {M α u t : ℝ} (hα : 0 < α) (h : u ≤ t) :
    expWindowMass M α u ≤ expWindowMass M α t := by
  have he : Real.exp (-2 * α * t) ≤ Real.exp (-2 * α * u) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  unfold expWindowMass
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left he 1) (sq_nonneg M)) (by positivity)

private theorem integral_expWindowMass (M : ℝ) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    ∫ s in 0..t, M ^ 2 * Real.exp (-2 * α * (t-s)) = expWindowMass M α t := by
  let F (s : ℝ) := M ^ 2 / (2*α) * Real.exp (-2 * α * (t-s))
  have hF (s : ℝ) : HasDerivAt F (M ^ 2 * Real.exp (-2 * α * (t-s))) s := by
    have h := (((hasDerivAt_id s).const_sub t).const_mul (-2 * α)).exp.const_mul (M ^ 2 / (2*α))
    apply h.congr_deriv
    simp only [id_eq]
    field_simp
  have hInt : IntervalIntegrable (fun s => M ^ 2 * Real.exp (-2 * α * (t-s))) volume 0 t :=
    (by fun_prop : Continuous (fun s => M ^ 2 * Real.exp (-2 * α * (t-s)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s) hInt]
  unfold expWindowMass F
  rw [sub_self,mul_zero,Real.exp_zero,mul_one,sub_zero]
  ring

theorem exponential_conjugation_bound (W A : H →L[ℝ] H) :
    ‖W * A * star W‖ ≤ ‖W‖^2 * ‖A‖ := by
  calc
    _ ≤ ‖W * A‖ * ‖star W‖ := norm_mul_le _ _
    _ ≤ (‖W‖ * ‖A‖) * ‖star W‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le W A) (norm_nonneg _)
    _ = _ := by rw [norm_star]; ring

theorem exponentially_weighted_forcing
    {M α T t c : ℝ} (_hM : 0 ≤ M) (hα : 0 < α) (ht : 0 ≤ t) (htT : t ≤ T) (hc : 0 ≤ c)
    (W A : ℝ → H →L[ℝ] H)
    (hW : ∀ s ∈ Icc 0 t, ‖W s‖ ≤ M * Real.exp (-α * (t - s)))
    (hA : ∀ s ∈ Icc 0 t, ‖A s‖ ≤ c) :
    ‖∫ s in 0..t, W s * A s * star (W s)‖ ≤ expWindowMass M α T * c := by
  calc
    _ ≤ ∫ s in 0..t, (M ^ 2 * Real.exp (-2 * α * (t - s))) * c := by
      apply intervalIntegral.norm_integral_le_of_norm_le ht
      · refine Eventually.of_forall fun s hs => ?_
        have hs' : s ∈ Icc 0 t := ⟨hs.1.le,hs.2⟩
        refine (exponential_conjugation_bound (W s) (A s)).trans ?_
        have hw : ‖W s‖^2 ≤ (M * Real.exp (-α * (t - s)))^2 := by
          gcongr
          exact hW s hs'
        calc
          _ ≤ (M * Real.exp (-α * (t - s)))^2 * c :=
            mul_le_mul hw (hA s hs') (norm_nonneg _) (sq_nonneg _)
          _ = _ := by
            rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
            congr 3
            ring
      · exact (by fun_prop : Continuous (fun s =>
            (M ^ 2 * Real.exp (-2 * α * (t - s))) * c)).intervalIntegrable _ _
    _ = expWindowMass M α t * c := by
      rw [intervalIntegral.integral_mul_const, integral_expWindowMass M hα]
    _ ≤ _ := mul_le_mul_of_nonneg_right (expWindowMass_mono hα htT) hc

omit [FiniteDimensional ℝ H] in
private theorem bound_residual_force (D S R : H →L[ℝ] H) {q c d : ℝ}
    (hd : ‖D‖ ≤ q) (hs : ‖S‖ ≤ c) (hr : ‖R‖ ≤ d) :
    ‖D*S*D+R‖ ≤ d+c*q^2 := by
  have he : ‖D * S * D‖ ≤ ‖D‖^2 * ‖S‖ := by
    calc
      _ ≤ ‖D * S‖ * ‖D‖ := norm_mul_le _ _
      _ ≤ (‖D‖ * ‖S‖) * ‖D‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = _ := by ring
  have hDq : ‖D‖^2 ≤ q^2 := by gcongr
  calc
    _ ≤ ‖D * S * D‖ + ‖R‖ := norm_add_le _ _
    _ ≤ ‖D‖^2 * ‖S‖ + ‖R‖ := add_le_add he le_rfl
    _ ≤ _ := by
      rw [add_comm d, mul_comm c]
      exact add_le_add (mul_le_mul hDq hs (norm_nonneg _) (sq_nonneg _)) hr

set_option maxHeartbeats 1400000 in
-- The original matrix forcing is transported through the deterministic Lyapunov equation.
theorem residual_exact_norm_bound {F D S R : ℝ → H →L[ℝ] H} {T M α rn sn : ℝ}
    (sol : FundamentalSolution (fun s => -F s) 0 T)
    (hT : 0 ≤ T) (hM : 1 ≤ M) (hα : 0 < α) (hrn : 0 ≤ rn) (hsn : 0 ≤ sn)
    (hD : AbsolutelyContinuousOnInterval D 0 T)
    (hInt : IntervalIntegrable (fun s => D s * S s * D s + R s) volume 0 T)
    (hODE : ∀ᵐ s, s ∈ Icc 0 T → HasDerivAt D
      (F s * D s + D s * star (F s) + (D s * S s * D s + R s)) s)
    (hF : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 t, ‖sol.propagator t s‖ ≤ M * Real.exp (-α * (t - s)))
    (hR : ∀ s ∈ Icc 0 T, ‖R s‖ ≤ rn) (hS : ∀ s ∈ Icc 0 T, ‖S s‖ ≤ sn)
    (hsmall : 4 * (expWindowMass M α T * sn) *
      (M ^ 2 * ‖D 0‖ + expWindowMass M α T * rn) < 1) :
    let μ := expWindowMass M α T
    let h := M ^ 2 * ‖D 0‖ + μ * rn
    let b := μ * sn
    ∀ t ∈ Icc 0 T, ‖D t‖ ≤ 2 * h / (1 + Real.sqrt (1 - 4 * b * h)) := by
  dsimp only
  let μ := expWindowMass M α T
  have hμ := expWindowMass_nonneg (M := M) hα hT
  apply residual_root_bound (d := fun t => ‖D t‖)
  · exact (hD.continuousOn.mono (by rw [uIcc_of_le hT])).norm
  · have hM2 : 1 ≤ M ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hM2 (norm_nonneg (D 0)),mul_nonneg hμ hrn]
  · intro t ht q hq
    have hb := lyapunov_variation_of_constants sol le_rfl ht.1 ht.2 hD hInt hODE
    rw [hb]
    have hWt : ‖sol.propagator t 0‖ ≤ M := by
      have hp := hF t ht 0 ⟨le_rfl,ht.1⟩
      have hex : Real.exp (-α * (t-0)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      exact hp.trans (by simpa using mul_le_mul_of_nonneg_left hex (by linarith : 0 ≤ M))
    have hW2 : ‖sol.propagator t 0‖^2 ≤ M ^ 2 := by gcongr
    have hI := exponentially_weighted_forcing (by linarith) hα ht.1 ht.2
      (show 0 ≤ rn + sn * q ^ 2 by positivity)
      (fun s => sol.propagator t s) (fun s => D s * S s * D s + R s) (hF t ht)
      (fun s hs => bound_residual_force (D s) (S s) (R s) (hq s hs)
        (hS s ⟨hs.1,hs.2.trans ht.2⟩) (hR s ⟨hs.1,hs.2.trans ht.2⟩))
    have hU := (exponential_conjugation_bound (sol.propagator t 0) (D 0)).trans
      (mul_le_mul_of_nonneg_right hW2 (norm_nonneg _))
    have hN := norm_add_le
      (sol.propagator t 0 * D 0 * star (sol.propagator t 0))
      (∫ s in 0..t, sol.propagator t s * (D s * S s * D s + R s) * star (sol.propagator t s))
    exact hN.trans ((add_le_add hU hI).trans_eq (by ring))
  · exact mul_nonneg hμ hsn
  · exact hsmall

end LowRankFiltering
