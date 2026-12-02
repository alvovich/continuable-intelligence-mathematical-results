import Mathlib.Analysis.CStarAlgebra.Matrix
import LowRankFiltering.GramianJets
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Uniform lower and upper energy bounds for the three literal window Gramians -/

namespace LowRankFiltering

open Matrix Set Filter MeasureTheory intervalIntegral
open scoped Topology Matrix.Norms.L2Operator

noncomputable def observationEnergy (a l b : ℝ) (z : Column) : ℝ :=
  ∫ s in 0..l, (observationFeature b z (a+s))^2

noncomputable def controlEnergy (a l b : ℝ) (z : Column) : ℝ :=
  ∫ s in 0..l, (controlFeature b z (a+s))^2

private theorem energy_positive {f : ℝ → ℝ} (h : AnalyticOnNhd ℝ f univ) (hne : f ≠ 0)
    (a l : ℝ) (hl : 0 < l) : 0 < ∫ s in 0..l, (f (a+s))^2 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t =>
    (h t (mem_univ _)).continuousAt
  have hsome : ∃ c ∈ Icc (0 : ℝ) l, 0 < (f (a+c))^2 := by
    by_contra! hh
    apply hne
    apply analytic_feature_identically_zero h (show a < a+l by linarith)
    intro t ht
    have hmem : t-a ∈ Icc 0 l := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hsq := hh (t-a) hmem
    rw [show a + (t-a) = t by ring] at hsq
    nlinarith
  simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hl
    continuousOn_const ((hc.comp (continuous_const.add continuous_id)).pow 2).continuousOn
    (fun s _ => sq_nonneg (f (a+s))) hsome

theorem observationEnergy_positive {a l b : ℝ} (hl : 0 < l) {z : Column}
    (hz : z ≠ 0) : 0 < observationEnergy a l b z :=
  energy_positive (observationFeature_analytic b z)
    (fun h => hz (observationFeature_eq_zero h)) a l hl

theorem controlEnergy_positive {a l b : ℝ} (hl : 0 < l) {z : Column}
    (hz : z ≠ 0) : 0 < controlEnergy a l b z :=
  energy_positive (controlFeature_analytic b z) (fun h => hz (controlFeature_eq_zero h)) a l hl

@[fun_prop]
theorem continuous_witnessRotation : Continuous rotation := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_iff_continuousAt.mpr fun t => (rotation_entry_analytic i j t).continuousAt

@[fun_prop]
theorem continuous_rotatingTransition : Continuous rotatingTransition := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_iff_continuousAt.mpr fun t =>
    (rotatingTransition_entry_analytic i j t).continuousAt

@[fun_prop]
theorem continuous_witnessTransition :
    Continuous (fun p : ℝ × ℝ => witnessTransition p.1 p.2) := by
  simp only [witnessTransition]
  fun_prop

private theorem observationEnergy_continuous (l δ : ℝ) :
    Continuous (fun p : ℝ × Column => observationEnergy p.1 l (p.1+δ) p.2) := by
  unfold observationEnergy
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  simp only [observationFeature]
  fun_prop

private theorem controlEnergy_continuous (l δ : ℝ) :
    Continuous (fun p : ℝ × Column => controlEnergy p.1 l (p.1+δ) p.2) := by
  unfold controlEnergy
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  simp only [controlFeature]
  fun_prop

private theorem observationEnergy_periodic (l δ : ℝ) (z : Column) :
    Function.Periodic (fun a => observationEnergy a l (a+δ) z) (Real.pi/2) := by
  intro a
  unfold observationEnergy
  apply intervalIntegral.integral_congr
  intro s _
  simp only [observationFeature]
  have ha : a + Real.pi / 2 + s = (a+s) + Real.pi / 2 := by ring
  have hb : a + Real.pi / 2 + δ = (a+δ) + Real.pi / 2 := by ring
  rw [ha,hb,witnessTransition_periodic]

private theorem controlEnergy_periodic (l δ : ℝ) (z : Column) :
    Function.Periodic (fun a => controlEnergy a l (a+δ) z) (Real.pi/2) := by
  intro a
  unfold controlEnergy
  apply intervalIntegral.integral_congr
  intro s _
  simp only [controlFeature]
  have ha : a + Real.pi / 2 + s = (a+s) + Real.pi / 2 := by ring
  have hb : a + Real.pi / 2 + δ = (a+δ) + Real.pi / 2 := by ring
  rw [ha,hb,witnessTransition_periodic]

private theorem observationEnergy_smul (a l b r : ℝ) (z : Column) :
    observationEnergy a l b (r • z) = r^2 * observationEnergy a l b z := by
  simp only [observationEnergy,observationFeature,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,
    mul_pow,intervalIntegral.integral_const_mul]

private theorem controlEnergy_smul (a l b r : ℝ) (z : Column) :
    controlEnergy a l b (r • z) = r^2 * controlEnergy a l b z := by
  simp only [controlEnergy,controlFeature,Matrix.transpose_smul,Matrix.smul_mul,
    Matrix.smul_apply,smul_eq_mul,mul_pow,intervalIntegral.integral_const_mul]

private theorem uniform_bounds_of_periodic_energy {f : ℝ → Column → ℝ}
    (hcont : Continuous (fun p : ℝ × Column => f p.1 p.2))
    (hpos : ∀ a z, z ≠ 0 → 0 < f a z)
    (hper : ∀ z, Function.Periodic (fun a => f a z) (Real.pi/2))
    (hsmul : ∀ a r z, f a (r • z) = r^2 * f a z) :
    ∃ m M : ℝ, 0 < m ∧ ∀ a z, m * ‖z‖^2 ≤ f a z ∧ f a z ≤ M * ‖z‖^2 := by
  let p := Real.pi / 2
  let S := Set.Icc 0 p ×ˢ Metric.sphere (0 : Column) 1
  have hP : 0 < p := half_pos Real.pi_pos
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_sphere _ _)
  have hSn : S.Nonempty := by
    have hiz : dominant ≠ 0 := by
      intro he
      simpa [dominant] using congrArg (fun z : Column => z 0 0) he
    have hn : 0 < ‖dominant‖ := norm_pos_iff.mpr hiz
    refine ⟨⟨0,‖dominant‖⁻¹ • dominant⟩,⟨le_rfl,hP.le⟩,?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hn.ne']
  obtain ⟨L,hL,hmin⟩ := hS.exists_isMinOn hSn hcont.continuousOn
  obtain ⟨U,hU,hmax⟩ := hS.exists_isMaxOn hSn hcont.continuousOn
  have hzOn (z : Column) (hz : z ∈ Metric.sphere (0 : Column) 1) : z ≠ 0 := by
    intro he
    simp [he] at hz
  refine ⟨f L.1 L.2,f U.1 U.2,hpos _ _ (hzOn _ hL.2),?_⟩
  intro a z
  by_cases hzero : z = 0
  · subst z
    have h := hsmul a 0 (0 : Column)
    simp at h
    simp [h]
  let w := ‖z‖⁻¹ • z
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hzero
  have hw : w ∈ Metric.sphere (0 : Column) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖‖z‖⁻¹ • z‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
  have hwz : ‖z‖ • w = z := by
    simp only [w,smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  obtain ⟨b,hb,he⟩ := (hper w).exists_mem_Ico₀ hP a
  have hbW : (b,w) ∈ S := ⟨⟨hb.1,hb.2.le⟩,hw⟩
  have hl := hmin hbW
  have hu := hmax hbW
  have hfz : f a z = ‖z‖^2 * f b w := by
    rw [← he, ← hsmul, hwz]
  rw [hfz]
  exact ⟨by simpa only [mul_comm (f L.1 L.2)] using
      mul_le_mul_of_nonneg_left hl (sq_nonneg ‖z‖),
    by simpa only [mul_comm (f U.1 U.2)] using
      mul_le_mul_of_nonneg_left hu (sq_nonneg ‖z‖)⟩

/-- Every positive observation window has uniform two-sided quadratic bounds.
The reference time can be either endpoint, or any fixed offset from the moving base. -/
theorem uniform_observation_windows {l : ℝ} (hl : 0 < l) (δ : ℝ) :
    ∃ m M : ℝ, 0 < m ∧ ∀ a z,
      m * ‖z‖^2 ≤ observationEnergy a l (a+δ) z ∧
        observationEnergy a l (a+δ) z ≤ M * ‖z‖^2 :=
  uniform_bounds_of_periodic_energy (observationEnergy_continuous l δ)
    (fun _ _ h => observationEnergy_positive hl h) (observationEnergy_periodic l δ)
    (fun a r z => observationEnergy_smul a l (a+δ) r z)

/-- Every positive window has uniform reachability bounds at its right endpoint. -/
theorem uniform_control_windows {l : ℝ} (hl : 0 < l) :
    ∃ m M : ℝ, 0 < m ∧ ∀ a z,
      m * ‖z‖^2 ≤ controlEnergy a l (a+l) z ∧ controlEnergy a l (a+l) z ≤ M * ‖z‖^2 :=
  uniform_bounds_of_periodic_energy (controlEnergy_continuous l l)
    (fun _ _ h => controlEnergy_positive hl h) (controlEnergy_periodic l l)
    (fun a r z => controlEnergy_smul a l (a+l) r z)

end LowRankFiltering
