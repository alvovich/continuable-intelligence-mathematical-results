import LowRankFiltering.WienerIntegral
import Mathlib.Probability.Moments.Covariance

/-! # Mean and orthogonality of deterministic Wiener integrals of the original noises -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal ProbabilityTheory Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
variable {T : ℝ} (hT : 0 ≤ T)

include hT in
private theorem bounded_functional_zero_on_pulses
    (l : Lp ℝ 2 (timeMeasure T) →L[ℝ] ℝ)
    (hl : ∀ s : Horizon T, l (clockPulse s) = 0) (x : Lp ℝ 2 (timeMeasure T)) :
    l x = 0 := by
  refine (pulseSpan_dense hT).induction_on (p := fun r => l r = 0) x
    (isClosed_eq l.continuous continuous_const) ?_
  intro a
  change l (a : Lp ℝ 2 (timeMeasure T)) = 0
  refine Submodule.span_induction ?_ (map_zero l) ?_ ?_ a.property
  · rintro x ⟨s,rfl⟩
    exact hl s
  · intro x y _ _ hx hy
    rw [map_add,hx,hy,add_zero]
  · intro r x _ hx
    rw [map_smul,hx,smul_zero]

omit [IsProbabilityMeasure P] in
theorem wienerIntegral_orthogonal_of_pulses (Y : Lp ℝ 2 P)
    (hY : ∀ s : Horizon T, ⟪Y,brownianLp hB (brownianTime s)⟫_ℝ = 0)
    (f : Lp ℝ 2 (timeMeasure T)) :
    ⟪Y,wienerIntegral hB hT f⟫_ℝ = 0 := by
  let L := (innerSL ℝ Y).comp (wienerIntegral hB hT).toContinuousLinearMap
  change L f = 0
  apply bounded_functional_zero_on_pulses hT
  intro s
  change ⟪Y,wienerIntegral hB hT (clockPulse s)⟫_ℝ = 0
  rw [wienerIntegral_pulse,hY]

theorem wienerIntegral_centered (f : Lp ℝ 2 (timeMeasure T)) :
    ∫ ω, wienerIntegral hB hT f ω ∂P = 0 := by
  let Y : Lp ℝ 2 P := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top _ _) 1
  have hin (Z : Lp ℝ 2 P) : ⟪Y,Z⟫_ℝ = ∫ ω, Z ω ∂P := by
    dsimp only [Y]
    rw [L2.inner_indicatorConstLp_one, setIntegral_univ]
  rw [← hin]
  apply wienerIntegral_orthogonal_of_pulses hB hT
  intro s
  rw [hin]
  have he := MemLp.coeFn_toLp ((hB.isGaussianProcess.hasGaussianLaw_eval
    (brownianTime s)).memLp_two)
  rw [integral_congr_ae (show (brownianLp hB (brownianTime s) : Ω → ℝ)
    =ᵐ[P] B (brownianTime s) from he), hB.integral_eval]

omit [IsProbabilityMeasure P] in
private theorem lp_inner_eq_integral_product {X Y : Ω → ℝ} (hx : MemLp X 2 P)
    (hy : MemLp Y 2 P) :
    ⟪hx.toLp X,hy.toLp Y⟫_ℝ = ∫ ω, X ω * Y ω ∂P := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx.coeFn_toLp,hy.coeFn_toLp] with ω hX hY
  change ⟪hx.toLp X ω,hy.toLp Y ω⟫_ℝ = X ω * Y ω
  rw [Real.inner_apply,hX,hY]

/-- Source independence gives a vanishing cross term against every deterministic time kernel. -/
theorem wienerIntegral_orthogonal_of_independent {X : Ω → ℝ} (hx : MemLp X 2 P)
    (hI : ∀ s : Horizon T, X ⟂ᵢ[P] B (brownianTime s))
    (f : Lp ℝ 2 (timeMeasure T)) : ⟪hx.toLp X,wienerIntegral hB hT f⟫_ℝ = 0 := by
  apply wienerIntegral_orthogonal_of_pulses hB hT
  intro s
  have hy := (hB.isGaussianProcess.hasGaussianLaw_eval (brownianTime s)).memLp_two
  have h := (hI s).covariance_eq_zero hx hy
  rw [covariance_eq_sub hx hy, hB.integral_eval, mul_zero, sub_zero] at h
  change ⟪hx.toLp X,hy.toLp (B (brownianTime s))⟫_ℝ = 0
  exact (lp_inner_eq_integral_product hx hy).trans h

theorem wienerIntegral_independent_noises {V : ℝ≥0 → Ω → ℝ} (hV : IsPreBrownianReal V P)
    (hI : ∀ s t : Horizon T, B (brownianTime s) ⟂ᵢ[P] V (brownianTime t))
    (f g : Lp ℝ 2 (timeMeasure T)) :
    ⟪wienerIntegral hB hT f,wienerIntegral hV hT g⟫_ℝ = 0 := by
  apply wienerIntegral_orthogonal_of_pulses hV hT
  intro t
  rw [real_inner_comm]
  exact wienerIntegral_orthogonal_of_independent hB hT
    ((hV.isGaussianProcess.hasGaussianLaw_eval (brownianTime t)).memLp_two)
    (fun s => (hI s t).symm) f

end LowRankFiltering
