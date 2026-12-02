import LowRankFiltering.LiteralStochasticModel
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Moments of the original normalized Gaussian initial condition -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set Filter Matrix
open scoped InnerProductSpace ENNReal NNReal ProbabilityTheory Matrix.Norms.L2Operator

abbrev StateSpace := EuclideanSpace ℝ (Fin 3)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X₀ : Ω → StateSpace} (hLaw : HasLaw X₀ (multivariateGaussian 0 (1 : Mat3)) P)

include hLaw in
private theorem gaussianInitial_memLp (i : Fin 3) : MemLp (fun ω => X₀ ω i) 2 P := by
  have hI : MemLp (id : StateSpace → StateSpace) 2 (multivariateGaussian 0 (1 : Mat3)) :=
    IsGaussian.memLp_two_id
  rw [← hLaw.map_eq] at hI
  exact (EuclideanSpace.proj i : StateSpace →L[ℝ] ℝ).comp_memLp'
    (hI.comp_of_map hLaw.aemeasurable)

noncomputable def gaussianInitialLp (i : Fin 3) : Lp ℝ 2 P :=
  (gaussianInitial_memLp hLaw i).toLp (fun ω => X₀ ω i)

theorem gaussianInitial_centered (i : Fin 3) :
    ∫ ω, gaussianInitialLp hLaw i ω ∂P = 0 := by
  have hC := MemLp.coeFn_toLp (gaussianInitial_memLp hLaw i)
  rw [integral_congr_ae (show (gaussianInitialLp hLaw i : Ω → ℝ) =ᵐ[P] _ from hC)]
  have hi := (measurePreserving_eval_multivariateGaussian
    (μ := (0 : StateSpace)) (i := i) Matrix.PosSemidef.one).fun_comp_hasLaw hLaw
  rw [hi.integral_eq,integral_id_gaussianReal]
  rfl

theorem gaussianInitial_covariance (i j : Fin 3) :
    ⟪gaussianInitialLp hLaw i, gaussianInitialLp hLaw j⟫_ℝ = (1 : Mat3) i j := by
  have hCov := hLaw.covariance_fun_comp (f := fun x => x i) (g := fun x => x j)
    (by fun_prop) (by fun_prop)
  rw [covariance_eval_multivariateGaussian Matrix.PosSemidef.one] at hCov
  have hc (k : Fin 3) : ∫ ω, X₀ ω k ∂P = 0 :=
    (integral_congr_ae (MemLp.coeFn_toLp (gaussianInitial_memLp hLaw k))).symm.trans
      (gaussianInitial_centered hLaw k)
  rw [covariance,hc i,hc j] at hCov
  simp only [sub_zero] at hCov
  rw [← hCov,L2.inner_def]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (gaussianInitial_memLp hLaw i),
    MemLp.coeFn_toLp (gaussianInitial_memLp hLaw j)] with ω h₁ h₂
  change ⟪gaussianInitialLp hLaw i ω,gaussianInitialLp hLaw j ω⟫_ℝ = _
  rw [show gaussianInitialLp hLaw i ω = X₀ ω i from h₁,
    show gaussianInitialLp hLaw j ω = X₀ ω j from h₂, Real.inner_apply]

/-- Independence of the actual initial state and each noise implies the initial/noise
orthogonality used by the centered covariance computation. -/
theorem gaussianInitial_noise_orthogonal {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hInd : ∀ t, X₀ ⟂ᵢ[P] W t) {T : ℝ} (hT : 0 ≤ T) (i : Fin 3) (s : Horizon T) :
    ⟪gaussianInitialLp hLaw i,brownianLp hW (brownianTime s)⟫_ℝ = 0 := by
  let : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  rw [← wienerIntegral_pulse hW hT s]
  apply wienerIntegral_orthogonal_of_independent hW hT (gaussianInitial_memLp hLaw i)
  intro t
  exact (hInd (brownianTime t)).comp (by fun_prop : Measurable (fun x : StateSpace => x i))
    measurable_id

end LowRankFiltering
