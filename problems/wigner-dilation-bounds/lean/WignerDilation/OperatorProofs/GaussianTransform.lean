import WignerDilation.OperatorProofs.GaussianSquare
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

namespace WignerDilation.OperatorProofs

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ι κ : Type*} [Fintype ι]

private noncomputable def columnTransform (u : ι → ℝ) :
    (ι × κ → ℝ) →L[ℝ] (κ → ℝ) :=
  ContinuousLinearMap.pi fun p ↦ ∑ i, u i • ContinuousLinearMap.proj (R := ℝ) (i, p)

private theorem columnTransform_apply (u : ι → ℝ) (x : ι × κ → ℝ) (p : κ) :
    columnTransform u x p = ∑ i, u i * x (i, p) := by
  simp [columnTransform, ContinuousLinearMap.pi_apply]

/-- A fixed unit linear combination of independent standard Gaussian rows retains independent
standard Gaussian coordinates. -/
theorem standardGaussian_independent_columns [Finite κ]
    {g : ι × κ → Ω → ℝ} (hi : iIndepFun g μ)
    (hg : ∀ p, HasLaw (g p) (gaussianReal 0 1) μ)
    (u : ι → ℝ) (hu : ∑ i, u i ^ 2 = 1) :
    (iIndepFun (fun p ω ↦ ∑ i, u i * g (i, p) ω) μ) ∧
      ∀ p, HasLaw (fun ω ↦ ∑ i, u i * g (i, p) ω) (gaussianReal 0 1) μ := by
  classical
  let := Fintype.ofFinite κ
  let Z : κ → Ω → ℝ := fun p ω ↦ ∑ i, u i * g (i, p) ω
  let W : κ → ι → Ω → ℝ := fun p i ω ↦ u i * g (i, p) ω
  have hgl (p : ι × κ) : HasGaussianLaw (g p) μ := (hg p).hasGaussianLaw
  have hjoint : HasGaussianLaw (fun ω p ↦ Z p ω) μ := by
    have h := (hi.hasGaussianLaw hgl).map_fun (columnTransform u)
    have hEq : (fun ω ↦ columnTransform u (fun a ↦ g a ω)) = fun ω p ↦ Z p ω := by
      funext ω p
      exact columnTransform_apply u _ p
    exact hEq ▸ h
  have hmem (p : κ) (i : ι) : MemLp (W p i) 2 μ := (hgl (i, p)).memLp_two.const_mul _
  have hvariance (p : ι × κ) : Var[g p; μ] = 1 := by simp [(hg p).variance_eq]
  have hcross (p q : κ) (i j : ι) :
      cov[W p i, W q j; μ] = if (i, p) = (j, q) then u i * u j else 0 := by
    change cov[fun ω ↦ u i * g (i, p) ω, fun ω ↦ u j * g (j, q) ω; μ] = _
    rw [covariance_const_mul_left, covariance_const_mul_right]
    split_ifs with h
    · cases Prod.mk.inj h with
      | intro h₁ h₂ =>
        subst j
        subst q
        rw [covariance_self (hg (i, p)).aemeasurable, hvariance, mul_one]
    · rw [(hi.indepFun h).covariance_eq_zero (hgl (i, p)).memLp_two (hgl (j, q)).memLp_two,
        mul_zero, mul_zero]
  have hcov (p q : κ) : cov[Z p, Z q; μ] = if p = q then 1 else 0 := by
    change cov[fun ω ↦ ∑ i, W p i ω, fun ω ↦ ∑ i, W q i ω; μ] = _
    rw [covariance_fun_sum_fun_sum (hmem p) (hmem q)]
    simp_rw [hcross, Prod.mk.injEq]
    by_cases h : p = q
    · simp [h, ← pow_two, hu]
    · simp [h]
  change iIndepFun Z μ ∧ ∀ p, HasLaw (Z p) (gaussianReal 0 1) μ
  refine ⟨hjoint.iIndepFun_of_covariance_eq_zero fun p q h ↦ by simp [hcov, h], fun p ↦ ?_⟩
  have hZ := hjoint.eval p
  have hm (i : ι) : ∫ ω, W p i ω ∂μ = 0 := by
    change (∫ ω, u i * g (i, p) ω ∂μ) = _
    simp [integral_const_mul, (hg (i, p)).integral_eq]
  have hmean : ∫ ω, Z p ω ∂μ = 0 := by
    change (∫ ω, ∑ i, W p i ω ∂μ) = _
    rw [integral_finsetSum _ fun i _ ↦ (hmem p i).integrable (by norm_num)]
    simp [hm]
  have hvar : Var[Z p; μ] = 1 := by
    rw [← covariance_self hZ.aemeasurable, hcov, if_pos rfl]
  exact ⟨hZ.aemeasurable, by rw [hZ.map_eq_gaussianReal, hmean, hvar, Real.toNNReal_one]⟩

end WignerDilation.OperatorProofs
