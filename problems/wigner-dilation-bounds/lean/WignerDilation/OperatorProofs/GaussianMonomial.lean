import WignerDilation.OperatorProofs.GaussianMoments
import Mathlib.Probability.Independence.Integration

namespace WignerDilation.OperatorProofs

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {μ : Measure Ω} {X : ι → Ω → ℝ}

theorem integral_pow_of_standardGaussian {Y : Ω → ℝ} (hY : HasLaw Y (gaussianReal 0 1) μ)
    (k : ℕ) : ∫ ω, Y ω ^ k ∂μ = ∫ x, x ^ k ∂gaussianReal 0 1 :=
  hY.integral_comp (f := fun x ↦ x ^ k) (by fun_prop)

open Nat in
/-- The exact expectation of any monomial in the underlying real Gaussian coordinates. -/
theorem integral_gaussian_monomial (hInd : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ) (k : ι → ℕ) :
    ∫ ω, ∏ i, (X i ω) ^ k i ∂μ =
      ∏ i, if Even (k i) then ((k i - 1)‼ : ℝ) else 0 := by
  have hpow : iIndepFun (fun i ω ↦ X i ω ^ k i) μ :=
    hInd.comp (fun i x ↦ x ^ k i) (fun _ ↦ by fun_prop)
  rw [hpow.integral_fun_prod_eq_prod_integral (fun i ↦
    (((hX i).aemeasurable).pow_const (k i)).aestronglyMeasurable)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [integral_pow_of_standardGaussian (hX i)]
  rcases Nat.even_or_odd (k i) with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [show k i = 2 * j by omega, integral_even_pow_standardGaussian]
    simp
  · rw [hj, integral_odd_pow_standardGaussian]
    simp

end WignerDilation.OperatorProofs
