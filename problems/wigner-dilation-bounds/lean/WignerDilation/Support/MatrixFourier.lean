import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! # Lifting scalar Parseval identities to rectangular matrix functions -/

namespace WignerDilation.Support.MatrixFourier

open scoped BigOperators ComplexConjugate
open MeasureTheory

variable {Ω I N Q : Type*} [MeasurableSpace Ω] [Fintype N]
variable (μ : Measure Ω)

/-- Integrating cross Gram matrices, with their actual finite row sum. -/
noncomputable def integratedGram (X Y : N → Q → Ω → ℂ) : Matrix Q Q ℂ :=
  fun i j => ∫ x, ∑ r, conj (X r i x) * Y r j x ∂μ

/-- Scalar cross Parseval identities imply the full matrix identity.
The scalar identities are instantiated by actual Fourier coefficients in each application. -/
theorem hasSum_gram (X Y : N → Q → Ω → ℂ) (CX CY : I → Matrix N Q ℂ)
    (hs : ∀ r i j, HasSum (fun n => conj (CX n r i) * CY n r j)
      (∫ x, conj (X r i x) * Y r j x ∂μ))
    (hi : ∀ r i j, Integrable (fun x => conj (X r i x) * Y r j x) μ) :
    HasSum (fun n => (CX n).conjTranspose * CY n) (integratedGram μ X Y) := by
  apply Pi.hasSum.2
  intro i
  apply Pi.hasSum.2
  intro j
  have h := hasSum_sum (s := Finset.univ) (fun r _ => hs r i j)
  convert h using 1
  · ext n
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  · exact integral_finsetSum _ (fun r _ => hi r i j)

end WignerDilation.Support.MatrixFourier
