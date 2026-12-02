import WignerDilation.OperatorProofs.GUEPencilClosure
import WignerDilation.OperatorProofs.AffinePencilMomentLimit

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Almost-sure convergence of the actual Hermitian GUE affine-pencil norms -/

namespace WignerDilation.OperatorProofs

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology CStarAlgebra MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d k : ℕ}
variable {g : (N : ℕ) → Fin d × (Fin (N + 1) × Fin (N + 1)) → Ω → ℝ}

/-- The actual normalized Gaussian affine pencil converges in norm to its free counterpart.
The coordinate independence concerns each size individually. -/
theorem ae_tendsto_norm_gueAffinePencil (hk : 0 < k)
    (C : Matrix (Fin k) (Fin k) ℂ) (A : Fin d → Matrix (Fin k) (Fin k) ℂ)
    (hC : C.IsHermitian) (hA : ∀ i, (A i).IsHermitian)
    (hi : ∀ N, iIndepFun (g N) μ) (hg : ∀ N q, HasLaw (g N q) (gaussianReal 0 1) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun N => ‖gueAffinePencil C A (fun q => g N q ω)‖) atTop
      (𝓝 ‖fockAffinePencil C A‖) :=
  ae_tendsto_norm_gueAffinePencil_of_even_moment_tendsto hk C A hC hA hi hg
    ((ae_tendsto_normalizedTrace_gueAffinePencil C A g hi hg).mono fun _ h p => h (2 * p))

end WignerDilation.OperatorProofs
