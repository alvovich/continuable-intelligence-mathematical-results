import WignerDilation.OperatorProofs.PencilWordSquared
import WignerDilation.OperatorProofs.PencilWordCovariance

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv MeasureTheory ProbabilityTheory

/-- A literal even Gaussian trace word has normalized squared fluctuation of order
(N^{-2}), with a constant depending only on the fixed word length. -/
theorem normalizedGUEWord_square_fluctuation
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {d N m p : ℕ} (hN : 0 < N) (hm : m + 1 = 2 * p)
    (g : Fin d × (Fin N × Fin N) → Ω → ℝ)
    (hI : iIndepFun g μ) (hg : ∀ j, HasLaw (g j) (gaussianReal 0 1) μ)
    (c : Fin (m + 1) → Fin d) :
    let X ω := normalizedGUEWord (fun j ↦ g j ω) c
    let C := ∫ ω, X ω ∂μ
    Integrable (fun ω ↦ ‖X ω - C‖ ^ 2) μ ∧ (∫ ω, ‖X ω - C‖ ^ 2 ∂μ) ≤
      (Nat.card {a : Perm (Fin (m + 1) ⊕ Fin (m + 1)) // IsWickPair a} : ℝ) *
        ((N : ℝ)⁻¹) ^ 2 := by
  obtain ⟨hInt, hEq⟩ := normalizedGUEWord_square_fluctuation_identity g hI hg c
  refine ⟨hInt, hEq.le.trans ?_⟩
  exact (Complex.re_le_norm _).trans
    (norm_covariance_normalizedGUEWords_le hN hm hm g hI hg c (fun i ↦ c i.rev))

end WignerDilation.OperatorProofs
