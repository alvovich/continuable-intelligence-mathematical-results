import WignerDilation.OperatorProofs.GUERowUpperTransfer
import WignerDilation.OperatorProofs.GUERowMomentBound

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

/-- The actual normalized GUE row satisfies the sharp simultaneous almost-sure upper edge. -/
theorem ae_eventually_gue_row_upper_edge
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 0 < d)
    (g : (N : ℕ) → Fin d → Fin (N + 1) × Fin (N + 1) → Ω → ℝ)
    (hI : ∀ N, iIndepFun (fun ij : Fin d × (Fin (N + 1) × Fin (N + 1)) ↦
      g N ij.1 ij.2) μ)
    (hg : ∀ N i a, HasLaw (g N i a) (gaussianReal 0 1) μ) :
    ∀ᵐ ω ∂μ, ∀ u > 1 + Real.sqrt d, ∀ᶠ N : ℕ in atTop,
      Real.sqrt ‖gueSquareSum (fun i a ↦ g N i a ω)‖ < u := by
  apply ae_eventually_gue_row_upper_edge_of_moments hd g
  · intro N p
    exact integrable_realTrace_gueSquareSum_pow (fun ij ↦ g N ij.1 ij.2)
      (fun ij ↦ hg N ij.1 ij.2) p
  · intro N p hp hbudget
    have h := integral_realTrace_gueSquareSum_pow_le hd (Nat.succ_pos N) hp
      (fun ij ↦ g N ij.1 ij.2) (hI N) (fun ij ↦ hg N ij.1 ij.2)
    simpa only [gueSquareSum, Nat.cast_succ] using
      h (by simpa only [Nat.cast_succ] using hbudget)

end WignerDilation.OperatorProofs
