import WignerDilation.OperatorProofs.PencilOddWord
import WignerDilation.OperatorProofs.PencilWordVariance

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv MeasureTheory ProbabilityTheory

/-- Odd words also have a summable inverse-square fluctuation bound, because a
two-face Wick pairing has to cross one of the odd faces. -/
theorem normalizedGUEWord_odd_square_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {d N m : ℕ}
    (hN : 0 < N) (hm : Odd (m + 1))
    (g : Fin d × (Fin N × Fin N) → Ω → ℝ)
    (hI : iIndepFun g μ) (hg : ∀ j, HasLaw (g j) (gaussianReal 0 1) μ)
    (c : Fin (m + 1) → Fin d) :
    let X ω := normalizedGUEWord (fun j ↦ g j ω) c
    Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ ∧ (∫ ω, ‖X ω‖ ^ 2 ∂μ) ≤
      (Nat.card {a : Perm (Fin (m + 1) ⊕ Fin (m + 1)) // IsWickPair a} : ℝ) *
        ((N : ℝ)⁻¹) ^ 2 := by
  let e (j : Fin (m + 1)) := c j.rev
  have hNo : IsEmpty {a : Perm (Fin (m + 1)) // IsWickPair a} :=
    isEmpty_wickPair_of_odd_card (by simpa only [Fintype.card_fin] using hm)
  have hSum :
      cyclicWickWeightTotal N (m + 1) (finRotate (m + 1)) c = 0 := by
    unfold cyclicWickWeightTotal
    exact Finset.sum_eq_zero fun a _ ↦ (hNo.false a).elim
  have hMean := integral_normalizedGUEWord_odd_eq_zero hm g hI hg c
  obtain ⟨hInt, hEq⟩ := normalizedGUEWord_square_fluctuation_identity g hI hg c
  simp only [hMean, sub_zero, zero_mul] at hInt hEq
  refine ⟨hInt, hEq.le.trans ((Complex.re_le_norm _).trans ?_)⟩
  have hLen : (m + 1) + (m + 1) = 2 * ((m + 1) + 0) := by omega
  change ‖∫ ω, normalizedGUEWord (fun j ↦ g j ω) c *
    normalizedGUEWord (fun j ↦ g j ω) e ∂μ‖ ≤ _
  rw [integral_twoWords_eq_cyclicSum hLen g hI hg c e, cyclicWickSum_split, hSum, zero_mul,
    zero_add]
  exact norm_crossWickWeightTotal_le hLen hN c e

end WignerDilation.OperatorProofs
