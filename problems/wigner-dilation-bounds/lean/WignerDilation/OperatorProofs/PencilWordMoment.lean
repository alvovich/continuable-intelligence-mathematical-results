import WignerDilation.OperatorProofs.GUECyclicMoments
import WignerDilation.OperatorProofs.MatrixTracePaths

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix Equiv MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option maxHeartbeats 700000 in
-- Normalize independently elaborated finite-sum instances in the imported Wick theorem.
open Classical in
/-- Exact normalized expected trace of one nonempty even-length colored GUE word.
The rotation orbit count accounts for every finite matrix index. -/
theorem integral_normalizedTrace_colored_evenWord
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {d N m p : ℕ} (hm : m + 1 = 2 * p)
    (g : Fin d × (Fin N × Fin N) → Ω → ℝ)
    (hI : iIndepFun g μ) (hg : ∀ j, HasLaw (g j) (gaussianReal 0 1) μ)
    (c : Fin (m + 1) → Fin d) :
    (∫ ω, (N : ℂ)⁻¹ *
      Matrix.trace (List.ofFn fun j ↦ gueMatrix (fun q ↦ g (c j, q) ω)).prod ∂μ) =
      (N : ℂ)⁻¹ * ∑ a : {a : Perm (Fin (m + 1)) // IsWickPair a},
        if ∀ j, c (a.1 j) = c j then
          (N : ℂ) ^ Nat.card (Quotient (Perm.SameCycle.setoid (finRotate (m + 1) * a.1))) *
            ((N : ℂ)⁻¹) ^ p else 0 := by
  classical
  rw [integral_const_mul]
  congr 1
  have h := gue_cyclic_moment (D := Fin (m + 1)) (C := Unit) (d := d) (N := N) (p := p)
    (by simpa only [Fintype.card_fin] using hm)
    (finRotate (m + 1)) g hI hg (fun _ ↦ c)
  simp only [Fintype.sum_unique] at h
  simp_rw [trace_matrix_word_paths]
  convert h using 2
  split_ifs <;> rfl

end WignerDilation.OperatorProofs
