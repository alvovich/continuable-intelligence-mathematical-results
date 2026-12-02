import WignerDilation.OperatorProofs.Support.BinaryFourierWeights
import WignerDilation.Support.MatrixTracePairing

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # The common binary witness as an exact finite moment family -/

namespace WignerDilation.OperatorProofs.Support.BinaryMomentConstruction

open Matrix MatrixTracePairing BinaryFourierWeights
open scoped BigOperators ComplexOrder

noncomputable section

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {m : ℕ}

/-- One binary witness realizes its prescribed moments with quadratic cost equal to total trace. -/
theorem binary_moments (P : Fin m → Matrix Q Q ℂ) (h : PositiveDilation.Compatible P) :
    ∃ W : (Fin m → Bool) → Matrix Q Q ℂ,
      (∀ b, (W b).PosSemidef) ∧ (∑ b, W b) = 1 ∧
      (∀ a, (∑ b, (frequency b a : ℝ) • W b) = P a) ∧
      (∑ b, (∑ a, (frequency b a : ℝ) ^ 2) * tr (W b)) = ∑ a, tr (P a) := by
  classical
  obtain ⟨W, hW, hw, hp⟩ := h
  have hm (a : Fin m) : (∑ b, (frequency b a : ℝ) • W b) = P a := by
    rw [← hp a]
    apply Finset.sum_congr rfl
    intro b _
    cases hb : b a <;> simp [frequency, hb]
  have ht : (∑ b, (∑ a, (frequency b a : ℝ) ^ 2) * tr (W b)) = ∑ a, tr (P a) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [← hp a, map_sum]
    apply Finset.sum_congr rfl
    intro b _
    cases hb : b a <;> simp [frequency, hb]
  exact ⟨W, hW, hw, hm, ht⟩

end

end WignerDilation.OperatorProofs.Support.BinaryMomentConstruction
