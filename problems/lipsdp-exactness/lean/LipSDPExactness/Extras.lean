import LipSDPExactness.Main

set_option autoImplicit false

/-!
# Further facts stated in the note

The optimal value as the largest Lipschitz constant over the biases, and a pair of weights which is
not balanced.
-/

namespace LipSDPExactness

open Matrix
open scoped NNReal Matrix.Norms.L2Operator

variable {ℓ : ℕ} {n : Fin (ℓ + 2) → ℕ}

/-- For balanced weights the optimal value of LipSDP-Neuron is the largest, over the choices of
biases, of the Lipschitz constants of the network. -/
theorem isGreatest_lipschitz {W : Weights n} (hW : Balanced W) :
    IsGreatest {K : ℝ≥0 | ∃ b, IsLeast (lipschitzBounds W b) K} ‖product W‖₊ :=
  ⟨⟨activeBias W, isLeast_of_le hW (norm_le_active W)⟩,
    fun _ ⟨b, hb⟩ => hb.2 (lipschitz_of_balanced hW b)⟩

/-- Widths `1, 2, 1`, `W 0 = (1, 1)ᵀ`, `W 1 = (2, -4)`. -/
def mixedPair : Weights (ℓ := 1) ![1, 2, 1] :=
  fun k => Matrix.of fun _ j => if k = 0 then 1 else (if (j : ℕ) = 0 then 2 else -4)

/-- These weights are not balanced, and the norm of their product is `2`. -/
theorem mixedPair_not_balanced : ¬ Balanced mixedPair ∧ ‖product mixedPair‖ = 2 := by
  constructor
  · rintro ⟨s, hs, hp⟩
    have e0 : 0 ≤ s 1 (0 : Fin 2) * 1 * s 0 (0 : Fin 1) := hp 0 (0 : Fin 2) (0 : Fin 1)
    have e1 : 0 ≤ s 1 (1 : Fin 2) * 1 * s 0 (0 : Fin 1) := hp 0 (1 : Fin 2) (0 : Fin 1)
    have h1 : 0 ≤ s 2 (0 : Fin 1) * 2 * s 1 (0 : Fin 2) := hp 1 (0 : Fin 1) (0 : Fin 2)
    have h2 : 0 ≤ s 2 (0 : Fin 1) * (-4) * s 1 (1 : Fin 2) := hp 1 (0 : Fin 1) (1 : Fin 2)
    rcases hs 0 (0 : Fin 1) with a | a <;> rcases hs 1 (0 : Fin 2) with b | b <;>
      rcases hs 1 (1 : Fin 2) with c | c <;> rcases hs 2 (0 : Fin 1) with d | d <;>
      rw [a, b] at e0 <;> rw [a, c] at e1 <;> rw [d, b] at h1 <;> rw [d, c] at h2 <;> linarith
  · let A : Matrix (Fin 2) (Fin 1) ℝ := mixedPair 0
    let B : Matrix (Fin 1) (Fin 2) ℝ := mixedPair 1
    have h : product mixedPair = B * (A * (1 : Matrix (Fin 1) (Fin 1) ℝ)) := rfl
    have hp : product mixedPair = (diagonal fun _ => -2 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [h, Matrix.mul_one]
      ext i j
      change ∑ c : Fin 2, (if (c : ℕ) = 0 then (2 : ℝ) else -4) * 1 = _
      rw [Subsingleton.elim i j]
      norm_num [Fin.sum_univ_two]
    rw [hp]
    exact (l2_opNorm_diagonal (𝕜 := ℝ) (fun _ : Fin 1 => (-2 : ℝ))).trans (by simp)

end LipSDPExactness
