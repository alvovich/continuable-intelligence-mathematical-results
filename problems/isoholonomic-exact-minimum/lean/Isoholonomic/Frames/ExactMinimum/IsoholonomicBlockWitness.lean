import Isoholonomic.Frames.ExactMinimum.IsoholonomicDirectSum
import Isoholonomic.Frames.ExactMinimum.IsoholonomicLatticeWitness

/-! # Orthogonal block upper witnesses for the isoholonomic problem -/

namespace Isoholonomic.Frames.IsoholonomicHomogeneous

open Matrix Set IsoholonomicBridge IsoholonomicWitness Isoholonomic.SpectralChain
open scoped BigOperators Matrix

noncomputable section

variable {b : Type*} [Fintype b] [DecidableEq b]

/-- Run an arbitrary finite family of sorted one-normal phase blocks simultaneously. -/
theorem exists_phase_blocks_loop (n : b → ℕ) (q : ∀ i, Fin (n i) → ℝ)
    (hq : ∀ i j, 0 < q i j ∧ q i j < 1) (horder : ∀ i, Monotone (q i)) :
    ∃ (P P' : ℝ → Matrix (Σ i, Fin (n i + 1)) (Σ i, Fin (n i + 1)) ℂ)
      (F F' : ℝ → Matrix (Σ i, Fin (n i + 1)) (Σ i, Fin (n i)) ℂ),
      HorizontalLoop P P' F F' ∧
      holonomy F = diagonal (fun j : Σ i, Fin (n i) => E (-(2 * Real.pi * q j.1 j.2)) 1) ∧
      length P' ^ 2 = ∑ i, (2 * Real.pi) ^ 2 * symmetricPhaseCost (List.ofFn (q i)) := by
  choose P P' F F' hL hΓ hlen hspeed using fun i =>
    exists_codimension_one_phase_loop_with_speed (q i) (hq i) (horder i)
  refine ⟨simultaneousBlocks P, simultaneousBlocks P', simultaneousBlocks F,
    simultaneousBlocks F', horizontalLoop_simultaneousBlocks hL, ?_, ?_⟩
  · rw [holonomy_simultaneousBlocks]
    simp only [hΓ, blockDiagonal'_diagonal]
  · exact lengthSq_simultaneousBlocks P' _
      (fun i => (hlen i) ▸ sq_nonneg (length (P' i))) hspeed

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A stationary block consumes its represented coordinates but has no length or holonomy cost. -/
theorem stationary_horizontalLoop :
    HorizontalLoop (fun _ => (1 : Matrix α α ℂ)) (fun _ => (0 : Matrix α α ℂ))
      (fun _ => (1 : Matrix α α ℂ)) (fun _ => (0 : Matrix α α ℂ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro t _ r s
    simpa only [Matrix.zero_apply] using hasDerivWithinAt_const t (Icc (0 : ℝ) 1)
      ((1 : Matrix α α ℂ) r s)
  · intro r s
    exact continuousOn_const
  · intro t _ r s
    simpa only [Matrix.zero_apply] using hasDerivWithinAt_const t (Icc (0 : ℝ) 1)
      ((1 : Matrix α α ℂ) r s)
  · intro t ht
    simp
  · intro t ht
    simp
  · intro t ht
    simp

#print axioms exists_phase_blocks_loop
#print axioms stationary_horizontalLoop

end

end Isoholonomic.Frames.IsoholonomicHomogeneous
