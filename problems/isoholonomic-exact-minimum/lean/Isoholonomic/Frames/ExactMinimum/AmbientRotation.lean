import Isoholonomic.Frames.IsoholonomicBridge
import Mathlib.Tactic

/-! An ambient unitary preserves the horizontal-loop class, exact gate and length. -/

namespace Isoholonomic.AmbientRotation

open Matrix Set Isoholonomic.Frames.IsoholonomicBridge

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Apply the same ambient unitary to the entire lift. -/
theorem rotate_loop {P P' : ℝ → Matrix ι ι ℂ} {F F' : ℝ → Matrix ι κ ℂ}
    (hL : HorizontalLoop P P' F F') (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) :
    HorizontalLoop (fun t => U * P t * Uᴴ) (fun t => U * P' t * Uᴴ)
      (fun t => U * F t) (fun t => U * F' t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht r s
    have hUP : ∀ i j, HasDerivWithinAt (fun t => (U * P t) i j) ((U * P' t) i j)
        (Icc 0 1) t := fun i j =>
      (hasDerivWithinAt_mul (A := fun _ => U) (A' := 0)
        (fun r s => hasDerivWithinAt_const _ _ _) (hL.hasDeriv_Q t ht) i j).congr_deriv
          (by rw [Matrix.zero_mul, zero_add])
    exact (hasDerivWithinAt_mul (B := fun _ => Uᴴ) (B' := 0) hUP
      (fun i j => hasDerivWithinAt_const _ _ _) r s).congr_deriv
        (by rw [Matrix.mul_zero, add_zero])
  · intro r s
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ =>
        (continuousOn_const.mul (hL.continuous_Q' j i)).mul continuousOn_const
  · intro t ht r j
    exact (hasDerivWithinAt_mul (A := fun _ => U) (A' := 0)
      (fun i j => hasDerivWithinAt_const _ _ _) (hL.hasDeriv_F t ht) r j).congr_deriv
        (by rw [Matrix.zero_mul, zero_add])
  · intro t ht
    simp only [hL.lift t ht, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · intro t ht
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc (F t)ᴴ, ← Matrix.mul_assoc Uᴴ, hU,
      Matrix.one_mul, hL.frame t ht]
  · intro t ht
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc (F t)ᴴ, ← Matrix.mul_assoc Uᴴ, hU,
      Matrix.one_mul, hL.horizontal t ht]
  · simp only [hL.closed]

omit [Fintype κ] [DecidableEq κ] in
theorem holonomy_rotate (F : ℝ → Matrix ι κ ℂ) (U : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1) :
    holonomy (fun t => U * F t) = holonomy F := by
  simp only [holonomy, Matrix.conjTranspose_mul]
  rw [Matrix.mul_assoc (F 0)ᴴ, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]

omit [Fintype κ] [DecidableEq κ] in
theorem length_rotate (P' : ℝ → Matrix ι ι ℂ) (U : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1) :
    length (fun t => U * P' t * Uᴴ) = length P' := by
  have htrace (t : ℝ) :
      ((U * P' t * Uᴴ) * (U * P' t * Uᴴ)).trace = (P' t * P' t).trace := by
    calc
      _ = (U * (P' t * ((Uᴴ * U) * (P' t * Uᴴ)))).trace := by simp only [Matrix.mul_assoc]
      _ = (P' t * P' t).trace := by
        rw [hU, Matrix.one_mul, Matrix.trace_mul_comm U, ← Matrix.mul_assoc (P' t),
          Matrix.mul_assoc (P' t * P' t), hU, Matrix.mul_one]
  simp only [length, htrace]

end Isoholonomic.AmbientRotation

#print axioms Isoholonomic.AmbientRotation.rotate_loop
#print axioms Isoholonomic.AmbientRotation.holonomy_rotate
#print axioms Isoholonomic.AmbientRotation.length_rotate
