import Isoholonomic.Frames.IsoholonomicWitnessLength
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Coordinate transport and stationary columns for isoholonomic loops -/

namespace Isoholonomic.Frames.IsoholonomicHomogeneous

open Matrix Set IsoholonomicBridge
open scoped BigOperators Matrix

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

section Reindex

variable {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] [DecidableEq κ']

/-- Relabel the ambient and computational coordinates of a horizontal loop. -/
theorem horizontalLoop_reindex {Q Q' : ℝ → Matrix ι ι ℂ} {F F' : ℝ → Matrix ι κ ℂ}
    (hL : HorizontalLoop Q Q' F F') (e : ι' ≃ ι) (f : κ' ≃ κ) :
    HorizontalLoop (fun t => (Q t).submatrix e e) (fun t => (Q' t).submatrix e e)
      (fun t => (F t).submatrix e f) (fun t => (F' t).submatrix e f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht r s
    exact hL.hasDeriv_Q t ht (e r) (e s)
  · intro r s
    exact hL.continuous_Q' (e r) (e s)
  · intro t ht r s
    exact hL.hasDeriv_F t ht (e r) (f s)
  · intro t ht
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hL.lift t ht]
  · intro t ht
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hL.frame t ht,
      Matrix.submatrix_one_equiv]
  · intro t ht
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hL.horizontal t ht,
      Matrix.submatrix_zero]
    rfl
  · exact congrArg (fun M : Matrix ι ι ℂ => M.submatrix e e) hL.closed

omit [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] in
/-- Holonomy is relabeled in the computational coordinates. -/
theorem holonomy_reindex (F : ℝ → Matrix ι κ ℂ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    holonomy (fun t => (F t).submatrix e f) = (holonomy F).submatrix f f := by
  rw [holonomy, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  rfl

omit [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] in
/-- The projection length is invariant under relabeling. -/
theorem length_reindex (Q' : ℝ → Matrix ι ι ℂ) (e : ι' ≃ ι) :
    length (fun t => (Q' t).submatrix e e) = length Q' := by
  have htr : ∀ D : Matrix ι ι ℂ, (D.submatrix e e).trace = D.trace := by
    intro D
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply] using
      Fintype.sum_equiv e (fun i => D (e i) (e i)) (fun i => D i i) (fun _ => rfl)
  simp only [length, Matrix.submatrix_mul_equiv, htr]

end Reindex

section Stationary

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Adjoin a stationary identity block to a rectangular frame or square projection. -/
def withStationary (G : Matrix ι κ ℂ) : Matrix (α ⊕ ι) (α ⊕ κ) ℂ :=
  fromBlocks 1 0 0 G

/-- The derivative of a matrix path with a stationary block. -/
def withStationaryDeriv (G : Matrix ι κ ℂ) : Matrix (α ⊕ ι) (α ⊕ κ) ℂ :=
  fromBlocks 0 0 0 G

omit [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype α] in
private theorem hasDerivWithinAt_withStationary {G G' : ℝ → Matrix ι κ ℂ}
    {S : Set ℝ} {t : ℝ}
    (h : ∀ r s, HasDerivWithinAt (fun u => G u r s) (G' t r s) S t)
    (r : α ⊕ ι) (s : α ⊕ κ) :
    HasDerivWithinAt (fun u => withStationary (G u) r s)
      (withStationaryDeriv (G' t) r s) S t := by
  cases r <;> cases s
  · simpa [withStationary, withStationaryDeriv] using hasDerivWithinAt_const t S _
  · simpa [withStationary, withStationaryDeriv] using hasDerivWithinAt_const t S (0 : ℂ)
  · simpa [withStationary, withStationaryDeriv] using hasDerivWithinAt_const t S (0 : ℂ)
  · simpa [withStationary, withStationaryDeriv] using h _ _

omit [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α] in
private theorem continuousOn_withStationaryDeriv {G' : ℝ → Matrix ι κ ℂ}
    {S : Set ℝ} (h : ∀ r s, ContinuousOn (fun t => G' t r s) S)
    (r : α ⊕ ι) (s : α ⊕ κ) :
    ContinuousOn (fun t => withStationaryDeriv (G' t) r s) S := by
  cases r <;> cases s
  · simp [withStationaryDeriv, continuousOn_const]
  · simp [withStationaryDeriv, continuousOn_const]
  · simp [withStationaryDeriv, continuousOn_const]
  · simpa [withStationaryDeriv] using h _ _

/-- Stationary columns preserve the horizontal-loop predicate. -/
theorem horizontalLoop_withStationary {Q Q' : ℝ → Matrix ι ι ℂ} {F F' : ℝ → Matrix ι κ ℂ}
    (hL : HorizontalLoop Q Q' F F') :
    HorizontalLoop (fun t => withStationary (α := α) (Q t))
      (fun t => withStationaryDeriv (Q' t))
      (fun t => withStationary (F t)) (fun t => withStationaryDeriv (F' t)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact hasDerivWithinAt_withStationary (hL.hasDeriv_Q t ht)
  · exact continuousOn_withStationaryDeriv hL.continuous_Q'
  · intro t ht
    exact hasDerivWithinAt_withStationary (hL.hasDeriv_F t ht)
  · intro t ht
    simp [withStationary, fromBlocks_conjTranspose, fromBlocks_multiply, hL.lift t ht]
  · intro t ht
    simp [withStationary, fromBlocks_conjTranspose, fromBlocks_multiply, hL.frame t ht,
      fromBlocks_one]
  · intro t ht
    simp [withStationary, withStationaryDeriv, fromBlocks_conjTranspose, fromBlocks_multiply,
      hL.horizontal t ht, fromBlocks_zero]
  · exact congrArg withStationary hL.closed

omit [Fintype κ] [DecidableEq κ] in
/-- A stationary block appends identity holonomy. -/
theorem holonomy_withStationary (F : ℝ → Matrix ι κ ℂ) :
    holonomy (fun t => withStationary (α := α) (F t)) = withStationary (holonomy F) := by
  simp [holonomy, withStationary, fromBlocks_conjTranspose, fromBlocks_multiply]

omit [Fintype κ] [DecidableEq κ] [DecidableEq α] in
/-- Stationary columns contribute zero length. -/
theorem length_withStationary (Q' : ℝ → Matrix ι ι ℂ) :
    length (fun t => withStationaryDeriv (α := α) (Q' t)) = length Q' := by
  simp [length, withStationaryDeriv, fromBlocks_multiply, Matrix.trace, Fintype.sum_sum_type]

end Stationary

#print axioms horizontalLoop_reindex
#print axioms horizontalLoop_withStationary

end

end Isoholonomic.Frames.IsoholonomicHomogeneous
