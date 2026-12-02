import OjaSubspaceTracking.MatrixFlows
import OjaSubspaceTracking.LinearPair

namespace OjaSubspaceTracking

open Matrix Set
open scoped Matrix.Norms.Frobenius

noncomputable section

variable {r s : Type*} [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq s]

omit [DecidableEq r] [DecidableEq s] [Fintype s] in
private theorem stack_right_mul (T : Matrix r r ℂ) (V : Matrix s r ℂ)
    (Q : Matrix r r ℂ) : stack T V * Q = stack (T * Q) (V * Q) := by
  ext i j
  rcases i with i | i <;> simp [stack, Matrix.mul_apply]

/-- The globally constructed Oja and graph solutions represent the same moving columns.
The finite linear lifts are reconstructed from the actual initial coefficients. -/
theorem global_graph_columns {A P P' : ℝ → Matrix (r ⊕ s) (r ⊕ s) ℂ}
    {L : ℝ → Matrix r r ℂ} {B : ℝ → Matrix r s ℂ}
    {C : ℝ → Matrix s r ℂ} {D : ℝ → Matrix s s ℂ}
    {U : ℝ → Matrix (r ⊕ s) r ℂ} {Z : ℝ → Matrix s r ℂ}
    {T₀ Q₀ : Matrix r r ℂ} {a : ℝ}
    (hcA : ContinuousOn A (Ici a)) (hcL : ContinuousOn L (Ici a)) (hcB : ContinuousOn B (Ici a))
    (hP : ∀ t ≥ a, EntryDerivative P (P' t) t)
    (hC : ∀ t ≥ a, P' t + P t * fromBlocks (L t) (B t) (C t) (D t) = A t * P t)
    (hU : ∀ t ≥ a, EntryDerivative U (ojaField (A t) (U t)) t)
    (hZ : ∀ t ≥ a, EntryDerivative Z (graphField (L t) (B t) (C t) (D t) (Z t)) t)
    (hT₀ : Q₀ * T₀ = 1) (hInit : U a = P a * stack T₀ (Z a * T₀)) :
    ∀ t ≥ a, Set.range (U t).mulVec = Set.range (P t * stack 1 (Z t)).mulVec := by
  have hcU : ContinuousOn U (Ici a) := fun t ht ↦
    (hU t ht).hasDerivAt_frobenius.continuousAt.continuousWithinAt
  have hcZ : ContinuousOn Z (Ici a) := fun t ht ↦
    (hZ t ht).hasDerivAt_frobenius.continuousAt.continuousWithinAt
  let G (t : ℝ) := (U t)ᴴ * A t * U t
  have hcG : ContinuousOn G (Ici a) :=
    ContinuousOn.matrixProduct (ContinuousOn.matrixProduct
      (ContinuousOn.matrixConjTranspose hcU) hcA) hcU
  let H (t : ℝ) := L t + B t * Z t
  have hcH : ContinuousOn H (Ici a) := hcL.add (ContinuousOn.matrixProduct hcB hcZ)
  intro t ht
  obtain ⟨S, SInv, hS₀, _, hS⟩ := exists_local_linear_inverse_pair ht hcG
    (show (1 : Matrix r r ℂ) * 1 = 1 by simp)
  obtain ⟨T, TInv, hiT, _, hT⟩ := exists_local_linear_inverse_pair ht hcH hT₀
  let W (u : ℝ) := stack (T u) (Z u * T u)
  let Y (u : ℝ) := U u * S u
  have hY (u : ℝ) (hu : u ∈ Icc a t) : EntryDerivative Y (A u * Y u) u :=
    oja_linear_lift (hU u hu.1) (hS u hu).1
  have hPW (u : ℝ) (hu : u ∈ Icc a t) :
      EntryDerivative (fun v ↦ P v * W v) (A u * (P u * W u)) u := by
    have hW : EntryDerivative W (fromBlocks (L u) (B u) (C u) (D u) * W u) u := by
      rw [show W u = stack (T u) (Z u * T u) by rfl, stack_mul, ← Matrix.mul_assoc (B u),
        ← Matrix.add_mul]
      exact (hT u hu).1.stack (graph_reconstruct (hT u hu).1 (hZ u hu.1))
    have hp := (hP u hu.1).mul hW
    have hEq : P' u * W u + P u * (fromBlocks (L u) (B u) (C u) (D u) * W u) =
        A u * (P u * W u) := by
      rw [← Matrix.mul_assoc, ← Matrix.add_mul, hC u hu.1, Matrix.mul_assoc]
    exact hEq ▸ hp
  have hY₀ : Y a = P a * W a := by simp only [Y, W, hS₀, Matrix.mul_one, hiT, hInit]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcA.mono (fun u hu ↦ hu.1) : ContinuousOn A (Icc a t))
  have heq := linear_flow_unique hY₀ hM hY hPW t ⟨ht, le_rfl⟩
  let M : Matrix (r ⊕ s) r ℂ := P t * stack (1 : Matrix r r ℂ) (Z t)
  have hWfac : P t * W t = M * T t := by
    change P t * W t = (P t * stack (1 : Matrix r r ℂ) (Z t)) * T t
    rw [Matrix.mul_assoc, stack_right_mul, Matrix.one_mul]
  calc
    _ = Set.range (Y t).mulVec :=
      (columnSpace_mul_of_right_inverse (Q := SInv t) (hS t ⟨ht, le_rfl⟩).2.2.2).symm
    _ = Set.range (fun x : r → ℂ ↦ (M * T t).mulVec x) :=
      congrArg (fun M : Matrix (r ⊕ s) r ℂ ↦ Set.range M.mulVec) (heq.trans hWfac)
    _ = _ := columnSpace_mul_of_right_inverse (Q := TInv t) (hT t ⟨ht, le_rfl⟩).2.2.2

end

end OjaSubspaceTracking
