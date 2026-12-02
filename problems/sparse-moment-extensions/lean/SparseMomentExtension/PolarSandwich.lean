import SparseMomentExtension.Closure

/-!
# Restricting the dual of a cone when its retained section is exact
-/

open Set

namespace SparseMomentExtension

variable {E F X Y : Type*}
  [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
  [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
  [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
  [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]
  [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]

/-- If a set of forms is contained in P and its retained section contains the exact
section of P, its restricted dual has the same closure as the restricted dual of P.
The middle bipolar cone is automatically proper. -/
theorem restriction_duals_of_exact_section
    (p : E →ₗ[ℝ] X →ₗ[ℝ] ℝ) (q : F →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    [p.IsContPerfPair] [q.IsContPerfPair] (C : Set E) (P : ProperCone ℝ E)
    (i : F →L[ℝ] E) (r : X →L[ℝ] Y)
    (adjoint : ∀ x y, q y (r x) = p (i y) x)
    (hCP : C ⊆ P) (hsection : ∀ y, i y ∈ P → i y ∈ C) :
    r '' (ProperCone.dual p (P : Set E) : Set X) ⊆ r '' (ProperCone.dual p C : Set X) ∧
      closure (r '' (ProperCone.dual p (P : Set E) : Set X)) =
        closure (r '' (ProperCone.dual p C : Set X)) := by
  have hsub := ProperCone.dual_le_dual (p := p) hCP
  refine ⟨Set.image_mono hsub, ?_⟩
  let B := ProperCone.dual p.flip (ProperCone.dual p C : Set X)
  have hCB : C ⊆ B := ProperCone.subset_dual_dual
  have hBP : B ≤ P := by
    have h := ProperCone.dual_le_dual (p := p.flip) hsub
    rwa [P.dual_flip_dual p] at h
  have hBdual : ProperCone.dual p (B : Set E) = ProperCone.dual p C := by
    refine le_antisymm (ProperCone.dual_le_dual hCB) ?_
    intro x hx y hy
    exact hy hx
  have hsec : B.comap i = P.comap i := by
    ext z
    exact ⟨fun hz ↦ hBP hz, fun hz ↦ hCB (hsection z hz)⟩
  have he := equal_restriction_closures p q B P i r adjoint hsec
  rw [hBdual] at he
  exact congrArg (fun K : ProperCone ℝ Y ↦ (K : Set Y)) he.symm

end SparseMomentExtension
