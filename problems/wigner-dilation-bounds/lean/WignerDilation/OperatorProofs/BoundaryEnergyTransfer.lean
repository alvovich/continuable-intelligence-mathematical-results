import WignerDilation.OperatorProofs.BoundaryEnergyStep

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

variable {n : ℕ}

/-- A conjugation supported on the trailing coordinates preserves the
first-coordinate reserve when the result has the single-link block form. -/
theorem boundaryEnergyBound_of_block_conjugation
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ} {Q T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hL : Qᴴ * Q = 1) (hR : Q * Qᴴ = 1) {a b : ℝ}
    (hb : 0 ≤ b) (z w : ℂ) (hz : ‖z‖ ≤ a) (hw : ‖w‖ ≤ b) (hT : boundaryEnergyBound T a b)
    (hBlock :
      let U := extendColumnRotation Q
      let e := firstIndexEquiv (n + 1)
      let v : Fin (n + 1) → ℂ := Pi.single 0 w
      U * (A.submatrix e e) * Uᴴ = fromBlocks (Matrix.of fun _ _ : Unit ↦ z)
        (unitColumn v)ᴴ (unitColumn v) T) :
    boundaryEnergyBound A a b := by
  intro v
  let U := extendColumnRotation Q
  let e := firstIndexEquiv (n + 1)
  let x := v ∘ e
  let y := U *ᵥ x
  have hU : Uᴴ * U = 1 := (extendColumnRotation_unitary Q hL hR).1
  have hRest := firstLinkedBlock_boundaryEnergy z w T hb hz hw hT y
  dsimp only at hRest
  have hNorm := protectedUnitary_preserves_vector_normSq U hU x
  change (∑ i, ‖y i‖ ^ 2) = ∑ i, ‖x i‖ ^ 2 at hNorm
  have hFirst : y (.inl ()) = v 0 := by
    change (extendColumnRotation Q *ᵥ (v ∘ e)) (.inl ()) = _
    rw [extendColumnRotation, fromBlocks_mulVec, Sum.elim_inl, Matrix.one_mulVec,
      Matrix.zero_mulVec, add_zero]
    rfl
  have hSum : (∑ i, ‖x i‖ ^ 2) = ∑ i, ‖v i‖ ^ 2 :=
    e.sum_comp (fun i ↦ ‖v i‖ ^ 2)
  have hQuadr := protectedUnitary_preserves_quadratic (A.submatrix e e) U hU x
  change star y ⬝ᵥ ((U * A.submatrix e e * Uᴴ) *ᵥ y) =
    star x ⬝ᵥ (A.submatrix e e *ᵥ x) at hQuadr
  rw [hBlock] at hQuadr
  rw [hQuadr, hNorm, hSum, hFirst] at hRest
  have hx : x ∘ e.symm = v := by
    funext i
    simp [x, Function.comp_apply]
  have he : star x ⬝ᵥ (A.submatrix e e *ᵥ x) =
      star v ⬝ᵥ (A *ᵥ v) := by
    rw [Matrix.submatrix_mulVec_equiv, hx]
    change (star v ∘ e) ⬝ᵥ ((A *ᵥ v) ∘ e) = _
    exact comp_equiv_dotProduct_comp_equiv (star v) (A *ᵥ v) e
  rwa [he] at hRest

end WignerDilation.OperatorProofs
