import WignerDilation.OperatorProofs.MatrixFunctional

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Positive linear functionals give completely positive coordinate maps -/

namespace WignerDilation.OperatorProofs

open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] [Nonempty J]

theorem matrixFunctional_amplification_positive (f : CStarMatrix J J A →ₗ[ℂ] ℂ)
    (hstar : ∀ x, f (star x) = star (f x)) (hpos : ∀ x, 0 ≤ x → 0 ≤ f x)
    (M : CStarMatrix I I A) (hM : 0 ≤ M) :
    0 ≤ M.map (matrixFromFunctional f) := by
  apply (block_nonneg_iff_flatten_posSemidef _).mpr
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.isHermitian_iff_isSelfAdjoint.mpr
    have hflat : star (M.map (matrixFromFunctional f)) = M.map (matrixFromFunctional f) := by
      apply CStarMatrix.ext
      intro i j
      simp only [CStarMatrix.star_apply, CStarMatrix.map_apply]
      rw [← matrixFromFunctional_star f hstar]
      have hentry := congrArg (fun L : CStarMatrix I I A => L i j)
        (IsSelfAdjoint.of_nonneg hM).star_eq
      exact congrArg (matrixFromFunctional f) (by simpa only [CStarMatrix.star_apply] using hentry)
    exact congrArg flattenBlocks hflat
  · intro v
    rw [matrixFunctional_amplification_test]
    exact hpos _ (rectangular_compress_nonneg hM _)

variable {ι : Type*}

/-- Restrict the completely positive map to the actual generated C-star algebra. -/
noncomputable def generatedUCPOfFunctional (Y : ι → A) (n : ℕ) (hn : 0 < n)
    (f : CStarMatrix (Fin n) (Fin n) A →ₗ[ℂ] ℂ)
    (hstar : ∀ x, f (star x) = star (f x)) (hpos : ∀ x, 0 ≤ x → 0 ≤ f x)
    (hUnit : matrixFromFunctional f 1 = 1) : GeneratedUCP Y n where
  toLinearMap := (matrixFromFunctional f).comp (generatedCStar Y).subtype.toLinearMap
  unital := hUnit
  map_matrix_nonneg k M h := by
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    change 0 ≤ (M.map (fun z => (z : A))).map (matrixFromFunctional f)
    exact matrixFunctional_amplification_positive f hstar hpos _ h

theorem generatedUCPOfFunctional_coordinate (Y : ι → A) (n : ℕ) (hn : 0 < n)
    (f : CStarMatrix (Fin n) (Fin n) A →ₗ[ℂ] ℂ)
    (hstar : ∀ x, f (star x) = star (f x)) (hpos : ∀ x, 0 ≤ x → 0 ≤ f x)
    (hUnit : matrixFromFunctional f 1 = 1) (i : ι) :
    (generatedUCPOfFunctional Y n hn f hstar hpos hUnit).toLinearMap (generatedCoordinate Y i) =
      matrixFromFunctional f (Y i) := rfl

end WignerDilation.OperatorProofs
