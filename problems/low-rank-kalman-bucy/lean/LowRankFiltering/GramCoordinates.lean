import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Sufficient representations and quotient coordinates

A linear map factors through an encoder exactly when the encoder's kernel lies in its kernel; the
quotient by the kernel is the smallest such encoder, with dimension equal to the rank.
-/

namespace LowRankFiltering.Gram

section Algebra

variable {R X Y Z : Type*} [Ring R]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z]

/-- The decoder on the observed image exists exactly under kernel inclusion. -/
theorem factors_range_iff_ker_le (E : X →ₗ[R] Z) (L : X →ₗ[R] Y) :
    (∃ D : LinearMap.range E →ₗ[R] Y, D.comp E.rangeRestrict = L) ↔
      LinearMap.ker E ≤ LinearMap.ker L := by
  constructor
  · rintro ⟨D, rfl⟩ x hx
    change D (E.rangeRestrict x) = 0
    have hzero : E.rangeRestrict x = 0 := by
      apply Subtype.ext
      exact hx
    rw [hzero, map_zero]
  · intro h
    refine ⟨((LinearMap.ker E).liftQ L h).comp E.quotKerEquivRange.symm.toLinearMap, ?_⟩
    ext x
    change (E.ker.liftQ L h) (E.quotKerEquivRange.symm ⟨E x, _⟩) = L x
    simp
end Algebra

section VectorSpace

variable {K X Y Z : Type*} [DivisionRing K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z]

/-- Full-target decoder criterion over a division ring. -/
theorem factors_iff_ker_le (E : X →ₗ[K] Z) (L : X →ₗ[K] Y) :
    (∃ D : Z →ₗ[K] Y, D.comp E = L) ↔ LinearMap.ker E ≤ LinearMap.ker L := by
  constructor
  · rintro ⟨D, rfl⟩
    exact E.ker_le_ker_comp D
  · intro h
    obtain ⟨D, hD⟩ := (factors_range_iff_ker_le E L).mpr h
    obtain ⟨F, hF⟩ := D.exists_extend
    refine ⟨F, ?_⟩
    ext x
    calc
      F (E x) = D (E.rangeRestrict x) :=
        congrArg (fun f : E.range →ₗ[K] Y => f (E.rangeRestrict x)) hF
      _ = L x := congrArg (fun f : X →ₗ[K] Y => f x) hD

/-- Unique coordinate isomorphism for surjections with equal kernels. -/
theorem same_kernel_coordinates (E : X →ₗ[K] Y) (F : X →ₗ[K] Z)
    (hE : Function.Surjective E) (hF : Function.Surjective F)
    (hker : E.ker = F.ker) :
    ∃! U : Y ≃ₗ[K] Z, U.toLinearMap.comp E = F := by
  let U := (E.quotKerEquivOfSurjective hE).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (F.quotKerEquivOfSurjective hF))
  have hU : U.toLinearMap.comp E = F := by
    ext x
    simp [U]
  refine ⟨U, hU, ?_⟩
  intro V hV
  apply LinearEquiv.ext
  intro y
  obtain ⟨x, rfl⟩ := hE y
  have hVx := LinearMap.congr_fun hV x
  have hUx := LinearMap.congr_fun hU x
  exact hVx.trans hUx.symm

/-- The quotient map by ker L is sufficient for L. -/
theorem quotient_sufficient (L : X →ₗ[K] Y) :
    ∃ D : (X ⧸ L.ker) →ₗ[K] Y, D.comp L.ker.mkQ = L :=
  ⟨L.ker.liftQ L le_rfl, L.ker.liftQ_mkQ L le_rfl⟩

/-- The observable quotient and range have equal finranks. -/
theorem quotient_finrank (L : X →ₗ[K] Y) :
    Module.finrank K (X ⧸ L.ker) = Module.finrank K L.range :=
  L.quotKerEquivRange.finrank_eq

/-- In finite dimension, every sufficient target has at least rank L coordinates. -/
theorem sufficient_finrank_minimal [FiniteDimensional K X] [FiniteDimensional K Z]
    (L : X →ₗ[K] Y) (E : X →ₗ[K] Z)
    (h : ∃ D : Z →ₗ[K] Y, D.comp E = L) :
    Module.finrank K L.range ≤ Module.finrank K Z := by
  have hker := (factors_iff_ker_le E L).mp h
  have hk := Submodule.finrank_mono hker
  have hE := E.finrank_range_add_finrank_ker
  have hL := L.finrank_range_add_finrank_ker
  have hz := E.range.finrank_le
  omega

end VectorSpace
section Algebra
variable {K X Z : Type*} [DivisionRing K]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Z] [Module K Z]
/-- Every map of rank at most r factors through exactly r scalar coordinates. -/
theorem factor_through_coordinates (S : X →ₗ[K] Z) (r : ℕ)
    (hr : Module.finrank K S.range ≤ r) :
    ∃ U : X →ₗ[K] (Fin r → K), ∃ D : (Fin r → K) →ₗ[K] Z, D.comp U = S := by
  have hd : Module.finrank K S.range ≤ Module.finrank K (Fin r → K) := by simpa using hr
  obtain ⟨e, he⟩ := (finrank_le_iff_exists_linearMap).mp hd
  let U := e.comp S.rangeRestrict
  have hk : U.ker ≤ S.ker := by
    intro x hx
    change e (S.rangeRestrict x) = 0 at hx
    have heq : e (S.rangeRestrict x) = e 0 := by simpa only [map_zero] using hx
    have hz := he heq
    exact congrArg Subtype.val hz
  obtain ⟨D, hD⟩ := (factors_iff_ker_le U S).mpr hk
  exact ⟨U, D, hD⟩
end Algebra
end LowRankFiltering.Gram
