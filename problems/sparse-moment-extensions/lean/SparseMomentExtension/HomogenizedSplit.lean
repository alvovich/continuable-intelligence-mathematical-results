import SparseMomentExtension.MonomialRecovery

/-!
# Adding the projective coordinate to a split difference lattice
-/

open LinearMap

namespace SparseMomentExtension

variable {ι κ : Type*} [Fintype ι]

/-- The affine differences based at one exponent, calculated over the integers. -/
def exponentDifference (a : ι → κ → ℕ) (ref : ι) (i : ι) : κ → ℤ :=
  fun j ↦ (a i j : ℤ) - (a ref j : ℤ)

private def zeroLift : (κ → ℤ) →ₗ[ℤ] (Option κ → ℤ) where
  toFun v := fun
    | none => 0
    | some j => v j
  map_add' a b := by ext i; cases i <;> simp
  map_smul' z a := by ext i; cases i <;> simp

private def centeredTail (ref : κ → ℤ) : (Option κ → ℤ) →ₗ[ℤ] (κ → ℤ) where
  toFun v j := v (some j) - v none * ref j
  map_add' a b := by ext i; simp [add_mul]; ring
  map_smul' z a := by ext i; simp; ring

theorem row_mem_synthesis_range (row : ι → κ → ℤ) (i : ι) :
    row i ∈ (rowSynthesis row).range := by
  classical
  refine ⟨Pi.single i 1, ?_⟩
  rw [rowSynthesis_eq_sum]
  simp [Pi.single_apply, ite_smul]

/-- A splitting of the actual integer difference lattice gives a splitting of the
homogenized exponent rows used to recover the projective scale. -/
theorem homogenized_split_of_difference_split (a : ι → κ → ℕ) (ref : ι)
    (Q : Submodule ℤ (κ → ℤ))
    (hQ : IsCompl (rowSynthesis (exponentDifference a ref)).range Q) :
    ∃ R : Submodule ℤ (Option κ → ℤ),
      IsCompl (rowSynthesis (homogenizedExponent a)).range R := by
  let row := homogenizedExponent a
  let B := rowSynthesis row
  let D := rowSynthesis (exponentDifference a ref)
  let C := centeredTail (fun j ↦ (a ref j : ℤ))
  have hC (i : ι) : C (row i) = exponentDifference a ref i := by
    ext j
    simp [C, centeredTail, row, homogenizedExponent, exponentDifference]
  have hZ (i : ι) : zeroLift (exponentDifference a ref i) = row i - row ref := by
    ext j
    cases j <;> simp [zeroLift, row, homogenizedExponent, exponentDifference]
  have hCv {v : Option κ → ℤ} (hv : v ∈ B.range) : C v ∈ D.range := by
    obtain ⟨z, rfl⟩ := hv
    refine ⟨z, ?_⟩
    simp only [B, D, rowSynthesis_eq_sum, map_sum, map_smul, hC]
  have hZv {v : κ → ℤ} (hv : v ∈ D.range) : zeroLift v ∈ B.range := by
    obtain ⟨z, rfl⟩ := hv
    simp only [D, rowSynthesis_eq_sum, map_sum, map_smul, hZ]
    refine Submodule.sum_mem _ (fun i _ ↦ Submodule.smul_mem _ _ ?_)
    exact Submodule.sub_mem _ (row_mem_synthesis_range row i) (row_mem_synthesis_range row ref)
  let restore : (Option κ → ℤ) →ₗ[ℤ] (Option κ → ℤ) :=
    (LinearMap.proj none).smulRight (row ref)
  let r := restore + (zeroLift.comp D.range.subtype).comp
    ((D.range.projectionOnto Q hQ).comp C)
  have hrmem (v : Option κ → ℤ) : r v ∈ B.range :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (row_mem_synthesis_range row ref))
      (hZv ((D.range.projectionOnto Q hQ (C v)).property))
  let p := r.codRestrict B.range hrmem
  have hp (v : B.range) : p v = v := by
    apply Subtype.ext
    change r v.val = v.val
    have hpC : D.range.projectionOnto Q hQ (C v.val) = ⟨C v.val, hCv v.property⟩ :=
      Submodule.projectionOnto_apply_left hQ ⟨C v.val, hCv v.property⟩
    change v.val none • row ref + zeroLift ↑(D.range.projectionOnto Q hQ (C v.val)) = v.val
    rw [hpC]
    ext j
    cases j <;> simp [zeroLift, C, centeredTail, row, homogenizedExponent]
  exact ⟨p.ker, LinearMap.isCompl_of_proj hp⟩

end SparseMomentExtension
