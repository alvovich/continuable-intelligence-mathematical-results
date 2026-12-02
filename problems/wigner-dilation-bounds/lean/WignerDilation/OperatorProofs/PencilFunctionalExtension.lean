import WignerDilation.OperatorProofs.PencilMaps
import Mathlib.LinearAlgebra.Isomorphisms

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Derive a positive functional from the exact affine pencil tests -/

namespace WignerDilation.OperatorProofs

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {A ι Q : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable [Fintype ι] [Fintype Q] [DecidableEq Q]

local notation "Coefficient" => Option ι → Matrix Q Q ℂ
abbrev HermitianPencilCoefficients (ι Q : Type*) :=
  ↥(selfAdjoint.submodule ℝ (Option ι → Matrix Q Q ℂ))
local notation "HermitianCoefficient" => (HermitianPencilCoefficients ι Q)

noncomputable def realPencil (Y : ι → A) (hY : ∀ i, IsSelfAdjoint (Y i)) :
    HermitianCoefficient →ₗ[ℝ] RealSelfAdjoint (CStarMatrix Q Q A) where
  toFun C := ⟨affineMatrixPencil Y C, by
    change star (affineMatrixPencil Y (C : Coefficient)) = affineMatrixPencil Y C
    rw [← affineMatrixPencil_star hY, C.property.star_eq]⟩
  map_add' C D := Subtype.ext (map_add (affineMatrixPencil Y) (C : Coefficient) (D : Coefficient))
  map_smul' c C := Subtype.ext ((affineMatrixPencil Y).restrictScalars ℝ |>.map_smul c C.val)

def unitCoefficient : HermitianCoefficient := by
  let C : Coefficient := fun o => match o with | none => 1 | some _ => 0
  refine ⟨C, ?_⟩
  change star C = C
  funext o
  cases o <;> simp [C]

theorem realPencil_unit (Y : ι → A) (hY : ∀ i, IsSelfAdjoint (Y i)) :
    realPencil Y hY (unitCoefficient : HermitianCoefficient) =
      realSelfAdjointUnit (A := CStarMatrix Q Q A) := by
  apply Subtype.ext
  apply CStarMatrix.ext
  intro i j
  change affineMatrixPencil Y (unitCoefficient : HermitianCoefficient) i j = _
  by_cases h : i = j
  · simp [affineMatrixPencil_apply, unitCoefficient, realSelfAdjointUnit, h]
  · simp [affineMatrixPencil_apply, unitCoefficient, realSelfAdjointUnit, h]

omit [Fintype ι] [Fintype Q] [DecidableEq Q] in
private theorem complex_eq_of_same_on_selfAdjoint
    {f g : Coefficient →ₗ[ℂ] ℂ}
    (same : ∀ x : Coefficient, IsSelfAdjoint x → f x = g x) : f = g := by
  apply LinearMap.ext
  intro x
  have h₁ : IsSelfAdjoint (x + star x) := by
    rw [IsSelfAdjoint, star_add, star_star, add_comm]
  have h₂ : IsSelfAdjoint (Complex.I • (x - star x)) := by
    rw [IsSelfAdjoint, star_smul, star_sub, star_star]
    simp [← smul_neg]
  have hs := same _ h₁
  have hd := same _ h₂
  simp only [map_add] at hs
  simp only [map_smul, map_sub, smul_eq_mul, mul_right_inj' Complex.I_ne_zero] at hd
  linear_combination (hs + hd) / 2

/-- A positive-pencil implication yields a positive complex functional on the ambient matrix
algebra with exactly the required evaluation on every coefficient. -/
theorem exists_pencil_functional (Y : ι → A) (hY : ∀ i, IsSelfAdjoint (Y i))
    (X : ι → Matrix Q Q ℂ) (hX : ∀ i, IsSelfAdjoint (X i))
    (test : ∀ C : HermitianCoefficient,
      0 ≤ affineMatrixPencil Y (C : Coefficient) →
      0 ≤ (diagonalPairing (affineMatrixPencil X (C : Coefficient))).re) :
    ∃ f : CStarMatrix Q Q A →ₗ[ℂ] ℂ, (∀ M, f (star M) = star (f M)) ∧
      (∀ M, 0 ≤ M → 0 ≤ f M) ∧
      ∀ C : Coefficient, f (affineMatrixPencil Y C) = diagonalPairing (affineMatrixPencil X C) := by
  let P := realPencil (Q := Q) Y hY
  let S := LinearMap.range P
  let ℓ : Coefficient →ₗ[ℂ] ℂ := (diagonalPairing (Q := Q)).comp (affineMatrixPencil (Q := Q) X)
  let R : HermitianCoefficient →ₗ[ℝ] ℝ := Complex.reCLM.toLinearMap.comp
    ((ℓ.restrictScalars ℝ).comp (selfAdjoint.submodule ℝ Coefficient).subtype)
  have hpos (C : HermitianCoefficient) (hc : 0 ≤ (P C).val) : 0 ≤ R C :=
    test C hc
  have hker : LinearMap.ker P ≤ LinearMap.ker R := by
    intro C hc
    have hC := LinearMap.mem_ker.mp hc
    have h₁ := hpos C (by rw [hC]; exact le_rfl)
    have h₂ := hpos (-C) (by rw [map_neg, hC, neg_zero]; exact le_rfl)
    rw [map_neg] at h₂
    exact LinearMap.mem_ker.mpr (le_antisymm (neg_nonneg.mp h₂) h₁)
  let p : S →ₗ[ℝ] ℝ := ((LinearMap.ker P).liftQ R hker).comp P.quotKerEquivRange.symm.toLinearMap
  have hp (C : HermitianCoefficient) : p (P.rangeRestrict C) = R C := by
    unfold p
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have h := P.quotKerEquivRange.symm_apply_apply (P.ker.mkQ C)
    exact congrArg (P.ker.liftQ R hker) h
  have hP : realSelfAdjointUnit ∈ S := ⟨unitCoefficient, realPencil_unit Y hY⟩
  have hPpos (s : S) (hs : 0 ≤ s.val.val) : 0 ≤ p s := by
    obtain ⟨C, hC⟩ := s.property
    have h : P.rangeRestrict C = s := Subtype.ext hC
    rw [← h, hp]
    exact hpos C (hC.symm ▸ hs)
  obtain ⟨q, hq, hqpos⟩ := extend_positive_realSelfAdjoint S hP p hPpos
  let f := complexifySelfAdjoint q.toLinearMap
  refine ⟨f, complexifySelfAdjoint_star _, fun M => complexifySelfAdjoint_positive _ hqpos, ?_⟩
  have heq : f.comp (affineMatrixPencil Y) = ℓ := by
    apply complex_eq_of_same_on_selfAdjoint
    intro C hC
    let C₀ : HermitianCoefficient := ⟨C, hC⟩
    have hreal : (ℓ C).im = 0 := by
      have h := diagonalPairing_star (affineMatrixPencil X C)
      rw [← affineMatrixPencil_star hX, hC.star_eq] at h
      have h' := congrArg Complex.im h
      simp only [Complex.star_def, Complex.conj_im] at h'
      change (ℓ C).im = -(ℓ C).im at h'
      linarith
    change f ((P C₀).val) = ℓ C
    rw [complexifySelfAdjoint_apply]
    have he : q (P C₀) = R C₀ := (hq (P.rangeRestrict C₀)).trans (hp C₀)
    rw [show q.toLinearMap (P C₀) = q (P C₀) from rfl, he]
    apply Complex.ext
    · rfl
    · simpa using hreal.symm
  exact fun C => congrArg (fun l : Coefficient →ₗ[ℂ] ℂ => l C) heq

end WignerDilation.OperatorProofs
