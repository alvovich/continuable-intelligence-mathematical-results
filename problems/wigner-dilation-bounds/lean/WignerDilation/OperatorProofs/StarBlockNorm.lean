import WignerDilation.OperatorProofs.PencilMaps
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Data.Matrix.Basis

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Norm of a self-adjoint star-block pencil -/

namespace WignerDilation.OperatorProofs

open Matrix
open scoped CStarAlgebra Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {A : Type*} [CStarAlgebra A]

/-- Isometric insertion into a single diagonal entry. -/
def diagonalCorner {J : Type*} [Fintype J] [DecidableEq J] (j : J) :
    A →⋆ₙₐ[ℂ] CStarMatrix J J A where
  toFun a := CStarMatrix.ofMatrix (Matrix.single j j a)
  map_zero' := by simp
  map_add' x y := by
    change CStarMatrix.ofMatrix (Matrix.single j j (x + y)) = _
    rw [Matrix.single_add]
    rfl
  map_smul' c a := by
    change CStarMatrix.ofMatrix (Matrix.single j j (c • a)) = _
    rw [← Matrix.smul_single]
    rfl
  map_star' a := by
    change CStarMatrix.ofMatrix (Matrix.single j j (star a)) =
      CStarMatrix.ofMatrix ((Matrix.single j j a)ᴴ)
    rw [Matrix.conjTranspose_single]
  map_mul' a b := by
    change CStarMatrix.ofMatrix (Matrix.single j j (a * b)) =
      CStarMatrix.ofMatrix (Matrix.single j j a * Matrix.single j j b)
    rw [Matrix.single_mul_single_same]

variable [PartialOrder A] [StarOrderedRing A] in
theorem norm_diagonalCorner {J : Type*} [Fintype J] [DecidableEq J] (j : J) (a : A) :
    ‖diagonalCorner j a‖ = ‖a‖ := by
  apply NonUnitalStarAlgHom.norm_map
  intro x y h
  have e := congrArg (fun M : CStarMatrix J J A => M j j) h
  simpa [diagonalCorner] using e

variable {d : ℕ}

@[simp] private theorem zero_ne_fin_succ (i : Fin d) : (0 : Fin (d + 1)) ≠ i.succ :=
  i.succ_ne_zero.symm

/-- The upper arm of the block matrix containing the tuple in its top row. -/
def starBlockArm (X : Fin d → A) : CStarMatrix (Fin (d + 1)) (Fin (d + 1)) A :=
  CStarMatrix.ofMatrix (Matrix.of fun i j =>
    Fin.cases (Fin.cases 0 X j) (fun _ => 0) i)

@[simp] theorem starBlockArm_zero_succ (X : Fin d → A) (j : Fin d) :
    starBlockArm X 0 j.succ = X j := rfl

@[simp] theorem starBlockArm_succ (X : Fin d → A) (i : Fin d) (j : Fin (d + 1)) :
    starBlockArm X i.succ j = 0 := rfl

@[simp] theorem starBlockArm_zero (X : Fin d → A) (i : Fin (d + 1)) :
    starBlockArm X i 0 = 0 := by
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private theorem starBlockArm_mul_self (X : Fin d → A) : starBlockArm X * starBlockArm X = 0 := by
  ext i j
  rw [CStarMatrix.mul_apply]
  simp [Fin.sum_univ_succ]

private theorem starBlockArm_mul_star (X : Fin d → A) :
    starBlockArm X * star (starBlockArm X) =
      diagonalCorner (0 : Fin (d + 1)) (∑ i, X i * star (X i)) := by
  ext i j
  change (starBlockArm X * star (starBlockArm X)) i j = (Matrix.single 0 0 _) i j
  rw [CStarMatrix.mul_apply]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Fin.sum_univ_succ, CStarMatrix.star_apply]

private theorem norm_add_star_of_sq_eq_zero {B : Type*} [NonUnitalCStarAlgebra B] {x : B}
    (h : x * x = 0) : ‖x + star x‖ ^ 2 = ‖x * star x‖ := by
  have hs : IsSelfAdjoint (x + star x) := by simp [IsSelfAdjoint, add_comm]
  have h' : star x * star x = 0 := by simpa only [star_mul, star_zero] using congrArg star h
  have e : (x + star x) * (x + star x) = x * star x + star x * x := by
    simp only [add_mul, mul_add, h, h', zero_add, add_comm]
  rw [pow_two, ← CStarRing.norm_star_mul_self, hs.star_eq, e]
  have hzero : (x * star x) * (star x * x) = 0 := by
    rw [← mul_assoc, mul_assoc x, h', mul_zero, zero_mul]
  have h₁ : IsSelfAdjoint (x * star x) := by simp [IsSelfAdjoint, star_mul]
  have h₂ : IsSelfAdjoint (star x * x) := by simp [IsSelfAdjoint, star_mul]
  have hx : ‖x * star x‖ = ‖x‖ * ‖x‖ := by
    simpa only [star_star, norm_star] using (CStarRing.norm_star_mul_self (x := star x))
  rw [h₁.norm_add_eq_max h₂ hzero, hx, CStarRing.norm_star_mul_self, max_self]

variable [PartialOrder A] [StarOrderedRing A] in
/-- The star block has operator norm equal to the square root of the row-square norm. -/
theorem norm_starBlockArm_add_star (X : Fin d → A) (self : ∀ i, IsSelfAdjoint (X i)) :
    ‖starBlockArm X + star (starBlockArm X)‖ = Real.sqrt ‖∑ i, X i * X i‖ := by
  have h := norm_add_star_of_sq_eq_zero (starBlockArm_mul_self X)
  rw [starBlockArm_mul_star, norm_diagonalCorner] at h
  simp_rw [fun i => (self i).star_eq] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- Hermitian scalar coefficients of the star block in the actual affine pencil. -/
def starBlockCoefficient (i : Fin d) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.single 0 i.succ 1 + Matrix.single i.succ 0 1

theorem starBlockCoefficient_hermitian (i : Fin d) : (starBlockCoefficient i).IsHermitian := by
  change (starBlockCoefficient i)ᴴ = starBlockCoefficient i
  simp [starBlockCoefficient, Matrix.conjTranspose_add, Matrix.conjTranspose_single, add_comm]

/-- The literal Hermitian affine pencil is exactly the row arm plus its adjoint. -/
theorem affineMatrixPencil_starBlock (X : Fin d → A) (self : ∀ i, IsSelfAdjoint (X i)) :
    affineMatrixPencil X (fun | none => 0 | some i => starBlockCoefficient i) =
      starBlockArm X + star (starBlockArm X) := by
  ext i j
  rw [affineMatrixPencil_apply]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [starBlockCoefficient, Matrix.single_apply, CStarMatrix.star_apply,
      fun i => (self i).star_eq, Finset.sum_ite_eq']

end

end WignerDilation.OperatorProofs
