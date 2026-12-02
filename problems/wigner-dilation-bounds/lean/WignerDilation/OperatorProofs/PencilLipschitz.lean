import WignerDilation.OperatorProofs.ScalarMatrixBlock
import WignerDilation.OperatorProofs.PencilMaps

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Uniform coefficient estimates for the literal affine pencils -/

open Finset
open scoped CStarAlgebra Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace WignerDilation.OperatorProofs

variable {ι Q A : Type*} [Fintype ι] [Fintype Q] [DecidableEq Q] [CStarAlgebra A]

/-- The same operator acting on each coordinate of the amplification. -/
noncomputable def repeatMatrixBlock : A →⋆ₐ[ℂ] CStarMatrix Q Q A :=
  { CStarMatrix.ofMatrixStarAlgEquiv.toAlgEquiv.toAlgHom.comp (Matrix.scalarAlgHom Q ℂ) with
    map_star' a := by
      ext i j
      change (if i = j then star a else 0) = star (if j = i then a else 0)
      by_cases e : i = j
      · subst j
        simp
      · simp [e, Ne.symm e] }

theorem repeatMatrixBlock_apply (a : A) (i j : Q) :
    (repeatMatrixBlock (Q := Q) a) i j = if i = j then a else 0 := rfl

theorem scalarTensor_eq_scalarBlock_mul (C : Matrix Q Q ℂ) (a : A) :
    scalarTensor C a = scalarMatrixBlock (A := A) C * repeatMatrixBlock a := by
  ext i j
  change C i j • a =
    ∑ k, (scalarMatrixBlock (A := A) C) i k * (repeatMatrixBlock (Q := Q) a) k j
  rw [Finset.sum_eq_single j]
  · simp only [scalarMatrixBlock_apply, repeatMatrixBlock_apply, if_true, smul_mul_assoc,
      one_mul]
  · intro k _ ne
    simp only [repeatMatrixBlock_apply, if_neg ne, mul_zero]
  · simp

variable [PartialOrder A] [StarOrderedRing A]

theorem scalarTensor_norm_le (C : Matrix Q Q ℂ) (a : A) :
    ‖scalarTensor C a‖ ≤ ‖C‖ * ‖a‖ := by
  rw [scalarTensor_eq_scalarBlock_mul]
  exact (norm_mul_le _ _).trans
    (mul_le_mul (NonUnitalStarAlgHom.norm_apply_le scalarMatrixBlock C)
      (NonUnitalStarAlgHom.norm_apply_le repeatMatrixBlock a) (norm_nonneg _) (norm_nonneg _))

omit [PartialOrder A] [StarOrderedRing A] in
theorem affineMatrixPencil_decompose (Y : ι → A) (C : Option ι → Matrix Q Q ℂ) :
    affineMatrixPencil Y C = scalarMatrixBlock (A := A) (C none) +
      ∑ i, scalarTensor (C (some i)) (Y i) := by
  ext i j
  simp only [affineMatrixPencil_apply, CStarMatrix.add_apply, scalarMatrixBlock_apply, scalarTensor]
  change _ = C none i j • (1 : A) +
    (∑ k, Matrix.of fun a b => C (some k) a b • Y k) i j
  simp [Matrix.sum_apply]

/-- The coefficient norm bound is independent of the ambient C-star algebra. -/
theorem affineMatrixPencil_norm_le (Y : ι → A) (C : Option ι → Matrix Q Q ℂ)
    {R : ℝ} (cap : ∀ i, ‖Y i‖ ≤ R) :
    ‖affineMatrixPencil Y C‖ ≤ (1 + (Fintype.card ι : ℝ) * R) * ‖C‖ := by
  rw [affineMatrixPencil_decompose]
  have hv (i : ι) : ‖scalarTensor (C (some i)) (Y i)‖ ≤ R * ‖C‖ :=
    (scalarTensor_norm_le _ _).trans
      ((mul_le_mul (norm_le_pi_norm C _) (cap i) (norm_nonneg _) (norm_nonneg _)).trans_eq
        (mul_comm _ _))
  calc
    _ ≤ ‖scalarMatrixBlock (A := A) (C none)‖ + ∑ i, ‖scalarTensor (C (some i)) (Y i)‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ ≤ ‖C‖ + ∑ _ : ι, R * ‖C‖ :=
      add_le_add ((NonUnitalStarAlgHom.norm_apply_le (scalarMatrixBlock (A := A)) (C none)).trans
        (norm_le_pi_norm C _)) (Finset.sum_le_sum fun i _ => hv i)
    _ = _ := by simp; ring

/-- A uniform tuple bound makes all real-valued pencil norm tests equicontinuous. -/
theorem affineMatrixPencil_norm_dist_le (Y : ι → A) (C D : Option ι → Matrix Q Q ℂ)
    {R : ℝ} (cap : ∀ i, ‖Y i‖ ≤ R) :
    dist ‖affineMatrixPencil Y C‖ ‖affineMatrixPencil Y D‖ ≤
      (1 + (Fintype.card ι : ℝ) * R) * dist C D := by
  rw [Real.dist_eq, dist_eq_norm]
  apply (abs_norm_sub_norm_le _ _).trans
  rw [← map_sub]
  exact affineMatrixPencil_norm_le Y (C - D) cap

end WignerDilation.OperatorProofs
