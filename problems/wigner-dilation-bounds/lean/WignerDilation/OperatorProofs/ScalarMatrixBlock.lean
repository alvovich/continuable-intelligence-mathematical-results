import WignerDilation.OperatorProofs.PencilOrderLimits
import WignerDilation.OperatorProofs.MatrixAmplification
import Mathlib.Analysis.CStarAlgebra.Hom

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Scalar blocks in an amplified C-star algebra -/

open scoped CStarAlgebra Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace WignerDilation.OperatorProofs

variable {A Q : Type*} [CStarAlgebra A] [Fintype Q] [DecidableEq Q]

/-- The operator (B \otimes 1), as a star algebra homomorphism. -/
noncomputable def scalarMatrixBlock : Matrix Q Q ℂ →⋆ₐ[ℂ] CStarMatrix Q Q A :=
  { CStarMatrix.ofMatrixStarAlgEquiv.toAlgEquiv.toAlgHom.comp (Algebra.ofId ℂ A).mapMatrix with
    map_star' M := by
      ext i j
      change algebraMap ℂ A (star (M j i)) = star (algebraMap ℂ A (M j i))
      exact algebraMap_star_comm _ }

theorem scalarMatrixBlock_apply (M : Matrix Q Q ℂ) (i j : Q) :
    (scalarMatrixBlock (A := A) M) i j = M i j • (1 : A) :=
  Algebra.algebraMap_eq_smul_one _

theorem scalarMatrixBlock_injective [Nontrivial A] :
    Function.Injective (scalarMatrixBlock (A := A) (Q := Q)) := by
  intro B C eq
  ext i j
  apply FaithfulSMul.algebraMap_injective ℂ A
  exact congrArg (fun P : CStarMatrix Q Q A => P i j) eq

variable [PartialOrder A] [StarOrderedRing A]

theorem scalarMatrixBlock_norm [Nontrivial A] (B : Matrix Q Q ℂ) :
    ‖scalarMatrixBlock (A := A) B‖ = ‖B‖ :=
  NonUnitalStarAlgHom.norm_map scalarMatrixBlock scalarMatrixBlock_injective B

section
variable {X Y : Type*} [CStarAlgebra X] [CStarAlgebra Y]
  [PartialOrder X] [StarOrderedRing X] [PartialOrder Y] [StarOrderedRing Y]

private theorem nonneg_iff_of_starAlgHom (F : X →⋆ₐ[ℂ] Y) (injective : Function.Injective F)
    {x : X} (hx : IsSelfAdjoint x) : 0 ≤ F x ↔ 0 ≤ x := by
  rw [StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) (F x) (hx.map F),
    StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) x hx, hx.map_spectrum_real F injective]

private theorem le_scalar_of_norm_bound {x : X} (self : IsSelfAdjoint x)
    {r : ℝ} (bounded : ‖x‖ ≤ r) : x ≤ algebraMap ℝ X r :=
  self.le_algebraMap_norm_self.trans (algebraMap_mono X bounded)
end

/-- Scalar block positivity is reflected over every nonzero unital C-star algebra. -/
theorem scalarMatrixBlock_nonneg_iff [Nontrivial A] {B : Matrix Q Q ℂ}
    (hB : IsSelfAdjoint B) :
    0 ≤ scalarMatrixBlock (A := A) B ↔ 0 ≤ B :=
  nonneg_iff_of_starAlgHom (X := Matrix Q Q ℂ) (Y := CStarMatrix Q Q A)
    (scalarMatrixBlock (A := A)) (scalarMatrixBlock_injective (A := A)) hB

set_option maxHeartbeats 600000 in
-- The proof transfers between both inferred C-star norm and order structures.
/-- A positive pencil has bounded constant block once its trace and variable part
are bounded. This bound does not depend on the ambient C-star algebra. -/
theorem constant_block_norm_bound [Nontrivial A] {B : Matrix Q Q ℂ} (hB : IsSelfAdjoint B)
    {V : CStarMatrix Q Q A} (hV : IsSelfAdjoint V) {r T : ℝ} (bounded : ‖V‖ ≤ r)
    (positive : 0 ≤ scalarMatrixBlock (A := A) B + V) (tr : B.trace.re ≤ T) :
    ‖B‖ ≤ T + (Fintype.card Q + 1 : ℝ) * r := by
  let R := algebraMap ℝ (Matrix Q Q ℂ) r
  have r₀ := (norm_nonneg _).trans bounded
  have hVle : V ≤ algebraMap ℝ (CStarMatrix Q Q A) r :=
    le_scalar_of_norm_bound hV bounded
  have scalarR : scalarMatrixBlock (A := A) R = algebraMap ℝ (CStarMatrix Q Q A) r :=
    (scalarMatrixBlock (A := A) (Q := Q)).restrictScalars ℝ |>.commutes r
  have hb : 0 ≤ scalarMatrixBlock (A := A) (B + R) := by
    rw [map_add, scalarR]
    exact positive.trans (add_le_add_right hVle _)
  have hR : 0 ≤ R := algebraMap_nonneg _ r₀
  have hBR : 0 ≤ B + R :=
    (scalarMatrixBlock_nonneg_iff (A := A) (hB.add (IsSelfAdjoint.of_nonneg hR))).mp hb
  have hnorm := PositiveMatrixGeometry.norm_le_trace (B + R) (Matrix.nonneg_iff_posSemidef.mp hBR)
  have hRn : ‖R‖ ≤ r := by
    exact (CStarAlgebra.norm_le_iff_le_algebraMap R r₀ hR).mpr le_rfl
  have htraceR : R.trace.re = (Fintype.card Q : ℝ) * r := by
    rw [show R = r • (1 : Matrix Q Q ℂ) from Algebra.algebraMap_eq_smul_one _]
    simp [Matrix.trace_smul, Matrix.trace_one, Complex.mul_re, mul_comm]
  have hbNorm : ‖B‖ ≤ ‖B + R‖ + ‖R‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (B + R) R
  simp only [Matrix.trace_add, Complex.add_re, htraceR] at hnorm
  calc
    ‖B‖ ≤ ‖B + R‖ + ‖R‖ := hbNorm
    _ ≤ T + (Fintype.card Q : ℝ) * r + r := by linarith
    _ = T + (Fintype.card Q + 1 : ℝ) * r := by ring

end WignerDilation.OperatorProofs
