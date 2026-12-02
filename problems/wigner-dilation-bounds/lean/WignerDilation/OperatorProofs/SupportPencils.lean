import WignerDilation.OperatorProofs.SupportDirections
import WignerDilation.OperatorProofs.PencilMaps

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # The same affine pencil written in support-direction coordinates -/

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Finset

namespace WignerDilation.OperatorProofs

open HermitianTraceDuality FiniteMatrixDuality MatrixTracePairing

variable {ι Q : Type*} [Fintype ι] [Fintype Q] [DecidableEq Q]

/-- Write the constant term and a real support direction as coefficients of an affine pencil. -/
noncomputable def supportCoefficients :
    (Herm Q × ((ι → Herm Q) →L[ℝ] ℝ)) →ₗ[ℝ] (Option ι → Matrix Q Q ℂ) where
  toFun h
    | none => h.1.val
    | some i => -((traceDirectionEquiv.symm h.2 i).val).transpose
  map_add' h k := by
    ext i a b
    cases i
    · rfl
    · change -((traceDirectionEquiv.symm (h.2 + k.2) _).val).transpose a b = _
      simp [map_add, Pi.add_apply, Matrix.transpose_apply, add_comm]
  map_smul' r h := by
    ext i a b
    cases i
    · rfl
    · change -((traceDirectionEquiv.symm (r • h.2) _).val).transpose a b = _
      simp [map_smul, Matrix.transpose_apply]

@[simp] theorem supportCoefficients_none (B : Herm Q) (f : (ι → Herm Q) →L[ℝ] ℝ) :
    supportCoefficients (B, f) none = B.val := rfl

@[simp] theorem supportCoefficients_some (B : Herm Q) (f : (ι → Herm Q) →L[ℝ] ℝ) (i : ι) :
    supportCoefficients (B, f) (some i) = -((traceDirectionEquiv.symm f i).val).transpose := rfl

theorem supportCoefficients_selfAdjoint (v : Herm Q × ((ι → Herm Q) →L[ℝ] ℝ)) :
    IsSelfAdjoint (supportCoefficients v) := by
  funext i
  cases i
  · exact v.1.property
  · exact (hermitian (traceDirectionEquiv.symm v.2 _)).transpose.neg

/-- All Hermitian affine coefficients arise in the support coordinates. -/
theorem supportCoefficients_surj_selfAdjoint (C : Option ι → Matrix Q Q ℂ)
    (self : IsSelfAdjoint C) : ∃ v : Herm Q × ((ι → Herm Q) →L[ℝ] ℝ),
      supportCoefficients v = C := by
  have hC (j : Option ι) : (C j).IsHermitian := congrFun self.star_eq j
  let B : Herm Q := ⟨C none, hC none⟩
  let T (i : ι) : Herm Q := ⟨-(C (some i)).transpose, (hC _).transpose.neg⟩
  refine ⟨(B, traceDirectionEquiv T), ?_⟩
  funext i
  cases i with
  | none => rfl
  | some i =>
    change -((traceDirectionEquiv.symm (traceDirectionEquiv T) i).val).transpose = C (some i)
    rw [LinearEquiv.symm_apply_apply]
    simp [T]

variable {A : Type*} [CStarAlgebra A]

/-- The literal ambient affine pencil in support coordinates. -/
noncomputable def supportPencil (Y : ι → A) :
    (Herm Q × ((ι → Herm Q) →L[ℝ] ℝ)) →ₗ[ℝ] CStarMatrix Q Q A :=
  ((affineMatrixPencil Y).restrictScalars ℝ).comp supportCoefficients

theorem supportPencil_selfAdjoint {Y : ι → A} (self : ∀ i, IsSelfAdjoint (Y i))
    (v : Herm Q × ((ι → Herm Q) →L[ℝ] ℝ)) : IsSelfAdjoint (supportPencil Y v) := by
  change star (affineMatrixPencil Y (supportCoefficients v)) = _
  rw [← affineMatrixPencil_star self, (supportCoefficients_selfAdjoint v).star_eq]
  rfl

/-- The diagonal vector tests the trace of the constant minus the prescribed direction. -/
theorem diagonalPairing_supportPencil (X : ι → Herm Q)
    (B : Herm Q) (f : (ι → Herm Q) →L[ℝ] ℝ) :
    (diagonalPairing (supportPencil (fun i => (X i).val) (B, f))).re = hermTrace B - f X := by
  classical
  let T := traceDirectionEquiv.symm f
  have hf : f X = ∑ i, dualMap (T i) (X i) := by
    rw [← traceDirectionEquiv.apply_symm_apply f, traceDirectionEquiv_apply]
  have eq (a b : Q) :
      supportPencil (fun i => (X i).val) (B, f) a b a b =
        B.val a b * (1 : Matrix Q Q ℂ) a b - ∑ i, (T i).val b a * (X i).val a b := by
    change affineMatrixPencil (fun i => (X i).val) (supportCoefficients (B, f)) a b a b = _
    rw [affineMatrixPencil_apply]
    simp only [supportCoefficients_none, supportCoefficients_some, Matrix.add_apply,
      Matrix.smul_apply, Matrix.sum_apply, Matrix.neg_apply,
      smul_eq_mul, Matrix.transpose_apply, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg, T]
  rw [diagonalPairing_apply, hf]
  simp only [eq, Finset.sum_sub_distrib, Complex.sub_re, Complex.re_sum]
  congr 1
  · simp only [hermTrace_apply, tr_apply, Matrix.trace, Matrix.diag, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ ne
      simp [ne.symm]
    · simp
  · simp only [dualMap_apply, tr_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Complex.re_sum]
    let F (a b : Q) (i : ι) := ((T i).val b a * (X i).val a b).re
    change (∑ a, ∑ b, ∑ i, F a b i) = ∑ i, ∑ b, ∑ a, F a b i
    calc
      _ = ∑ a, ∑ i, ∑ b, F a b i :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ b, F a b i := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end WignerDilation.OperatorProofs
