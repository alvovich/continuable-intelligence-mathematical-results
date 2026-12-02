import WignerDilation.OperatorProofs.FockRightOperators
import WignerDilation.OperatorProofs.VectorStateRange
import WignerDilation.OperatorProofs.PencilMaps
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Bounded resolvent and vacuum commutator on the actual word Fock space -/

open ContinuousLinearMap Matrix
open scoped InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra

namespace WignerDilation.OperatorProofs

section Resolvent

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Outside the symmetric norm interval, the self-adjoint resolvent is positive. -/
theorem positive_inverse_of_norm_lt {X : A} (self : IsSelfAdjoint X)
    {r : ℝ} (h : ‖X‖ < r) :
    ∃ R : A, 0 ≤ R ∧
      (algebraMap ℝ A r - X) * R = 1 ∧ R * (algebraMap ℝ A r - X) = 1 := by
  have hr := (norm_nonneg X).trans_lt h
  have scale : ‖r⁻¹ • X‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
    exact (div_lt_iff₀ hr).mpr (by simpa using h)
  let U := (Units.oneSub (r⁻¹ • X) scale)
  have factor :
      algebraMap ℝ A r - X = algebraMap ℝ A r * (1 - r⁻¹ • X) := by
    rw [mul_sub, mul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul,
      mul_inv_cancel₀ hr.ne', one_smul]
  have hu : IsUnit (algebraMap ℝ A r - X) := by
    have eq : (U : A) = 1 - r⁻¹ • X := Units.val_oneSub ..
    rw [factor, ← eq]
    exact ((hr.ne'.isUnit).map (algebraMap ℝ A)).mul U.isUnit
  let P := hu.unit
  have hp : (0 : A) ≤ P := by
    change 0 ≤ (hu.unit : A)
    rw [IsUnit.unit_spec]
    exact sub_nonneg.mpr (self.le_algebraMap_norm_self.trans (algebraMap_mono A h.le))
  refine ⟨(P⁻¹ : Aˣ), CFC.inv_nonneg_of_nonneg P hp, ?_, ?_⟩
  · rw [← IsUnit.unit_spec hu]
    exact Units.mul_inv P
  · rw [← IsUnit.unit_spec hu]
    exact Units.inv_mul P

end Resolvent

section Words

variable {ι : Type*} [DecidableEq ι]

/-- Bounded annihilation of the last letter of a word. -/
noncomputable def annihilateRight (i : ι) : FockOperator ι :=
  reverseWords * star (creation i) * reverseWords

theorem annihilateRight_apply (i : ι) (x : WordFock ι) (w : List ι) :
    annihilateRight i x w = x (w ++ [i]) := by
  change reverseWords ((creation i).adjoint (reverseWords x)) w = _
  rw [reverseWords_apply, creation_adjoint_apply, reverseWords_apply, List.reverse_cons,
    List.reverse_reverse]

theorem annihilateRight_vacuum (i : ι) :
    annihilateRight i (vacuumVector : WordFock ι) = 0 := by
  ext w
  rw [annihilateRight_apply]
  change ((lp.single 2 [] (1 : ℂ) : WordFock ι) (w ++ [i])) = _
  simp [lp.single_apply]

/-- A right-annihilation commutator detects exactly the vacuum boundary. -/
theorem annihilateRight_semicircular (i j : ι) :
    annihilateRight i * semicircular j =
      semicircular j * annihilateRight i + if i = j then vacuumProjection else 0 := by
  ext x w
  have split (w : List ι) :
      ((if i = j then vacuumProjection else (0 : FockOperator ι)) x) w =
        if i = j then vacuumProjection x w else 0 := by
    split_ifs <;> rfl
  change (annihilateRight i (semicircular j x)) w =
    semicircular j (annihilateRight i x) w +
      ((if i = j then vacuumProjection else (0 : FockOperator ι)) x) w
  rw [annihilateRight_apply, split, vacuumProjection_apply]
  cases w with
  | nil =>
    rw [List.nil_append, semicircular_cons, semicircular_nil,
      annihilateRight_apply]
    by_cases h : i = j <;> simp [h, add_comm]
  | cons a w =>
    rw [List.cons_append, semicircular_cons, semicircular_cons]
    simp only [List.cons_ne_nil, if_false, ite_self, add_zero, annihilateRight_apply]
    by_cases h : a = j <;> simp [h]

end Words

end WignerDilation.OperatorProofs
