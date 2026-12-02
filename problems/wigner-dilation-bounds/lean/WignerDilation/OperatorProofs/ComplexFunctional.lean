import WignerDilation.OperatorProofs.PositiveFunctionalExtension
import Mathlib.Analysis.Complex.Conformal

/-! # Complex-linear form of a positive self-adjoint functional -/

namespace WignerDilation.OperatorProofs

variable {A : Type*} [CStarAlgebra A]

private noncomputable def realPartMap : A →ₗ[ℝ] RealSelfAdjoint A :=
  selfAdjointPart ℝ

private noncomputable def multiplyI : A →ₗ[ℝ] A :=
  ((LinearMap.lsmul ℂ A) Complex.I).restrictScalars ℝ

private noncomputable def complexPartRealLinear
    (f : RealSelfAdjoint A →ₗ[ℝ] ℝ) : A →ₗ[ℝ] ℂ :=
  let re := Complex.ofRealCLM.toLinearMap.comp (f.comp realPartMap)
  re - Complex.I • re.comp multiplyI

private theorem complexPartRealLinear_I (f : RealSelfAdjoint A →ₗ[ℝ] ℝ) (a : A) :
    complexPartRealLinear f (Complex.I • a) = Complex.I • complexPartRealLinear f a := by
  let re := f.comp (realPartMap (A := A))
  have h : Complex.I • Complex.I • a = -a := by rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  change (re (Complex.I • a) : ℂ) - Complex.I * (re (Complex.I • Complex.I • a) : ℂ) =
    Complex.I * ((re a : ℂ) - Complex.I * (re (Complex.I • a) : ℂ))
  rw [h, map_neg, Complex.ofReal_neg, mul_sub, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  ring

/-- The unique complex-linear continuation agreeing on self-adjoint elements. -/
noncomputable def complexifySelfAdjoint (f : RealSelfAdjoint A →ₗ[ℝ] ℝ) : A →ₗ[ℂ] ℂ where
  toFun := complexPartRealLinear f
  map_add' := (complexPartRealLinear f).map_add
  map_smul' c a := by
    let m := ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight a).restrictScalars ℝ
    let l := (complexPartRealLinear f).comp m
    have h : l Complex.I = Complex.I • l 1 := by
      change complexPartRealLinear f (Complex.I • a) =
        Complex.I • complexPartRealLinear f ((1 : ℂ) • a)
      rw [one_smul, complexPartRealLinear_I]
    simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.smulRight_apply,
      LinearMap.id_apply, one_smul, smul_eq_mul, mul_one, RingHom.id_apply, l, m] using
      real_linearMap_map_smul_complex h c 1

private theorem realPart_selfAdjoint {a : A} (h : IsSelfAdjoint a) :
    realPartMap a = (⟨a, h⟩ : RealSelfAdjoint A) := by
  apply Subtype.ext
  change (⅟ (2 : ℝ)) • (a + star a) = a
  rw [h.star_eq, ← two_smul ℝ a, smul_smul, invOf_mul_self, one_smul]

private theorem realPart_I_selfAdjoint {a : A} (h : IsSelfAdjoint a) :
    realPartMap (Complex.I • a) = (0 : RealSelfAdjoint A) := by
  apply Subtype.ext
  change (⅟ (2 : ℝ)) • (Complex.I • a + star (Complex.I • a)) = 0
  rw [star_smul, h.star_eq]
  simp

/-- The continuation takes its original real value on the self-adjoint part. -/
theorem complexifySelfAdjoint_apply (f : RealSelfAdjoint A →ₗ[ℝ] ℝ) (a : RealSelfAdjoint A) :
    complexifySelfAdjoint f (a : A) = (f a : ℂ) := by
  change (f (realPartMap a) : ℂ) - Complex.I * (f (realPartMap (Complex.I • (a : A))) : ℂ) = _
  rw [realPart_selfAdjoint a.property, realPart_I_selfAdjoint a.property, map_zero]
  simp

private theorem realPart_star (a : A) : realPartMap (star a) = realPartMap a := by
  apply Subtype.ext
  change (⅟ (2 : ℝ)) • (star a + star (star a)) = (⅟ (2 : ℝ)) • (a + star a)
  rw [star_star, add_comm (star a) a]

theorem complexifySelfAdjoint_star (f : RealSelfAdjoint A →ₗ[ℝ] ℝ) (a : A) :
    complexifySelfAdjoint f (star a) = star (complexifySelfAdjoint f a) := by
  let re := f.comp (realPartMap (A := A))
  have hr (x : A) : re (star x) = re x := congrArg f (realPart_star x)
  have hi : Complex.I • star a = -(star (Complex.I • a)) := by
    rw [star_smul]
    simp
  change (re (star a) : ℂ) - Complex.I * (re (Complex.I • star a) : ℂ) =
    star ((re a : ℂ) - Complex.I * (re (Complex.I • a) : ℂ))
  rw [hr a, hi, map_neg, hr, Complex.ofReal_neg, star_sub, star_mul]
  simp
  ring

open scoped ComplexOrder in
theorem complexifySelfAdjoint_positive [PartialOrder A] [StarOrderedRing A]
    (f : RealSelfAdjoint A →ₗ[ℝ] ℝ)
    (hf : ∀ x : RealSelfAdjoint A, 0 ≤ (x : A) → 0 ≤ f x)
    {a : A} (ha : 0 ≤ a) : 0 ≤ complexifySelfAdjoint f a := by
  let x : RealSelfAdjoint A := ⟨a, IsSelfAdjoint.of_nonneg ha⟩
  rw [show a = x.val from rfl, complexifySelfAdjoint_apply]
  exact Complex.nonneg_iff.mpr ⟨hf x ha, by simp⟩

end WignerDilation.OperatorProofs
