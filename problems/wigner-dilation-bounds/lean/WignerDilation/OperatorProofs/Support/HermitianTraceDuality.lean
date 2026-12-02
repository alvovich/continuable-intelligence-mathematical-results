import WignerDilation.Support.MatrixTracePairing
import WignerDilation.Support.PositiveMoments
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Matrix.Order

open WignerDilation.Support

/-! # The Hermitian matrix space and its exact trace dual -/

namespace WignerDilation.OperatorProofs.Support.HermitianTraceDuality

open Matrix MatrixTracePairing
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

variable (Q : Type*) [Fintype Q] [DecidableEq Q]

/-- The usual real subspace of Hermitian complex matrices. -/
abbrev Herm := selfAdjoint.submodule ℝ (Matrix Q Q ℂ)

variable {Q}

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem hermitian (A : Herm Q) : (A : Matrix Q Q ℂ).IsHermitian := A.property

/-- The ordinary trace pairing identifies a Hermitian matrix with a real functional. -/
def dualMap : Herm Q →ₗ[ℝ] Module.Dual ℝ (Herm Q) where
  toFun A := (pair (A : Matrix Q Q ℂ)).comp (Herm Q).subtype
  map_add' A B := by
    ext C
    simp [pair_apply, Matrix.add_mul]
  map_smul' r A := by
    ext C
    simp [pair_apply]

@[simp] theorem dualMap_apply (A B : Herm Q) :
    dualMap A B = tr ((A : Matrix Q Q ℂ) * (B : Matrix Q Q ℂ)) := rfl

/-- Nondegeneracy follows from the positive Gram square, including the zero space. -/
theorem dualMap_injective : Function.Injective (dualMap (Q := Q)) := by
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro A hA
  have h := congrArg (fun f : Module.Dual ℝ (Herm Q) => f A) hA
  have hzero : ((A : Matrix Q Q ℂ).conjTranspose * (A : Matrix Q Q ℂ)).trace.re = 0 := by
    rw [(hermitian A).eq]
    simpa only [dualMap_apply, LinearMap.zero_apply, tr_apply] using h
  have hgram := (PositiveMoments.zero_real_trace_iff _
    (Matrix.posSemidef_conjTranspose_mul_self _)).mp hzero
  apply Subtype.ext
  exact Matrix.conjTranspose_mul_self_eq_zero.mp hgram

/-- Every real functional on Hermitian matrices has a unique Hermitian trace representative. -/
theorem dualMap_bijective : Function.Bijective (dualMap (Q := Q)) := by
  refine ⟨dualMap_injective, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp dualMap_injective

omit [DecidableEq Q] in
/-- Trace of a product of Hermitian matrices is real, even when they do not commute. -/
theorem product_trace_real (A B : Matrix Q Q ℂ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) : (A * B).trace.im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (A * B).trace = _
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA, hB, Matrix.trace_mul_comm]

/-- The positive cone in the Hermitian matrix space is self-dual for trace pairing. -/
theorem positive_iff_pair_nonnegative (A : Herm Q) :
    (A : Matrix Q Q ℂ).PosSemidef ↔
      ∀ B : Herm Q, (B : Matrix Q Q ℂ).PosSemidef → 0 ≤ dualMap A B := by
  constructor
  · intro hA B hB
    exact trace_product_nonnegative _ _ hA hB
  · intro h
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨hermitian A, fun x => ?_⟩
    have hp := Matrix.posSemidef_vecMulVec_self_star x
    let B : Herm Q := ⟨Matrix.vecMulVec x (star x), hp.isHermitian⟩
    have hn := h B hp
    have ht : ((A : Matrix Q Q ℂ) * (B : Matrix Q Q ℂ)).trace =
        star x ⬝ᵥ ((A : Matrix Q Q ℂ) *ᵥ x) := by
      simp [B, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
    apply RCLike.nonneg_iff.mpr
    constructor
    · change 0 ≤ (star x ⬝ᵥ ((A : Matrix Q Q ℂ) *ᵥ x)).re
      simpa only [dualMap_apply, tr_apply, ht] using hn
    · change (star x ⬝ᵥ ((A : Matrix Q Q ℂ) *ᵥ x)).im = 0
      simpa only [ht] using product_trace_real _ _ (hermitian A) (hermitian B)

end

end WignerDilation.OperatorProofs.Support.HermitianTraceDuality
