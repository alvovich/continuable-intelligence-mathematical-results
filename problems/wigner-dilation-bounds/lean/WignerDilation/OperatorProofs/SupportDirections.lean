import WignerDilation.OperatorProofs.MatrixAmplification
import Mathlib.Analysis.Normed.Module.FiniteDimension

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Exact trace representatives of all support directions -/

open Finset
open scoped Matrix.Norms.L2Operator

namespace WignerDilation.OperatorProofs

open HermitianTraceDuality FiniteMatrixDuality

variable {ι Q : Type*} [Fintype ι] [Fintype Q] [DecidableEq Q]

/-- Evaluate a Hermitian tuple by its coordinatewise ordinary trace pairing. -/
noncomputable def traceDirection :
    (ι → Herm Q) →ₗ[ℝ] ((ι → Herm Q) →L[ℝ] ℝ) where
  toFun T :=
    let f : (ι → Herm Q) →ₗ[ℝ] ℝ := ∑ i, (dualMap (T i)).comp (LinearMap.proj i)
    ⟨f, f.continuous_of_finiteDimensional⟩
  map_add' T U := by
    ext X
    change (∑ i, (dualMap ((T + U) i)).comp (LinearMap.proj i)) X = _
    simp [LinearMap.sum_apply, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' r T := by
    ext X
    change (∑ i, (dualMap ((r • T) i)).comp (LinearMap.proj i)) X = _
    simp only [LinearMap.sum_apply, Pi.smul_apply, map_smul, LinearMap.smul_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.proj_apply,
      RingHom.id_apply, smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum]
    congr 1
    change _ = (∑ i, (dualMap (T i)).comp (LinearMap.proj i)) X
    simp [LinearMap.sum_apply]

@[simp] theorem traceDirection_apply (T X : ι → Herm Q) :
    traceDirection T X = ∑ i, dualMap (T i) (X i) := by
  simp [traceDirection, LinearMap.sum_apply]

private theorem traceDirection_injective :
    Function.Injective (traceDirection (ι := ι) (Q := Q)) := by
  classical
  intro T U eq
  funext i
  apply dualMap_injective
  ext B
  have h := congrArg (fun f : (ι → Herm Q) →L[ℝ] ℝ => f (Pi.single i B)) eq
  have at_i (R : ι → Herm Q) :
      traceDirection R (Pi.single i B) = dualMap (R i) B := by
    rw [traceDirection_apply, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ ne
      rw [Pi.single_eq_of_ne ne, map_zero]
    · simp
  simpa only [at_i] using h

/-- Every real continuous direction has a unique Hermitian representative. -/
noncomputable def traceDirectionEquiv :
    (ι → Herm Q) ≃ₗ[ℝ] ((ι → Herm Q) →L[ℝ] ℝ) :=
  LinearEquiv.ofBijective traceDirection ⟨traceDirection_injective, fun f => by
    obtain ⟨T, hT⟩ := represent_functional f.toLinearMap
    exact ⟨T, ContinuousLinearMap.ext fun X => (traceDirection_apply T X).trans (hT X).symm⟩⟩

theorem traceDirectionEquiv_apply (T X : ι → Herm Q) :
    traceDirectionEquiv T X = ∑ i, dualMap (T i) (X i) :=
  traceDirection_apply T X

end WignerDilation.OperatorProofs
