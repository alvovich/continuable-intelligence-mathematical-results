import WignerDilation.OperatorProofs.BosonWave
import Mathlib.LinearAlgebra.Matrix.Kronecker

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # One exact matrix recurrence step in the finite Hermite basis -/

namespace WignerDilation.OperatorProofs

open BigOperators Matrix BosonOccupation
open scoped Kronecker

noncomputable section

variable {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]

/-- The growing-cutoff matrix implementing multiplication by the Gaussian affine pencil. -/
def bosonStep (C : Matrix I I ℂ) (B : ι → Matrix I I ℂ) (p : ℕ) :
    Matrix (I × BosonOccupation ι (p + 1)) (I × BosonOccupation ι p) ℂ :=
  C ⊗ₖ bosonInclusion + ∑ q, (B q ⊗ₖ bosonCreate q + B q ⊗ₖ bosonAnnihilate q)

/-- Evaluate all coefficients of an occupation-indexed matrix at the actual Gaussian point. -/
def bosonEval (p : ℕ) (g : ι → ℝ) : Matrix I (I × BosonOccupation ι p) ℂ :=
  Matrix.of fun i jt => if i = jt.1 then (bosonWave jt.2 g : ℂ) else 0

private theorem left_eval_mul_shift {V U : Type*} [Fintype V] [DecidableEq V]
    (w : V → ℂ) (f : U → V) (c : U → ℂ) (A : Matrix I I ℂ) (i : I) (jn : I × U) :
    let E : Matrix I (I × V) ℂ := Matrix.of fun x yt => if x = yt.1 then w yt.2 else 0
    let T : Matrix V U ℂ := Matrix.of fun y u => if y = f u then c u else 0
    (E * (A ⊗ₖ T)) i jn = w (f jn.2) * A i jn.1 * c jn.2 := by
  dsimp only
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Matrix.kroneckerMap_apply]
  rw [Finset.sum_eq_single i]
  · simp only [eq_self, if_true, mul_ite, mul_zero]
    rw [Finset.sum_eq_single (f jn.2)]
    · simp [mul_assoc]
    · intro y _ hy
      simp [hy]
    · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private theorem right_eval_apply {V : Type*} (A : Matrix I I ℂ) (w : V → ℂ)
    (i : I) (jn : I × V) :
    (A * (Matrix.of fun x yt => if x = yt.1 then w yt.2 else 0 : Matrix I (I × V) ℂ)) i jn =
      A i jn.1 * w jn.2 := by
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single jn.1]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- Polynomial evaluation intertwines the literal affine Gaussian matrix and one boson step. -/
theorem bosonEval_mul_bosonStep (C : Matrix I I ℂ) (B : ι → Matrix I I ℂ)
    (p : ℕ) (g : ι → ℝ) :
    bosonEval (I := I) (p + 1) g * bosonStep C B p =
      (C + ∑ q, (g q : ℂ) • B q) * bosonEval (I := I) p g := by
  ext i jt
  rw [show ((C + ∑ q, (g q : ℂ) • B q) * bosonEval (I := I) p g) i jt =
      (C i jt.1 + ∑ q, (g q : ℂ) * B q i jt.1) * (bosonWave jt.2 g : ℂ) by
    simpa only [bosonEval, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
      right_eval_apply (C + ∑ q, (g q : ℂ) • B q) (fun x => (bosonWave x g : ℂ)) i jt]
  simp only [bosonStep, Matrix.mul_add, Matrix.mul_sum, Matrix.add_apply, Matrix.sum_apply]
  rw [show (bosonEval (I := I) (p + 1) g * (C ⊗ₖ bosonInclusion (ι := ι) (p := p))) i jt =
      (bosonWave jt.2 g : ℂ) * C i jt.1 * 1 by
    simpa only [bosonEval, bosonInclusion, bosonWave_widen] using
      left_eval_mul_shift (fun x => (bosonWave x g : ℂ))
      BosonOccupation.widen (fun _ => (1 : ℂ)) C i jt]
  simp only [add_mul, Finset.sum_mul]
  congr 1
  · ring
  apply Finset.sum_congr rfl
  intro q _
  rw [show (bosonEval (I := I) (p + 1) g * (B q ⊗ₖ bosonCreate (p := p) q)) i jt =
      (bosonWave (jt.2.raise q) g : ℂ) * B q i jt.1 * (Real.sqrt (jt.2 q + 1) : ℂ) from
      left_eval_mul_shift (fun x => (bosonWave x g : ℂ)) (BosonOccupation.raise q)
        (fun x => (Real.sqrt (x q + 1) : ℂ)) (B q) i jt,
    show (bosonEval (I := I) (p + 1) g * (B q ⊗ₖ bosonAnnihilate (p := p) q)) i jt =
      (bosonWave (jt.2.lower q) g : ℂ) * B q i jt.1 * (Real.sqrt (jt.2 q) : ℂ) from
      left_eval_mul_shift (fun x => (bosonWave x g : ℂ)) (BosonOccupation.lower q)
        (fun x => (Real.sqrt (x q) : ℂ)) (B q) i jt]
  have h := congrArg (fun r : ℝ => (r : ℂ)) (bosonWave_mul jt.2 q g)
  push_cast at h
  linear_combination -(B q i jt.1) * h

end

end WignerDilation.OperatorProofs
