import WignerDilation.OperatorProofs.FirstColumnBlock
import WignerDilation.OperatorProofs.GUEBoundary

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

noncomputable section

variable {n : ℕ}

/-- The actual past-dependent unitary chosen by the first strict column. -/
def gueSweepUnitary (b : GUEBoundary (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  complexColumnRotation 0 (gueBoundaryColumn b)

/-- New trailing GUE coordinates after eliminating the first column. -/
def gueSweepTail (b : GUEBoundary (n + 1) → ℝ) (g : Fin (n + 1) × Fin (n + 1) → ℝ) :
    Fin (n + 1) × Fin (n + 1) → ℝ :=
  gueCoordinatesOf (gueSweepUnitary b * gueMatrix g * (gueSweepUnitary b)ᴴ)

/-- One actual Householder sweep retains the exact product Gaussian law of the
observed boundary and transformed trailing coordinates. -/
theorem measurePreserving_gueSingleSweep (n : ℕ) :
    MeasurePreserving (fun g : Fin (n + 2) × Fin (n + 2) → ℝ ↦
      let b : GUEBoundary (n + 1) → ℝ := fun p ↦ g p.val
      (b, gueSweepTail b (gueTailCoordinates g)))
      (standardGaussianCoordinates (Fin (n + 2) × Fin (n + 2)))
      ((standardGaussianCoordinates (GUEBoundary (n + 1))).prod
        (standardGaussianCoordinates (Fin (n + 1) × Fin (n + 1)))) := by
  let : IsProbabilityMeasure (standardGaussianCoordinates (GUEBoundary (n + 1))) := by
    unfold standardGaussianCoordinates
    infer_instance
  have hU (b : GUEBoundary (n + 1) → ℝ) :=
    complexColumnRotation_unitary 0 (gueBoundaryColumn b)
  have hm (i j : Fin (n + 1)) : Measurable (fun b ↦ gueSweepUnitary b i j) :=
    (measurable_complexColumnRotation_entry 0 i j).comp (measurable_gueBoundaryColumn (n + 1))
  exact (measurePreserving_independent_gueConjugation (Nat.succ_pos n)
    (standardGaussianCoordinates (GUEBoundary (n + 1))) gueSweepUnitary hm
    (fun b ↦ (hU b).1) (fun b ↦ (hU b).2)).comp
    (measurePreserving_gueBoundary_tail (n + 1))

/-- The actual matrix after one sweep is still unitarily conjugate to the input,
has one surviving first-column entry, and its rescaled trailing block is given
by the exact transformed coordinates. -/
theorem gueSingleSweep_matrix (g : Fin (n + 2) × Fin (n + 2) → ℝ) :
    let b : GUEBoundary (n + 1) → ℝ := fun p ↦ g p.val
    let Q := gueSweepUnitary b
    let U := extendColumnRotation Q
    let v := -Pi.single 0 (complexColumnAnchor 0 (gueBoundaryColumn b))
    U * (gueMatrix g).submatrix (firstIndexEquiv (n + 1)) (firstIndexEquiv (n + 1)) * Uᴴ =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ gueMatrix g 0 0)
        (unitColumn v)ᴴ (unitColumn v)
        (Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 1 + 1)) •
          gueMatrix (gueSweepTail b (gueTailCoordinates g))) := by
  dsimp only
  let b : GUEBoundary (n + 1) → ℝ := fun p ↦ g p.val
  let Q := gueSweepUnitary b
  have hcol : (fun i ↦ gueMatrix g i.succ 0) = gueBoundaryColumn b :=
    funext fun i ↦ (gueBoundaryColumn_eq g i).symm
  have hTail : (Q * gueMatrix (gueTailCoordinates g) * Qᴴ).IsHermitian := by
    change (Q * gueMatrix (gueTailCoordinates g) * Qᴴ)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (gueMatrix_isHermitian (gueTailCoordinates g)).eq, mul_assoc]
  rw [extendColumnRotation_conjugates (gueMatrix_isHermitian g), hcol,
    show Q *ᵥ gueBoundaryColumn b = -Pi.single 0
      (complexColumnAnchor 0 (gueBoundaryColumn b)) from complexColumnRotation_mulVec _ _,
    gueMatrix_submatrix_succ (Nat.succ_pos n), Matrix.mul_smul, Matrix.smul_mul,
    show gueMatrix (gueSweepTail b (gueTailCoordinates g)) =
      Q * gueMatrix (gueTailCoordinates g) * Qᴴ from
      gueMatrix_coordinatesOf (Nat.succ_pos n) hTail]
  simp only [Nat.cast_succ, Q, b]

end

end WignerDilation.OperatorProofs
