import WignerDilation.OperatorProofs.Support.BinaryFourierWeights
import WignerDilation.OperatorProofs.Support.FourierFrameConstruction
import WignerDilation.OperatorProofs.Support.TorusEnergy

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Actual smooth torus frames and their external-coordinate invariant energy space -/

namespace WignerDilation.OperatorProofs.Support.BinaryAttainment

open scoped BigOperators ComplexOrder ContDiff
open Matrix TorusFourier TorusMoments BinaryFourierWeights

noncomputable section

variable {m : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The original smooth periodic frame and connection equations on the m-torus. -/
def SmoothFrame {N : Type*} [Fintype N] (P : Fin m → Matrix Q Q ℂ)
    (X : Curve (Fin m) N Q) (G : Fin m → Curve (Fin m) N Q) : Prop :=
  (∀ r i, ContDiff ℝ ∞ (fun t : Fin m → ℝ => X r i (fun a => (t a : UnitAddCircle)))) ∧
    (∀ a, IsDerivative X (G a) a) ∧
    (∀ x, (value X x).conjTranspose * value X x = 1) ∧
    ∀ a x, (value X x).conjTranspose * value (G a) x = (2 * Real.pi * Complex.I : ℂ) • P a

/-- The separate-direction lower bound. -/
def baseline (P : Fin m → Matrix Q Q ℂ) : ℝ :=
  (4 * Real.pi ^ 2) * ∑ a, (P a - P a * P a).trace.re

/-- Energies range over every finite external dimension and actual smooth frames. -/
def energyValues (P : Fin m → Matrix Q Q ℂ) : Set ℝ :=
  {e | ∃ d : ℕ, ∃ X : Curve (Fin m) (Fin d) Q, ∃ G : Fin m → Curve (Fin m) (Fin d) Q,
    SmoothFrame P X G ∧ TorusEnergy.totalEnergy X G = e}

omit [Fintype Q] [DecidableEq Q] in
/-- Reindexing external coordinates preserves every pointwise Gram product. -/
theorem row_reindex_gram {N L : Type*} [Fintype N] [Fintype L] (e : L ≃ N)
    (X Y : Curve (Fin m) N Q) (x : UnitAddTorus (Fin m)) :
    (value (fun r i => X (e r) i) x).conjTranspose * value (fun r i => Y (e r) i) x =
      (value X x).conjTranspose * value Y x := by
  change ((value X x).submatrix e id).conjTranspose * (value Y x).submatrix e id = _
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

end

end WignerDilation.OperatorProofs.Support.BinaryAttainment
