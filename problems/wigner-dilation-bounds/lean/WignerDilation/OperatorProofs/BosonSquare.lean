import WignerDilation.OperatorProofs.BosonStep

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # The containing square Hermite compression -/

namespace WignerDilation.OperatorProofs

open BigOperators Matrix BosonOccupation
open scoped Kronecker

noncomputable section

variable {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]

/-- A containing square Hermite compression for the stated cutoff. -/
def bosonSquare (C : Matrix I I ℂ) (B : ι → Matrix I I ℂ) (p : ℕ) :
    Matrix (I × BosonOccupation ι p) (I × BosonOccupation ι p) ℂ :=
  C ⊗ₖ 1 + ∑ q, B q ⊗ₖ ((bosonInclusion (ι := ι) (p := p))ᴴ * bosonCreate q +
      (bosonCreate q)ᴴ * bosonInclusion)

end

end WignerDilation.OperatorProofs
