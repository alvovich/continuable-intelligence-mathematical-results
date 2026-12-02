import WignerDilation.OperatorProofs.PencilTwoWordMoment

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

/-- The normalized complex trace of an actual ordered GUE word. -/
noncomputable def normalizedGUEWord {d N m : ℕ} (g : Fin d × (Fin N × Fin N) → ℝ)
    (c : Fin (m + 1) → Fin d) : ℂ :=
  (N : ℂ)⁻¹ * Matrix.trace (List.ofFn fun j ↦ gueMatrix (fun q ↦ g (c j, q))).prod

end WignerDilation.OperatorProofs
