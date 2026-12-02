import WignerDilation.OperatorProofs.PencilWordTrace
import WignerDilation.OperatorProofs.PencilOptionalWord

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix
open scoped BigOperators

variable {d k N : ℕ}

/-- The normalized real trace of a finite affine pencil has the same decomposition
as the free vacuum trace after the identity positions have been deleted. -/
theorem normalizedTrace_gueAffinePencil_pow
    (C : Option (Fin d) → Matrix (Fin k) (Fin k) ℂ)
    (g : Fin d × (Fin N × Fin N) → ℝ) (p : ℕ) :
    normalizedTrace (gueAffinePencil (C none) (fun i ↦ C (some i)) g ^ p) =
      ∑ c : Fin p → Option (Fin d),
        (Matrix.trace (List.ofFn fun j ↦ C (c j)).prod *
          ((N : ℂ)⁻¹ * Matrix.trace (((List.ofFn c).filterMap id).map
            (fun i ↦ gueMatrix (fun q ↦ g (i,q)))).prod)).re / (k : ℝ) := by
  change (Matrix.trace (gueAffinePencil (C none) (fun i ↦ C (some i)) g ^ p)).re /
    (Fintype.card (Fin k × Fin N) : ℝ) = _
  rw [trace_gueAffinePencil_pow, Complex.re_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c _
  let f : Fin d → Matrix (Fin N) (Fin N) ℂ := fun i ↦ gueMatrix (fun q ↦ g (i,q))
  let T := Matrix.trace (List.ofFn fun j ↦ C (c j)).prod
  let R := Matrix.trace (List.ofFn fun j ↦ (c j).elim 1 f).prod
  have hC (j : Option (Fin d)) : j.elim (C none) (fun i ↦ C (some i)) = C j := by
    cases j <;> rfl
  simp_rw [hC]
  change (T * R).re / (Fintype.card (Fin k × Fin N) : ℝ) = _
  rw [← normalizedGUEWord_filter_optional g c]
  change (T * R).re / (Fintype.card (Fin k × Fin N) : ℝ) =
    (T * ((N : ℂ)⁻¹ * R)).re / (k : ℝ)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  have hMul : T * ((N : ℂ)⁻¹ * R) = (N : ℂ)⁻¹ * (T * R) := by ring
  rw [hMul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  ring

end WignerDilation.OperatorProofs
