import WignerDilation.OperatorProofs.GUEUpperPencil
import WignerDilation.OperatorProofs.FockPencilMomentEdge
import WignerDilation.OperatorProofs.PencilMomentLower

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Matching the actual Gaussian pencil lower edge to its verified upper edge -/

namespace WignerDilation.OperatorProofs

open BigOperators Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d k : ℕ}
variable {g : (N : ℕ) → Fin d × (Fin (N + 1) × Fin (N + 1)) → Ω → ℝ}

private theorem fockAffinePencil_entry_mem (C : Matrix (Fin k) (Fin k) ℂ)
    (A : Fin d → Matrix (Fin k) (Fin k) ℂ) (a b : Fin k) :
    fockAffinePencil C A a b ∈ generatedCStar (semicircular (ι := Fin d)) := by
  rw [fockAffinePencil_apply]
  apply add_mem
  · exact Submodule.smul_mem (generatedCStar (semicircular (ι := Fin d))).toSubmodule _
      (generatedCStar (semicircular (ι := Fin d))).one_mem
  · apply sum_mem
    intro i _
    exact Submodule.smul_mem (generatedCStar (semicircular (ι := Fin d))).toSubmodule _
      (generatedCoordinate semicircular i).property

/-- Convergence of the actual normalized even trace moments completes the norm limit,
with the upper edge already proved from the original Gaussian laws. -/
theorem ae_tendsto_norm_gueAffinePencil_of_even_moment_tendsto (hk : 0 < k)
    (C : Matrix (Fin k) (Fin k) ℂ) (A : Fin d → Matrix (Fin k) (Fin k) ℂ)
    (hC : C.IsHermitian) (hA : ∀ i, (A i).IsHermitian)
    (hi : ∀ N, iIndepFun (g N) μ) (hg : ∀ N q, HasLaw (g N q) (gaussianReal 0 1) μ)
    (hm : ∀ᵐ ω ∂μ, ∀ p : ℕ, Tendsto (fun N =>
        normalizedTrace (gueAffinePencil C A (fun q => g N q ω) ^ (2 * p))) atTop
      (𝓝 (fockMatrixVacuumFunctional (fockAffinePencil C A ^ (2 * p))))) :
    ∀ᵐ ω ∂μ, Tendsto (fun N => ‖gueAffinePencil C A (fun q => g N q ω)‖) atTop
      (𝓝 ‖fockAffinePencil C A‖) := by
  filter_upwards [hm, ae_eventually_gue_pencil_norm_lt hk C A hC hA hi hg] with ω moments upper
  apply tendsto_order.2
  refine ⟨fun r hr => ?_, upper⟩
  by_cases h : r < 0
  · exact Eventually.of_forall fun _ => h.trans_le (norm_nonneg _)
  obtain ⟨p, hp⟩ := exists_even_fock_vacuum_moment_gt hk (fockAffinePencil_entry_mem C A)
    (fockAffinePencil_selfAdjoint hC hA) (le_of_not_gt h) hr
  exact eventually_lt_operatorNorm_of_normalizedTrace_tendsto
    (fun N => gueAffinePencil C A (fun q => g N q ω)) (2 * p) hp (moments p)

end WignerDilation.OperatorProofs
