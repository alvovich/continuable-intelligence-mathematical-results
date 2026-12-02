import WignerDilation.OperatorProofs.GUEUpperEdge
import WignerDilation.OperatorProofs.GUEDilationConsequences
import WignerDilation.OperatorProofs.GUEScalarUpperEdge

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # The full interval and directed separation for the original Gaussian ensemble -/

namespace WignerDilation.OperatorProofs

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d : ℕ} {g : (N : ℕ) → Fin d × (Fin (N + 1) × Fin (N + 1)) → Ω → ℝ}

/-- Both endpoints, the semicircular nonconvergence, and the directed all-level gap
for exactly the variance-normalized Gaussian tuple specified by the coordinate laws. -/
theorem ae_gue_exact_dilation_interval (hd : 0 < d)
    (hi : ∀ N, iIndepFun (g N) μ) (hg : ∀ N p, HasLaw (g N p) (gaussianReal 0 1) μ) :
    ∀ᵐ ω ∂μ,
      let Y (N : ℕ) (i : Fin d) := (2 : ℝ)⁻¹ • gueFamily g N ω i
      let c := fun N => matrixDilationConstant (Y N)
      (Real.sqrt d / 4 ≤ liminf c atTop ∧ liminf c atTop ≤ limsup c atTop ∧
        limsup c atTop ≤ (1 + Real.sqrt d) / 2) ∧
      (17 ≤ d →
        (¬ Tendsto c atTop
          (𝓝 (operatorDilationConstant (fun i : Fin d => (2 : ℝ)⁻¹ • semicircular i)))) ∧
        (Real.sqrt d / 4 - 1) / Real.sqrt d ≤
          liminf (fun N => directedSemicircularDistance (Y N)) atTop) :=
  ae_gue_dilation_consequences_of_upper_edges hd hi hg
    (ae_signNormMax_upper_of_scalar_summable hd hi hg
      (fun _ hr => summable_gueNormUpperTail_of_two_lt hr))
    (ae_eventually_gue_row_upper_edge hd (fun N i q => g N (i, q)) hi
      (fun N i q => hg N (i, q)))

end WignerDilation.OperatorProofs
