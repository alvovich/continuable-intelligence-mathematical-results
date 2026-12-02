import WignerDilation.OperatorProofs.DirectedSpectralTransfer
import WignerDilation.OperatorProofs.EndpointReduction
import WignerDilation.OperatorProofs.GUERowUpperTransfer

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # The exact stochastic interval from its two upper spectral estimates -/

namespace WignerDilation.OperatorProofs

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d : ℕ} {g : (N : ℕ) → Fin d × (Fin (N + 1) × Fin (N + 1)) → Ω → ℝ}

theorem ae_gue_dilation_consequences_of_upper_edges (hd : 0 < d)
    (hi : ∀ N, iIndepFun (g N) μ) (hg : ∀ N p, HasLaw (g N p) (gaussianReal 0 1) μ)
    (hM : ∀ᵐ ω ∂μ, ∀ b > 2 * Real.sqrt d,
      ∀ᶠ N in atTop, signNormMax (gueFamily g N ω) < b)
    (hU : ∀ᵐ ω ∂μ, ∀ u > 1 + Real.sqrt d, ∀ᶠ N in atTop,
      Real.sqrt ‖gueSquareSum (fun i p => g N (i, p) ω)‖ < u) :
    ∀ᵐ ω ∂μ,
      let Y (N : ℕ) (i : Fin d) := (2 : ℝ)⁻¹ • gueFamily g N ω i
      let c := fun N => matrixDilationConstant (Y N)
      (Real.sqrt d / 4 ≤ liminf c atTop ∧ liminf c atTop ≤ limsup c atTop ∧
        limsup c atTop ≤ (1 + Real.sqrt d) / 2) ∧
      (17 ≤ d →
        (¬ Tendsto c atTop
          (𝓝 (operatorDilationConstant (fun i : Fin d => (2 : ℝ)⁻¹ • semicircular i)))) ∧
        (Real.sqrt d / 4 - 1) / Real.sqrt d ≤
          liminf (fun N => directedSemicircularDistance (Y N)) atTop) := by
  have hc (N : ℕ) (i : Fin d) : HasGUECoordinates (fun p => g N (i, p)) μ :=
    ⟨(hi N).precomp (fun _ _ h => congrArg Prod.snd h), fun p => hg N (i, p)⟩
  filter_upwards [ae_tendsto_squareTraceSum_gue hc, hM, hU] with ω ha hm hu
  have hh (N : ℕ) (i : Fin d) : (gueFamily g N ω i).IsHermitian := gueMatrix_isHermitian _
  have endpoints := matrix_dilation_constant_limit_bounds_of_upper_estimates hd
    (fun N => gueFamily g N ω) hh ha hm (fun u hu' => by
      have h := hu (2 * u) (by linarith)
      exact h.mono fun N hN => (div_lt_iff₀ (by norm_num : 0 < (2 : ℝ))).mpr (by
        simpa only [gueFamily, gueSquareSum, mul_comm u] using hN))
  refine ⟨endpoints, fun hd17 => ⟨?_, directed_gap_of_dilation_lower hd _ hh hm endpoints.1⟩⟩
  intro ht
  have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [semicircular_half_dilation_constant] at ht
  have h := endpoints.1
  rw [ht.liminf_eq] at h
  exact (lowerEndpoint_gt_one hd17).not_ge h

end WignerDilation.OperatorProofs
