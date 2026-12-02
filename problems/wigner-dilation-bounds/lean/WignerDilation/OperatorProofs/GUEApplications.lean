import WignerDilation.OperatorProofs.GUEExactInterval
import WignerDilation.OperatorProofs.GUEFullPencil
import WignerDilation.OperatorProofs.GUELevels
import WignerDilation.OperatorProofs.GUEProseLimits

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Both dilation endpoints and matrix-range conclusions on one Gaussian event -/

namespace WignerDilation.OperatorProofs

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology CStarAlgebra MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d : ℕ} {g : (N : ℕ) → Fin d × (Fin (N + 1) × Fin (N + 1)) → Ω → ℝ}

/-- The three scalar limits in the dilation comparison hold on one event of full probability. -/
theorem ae_gue_scalar_limits (hd : 0 < d)
    (hi : ∀ N, iIndepFun (g N) μ) (hg : ∀ N q, HasLaw (g N q) (gaussianReal 0 1) μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun N => squareTraceSum (gueFamily g N ω)) atTop (𝓝 (d : ℝ)) ∧
      Tendsto (fun N => signNormMax (gueFamily g N ω)) atTop (𝓝 (2 * Real.sqrt d)) ∧
      Tendsto (fun N => Real.sqrt ‖∑ i, gueFamily g N ω i * gueFamily g N ω i‖)
        atTop (𝓝 (1 + Real.sqrt d)) := by
  have hC (N : ℕ) (i : Fin d) : HasGUECoordinates (fun p => g N (i, p)) μ :=
    ⟨(hi N).precomp (fun _ _ h => congrArg Prod.snd h), fun p => hg N (i, p)⟩
  have hp n hn C A hC hA := ae_tendsto_norm_gueAffinePencil (k := n) hn C A hC hA hi hg
  filter_upwards [ae_tendsto_squareTraceSum_gue hC,
    ae_tendsto_gue_signNormMax_of_affine hd hi hg hp,
    ae_tendsto_gue_squareSum_of_affine hd hp] with ω htrace hsign hrow
  exact ⟨htrace, hsign, hrow⟩

/-- All fixed positive matrix levels converge on a single event of full probability. -/
theorem ae_half_gue_matrixRange_hausdorff (hd : 0 < d)
    (hi : ∀ N, iIndepFun (g N) μ) (hg : ∀ N q, HasLaw (g N q) (gaussianReal 0 1) μ) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, 0 < n →
      Tendsto (fun N => Metric.hausdorffDist
        (generatedMatrixRange (fun i : Fin d => (2 : ℝ)⁻¹ • gueMatrix (fun q => g N (i, q) ω)) n)
        (generatedMatrixRange (fun i : Fin d => (2 : ℝ)⁻¹ • semicircular i) n)) atTop (𝓝 0) :=
  ae_half_gue_matrixRange_hausdorff_of_pencil_norms hd hi hg
    (fun _ hn C A hC hA => ae_tendsto_norm_gueAffinePencil hn C A hC hA hi hg)

/-- The dilation interval, exact free scale, directed separation, and the literal fixed-level
Hausdorff limits all hold for the same normalized Gaussian ensemble. -/
theorem ae_gue_joints_and_matrix_range_limits (hd : 0 < d)
    (hi : ∀ N, iIndepFun (g N) μ) (hg : ∀ N q, HasLaw (g N q) (gaussianReal 0 1) μ) :
    ∀ᵐ ω ∂μ,
      let Y (N : ℕ) (i : Fin d) := (2 : ℝ)⁻¹ • gueFamily g N ω i
      let S (i : Fin d) := (2 : ℝ)⁻¹ • semicircular i
      let c := fun N => matrixDilationConstant (Y N)
      operatorDilationConstant S = 1 ∧
      (Real.sqrt d / 4 ≤ liminf c atTop ∧ liminf c atTop ≤ limsup c atTop ∧
        limsup c atTop ≤ (1 + Real.sqrt d) / 2) ∧
      (∀ n : ℕ, 0 < n → Tendsto (fun N => Metric.hausdorffDist
          (generatedMatrixRange (Y N) n) (generatedMatrixRange S n)) atTop (𝓝 0)) ∧
      (17 ≤ d → (¬ Tendsto c atTop (𝓝 (operatorDilationConstant S))) ∧
        (Real.sqrt d / 4 - 1) / Real.sqrt d ≤
          liminf (fun N => directedSemicircularDistance (Y N)) atTop) := by
  let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  filter_upwards [ae_gue_exact_dilation_interval hd hi hg,
    ae_half_gue_matrixRange_hausdorff hd hi hg] with ω hscale hrange
  exact ⟨semicircular_half_dilation_constant, hscale.1, hrange, hscale.2⟩

end WignerDilation.OperatorProofs
