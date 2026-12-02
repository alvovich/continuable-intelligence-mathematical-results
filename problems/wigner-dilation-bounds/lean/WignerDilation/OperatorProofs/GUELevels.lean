import WignerDilation.OperatorProofs.RationalPencilLimits
import WignerDilation.OperatorProofs.PencilIdentifications
import WignerDilation.OperatorProofs.FockSchur
import WignerDilation.OperatorProofs.GUEScalarUpperEdge
import WignerDilation.OperatorProofs.DirectedLimit

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # The literal link from GUE pencil norms to the half-scale Hausdorff limits -/

namespace WignerDilation.OperatorProofs

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology CStarAlgebra ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d : ℕ} {g : (N : ℕ) → Fin d × (Fin (N + 1) × Fin (N + 1)) → Ω → ℝ}

private def halfPencilCoefficients {n : ℕ} (C : Option (Fin d) → Matrix (Fin n) (Fin n) ℂ) :
    Option (Fin d) → Matrix (Fin n) (Fin n) ℂ
  | none => C none
  | some i => (2 : ℝ)⁻¹ • C (some i)

private theorem half_affineMatrixPencil {n : ℕ} {A : Type*} [CStarAlgebra A]
    (Y : Fin d → A) (C : Option (Fin d) → Matrix (Fin n) (Fin n) ℂ) :
    affineMatrixPencil (fun i => (2 : ℝ)⁻¹ • Y i) C =
      affineMatrixPencil Y (halfPencilCoefficients C) := by
  apply CStarMatrix.ext
  intro i j
  rw [affineMatrixPencil_apply, affineMatrixPencil_apply]
  refine congrArg (fun x : A => C none i j • (1 : A) + x) ?_
  apply Finset.sum_congr rfl
  intro q _
  change C (some q) i j • ((2 : ℝ)⁻¹ • Y q) = ((2 : ℝ)⁻¹ • C (some q) i j) • Y q
  rw [smul_comm, smul_assoc]

private theorem halfScalar_selfAdjoint {A : Type*} [CStarAlgebra A] {X : A}
    (h : IsSelfAdjoint X) : IsSelfAdjoint ((2 : ℝ)⁻¹ • X) := by
  let t : ℂ := ((2 : ℝ)⁻¹ : ℝ)
  have ht : star t = t := Complex.conj_ofReal _
  change star (t • X) = t • X
  rw [star_smul, ht, h.star_eq]

/-- Actual Gaussian pencil norm limits imply convergence at every fixed positive level
on one event of full probability, for the stated half-scaled ensembles. -/
theorem ae_half_gue_matrixRange_hausdorff_of_pencil_norms (hd : 0 < d)
    (hi : ∀ N, iIndepFun (g N) μ) (hg : ∀ N q, HasLaw (g N q) (gaussianReal 0 1) μ)
    (pencil : ∀ n : ℕ, 0 < n → ∀ C : Matrix (Fin n) (Fin n) ℂ,
      ∀ A : Fin d → Matrix (Fin n) (Fin n) ℂ, C.IsHermitian → (∀ i, (A i).IsHermitian) →
      ∀ᵐ ω ∂μ, Tendsto (fun N => ‖gueAffinePencil C A (fun q => g N q ω)‖) atTop
        (𝓝 ‖fockAffinePencil C A‖)) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, 0 < n →
      Tendsto (fun N => Metric.hausdorffDist
        (generatedMatrixRange (fun i : Fin d => (2 : ℝ)⁻¹ • gueMatrix (fun q => g N (i, q) ω)) n)
        (generatedMatrixRange (fun i : Fin d => (2 : ℝ)⁻¹ • semicircular i) n)) atTop (𝓝 0) := by
  let Y (N : ℕ) (ω : Ω) (i : Fin d) := (2 : ℝ)⁻¹ • gueMatrix (fun q => g N (i, q) ω)
  let Z (i : Fin d) := (2 : ℝ)⁻¹ • semicircular i
  let : Nontrivial (FockOperator (Fin d)) := ⟨⟨0, 1, by
    intro hz
    have h := congrArg (fun L : FockOperator (Fin d) => L vacuumVector) hz
    have hv : (0 : WordFock (Fin d)) = vacuumVector := h
    have hn := congrArg norm hv
    simp [norm_vacuumVector] at hn⟩⟩
  have hY : ∀ᵐ ω ∂μ, ∀ N i, IsSelfAdjoint (Y N ω i) :=
    Eventually.of_forall fun ω N i => halfScalar_selfAdjoint (gueMatrix_isHermitian _).isSelfAdjoint
  have hZ : ∀ i, IsSelfAdjoint (Z i) := fun i => halfScalar_selfAdjoint
    (by simp [semicircular, IsSelfAdjoint, add_comm])
  have hBound : ∀ᵐ ω ∂μ, ∃ R : ℝ, ∀ᶠ N in atTop, ‖Y N ω‖ ≤ R := by
    filter_upwards [ae_eventually_signNormMax_gue_lt hd hi hg (by norm_num : (2 : ℝ) < 3)] with ω hω
    refine ⟨Real.sqrt d * 3, hω.mono fun N hN => ?_⟩
    exact (half_tuple_norm_le_signNormMax
      (fun i : Fin d => gueMatrix (fun q => g N (i, q) ω))).trans hN.le
  have count (n : ℕ) (hn : 0 < n) (q : RationalPencilData d n) :
      ∀ᵐ ω ∂μ, Tendsto (fun N => ‖affineMatrixPencil (Y N ω) (rationalHermitianPencil q).val‖) atTop
        (𝓝 ‖affineMatrixPencil Z (rationalHermitianPencil q).val‖) := by
    let C := (rationalHermitianPencil q).val
    let C' := halfPencilCoefficients C
    have hs (i : Option (Fin d)) : IsSelfAdjoint (C i) := by
      have h := congrFun (rationalHermitianPencil q).property.star_eq i
      exact h
    have hs' (i : Fin d) : (C' (some i)).IsHermitian :=
      (halfScalar_selfAdjoint (hs (some i))).isHermitian
    filter_upwards [pencil n hn (C none) (fun i => C' (some i)) (hs none).isHermitian hs'] with ω hω
    have he (N : ℕ) : ‖affineMatrixPencil (Y N ω) C‖ =
        ‖gueAffinePencil (C none) (fun i => C' (some i)) (fun q => g N q ω)‖ := by
      rw [show Y N ω = fun i => (2 : ℝ)⁻¹ • gueMatrix (fun q => g N (i, q) ω) from rfl,
        half_affineMatrixPencil]
      exact norm_affineMatrixPencil_gue_eq C' (fun q => g N q ω)
    have hf : affineMatrixPencil Z C = fockAffinePencil (C none) (fun i => C' (some i)) := by
      rw [show affineMatrixPencil Z C = affineMatrixPencil semicircular C' from
        half_affineMatrixPencil (semicircular (ι := Fin d)) C, fockAffinePencil]
      congr 1
    simpa only [← he, ← hf, C] using hω
  exact ae_generatedMatrixRange_hausdorff_of_rational_affine_norms μ hY hZ hBound count

end

end WignerDilation.OperatorProofs
