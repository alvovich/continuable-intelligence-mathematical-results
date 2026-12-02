import WignerDilation.OperatorProofs.StarBlockNorm
import WignerDilation.OperatorProofs.FockSchur
import WignerDilation.OperatorProofs.FockSquareNorm
import WignerDilation.OperatorProofs.PencilIdentifications
import WignerDilation.OperatorProofs.DirectedSpectralTransfer
import WignerDilation.OperatorProofs.GUEScalarUpperEdge

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # The two exact scalar limits in the GUE dilation note -/

namespace WignerDilation.OperatorProofs

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped CStarAlgebra Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

noncomputable section

/-- The row-square norm is precisely an affine Hermitian pencil norm. -/
theorem norm_affineMatrixPencil_starBlock {d : ℕ} {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (X : Fin d → A) (hX : ∀ i, IsSelfAdjoint (X i)) :
    ‖affineMatrixPencil X (fun | none => 0 | some i => starBlockCoefficient i)‖ =
      Real.sqrt ‖∑ i, X i * X i‖ := by
  exact (congrArg norm (affineMatrixPencil_starBlock X hX)).trans (norm_starBlockArm_add_star X hX)

private def sumCoefficients {d : ℕ} : Option (Fin d) → Matrix (Fin 1) (Fin 1) ℂ
  | none => 0
  | some _ => 1

private theorem norm_affineMatrixPencil_sum {d : ℕ} {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (X : Fin d → A) :
    ‖affineMatrixPencil X sumCoefficients‖ = ‖∑ i, X i‖ := by
  have e : affineMatrixPencil X sumCoefficients = diagonalCorner (0 : Fin 1) (∑ i, X i) := by
    ext i j
    fin_cases i
    fin_cases j
    rw [affineMatrixPencil_apply]
    change (0 : ℂ) • (1 : A) + ∑ i, (1 : ℂ) • X i =
      Matrix.single (0 : Fin 1) 0 (∑ i, X i) 0 0
    simp
  rw [e, norm_diagonalCorner]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d : ℕ} {g : (N : ℕ) → Fin d × (Fin (N + 1) × Fin (N + 1)) → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- Convergence of the actual affine GUE pencils implies the exact GUE row-square limit. -/
theorem ae_tendsto_gue_squareSum_of_affine (hd : 0 < d)
    (pencil : ∀ n : ℕ, 0 < n → ∀ C : Matrix (Fin n) (Fin n) ℂ,
      ∀ A : Fin d → Matrix (Fin n) (Fin n) ℂ, C.IsHermitian → (∀ i, (A i).IsHermitian) →
      ∀ᵐ ω ∂μ, Tendsto (fun N => ‖gueAffinePencil C A (fun q => g N q ω)‖) atTop
        (𝓝 ‖fockAffinePencil C A‖)) :
    ∀ᵐ ω ∂μ, Tendsto (fun N => Real.sqrt ‖∑ i, gueFamily g N ω i * gueFamily g N ω i‖)
      atTop (𝓝 (1 + Real.sqrt d)) := by
  let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let coeff : Option (Fin d) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
    fun | none => 0 | some i => starBlockCoefficient i
  have hf : ‖fockAffinePencil 0 (starBlockCoefficient (d := d))‖ = 1 + Real.sqrt d := by
    change ‖affineMatrixPencil semicircular coeff‖ = 1 + Real.sqrt d
    rw [norm_affineMatrixPencil_starBlock (hX := fun i => by
      simp [semicircular, IsSelfAdjoint, add_comm])]
    simpa only [Fintype.card_fin] using (semicircular_squareSum_norm (ι := Fin d))
  filter_upwards [pencil (d + 1) (Nat.succ_pos _) 0 starBlockCoefficient
    Matrix.isHermitian_zero starBlockCoefficient_hermitian] with ω hw
  have e (N : ℕ) : ‖gueAffinePencil 0 (starBlockCoefficient (d := d)) (fun q => g N q ω)‖ =
      Real.sqrt ‖∑ i, gueFamily g N ω i * gueFamily g N ω i‖ := by
    apply (norm_affineMatrixPencil_gue_eq coeff (fun q => g N q ω)).symm.trans
    exact norm_affineMatrixPencil_starBlock _ (fun i => (gueMatrix_isHermitian _).isSelfAdjoint)
  simpa only [hf, e] using hw

/-- The original signed maximum has a two-sided limit. Its lower edge already follows from
one affine pencil, with every sign positive. -/
theorem ae_tendsto_gue_signNormMax_of_affine (hd : 0 < d)
    (hi : ∀ N, iIndepFun (g N) μ) (hg : ∀ N q, HasLaw (g N q) (gaussianReal 0 1) μ)
    (pencil : ∀ n : ℕ, 0 < n → ∀ C : Matrix (Fin n) (Fin n) ℂ,
      ∀ A : Fin d → Matrix (Fin n) (Fin n) ℂ, C.IsHermitian → (∀ i, (A i).IsHermitian) →
      ∀ᵐ ω ∂μ, Tendsto (fun N => ‖gueAffinePencil C A (fun q => g N q ω)‖) atTop
        (𝓝 ‖fockAffinePencil C A‖)) :
    ∀ᵐ ω ∂μ, Tendsto (fun N => signNormMax (gueFamily g N ω)) atTop (𝓝 (2 * Real.sqrt d)) := by
  let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let B : Fin d → Matrix (Fin 1) (Fin 1) ℂ := fun _ => 1
  have hf : ‖fockAffinePencil 0 B‖ = 2 * Real.sqrt d := by
    change ‖affineMatrixPencil semicircular sumCoefficients‖ = _
    rw [norm_affineMatrixPencil_sum]
    simpa only [Fintype.card_fin] using (semicircular_sum_norm (ι := Fin d))
  have hAll := pencil 1 Nat.one_pos 0 B Matrix.isHermitian_zero (fun _ => Matrix.isHermitian_one)
  have hUpper := ae_signNormMax_upper_of_scalar_summable hd hi hg
    (fun _ hr => summable_gueNormUpperTail_of_two_lt hr)
  filter_upwards [hAll, hUpper] with ω hall hupper
  have e (N : ℕ) : ‖gueAffinePencil 0 B (fun q => g N q ω)‖ = ‖∑ i, gueFamily g N ω i‖ :=
    (norm_affineMatrixPencil_gue_eq sumCoefficients (fun q => g N q ω)).symm.trans
      (norm_affineMatrixPencil_sum (gueFamily g N ω))
  have hs : Tendsto (fun N => ‖∑ i, gueFamily g N ω i‖) atTop (𝓝 (2 * Real.sqrt d)) := by
    simpa only [hf, e] using hall
  refine tendsto_order.mpr ⟨fun b hb => ?_, hupper⟩
  filter_upwards [(tendsto_order.mp hs).1 b hb] with N hN
  have hu : ‖signedSum (gueFamily g N ω) (fun _ => true)‖ ≤ signNormMax (gueFamily g N ω) :=
    Finset.le_sup' (f := fun ε => ‖signedSum (gueFamily g N ω) ε‖) (Finset.mem_univ _)
  have eq : signedSum (gueFamily g N ω) (fun _ => true) = ∑ i, gueFamily g N ω i := by
    simp [signedSum, sign, BinarySigns.sign]
  exact hN.trans_le (eq ▸ hu)

end

end WignerDilation.OperatorProofs
