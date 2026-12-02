import WignerDilation.OperatorProofs.MatrixCubeRange
import WignerDilation.OperatorProofs.ScaleArithmetic
import WignerDilation.OperatorProofs.DeterministicLimits

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Filter
open scoped BigOperators Topology ENNReal ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [DecidableEq ι] in
/-- A uniform norm bound on the coordinates gives the exact square-sum comparison. -/
theorem squareSum_le_of_coordinate_norm {Y : ι → A}
    (hY : ∀ i, IsSelfAdjoint (Y i)) {r : ℝ} (h : ∀ i, ‖Y i‖ ≤ r) :
    (∑ i, Y i * Y i) ≤ ((Fintype.card ι : ℝ) * r ^ 2) • (1 : A) := by
  have hp (i : ι) : Y i * Y i ≤ r ^ 2 • (1 : A) := by
    have hn : ‖Y i‖ ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    have hs : star (Y i) * Y i ≤ algebraMap ℝ A (‖Y i‖ ^ 2) :=
      by simpa only [CStarRing.norm_star_mul_self, pow_two] using
        (IsSelfAdjoint.star_mul_self (Y i)).le_algebraMap_norm_self
    rw [(hY i).star_eq, Algebra.algebraMap_eq_smul_one] at hs
    exact hs.trans (smul_le_smul_of_nonneg_right hn zero_le_one)
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hp i)
  simpa only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul] using hs

namespace FiniteTuples

variable {n : ℕ}

private noncomputable abbrev opTuple (Y : ι → Matrix (Fin n) (Fin n) ℂ) :
    ι → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  fun i ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Y i)

omit [Fintype ι] [DecidableEq ι] in
private theorem opTuple_sa {Y : ι → Matrix (Fin n) (Fin n) ℂ}
    (hY : ∀ i, (Y i).IsHermitian) (i : ι) : IsSelfAdjoint (opTuple Y i) := by
  change star (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Y i)) =
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Y i)
  rw [← map_star, (hY i).isSelfAdjoint.star_eq]

/-- A finite tuple at uniform operator-norm distance δ from a point in the cube
admits the exact feasible scale 1 + √d δ. -/
theorem dilationConstant_le_one_add_distance_of_joint [Nonempty ι]
    {X Y : ι → Matrix (Fin n) (Fin n) ℂ} (hX : ∀ i, (X i).IsHermitian)
    {E : Signs ι → Matrix (Fin n) (Fin n) ℂ} (hE : Joint Y E) :
    matrixDilationConstant X ≤ 1 + Real.sqrt (Fintype.card ι) * ‖X - Y‖ := by
  have hY (i : ι) : (Y i).IsHermitian := by
    rw [← hE.moment i]
    apply Matrix.isHermitian_iff_isSelfAdjoint.mpr
    change star (∑ ε, sign ε i • E ε) = _
    simp only [star_sum, star_smul, star_trivial,
      fun ε ↦ (hE.positive ε).isHermitian.isSelfAdjoint.star_eq]
  have hscale : (1 : ℝ) ∈ admissibleScales (opTuple Y) := by
    refine ⟨zero_lt_one, ?_⟩
    have h := (matrix_hasNormalDilation_iff hY).mpr ⟨E, hE⟩
    have he : (fun i ↦ (1 : ℝ)⁻¹ • opTuple Y i) = opTuple Y := by
      funext i
      rw [inv_one, one_smul]
    change HasNormalDilation (fun i ↦ (1 : ℝ)⁻¹ • opTuple Y i)
    rw [he]
    exact h
  by_cases hδ : ‖X - Y‖ = 0
  · have he : X = Y := sub_eq_zero.mp (norm_eq_zero.mp hδ)
    rw [he, sub_self, norm_zero, mul_zero, add_zero]
    exact operatorDilationConstant_le_of_admissible hscale
  · let r := Real.sqrt (Fintype.card ι) * ‖X - Y‖
    let Z := opTuple (X - Y)
    have hc : 0 < (Fintype.card ι : ℝ) := by positivity
    have hr : 0 < r := mul_pos (Real.sqrt_pos.mpr hc) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hδ))
    have hZsa (i : ι) : IsSelfAdjoint (Z i) :=
      opTuple_sa (fun i ↦ (hX i).sub (hY i)) i
    have hz (i : ι) : ‖Z i‖ ≤ ‖X - Y‖ :=
      (Matrix.cstar_norm_def ((X - Y) i)).symm ▸ norm_le_pi_norm (X - Y) i
    have hr₂ : r * r = (Fintype.card ι : ℝ) * ‖X - Y‖ ^ 2 := by
      rw [← sq, show r ^ 2 = (Real.sqrt (Fintype.card ι)) ^ 2 * ‖X - Y‖ ^ 2 by
        dsimp [r]; ring, Real.sq_sqrt hc.le]
    have hZscale : r ∈ admissibleScales Z := by
      apply admissibleScale_of_squareSum_le hZsa hr
      rw [hr₂]
      exact squareSum_le_of_coordinate_norm hZsa hz
    have hh := admissibleScales_add (opTuple_sa hY) hZsa hscale hZscale
    have he : opTuple Y + Z = opTuple X := by
      funext i
      change opTuple Y i + Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (X i - Y i) =
        opTuple X i
      rw [map_sub]
      change opTuple Y i + (opTuple X i - opTuple Y i) = opTuple X i
      abel
    rw [he] at hh
    exact operatorDilationConstant_le_of_admissible hh

end FiniteTuples

/-- The original all-level directed distance from a finite tuple to the actual Fock
matrix range is at least its dilation constant gap divided by √d. -/
theorem directedMatrixRangeDistance_to_semicircular_lower [Nonempty ι] {n : ℕ} (hn : 0 < n)
    (X : ι → Matrix (Fin n) (Fin n) ℂ) (hX : ∀ i, (X i).IsHermitian) :
    ENNReal.ofReal ((matrixDilationConstant X - 1) / Real.sqrt (Fintype.card ι)) ≤
      directedMatrixRangeDistance X (fun i ↦ (2 : ℝ)⁻¹ • semicircular i) := by
  unfold directedMatrixRangeDistance
  refine le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le X
    (le_iSup_of_le (self_mem_generatedMatrixRange X) ?_)))
  refine le_iInf fun Y ↦ le_iInf fun hY ↦ ?_
  obtain ⟨F, hF⟩ := semicircular_generatedMatrixRange_joint hY
  have hb := FiniteTuples.dilationConstant_le_one_add_distance_of_joint hX hF
  have hc : 0 < (Fintype.card ι : ℝ) := by positivity
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hc)).mpr
  linarith

end WignerDilation.OperatorProofs
