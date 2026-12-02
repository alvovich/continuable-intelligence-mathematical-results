import WignerDilation.OperatorProofs.DilationEquivalence
import WignerDilation.OperatorProofs.Limits

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

private noncomputable abbrev matrixOperatorEquiv :
    Matrix n n ℂ ≃⋆ₐ[ℂ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
  Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)

private noncomputable def matrixOperator :
    Matrix n n ℂ →ₗ[ℝ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
  matrixOperatorEquiv.toAlgEquiv.toLinearMap.restrictScalars ℝ

private theorem matrixOperator_pos_iff {A : Matrix n n ℂ} :
    0 ≤ matrixOperator A ↔ A.PosSemidef := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ← ContinuousLinearMap.isPositive_toLinearMap_iff]
  change A.toEuclideanLin.IsPositive ↔ _
  exact Matrix.isPositive_toEuclideanLin_iff

private theorem matrixOperator_injective : Function.Injective (matrixOperator (n := n)) :=
  (matrixOperatorEquiv (n := n)).injective

private theorem matrixOperator_one : matrixOperator (1 : Matrix n n ℂ) = 1 :=
  map_one (matrixOperatorEquiv (n := n))

private theorem matrixOperator_selfAdjoint {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    IsSelfAdjoint (matrixOperator A) := by
  change star (matrixOperatorEquiv A) = matrixOperatorEquiv A
  rw [← map_star, (Matrix.isHermitian_iff_isSelfAdjoint.mp hA).star_eq]

/-- The matrix positivity convention agrees with the Hilbert-space convention. -/
theorem matrixJoint_iff_operatorJoint {Y : ι → Matrix n n ℂ} {E : Signs ι → Matrix n n ℂ} :
    Joint Y E ↔ OperatorJoint (fun i ↦ matrixOperator (Y i)) (fun ε ↦ matrixOperator (E ε)) := by
  constructor
  · intro h
    refine ⟨fun ε ↦ matrixOperator_pos_iff.mpr (h.positive ε), ?_, ?_⟩
    · rw [← map_sum, h.total, matrixOperator_one]
    · intro i
      simp_rw [← map_smul]
      rw [← map_sum, h.moment i]
  · intro h
    refine ⟨fun ε ↦ matrixOperator_pos_iff.mp (h.positive ε), ?_, ?_⟩
    · apply matrixOperator_injective
      rw [map_sum, h.total, matrixOperator_one]
    · intro i
      apply matrixOperator_injective
      rw [map_sum]
      simp_rw [map_smul]
      exact h.moment i

/-- A finite matrix tuple has a commuting normal contraction dilation exactly when it has
a positive sign parent. The dilating space can be any Hilbert space. -/
theorem matrix_hasNormalDilation_iff {Y : ι → Matrix n n ℂ}
    (hY : ∀ i, (Y i).IsHermitian) :
    HasNormalDilation (fun i ↦ matrixOperator (Y i)) ↔ ∃ E, Joint Y E := by
  rw [hasNormalDilation_iff_operatorJoint (fun i ↦ matrixOperator_selfAdjoint (hY i))]
  constructor
  · rintro ⟨E, hE⟩
    let D (ε : Signs ι) := (matrixOperatorEquiv (n := n)).symm (E ε)
    have hD (ε : Signs ι) : matrixOperator (D ε) = E ε :=
      (matrixOperatorEquiv (n := n)).apply_symm_apply _
    exact ⟨D, matrixJoint_iff_operatorJoint.mpr (by simpa only [hD] using hE)⟩
  · rintro ⟨E, hE⟩
    exact ⟨fun ε ↦ matrixOperator (E ε), matrixJoint_iff_operatorJoint.mp hE⟩

/-- The finite-tuple dilation constant uses the very same positive scales as its operator
interpretation on the Euclidean Hilbert space. -/
noncomputable def matrixDilationConstant (Y : ι → Matrix n n ℂ) : ℝ :=
  operatorDilationConstant (fun i ↦ matrixOperator (Y i))

private theorem matrix_admissible_iff {Y : ι → Matrix n n ℂ}
    (hY : ∀ i, (Y i).IsHermitian) {r : ℝ} :
    r ∈ admissibleScales (fun i ↦ matrixOperator (Y i)) ↔
      0 < r ∧ ∃ E, Joint (fun i ↦ r⁻¹ • Y i) E := by
  change (0 < r ∧ HasNormalDilation (fun i ↦ r⁻¹ • matrixOperator (Y i))) ↔ _
  simp_rw [← map_smul]
  rw [matrix_hasNormalDilation_iff (fun i ↦ (hY i).smul (IsSelfAdjoint.all r⁻¹))]

private theorem signCube_nonempty : (Finset.univ : Finset (Signs ι)).Nonempty :=
  ⟨fun _ ↦ false, Finset.mem_univ _⟩

/-- M(X), the maximum of the signed sums in operator norm. -/
noncomputable def signNormMax (X : ι → Matrix n n ℂ) : ℝ :=
  Finset.univ.sup' signCube_nonempty (fun ε ↦ ‖signedSum X ε‖)

private theorem norm_signedSum_le_max (X : ι → Matrix n n ℂ) (ε : Signs ι) :
    ‖signedSum X ε‖ ≤ signNormMax X :=
  Finset.le_sup' (f := fun ε ↦ ‖signedSum X ε‖) (Finset.mem_univ ε)

private theorem signNormMax_pos {X : ι → Matrix n n ℂ} (hX : X ≠ 0) : 0 < signNormMax X := by
  by_contra! hM
  have hz (ε : Signs ι) : signedSum X ε = 0 :=
    norm_eq_zero.mp (((norm_signedSum_le_max X ε).trans hM).antisymm (norm_nonneg _))
  apply hX
  funext i
  have hh : ∑ ε : Signs ι, sign ε i • signedSum X ε = (Fintype.card (Signs ι) : ℝ) • X i :=
    BinarySigns.sum_sign_combination X i
  have hh' : (Fintype.card (Signs ι) : ℝ) • X i = 0 := by simpa [hz] using hh.symm
  have hc : (Fintype.card (Signs ι) : ℝ) ≠ 0 := by
    have hh := Fintype.card_pos (α := Signs ι)
    exact_mod_cast hh.ne'
  exact (smul_eq_zero.mp hh').resolve_left hc

omit [DecidableEq ι] [DecidableEq n] in
private theorem squareSum_ne_zero {X : ι → Matrix n n ℂ}
    (hX : ∀ i, (X i).IsHermitian) (h₀ : X ≠ 0) : ∑ i, X i * X i ≠ 0 := by
  classical
  intro h
  apply h₀
  funext i
  have hpos (j : ι) : 0 ≤ X j * X j := by
    simpa only [(hX j).eq] using (Matrix.posSemidef_conjTranspose_mul_self (X j)).nonneg
  have hle : X i * X i ≤ ∑ j, X j * X j :=
    Finset.single_le_sum (fun j _ ↦ hpos j) (Finset.mem_univ i)
  rw [h] at hle
  have hz := hle.antisymm (hpos i)
  have hn := CStarRing.norm_star_mul_self (x := X i)
  rw [(Matrix.isHermitian_iff_isSelfAdjoint.mp (hX i)).star_eq, hz, norm_zero] at hn
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (X i)])

/-- Both displayed bounds of Proposition 1 of the note, for the actual infimum of Hilbert-space
scales. -/
theorem matrix_dilation_constant_bounds [Nonempty n] {X : ι → Matrix n n ℂ}
    (hX : ∀ i, (X i).IsHermitian) (h₀ : X ≠ 0) :
    let c := matrixDilationConstant (fun i ↦ (2 : ℝ)⁻¹ • X i)
    (∑ i, normalizedTrace (X i * X i)) / (2 * signNormMax X) ≤ c ∧
      c ≤ Real.sqrt ‖∑ i, X i * X i‖ / 2 := by
  dsimp only
  let Y (i : ι) := (2 : ℝ)⁻¹ • X i
  let s := Real.sqrt ‖∑ i, X i * X i‖ / 2
  have hY (i : ι) : (Y i).IsHermitian := (hX i).smul (IsSelfAdjoint.all _)
  have hQ := norm_ne_zero_iff.mpr (squareSum_ne_zero hX h₀)
  have hs : 0 < s := by
    dsimp [s]
    positivity
  have hscale : s ∈ admissibleScales (fun i ↦ matrixOperator (Y i)) := by
    apply (matrix_admissible_iff hY).mpr
    refine ⟨hs, squareSumEffects (fun i ↦ s⁻¹ • Y i), ?_⟩
    have hscalar : s⁻¹ * (2 : ℝ)⁻¹ = (Real.sqrt ‖∑ i, X i * X i‖)⁻¹ := by
      rw [← mul_inv, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    simp only [Y, smul_smul, hscalar]
    exact upperScale_joint hX hQ
  constructor
  · apply le_operatorDilationConstant ⟨s, hscale⟩
    intro r hr
    obtain ⟨hr', E, hE⟩ := (matrix_admissible_iff hY).mp hr
    have hscalar : r⁻¹ * (2 : ℝ)⁻¹ = (2 * r)⁻¹ := by rw [← mul_inv, mul_comm]
    simp only [Y, smul_smul, hscalar] at hE
    exact dilation_trace_bound hr' (signNormMax_pos h₀) hX hE (norm_signedSum_le_max X)
  · exact operatorDilationConstant_le_of_admissible hscale

end WignerDilation.OperatorProofs
