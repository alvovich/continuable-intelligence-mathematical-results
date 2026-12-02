import WignerDilation.OperatorProofs.ExactBounds

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- The normalization in the quadratic effects is exactly 2^(-d-1). -/
theorem cubeCard_fin (d : ℕ) : cubeCard (Fin d) = (2 : ℝ) ^ d := by
  simp [cubeCard]

/-- The exact Hilbert-space quadratic effects, including their binary marginals. -/
theorem hilbert_squareSum_joint_and_marginals {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Z : Fin d → H →L[ℂ] H) (hZ : ∀ i, IsSelfAdjoint (Z i))
    (hR : 0 ≤ 1 - ∑ i, Z i * Z i) :
    OperatorJoint Z (operatorSquareSumEffects Z) ∧
      ∀ i, (∑ ε : Signs (Fin d), if ε i then operatorSquareSumEffects Z ε else 0) =
        (2 : ℝ)⁻¹ • (1 + Z i) :=
  let h := operatorSquareSumEffects_joint hZ hR
  ⟨h, h.marginal⟩

/-- On finite matrices the same parent is accompanied by the attained energy and
the common commuting projections. -/
theorem matrix_squareSum_joint_effects_and_attainment {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n] (Z : Fin d → Matrix n n ℂ)
    (hZ : ∀ i, (Z i).IsHermitian) (hR : (1 - ∑ i, Z i * Z i).PosSemidef) :
    let P : Fin d → Matrix n n ℂ := fun i ↦ (2 : ℝ)⁻¹ • (1 + Z i)
    Joint Z (squareSumEffects Z) ∧
      (∀ i, (∑ ε : Signs (Fin d), if ε i then squareSumEffects Z ε else 0) = P i) ∧
      IsLeast (BinaryAttainment.energyValues P) (BinaryAttainment.baseline P) ∧
      BinaryAttainment.HasCommutingDilation P := by
  let h := squareSumEffects_joint hZ hR
  exact ⟨h, (joint_iff_binary_marginals.mp h).2.2, squareSumEffects_attainment_dilation hZ hR⟩

/-- Quadratic joint effects, their attained energy and dilation, and the bounds of Proposition 1
of the note. The last two clauses concern arbitrary
finite matrix realizations; the first is on the original, possibly infinite, Hilbert space. -/
theorem quadratic_joint_effects_and_dilation_bounds {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    (∀ (Z : Fin d → H →L[ℂ] H), (∀ i, IsSelfAdjoint (Z i)) →
      0 ≤ 1 - ∑ i, Z i * Z i →
      OperatorJoint Z (operatorSquareSumEffects Z) ∧
        ∀ i, (∑ ε : Signs (Fin d), if ε i then operatorSquareSumEffects Z ε else 0) =
          (2 : ℝ)⁻¹ • (1 + Z i)) ∧
    (∀ (N : ℕ) (Z : Fin d → Matrix (Fin N) (Fin N) ℂ), (∀ i, (Z i).IsHermitian) →
      (1 - ∑ i, Z i * Z i).PosSemidef →
      let P : Fin d → Matrix (Fin N) (Fin N) ℂ := fun i ↦ (2 : ℝ)⁻¹ • (1 + Z i)
      Joint Z (squareSumEffects Z) ∧
        (∀ i, (∑ ε : Signs (Fin d), if ε i then squareSumEffects Z ε else 0) = P i) ∧
        IsLeast (BinaryAttainment.energyValues P) (BinaryAttainment.baseline P) ∧
        BinaryAttainment.HasCommutingDilation P) ∧
    (∀ (N : ℕ) (_ : Nonempty (Fin N)) (X : Fin d → Matrix (Fin N) (Fin N) ℂ),
      (∀ i, (X i).IsHermitian) → X ≠ 0 →
      let c := matrixDilationConstant (fun i ↦ (2 : ℝ)⁻¹ • X i)
      (∑ i, normalizedTrace (X i * X i)) / (2 * signNormMax X) ≤ c ∧
        c ≤ Real.sqrt ‖∑ i, X i * X i‖ / 2) := by
  refine ⟨hilbert_squareSum_joint_and_marginals, ?_, ?_⟩
  · intro N Z hZ hR
    exact matrix_squareSum_joint_effects_and_attainment Z hZ hR
  · intro N hN X hX h₀
    exact matrix_dilation_constant_bounds hX h₀

/-- Every positive scale is feasible for the zero operator tuple, whose infimum is zero. -/
theorem operatorDilationConstant_zero {ι H : Type*} [Finite ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    operatorDilationConstant (0 : ι → H →L[ℂ] H) = 0 := by
  classical
  let _ := Fintype.ofFinite ι
  let Z := (0 : ι → H →L[ℂ] H)
  have hg (r : ℝ) (hr : 0 < r) : r ∈ admissibleScales Z := by
    refine ⟨hr, ?_⟩
    have hR : (0 : H →L[ℂ] H) ≤ 1 - ∑ i, Z i * Z i := by simp [Z]
    have h := operatorSquareSumEffects_joint (fun i ↦ IsSelfAdjoint.zero _) hR
    simpa only [Z, Pi.zero_apply, smul_zero] using h.hasNormalDilation
  apply le_antisymm
  · by_contra! h
    have hle := operatorDilationConstant_le_of_admissible (hg
      (operatorDilationConstant Z / 2) (by positivity))
    linarith
  · exact le_operatorDilationConstant ⟨1, hg 1 zero_lt_one⟩ (fun _ h ↦ h.1.le)

end WignerDilation.OperatorProofs
