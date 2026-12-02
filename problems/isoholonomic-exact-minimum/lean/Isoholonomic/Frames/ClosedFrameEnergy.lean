import Isoholonomic.Frames.TwoModeFrames

/-! # Exact energy and minimum dimension of closed frames with prescribed connection -/

namespace Isoholonomic.Frames.ClosedFrameEnergy

open scoped ContDiff ComplexOrder
open Matrix AddCircle CircleFrames

noncomputable section

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The original smooth periodic frame equations, using actual derivatives and pointwise matrices.
The circle domain enforces periodicity rather than asserting a Fourier surrogate. -/
def SmoothFrame {N : Type*} [Fintype N] (P : Matrix Q Q ℂ) (X G : Curve N Q) : Prop :=
  (∀ r i, ContDiff ℝ ∞ (fun t : ℝ => X r i t)) ∧ IsDerivative X G ∧
    (∀ s, (value X s).conjTranspose * value X s = 1) ∧
    (∀ s, (value X s).conjTranspose * value G s = (2 * Real.pi * Complex.I : ℂ) • P)

/-- All and only the external dimensions in which the original energy bound is attained. -/
def attainingDimensions (P : Matrix Q Q ℂ) : Set ℕ :=
  {d | ∃ X G : Curve (Fin d) Q, SmoothFrame P X G ∧
    FrameEnergy.energy X G = (4 * Real.pi ^ 2 : ℝ) • (P - P * P)}

/-- Equality is precisely a literal two-mode curve with the three orthogonal Gram constraints. -/
theorem equality_iff {N : Type*} [Fintype N] [DecidableEq N]
    (P : Matrix Q Q ℂ) (hP : P.IsHermitian) (X G : Curve N Q) (hX : SmoothFrame P X G) :
    FrameEnergy.energy X G = (4 * Real.pi ^ 2 : ℝ) • (P - P * P) ↔
      ∃ A B : Matrix N Q ℂ,
        (∀ r i, X r i = CircleParseval.twoMode (A r i) (B r i)) ∧
        A.conjTranspose * A = 1 - P ∧ B.conjTranspose * B = P ∧
        A.conjTranspose * B = 0 := by
  constructor
  · intro he
    have hm := (FrameEquality.physical_energy_equality X G hX.2.1 P hP hX.2.2.2).mp he
    refine ⟨coefficient X 0, coefficient X 1, hm, ?_⟩
    exact FrameEquality.twoMode_gram_constraints X G hX.2.1 _ _ hm P hX.2.2.1
      (FrameEnergy.normalized_connection X G P hX.2.2.2)
  · rintro ⟨A, B, hm, _⟩
    apply (FrameEquality.physical_energy_equality X G hX.2.1 P hP hX.2.2.2).mpr
    intro r i
    rw [hm]
    change _ = CircleParseval.twoMode (fourierCoeff (X r i) 0) (fourierCoeff (X r i) 1)
    rw [hm]
    simp [CircleParseval.twoMode_coefficient]

/-- Every energy-attaining frame has at least the defect-rank external dimension. -/
theorem dimension_lower_bound {N : Type*} [Fintype N] [DecidableEq N]
    (P : Matrix Q Q ℂ) (hP : P.IsHermitian) (X G : Curve N Q) (hX : SmoothFrame P X G)
    (he : FrameEnergy.energy X G = (4 * Real.pi ^ 2 : ℝ) • (P - P * P)) :
    Fintype.card Q + (P - P * P).rank ≤ Fintype.card N := by
  obtain ⟨A, B, _, hA, hB, hAB⟩ := (equality_iff P hP X G hX).mp he
  exact ProjectionCompletion.orthogonal_pair_dimension_bound P A B hA hB hAB

/-- A smooth closed frame in the claimed minimum dimension is constructed explicitly. -/
theorem minimum_dimension_attained (P : Matrix Q Q ℂ) (hP : P.PosSemidef)
    (hI : (1 - P).PosSemidef) :
    Fintype.card Q + (P - P * P).rank ∈ attainingDimensions P := by
  obtain ⟨A, B, hA, hB, hAB⟩ := ProjectionCompletion.exists_optimal_pair_fin P hP hI
  refine ⟨TwoModeFrames.curve A B, TwoModeFrames.derivative B, ?_, ?_⟩
  · exact ⟨TwoModeFrames.smooth A B, TwoModeFrames.isDerivative A B,
      (TwoModeFrames.frame_and_connection P A B hA hB hAB).1,
      TwoModeFrames.raw_connection P A B hA hB hAB⟩
  · exact TwoModeFrames.energy_attainment P hP.isHermitian A B hA hB hAB

/-- The external minimum includes singular, projection, and zero-dimensional cases. -/
theorem minimum_dimension (P : Matrix Q Q ℂ) (hP : P.PosSemidef)
    (hI : (1 - P).PosSemidef) :
    IsLeast (attainingDimensions P) (Fintype.card Q + (P - P * P).rank) := by
  refine ⟨minimum_dimension_attained P hP hI, ?_⟩
  rintro d ⟨X, G, hX, he⟩
  simpa using dimension_lower_bound P hP.isHermitian X G hX he

/-- The physical matrix-energy bound, its full equality case,
and the attained minimum external dimension for every positive contraction. -/
theorem matrix_energy_and_minimum_dimension (P : Matrix Q Q ℂ)
    (hP : P.PosSemidef) (hI : (1 - P).PosSemidef) :
    (∀ (d : ℕ) (X G : Curve (Fin d) Q), SmoothFrame P X G →
      (FrameEnergy.energy X G - (4 * Real.pi ^ 2 : ℝ) • (P - P * P)).PosSemidef ∧
      (FrameEnergy.energy X G = (4 * Real.pi ^ 2 : ℝ) • (P - P * P) ↔
        ∃ A B : Matrix (Fin d) Q ℂ,
          (∀ r i, X r i = CircleParseval.twoMode (A r i) (B r i)) ∧
          A.conjTranspose * A = 1 - P ∧ B.conjTranspose * B = P ∧
          A.conjTranspose * B = 0)) ∧
    IsLeast (attainingDimensions P) (Fintype.card Q + (P - P * P).rank) := by
  refine ⟨?_, minimum_dimension P hP hI⟩
  intro d X G hX
  exact ⟨FrameEnergy.matrix_energy_bound X G hX.2.1 P hP.isHermitian hX.2.2.2,
    equality_iff P hP.isHermitian X G hX⟩

end

end Isoholonomic.Frames.ClosedFrameEnergy
