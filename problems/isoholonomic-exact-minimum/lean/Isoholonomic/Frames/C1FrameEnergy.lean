import Isoholonomic.Frames.ClosedFrameEnergy

/-! # Continuously differentiable closed frames

The C-infinity construction attains the minimum even when all C1 competitors are admitted.
-/

namespace Isoholonomic.Frames.C1FrameEnergy

open Matrix CircleFrames
open scoped BigOperators ComplexOrder

noncomputable section

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Equality is precisely a literal two-mode curve with the three orthogonal Gram constraints. -/
theorem equality_iff {N : Type*} [Fintype N] [DecidableEq N]
    (P : Matrix Q Q ℂ) (hP : P.IsHermitian) (X G : Curve N Q) (hd : IsDerivative X G)
    (hframe : ∀ s, (value X s).conjTranspose * value X s = 1)
    (hc : ∀ s, (value X s).conjTranspose * value G s =
      (2 * Real.pi * Complex.I : ℂ) • P) :
    FrameEnergy.energy X G = (4 * Real.pi ^ 2 : ℝ) • (P - P * P) ↔
      ∃ A B : Matrix N Q ℂ,
        (∀ r i, X r i = CircleParseval.twoMode (A r i) (B r i)) ∧
        A.conjTranspose * A = 1 - P ∧ B.conjTranspose * B = P ∧
        A.conjTranspose * B = 0 := by
  constructor
  · intro he
    have hm := (FrameEquality.physical_energy_equality X G hd P hP hc).mp he
    refine ⟨coefficient X 0, coefficient X 1, hm, ?_⟩
    exact FrameEquality.twoMode_gram_constraints X G hd _ _ hm P hframe
      (FrameEnergy.normalized_connection X G P hc)
  · rintro ⟨A, B, hm, _⟩
    apply (FrameEquality.physical_energy_equality X G hd P hP hc).mpr
    intro r i
    rw [hm]
    change _ = CircleParseval.twoMode (fourierCoeff (X r i) 0) (fourierCoeff (X r i) 1)
    rw [hm]
    simp [CircleParseval.twoMode_coefficient]

/-- Every energy-attaining frame has at least the defect-rank external dimension. -/
theorem dimension_lower_bound {N : Type*} [Fintype N] [DecidableEq N]
    (P : Matrix Q Q ℂ) (hP : P.IsHermitian) (X G : Curve N Q) (hd : IsDerivative X G)
    (hframe : ∀ s, (value X s).conjTranspose * value X s = 1)
    (hc : ∀ s, (value X s).conjTranspose * value G s =
      (2 * Real.pi * Complex.I : ℂ) • P)
    (he : FrameEnergy.energy X G = (4 * Real.pi ^ 2 : ℝ) • (P - P * P)) :
    Fintype.card Q + (P - P * P).rank ≤ Fintype.card N := by
  obtain ⟨A, B, _, hA, hB, hAB⟩ := (equality_iff P hP X G hd hframe hc).mp he
  exact ProjectionCompletion.orthogonal_pair_dimension_bound P A B hA hB hAB

/-- Dimensions attained by literal C1 periodic frames with the prescribed connection. -/
def attainingDimensions (P : Matrix Q Q ℂ) : Set ℕ :=
  {d | ∃ X G : Curve (Fin d) Q, IsDerivative X G ∧
    (∀ s, (value X s).conjTranspose * value X s = 1) ∧
    (∀ s, (value X s).conjTranspose * value G s =
      (2 * Real.pi * Complex.I : ℂ) • P) ∧
    FrameEnergy.energy X G = (4 * Real.pi ^ 2 : ℝ) • (P - P * P)}

/-- The same smooth witness is least among all continuously differentiable competitors. -/
theorem minimum_dimension (P : Matrix Q Q ℂ) (hP : P.PosSemidef)
    (hI : (1 - P).PosSemidef) :
    IsLeast (attainingDimensions P) (Fintype.card Q + (P - P * P).rank) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨X, G, hX, he⟩ := ClosedFrameEnergy.minimum_dimension_attained P hP hI
    exact ⟨X, G, hX.2.1, hX.2.2.1, hX.2.2.2, he⟩
  · rintro d ⟨X, G, hd, hf, hc, he⟩
    simpa using dimension_lower_bound P hP.isHermitian X G hd hf hc he

/-- Matrix bound, exact equality and least dimension on the full C1 frame class. -/
theorem matrix_energy_and_minimum_dimension (P : Matrix Q Q ℂ)
    (hP : P.PosSemidef) (hI : (1 - P).PosSemidef) :
    (∀ (d : ℕ) (X G : Curve (Fin d) Q), IsDerivative X G →
      (∀ s, (value X s).conjTranspose * value X s = 1) →
      (∀ s, (value X s).conjTranspose * value G s =
        (2 * Real.pi * Complex.I : ℂ) • P) →
      (FrameEnergy.energy X G - (4 * Real.pi ^ 2 : ℝ) • (P - P * P)).PosSemidef ∧
      (FrameEnergy.energy X G = (4 * Real.pi ^ 2 : ℝ) • (P - P * P) ↔
        ∃ A B : Matrix (Fin d) Q ℂ,
          (∀ r i, X r i = CircleParseval.twoMode (A r i) (B r i)) ∧
          A.conjTranspose * A = 1 - P ∧ B.conjTranspose * B = P ∧
          A.conjTranspose * B = 0)) ∧
    IsLeast (attainingDimensions P) (Fintype.card Q + (P - P * P).rank) := by
  refine ⟨?_, minimum_dimension P hP hI⟩
  intro d X G hd hf hc
  exact ⟨FrameEnergy.matrix_energy_bound X G hd P hP.isHermitian hc,
    equality_iff P hP.isHermitian X G hd hf hc⟩

end

end Isoholonomic.Frames.C1FrameEnergy
