import Isoholonomic.Frames.FrameEnergy

/-! # Exact two-mode frame equality and its orthogonal Gram constraints -/

namespace Isoholonomic.Frames.FrameEquality

open scoped BigOperators ComplexConjugate ComplexOrder
open Matrix AddCircle CircleFrames

noncomputable section

variable {N Q : Type*} [Fintype N] [Fintype Q] [DecidableEq N] [DecidableEq Q]

omit [DecidableEq Q] in
/-- Equality in physical energy is exactly the two-frequency condition on the original curve. -/
theorem physical_energy_equality (X G : Curve N Q) (hd : IsDerivative X G)
    (P : Matrix Q Q ℂ) (hP : P.IsHermitian)
    (hc : ∀ s, (value X s).conjTranspose * value G s =
      (2 * Real.pi * Complex.I : ℂ) • P) :
    FrameEnergy.energy X G = (4 * Real.pi ^ 2 : ℝ) • (P - P * P) ↔
      ∀ r i, X r i = CircleParseval.twoMode (coefficient X 0 r i) (coefficient X 1 r i) := by
  have hconn := FrameEnergy.normalized_connection X G P hc
  rw [FrameEnergy.physical_energy_eq X G P hP hconn]
  have hscale : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  rw [(smul_right_injective _ hscale).eq_iff]
  exact closed_frame_energy_equality X G hd P hconn

omit [Fintype N] [Fintype Q] [DecidableEq N] [DecidableEq Q] in
/-- The derivative of a two-mode curve is forced by genuine differentiation. -/
theorem normalizedDerivative_twoMode (X G : Curve N Q) (hd : IsDerivative X G)
    (A B : Matrix N Q ℂ) (hX : ∀ r i, X r i = CircleParseval.twoMode (A r i) (B r i)) :
    ∀ r i, normalizedDerivative G r i = CircleParseval.twoMode 0 (B r i) := by
  intro r i
  apply CircleParseval.coefficient_ext
  intro n
  change fourierCoeff (CircleParseval.normalizedDerivative (G r i)) n = _
  rw [CircleParseval.normalizedDerivative_coefficient (X r i) (G r i) (hd r i),
    hX, CircleParseval.twoMode_coefficient, CircleParseval.twoMode_coefficient]
  by_cases h₀ : n = 0
  · simp [h₀]
  by_cases h₁ : n = 1
  · simp [h₁]
  simp [h₀, h₁]

omit [Fintype N] [Fintype Q] [DecidableEq N] [DecidableEq Q] in
/-- Evaluation of the two-frequency formula is the usual Fourier polynomial. -/
theorem value_twoMode (X : Curve N Q) (A B : Matrix N Q ℂ)
    (hX : ∀ r i, X r i = CircleParseval.twoMode (A r i) (B r i)) (s : UnitAddCircle) :
    value X s = A + fourier 1 s • B := by
  ext r i
  simp [value, hX, CircleParseval.twoMode, mul_comm]

omit [Fintype Q] [DecidableEq N] [DecidableEq Q] in
/-- The first moment of a binary-supported curve is the Gram of its upper mode. -/
theorem first_moment_twoMode (X G : Curve N Q) (hd : IsDerivative X G)
    (A B : Matrix N Q ℂ) (hX : ∀ r i, X r i = CircleParseval.twoMode (A r i) (B r i)) :
    gramIntegral X (normalizedDerivative G) = B.conjTranspose * B := by
  have h₁ : coefficient X 1 = B := by
    ext r i
    change fourierCoeff (X r i) 1 = B r i
    rw [hX, CircleParseval.twoMode_coefficient]
    simp
  have hz (n : ℤ) (hn : n ≠ 1) : (n : ℝ) •
      ((coefficient X n).conjTranspose * coefficient X n) = 0 := by
    by_cases h₀ : n = 0
    · simp [h₀]
    have he : coefficient X n = 0 := by
      ext r i
      change fourierCoeff (X r i) n = 0
      rw [hX, CircleParseval.twoMode_coefficient]
      simp [h₀, hn]
    simp [he]
  have hh : HasSum (fun (n : ℤ) => (n : ℝ) •
      ((coefficient X n).conjTranspose * coefficient X n)) (B.conjTranspose * B) := by
    convert hasSum_single 1 hz using 1
    simp [h₁]
  exact (hasSum_first_moment X G hd).unique hh

omit [Fintype Q] [DecidableEq N] in
/-- The two-mode equality case of a normalized frame has exactly the three Gram constraints. -/
theorem twoMode_gram_constraints (X G : Curve N Q) (hd : IsDerivative X G)
    (A B : Matrix N Q ℂ) (hX : ∀ r i, X r i = CircleParseval.twoMode (A r i) (B r i))
    (P : Matrix Q Q ℂ)
    (hframe : ∀ s, (value X s).conjTranspose * value X s = 1)
    (hc : ∀ s, (value X s).conjTranspose * value (normalizedDerivative G) s = P) :
    A.conjTranspose * A = 1 - P ∧ B.conjTranspose * B = P ∧ A.conjTranspose * B = 0 := by
  have hBB : B.conjTranspose * B = P := by
    rw [← first_moment_twoMode X G hd A B hX]
    exact gramIntegral_eq_of_pointwise X (normalizedDerivative G) P hc
  have hzero : value X 0 = A + B := by simpa using value_twoMode X A B hX 0
  have hdzero : value (normalizedDerivative G) 0 = B := by
    simpa using value_twoMode (normalizedDerivative G) 0 B
      (normalizedDerivative_twoMode X G hd A B hX) 0
  have hAB : A.conjTranspose * B = 0 := by
    have he := hc 0
    rw [hzero, hdzero, Matrix.conjTranspose_add, Matrix.add_mul, hBB] at he
    exact add_right_cancel (show A.conjTranspose * B + P = 0 + P by simpa using he)
  have hBA : B.conjTranspose * A = 0 := by
    have he := congrArg Matrix.conjTranspose hAB
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using he
  have hAA : A.conjTranspose * A = 1 - P := by
    have he := hframe 0
    rw [hzero, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, hAB, hBA, hBB, add_zero, zero_add] at he
    exact eq_sub_iff_add_eq.mpr he
  exact ⟨hAA, hBB, hAB⟩

end

end Isoholonomic.Frames.FrameEquality
