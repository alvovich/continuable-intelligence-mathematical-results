import Isoholonomic.Frames.FrameEquality
import Isoholonomic.Frames.ProjectionCompletion

/-! # Smooth attaining frames from orthogonal Gram factors -/

namespace Isoholonomic.Frames.TwoModeFrames

open scoped ContDiff BigOperators ComplexConjugate ComplexOrder
open Matrix AddCircle CircleFrames

noncomputable section

variable {N Q : Type*}

/-- The actual two-frequency moving frame. -/
def curve (A B : Matrix N Q ℂ) : Curve N Q :=
  fun r i => CircleParseval.twoMode (A r i) (B r i)

/-- Its actual real derivative. -/
def derivative (B : Matrix N Q ℂ) : Curve N Q :=
  fun r i => (2 * Real.pi * Complex.I : ℂ) • (B r i • fourier 1)

/-- The attaining curve is smooth, rather than only a formal Fourier family. -/
theorem smooth (A B : Matrix N Q ℂ) (r : N) (i : Q) :
    ContDiff ℝ ∞ (fun t : ℝ => curve A B r i t) := by
  simp only [curve, CircleParseval.twoMode, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, smul_eq_mul, fourier_coe_apply]
  have hr : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  fun_prop

/-- Differentiating the constructed curve yields the claimed derivative. -/
theorem isDerivative (A B : Matrix N Q ℂ) : IsDerivative (curve A B) (derivative B) := by
  intro r i s
  have h := ((hasDerivAt_fourier 1 1 s).const_mul (B r i)).const_add (A r i)
  have he : (fun t : ℝ => curve A B r i t) =
      (fun t : ℝ => A r i + B r i * fourier 1 (t : UnitAddCircle)) := by
    ext t
    simp [curve, CircleParseval.twoMode]
  rw [he]
  have hv : derivative B r i (s : UnitAddCircle) =
      B r i * (2 * Real.pi * Complex.I * (1 : ℂ) / (1 : ℂ) *
        fourier 1 (s : UnitAddCircle)) := by
    simp only [derivative, ContinuousMap.smul_apply, smul_eq_mul, mul_one, div_one]
    ring
  rw [hv]
  simpa only [Int.cast_one, Complex.ofReal_one] using h

/-- Pointwise form of the attaining frame. -/
theorem value_curve (A B : Matrix N Q ℂ) (s : UnitAddCircle) :
    value (curve A B) s = A + fourier 1 s • B :=
  FrameEquality.value_twoMode _ A B (fun _ _ => rfl) s

/-- The normalized derivative is the upper frequency alone. -/
theorem value_normalizedDerivative (B : Matrix N Q ℂ) (s : UnitAddCircle) :
    value (normalizedDerivative (derivative B)) s = fourier 1 s • B := by
  ext r i
  change (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ((2 * Real.pi * Complex.I : ℂ) * (B r i * fourier 1 s)) = fourier 1 s * B r i
  have hz : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul, mul_comm]

/-- Unit modulus of the actual torus character. -/
theorem character_unit (s : UnitAddCircle) : star (fourier 1 s) * fourier 1 s = 1 := by
  rw [RCLike.star_def, ← fourier_neg, ← fourier_add]
  norm_num

variable [Fintype N] [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
/-- Orthogonal Gram factors give both frame normalization and the constant connection. -/
theorem frame_and_connection (P : Matrix Q Q ℂ) (A B : Matrix N Q ℂ)
    (hA : A.conjTranspose * A = 1 - P) (hB : B.conjTranspose * B = P)
    (hAB : A.conjTranspose * B = 0) :
    (∀ s, (value (curve A B) s).conjTranspose * value (curve A B) s = 1) ∧
    (∀ s, (value (curve A B) s).conjTranspose *
      value (normalizedDerivative (derivative B)) s = P) := by
  have hBA : B.conjTranspose * A = 0 := by
    have h := congrArg Matrix.conjTranspose hAB
    simpa using h
  constructor
  · intro s
    rw [value_curve, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hA, hB, hAB, hBA, character_unit]
    simp
  · intro s
    rw [value_curve, value_normalizedDerivative, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hAB, hB, character_unit]
    simp

omit [Fintype Q] in
/-- The original unnormalized derivative has connection 2πiP. -/
theorem raw_connection (P : Matrix Q Q ℂ) (A B : Matrix N Q ℂ)
    (hA : A.conjTranspose * A = 1 - P) (hB : B.conjTranspose * B = P)
    (hAB : A.conjTranspose * B = 0) :
    ∀ s, (value (curve A B) s).conjTranspose * value (derivative B) s =
      (2 * Real.pi * Complex.I : ℂ) • P := by
  intro s
  rw [FrameEnergy.derivative_value (derivative B) s, Matrix.mul_smul,
    (frame_and_connection P A B hA hB hAB).2 s]

variable [DecidableEq N]

/-- The constructed smooth frame attains the exact physical matrix energy. -/
theorem energy_attainment (P : Matrix Q Q ℂ) (hP : P.IsHermitian) (A B : Matrix N Q ℂ)
    (hA : A.conjTranspose * A = 1 - P) (hB : B.conjTranspose * B = P)
    (hAB : A.conjTranspose * B = 0) :
    FrameEnergy.energy (curve A B) (derivative B) =
      (4 * Real.pi ^ 2 : ℝ) • (P - P * P) := by
  apply (FrameEquality.physical_energy_equality _ _ (isDerivative A B) P hP
    (raw_connection P A B hA hB hAB)).mpr
  intro r i
  change CircleParseval.twoMode (A r i) (B r i) =
    CircleParseval.twoMode (fourierCoeff (curve A B r i) 0) (fourierCoeff (curve A B r i) 1)
  simp [curve, CircleParseval.twoMode_coefficient]

end

end Isoholonomic.Frames.TwoModeFrames
