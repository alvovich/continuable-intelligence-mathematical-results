import WignerDilation.OperatorProofs.Support.CircleFrames

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # The physical normal-motion integral and the sharp closed-frame energy bound -/

namespace WignerDilation.OperatorProofs.Support.FrameEnergy

open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory Matrix AddCircle CircleFrames

noncomputable section

variable {N Q : Type*} [Fintype N] [Fintype Q] [DecidableEq N]

/-- The actual energy of motion normal to the current frame, with no algebraic replacement
in its definition. The unit-circle Haar integral equals integration over the unit period. -/
def energy (X G : Curve N Q) : Matrix Q Q ℂ := fun i j =>
  ∫ s, ((value G s).conjTranspose * ((1 : Matrix N N ℂ) - value X s * (value X s).conjTranspose) *
    value G s) i j ∂haarAddCircle

omit [Fintype N] [Fintype Q] [DecidableEq N] in
/-- The raw derivative is exactly recovered from the normalized derivative. -/
theorem derivative_value (G : Curve N Q) (s : UnitAddCircle) :
    value G s = (2 * Real.pi * Complex.I : ℂ) • value (normalizedDerivative G) s := by
  ext r i
  change G r i s = (2 * Real.pi * Complex.I : ℂ) *
    ((2 * Real.pi * Complex.I : ℂ)⁻¹ * G r i s)
  have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

omit [Fintype Q] [DecidableEq N] in
/-- Constant raw connections imply the normalized connection used by the moment identities. -/
theorem normalized_connection (X G : Curve N Q) (P : Matrix Q Q ℂ)
    (hc : ∀ s, (value X s).conjTranspose * value G s =
      (2 * Real.pi * Complex.I : ℂ) • P) :
    ∀ s, (value X s).conjTranspose * value (normalizedDerivative G) s = P := by
  intro s
  have h := hc s
  rw [derivative_value G s, Matrix.mul_smul] at h
  have hz : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact (smul_right_injective _ hz) h

/-- The normal-motion integrand is the Gram energy minus the squared constant connection. -/
theorem normalized_integrand (X H : Matrix N Q ℂ) (P : Matrix Q Q ℂ)
    (hP : P.IsHermitian) (hc : X.conjTranspose * H = P) :
    H.conjTranspose * (1 - X * X.conjTranspose) * H = H.conjTranspose * H - P * P := by
  have hh : H.conjTranspose * X = P := by
    have h := congrArg Matrix.conjTranspose hc
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP.eq] using h
  calc
    _ = H.conjTranspose * H - (H.conjTranspose * X) * (X.conjTranspose * H) := by
      simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc]
    _ = _ := by rw [hc, hh]

/-- The physical and normalized energies are exactly related; this is the geometric bridge
needed before applying the moment inequality to moving frames. -/
theorem physical_energy_eq (X G : Curve N Q) (P : Matrix Q Q ℂ) (hP : P.IsHermitian)
    (hc : ∀ s, (value X s).conjTranspose * value (normalizedDerivative G) s = P) :
    energy X G = (4 * Real.pi ^ 2 : ℝ) • normalizedEnergy X G P := by
  let H := normalizedDerivative G
  have hz : star (2 * Real.pi * Complex.I : ℂ) * (2 * Real.pi * Complex.I : ℂ) =
      ((4 * Real.pi ^ 2 : ℝ) : ℂ) := by
    simp only [star_mul, star_ofNat, RCLike.star_def, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    linear_combination -(4 * (Real.pi : ℂ) ^ 2) * Complex.I_sq
  have hb (s : UnitAddCircle) :
      (value G s).conjTranspose *
        ((1 : Matrix N N ℂ) - value X s * (value X s).conjTranspose) * value G s =
      (4 * Real.pi ^ 2 : ℝ) • ((value H s).conjTranspose * value H s - P * P) := by
    rw [derivative_value G s, Matrix.conjTranspose_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hz, normalized_integrand (value X s) (value H s) P hP (hc s)]
    rfl
  ext i j
  change (∫ s, _ ∂haarAddCircle) = (4 * Real.pi ^ 2 : ℝ) •
    ((gramIntegral H H) i j - (P * P) i j)
  simp_rw [hb, Matrix.smul_apply, Matrix.sub_apply]
  rw [integral_smul, integral_sub]
  · simp [gramIntegral, MatrixFourier.integratedGram, value,
      Matrix.mul_apply, Matrix.conjTranspose_apply]
  · change Integrable (fun s => ∑ r, star (H r i s) * H r j s) haarAddCircle
    apply Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact continuous_finsetSum _ (fun r _ =>
      (map_continuous (H r i)).star.mul (map_continuous (H r j)))
  · exact integrable_const _

/-- The matrix energy inequality for actual differentiable periodic curves.
The original normalized-frame and positive-contraction hypotheses imply these weaker hypotheses. -/
theorem matrix_energy_bound (X G : Curve N Q) (hd : IsDerivative X G)
    (P : Matrix Q Q ℂ) (hP : P.IsHermitian)
    (hc : ∀ s, (value X s).conjTranspose * value G s =
      (2 * Real.pi * Complex.I : ℂ) • P) :
    (energy X G - (4 * Real.pi ^ 2 : ℝ) • (P - P * P)).PosSemidef := by
  have hconn := normalized_connection X G P hc
  rw [physical_energy_eq X G P hP hconn, ← smul_sub]
  exact (closed_frame_energy_bound X G hd P hconn).smul (by positivity)

end

end WignerDilation.OperatorProofs.Support.FrameEnergy
