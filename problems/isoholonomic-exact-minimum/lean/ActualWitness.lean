import WindowExtraction

/-! # Actual smooth periodic four-mode witness -/

namespace IsoholonomicVerification.FourMode

open Isoholonomic.Frames
open AddCircle CircleFrames Matrix MatrixTracePairing
open scoped ComplexConjugate ContDiff

noncomputable section

private def X : Curve (Fin 3) (Fin 2) := fun r i =>
  A r i • fourier (-1) + B r i • fourier 0 + C r i • fourier 1 + D r i • fourier 2

private def G : Curve (Fin 3) (Fin 2) := fun r i =>
  (2 * Real.pi * Complex.I : ℂ) •
    (-A r i • fourier (-1) + C r i • fourier 1 + (2 * D r i) • fourier 2)

private theorem derivative : IsDerivative X G := by
  intro r i t
  have h := (((hasDerivAt_fourier 1 (-1) t).const_mul (A r i)).add
      ((hasDerivAt_fourier 1 0 t).const_mul (B r i))).add
      ((hasDerivAt_fourier 1 1 t).const_mul (C r i))
  have hh := h.add ((hasDerivAt_fourier 1 2 t).const_mul (D r i))
  have hf : (fun t : ℝ => X r i t) =
      (fun t : ℝ => A r i * fourier (-1) (t : UnitAddCircle) +
        B r i * fourier 0 (t : UnitAddCircle) + C r i * fourier 1 (t : UnitAddCircle) +
        D r i * fourier 2 (t : UnitAddCircle)) := rfl
  rw [hf]
  have hg : G r i t =
      A r i * (2 * Real.pi * Complex.I * (-1 : ℤ) / (1 : ℝ) *
        fourier (-1) (t : UnitAddCircle)) +
      B r i * (2 * Real.pi * Complex.I * (0 : ℤ) / (1 : ℝ) *
        fourier 0 (t : UnitAddCircle)) +
      C r i * (2 * Real.pi * Complex.I * (1 : ℤ) / (1 : ℝ) *
        fourier 1 (t : UnitAddCircle)) +
      D r i * (2 * Real.pi * Complex.I * (2 : ℤ) / (1 : ℝ) *
        fourier 2 (t : UnitAddCircle)) := by
    simp only [G, ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul]
    norm_num
    ring
  rw [hg]
  exact hh

private theorem smooth (r : Fin 3) (i : Fin 2) : ContDiff ℝ ∞ (fun t : ℝ => X r i t) := by
  simp only [X, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, fourier_coe_apply]
  have hr : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  fun_prop

private theorem coefficient_X (j : ℤ) :
    coefficient X j = (if j = -1 then A else 0) + (if j = 0 then B else 0) +
      (if j = 1 then C else 0) + (if j = 2 then D else 0) := by
  ext r i
  change fourierCoeff (X r i) j = _
  simp only [X, ContinuousMap.coe_add, ContinuousMap.coe_smul]
  have hi (c : ℂ) (k : ℤ) : MeasureTheory.Integrable (c • ⇑(fourier k : C(UnitAddCircle, ℂ)))
      haarAddCircle := ((map_continuous (fourier k)).const_smul c).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [fourierCoeff.add (((hi _ _).add (hi _ _)).add (hi _ _)) (hi _ _),
    fourierCoeff.add ((hi _ _).add (hi _ _)) (hi _ _), fourierCoeff.add (hi _ _) (hi _ _)]
  simp only [Pi.add_apply, fourierCoeff.const_smul, fourierCoeff_fourier, smul_eq_mul]
  by_cases hneg : j = -1 <;> by_cases h₀ : j = 0 <;> by_cases h₁ : j = 1 <;>
    by_cases h₂ : j = 2 <;> simp [hneg, h₀, h₁, h₂]

private theorem support_X :
    ∀ j ∉ ({-1, 0, 1, 2} : Finset ℤ), coefficient X j = 0 := by
  intro j hj
  simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
    (show coefficient X j = 0 by
      simp [coefficient_X, show j ≠ -1 by aesop, show j ≠ 0 by aesop,
        show j ≠ 1 by aesop, show j ≠ 2 by aesop])

private theorem frame_value (t : UnitAddCircle) :
    value X t = fourier (-1) t • A + B + fourier 1 t • C + fourier 2 t • D := by
  ext r i
  simp [X, value, smul_eq_mul, mul_comm]

private theorem normalized_derivative_value (t : UnitAddCircle) :
    value (normalizedDerivative G) t =
      -fourier (-1) t • A + fourier 1 t • C + (2 * fourier 2 t) • D := by
  ext r i
  change (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ((2 * Real.pi * Complex.I : ℂ) *
      (-A r i * fourier (-1) t + C r i * fourier 1 t + 2 * D r i * fourier 2 t)) = _
  have hz : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem pointwise (t : UnitAddCircle) :
    (value X t)ᴴ * value X t = 1 ∧
      (value X t)ᴴ * value (normalizedDerivative G) t = (1 / 2 : ℂ) • 1 := by
  let z : ℂ := fourier 1 t
  let w : ℂ := fourier (-1) t
  have hz : conj z = w := by
    exact (fourier_neg (T := 1) (n := 1) (x := t)).symm
  have hzw : w * z = 1 := by
    rw [← hz]
    exact TwoModeFrames.character_unit t
  have hw : conj w = z := by rw [← hz, Complex.conj_conj]
  have htwo : fourier 2 t = z ^ 2 := by
    unfold z
    rw [pow_two, ← fourier_add]
    norm_num
  rw [frame_value, normalized_derivative_value, htwo]
  change (w • A + B + z • C + z^2 • D)ᴴ * (w • A + B + z • C + z^2 • D) = 1 ∧
    (w • A + B + z • C + z^2 • D)ᴴ * (-w • A + z • C + (2 * z^2) • D) =
      (1 / 2 : ℂ) • 1
  exact witness_pointwise z w hz hw hzw

/-- The explicit periodic frame is smooth, normalized, has constant connection
`I/2`, and has Fourier support contained in `{-1,0,1,2}`. -/
theorem exists_four_mode_frame :
    ∃ X G : Curve (Fin 3) (Fin 2),
      ClosedFrameEnergy.SmoothFrame ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) X G ∧
        ∀ j ∉ ({-1, 0, 1, 2} : Finset ℤ), coefficient X j = 0 := by
  refine ⟨X, G, ⟨smooth, derivative, fun t => (pointwise t).1, ?_⟩, support_X⟩
  intro t
  rw [FrameEnergy.derivative_value G t, Matrix.mul_smul, (pointwise t).2]

end

end IsoholonomicVerification.FourMode
