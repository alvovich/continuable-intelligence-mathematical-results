import WignerDilation.OperatorProofs.Support.TorusMoments
import WignerDilation.OperatorProofs.Support.FrameEnergy

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Physical normal-motion energy of a frame on a torus -/

namespace WignerDilation.OperatorProofs.Support.TorusEnergy

open scoped BigOperators ComplexOrder
open MeasureTheory Matrix UnitAddTorus TorusFourier TorusMoments

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d N Q : Type*} [Fintype d] [Fintype N] [Fintype Q] [DecidableEq N]

/-- The original matrix normal-motion integral in one direction of the torus. -/
def energy (X G : Curve d N Q) : Matrix Q Q ℂ := fun i j =>
  ∫ x, ((value G x).conjTranspose *
    ((1 : Matrix N N ℂ) - value X x * (value X x).conjTranspose) * value G x) i j

/-- Total physical energy is the sum of the actual directional energy traces. -/
def totalEnergy (X : Curve d N Q) (G : d → Curve d N Q) : ℝ :=
  ∑ a, (energy X (G a)).trace.re

omit [Fintype d] [Fintype N] [Fintype Q] [DecidableEq N] in
/-- The actual derivative is recovered from the normalized one. -/
theorem derivative_value (G : Curve d N Q) (x : UnitAddTorus d) :
    value G x = (2 * Real.pi * Complex.I : ℂ) • value (normalizedDerivative G) x := by
  ext r i
  change G r i x = (2 * Real.pi * Complex.I : ℂ) *
    ((2 * Real.pi * Complex.I : ℂ)⁻¹ * G r i x)
  have hz : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul]

omit [Fintype d] [Fintype Q] [DecidableEq N] in
/-- Raw constant connections are equivalent to the normalized moment constraints. -/
theorem normalized_connection (X G : Curve d N Q) (P : Matrix Q Q ℂ)
    (hc : ∀ x, (value X x).conjTranspose * value G x = (2 * Real.pi * Complex.I : ℂ) • P) :
    ∀ x, (value X x).conjTranspose * value (normalizedDerivative G) x = P := by
  intro x
  have h := hc x
  rw [derivative_value G x, Matrix.mul_smul] at h
  have hz : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact (smul_right_injective _ hz) h

/-- Matrix Parseval moments and the physical normal-motion integral agree exactly. -/
theorem physical_energy_eq (X G : Curve d N Q) (P : Matrix Q Q ℂ) (hP : P.IsHermitian)
    (hc : ∀ x, (value X x).conjTranspose * value (normalizedDerivative G) x = P) :
    energy X G = (4 * Real.pi ^ 2 : ℝ) •
      (integratedGram (normalizedDerivative G) (normalizedDerivative G) - P * P) := by
  let H := normalizedDerivative G
  have hz : star (2 * Real.pi * Complex.I : ℂ) * (2 * Real.pi * Complex.I : ℂ) =
      ((4 * Real.pi ^ 2 : ℝ) : ℂ) := by
    simp only [star_mul, star_ofNat, RCLike.star_def, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    linear_combination -(4 * (Real.pi : ℂ) ^ 2) * Complex.I_sq
  have hb (x : UnitAddTorus d) :
      (value G x).conjTranspose *
        ((1 : Matrix N N ℂ) - value X x * (value X x).conjTranspose) * value G x =
        (4 * Real.pi ^ 2 : ℝ) • ((value H x).conjTranspose * value H x - P * P) := by
    rw [derivative_value G x, Matrix.conjTranspose_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz,
      FrameEnergy.normalized_integrand (value X x) (value H x) P hP (hc x)]
    rfl
  ext i j
  change (∫ x, _) = (4 * Real.pi ^ 2 : ℝ) • ((integratedGram H H) i j - (P * P) i j)
  simp_rw [hb, Matrix.smul_apply, Matrix.sub_apply]
  rw [integral_smul, integral_sub]
  · simp [integratedGram, value, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · change Integrable (fun x => ∑ r, star (H r i x) * H r j x)
    apply Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact continuous_finsetSum _ (fun r _ =>
      (map_continuous (H r i)).star.mul (map_continuous (H r j)))
  · exact integrable_const _

/-- The total spectral excess as one Hermitian matrix. -/
def excess (X : Curve d N Q) (G : d → Curve d N Q) : Matrix Q Q ℂ :=
  ∑ a, (integratedGram (normalizedDerivative (G a)) (normalizedDerivative (G a)) -
    integratedGram X (normalizedDerivative (G a)))

/-- The exact finite trace formula for the original physical energy. -/
theorem total_energy_eq (X : Curve d N Q) (G : d → Curve d N Q)
    (P : d → Matrix Q Q ℂ) (hP : ∀ a, (P a).IsHermitian)
    (hc : ∀ a x, (value X x).conjTranspose * value (normalizedDerivative (G a)) x = P a) :
    totalEnergy X G = (4 * Real.pi ^ 2) *
      ((∑ a, (P a - P a * P a).trace.re) + (excess X G).trace.re) := by
  simp only [totalEnergy, physical_energy_eq X _ _ (hP _) (hc _), excess,
    Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_sum, Complex.re_sum, Complex.sub_re,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, ← Finset.mul_sum]
  congr 1
  simp_rw [integratedGram_eq X _ _ (hc _)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

omit [Fintype Q] [DecidableEq N] in
/-- The actual excess matrix is positive for all continuously differentiable frames. -/
theorem excess_positive [Finite Q] [DecidableEq d]
    (X : Curve d N Q) (G : d → Curve d N Q) (hd : ∀ a, IsDerivative X (G a) a) :
    (excess X G).PosSemidef :=
  PositiveMoments.positive_hasSum _
    (fun n => (Matrix.posSemidef_conjTranspose_mul_self (coefficient X n)).smul
      (by exact_mod_cast LatticeCost.totalCost_nonneg n)) (hasSum_excess X G hd)

/-- Physical equality is exactly zero excess, with no unproved spectral assumptions. -/
theorem energy_equality_iff [DecidableEq d]
    (X : Curve d N Q) (G : d → Curve d N Q) (hd : ∀ a, IsDerivative X (G a) a)
    (P : d → Matrix Q Q ℂ) (hP : ∀ a, (P a).IsHermitian)
    (hc : ∀ a x, (value X x).conjTranspose * value (normalizedDerivative (G a)) x = P a) :
    totalEnergy X G = (4 * Real.pi ^ 2) * (∑ a, (P a - P a * P a).trace.re) ↔
      excess X G = 0 := by
  rw [total_energy_eq X G P hP hc]
  have hz : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  rw [mul_right_injective₀ hz |>.eq_iff, add_eq_left]
  exact PositiveMoments.zero_real_trace_iff _ (excess_positive X G hd)

end

end WignerDilation.OperatorProofs.Support.TorusEnergy
