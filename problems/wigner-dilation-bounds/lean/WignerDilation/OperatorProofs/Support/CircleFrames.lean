import WignerDilation.Support.CircleParseval
import WignerDilation.Support.MatrixFourier
import WignerDilation.Support.PositiveMoments

open WignerDilation.Support

/-! # Matrix energy of genuine differentiable periodic frames -/

namespace WignerDilation.OperatorProofs.Support.CircleFrames

open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory Matrix AddCircle

noncomputable section

variable {N Q : Type*} [Fintype N]

/-- A matrix curve presented by its continuous scalar entries. -/
abbrev Curve (N Q : Type*) := N → Q → C(UnitAddCircle, ℂ)

/-- Evaluation is the actual rectangular matrix. -/
def value (X : Curve N Q) (s : UnitAddCircle) : Matrix N Q ℂ := fun r i => X r i s

/-- The actual entrywise Fourier coefficient. -/
def coefficient (X : Curve N Q) (n : ℤ) : Matrix N Q ℂ :=
  fun r i => fourierCoeff (X r i) n

/-- The normalized derivative of the given curve, using the fixed unit period. -/
def normalizedDerivative (G : Curve N Q) : Curve N Q :=
  fun r i => CircleParseval.normalizedDerivative (G r i)

/-- The cross Gram integral. -/
def gramIntegral (X Y : Curve N Q) : Matrix Q Q ℂ :=
  MatrixFourier.integratedGram haarAddCircle (fun r i => X r i) (fun r i => Y r i)

/-- Entrywise differentiability is the actual real derivative of the periodic lift. -/
def IsDerivative (X G : Curve N Q) : Prop :=
  ∀ r i (s : ℝ), HasDerivAt (fun t : ℝ => X r i t) (G r i s) s

/-- Matrix Parseval for the actual frame coefficients. -/
theorem hasSum_gram (X Y : Curve N Q) :
    HasSum (fun n => (coefficient X n).conjTranspose * coefficient Y n)
      (gramIntegral X Y) := by
  exact MatrixFourier.hasSum_gram haarAddCircle (fun r i => X r i) (fun r i => Y r i)
    (coefficient X) (coefficient Y) (fun r i j => CircleParseval.hasSum_product (X r i) (Y r j))
    (fun r i j => ((map_continuous (X r i)).star.mul
      (map_continuous (Y r j))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))

omit [Fintype N] in
/-- Differentiation is converted to frequency multiplication by the proved analytic identity. -/
theorem derivative_coefficient (X G : Curve N Q) (hd : IsDerivative X G) (n : ℤ) :
    coefficient (normalizedDerivative G) n = (n : ℝ) • coefficient X n := by
  ext r i
  exact CircleParseval.normalizedDerivative_coefficient (X r i) (G r i) (hd r i) n

/-- The exact first Fourier moment is the connection integral. -/
theorem hasSum_first_moment (X G : Curve N Q) (hd : IsDerivative X G) :
    HasSum (fun (n : ℤ) => (n : ℝ) •
      ((coefficient X n).conjTranspose * coefficient X n))
      (gramIntegral X (normalizedDerivative G)) := by
  refine (hasSum_gram X (normalizedDerivative G)).congr_fun fun n => ?_
  rw [derivative_coefficient X G hd n, Matrix.mul_smul]

/-- The exact second Fourier moment is the normalized derivative energy. -/
theorem hasSum_second_moment (X G : Curve N Q) (hd : IsDerivative X G) :
    HasSum (fun (n : ℤ) => ((n : ℝ) ^ 2) •
      ((coefficient X n).conjTranspose * coefficient X n))
      (gramIntegral (normalizedDerivative G) (normalizedDerivative G)) := by
  refine (hasSum_gram (normalizedDerivative G) (normalizedDerivative G)).congr_fun fun n => ?_
  rw [derivative_coefficient X G hd n, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [star_trivial, pow_two]

/-- The matrix spectral gap for every actual continuously differentiable periodic curve. -/
theorem energy_gap_positive [Finite Q] (X G : Curve N Q) (hd : IsDerivative X G) :
    (gramIntegral (normalizedDerivative G) (normalizedDerivative G) -
      gramIntegral X (normalizedDerivative G)).PosSemidef := by
  exact PositiveMoments.moment_gap _ (fun _ => Matrix.posSemidef_conjTranspose_mul_self _)
    (hasSum_first_moment X G hd) (hasSum_second_moment X G hd)

/-- The Gram integral of a constant pointwise product is that product. -/
theorem gramIntegral_eq_of_pointwise (X Y : Curve N Q) (P : Matrix Q Q ℂ)
    (h : ∀ s, (value X s).conjTranspose * value Y s = P) : gramIntegral X Y = P := by
  ext i j
  change (∫ s, ∑ r, conj (X r i s) * Y r j s ∂haarAddCircle) = P i j
  have he (s : UnitAddCircle) : (∑ r, conj (X r i s) * Y r j s) = P i j := by
    simpa [value, Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun (h s) i) j
  simp_rw [he]
  simp

variable [Fintype Q]

/-- The normalized projected energy, equivalent below to the original normal-motion integral. -/
def normalizedEnergy (_X G : Curve N Q) (P : Matrix Q Q ℂ) : Matrix Q Q ℂ :=
  gramIntegral (normalizedDerivative G) (normalizedDerivative G) - P * P

/-- The exact matrix lower bound for any normalized constant connection.
Contraction of P is not needed for this inequality. -/
theorem closed_frame_energy_bound (X G : Curve N Q) (hd : IsDerivative X G)
    (P : Matrix Q Q ℂ)
    (hc : ∀ s, (value X s).conjTranspose * value (normalizedDerivative G) s = P) :
    (normalizedEnergy X G P - (P - P * P)).PosSemidef := by
  have he := energy_gap_positive X G hd
  rw [gramIntegral_eq_of_pointwise X (normalizedDerivative G) P hc] at he
  simpa only [normalizedEnergy, sub_sub_sub_cancel_right] using he

/-- Equality in the actual matrix energy forces and is forced by two literal Fourier modes. -/
theorem closed_frame_energy_equality (X G : Curve N Q) (hd : IsDerivative X G)
    (P : Matrix Q Q ℂ)
    (hc : ∀ s, (value X s).conjTranspose * value (normalizedDerivative G) s = P) :
    normalizedEnergy X G P = P - P * P ↔
      ∀ r i, X r i = CircleParseval.twoMode (coefficient X 0 r i) (coefficient X 1 r i) := by
  have he := PositiveMoments.moment_equality
    (fun n => (coefficient X n).conjTranspose * coefficient X n)
    (fun _ => Matrix.posSemidef_conjTranspose_mul_self _)
    (hasSum_first_moment X G hd) (hasSum_second_moment X G hd)
  rw [gramIntegral_eq_of_pointwise X (normalizedDerivative G) P hc] at he
  rw [normalizedEnergy, sub_left_inj, he]
  constructor
  · intro h r i
    apply (CircleParseval.binary_support_iff (X r i)).mp
    intro n h₀ h₁
    have hz : coefficient X n = 0 := by
      apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      rw [h n h₀ h₁]
      simp
    exact congrFun (congrFun hz r) i
  · intro h n h₀ h₁
    have hz : coefficient X n = 0 := by
      ext r i
      exact (CircleParseval.binary_support_iff (X r i)).mpr (h r i) n h₀ h₁
    rw [hz]
    simp

end

end WignerDilation.OperatorProofs.Support.CircleFrames
