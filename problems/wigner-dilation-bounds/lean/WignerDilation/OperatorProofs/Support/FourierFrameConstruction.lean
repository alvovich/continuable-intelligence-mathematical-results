import WignerDilation.Support.TorusPhases
import WignerDilation.OperatorProofs.Support.TorusMoments

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Smooth finite-frequency realization of positive matrix moments -/

namespace WignerDilation.OperatorProofs.Support.FourierFrameConstruction

open scoped BigOperators ComplexOrder ContDiff
open Matrix UnitAddTorus TorusFourier TorusMoments

noncomputable section

variable {d γ Q : Type*} [Fintype d] [DecidableEq d]
  (r : γ → ℕ) (n : γ → d → ℤ) (C : (b : γ) → Matrix (Fin (r b)) Q ℂ)

/-- Distinct frequency blocks are placed in orthogonal external coordinates. -/
def curve : Curve d (Σ b, Fin (r b)) Q := fun p i => C p.1 p.2 i • mFourier (n p.1)

/-- The actual a-th partial derivative of the finite Fourier construction. -/
def derivative (a : d) : Curve d (Σ b, Fin (r b)) Q :=
  fun p i => (2 * Real.pi * Complex.I * (n p.1 a) : ℂ) • curve r n C p i

/-- Scalar weights on the row blocks describe all Gram moment identities at once. -/
def weighted (u : γ → ℂ) : Curve d (Σ b, Fin (r b)) Q :=
  fun p i => u p.1 • curve r n C p i

omit [DecidableEq d] in
/-- Every entry is C∞ as a function of all real torus coordinates. -/
theorem smooth (p : Σ b, Fin (r b)) (i : Q) :
    ContDiff ℝ ∞ (fun t : d → ℝ => curve r n C p i (fun a => (t a : UnitAddCircle))) := by
  simpa only [curve, ContinuousMap.smul_apply] using
    (TorusPhases.smooth (n p.1)).const_smul (C p.1 p.2 i)

/-- The finite Fourier construction has the declared actual partial derivatives. -/
theorem isDerivative (a : d) : IsDerivative (curve r n C) (derivative r n C a) a := by
  intro p i x s
  have h := (TorusPhases.hasDerivAt_phase (n p.1) a x s).const_mul (C p.1 p.2 i)
  change HasDerivAt (fun t : ℝ => C p.1 p.2 i * mFourier (n p.1)
    (x + TorusDifferentiation.shift a (t : UnitAddCircle))) _ s
  have he : derivative r n C a p i (x + TorusDifferentiation.shift a (s : UnitAddCircle)) =
      C p.1 p.2 i * ((2 * Real.pi * Complex.I * (n p.1 a) : ℂ) *
        mFourier (n p.1) (x + TorusDifferentiation.shift a (s : UnitAddCircle))) := by
    simp only [derivative, curve, ContinuousMap.smul_apply, smul_eq_mul]
    ring
  rw [he]
  exact h

omit [DecidableEq d] in
/-- Normalized derivatives are the frequency-weighted blocks. -/
theorem normalizedDerivative_eq (a : d) :
    normalizedDerivative (derivative r n C a) = weighted r n C (fun b => (n b a : ℂ)) := by
  funext p i
  apply ContinuousMap.ext
  intro x
  change (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ((2 * Real.pi * Complex.I * (n p.1 a) : ℂ) * curve r n C p i x) =
    (n p.1 a : ℂ) * curve r n C p i x
  have hz : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp

variable [Fintype γ]

omit [DecidableEq d] in
/-- The exact pointwise Gram matrix of any two weighted phase families.
This single identity supplies normalization, first moments, and second moments. -/
theorem weighted_gram (u v : γ → ℂ) (x : UnitAddTorus d) :
    (value (weighted r n C u) x).conjTranspose * value (weighted r n C v) x =
      ∑ b, (star (u b) * v b) • ((C b).conjTranspose * C b) := by
  ext i j
  change (∑ p : Σ b, Fin (r b),
    star (u p.1 * (C p.1 p.2 i * mFourier (n p.1) x)) *
      (v p.1 * (C p.1 p.2 j * mFourier (n p.1) x))) = _
  rw [Fintype.sum_sigma, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro b _
  change (∑ k, _) = (star (u b) * v b) * (∑ k, star (C b k i) * C b k j)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = (star (u b) * v b) * (star (mFourier (n b) x) * mFourier (n b) x) *
        (star (C b k i) * C b k j) := by simp only [star_mul]; ring
    _ = _ := by rw [TorusPhases.character_unit, mul_one]

omit [DecidableEq d] [Fintype γ] in
/-- Unit block weights recover the original moving frame. -/
theorem weighted_one : weighted r n C (fun _ => 1) = curve r n C := by
  funext p i
  simp [weighted]

omit [DecidableEq d] in
/-- Positive Fourier weights summing to one produce a pointwise normalized frame. -/
theorem frame_normalization [DecidableEq Q]
    (h : (∑ b, (C b).conjTranspose * C b) = 1) :
    ∀ x, (value (curve r n C) x).conjTranspose * value (curve r n C) x = 1 := by
  intro x
  have he := weighted_gram r n C (fun _ => 1) (fun _ => 1) x
  simpa only [weighted_one, star_one, one_mul, one_smul, h] using he

omit [DecidableEq d] in
/-- The connection is exactly the first prescribed positive Fourier moment. -/
theorem normalized_connection (a : d) (x : UnitAddTorus d) :
    (value (curve r n C) x).conjTranspose *
      value (normalizedDerivative (derivative r n C a)) x =
      ∑ b, (n b a : ℝ) • ((C b).conjTranspose * C b) := by
  rw [normalizedDerivative_eq]
  have he := weighted_gram r n C (fun _ => 1) (fun b => (n b a : ℂ)) x
  simp only [weighted_one, star_one, one_mul] at he
  convert he using 1
  apply Finset.sum_congr rfl
  intro b _
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul]

omit [DecidableEq d] in
/-- The derivative Gram is exactly the second positive Fourier moment. -/
theorem normalized_second_moment (a : d) (x : UnitAddTorus d) :
    (value (normalizedDerivative (derivative r n C a)) x).conjTranspose *
      value (normalizedDerivative (derivative r n C a)) x =
      ∑ b, ((n b a : ℝ) ^ 2) • ((C b).conjTranspose * C b) := by
  rw [normalizedDerivative_eq]
  have he := weighted_gram r n C (fun b => (n b a : ℂ)) (fun b => (n b a : ℂ)) x
  convert he using 1
  apply Finset.sum_congr rfl
  intro b _
  ext i j
  simp [Matrix.smul_apply, star_intCast, ← pow_two, Complex.real_smul]

end

end WignerDilation.OperatorProofs.Support.FourierFrameConstruction
