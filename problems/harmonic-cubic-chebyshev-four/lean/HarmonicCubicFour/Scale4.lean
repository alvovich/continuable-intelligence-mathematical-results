import HarmonicCubicFour.Geometry

set_option autoImplicit false

/-!
# Scaling to the unit sup norm, and the Lawson cubic in the coordinates of the planes
-/

namespace HarmonicCubicFour

open MvPolynomial Real

theorem supNorm_pos {p : MvPolynomial (Fin 4) ℝ} (hp0 : p ≠ 0) (hp : p.IsHomogeneous 3) :
    0 < supNorm p := by
  have h0 : 0 ≤ supNorm p :=
    (abs_nonneg _).trans (le_supNorm p (x := EuclideanSpace.single 0 1) (by simp))
  refine lt_of_le_of_ne h0 fun h => hp0 (eq_zero_of_val fun x => ?_)
  rcases eq_or_ne x 0 with rfl | hx
  · have := val_smul hp 0 (0 : Space 4)
    simpa using this
  · have h1 := le_supNorm p (x := ‖x‖⁻¹ • x) (norm_smul_inv_norm hx)
    rw [← h] at h1
    have h2 : val p (‖x‖⁻¹ • x) = 0 := abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _))
    rw [val_smul hp] at h2
    exact (mul_eq_zero.1 h2).resolve_left (by positivity)

/-- Every nonzero harmonic cubic is a multiple of one with the unit sup norm. -/
theorem exists_unit {p : MvPolynomial (Fin 4) ℝ} (hp0 : p ≠ 0) (hp : IsHarmonicCubic p) :
    ∃ (m : ℝ) (q : MvPolynomial (Fin 4) ℝ), m ≠ 0 ∧ IsHarmonicCubic q ∧ supNorm q = 1 ∧
      (∀ x, val p x = m * val q x) ∧ ratio p = 1 / meanSq q := by
  have hs := supNorm_pos hp0 hp.1
  have hq : IsHarmonicCubic (C (supNorm p)⁻¹ * p) := by
    constructor
    · simpa using (isHomogeneous_C (Fin 4) (supNorm p)⁻¹).mul hp.1
    · have h : laplacian (C (supNorm p)⁻¹ * p) = C (supNorm p)⁻¹ * laplacian p := by
        simp only [laplacian, pderiv_C_mul, Finset.mul_sum]
      rw [h, hp.2, mul_zero]
  have hval : ∀ x, val (C (supNorm p)⁻¹ * p) x = (supNorm p)⁻¹ * val p x := fun x => by
    simp [val]
  have hsup : supNorm (C (supNorm p)⁻¹ * p) = 1 := by
    rw [supNorm_of_val (LinearIsometryEquiv.refl ℝ _) hval, abs_inv, abs_of_pos hs,
      inv_mul_cancel₀ hs.ne']
  have hpq : ∀ x, val p x = supNorm p * val (C (supNorm p)⁻¹ * p) x := fun x => by
    rw [hval, mul_inv_cancel_left₀ hs.ne']
  refine ⟨supNorm p, C (supNorm p)⁻¹ * p, hs.ne', hq, hsup, hpq, ?_⟩
  rw [ratio_of_val4 hp.1 hq.1 hs.ne' (LinearIsometryEquiv.refl ℝ _) hpq, ratio, hsup, one_pow]

/-- The Lawson cubic in the coordinates of the planes. -/
theorem cub_lawson {c : ℕ → ℂ} (h2 : c 2 = 0) (h3 : c 3 = 0) (h4 : c 4 = 0) (h5 : c 5 = 0)
    (h6 : c 6 = 0) (x : Space 4) : cub 1 c (zc x) (oc x) = 3 / 2 * so * val lawson x := by
  rw [cub_eq_qv, zc_re, zc_im, oc_re, oc_im, val_lawson]
  simp only [qv, cubCoef, h2, h3, h4, h5, h6, Complex.zero_re, Complex.zero_im,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  linear_combination (so * (x 0 ^ 2 * x 2 - x 1 ^ 2 * x 2 - 2 * x 0 * x 1 * x 3)) * sz_sq

end HarmonicCubicFour
