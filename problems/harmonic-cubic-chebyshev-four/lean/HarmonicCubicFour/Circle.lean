import Mathlib

set_option autoImplicit false

/-!
# Trigonometric polynomials on the circle and averages over roots of unity
-/

namespace HarmonicCubicFour

open ComplexConjugate

/-- The frequencies. -/
def freq : Finset ℕ := {2, 3, 4, 5, 6}

/-- The trigonometric polynomial with the constant `a₀` and the coefficients `A k`. -/
noncomputable def trig (a₀ : ℝ) (A : ℕ → ℂ) (u : ℂ) : ℝ := a₀ + (∑ k ∈ freq, A k * u ^ k).re

/-- A trigonometric polynomial that is nonnegative on the unit circle. -/
def Nonneg (a₀ : ℝ) (A : ℕ → ℂ) : Prop := ∀ u : ℂ, ‖u‖ = 1 → 0 ≤ trig a₀ A u

/-- Sums over the powers of a root of unity. -/
theorem sum_pow {f : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ f) (m : ℕ) :
    ∑ j ∈ Finset.range f, (ζ ^ j) ^ m = if f ∣ m then (f : ℂ) else 0 := by
  have h1 : ∀ j, (ζ ^ j) ^ m = (ζ ^ m) ^ j := fun j => by rw [← pow_mul, ← pow_mul, mul_comm]
  simp only [h1]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd m).2 h]
    simp
  · have h2 : ζ ^ m ≠ 1 := fun h' => h ((hζ.pow_eq_one_iff_dvd m).1 h')
    have h3 := mul_neg_geom_sum (ζ ^ m) f
    rw [← pow_mul, mul_comm m f, pow_mul, hζ.pow_eq_one, one_pow, sub_self] at h3
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (Ne.symm h2))

/-- The average of the product of two trigonometric polynomials over the roots of unity. -/
theorem sum_trig_mul {f : ℕ} (hf : 0 < f) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ f) (a₀ b₀ : ℝ)
    (A B : ℕ → ℂ) : ∑ j ∈ Finset.range f, trig a₀ A (ζ ^ j) * trig b₀ B (ζ ^ j) =
      f * (a₀ * b₀ + a₀ * (∑ l ∈ freq, if f ∣ l then (B l).re else 0) +
        b₀ * (∑ k ∈ freq, if f ∣ k then (A k).re else 0) +
        1 / 2 * ∑ k ∈ freq, ∑ l ∈ freq, ((if f ∣ k + l then (A k * B l).re else 0) +
          if f ∣ k + l * (f - 1) then (A k * conj (B l)).re else 0)) := by
  have hconj : ∀ j : ℕ, conj (ζ ^ j) = (ζ ^ j) ^ (f - 1) := by
    intro j
    have h1 : ‖ζ ^ j‖ = 1 := by
      rw [norm_pow, hζ.norm'_eq_one hf.ne', one_pow]
    have h2 : (ζ ^ j) ^ f = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have h3 : ζ ^ j ≠ 0 := by
      intro h
      rw [h, norm_zero] at h1
      exact zero_ne_one h1
    have h4 : conj (ζ ^ j) * ζ ^ j = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h1]
      norm_num
    have h5 : (ζ ^ j) ^ (f - 1) * ζ ^ j = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hf, h2]
    exact mul_right_cancel₀ h3 (h4.trans h5.symm)
  have hone : ∀ C : ℕ → ℂ, ∑ j ∈ Finset.range f, (∑ k ∈ freq, C k * (ζ ^ j) ^ k).re =
      f * ∑ k ∈ freq, if f ∣ k then (C k).re else 0 := by
    intro C
    rw [← Complex.re_sum, Finset.sum_comm, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, sum_pow hζ]
    split_ifs
    · rw [mul_comm, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    · simp
  have htwo : ∑ j ∈ Finset.range f, (∑ k ∈ freq, A k * (ζ ^ j) ^ k).re *
      (∑ l ∈ freq, B l * (ζ ^ j) ^ l).re =
      f * (1 / 2 * ∑ k ∈ freq, ∑ l ∈ freq, ((if f ∣ k + l then (A k * B l).re else 0) +
        if f ∣ k + l * (f - 1) then (A k * conj (B l)).re else 0)) := by
    have hre : ∀ x y : ℂ, x.re * y.re = 1 / 2 * ((x * y).re + (x * conj y).re) := fun x y => by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hterm : ∀ j ∈ Finset.range f, (∑ k ∈ freq, A k * (ζ ^ j) ^ k).re *
        (∑ l ∈ freq, B l * (ζ ^ j) ^ l).re = 1 / 2 * ∑ k ∈ freq, ∑ l ∈ freq,
          ((A k * B l * (ζ ^ j) ^ (k + l)).re +
            (A k * conj (B l) * (ζ ^ j) ^ (k + l * (f - 1))).re) := by
      intro j _
      rw [hre, map_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, Complex.re_sum, Complex.re_sum,
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      have e1 : ((ζ ^ j) ^ (f - 1)) ^ l = (ζ ^ j) ^ (l * (f - 1)) := by
        rw [← pow_mul (ζ ^ j) (f - 1) l, mul_comm (f - 1) l]
      rw [map_mul, map_pow, hconj, e1, pow_add, pow_add]
      congr 2
      · ring
      · ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm, mul_left_comm,
      Finset.mul_sum (a := (f : ℝ))]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_add_distrib, ← Complex.re_sum, ← Complex.re_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_pow hζ, sum_pow hζ, mul_add]
    congr 1
    · split_ifs
      · rw [mul_comm, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
      · simp
    · split_ifs
      · rw [mul_comm, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
      · simp
  have hexp : ∀ j ∈ Finset.range f, trig a₀ A (ζ ^ j) * trig b₀ B (ζ ^ j) =
      a₀ * b₀ + a₀ * (∑ l ∈ freq, B l * (ζ ^ j) ^ l).re +
        b₀ * (∑ k ∈ freq, A k * (ζ ^ j) ^ k).re +
          (∑ k ∈ freq, A k * (ζ ^ j) ^ k).re * (∑ l ∈ freq, B l * (ζ ^ j) ^ l).re := by
    intro j _
    rw [trig, trig]
    ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.mul_sum, hone, hone, htwo]
  ring

/-- The average of the product of two nonnegative trigonometric polynomials. -/
theorem average_nonneg {f : ℕ} (hf : 0 < f) {a₀ b₀ : ℝ} {A B : ℕ → ℂ} (hA : Nonneg a₀ A)
    (hB : Nonneg b₀ B) : 0 ≤ a₀ * b₀ + a₀ * (∑ l ∈ freq, if f ∣ l then (B l).re else 0) +
      b₀ * (∑ k ∈ freq, if f ∣ k then (A k).re else 0) +
      1 / 2 * ∑ k ∈ freq, ∑ l ∈ freq, ((if f ∣ k + l then (A k * B l).re else 0) +
        if f ∣ k + l * (f - 1) then (A k * conj (B l)).re else 0) := by
  have hζ := Complex.isPrimitiveRoot_exp f hf.ne'
  have h1 := sum_trig_mul hf hζ a₀ b₀ A B
  have h2 : 0 ≤ ∑ j ∈ Finset.range f,
      trig a₀ A (Complex.exp (2 * Real.pi * Complex.I / f) ^ j) *
        trig b₀ B (Complex.exp (2 * Real.pi * Complex.I / f) ^ j) := by
    refine Finset.sum_nonneg fun j _ => ?_
    have h3 : ‖Complex.exp (2 * Real.pi * Complex.I / f) ^ j‖ = 1 := by
      rw [norm_pow, hζ.norm'_eq_one hf.ne', one_pow]
    exact mul_nonneg (hA _ h3) (hB _ h3)
  rw [h1] at h2
  exact nonneg_of_mul_nonneg_right h2 (by exact_mod_cast hf)

end HarmonicCubicFour
