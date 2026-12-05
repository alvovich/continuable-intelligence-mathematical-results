import Mathlib

set_option autoImplicit false

/-!
# The extremal inequality

A harmonic cubic form on `ℝ³` with value `1` at the north pole, where it is maximal, is described
by a quadratic form with values `1 / 2 + b cos (2 φ - κ)` and a cubic form with values
`c cos (3 φ - β)` on the equator. The bound by `1` along every meridian gives the hypothesis of
`extremal`; the conclusion is the bound of the norm.
-/

namespace HarmonicCubicFour

open Real

/-- The sharp bound along one meridian: if the binary form `x³ - 3 q x s² + r s³` is bounded by `1`
on the unit circle in absolute value, and `-1 / 2 < q`, then `r² ≤ (1 - q)² (1 + 2 q)`. -/
theorem meridian {q r : ℝ} (hq : -(1 / 2) < q)
    (H : ∀ x s : ℝ, x ^ 2 + s ^ 2 = 1 → x ^ 3 - 3 * q * x * s ^ 2 + r * s ^ 3 ≤ 1) :
    r ^ 2 ≤ (1 - q) ^ 2 * (1 + 2 * q) := by
  have h0 : 0 < 1 + 2 * q := by linarith
  have h1 : 0 < 1 + q := by linarith
  set σ := √(1 + 2 * q) with hσ
  have hσ2 : σ ^ 2 = 1 + 2 * q := sq_sqrt h0.le
  have hσ0 : 0 < σ := sqrt_pos.2 h0
  have hq2 : q = (σ ^ 2 - 1) / 2 := by linarith
  have circ : (-q / (1 + q)) ^ 2 + (σ / (1 + q)) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity), hσ2]
    ring
  have circ' : (-q / (1 + q)) ^ 2 + (-(σ / (1 + q))) ^ 2 = 1 := by rw [neg_sq, circ]
  have key : ∀ ε : ℝ, (-q / (1 + q)) ^ 3 - 3 * q * (-q / (1 + q)) * (σ / (1 + q)) ^ 2 +
      ε * (σ / (1 + q)) ^ 3 ≤ 1 → ε ≤ (1 - q) * σ := by
    intro ε h
    have e : (-q / (1 + q)) ^ 3 - 3 * q * (-q / (1 + q)) * (σ / (1 + q)) ^ 2 +
        ε * (σ / (1 + q)) ^ 3 =
        (-q ^ 3 + 3 * q ^ 2 * σ ^ 2 + ε * σ ^ 3) / (1 + q) ^ 3 := by
      field_simp
      ring
    rw [e, div_le_one (by positivity), hσ2] at h
    have h3 : σ ^ 3 * ε ≤ σ ^ 3 * ((1 - q) * σ) := by
      have e4 : σ ^ 3 * ((1 - q) * σ) = (1 - q) * (1 + 2 * q) ^ 2 := by
        rw [← hσ2]; ring
      rw [e4]
      nlinarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hr1 : r ≤ (1 - q) * σ := key r (H _ _ circ)
  have hr2 : -r ≤ (1 - q) * σ := by
    refine key (-r) ?_
    have := H _ _ circ'
    refine le_trans (le_of_eq ?_) this
    ring
  have : r ^ 2 ≤ ((1 - q) * σ) ^ 2 := sq_le_sq' (by linarith) hr1
  rwa [mul_pow, hσ2] at this

/-- Among three directions at mutual angle `2 π / 3` one has cosine at least `1 / 2`. -/
theorem exists_cos_ge (ω : ℝ) : ∃ k : ℕ, 1 / 2 ≤ cos (ω + k * (2 * π / 3)) := by
  by_contra hcon
  push Not at hcon
  have h0 := hcon 0
  have h1 := hcon 1
  have h2 := hcon 2
  have c1 : cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; norm_num
  have s1 : sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
  have c2 : cos (2 * (2 * π / 3)) = -1 / 2 := by rw [cos_two_mul, c1]; norm_num
  have s2 : sin (2 * (2 * π / 3)) = -(√3 / 2) := by rw [sin_two_mul, c1, s1]; ring
  have h3 : √3 ^ 2 = (3 : ℝ) := sq_sqrt (by norm_num)
  have hcs := sin_sq_add_cos_sq ω
  norm_num at h0 h1 h2
  rw [cos_add, c1, s1] at h1
  rw [cos_add, c2, s2] at h2
  have p1 : 0 < (1 / 2 - cos ω) * (1 / 2 - (cos ω * (-1 / 2) - sin ω * (√3 / 2))) :=
    mul_pos (by linarith) (by linarith)
  have p2 : 0 < (1 / 2 - cos ω) * (1 / 2 - (cos ω * (-1 / 2) - sin ω * (√3 / 2))) *
      (1 / 2 - (cos ω * (-1 / 2) - sin ω * (-(√3 / 2)))) := mul_pos p1 (by linarith)
  have e : (1 / 2 - cos ω) * (1 / 2 - (cos ω * (-1 / 2) - sin ω * (√3 / 2))) *
      (1 / 2 - (cos ω * (-1 / 2) - sin ω * (-(√3 / 2)))) =
      -(1 + (4 * cos ω ^ 3 - 3 * cos ω)) / 4 := by
    have hs : sin ω ^ 2 = 1 - cos ω ^ 2 := by linarith
    linear_combination (1 / 2 - cos ω) * (-(sin ω ^ 2) / 4) * h3 +
      (1 / 2 - cos ω) * (-(3 : ℝ) / 4) * hs
  rw [e, ← cos_three_mul] at p2
  linarith [neg_one_le_cos (3 * ω)]

/-- The extremal inequality with its equality case. -/
theorem extremal {b κ c β : ℝ} (hb : 0 ≤ b) (hb2 : b ≤ 1 / 2)
    (H : ∀ φ, (c * cos (3 * φ - β)) ^ 2 ≤
      (1 - (1 / 2 + b * cos (2 * φ - κ))) ^ 2 * (1 + 2 * (1 / 2 + b * cos (2 * φ - κ)))) :
    3 * b ^ 2 + 2 * c ^ 2 ≤ 1 ∧ (3 * b ^ 2 + 2 * c ^ 2 = 1 → b = 0 ∧ c ^ 2 = 1 / 2) := by
  rcases le_total b (2 / 5) with hcase | hcase
  · -- a direction where the cubic form is extremal and the quadratic form is large
    obtain ⟨k, hk⟩ := exists_cos_ge (2 * β / 3 - κ)
    have h := H ((β + k * π) / 3)
    have hcos : cos (k * π) ^ 2 = 1 := by
      rw [cos_nat_mul_pi, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [show 3 * ((β + k * π) / 3) - β = k * π by ring,
      show 2 * ((β + k * π) / 3) - κ = 2 * β / 3 - κ + k * (2 * π / 3) by ring, mul_pow,
      hcos, mul_one] at h
    have hle := cos_le_one (2 * β / 3 - κ + k * (2 * π / 3))
    generalize cos (2 * β / 3 - κ + k * (2 * π / 3)) = C at *
    obtain ⟨u, hu⟩ : ∃ u, u = b * C := ⟨_, rfl⟩
    rw [← hu] at h
    have hu1 : b / 2 ≤ u := by rw [hu]; nlinarith
    have hu2 : u ≤ b := by rw [hu]; nlinarith
    have h2 : 2 * c ^ 2 ≤ 1 - 3 * u + 4 * u ^ 3 := by linarith
    have h3 : 3 * (b / 2) - 4 * (b / 2) ^ 3 ≤ 3 * u - 4 * u ^ 3 := by
      have e : 3 * u - 4 * u ^ 3 - (3 * (b / 2) - 4 * (b / 2) ^ 3) =
          (u - b / 2) * (3 - 4 * (u ^ 2 + u * (b / 2) + (b / 2) ^ 2)) := by ring
      have : 0 ≤ (u - b / 2) * (3 - 4 * (u ^ 2 + u * (b / 2) + (b / 2) ^ 2)) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith
    have h4 : 3 * (b / 2) - 4 * (b / 2) ^ 3 - 3 * b ^ 2 = b * (3 / 2 - b ^ 2 / 2 - 3 * b) := by ring
    have h5 : b / 5 ≤ b * (3 / 2 - b ^ 2 / 2 - 3 * b) := by
      have : (1 : ℝ) / 5 ≤ 3 / 2 - b ^ 2 / 2 - 3 * b := by nlinarith
      nlinarith
    refine ⟨by linarith, fun heq => ?_⟩
    have hb0 : b = 0 := by linarith
    subst hb0
    exact ⟨rfl, by linarith⟩
  · -- two directions at angle `π / 12` from the axis of the quadratic form
    have h1 := H (κ / 2 + π / 12)
    have h2 := H (κ / 2 - π / 12)
    rw [show 3 * (κ / 2 + π / 12) - β = 3 * κ / 2 - β + π / 4 by ring,
      show 2 * (κ / 2 + π / 12) - κ = π / 6 by ring, cos_add, cos_pi_div_six, cos_pi_div_four,
      sin_pi_div_four] at h1
    rw [show 3 * (κ / 2 - π / 12) - β = 3 * κ / 2 - β - π / 4 by ring,
      show 2 * (κ / 2 - π / 12) - κ = -(π / 6) by ring, cos_neg, cos_sub, cos_pi_div_six,
      cos_pi_div_four, sin_pi_div_four] at h2
    have hcs := sin_sq_add_cos_sq (3 * κ / 2 - β)
    have hs2 : √2 ^ 2 = (2 : ℝ) := sq_sqrt (by norm_num)
    have hs3 : √3 ^ 2 = (3 : ℝ) := sq_sqrt (by norm_num)
    have hs30 : 0 ≤ √3 := sqrt_nonneg 3
    obtain ⟨x, hx⟩ : ∃ x, x = b * (√3 / 2) := ⟨_, rfl⟩
    rw [← hx] at h1 h2
    have hx2 : 4 * x ^ 2 = 3 * b ^ 2 := by rw [hx]; linear_combination b ^ 2 * hs3
    have hx0 : 0 ≤ x := by rw [hx]; positivity
    have hxl : 17 / 50 ≤ x := by nlinarith
    have hxu : x ≤ 11 / 25 := by nlinarith
    have hsum : (c * (cos (3 * κ / 2 - β) * (√2 / 2) - sin (3 * κ / 2 - β) * (√2 / 2))) ^ 2 +
        (c * (cos (3 * κ / 2 - β) * (√2 / 2) + sin (3 * κ / 2 - β) * (√2 / 2))) ^ 2 = c ^ 2 := by
      linear_combination (c ^ 2 / 2 * (sin (3 * κ / 2 - β) ^ 2 + cos (3 * κ / 2 - β) ^ 2)) * hs2 +
        c ^ 2 * hcs
    have hlt : 3 * b ^ 2 + 2 * c ^ 2 < 1 := by nlinarith
    exact ⟨hlt.le, fun heq => absurd heq hlt.ne⟩

end HarmonicCubicFour
