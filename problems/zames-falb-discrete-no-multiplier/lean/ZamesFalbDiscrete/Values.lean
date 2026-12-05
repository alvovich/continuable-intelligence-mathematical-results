import ZamesFalbDiscrete.Duality
import ZamesFalbDiscrete.Sanity

set_option autoImplicit false

/-!
# Closed forms at the fifth roots of unity

With `u = 2π/5`, `cos u = (√5 - 1)/4` (from mathlib's `Real.cos_pi_div_five`) and
`sin² u = (10 + 2√5)/16`. The values of `G₁` at `e^{iu}` and `e^{2iu}` lie in
`ℚ(√5) + i sin u ℚ(√5)`; they were computed in exact rational arithmetic (not part of this
project) and are checked here by the kernel. The frequencies `2π/5`
and `4π/5` are those of arXiv:2210.14992v1, Section 4 (`N = 5`).

Since `5u = 2π`, `cos (u i)` and `sin (u i)` depend on `i % 5` only (`Int.emod`), which reduces the
condition for all integers to five residues.
-/

namespace ZamesFalbDiscrete

open Complex

/-- The frequency `u = 2π/5`. -/
noncomputable def angle : ℝ := 2 * Real.pi / 5

theorem sqrt5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem sqrt5_lo : (559 / 250 : ℝ) ≤ √5 := by
  nlinarith [Real.sqrt_nonneg 5, sqrt5_sq]

theorem sqrt5_hi : √5 ≤ (22361 / 10000 : ℝ) := by
  nlinarith [Real.sqrt_nonneg 5, sqrt5_sq]

theorem cos_angle : Real.cos angle = (√5 - 1) / 4 := by
  rw [angle, show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
    Real.cos_pi_div_five]
  linear_combination (1 / 8 : ℝ) * sqrt5_sq

theorem sin_angle_sq : Real.sin angle ^ 2 = (10 + 2 * √5) / 16 := by
  have h := Real.sin_sq_add_cos_sq angle
  rw [cos_angle] at h
  linear_combination h - (1 / 16 : ℝ) * sqrt5_sq

/-! ## Periodicity and the table of `cos (u m)`, `sin (u m)` -/

theorem trig_emod (i : ℤ) :
    Real.cos (angle * i) = Real.cos (angle * ((i % 5 : ℤ) : ℝ)) ∧
      Real.sin (angle * i) = Real.sin (angle * ((i % 5 : ℤ) : ℝ)) := by
  have hi : (i : ℝ) = ((i % 5 : ℤ) : ℝ) + ((i / 5 : ℤ) : ℝ) * 5 := by
    exact_mod_cast (by omega : i = i % 5 + i / 5 * 5)
  have e : angle * (i : ℝ) = angle * ((i % 5 : ℤ) : ℝ) + ((i / 5 : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hi, angle]
    ring
  rw [e]
  exact ⟨Real.cos_add_int_mul_two_pi _ _, Real.sin_add_int_mul_two_pi _ _⟩

theorem cos_two_angle : Real.cos (2 * angle) = 2 * ((√5 - 1) / 4) ^ 2 - 1 := by
  rw [Real.cos_two_mul, cos_angle]

theorem sin_two_angle : Real.sin (2 * angle) = 2 * Real.sin angle * ((√5 - 1) / 4) := by
  rw [Real.sin_two_mul, cos_angle]

theorem trig_zero {i : ℤ} (h : i % 5 = 0) :
    Real.cos (angle * i) = 1 ∧ Real.sin (angle * i) = 0 := by
  obtain ⟨hc, hs⟩ := trig_emod i
  rw [h] at hc hs
  simp [hc, hs]

theorem trig_one {i : ℤ} (h : i % 5 = 1) :
    Real.cos (angle * i) = (√5 - 1) / 4 ∧ Real.sin (angle * i) = Real.sin angle := by
  obtain ⟨hc, hs⟩ := trig_emod i
  rw [h] at hc hs
  simp only [Int.cast_one, mul_one] at hc hs
  exact ⟨hc.trans cos_angle, hs⟩

theorem trig_two {i : ℤ} (h : i % 5 = 2) :
    Real.cos (angle * i) = 2 * ((√5 - 1) / 4) ^ 2 - 1 ∧
      Real.sin (angle * i) = 2 * Real.sin angle * ((√5 - 1) / 4) := by
  obtain ⟨hc, hs⟩ := trig_emod i
  rw [h, show angle * ((2 : ℤ) : ℝ) = 2 * angle by push_cast; ring] at hc hs
  exact ⟨hc.trans cos_two_angle, hs.trans sin_two_angle⟩

theorem trig_three {i : ℤ} (h : i % 5 = 3) :
    Real.cos (angle * i) = 2 * ((√5 - 1) / 4) ^ 2 - 1 ∧
      Real.sin (angle * i) = -(2 * Real.sin angle * ((√5 - 1) / 4)) := by
  obtain ⟨hc, hs⟩ := trig_emod i
  rw [h, show angle * ((3 : ℤ) : ℝ) = 2 * Real.pi - 2 * angle by push_cast; rw [angle]; ring,
    ] at hc hs
  rw [Real.cos_two_pi_sub] at hc
  rw [Real.sin_two_pi_sub] at hs
  exact ⟨hc.trans cos_two_angle, hs.trans (by rw [sin_two_angle])⟩

theorem trig_four {i : ℤ} (h : i % 5 = 4) :
    Real.cos (angle * i) = (√5 - 1) / 4 ∧ Real.sin (angle * i) = -Real.sin angle := by
  obtain ⟨hc, hs⟩ := trig_emod i
  rw [h, show angle * ((4 : ℤ) : ℝ) = 2 * Real.pi - angle by push_cast; rw [angle]; ring,
    ] at hc hs
  rw [Real.cos_two_pi_sub] at hc
  rw [Real.sin_two_pi_sub] at hs
  exact ⟨hc.trans cos_angle, hs⟩

/-! ## Division in coordinates and the values of `G₁` -/

theorem div_mk {a b d e P Q : ℝ} (hde : (⟨d, e⟩ : ℂ) ≠ 0) (h1 : d * P - e * Q = a)
    (h2 : d * Q + e * P = b) : (⟨a, b⟩ : ℂ) / ⟨d, e⟩ = ⟨P, Q⟩ := by
  rw [div_eq_iff hde]
  apply Complex.ext
  · change a = P * d - Q * e
    linear_combination -h1
  · change b = P * e + Q * d
    linear_combination -h2

theorem exp_mk (x : ℝ) : exp (x * I) = ⟨Real.cos x, Real.sin x⟩ :=
  Complex.ext (by simp [exp_ofReal_mul_I_re]) (by simp [exp_ofReal_mul_I_im])

theorem num_mk (c s : ℝ) :
    (11 / 10 : ℂ) * ⟨c, s⟩ + 3 / 5 = ⟨11 / 10 * c + 3 / 5, 11 / 10 * s⟩ := by
  apply Complex.ext <;> simp

theorem den_mk (c s : ℝ) :
    (⟨c, s⟩ : ℂ) ^ 2 + 9 / 5 * ⟨c, s⟩ + 9 / 10 =
      ⟨c ^ 2 - s ^ 2 + 9 / 5 * c + 9 / 10, 2 * c * s + 9 / 5 * s⟩ := by
  apply Complex.ext
  · simp [pow_two]
  · simp [pow_two]
    ring

/-- `Re G₁(e^{iu})`. -/
noncomputable def P1 : ℝ := 20449 / 16564 - 5233 / 16564 * √5

/-- `Im G₁(e^{iu})`. -/
noncomputable def Q1 : ℝ := (-6821 / 4141 + 2544 / 4141 * √5) * Real.sin angle

/-- `Re G₁(e^{2iu})`. -/
noncomputable def P2 : ℝ := 20449 / 16564 + 5233 / 16564 * √5

/-- `Im G₁(e^{2iu})`. -/
noncomputable def Q2 : ℝ := (-5899 / 8282 - 4277 / 8282 * √5) * Real.sin angle

/-- `G₁(e^{iu}) = P1 + i Q1`. -/
theorem G1_angle : G1 (exp (angle * I)) = ⟨P1, Q1⟩ := by
  have hD := denom_ne_zero angle
  rw [exp_mk, den_mk] at hD
  rw [G1, exp_mk, num_mk, den_mk]
  apply div_mk hD
  · rw [cos_angle, P1, Q1]
    have hq := sqrt5_sq
    have hs := sin_angle_sq
    set s := Real.sin angle
    linear_combination ((-231751/1325120 : ℝ) + (-15409/265024 : ℝ) * √5) * hq +
      ((75101/82820 : ℝ) + (28231/82820 : ℝ) * √5 + (-1272/4141 : ℝ) * √5 * √5) * hs
  · rw [cos_angle, P1, Q1]
    have hq := sqrt5_sq
    have hs := sin_angle_sq
    set s := Real.sin angle
    linear_combination ((-45731/331280 : ℝ) * s + (159/4141 : ℝ) * √5 * s) * hq +
      ((6821/4141 : ℝ) * s + (-2544/4141 : ℝ) * √5 * s) * hs

/-- `G₁(e^{2iu}) = P2 + i Q2`. -/
theorem G1_two_angle : G1 (exp ((2 * angle : ℝ) * I)) = ⟨P2, Q2⟩ := by
  have hD := denom_ne_zero (2 * angle)
  rw [exp_mk, den_mk] at hD
  rw [G1, exp_mk, num_mk, den_mk]
  apply div_mk hD
  · rw [cos_two_angle, sin_two_angle, P2, Q2]
    have hq := sqrt5_sq
    have hs := sin_angle_sq
    set s := Real.sin angle
    linear_combination ((-286601/5300480 : ℝ) + (-148027/1060096 : ℝ) * √5 +
      (17957/1060096 : ℝ) * √5 * √5 + (13787/1060096 : ℝ) * √5 * √5 * √5) * hq +
      ((-6759/20705 : ℝ) + (238937/331280 : ℝ) * √5 + (-91353/331280 : ℝ) * √5 * √5 +
      (-12165/66256 : ℝ) * √5 * √5 * √5 + (4277/66256 : ℝ) * √5 * √5 * √5 * √5) * hs
  · rw [cos_two_angle, sin_two_angle, P2, Q2]
    have hq := sqrt5_sq
    have hs := sin_angle_sq
    set s := Real.sin angle
    linear_combination ((-299943/2650240 : ℝ) * s + (199261/2650240 : ℝ) * √5 * s +
      (40695/530048 : ℝ) * √5 * √5 * s + (-4277/530048 : ℝ) * √5 * √5 * √5 * s) * hq +
      ((5899/33128 : ℝ) * s + (-7521/33128 : ℝ) * √5 * s + (-2655/33128 : ℝ) * √5 * √5 * s +
      (4277/33128 : ℝ) * √5 * √5 * √5 * s) * hs

end ZamesFalbDiscrete
