import HarmonicCubicFour.Three

set_option autoImplicit false

/-!
# The mean of the square of a ternary cubic
-/

namespace HarmonicCubicFour

/-- The quadratic form of the mean square in three variables. -/
def msq3 (r : Fin 10 → ℝ) : ℝ :=
  15 * r 0 ^ 2 + 6 * r 0 * r 3 + 3 * r 1 ^ 2 + 6 * r 0 * r 5 + 3 * r 2 ^ 2 + 6 * r 1 * r 6 +
    3 * r 3 ^ 2 + 2 * r 1 * r 8 + 2 * r 2 * r 7 + 2 * r 3 * r 5 + r 4 ^ 2 + 6 * r 2 * r 9 +
    3 * r 5 ^ 2 + 15 * r 6 ^ 2 + 6 * r 6 * r 8 + 3 * r 7 ^ 2 + 6 * r 7 * r 9 + 3 * r 8 ^ 2 +
    15 * r 9 ^ 2

/-- The Gaussian integral of the square of a ternary cubic. -/
theorem hasG_cubic (r : Fin 10 → ℝ) :
    HasG (fun x => val (cubic r) x ^ 2) (mom 0 ^ 3 / 8 * msq3 r) := by
  have t0 := (hasG_mono 6 0 0).const_mul (r 0 ^ 2)
  have t1 := (hasG_mono 5 1 0).const_mul (2 * r 0 * r 1)
  have t2 := (hasG_mono 5 0 1).const_mul (2 * r 0 * r 2)
  have t3 := (hasG_mono 4 2 0).const_mul (2 * r 0 * r 3 + r 1 ^ 2)
  have t4 := (hasG_mono 4 1 1).const_mul (2 * r 0 * r 4 + 2 * r 1 * r 2)
  have t5 := (hasG_mono 4 0 2).const_mul (2 * r 0 * r 5 + r 2 ^ 2)
  have t6 := (hasG_mono 3 3 0).const_mul (2 * r 0 * r 6 + 2 * r 1 * r 3)
  have t7 := (hasG_mono 3 2 1).const_mul (2 * r 0 * r 7 + 2 * r 1 * r 4 + 2 * r 2 * r 3)
  have t8 := (hasG_mono 3 1 2).const_mul (2 * r 0 * r 8 + 2 * r 1 * r 5 + 2 * r 2 * r 4)
  have t9 := (hasG_mono 3 0 3).const_mul (2 * r 0 * r 9 + 2 * r 2 * r 5)
  have t10 := (hasG_mono 2 4 0).const_mul (2 * r 1 * r 6 + r 3 ^ 2)
  have t11 := (hasG_mono 2 3 1).const_mul (2 * r 1 * r 7 + 2 * r 2 * r 6 + 2 * r 3 * r 4)
  have t12 := (hasG_mono 2 2 2).const_mul (2 * r 1 * r 8 + 2 * r 2 * r 7 + 2 * r 3 * r 5 +
    r 4 ^ 2)
  have t13 := (hasG_mono 2 1 3).const_mul (2 * r 1 * r 9 + 2 * r 2 * r 8 + 2 * r 4 * r 5)
  have t14 := (hasG_mono 2 0 4).const_mul (2 * r 2 * r 9 + r 5 ^ 2)
  have t15 := (hasG_mono 1 5 0).const_mul (2 * r 3 * r 6)
  have t16 := (hasG_mono 1 4 1).const_mul (2 * r 3 * r 7 + 2 * r 4 * r 6)
  have t17 := (hasG_mono 1 3 2).const_mul (2 * r 3 * r 8 + 2 * r 4 * r 7 + 2 * r 5 * r 6)
  have t18 := (hasG_mono 1 2 3).const_mul (2 * r 3 * r 9 + 2 * r 4 * r 8 + 2 * r 5 * r 7)
  have t19 := (hasG_mono 1 1 4).const_mul (2 * r 4 * r 9 + 2 * r 5 * r 8)
  have t20 := (hasG_mono 1 0 5).const_mul (2 * r 5 * r 9)
  have t21 := (hasG_mono 0 6 0).const_mul (r 6 ^ 2)
  have t22 := (hasG_mono 0 5 1).const_mul (2 * r 6 * r 7)
  have t23 := (hasG_mono 0 4 2).const_mul (2 * r 6 * r 8 + r 7 ^ 2)
  have t24 := (hasG_mono 0 3 3).const_mul (2 * r 6 * r 9 + 2 * r 7 * r 8)
  have t25 := (hasG_mono 0 2 4).const_mul (2 * r 7 * r 9 + r 8 ^ 2)
  have t26 := (hasG_mono 0 1 5).const_mul (2 * r 8 * r 9)
  have t27 := (hasG_mono 0 0 6).const_mul (r 9 ^ 2)
  have s0 := t0
  have s1 := s0.add t1
  have s2 := s1.add t2
  have s3 := s2.add t3
  have s4 := s3.add t4
  have s5 := s4.add t5
  have s6 := s5.add t6
  have s7 := s6.add t7
  have s8 := s7.add t8
  have s9 := s8.add t9
  have s10 := s9.add t10
  have s11 := s10.add t11
  have s12 := s11.add t12
  have s13 := s12.add t13
  have s14 := s13.add t14
  have s15 := s14.add t15
  have s16 := s15.add t16
  have s17 := s16.add t17
  have s18 := s17.add t18
  have s19 := s18.add t19
  have s20 := s19.add t20
  have s21 := s20.add t21
  have s22 := s21.add t22
  have s23 := s22.add t23
  have s24 := s23.add t24
  have s25 := s24.add t25
  have s26 := s25.add t26
  have s27 := s26.add t27
  refine s27.congr (fun x => ?_) ?_
  · rw [val_cubic]
    ring
  · rw [mom_one, mom_two, mom_three, mom_four, mom_five, mom_six, msq3]
    ring

/-- The bound of the mean square of a harmonic ternary cubic that is at most one on the sphere. -/
theorem msq3_le {r : Fin 10 → ℝ} (hr : IsHarmonicCubic (cubic r))
    (H : ∀ x : Space 3, ‖x‖ = 1 → |val (cubic r) x| ≤ 1) : msq3 r ≤ 27 := by
  have hm : meanSq (cubic r) = msq3 r / 105 := meanSq_of_hasG hr.1 (hasG_cubic r)
  by_contra hcon
  push Not at hcon
  have hpos : 9 / 35 < meanSq (cubic r) := by rw [hm]; linarith
  have h0 : cubic r ≠ 0 := by
    intro h
    rw [h] at hpos
    simp [meanSq, val] at hpos
    linarith
  have h1 : 35 / 9 ≤ ratio (cubic r) := three.1.2 ⟨_, h0, hr, rfl⟩
  have h2 : supNorm (cubic r) ≤ 1 := supNorm_le H
  have h3 : 0 ≤ supNorm (cubic r) :=
    (abs_nonneg _).trans (le_supNorm (cubic r) (x := EuclideanSpace.single 0 1) (by simp))
  rw [ratio, le_div_iff₀ (by linarith)] at h1
  nlinarith

end HarmonicCubicFour
