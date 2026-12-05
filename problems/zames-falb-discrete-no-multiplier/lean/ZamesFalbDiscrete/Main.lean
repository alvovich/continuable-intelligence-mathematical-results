import ZamesFalbDiscrete.Values

set_option autoImplicit false

/-!
# No O'Shea-Zames-Falb multiplier for `G₁` at `κ = 2`

The certificate: frequencies `u = 2π/5` and `2u = 4π/5`, rational weights `21/25` and `4/25`.
With `Gt = G₁ - 1/2`, `W(i) = (21/25) Re (Gt(e^{iu}) e^{-iui}) + (4/25) Re (Gt(e^{2iu}) e^{-2iui})`
depends on `i % 5` only, and in `ℚ(√5)`

* `W(0) = 12167/16564 - (88961/414100) √5 > 0`,
* `W(0) - W(1) = 64885/33128 - (85221/165640) √5 > 0`,
* `W(0) - W(2) = -8105/33128 + (112931/828200) √5 > 0`,
* `W(0) - W(3) = 42775/33128 - (350897/828200) √5 > 0`,
* `W(0) - W(4) = 22115/33128 - (225539/828200) √5 > 0`,

each checked with `559/250 ≤ √5 ≤ 22361/10000`. The weight `21/25` rationalizes the floating
optimum `0.8394` of a floating-point maximisation over the weights (not part of this project); the
maximisation found the certificate, the kernel checks it in exact arithmetic.
-/

namespace ZamesFalbDiscrete

open Complex

/-- The two frequencies `2π/5`, `4π/5`. -/
noncomputable def freqs : Fin 2 → ℝ := ![angle, 2 * angle]

/-- The rational weights. -/
noncomputable def weights : Fin 2 → ℝ := ![21 / 25, 4 / 25]

theorem re_shift (g : ℂ) (x : ℝ) (i : ℤ) :
    (g * exp (-(x * i * I))).re = g.re * Real.cos (x * i) + g.im * Real.sin (x * i) := by
  have e : -((x : ℂ) * (i : ℂ) * I) = ((-(x * i) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [e, mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  ring

theorem shifted_angle : shifted G1 2 angle = ⟨P1 - 1 / 2, Q1⟩ := by
  rw [shifted, G1_angle]
  apply Complex.ext <;> simp

theorem shifted_two_angle : shifted G1 2 (2 * angle) = ⟨P2 - 1 / 2, Q2⟩ := by
  rw [shifted, G1_two_angle]
  apply Complex.ext <;> simp

/-- `W(i)` in terms of `cos (u i)`, `sin (u i)`, `cos (u (2i))`, `sin (u (2i))`. -/
theorem weighted_eq (i : ℤ) :
    ZamesFalbFrequencies.weighted (shifted G1 2) freqs weights i =
      21 / 25 * ((P1 - 1 / 2) * Real.cos (angle * i) + Q1 * Real.sin (angle * i)) +
      4 / 25 * ((P2 - 1 / 2) * Real.cos (angle * ((2 * i : ℤ) : ℝ)) +
        Q2 * Real.sin (angle * ((2 * i : ℤ) : ℝ))) := by
  rw [ZamesFalbFrequencies.weighted, Fin.sum_univ_two]
  simp only [freqs, weights, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [re_shift, re_shift, shifted_angle, shifted_two_angle,
    show 2 * angle * (i : ℝ) = angle * ((2 * i : ℤ) : ℝ) by push_cast; ring]

theorem weighted_zero :
    ZamesFalbFrequencies.weighted (shifted G1 2) freqs weights 0 =
      21 / 25 * (P1 - 1 / 2) + 4 / 25 * (P2 - 1 / 2) := by
  rw [weighted_eq, (trig_zero (i := 0) (by norm_num)).1, (trig_zero (i := 0) (by norm_num)).2,
    (trig_zero (i := 2 * 0) (by norm_num)).1, (trig_zero (i := 2 * 0) (by norm_num)).2]
  ring

/-- `W(0) ≥ 0`. -/
theorem cert_zero : 0 ≤ ZamesFalbFrequencies.weighted (shifted G1 2) freqs weights 0 := by
  rw [weighted_zero, P1, P2]
  have hqhi := sqrt5_hi
  linear_combination (88961/414100 : ℝ) * hqhi

/-- `W(i) ≤ W(0)` for every integer `i` (five residues modulo `5`). -/
theorem cert_le (i : ℤ) : ZamesFalbFrequencies.weighted (shifted G1 2) freqs weights i ≤
    ZamesFalbFrequencies.weighted (shifted G1 2) freqs weights 0 := by
  rw [weighted_zero, weighted_eq]
  have hq := sqrt5_sq
  have hs := sin_angle_sq
  have hqlo := sqrt5_lo
  have hqhi := sqrt5_hi
  rcases (by omega : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4) with
    h | h | h | h | h
  · rw [(trig_zero h).1, (trig_zero h).2, (trig_zero (i := 2 * i) (by omega)).1,
      (trig_zero (i := 2 * i) (by omega)).2]
    linear_combination
  · rw [(trig_one h).1, (trig_one h).2, (trig_two (i := 2 * i) (by omega)).1,
      (trig_two (i := 2 * i) (by omega)).2, P1, Q1, P2, Q2]
    set s := Real.sin angle
    linear_combination ((-45657/1656400 : ℝ) + (239/207050 : ℝ) * √5) * hq +
      ((-137342/103525 : ℝ) + (51802/103525 : ℝ) * √5 + (-4277/103525 : ℝ) * √5 * √5) * hs +
      (85221/165640 : ℝ) * hqhi
  · rw [(trig_two h).1, (trig_two h).2, (trig_four (i := 2 * i) (by omega)).1,
      (trig_four (i := 2 * i) (by omega)).2, P1, Q1, P2, Q2]
    set s := Real.sin angle
    linear_combination ((692283/3312800 : ℝ) + (-609/662560 : ℝ) * √5) * hq +
      ((166837/207050 : ℝ) + (-179557/207050 : ℝ) * √5 + (26712/103525 : ℝ) * √5 * √5) * hs +
      (112931/828200 : ℝ) * hqlo
  · rw [(trig_three h).1, (trig_three h).2, (trig_one (i := 2 * i) (by omega)).1,
      (trig_one (i := 2 * i) (by omega)).2, P1, Q1, P2, Q2]
    set s := Real.sin angle
    linear_combination ((342031/3312800 : ℝ) + (-216741/3312800 : ℝ) * √5) * hq +
      ((-166837/207050 : ℝ) + (179557/207050 : ℝ) * √5 + (-26712/103525 : ℝ) * √5 * √5) * hs +
      (350897/828200 : ℝ) * hqhi
  · rw [(trig_four h).1, (trig_four h).2, (trig_three (i := 2 * i) (by omega)).1,
      (trig_three (i := 2 * i) (by omega)).2, P1, Q1, P2, Q2]
    set s := Real.sin angle
    linear_combination ((-6693/66256 : ℝ) + (951/82820 : ℝ) * √5) * hq +
      ((137342/103525 : ℝ) + (-51802/103525 : ℝ) * √5 + (4277/103525 : ℝ) * √5 * √5) * hs +
      (225539/828200 : ℝ) * hqhi

/-! ## The closed forms of the certificate in `ℚ(√5)` -/

/-- `W(i) = W(i % 5)`. -/
theorem weighted_emod (i : ℤ) :
    ZamesFalbFrequencies.weighted (shifted G1 2) freqs weights i =
      ZamesFalbFrequencies.weighted (shifted G1 2) freqs weights (i % 5) := by
  rw [weighted_eq, weighted_eq]
  have h1 := trig_emod i
  have h2 := trig_emod (2 * i)
  have h3 := trig_emod (2 * (i % 5))
  have e : (2 * i) % 5 = (2 * (i % 5)) % 5 := by omega
  rw [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, e]

/-- `W(0) = 12167/16564 - (88961/414100) √5`. -/
theorem weighted_zero_closed :
    ZamesFalbFrequencies.weighted (shifted G1 2) freqs weights 0 =
      12167 / 16564 - 88961 / 414100 * √5 := by
  rw [weighted_zero, P1, P2]
  ring

theorem weighted_zero_pos :
    0 < ZamesFalbFrequencies.weighted (shifted G1 2) freqs weights 0 := by
  rw [weighted_zero_closed]
  linarith [sqrt5_hi]

/-- `W(0) - W(i) = 64885/33128 - (85221/165640) √5` for `i % 5 = 1`. -/
theorem gap_one {i : ℤ} (h : i % 5 = 1) :
    ZamesFalbFrequencies.weighted (shifted G1 2) freqs weights 0 -
      ZamesFalbFrequencies.weighted (shifted G1 2) freqs weights i =
      64885 / 33128 - 85221 / 165640 * √5 := by
  rw [weighted_zero, weighted_eq]
  have hq := sqrt5_sq
  have hs := sin_angle_sq
  rw [(trig_one h).1, (trig_one h).2, (trig_two (i := 2 * i) (by omega)).1,
    (trig_two (i := 2 * i) (by omega)).2, P1, Q1, P2, Q2]
  set s := Real.sin angle
  linear_combination -(((-45657/1656400 : ℝ) + (239/207050 : ℝ) * √5) * hq +
    ((-137342/103525 : ℝ) + (51802/103525 : ℝ) * √5 + (-4277/103525 : ℝ) * √5 * √5) * hs)

/-- `W(0) - W(i) = -8105/33128 + (112931/828200) √5` for `i % 5 = 2`. -/
theorem gap_two {i : ℤ} (h : i % 5 = 2) :
    ZamesFalbFrequencies.weighted (shifted G1 2) freqs weights 0 -
      ZamesFalbFrequencies.weighted (shifted G1 2) freqs weights i =
      -8105 / 33128 + 112931 / 828200 * √5 := by
  rw [weighted_zero, weighted_eq]
  have hq := sqrt5_sq
  have hs := sin_angle_sq
  rw [(trig_two h).1, (trig_two h).2, (trig_four (i := 2 * i) (by omega)).1,
    (trig_four (i := 2 * i) (by omega)).2, P1, Q1, P2, Q2]
  set s := Real.sin angle
  linear_combination -(((692283/3312800 : ℝ) + (-609/662560 : ℝ) * √5) * hq +
    ((166837/207050 : ℝ) + (-179557/207050 : ℝ) * √5 + (26712/103525 : ℝ) * √5 * √5) * hs)

/-- `W(0) - W(i) = 42775/33128 - (350897/828200) √5` for `i % 5 = 3`. -/
theorem gap_three {i : ℤ} (h : i % 5 = 3) :
    ZamesFalbFrequencies.weighted (shifted G1 2) freqs weights 0 -
      ZamesFalbFrequencies.weighted (shifted G1 2) freqs weights i =
      42775 / 33128 - 350897 / 828200 * √5 := by
  rw [weighted_zero, weighted_eq]
  have hq := sqrt5_sq
  have hs := sin_angle_sq
  rw [(trig_three h).1, (trig_three h).2, (trig_one (i := 2 * i) (by omega)).1,
    (trig_one (i := 2 * i) (by omega)).2, P1, Q1, P2, Q2]
  set s := Real.sin angle
  linear_combination -(((342031/3312800 : ℝ) + (-216741/3312800 : ℝ) * √5) * hq +
    ((-166837/207050 : ℝ) + (179557/207050 : ℝ) * √5 + (-26712/103525 : ℝ) * √5 * √5) * hs)

/-- `W(0) - W(i) = 22115/33128 - (225539/828200) √5` for `i % 5 = 4`. -/
theorem gap_four {i : ℤ} (h : i % 5 = 4) :
    ZamesFalbFrequencies.weighted (shifted G1 2) freqs weights 0 -
      ZamesFalbFrequencies.weighted (shifted G1 2) freqs weights i =
      22115 / 33128 - 225539 / 828200 * √5 := by
  rw [weighted_zero, weighted_eq]
  have hq := sqrt5_sq
  have hs := sin_angle_sq
  rw [(trig_four h).1, (trig_four h).2, (trig_three (i := 2 * i) (by omega)).1,
    (trig_three (i := 2 * i) (by omega)).2, P1, Q1, P2, Q2]
  set s := Real.sin angle
  linear_combination -(((-6693/66256 : ℝ) + (951/82820 : ℝ) * √5) * hq +
    ((137342/103525 : ℝ) + (-51802/103525 : ℝ) * √5 + (4277/103525 : ℝ) * √5 * √5) * hs)

/-- The four gaps are positive: `W(i) < W(0)` whenever `i % 5 ≠ 0`. -/
theorem gaps_pos :
    0 < (64885 / 33128 - 85221 / 165640 * √5 : ℝ) ∧
      0 < (-8105 / 33128 + 112931 / 828200 * √5 : ℝ) ∧
      0 < (42775 / 33128 - 350897 / 828200 * √5 : ℝ) ∧
      0 < (22115 / 33128 - 225539 / 828200 * √5 : ℝ) := by
  have hlo := sqrt5_lo
  have hhi := sqrt5_hi
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem freqs_mem (r : Fin 2) : freqs r ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
  have hp := Real.pi_pos
  fin_cases r <;> simp [freqs, angle] <;> constructor <;> linarith

/-- No O'Shea-Zames-Falb multiplier certifies `G₁` against `Δ₁(0, 2)`. -/
theorem main : Statement :=
  not_ozfTest_of_certificate freqs_mem
    (fun r => by fin_cases r <;> norm_num [weights])
    ⟨0, by norm_num [weights]⟩ cert_zero cert_le

/-- `main` has no hypotheses. This term goes through `ozfTest_zero`, the satisfiability of the
negated predicate (zero plant, `κ = 2`, `M = 1`). -/
theorem statement_witness : True :=
  ozfTest_zero.elim fun _ _ => trivial

end ZamesFalbDiscrete
