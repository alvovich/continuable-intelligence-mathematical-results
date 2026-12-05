import Mathlib
import PrescribedRates.Example
import PrescribedRates.Necessary

set_option autoImplicit false

namespace PrescribedRates

/-- The constant part `β = 3001 / (2000 h)` of the exponent of the counterexample. -/
noncomputable def betaOf (h : ℕ) : ℝ := 3001 / (2000 * h)

/-- The amplitude `γ = 999 / (2000 h)` of the oscillation of the exponent. -/
noncomputable def gammaOf (h : ℕ) : ℝ := 999 / (2000 * h)

/-- The counterexample `f(x) = x ^ (β + γ sin (log log x))` for `x ≥ 1`, equal to `1` below. -/
noncomputable def fOf (h : ℕ) : ℝ → ℝ := fex (betaOf h) (gammaOf h)

/-- The amplitude is nonnegative. -/
lemma gammaOf_nonneg (h : ℕ) : 0 ≤ gammaOf h := by
  unfold gammaOf
  positivity

/-- The lowest log-log slope `β - 2γ = 1003 / (2000 h)` is positive. -/
lemma slope_low_pos (h : ℕ) (hh : 3 ≤ h) : 0 < betaOf h - 2 * gammaOf h := by
  have hH : (3 : ℝ) ≤ h := by exact_mod_cast hh
  have e : betaOf h - 2 * gammaOf h = 1003 / (2000 * h) := by
    unfold betaOf gammaOf
    ring
  rw [e]
  positivity

/-- The highest log-log slope `β + 2γ = 4999 / (2000 h)` is at most `2`. -/
lemma slope_high_le (h : ℕ) (hh : 3 ≤ h) : betaOf h + 2 * gammaOf h ≤ 2 := by
  have hH : (3 : ℝ) ≤ h := by exact_mod_cast hh
  have e : betaOf h + 2 * gammaOf h = 4999 / (2000 * h) := by
    unfold betaOf gammaOf
    ring
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith

/-- The top exponent is `β + γ = 2 / h`. -/
lemma top_exponent (h : ℕ) : betaOf h + gammaOf h = 2 / h := by
  unfold betaOf gammaOf
  ring

/-- The bottom exponent is `β - γ = 1001 / (1000 h)`. -/
lemma bottom_exponent (h : ℕ) : betaOf h - gammaOf h = 1001 / (1000 * h) := by
  unfold betaOf gammaOf
  ring

/-- The envelope: `x ^ (1001 / (1000 h)) ≤ f(x) ≤ x ^ (2 / h)` for `x ≥ 1`. -/
lemma fOf_envelope (h : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    x ^ (1001 / (1000 * (h : ℝ))) ≤ fOf h x ∧ fOf h x ≤ x ^ (2 / (h : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hu : 0 ≤ Real.log x := Real.log_nonneg hx
  have hγ := gammaOf_nonneg h
  have hs1 := Real.sin_le_one (Real.log (Real.log x))
  have hs2 := Real.neg_one_le_sin (Real.log (Real.log x))
  have hf : fOf h x = Real.exp (profile (betaOf h) (gammaOf h) (Real.log x)) :=
    fex_of_one_le _ _ hx
  rw [hf, Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hx0, ← bottom_exponent, ← top_exponent]
  constructor
  · refine Real.exp_le_exp.mpr ?_
    rw [profile]
    have hp : 0 ≤ 1 + Real.sin (Real.log (Real.log x)) := by linarith
    nlinarith [mul_nonneg (mul_nonneg hγ hp) hu]
  · refine Real.exp_le_exp.mpr ?_
    rw [profile]
    have hp : 0 ≤ 1 - Real.sin (Real.log (Real.log x)) := by linarith
    nlinarith [mul_nonneg (mul_nonneg hγ hp) hu]

/-- The extended range with constants: `(x log x)^(1/h) / 1000 ≤ f(x) ≤ x` for `x ≥ e`. -/
lemma fOf_range (h : ℕ) (hh : 3 ≤ h) {x : ℝ} (hx : Real.exp 1 ≤ x) :
    1 / 1000 * (x * Real.log x) ^ (1 / (h : ℝ)) ≤ fOf h x ∧ fOf h x ≤ x := by
  have hH : (3 : ℝ) ≤ h := by exact_mod_cast hh
  have hH0 : (0 : ℝ) < h := by linarith
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp zero_le_one) hx
  have hx0 : 0 < x := by linarith
  have hu1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hx
  set u := Real.log x with hu
  have hu0 : 0 < u := by linarith
  have hfx : fOf h x = Real.exp (profile (betaOf h) (gammaOf h) u) := fex_of_one_le _ _ hx1
  have hγ := gammaOf_nonneg h
  have hs1 := Real.sin_le_one (Real.log u)
  have hs2 := Real.neg_one_le_sin (Real.log u)
  constructor
  · -- lower bound
    have hprof : 1001 / (1000 * h) * u ≤ profile (betaOf h) (gammaOf h) u := by
      rw [← bottom_exponent, profile]
      nlinarith [mul_nonneg (mul_nonneg hγ (show 0 ≤ 1 + Real.sin (Real.log u) by linarith))
        hu0.le]
    have hlog : Real.log u ≤ u / 1000 + Real.log 1000 := by
      have := Real.log_le_sub_one_of_pos (show 0 < u / 1000 by positivity)
      rw [Real.log_div hu0.ne' (by norm_num)] at this
      linarith
    have hl1000 : 0 ≤ Real.log 1000 := Real.log_nonneg (by norm_num)
    have hpow : (x * Real.log x) ^ (1 / (h : ℝ)) = Real.exp ((u + Real.log u) / h) := by
      rw [Real.rpow_def_of_pos (mul_pos hx0 hu0), Real.log_mul hx0.ne' hu0.ne', ← hu]
      congr 1
      ring
    have hexp : (u + Real.log u) / h - Real.log 1000 ≤ 1001 / (1000 * h) * u := by
      have e : 1001 / (1000 * (h : ℝ)) * u = (u + u / 1000) / h := by
        field_simp
        ring
      rw [e]
      have : (u + Real.log u) / h ≤ (u + u / 1000) / h + Real.log 1000 / h := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hH0.le
      have : Real.log 1000 / h ≤ Real.log 1000 := div_le_self hl1000 (by linarith)
      linarith
    rw [hpow, hfx]
    calc 1 / 1000 * Real.exp ((u + Real.log u) / h)
        = Real.exp ((u + Real.log u) / h - Real.log 1000) := by
          rw [Real.exp_sub, Real.exp_log (by norm_num)]
          ring
      _ ≤ Real.exp (profile (betaOf h) (gammaOf h) u) :=
          Real.exp_le_exp.mpr (hexp.trans hprof)
  · -- upper bound `f(x) ≤ x`
    have hprof : profile (betaOf h) (gammaOf h) u ≤ u := by
      have htop : betaOf h + gammaOf h ≤ 1 := by
        rw [top_exponent, div_le_iff₀ hH0]
        linarith
      rw [profile]
      nlinarith [mul_nonneg (mul_nonneg hγ (show 0 ≤ 1 - Real.sin (Real.log u) by linarith))
        hu0.le, mul_le_mul_of_nonneg_left htop hu0.le]
    rw [hfx]
    calc Real.exp (profile (betaOf h) (gammaOf h) u) ≤ Real.exp u := Real.exp_le_exp.mpr hprof
      _ = x := Real.exp_log hx0

/-- The counterexample lies in the extended range `(x log x)^(1/h) ≪ f(x) ≪ x`. -/
lemma inRange_fOf (h : ℕ) (hh : 3 ≤ h) : InRange h (fOf h) :=
  ⟨1 / 1000, 1, Real.exp 1, by norm_num, one_pos, fun _ hx => by
    rw [one_mul]
    exact fOf_range h hh hx⟩

/-- `e^π < 100`. -/
lemma exp_pi_lt : Real.exp Real.pi < 100 := by
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hlt : Real.exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  calc Real.exp Real.pi < Real.exp 4 := Real.exp_lt_exp.mpr Real.pi_lt_four
    _ = Real.exp 1 ^ 4 := h4
    _ < (2.7182818286 : ℝ) ^ 4 := hlt
    _ < 100 := by norm_num

/-- At the top points `log log m = π/2 + 2πj` the counterexample is `f(m) = m ^ (2/h)`. -/
lemma fOf_top (h j : ℕ) :
    fOf h (Real.exp (Real.exp (Real.pi / 2 + j * (2 * Real.pi)))) =
      Real.exp (Real.exp (Real.pi / 2 + j * (2 * Real.pi)) * (2 / h)) := by
  set um := Real.exp (Real.pi / 2 + j * (2 * Real.pi)) with hum
  have hm1 : 1 ≤ Real.exp um := Real.one_le_exp (Real.exp_pos _).le
  rw [fOf, fex_of_one_le _ _ hm1, Real.log_exp, profile, hum, Real.log_exp,
    Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, mul_one, top_exponent]

/-- At the bottom points `log log n = 3π/2 + 2πj` the counterexample is
`f(n) = n ^ (1001 / (1000 h))`. -/
lemma fOf_bottom (h j : ℕ) :
    fOf h (Real.exp (Real.exp Real.pi * Real.exp (Real.pi / 2 + j * (2 * Real.pi)))) =
      Real.exp (Real.exp Real.pi * Real.exp (Real.pi / 2 + j * (2 * Real.pi)) *
        (1001 / (1000 * h))) := by
  set un := Real.exp Real.pi * Real.exp (Real.pi / 2 + j * (2 * Real.pi)) with hun
  have hun0 : 0 ≤ un := by positivity
  have hn1 : 1 ≤ Real.exp un := Real.one_le_exp hun0
  have hlog : Real.log un = (Real.pi / 2 + j * (2 * Real.pi)) + Real.pi := by
    rw [hun, Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    ring
  rw [fOf, fex_of_one_le _ _ hn1, Real.log_exp, profile, hlog, Real.sin_add_pi,
    Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, mul_neg, mul_one, ← sub_eq_add_neg,
    bottom_exponent]

/-- The necessary condition (NC) fails for the counterexample: along the top points `m` and the
bottom points `n = exp (e^π log m)`, `(f(m)^(h-1)/m) / (f(n)^h/n) ≥ exp ((1/3 - e^π/1000) log m)`
is unbounded. -/
lemma unbounded_fOf (h : ℕ) (hh : 3 ≤ h) (K U : ℝ) :
    ∃ m n : ℝ, U ≤ m ∧ m ≤ n ∧ K * (fOf h n ^ h / n) < fOf h m ^ (h - 1) / m := by
  have hH : (3 : ℝ) ≤ h := by exact_mod_cast hh
  have hH0 : (0 : ℝ) < h := by linarith
  set j : ℕ := ⌈max U (5 * |K|)⌉₊ with hj
  set um := Real.exp (Real.pi / 2 + j * (2 * Real.pi)) with hum
  have hum_ge : max U (5 * |K|) ≤ um := by
    have h1 := Real.add_one_le_exp (Real.pi / 2 + j * (2 * Real.pi))
    have h2 : max U (5 * |K|) ≤ j := Nat.le_ceil _
    have h3 : (j : ℝ) ≤ j * (2 * Real.pi) := by
      have : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    linarith [Real.pi_pos]
  have hum0 : 0 < um := Real.exp_pos _
  have hπ1 : 1 ≤ Real.exp Real.pi := Real.one_le_exp Real.pi_pos.le
  refine ⟨Real.exp um, Real.exp (Real.exp Real.pi * um), ?_, ?_, ?_⟩
  · linarith [Real.add_one_le_exp um, le_max_left U (5 * |K|)]
  · exact Real.exp_le_exp.mpr (le_mul_of_one_le_left hum0.le hπ1)
  · rw [hum, fOf_top, fOf_bottom, ← hum, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_sub, ← Real.exp_sub]
    have hcast : ((h - 1 : ℕ) : ℝ) = h - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have ebot : (h : ℝ) * (Real.exp Real.pi * um * (1001 / (1000 * h))) -
        Real.exp Real.pi * um = Real.exp Real.pi * um / 1000 := by
      field_simp
      ring
    have etop : um / 3 ≤ ((h - 1 : ℕ) : ℝ) * (um * (2 / h)) - um := by
      rw [hcast]
      have e : ((h : ℝ) - 1) * (um * (2 / h)) - um - um / 3 = um * (2 * h - 6) / (3 * h) := by
        field_simp
        ring
      have : 0 ≤ um * (2 * h - 6) / (3 * h) := by
        apply div_nonneg _ (by positivity)
        exact mul_nonneg hum0.le (by linarith)
      linarith
    rw [ebot]
    have hbot : Real.exp Real.pi * um / 1000 ≤ um / 10 := by
      have := exp_pi_lt
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith
    have hK : |K| < Real.exp (7 * um / 30) := by
      have := Real.add_one_le_exp (7 * um / 30)
      have : 5 * |K| ≤ um := (le_max_right _ _).trans hum_ge
      linarith [abs_nonneg K]
    calc K * Real.exp (Real.exp Real.pi * um / 1000) ≤ |K| * Real.exp (um / 10) := by
          apply mul_le_mul (le_abs_self K) (Real.exp_le_exp.mpr hbot) (Real.exp_pos _).le
            (abs_nonneg K)
      _ < Real.exp (7 * um / 30) * Real.exp (um / 10) :=
          mul_lt_mul_of_pos_right hK (Real.exp_pos _)
      _ = Real.exp (um / 3) := by
          rw [← Real.exp_add]
          ring_nf
      _ ≤ _ := Real.exp_le_exp.mpr etop

/-- No set prescribes the counterexample, whatever the positive coefficients are. -/
theorem not_prescribes_fOf (h : ℕ) (hh : 3 ≤ h) (b : Fin h → ℕ) (hb : ∀ i, 0 < b i)
    (A : Set ℕ) : ¬ Prescribes A b (fOf h) :=
  not_prescribes_of_unbounded (by omega) (slope_low_pos h hh)
    (by linarith [gammaOf_nonneg h, slope_low_pos h hh]) (fex_pos _ _)
    (fun _ _ hx hxy => fex_growth _ _ (gammaOf_nonneg h) hx hxy) (unbounded_fOf h hh) b hb A

/-- The answer to the question after Theorem 1.4 is negative for every `h ≥ 3`. -/
theorem main : Statement := fun h hh =>
  ⟨fOf h, continuous_fex _ _, inRange_fOf h hh,
    regular_fex _ _ (gammaOf_nonneg h) (slope_low_pos h hh) (slope_high_le h hh),
    not_prescribes_fOf h hh⟩

end PrescribedRates
