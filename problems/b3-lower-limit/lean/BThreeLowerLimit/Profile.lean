import BThreeLowerLimit.Lower

set_option autoImplicit false

namespace BThreeLowerLimit

open Finset

/-- The area under the curve `s ^ 3 + t ^ 3 = 1` in the unit square. -/
noncomputable def area : ℝ :=
  ∫ s in (0 : ℝ)..1, (1 - s ^ 3) ^ (1 / 3 : ℝ)

/-- The Riemann sum of the profile against the area. -/
theorem area_le (m : ℕ) : (m : ℝ) ^ 2 * area ≤ profileSum m + m := by
  set g : ℝ → ℝ := fun x => ((m : ℝ) ^ 3 - x ^ 3) ^ (1 / 3 : ℝ) with hg
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hanti : AntitoneOn g (Set.Icc (0 : ℝ) (0 + m)) := by
    intro x hx y hy hxy
    rw [zero_add] at hy
    have h1 : y ^ 3 ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ hy.1 hy.2 3
    have h2 : x ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hx.1 hxy 3
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have h1 := hanti.integral_le_sum
  simp only [zero_add] at h1
  have h2 : ∑ i ∈ range m, g i = profileSum m + m := by
    have e1 := sum_range_succ (fun i : ℕ => g i) m
    have e2 := sum_range_succ' (fun i : ℕ => g i) m
    have e3 : g (m : ℝ) = 0 := by
      simp only [hg, sub_self]
      exact Real.zero_rpow (by norm_num)
    have e4 : g ((0 : ℕ) : ℝ) = m := by
      have := cbrt_mul hm zero_le_one
      simp only [hg, Nat.cast_zero]
      rw [mul_one, Real.one_rpow, mul_one] at this
      rw [zero_pow (by norm_num), sub_zero, this]
    have e5 : ∑ i ∈ range m, g ((i + 1 : ℕ) : ℝ) = profileSum m := rfl
    linarith
  have h3 : ∫ x in (0 : ℝ)..m, g x = (m : ℝ) ^ 2 * area := by
    have e1 := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1) (f := g) (c := (m : ℝ))
    rw [mul_zero, mul_one] at e1
    rw [← e1, area]
    have e2 : ∫ s in (0 : ℝ)..1, g (m * s) = ∫ s in (0 : ℝ)..1, m * (1 - s ^ 3) ^ (1 / 3 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      have h4 : s ^ 3 ≤ 1 := pow_le_one₀ hs.1 hs.2
      rw [← cbrt_mul hm (sub_nonneg.2 h4)]
      simp only [hg]
      congr 1
      ring
    rw [e2, intervalIntegral.integral_const_mul]
    ring
  rw [← h2, ← h3]
  exact h1

/-- A polynomial minorant of the cube root. -/
theorem poly_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    1 - t / 3 - t ^ 2 / 9 - 5 * t ^ 3 / 81 - 40 * t ^ 4 / 81 ≤ (1 - t) ^ (1 / 3 : ℝ) := by
  refine (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.1 ?_
  rw [cbrt_pow (sub_nonneg.2 h1)]
  have key : (1 - t) - (1 - t / 3 - t ^ 2 / 9 - 5 * t ^ 3 / 81 - 40 * t ^ 4 / 81) ^ 3 =
      t ^ 4 * (1 - t) * (721710 + 192456 * t + 106920 * t ^ 2 + 71280 * t ^ 3 - 274725 * t ^ 4
        - 134200 * t ^ 5 - 88000 * t ^ 6 - 64000 * t ^ 7) / 531441 := by ring
  have h4 : t ^ 4 ≤ 1 := pow_le_one₀ h0 h1
  have h5 : t ^ 5 ≤ 1 := pow_le_one₀ h0 h1
  have h6 : t ^ 6 ≤ 1 := pow_le_one₀ h0 h1
  have h7 : t ^ 7 ≤ 1 := pow_le_one₀ h0 h1
  have h8 : 0 ≤ 721710 + 192456 * t + 106920 * t ^ 2 + 71280 * t ^ 3 - 274725 * t ^ 4
        - 134200 * t ^ 5 - 88000 * t ^ 6 - 64000 * t ^ 7 := by
    have := pow_nonneg h0 2
    have := pow_nonneg h0 3
    linarith
  have h9 : 0 ≤ t ^ 4 * (1 - t) * (721710 + 192456 * t + 106920 * t ^ 2 + 71280 * t ^ 3
      - 274725 * t ^ 4 - 134200 * t ^ 5 - 88000 * t ^ 6 - 64000 * t ^ 7) / 531441 := by
    have := sub_nonneg.2 h1
    positivity
  linarith

/-- A rational lower bound for the area. -/
theorem area_lower : 107 / 125 ≤ area := by
  have hd : ∀ s : ℝ, HasDerivAt
      (fun s : ℝ => s - s ^ 4 / 12 - s ^ 7 / 63 - s ^ 10 / 162 - 40 * s ^ 13 / 1053)
      (1 - s ^ 3 / 3 - s ^ 6 / 9 - 5 * s ^ 9 / 81 - 40 * s ^ 12 / 81) s := by
    intro s
    have h := (((((hasDerivAt_id' s).fun_sub ((hasDerivAt_pow 4 s).div_const 12)).fun_sub
      ((hasDerivAt_pow 7 s).div_const 63)).fun_sub ((hasDerivAt_pow 10 s).div_const 162)).fun_sub
      (((hasDerivAt_pow 13 s).const_mul 40).div_const 1053))
    refine h.congr_deriv ?_
    norm_num
    ring
  have hc : Continuous fun s : ℝ =>
      1 - s ^ 3 / 3 - s ^ 6 / 9 - 5 * s ^ 9 / 81 - 40 * s ^ 12 / 81 := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s _ => hd s) (hc.intervalIntegrable _ _)
  have hf : Continuous fun s : ℝ => (1 - s ^ 3) ^ (1 / 3 : ℝ) :=
    Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by norm_num)
  have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (hc.intervalIntegrable 0 1) (hf.intervalIntegrable 0 1) fun s hs => by
      have h := poly_le (pow_nonneg hs.1 3) (pow_le_one₀ hs.1 hs.2)
      refine le_trans (le_of_eq ?_) h
      ring
  rw [hi] at hle
  have hn : (107 / 125 : ℝ) ≤ 1 - 1 / 12 - 1 / 63 - 1 / 162 - 40 / 1053 := by norm_num
  rw [area]
  norm_num at hle hn ⊢
  linarith

end BThreeLowerLimit
