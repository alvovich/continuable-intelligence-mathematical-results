import WitsenhausenRate.Main

set_option autoImplicit false

/-!
# The exponent of the gap

The two clauses of `Statement` read as limit statements: `ln Gstar(k) / ln k ≤ 2 + ε` eventually as
`k → 0+` for `s > 0`, and `≤ min 2 (theta3 s) + ε` for `s > 1/2`; and the crossover of the
three-level exponent: for `s > 1/2`, `theta3 s < 2` exactly when `s > (1 + √2)/2`.
-/

namespace WitsenhausenRate

open Filter Topology Real


theorem ratio_le {k G θ : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (h : k ^ θ ≤ G) :
    log G / log k ≤ θ := by
  have hl : log k < 0 := log_neg hk0 hk1
  rw [div_le_iff_of_neg hl]
  have := log_le_log (rpow_pos_of_pos hk0 θ) h
  rw [log_rpow hk0] at this
  linarith

theorem exponent_two (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in 𝓝[>] (0 : ℝ), log (Gstar s k) / log k ≤ 2 + ε := by
  have ht : Tendsto (fun k : ℝ ↦ k ^ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc := Real.continuousAt_rpow_const 0 ε (Or.inr hε.le)
    have h0 : (0 : ℝ) ^ ε = 0 := zero_rpow hε.ne'
    rw [ContinuousAt, h0] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hs2 : 0 < s ^ 2 / 2 := by positivity
  filter_upwards [ht.eventually (Iio_mem_nhds hs2), Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
    with k hkε hk
  have hk0 := hk.1
  have hk1 := hk.2
  apply ratio_le hk0 hk1
  refine le_trans ?_ (gaussian_clause s k hs hk0).2
  rw [rpow_add hk0, rpow_two]
  have hkε' : k ^ ε < s ^ 2 / 2 := hkε
  have hk2 : 0 < k ^ 2 := by positivity
  have hden : 1 + k ^ 2 ≤ 2 := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  have : k ^ ε * (1 + k ^ 2) ≤ s ^ 2 := by
    have hpos : 0 ≤ k ^ ε := (rpow_pos_of_pos hk0 ε).le
    nlinarith
  nlinarith

theorem exponent_min (s : ℝ) (hs : 1 / 2 < s) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in 𝓝[>] (0 : ℝ), log (Gstar s k) / log k ≤ min 2 (theta3 s) + ε := by
  have hs0 : 0 < s := by linarith
  rcases le_total 2 (theta3 s) with h | h
  · rw [min_eq_left h]; exact exponent_two s hs0 ε hε
  · rw [min_eq_right h]
    filter_upwards [main.2 s hs ε hε, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with k hk hk01
    exact ratio_le hk01.1 hk01.2 hk

theorem theta3_lt_two_iff (s : ℝ) (hs : 1 / 2 < s) :
    theta3 s < 2 ↔ (1 + √2) / 2 < s := by
  have hd : 0 < 4 * s ^ 2 - 1 := by nlinarith
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hr : 0 < √2 := sqrt_pos.mpr (by norm_num)
  unfold theta3
  rw [div_lt_iff₀ (by positivity)]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    -- s ≤ (1+√2)/2 gives 4s² - 1 ≤ 4s, hence (4s²-1)² ≤ 16 s²
    have h1 : 4 * s ^ 2 - 1 ≤ 4 * s := by nlinarith
    nlinarith
  · intro h
    have h1 : 4 * s < 4 * s ^ 2 - 1 := by nlinarith
    nlinarith

end WitsenhausenRate
