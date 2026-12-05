import Mathlib

set_option autoImplicit false

namespace WitsenhausenRate

open Real Filter Topology

/-- Two-scale comparison: for `c₁ < θ` and `c₁ < c₂`, eventually as `r → ∞`
`exp (-θ r²) ≤ (2 A r / 3) exp (-(c₁ r² + β r + γ)) - 18 A² r² exp (-c₂ r²)`. -/
theorem asymp_bound {θ c₁ c₂ A β γ : ℝ} (hA : 0 < A) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (h1 : c₁ < θ) (h2 : c₁ < c₂) :
    ∀ᶠ r in atTop, rexp (-(θ * r ^ 2)) ≤
      2 * A * r / 3 * rexp (-(c₁ * r ^ 2 + β * r + γ)) -
        18 * A ^ 2 * r ^ 2 * rexp (-(c₂ * r ^ 2)) := by
  set δ := min (θ - c₁) (c₂ - c₁) / 2 with hδ
  have hδpos : 0 < δ := by
    have : 0 < min (θ - c₁) (c₂ - c₁) := lt_min (by linarith) (by linarith)
    positivity
  have hδ1 : c₁ + δ ≤ θ := by
    have := min_le_left (θ - c₁) (c₂ - c₁)
    linarith
  have hδ2 : c₁ + 2 * δ ≤ c₂ := by
    have := min_le_right (θ - c₁) (c₂ - c₁)
    linarith
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (3 / A),
    eventually_ge_atTop ((β + γ) / δ), eventually_ge_atTop (6 * A / δ)] with r hr1 hr2 hr3 hr4
  have hr0 : 0 ≤ r := by linarith
  set E := rexp (-((c₁ + δ) * r ^ 2)) with hE
  have hEpos : 0 < E := exp_pos _
  -- the gain term is at least `2 E`
  have hAr : 3 ≤ A * r := by
    have := (div_le_iff₀ hA).mp hr2
    linarith
  have hβγ : β + γ ≤ δ * r := by
    have := (div_le_iff₀ hδpos).mp hr3
    linarith
  have hi : 2 * E ≤ 2 * A * r / 3 * rexp (-(c₁ * r ^ 2 + β * r + γ)) := by
    have hexp : E ≤ rexp (-(c₁ * r ^ 2 + β * r + γ)) := by
      apply exp_le_exp.mpr
      have : γ ≤ γ * r := le_mul_of_one_le_right hγ hr1
      nlinarith
    have h3 : 2 ≤ 2 * A * r / 3 := by linarith
    calc 2 * E ≤ 2 * A * r / 3 * E := by nlinarith
      _ ≤ 2 * A * r / 3 * rexp (-(c₁ * r ^ 2 + β * r + γ)) := by gcongr
  -- the estimation term is at most `E`
  have h6 : 6 * A ≤ δ * r := by
    have := (div_le_iff₀ hδpos).mp hr4
    linarith
  have hii : 18 * A ^ 2 * r ^ 2 * rexp (-(c₂ * r ^ 2)) ≤ E := by
    have hq := quadratic_le_exp_of_nonneg (x := δ * r ^ 2) (by positivity)
    have h36 : 36 * A ^ 2 ≤ (δ * r) ^ 2 := by nlinarith
    have hsq : 18 * A ^ 2 * r ^ 2 ≤ rexp (δ * r ^ 2) := by
      have := mul_le_mul_of_nonneg_right h36 (sq_nonneg r)
      nlinarith [sq_nonneg (δ * r ^ 2), sq_nonneg r]
    calc 18 * A ^ 2 * r ^ 2 * rexp (-(c₂ * r ^ 2))
        ≤ rexp (δ * r ^ 2) * rexp (-(c₂ * r ^ 2)) := by gcongr
      _ = rexp (-((c₂ - δ) * r ^ 2)) := by rw [← exp_add]; ring_nf
      _ ≤ E := exp_le_exp.mpr (by nlinarith [sq_nonneg r])
  have hiii : rexp (-(θ * r ^ 2)) ≤ E := exp_le_exp.mpr (by nlinarith [sq_nonneg r])
  linarith

/-- From `r → ∞` to `k → 0⁺` with `k = exp (-r²)`. -/
theorem eventually_nhdsGT_of_atTop {P : ℝ → Prop}
    (h : ∀ᶠ r in atTop, P (rexp (-r ^ 2))) : ∀ᶠ k in 𝓝[>] (0 : ℝ), P k := by
  have ht : Tendsto (fun k ↦ √(-log k)) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_sqrt_atTop.comp (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
  filter_upwards [ht.eventually h, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with k hk hk01
  have hlog : 0 ≤ -log k := by
    have := log_nonpos hk01.1.le hk01.2.le
    linarith
  rwa [sq_sqrt hlog, neg_neg, exp_log hk01.1] at hk

end WitsenhausenRate
