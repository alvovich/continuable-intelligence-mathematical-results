import BThreeLowerLimit.Main

set_option autoImplicit false

namespace BThreeLowerLimit

open Filter

/-- The normalised counting function of a `B₃` set is bounded, so its lower limit is a genuine
real number. -/
theorem isBoundedUnder {A : Set ℕ} (hA : IsBThree A) : IsBoundedUnder (· ≤ ·) atTop
    fun N : ℕ => ((A ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ) := by
  refine ⟨5, ?_⟩
  rw [eventually_map]
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  rw [ncard_eq, div_le_iff₀ hpos]
  refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) ?_
  have h : ((sec A N).card : ℝ) ^ 3 ≤ 27 * (3 * N + 1) := by exact_mod_cast card_pow_le hA N
  rw [mul_pow, cbrt_pow (by linarith)]
  linarith

/-- The weaker inequality without the far pairs. -/
theorem area_bound {A : Set ℕ} (hA : IsBThree A) :
    lowerLimit A ^ 3 * (∫ s in (0 : ℝ)..1, (1 - s ^ 3) ^ (1 / 3 : ℝ)) ^ 2 ≤ 2 := by
  have h := main A hA
  rcases le_or_gt 0 (lowerLimit A ^ 3) with h0 | h0
  · linarith
  · exact (mul_nonpos_of_nonpos_of_nonneg h0.le (sq_nonneg _)).trans zero_le_two

/-- The main inequality for an eventual lower bound of the counting function. -/
theorem eventual_bound {A : Set ℕ} (hA : IsBThree A) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᶠ N : ℕ in atTop, c * (N : ℝ) ^ (1 / 3 : ℝ) ≤ (A ∩ Set.Icc 1 N).ncard) :
    c ^ 3 * ((∫ s in (0 : ℝ)..1, (1 - s ^ 3) ^ (1 / 3 : ℝ)) ^ 2 + 1 / 2) ≤ 2 := by
  have hle : c ≤ lowerLimit A := by
    refine le_liminf_of_le (isBoundedUnder hA).isCoboundedUnder_ge ?_
    filter_upwards [h, eventually_ge_atTop 1] with N hN hN1
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)).2 hN
  refine le_trans ?_ (main A hA)
  gcongr

/-- A `B₃` set has fewer than `(59 / 50) * N ^ (1 / 3)` elements up to `N` for infinitely many
`N`. -/
theorem frequently_lt {A : Set ℕ} (hA : IsBThree A) : ∃ᶠ N : ℕ in atTop,
    ((A ∩ Set.Icc 1 N).ncard : ℝ) < 59 / 50 * (N : ℝ) ^ (1 / 3 : ℝ) := by
  by_contra hf
  rw [not_frequently] at hf
  have h := eventual_bound hA (by norm_num : (0 : ℝ) ≤ 59 / 50)
    (hf.mono fun N hN => not_lt.1 hN)
  change (59 / 50 : ℝ) ^ 3 * (area ^ 2 + 1 / 2) ≤ 2 at h
  have h2 : (107 / 125 : ℝ) ^ 2 ≤ area ^ 2 := pow_le_pow_left₀ (by norm_num) area_lower 2
  norm_num at h h2
  linarith

end BThreeLowerLimit
