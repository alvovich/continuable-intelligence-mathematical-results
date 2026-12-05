import Mathlib

set_option autoImplicit false

/-!
# A polynomial is eventually below `2^ℓ`

`poly_le_two_pow`: for all `C e` there is `L₀` with `C (ℓ + 1)^e ≤ 2^ℓ` for every `ℓ ≥ L₀`. From
mathlib's `tendsto_pow_const_div_const_pow_of_one_lt` (`ℓ^e / 2^ℓ → 0`).
-/

namespace HarmonicComparable

open Filter

theorem poly_le_two_pow (C e : ℕ) : ∃ L₀, ∀ ℓ, L₀ ≤ ℓ → C * (ℓ + 1) ^ e ≤ 2 ^ ℓ := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt e (r := (2 : ℝ)) one_lt_two
  have hpos : (0 : ℝ) < 1 / ((C : ℝ) * 2 ^ e + 1) := by positivity
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ e / 2 ^ n < 1 / ((C : ℝ) * 2 ^ e + 1) :=
    ht.eventually (gt_mem_nhds hpos)
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 hev
  refine ⟨max L₁ 1, fun ℓ hℓ => ?_⟩
  have h1 := hL₁ ℓ (le_of_max_le_left hℓ)
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast le_of_max_le_right hℓ
  have h2 : ((ℓ : ℝ) + 1) ^ e ≤ 2 ^ e * (ℓ : ℝ) ^ e := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) e
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at h1
  have h3 : ((C * (ℓ + 1) ^ e : ℕ) : ℝ) < ((2 ^ ℓ : ℕ) : ℝ) := by
    push_cast
    have hC : (0 : ℝ) ≤ C := by positivity
    have he : (0 : ℝ) ≤ (ℓ : ℝ) ^ e := by positivity
    calc (C : ℝ) * ((ℓ : ℝ) + 1) ^ e ≤ C * (2 ^ e * (ℓ : ℝ) ^ e) := by gcongr
      _ ≤ (ℓ : ℝ) ^ e * ((C : ℝ) * 2 ^ e + 1) := by nlinarith
      _ < 2 ^ ℓ := h1
  exact_mod_cast h3.le

end HarmonicComparable
