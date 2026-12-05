import ZamesFalbDiscrete.Statement
import ZamesFalbDiscrete.Frequencies

set_option autoImplicit false

/-!
# Sanity of the statement

* `isOZFMultiplier_identity`, `multiplierResponse_identity`: the identity multiplier `m = δ₀`
  (`M = 1`) belongs to the class and has transfer function `1`.
* `ozfTest_zero`: the test is satisfiable; the zero plant passes it at `κ = 2` with `M = 1`.
* `zero_multiplier`: the zero sequence belongs to the class (all inequalities of the class are
  non-strict) and never passes the strict test; the class contains no multiplier that passes
  for a trivial reason.
* `normSq_denom`, `denom_ne_zero`: on the unit circle `|z² + 1.8 z + 0.9|² =
  3.6 (cos ω + 0.95)² + 0.001`, so the denominator of `G₁` does not vanish there and `G₁(e^{iω})`
  is the value of the rational function (no division by zero occurs in the statement).
* `ozfTest_G1_small`: `G₁` passes the test at `κ = 1/100` with `M = 1`, so the negation in
  `Statement` depends on the slope bound `κ = 2` and is not forced by the definitions.
* `isOZFMultiplier_of_normalized`: every Zames-Falb sequence `h` of our note on two frequencies
  that exclude a Zames-Falb multiplier (`h₀ = 0`, `h ≥ 0`, `∑ h ≤ 1`) gives the member `δ₀ - h`
  of the class, the multiplier `1 - H` with `h₀ = 0`.
-/

namespace ZamesFalbDiscrete

open Complex

/-- The identity multiplier `m = δ₀`. -/
def identityMultiplier : ℤ → ℝ := fun j => if j = 0 then 1 else 0

theorem isOZFMultiplier_identity : IsOZFMultiplier identityMultiplier := by
  refine ⟨fun j hj => by simp [identityMultiplier, hj], ?_, ?_⟩
  · exact summable_of_ne_finset_zero (s := {0}) fun j hj => by
      simp only [Finset.mem_singleton] at hj
      simp [identityMultiplier, hj]
  · rw [tsum_eq_single 0 fun j hj => by simp [identityMultiplier, hj]]
    simp [identityMultiplier]

theorem multiplierResponse_identity (ω : ℝ) : multiplierResponse identityMultiplier ω = 1 := by
  rw [multiplierResponse, tsum_eq_single 0]
  · simp [identityMultiplier]
  · intro j hj
    simp [identityMultiplier, hj]

/-- The zero plant passes the test at `κ = 2` with `M = 1`. -/
theorem ozfTest_zero : OZFTest (fun _ => 0) 2 := by
  refine ⟨identityMultiplier, isOZFMultiplier_identity, fun ω _ => ?_⟩
  rw [multiplierResponse_identity]
  norm_num

/-- The zero sequence is in the class and gives `Re {M (G - 1/κ)} = 0` at every frequency. -/
theorem zero_multiplier (G : ℂ → ℂ) (κ ω : ℝ) :
    IsOZFMultiplier 0 ∧
      (multiplierResponse 0 ω * (G (exp (ω * I)) - ((1 / κ : ℝ) : ℂ))).re = 0 := by
  refine ⟨⟨fun _ _ => le_rfl, summable_zero, by simp⟩, ?_⟩
  simp [multiplierResponse]

/-- `|e^{2iω} + 1.8 e^{iω} + 0.9|² = 3.6 (cos ω + 0.95)² + 0.001`. -/
theorem normSq_denom (ω : ℝ) :
    normSq (exp (ω * I) ^ 2 + 9 / 5 * exp (ω * I) + 9 / 10) =
      18 / 5 * (Real.cos ω + 19 / 20) ^ 2 + 1 / 1000 := by
  have hz : exp (ω * I) = ⟨Real.cos ω, Real.sin ω⟩ :=
    Complex.ext (by simp [exp_ofReal_mul_I_re]) (by simp [exp_ofReal_mul_I_im])
  have h := Real.sin_sq_add_cos_sq ω
  rw [hz, normSq_apply]
  simp only [add_re, add_im, pow_two, mul_re, mul_im, div_re, div_im]
  norm_num
  set c := Real.cos ω
  set s := Real.sin ω
  linear_combination
    (s ^ 2 + (1 - c ^ 2) - 2 * (c ^ 2 + 9 / 5 * c + 9 / 10) + (2 * c + 9 / 5) ^ 2) * h

/-- The denominator of `G₁` does not vanish on the unit circle. -/
theorem denom_ne_zero (ω : ℝ) : exp (ω * I) ^ 2 + 9 / 5 * exp (ω * I) + 9 / 10 ≠ 0 := by
  intro h0
  have h1 := normSq_denom ω
  rw [h0, map_zero] at h1
  nlinarith [sq_nonneg (Real.cos ω + 19 / 20)]

/-- `|G₁(e^{iω})| ≤ 17/10 · 32 < 100`. -/
theorem norm_G1_lt (ω : ℝ) : ‖G1 (exp (ω * I))‖ < 100 := by
  set z := exp (ω * I)
  have hz : ‖z‖ = 1 := norm_exp_ofReal_mul_I ω
  have hnum : ‖11 / 10 * z + 3 / 5‖ ≤ 17 / 10 := by
    calc ‖11 / 10 * z + 3 / 5‖ ≤ ‖11 / 10 * z‖ + ‖(3 / 5 : ℂ)‖ := norm_add_le _ _
      _ = 17 / 10 := by
        rw [norm_mul, hz]
        norm_num
  have hden : 1 / 32 ≤ ‖z ^ 2 + 9 / 5 * z + 9 / 10‖ := by
    have h1 := normSq_denom ω
    rw [normSq_eq_norm_sq] at h1
    nlinarith [sq_nonneg (Real.cos ω + 19 / 20), norm_nonneg (z ^ 2 + 9 / 5 * z + 9 / 10)]
  rw [G1, norm_div]
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- `G₁` passes the test at `κ = 1/100` with `M = 1`. -/
theorem ozfTest_G1_small : OZFTest G1 (1 / 100) := by
  refine ⟨identityMultiplier, isOZFMultiplier_identity, fun ω _ => ?_⟩
  rw [multiplierResponse_identity, one_mul, sub_re]
  have h1 := re_le_norm (G1 (exp (ω * I)))
  have h2 := norm_G1_lt ω
  norm_num
  linarith

/-- A Zames-Falb sequence of our note on two frequencies that exclude a Zames-Falb multiplier
gives the member `δ₀ - h` of the class. -/
theorem isOZFMultiplier_of_normalized {h : ℤ → ℝ} (hh : ZamesFalbFrequencies.IsMultiplier h) :
    IsOZFMultiplier fun j => identityMultiplier j - h j := by
  obtain ⟨h0, hnn, hs, hle⟩ := hh
  have hid := isOZFMultiplier_identity
  refine ⟨fun j hj => ?_, hid.2.1.sub hs, ?_⟩
  · simp only [identityMultiplier, hj, if_false, zero_sub, neg_nonpos]
    exact hnn j
  · rw [hid.2.1.tsum_sub hs]
    have : ∑' j : ℤ, identityMultiplier j = 1 := by
      rw [tsum_eq_single 0 fun j hj => by simp [identityMultiplier, hj]]
      simp [identityMultiplier]
    linarith

end ZamesFalbDiscrete
