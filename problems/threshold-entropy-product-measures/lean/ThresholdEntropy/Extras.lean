import ThresholdEntropy.Main

/-!
# The constant, and functions with derivatives of constant sign
-/

set_option autoImplicit false

namespace ThresholdEntropy

open Finset

variable {n : ℕ} {q : Fin n → ℝ}

/-- The constant of the theorem is at most `1300`. -/
theorem entropyConst_le : entropyConst ≤ 1300 := by
  have h1 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h3 : Real.log 4 = 2 * Real.log 2 := by
    have e : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [e, Real.log_pow]
    push_cast
    ring
  have h4 : Real.exp 4 ≤ 55 := by
    have e : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h5 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h6 : 0 < Real.exp 1 := Real.exp_pos 1
    rw [e]
    calc Real.exp 1 ^ 4 ≤ 2.7182818286 ^ 4 := by gcongr
      _ ≤ 55 := by norm_num
  have h5 : c₀ ≤ 27 := by
    rw [c₀]
    linarith
  rw [entropyConst, div_le_iff₀ (by linarith), h3]
  linarith

/-- FEI+ up to a logarithm of the number of variables for every function whose derivatives have
constant signs. -/
theorem entropy_le_log (hq : ∀ i, 0 < q i ∧ q i < 1) {f : Cube n → ℝ} (hf : ∀ c, Pivotal f c) :
    ∑ S : Finset (Fin n) with S.Nonempty,
      fourier q f S ^ 2 * Real.log ((∏ i ∈ S, sigma q i ^ 2) / fourier q f S ^ 2) ≤
      2 * (4 * (c₀ / 2 + 2 + 4 * Real.log 2) + 8 * Real.log (1 + n) + 10) *
        (influence q f - variance q f) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hdef : ∀ i, ∑ S : Finset (Fin n) with i ∈ S ∧ 2 ≤ #S, fourier q f S ^ 2 = defect q f i :=
    fun i => sum_mem_two hq f i
  have h1 := entropy_le hq hf (Λ := fun _ => (n : ℝ)) (fun _ => hn)
    (fun m hm => by
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      have h2 : ∀ i ∈ (univ : Finset (Fin n)),
          sigma q i ^ 2 * rankParam (fun _ => (n : ℝ)) m i ≤ ((m : ℝ) / (m + n)) ^ 2 := by
        intro i _
        rw [rankParam]
        exact mul_le_of_le_one_left (sq_nonneg _) (sigma_sq_le_one hq i)
      have h3 := sum_le_sum h2
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      refine h3.trans ?_
      rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
      have h4 : 0 ≤ (m : ℝ) * ((m : ℝ) ^ 2 + m * n + n ^ 2) := by positivity
      nlinarith)
    (R := Real.log (1 + n))
    (fun i => by
      rw [← hdef, mul_sum]
      refine sum_le_sum fun S hS => ?_
      have hcard : (2 : ℝ) ≤ #S := by exact_mod_cast (mem_filter.1 hS).2.2
      have h2 : 2 * (n : ℝ) / #S ≤ n := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have h3 : 0 ≤ 2 * (n : ℝ) / #S := by positivity
      have h4 := Real.log_le_log (by linarith : 0 < 1 + 2 * (n : ℝ) / #S)
        (by linarith : 1 + 2 * (n : ℝ) / #S ≤ 1 + n)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h4 (sq_nonneg _))
  refine h1.trans ?_
  have h2 := sum_defect_le hq f
  have h3 : 0 ≤ Real.log (1 + n) := Real.log_nonneg (by linarith)
  have h4 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h5 := c₀_nonneg
  have h6 : (4 * (c₀ / 2 + 2 + 4 * Real.log 2) + 8 * Real.log (1 + n) + 10) *
      ∑ i, defect q f i ≤ (4 * (c₀ / 2 + 2 + 4 * Real.log 2) + 8 * Real.log (1 + n) + 10) *
        (2 * (influence q f - variance q f)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

end ThresholdEntropy
