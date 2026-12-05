import ThresholdEntropy.Rank

/-!
# FEI+ for all threshold functions
-/

set_option autoImplicit false

namespace ThresholdEntropy

open Finset

variable {n : ℕ} {q : Fin n → ℝ}

/-- The sum of the weights `J_i` is at most twice the spectral deficit. -/
theorem sum_defect_le (hq : ∀ i, 0 < q i ∧ q i < 1) (f : Cube n → ℝ) :
    ∑ i, defect q f i ≤ 2 * (influence q f - variance q f) := by
  have h1 : ∑ i, defect q f i =
      ∑ S : Finset (Fin n) with 2 ≤ #S, (#S : ℝ) * fourier q f S ^ 2 := by
    have h2 := sum_sum_mem (n := n) fun S _ => fourier q f S ^ 2
    simp only [sum_const, nsmul_eq_mul] at h2
    rw [h2]
    exact sum_congr rfl fun i _ => (sum_mem_two hq f i).symm
  have h3 : influence q f - variance q f =
      ∑ S : Finset (Fin n), (if S = ∅ then 0 else ((#S : ℝ) - 1) * fourier q f S ^ 2) := by
    rw [influence, variance, ← parseval hq, ← fourier_empty]
    have e : ∑ S : Finset (Fin n), (if S = ∅ then 0 else ((#S : ℝ) - 1) * fourier q f S ^ 2) =
        ∑ S : Finset (Fin n), ((#S : ℝ) * fourier q f S ^ 2 - fourier q f S ^ 2 +
          if S = ∅ then fourier q f ∅ ^ 2 else 0) := by
      refine sum_congr rfl fun S _ => ?_
      split_ifs with h
      · subst h; simp
      · ring
    rw [e, sum_add_distrib, sum_sub_distrib, sum_ite_eq' univ ∅, if_pos (mem_univ _)]
    ring
  rw [h1, h3, mul_sum, sum_filter]
  refine sum_le_sum fun S _ => ?_
  have hP : 0 ≤ fourier q f S ^ 2 := sq_nonneg _
  by_cases hS : S = ∅
  · subst hS; simp
  · rw [if_neg hS]
    have hpos : 1 ≤ #S := card_pos.2 (nonempty_iff_ne_empty.2 hS)
    split_ifs with h
    · have h2 : (2 : ℝ) ≤ #S := by exact_mod_cast h
      nlinarith
    · have h2 : (1 : ℝ) ≤ #S := by exact_mod_cast hpos
      have : 0 ≤ ((#S : ℝ) - 1) * fourier q f S ^ 2 := mul_nonneg (by linarith) hP
      linarith

/-- The constant of the theorem. -/
noncomputable def entropyConst : ℝ :=
  2 * (4 * (c₀ / 2 + 2 + 4 * Real.log 2) + 8 * (33 * Real.log 4) + 10) / Real.log 2

/-- **FEI+ for all linear threshold functions under all product measures**, with a constant. -/
theorem hplus_le (hq : ∀ i, 0 < q i ∧ q i < 1) (w : Fin n → ℝ) (θ : ℝ) :
    Hplus q (ltf w θ) ≤ entropyConst * (influence q (ltf w θ) - variance q (ltf w θ)) := by
  set f := ltf w θ with hf
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hc := c₀_nonneg
  have h1 := entropy_le hq (pivotal_ltf w θ) (rankUpTo_nonneg q w)
    (sum_rankParam_le q w) (rank_lemma hq w θ)
  have h2 := sum_defect_le hq f
  have h3 : Hplus q f = (∑ S : Finset (Fin n) with S.Nonempty, fourier q f S ^ 2 *
      Real.log ((∏ i ∈ S, sigma q i ^ 2) / fourier q f S ^ 2)) / Real.log 2 := by
    rw [Hplus, sum_div]
    refine sum_congr rfl fun S _ => ?_
    rw [Real.logb, prod_congr rfl fun i _ => (sigma_sq hq i).symm]
    ring
  rw [h3, div_le_iff₀ hlog2]
  refine h1.trans ?_
  have h4 : (4 * (c₀ / 2 + 2 + 4 * Real.log 2) + 8 * (33 * Real.log 4) + 10) *
      ∑ i, defect q f i ≤
      (4 * (c₀ / 2 + 2 + 4 * Real.log 2) + 8 * (33 * Real.log 4) + 10) *
        (2 * (influence q f - variance q f)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  refine h4.trans (le_of_eq ?_)
  rw [entropyConst]
  field_simp

/-- **The answer to the question of Section 9.2 of arXiv:2610.16069.** -/
theorem main : Statement := ⟨entropyConst, fun _ w θ _ hq => hplus_le hq w θ⟩

end ThresholdEntropy
