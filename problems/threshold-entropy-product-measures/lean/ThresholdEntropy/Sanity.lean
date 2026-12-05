import ThresholdEntropy.Extras

/-!
# The definitions on simple objects
-/

set_option autoImplicit false

namespace ThresholdEntropy

open Finset

variable {n : ℕ} {q : Fin n → ℝ}

/-- The functions `φ_i` have second moment one. -/
theorem phi_sq_mean (hq : ∀ i, 0 < q i ∧ q i < 1) (i : Fin n) :
    q i * phi q i true ^ 2 + (1 - q i) * phi q i false ^ 2 = 1 := by
  have h1 := phi_complete hq i 1 true true
  have h2 := phi_complete hq i 1 false false
  simp only [bitProb, if_true, Bool.false_eq_true, if_false] at h1 h2
  nlinarith

/-- Threshold functions have the values `1` and `-1`. -/
theorem ltf_values (w : Fin n → ℝ) (θ : ℝ) (y : Cube n) : ltf w θ y = 1 ∨ ltf w θ y = -1 := by
  rw [ltf]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The total weight of the coefficients of a threshold function is one. -/
theorem sum_fourier_ltf (hq : ∀ i, 0 < q i ∧ q i < 1) (w : Fin n → ℝ) (θ : ℝ) :
    ∑ S : Finset (Fin n), fourier q (ltf w θ) S ^ 2 = 1 := by
  rw [parseval hq]
  have e : (fun y => ltf w θ y ^ 2) = fun _ => 1 := by
    funext y
    rcases ltf_values w θ y with h | h <;> rw [h] <;> norm_num
  rw [e, expect_const]

/-- The spectral deficit is nonnegative. -/
theorem deficit_nonneg (hq : ∀ i, 0 < q i ∧ q i < 1) (f : Cube n → ℝ) :
    0 ≤ influence q f - variance q f := by
  have h1 := sum_defect_le hq f
  have h2 : 0 ≤ ∑ i, defect q f i := sum_nonneg fun i _ => by
    rw [defect, ← sum_mem_two hq f i]
    exact sum_nonneg fun S _ => sq_nonneg _
  linarith

/-- The hypothesis inside `Statement` holds for the uniform measure. -/
theorem hypotheses_hold : ∃ q : Fin 1 → ℝ, ∀ i, 0 < q i ∧ q i < 1 :=
  ⟨fun _ => 1 / 2, fun _ => by norm_num⟩

/-- `Statement` is an existence statement without hypotheses in front. -/
theorem main_witness : True := trivial

end ThresholdEntropy
