import ChowlaDoubling.Statement

/-!
# Satisfiability of the hypotheses
-/

set_option autoImplicit false

open scoped Pointwise

namespace ChowlaDoubling

/-- The outer hypothesis of `Statement` is satisfiable. -/
theorem statement_witness : ∃ δ _K : ℝ, ∃ _ : 0 < δ, True := ⟨1, 1, one_pos, trivial⟩

/-- The set `{1}` satisfies all hypotheses of `Statement` with `δ = 1` and `K = 1`. -/
theorem inner_witness : ∃ δ K : ℝ, ∃ A A' : Finset ℕ, ∃ (_ : 0 < δ) (_ : A.Nonempty)
    (_ : 0 ∉ A) (_ : A' ⊆ A) (_ : δ * (A.card : ℝ) ≤ A'.card)
    (_ : ((A' + A').card : ℝ) ≤ K * A'.card), True :=
  ⟨1, 1, {1}, {1}, one_pos, Finset.singleton_nonempty 1, by simp, subset_rfl, by simp, by simp,
    trivial⟩

/-- The set `{1}` satisfies the hypotheses of `StatementInterval` with `N = 1`. -/
theorem interval_witness : ∃ (N : ℕ) (A : Finset ℕ) (_ : A.Nonempty) (_ : A ⊆ Finset.Icc 1 N),
    True :=
  ⟨1, {1}, Finset.singleton_nonempty 1, by simp, trivial⟩

/-- The outer hypothesis of `StatementEnergy` and of `StatementTriples` is satisfiable. -/
theorem density_witness : ∃ δ : ℝ, ∃ _ : 0 < δ, True := ⟨1, one_pos, trivial⟩

/-- The set `{1}` satisfies the hypotheses of `StatementEnergy` with `δ = 1`. -/
theorem energy_witness : ∃ A : Finset ℕ, ∃ (_ : A.Nonempty) (_ : 0 ∉ A)
    (_ : (1 : ℝ) * (A.card : ℝ) ^ 3 ≤ A.addEnergy A), True :=
  ⟨{1}, Finset.singleton_nonempty 1, by simp, by
    have : Finset.addEnergy ({1} : Finset ℕ) {1} = 1 := by decide
    rw [this]
    simp, trivial⟩

/-- The set `{1, 2}` satisfies the hypotheses of `StatementTriples` with `δ = 1 / 4`. -/
theorem triples_witness : ∃ A : Finset ℕ, ∃ (_ : A.Nonempty) (_ : 0 ∉ A)
    (_ : (1 / 4 : ℝ) * (A.card : ℝ) ^ 2 ≤
      (((A ×ˢ A).filter fun q => q.1 + q.2 ∈ A).card : ℝ)), True :=
  ⟨{1, 2}, by simp, by simp, by
    have h : ((({1, 2} : Finset ℕ) ×ˢ {1, 2}).filter fun q => q.1 + q.2 ∈ ({1, 2} : Finset ℕ)).card
        = 1 := by decide
    rw [h]
    norm_num, trivial⟩

/-- The minimum of the cosine sum of `{1}` is `-1`. -/
theorem cosSum_one : cosSum {1} (1 / 2) = -1 := by
  have h : 2 * Real.pi * ((1 : ℕ) : ℝ) * (1 / 2) = Real.pi := by
    push_cast
    ring
  rw [cosSum, Finset.sum_singleton, h, Real.cos_pi]

end ChowlaDoubling
