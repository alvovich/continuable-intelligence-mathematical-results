import Mathlib

set_option autoImplicit false

open scoped Pointwise

namespace ChowlaDoubling

/-- The cosine sum with the frequencies in `A`. -/
noncomputable def cosSum (A : Finset ℕ) (x : ℝ) : ℝ := ∑ a ∈ A, Real.cos (2 * Real.pi * a * x)

/-- If a positive proportion of a finite set `A` of positive integers has small doubling, then the
minimum of the cosine sum of `A` is at most `-c |A| ^ (1/3)`, where `c` depends on the proportion
and on the doubling constant only. -/
def Statement : Prop :=
  ∀ δ K : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ A A' : Finset ℕ, A.Nonempty → 0 ∉ A → A' ⊆ A →
    δ * (A.card : ℝ) ≤ A'.card → ((A' + A').card : ℝ) ≤ K * A'.card →
      ∃ x : ℝ, cosSum A x ≤ -(c * (A.card : ℝ) ^ (1 / 3 : ℝ))

/-- For a nonempty set `A` of integers between `1` and `N` the minimum of the cosine sum is at most
`-(|A| ^ 2 / N) ^ (1/3) / 180`. -/
def StatementInterval : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), A.Nonempty → A ⊆ Finset.Icc 1 N →
    ∃ x : ℝ, cosSum A x ≤ -(((A.card : ℝ) ^ 2 / N) ^ (1 / 3 : ℝ) / 180)

/-- If the additive energy of a finite set `A` of positive integers is at least `δ |A| ^ 3`, then
the minimum of the cosine sum of `A` is at most `-c |A| ^ (1/3)`, where `c` depends on `δ` only. -/
def StatementEnergy : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℕ, A.Nonempty → 0 ∉ A →
    δ * (A.card : ℝ) ^ 3 ≤ A.addEnergy A →
      ∃ x : ℝ, cosSum A x ≤ -(c * (A.card : ℝ) ^ (1 / 3 : ℝ))

/-- If at least `δ |A| ^ 2` pairs of elements of a finite set `A` of positive integers have their
sum in `A`, then the minimum of the cosine sum of `A` is at most `-c |A| ^ (1/3)`, where `c`
depends on `δ` only. -/
def StatementTriples : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℕ, A.Nonempty → 0 ∉ A →
    δ * (A.card : ℝ) ^ 2 ≤ (((A ×ˢ A).filter fun q => q.1 + q.2 ∈ A).card : ℝ) →
      ∃ x : ℝ, cosSum A x ≤ -(c * (A.card : ℝ) ^ (1 / 3 : ℝ))

end ChowlaDoubling
