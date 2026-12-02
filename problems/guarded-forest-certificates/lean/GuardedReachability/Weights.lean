import GuardedReachability.Policy
import Mathlib.Algebra.BigOperators.Field

namespace GuardedReachability

open scoped BigOperators

variable {E A : Type*} [Fintype E] [Fintype A]

/-- The effective nonnegative coefficient for one edge and one label.
The edge index is the set of nonroots of a selected underlying forest. -/
def unnormalizedEdge (weight : E → A → ℝ) (r : A → ℕ) (x : ℝ) (e : E) : ℝ :=
  ∑ a, weight e a * x ^ r a

/-- Expand a forest's product of rank-policy transitions with a common
normalizer Z. Each summand carries one label at each edge. Zero weights
discard disabled actions and labels that cannot realize their edge. -/
theorem normalizedForestWeight [DecidableEq E] (weight : E → A → ℝ) (r : A → ℕ)
    (x Z : ℝ) :
    (∏ e, unnormalizedEdge weight r x e / Z) =
      (∑ label : E → A, (∏ e, weight e (label e)) * x ^ (∑ e, r (label e))) /
        Z ^ Fintype.card E := by
  classical
  simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, inv_pow]
  congr 1
  unfold unnormalizedEdge
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun label _ => by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- A common per-forest normalization cancels in the harmonic quotient. -/
theorem cancel_normalization {I J : Type*} (B : Finset I) (D : Finset J)
    (badWeight : I → ℝ) (totalWeight : J → ℝ) {Z : ℝ} (hZ : Z ≠ 0) :
    (∑ i ∈ B, badWeight i / Z) / (∑ j ∈ D, totalWeight j / Z) =
      (∑ i ∈ B, badWeight i) / (∑ j ∈ D, totalWeight j) := by
  rw [← Finset.sum_div, ← Finset.sum_div]
  by_cases hD : (∑ j ∈ D, totalWeight j) = 0
  · simp [hD]
  · field_simp

end GuardedReachability
