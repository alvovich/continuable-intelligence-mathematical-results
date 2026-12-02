import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-! # Scaling a quadratic form -/

open scoped BigOperators

namespace SparseMomentExtension

variable {ι : Type*} [Fintype ι]

/-- The function on lifted coordinates represented by a Gram matrix. -/
def quadraticForm (A : ι → ι → ℝ) (p : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * (p i * p j)

theorem quadratic_scale (A : ι → ι → ℝ) (c : ℝ) (p : ι → ℝ) :
    quadraticForm A (fun i ↦ c * p i) = c ^ 2 * quadraticForm A p := by
  simp only [quadraticForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end SparseMomentExtension
