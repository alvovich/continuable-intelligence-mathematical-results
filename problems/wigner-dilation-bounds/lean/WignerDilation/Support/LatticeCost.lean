import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Exact continuation cost and rounding on the integer frequency lattice -/

namespace WignerDilation.Support.LatticeCost

open scoped BigOperators

/-- The nonnegative excess of the second moment over the first moment. -/
def cost (n : ℤ) : ℤ := n * (n - 1)

/-- Every integer frequency has nonnegative continuation cost. -/
theorem cost_nonneg (n : ℤ) : 0 ≤ cost n := by
  unfold cost
  by_cases h : n ≤ 0
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)

/-- Zero cost singles out exactly the two binary frequencies. -/
theorem cost_eq_zero_iff (n : ℤ) : cost n = 0 ↔ n = 0 ∨ n = 1 := by
  simp [cost, mul_eq_zero, sub_eq_zero]

/-- There is a uniform spectral gap of two outside the binary frequencies. -/
theorem two_le_cost (n : ℤ) (h₀ : n ≠ 0) (h₁ : n ≠ 1) : 2 ≤ cost n := by
  unfold cost
  by_cases h : n ≤ 0
  · have : n ≤ -1 := by omega
    nlinarith
  · have : 2 ≤ n := by omega
    nlinarith

/-- Rounding an integer frequency to the adjacent binary endpoint. -/
def round (n : ℤ) : ℤ := if n ≤ 0 then 0 else 1

/-- The rounded frequency is binary. -/
theorem round_binary (n : ℤ) : round n = 0 ∨ round n = 1 := by
  unfold round
  split_ifs <;> simp

/-- Pointwise rounding loses at most one half of the continuation cost. -/
theorem round_error (n : ℤ) : 2 * |n - round n| ≤ cost n := by
  unfold round cost
  split_ifs with h
  · rw [sub_zero, abs_of_nonpos h]
    have h' : n = 0 ∨ n ≤ -1 := by omega
    rcases h' with rfl | h'
    · norm_num
    · nlinarith
  · have h' : 1 ≤ n := by omega
    rw [abs_of_nonneg (by omega)]
    have h'' : n = 1 ∨ 2 ≤ n := by omega
    rcases h'' with rfl | h''
    · norm_num
    · nlinarith

variable {ι : Type*} [Fintype ι]

/-- The torus cost is the sum of the coordinate costs. -/
def totalCost (n : ι → ℤ) : ℤ := ∑ a, cost (n a)

/-- The torus cost is nonnegative, including the zero-dimensional torus. -/
theorem totalCost_nonneg (n : ι → ℤ) : 0 ≤ totalCost n :=
  Finset.sum_nonneg fun _ _ => cost_nonneg _

/-- Zero cost is precisely the binary cube, without a nonempty index hypothesis. -/
theorem totalCost_eq_zero_iff (n : ι → ℤ) :
    totalCost n = 0 ↔ ∀ a, n a = 0 ∨ n a = 1 := by
  simp only [totalCost, Finset.sum_eq_zero_iff_of_nonneg (fun a _ => cost_nonneg (n a)),
    Finset.mem_univ, forall_true_left, cost_eq_zero_iff]

/-- The gap persists in every torus dimension. -/
theorem two_le_totalCost (n : ι → ℤ) (h : ∃ a, n a ≠ 0 ∧ n a ≠ 1) :
    2 ≤ totalCost n := by
  classical
  obtain ⟨a, h₀, h₁⟩ := h
  exact (two_le_cost (n a) h₀ h₁).trans
    (Finset.single_le_sum (fun b _ => cost_nonneg (n b)) (Finset.mem_univ a))

/-- Rounding all coordinates gives the quantitative compatibility estimate. -/
theorem total_round_error (n : ι → ℤ) :
    2 * ∑ a, |n a - round (n a)| ≤ totalCost n := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => round_error (n a)

end WignerDilation.Support.LatticeCost
