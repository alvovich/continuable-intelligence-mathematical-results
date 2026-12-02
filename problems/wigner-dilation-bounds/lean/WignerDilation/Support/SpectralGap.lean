import WignerDilation.Support.LatticeCost
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Positive lattice moments, exact zero cost, and the binary spectral gap -/

namespace WignerDilation.Support.SpectralGap

open scoped BigOperators

/-- Every summable nonnegative weighted lattice cost is nonnegative. -/
theorem cost_nonnegative (w : ℤ → ℝ) (hw : ∀ n, 0 ≤ w n) {c : ℝ}
    (hc : HasSum (fun n => (LatticeCost.cost n : ℝ) * w n) c) : 0 ≤ c := by
  have h := sum_le_hasSum (s := ∅) (fun n _ =>
    mul_nonneg (by exact_mod_cast LatticeCost.cost_nonneg n) (hw n)) hc
  simpa using h

/-- Zero weighted cost annihilates every nonbinary frequency individually. -/
theorem zero_cost_iff (w : ℤ → ℝ) (hw : ∀ n, 0 ≤ w n) {c : ℝ}
    (hc : HasSum (fun n => (LatticeCost.cost n : ℝ) * w n) c) :
    c = 0 ↔ ∀ n, n ≠ 0 → n ≠ 1 → w n = 0 := by
  constructor
  · intro hz n h₀ h₁
    have hn : (0 : ℝ) < LatticeCost.cost n := by
      have := LatticeCost.two_le_cost n h₀ h₁
      exact_mod_cast (show 0 < LatticeCost.cost n by omega)
    have hle := le_hasSum hc n (fun j _ =>
      mul_nonneg (by exact_mod_cast LatticeCost.cost_nonneg j) (hw j))
    rw [hz] at hle
    nlinarith [hw n]
  · intro h
    have hz (n : ℤ) : (LatticeCost.cost n : ℝ) * w n = 0 := by
      by_cases h₀ : n = 0
      · simp [h₀, LatticeCost.cost]
      by_cases h₁ : n = 1
      · simp [h₁, LatticeCost.cost]
      rw [h n h₀ h₁, mul_zero]
    have hh : HasSum (fun n => (LatticeCost.cost n : ℝ) * w n) 0 := by
      simpa only [hz] using (hasSum_zero : HasSum (fun _ : ℤ => (0 : ℝ)) 0)
    exact hc.unique hh

/-- The first and second moments give the exact excess, with no total-mass assumption. -/
theorem moment_gap (w : ℤ → ℝ) (hw : ∀ n, 0 ≤ w n) {p e : ℝ}
    (hp : HasSum (fun (n : ℤ) => (n : ℝ) * w n) p)
    (he : HasSum (fun (n : ℤ) => (n : ℝ) ^ 2 * w n) e) :
    p ≤ e ∧ (e = p ↔ ∀ n, n ≠ 0 → n ≠ 1 → w n = 0) := by
  have hc : HasSum (fun n => (LatticeCost.cost n : ℝ) * w n) (e - p) := by
    refine (he.sub hp).congr_fun fun n => ?_
    simp only [LatticeCost.cost, Int.cast_mul, Int.cast_sub, Int.cast_one]
    ring
  exact ⟨sub_nonneg.mp (cost_nonnegative w hw hc),
    (sub_eq_zero.symm).trans (zero_cost_iff w hw hc)⟩

end WignerDilation.Support.SpectralGap
