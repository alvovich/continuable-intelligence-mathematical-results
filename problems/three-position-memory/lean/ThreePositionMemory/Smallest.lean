import Mathlib.Tactic

/-! # The smallest one-bit case

With one memory bit the memory alphabet has `2 ^ 1 = 2` symbols. The position alphabet
size `K = 3` is the least size that the memory alphabet neither divides nor covers.
-/

namespace ThreePositionMemory

/-- The memory alphabet with `m` bits neither divides nor covers `K` positions. -/
def NeitherDividesNorCovers (m K : ℕ) : Prop := ¬ 2 ^ m ∣ K ∧ 2 ^ m < K

/-- `K = 3` is the smallest position alphabet that one memory bit neither divides nor
covers. -/
theorem three_smallest_one_bit : IsLeast {K : ℕ | NeitherDividesNorCovers 1 K} 3 := by
  refine ⟨⟨by decide, by norm_num⟩, fun K hK => ?_⟩
  have h : 2 ^ 1 < K := hK.2
  rw [pow_one] at h
  omega

end ThreePositionMemory
