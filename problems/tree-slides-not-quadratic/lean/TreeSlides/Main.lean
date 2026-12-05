import TreeSlides.ValveKLower
import TreeSlides.Valve3Lower
import TreeSlides.Upper

/-!
# The theorems
-/

set_option autoImplicit false

namespace TreeSlides

/-- For every `k ≥ 3` some distances are at least cubic. -/
theorem mainCubic : StatementCubic := by
  intro k hk p hp
  have hkp : k ≤ k * p := Nat.le_mul_of_pos_right k hp
  rcases Nat.lt_or_ge k 4 with h | h
  · obtain rfl : k = 3 := by omega
    obtain ⟨V, i1, i2, G, X, Y, h1, h2, h3, h4⟩ := Valve3.cubic_lower p hp
    exact ⟨V, i1, i2, G, X, Y, h1, by omega, h3, h4⟩
  · obtain ⟨V, i1, i2, G, X, Y, h1, h2, h3, h4⟩ := ValveK.cubic_lower k h p hp
    refine ⟨V, i1, i2, G, X, Y, h1, ?_, h3, h4⟩
    have e1 : (16 * k - 8) * p ≤ 16 * k * p := Nat.mul_le_mul_right _ (by omega)
    have e2 : 16 * k * p = 16 * (k * p) := by ring
    have e3 : 34 * k * p = 34 * (k * p) := by ring
    omega

/-- For every fixed `k ≥ 3` a quadratic number of slides does not suffice. -/
theorem main : Statement := by
  rintro k hk ⟨C, hC⟩
  set D := (34 * k) ^ 2 * C with hD
  set p := D + 1 with hpdef
  obtain ⟨V, i1, i2, G, X, Y, hT, hcard, hR, hlow⟩ := mainCubic k hk p (by omega)
  obtain ⟨M, hM, hroute⟩ := hC V G hT X Y hR
  have h1 := hlow M hroute
  have h3 : Fintype.card V ^ 2 ≤ (34 * k * p) ^ 2 := Nat.pow_le_pow_left hcard 2
  have h4 : p ^ 3 ≤ C * (34 * k * p) ^ 2 := h1.trans (hM.trans (Nat.mul_le_mul_left _ h3))
  have h5 : C * (34 * k * p) ^ 2 = D * p ^ 2 := by rw [hD]; ring
  have h6 : p ^ 3 = D * p ^ 2 + p ^ 2 := by
    rw [hpdef]; ring
  have h7 : 0 < p ^ 2 := Nat.pow_pos (by omega)
  omega

/-- A cubic number of slides suffices on all trees, for every `k ≥ 2`. -/
theorem mainUpper : StatementUpper := cubicBound

end TreeSlides
