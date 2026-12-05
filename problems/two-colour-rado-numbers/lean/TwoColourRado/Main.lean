import TwoColourRado.Product
import TwoColourRado.Lower
import TwoColourRado.Upper

set_option autoImplicit false

namespace TwoColourRado

/-- The value in the form `q ⌈q² / 2⌉`. -/
theorem value_eq (q : ℕ) :
    (if Even q then q ^ 3 / 2 else (q ^ 3 + q) / 2) = q * ((q ^ 2 + 1) / 2) := by
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    have h1 : (k + k) ^ 3 = (4 * k ^ 3) * 2 := by ring
    have h2 : (k + k) ^ 2 + 1 = 1 + 2 * (2 * k ^ 2) := by ring
    rw [h1, Nat.mul_div_cancel _ (by norm_num), h2, Nat.add_mul_div_left _ _ (by norm_num)]
    norm_num
    ring
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.1 h
    have h1 : (2 * k + 1) ^ 3 + (2 * k + 1) = ((2 * k + 1) * (2 * k ^ 2 + 2 * k + 1)) * 2 := by
      ring
    have h2 : (2 * k + 1) ^ 2 + 1 = (2 * k ^ 2 + 2 * k + 1) * 2 := by ring
    rw [h1, Nat.mul_div_cancel _ (by norm_num), h2, Nat.mul_div_cancel _ (by norm_num)]

theorem param_exists {q : ℕ} (hq : 2 ≤ q) : ∃ J K, Param q ((q ^ 2 + 1) / 2) J K := by
  rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hT : ((k + k) ^ 2 + 1) / 2 = 2 * k ^ 2 := by
      have h2 : (k + k) ^ 2 + 1 = 1 + 2 * (2 * k ^ 2) := by ring
      rw [h2, Nat.add_mul_div_left _ _ (by norm_num)]
      norm_num
    rw [hT]
    refine ⟨k, k, ⟨hq, by omega, by nlinarith, by nlinarith, by nlinarith, rfl, le_rfl,
      by omega, by nlinarith, fun h => ?_⟩⟩
    have hk : 2 ≤ k := by
      by_contra hk
      have : k = 1 := by omega
      subst this
      norm_num at h
    nlinarith
  · have hT : ((2 * k + 1) ^ 2 + 1) / 2 = 2 * k ^ 2 + 2 * k + 1 := by
      have h2 : (2 * k + 1) ^ 2 + 1 = (2 * k ^ 2 + 2 * k + 1) * 2 := by ring
      rw [h2, Nat.mul_div_cancel _ (by norm_num)]
    rw [hT]
    have hk : 1 ≤ k := by omega
    refine ⟨k, k + 1, ⟨hq, hk, by nlinarith, by nlinarith, by nlinarith, by omega, by omega,
      le_rfl, by nlinarith, fun _ => by nlinarith⟩⟩

theorem forces_square {q : ℕ} (hq : 2 ≤ q) : Forces q (q ^ 2) (q * ((q ^ 2 + 1) / 2)) := by
  obtain ⟨J, K, p⟩ := param_exists hq
  obtain ⟨T, hT⟩ : ∃ T, T = (q ^ 2 + 1) / 2 := ⟨_, rfl⟩
  rw [← hT] at p ⊢
  intro χ
  by_contra hno
  refine not_free p χ fun t y z ht htT hy hyT h hc => hno ?_
  have hmul := p.le_mul
  have hTT : 2 * T ≤ q * T := Nat.mul_le_mul_right T hq
  have hz1 : 1 ≤ z := by
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · omega
    · exact hz
  have hzT : z ≤ q * T := by
    have h1 : 2 * z ≤ q * z := Nat.mul_le_mul_right z hq
    omega
  refine ⟨q * t, Finset.mem_Icc.2 ⟨Nat.mul_pos (by omega) ht, Nat.mul_le_mul_left q htT⟩, y,
    Finset.mem_Icc.2 ⟨hy, hyT⟩, z, Finset.mem_Icc.2 ⟨hz1, hzT⟩, ?_, hc.1, hc.2⟩
  calc q * t + q * y = q * (t + y) := by ring
    _ = q ^ 2 * z := by rw [h]; ring

/-- Conjecture 6.1. -/
theorem main_square : StatementSquare := by
  intro q hq
  rw [value_eq]
  refine ⟨forces_square hq, fun N hN => ?_⟩
  by_contra hlt
  push Not at hlt
  refine not_forces_square hq ?_ hN
  have h1 : N / q < (q ^ 2 + 1) / 2 := by
    rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm]
    exact hlt
  omega

end TwoColourRado
