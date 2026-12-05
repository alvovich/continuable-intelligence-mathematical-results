import TwoColourRado.Main

set_option autoImplicit false

namespace TwoColourRado

/-- The parameters of the upper bound as quotients. -/
theorem param_floor {q T J K : ℕ} (hq : 2 ≤ q) (hT : T = (q ^ 2 + 1) / 2) (hJ : J = T / q)
    (hK : K = (T + J) / q) : J = q / 2 ∧ Param q T J K := by
  have hq0 : 0 < q := by omega
  rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hT' : T = 2 * k ^ 2 := by
      have h2 : (k + k) ^ 2 + 1 = 1 + 2 * (2 * k ^ 2) := by ring
      rw [hT, h2, Nat.add_mul_div_left _ _ (by norm_num)]
      norm_num
    have hJ' : J = k := by
      rw [hJ, hT']
      exact Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
    have hK' : K = k := by
      rw [hK, hT', hJ']
      exact Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
    obtain ⟨J₀, K₀, p⟩ := param_exists hq
    have e1 := p.hsum
    have e2 := p.hJK
    have e3 := p.hKJ
    have eJ : J₀ = J := by omega
    have eK : K₀ = K := by omega
    rw [← hT, eJ, eK] at p
    exact ⟨by omega, p⟩
  · have hT' : T = 2 * k ^ 2 + 2 * k + 1 := by
      have h2 : (2 * k + 1) ^ 2 + 1 = (2 * k ^ 2 + 2 * k + 1) * 2 := by ring
      rw [hT, h2, Nat.mul_div_cancel _ (by norm_num)]
    have hJ' : J = k := by
      rw [hJ, hT']
      exact Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
    have hK' : K = k + 1 := by
      rw [hK, hT', hJ']
      exact Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
    obtain ⟨J₀, K₀, p⟩ := param_exists hq
    have e1 := p.hsum
    have e2 := p.hJK
    have e3 := p.hKJ
    have eJ : J₀ = J := by omega
    have eK : K₀ = K := by omega
    rw [← hT, eJ, eK] at p
    exact ⟨by omega, p⟩

/-- The form of the solutions. -/
theorem solution_iff {a b x y z : ℕ} (ha : 1 ≤ a) :
    x + a * y = a * b * z ↔ ∃ t, x = a * t ∧ t + y = b * z := by
  constructor
  · intro h
    have h3 : a ∣ x + a * y := by
      rw [h, mul_assoc]
      exact dvd_mul_right a _
    obtain ⟨t, rfl⟩ := (Nat.dvd_add_left (dvd_mul_right a y)).1 h3
    refine ⟨t, rfl, Nat.eq_of_mul_eq_mul_left ha ?_⟩
    rw [mul_add, h, mul_assoc]
  · rintro ⟨t, rfl, h⟩
    rw [mul_assoc, ← h, mul_add]

/-- The smallest members of the family. -/
theorem family_min {m b : ℕ} (hm : 2 ≤ m) (hb : m ^ 2 + m + 1 ≤ b) : 7 ≤ b ∧ 14 ≤ m * b := by
  have h1 : 7 ≤ b := by nlinarith
  exact ⟨h1, by nlinarith⟩

end TwoColourRado
