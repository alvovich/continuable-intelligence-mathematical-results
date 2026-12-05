import TwoColourRado.Statement

set_option autoImplicit false

namespace TwoColourRado

/-- The arithmetic of the lower bound. -/
theorem lower_arith {q T : ℕ} (hq : 2 ≤ q) (hT : 2 * T + 1 ≤ q ^ 2) :
    T / q + (T + T / q) / q < q := by
  obtain ⟨J, hJ⟩ : ∃ J, J = T / q := ⟨_, rfl⟩
  rw [← hJ]
  by_contra hno
  push Not at hno
  have h1 : J * q ≤ T := by
    rw [hJ]
    exact Nat.div_mul_le_self T q
  have hJq : J ≤ q := by nlinarith
  have h2 : (q - J) * q ≤ T + J := by
    have h3 : q - J ≤ (T + J) / q := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).1 h3
  obtain ⟨d, hd⟩ : ∃ d, q = J + d := ⟨q - J, by omega⟩
  have hd' : q - J = d := by omega
  rw [hd'] at h2
  rcases Nat.lt_or_ge (2 * J) q with h3 | h3
  · have h4 : J + 1 ≤ d := by omega
    subst hd
    nlinarith
  · nlinarith

/-- A colouring without solutions of `x + q y = q² z` in one colour. -/
theorem not_forces_square {q N : ℕ} (hq : 2 ≤ q) (hN : 2 * (N / q) + 1 ≤ q ^ 2) :
    ¬ Forces q (q ^ 2) N := by
  have harith := lower_arith hq hN
  obtain ⟨T, hT⟩ : ∃ T, T = N / q := ⟨_, rfl⟩
  rw [← hT] at harith
  obtain ⟨J, hJ⟩ : ∃ J, J = T / q := ⟨_, rfl⟩
  rw [← hJ] at harith
  have hq0 : 0 < q := by omega
  have hJq : J < q := lt_of_le_of_lt (Nat.le_add_right _ _) harith
  obtain ⟨E, hE⟩ : ∃ E, E = (T + J) / q := ⟨_, rfl⟩
  rw [← hE] at harith
  intro hF
  obtain ⟨x, hx, y, hy, z, hz, hsol, h1, h2⟩ :=
    hF fun n => decide (n < q ∨ q ^ 2 ∣ n ∨
      (¬ q ∣ n ∧ ¬ (1 ≤ n / q ∧ n / q ≤ J ∧ n % q ≤ J)))
  rw [Finset.mem_Icc] at hx hy hz
  have h1' := decide_eq_decide.1 h1
  have h2' := decide_eq_decide.1 h2
  have hax : q ∣ x := by
    have h3 : q ∣ x + q * y := by
      rw [hsol, pow_two, mul_assoc]
      exact dvd_mul_right q _
    exact (Nat.dvd_add_left (dvd_mul_right q y)).1 h3
  obtain ⟨t, rfl⟩ := hax
  have htyz : t + y = q * z := by
    refine Nat.eq_of_mul_eq_mul_left hq0 ?_
    rw [mul_add, hsol]
    ring
  have ht0 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp at hx
    · exact ht
  have htT : t ≤ T := by
    rw [hT, Nat.le_div_iff_mul_le hq0, mul_comm]
    exact hx.2
  have hmul : q ^ 2 ∣ q * t ↔ q ∣ t := by
    rw [pow_two]
    exact Nat.mul_dvd_mul_iff_left hq0
  by_cases hqt : q ∣ t
  · have hyr := h1'.1 (Or.inr (Or.inl (hmul.2 hqt)))
    have hzr := h2'.1 hyr
    have hqy : q ∣ y := (Nat.dvd_add_right hqt).1 (htyz ▸ dvd_mul_right q z)
    have hq2 : q ^ 2 ∣ y := by
      rcases hyr with h3 | h3 | h3
      · exact absurd (Nat.le_of_dvd hy.1 hqy) (not_le.2 h3)
      · exact h3
      · exact absurd hqy h3.1
    obtain ⟨j, rfl⟩ := hq2
    obtain ⟨s, rfl⟩ := hqt
    have hs0 : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · simp at ht0
      · exact hs
    have hj0 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp at hy
      · exact hj
    have hsJ : s ≤ J := by
      rw [hJ, Nat.le_div_iff_mul_le hq0, mul_comm]
      exact htT
    have hjJ : j ≤ J := by
      rw [hJ, Nat.le_div_iff_mul_le hq0, hT, Nat.le_div_iff_mul_le hq0]
      calc j * q * q = q ^ 2 * j := by ring
        _ ≤ N := hy.2
    have hzs : z = s + q * j := by
      refine Nat.eq_of_mul_eq_mul_left hq0 ?_
      rw [← htyz]
      ring
    subst hzs
    have hmod : (s + q * j) % q = s := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hdiv : (s + q * j) / q = j := by
      rw [Nat.add_mul_div_left _ _ hq0, Nat.div_eq_of_lt (by omega), zero_add]
    rcases hzr with h3 | h3 | h3
    · have := Nat.le_mul_of_pos_right q hj0
      omega
    · have h4 : q ∣ s + q * j := (Dvd.intro_left (q ^ 1) (by ring)).trans h3
      have h5 := (Nat.dvd_add_left (dvd_mul_right q j)).1 h4
      have h6 := Nat.le_of_dvd hs0 h5
      omega
    · exact h3.2 ⟨by omega, by omega, by omega⟩
  · have hxb : ¬ (q * t < q ∨ q ^ 2 ∣ q * t ∨
        (¬ q ∣ q * t ∧ ¬ (1 ≤ q * t / q ∧ q * t / q ≤ J ∧ q * t % q ≤ J))) := by
      rintro (h3 | h3 | h3)
      · have := Nat.le_mul_of_pos_right q ht0
        omega
      · exact hqt (hmul.1 h3)
      · exact h3.1 (dvd_mul_right q t)
    have hyb := fun h3 => hxb (h1'.2 h3)
    have hzb := fun h3 => hyb (h2'.2 h3)
    have hqy : ¬ q ∣ y := fun h3 => hqt ((Nat.dvd_add_left h3).1 (htyz ▸ dvd_mul_right q z))
    have hyS : 1 ≤ y / q ∧ y / q ≤ J ∧ y % q ≤ J := by
      by_contra h3
      exact hyb (Or.inr (Or.inr ⟨hqy, h3⟩))
    have hzq : q ≤ z := by
      by_contra h3
      exact hzb (Or.inl (not_le.1 h3))
    obtain ⟨j, hj⟩ : ∃ j, j = y / q := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = y % q := ⟨_, rfl⟩
    rw [← hj, ← hs] at hyS
    have hys : y = q * j + s := by
      rw [hj, hs, Nat.div_add_mod]
    have h5 : z - j ≤ E := by
      rw [hE, Nat.le_div_iff_mul_le hq0]
      obtain ⟨d, hd⟩ : ∃ d, z = j + d := ⟨z - j, by omega⟩
      have hd' : z - j = d := by omega
      rw [hd']
      rw [hys, hd] at htyz
      have : t + s = q * d := by nlinarith
      calc d * q = q * d := mul_comm _ _
        _ = t + s := this.symm
        _ ≤ T + J := by omega
    omega

end TwoColourRado
