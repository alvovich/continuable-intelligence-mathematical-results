import TwoColourRado.Statement

set_option autoImplicit false

namespace TwoColourRado

/-- A colouring without solutions of `x + a y = a b z` in one colour, for `a = m b`. -/
theorem not_forces_product {m b N : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b)
    (h : (N + N / (m * b)) / b + N / (m * b) < b ^ 2) : ¬ Forces (m * b) (m * b * b) N := by
  obtain ⟨a, ha⟩ : ∃ a, a = m * b := ⟨_, rfl⟩
  rw [← ha] at h ⊢
  obtain ⟨T, hT⟩ : ∃ T, T = N / a := ⟨_, rfl⟩
  rw [← hT] at h
  obtain ⟨v, hv⟩ : ∃ v, v = (N + T) / b := ⟨_, rfl⟩
  rw [← hv] at h
  have hba : b ≤ a := by
    rw [ha]
    exact Nat.le_mul_of_pos_left b hm
  have hda : b ∣ a := ⟨m, by rw [ha, mul_comm]⟩
  have ha0 : 0 < a := lt_of_lt_of_le hb hba
  have hbb : b ^ 2 ≤ a * b := by
    rw [pow_two]
    exact Nat.mul_le_mul_right b hba
  intro hF
  obtain ⟨x, hx, y, hy, z, hz, hsol, h1, h2⟩ :=
    hF fun n => decide (n < b ∨ (v < n ∧ ¬ b ∣ n) ∨ a * b ∣ n)
  rw [Finset.mem_Icc] at hx hy hz
  have h1' := decide_eq_decide.1 h1
  have h2' := decide_eq_decide.1 h2
  have hax : a ∣ x := by
    have h3 : a ∣ x + a * y := by
      rw [hsol, mul_assoc]
      exact dvd_mul_right a _
    exact (Nat.dvd_add_left (dvd_mul_right a y)).1 h3
  obtain ⟨t, rfl⟩ := hax
  have htyz : t + y = b * z := by
    refine Nat.eq_of_mul_eq_mul_left ha0 ?_
    rw [mul_add, hsol, mul_assoc]
  have ht0 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp at hx
    · exact ht
  have htT : t ≤ T := by
    rw [hT, Nat.le_div_iff_mul_le ha0, mul_comm]
    exact hx.2
  have hzv : z ≤ v := by
    rw [hv, Nat.le_div_iff_mul_le hb, mul_comm, ← htyz]
    omega
  have hmul : a * b ∣ a * t ↔ b ∣ t := Nat.mul_dvd_mul_iff_left ha0
  by_cases hbt : b ∣ t
  · have hxr : a * t < b ∨ (v < a * t ∧ ¬ b ∣ a * t) ∨ a * b ∣ a * t :=
      Or.inr (Or.inr (hmul.2 hbt))
    have hyr := h1'.1 hxr
    have hzr := h2'.1 hyr
    have hby : b ∣ y := (Nat.dvd_add_right hbt).1 (htyz ▸ dvd_mul_right b z)
    have hbz : a * b ≤ y := by
      rcases hyr with h3 | h3 | h3
      · exact absurd (Nat.le_of_dvd hy.1 hby) (not_le.2 h3)
      · exact absurd hby h3.2
      · exact Nat.le_of_dvd hy.1 h3
    rcases hzr with h3 | h3 | h3
    · have h4 : b * z ≤ b * b := Nat.mul_le_mul_left b h3.le
      rw [pow_two] at hbb
      omega
    · exact absurd hzv (not_le.2 h3.1)
    · have h4 := Nat.le_of_dvd hz.1 h3
      omega
  · have hxb : ¬ (a * t < b ∨ (v < a * t ∧ ¬ b ∣ a * t) ∨ a * b ∣ a * t) := by
      rintro (h3 | h3 | h3)
      · have := Nat.le_mul_of_pos_right a ht0
        omega
      · exact h3.2 (hda.trans (dvd_mul_right a t))
      · exact hbt (hmul.1 h3)
    have hyb := fun h3 => hxb (h1'.2 h3)
    have hzb := fun h3 => hyb (h2'.2 h3)
    have hby : ¬ b ∣ y := fun h3 => hbt ((Nat.dvd_add_left h3).1 (htyz ▸ dvd_mul_right b z))
    have hyv : y ≤ v := by
      by_contra h3
      exact hyb (Or.inr (Or.inl ⟨not_le.1 h3, hby⟩))
    have hzlt : b ≤ z := by
      by_contra h3
      exact hzb (Or.inl (not_le.1 h3))
    have h4 : b * b ≤ b * z := Nat.mul_le_mul_left b hzlt
    rw [pow_two] at h
    omega

/-- Conjecture 3.7 fails for `a = m b`, `m ≥ 2`, `b ≥ m² + m + 1`. -/
theorem main_product : StatementProduct := by
  intro m b hm hb
  have hb1 : 1 ≤ b := by omega
  have hab : 2 * b ≤ m * b := Nat.mul_le_mul_right b hm
  have hF : ¬ Forces (m * b) (m * b * b) ((m * b) ^ 2) := by
    refine not_forces_product (by omega) hb1 ?_
    have ha0 : 0 < m * b := Nat.mul_pos (by omega) hb1
    have h1 : (m * b) ^ 2 / (m * b) = m * b := by
      rw [pow_two, Nat.mul_div_cancel _ ha0]
    have h2 : ((m * b) ^ 2 + m * b) / b = m * (m * b) + m := by
      have : (m * b) ^ 2 + m * b = (m * (m * b) + m) * b := by ring
      rw [this, Nat.mul_div_cancel _ hb1]
    rw [h1, h2]
    nlinarith
  exact ⟨by omega, hF, fun h => hF h.1⟩

end TwoColourRado
