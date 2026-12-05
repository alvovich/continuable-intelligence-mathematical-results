import EightBound.Upper

/-! # Two sign vectors: parity -/

set_option autoImplicit false

namespace EightBound

open Matrix

theorem B_self_nonneg (x : Fin 8 → ℤ) : 0 ≤ B x x := by
  have h1 := four_B x x
  have h2 : 0 ≤ ∑ c, coord x c * coord x c := Finset.sum_nonneg fun c _ => mul_self_nonneg _
  omega

theorem B_eq_zero {x : Fin 8 → ℤ} (h : B x x = 0) (y : Fin 8 → ℤ) : B y x = 0 := by
  have h1 := four_B x x
  rw [h, mul_zero] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_self_nonneg (coord x c)).1 h1.symm
  have h3 : ∀ c, coord x c = 0 := fun c => mul_self_eq_zero.1 (h2 c (Finset.mem_univ c))
  have h4 := four_B y x
  simp only [h3, mul_zero, Finset.sum_const_zero] at h4
  omega

theorem tau_add (u w : Fin 120 → ℤ) : tau (fun l => u l + w l) = tau u + tau w := by
  simp only [tau, add_smul, Finset.sum_add_distrib]

theorem tau_sub (u w : Fin 120 → ℤ) : tau (fun l => u l - w l) = tau u - tau w := by
  simp only [tau, sub_smul, Finset.sum_sub_distrib]

/-- The combination of the roots with signs is twice a lattice vector. -/
theorem signs_even {a : Fin 120 → ℤ} (ha : ∀ l, a l = 1 ∨ a l = -1) :
    ∃ z : Fin 8 → ℤ, tau a = (2 : ℤ) • z := by
  have h : ∀ i, 2 ∣ tau a i := by
    intro i
    have h1 : tau a i = ∑ l, cz l i + ∑ l, (a l - 1) * cz l i := by
      rw [tau_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [h1]
    refine dvd_add (sum_cz_even i) (Finset.dvd_sum fun l _ => Dvd.dvd.mul_right ?_ _)
    rcases ha l with h | h <;> rw [h] <;> norm_num
  choose z hz using h
  exact ⟨z, funext fun i => by rw [hz, Pi.smul_apply, smul_eq_mul]⟩

/-- **The bound for two sign vectors**, multiplied by six. -/
theorem signs_le {a b : Fin 120 → ℤ} (ha : ∀ l, a l = 1 ∨ a l = -1)
    (hb : ∀ l, b l = 1 ∨ b l = -1) : 3 * B (tau a) (tau b) - 13 * ∑ l, a l * b l ≤ 6104 := by
  let u : Fin 120 → ℤ := fun l => (a l + b l) / 2
  let w : Fin 120 → ℤ := fun l => (a l - b l) / 2
  have hau : ∀ l, a l = u l + w l ∧ b l = u l - w l ∧ (u l = -1 ∨ u l = 0 ∨ u l = 1) ∧
      a l * b l = 1 - 2 * (1 - u l ^ 2) := by
    intro l
    simp only [u, w]
    rcases ha l with h1 | h1 <;> rcases hb l with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have hτa : tau a = tau u + tau w := by
    rw [← tau_add]
    exact congrArg tau (funext fun l => (hau l).1)
  have hτb : tau b = tau u - tau w := by
    rw [← tau_sub]
    exact congrArg tau (funext fun l => (hau l).2.1)
  have hu : IsT u := fun l => (hau l).2.2.1
  have h1 : 3 * B (tau a) (tau b) - 13 * ∑ l, a l * b l =
      g u - 3 * B (tau w) (tau w) - 1560 := by
    have h2 : ∑ l, a l * b l = 120 - 2 * ∑ l, (1 - u l ^ 2) := by
      rw [Finset.mul_sum, show (120 : ℤ) = ∑ _l : Fin 120, 1 by simp, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => (hau l).2.2.2
    rw [h2, hτa, hτb, g, B_add_left, B_sub_right, B_sub_right, B_comm (tau w) (tau u)]
    ring
  rw [h1]
  have hδ := B_self_nonneg (tau w)
  rcases good hu with h | ⟨-, -, h⟩
  · omega
  · obtain ⟨z, hz⟩ := signs_even ha
    have hw : tau w = (2 : ℤ) • z - tau u := by rw [← hz, hτa, add_sub_cancel_left]
    have hmod : B (tau w) (tau w) = 4 * (B z z - B z (tau u)) + B (tau u) (tau u) := by
      rw [hw, B_sub_left, B_sub_right, B_sub_right, B_smul_left, B_smul_left, B_smul_right,
        B_smul_right, B_comm (tau u) z]
      ring
    rcases h with ⟨h, h4, l, hl⟩ | ⟨h, h4⟩
    · have hne : B (tau w) (tau w) ≠ 0 := by
        intro h0
        have h5 := B_eq_zero h0 (cz l)
        rw [hw, B_sub_right, B_smul_right] at h5
        rw [p] at hl
        omega
      omega
    · omega

/-- **Signs that attain the bound.** -/
theorem signs_eq : 3 * B (tau (signOf aN)) (tau (signOf bN)) -
    13 * ∑ l, signOf aN l * signOf bN l = 6104 := by
  have h1 : ∀ i, ∑ l, signOf aN l * cz l i = ![92, 130, 182, 260, 208, 156, 104, 52] i := by
    decide +kernel
  have h2 : ∀ i, ∑ l, signOf bN l * cz l i = ![90, 130, 182, 260, 208, 156, 104, 52] i := by
    decide +kernel
  have h3 : ∑ l, signOf aN l * signOf bN l = 76 := by decide +kernel
  have h4 : tau (signOf aN) = ![92, 130, 182, 260, 208, 156, 104, 52] :=
    funext fun i => (tau_apply _ i).trans (h1 i)
  have h5 : tau (signOf bN) = ![90, 130, 182, 260, 208, 156, 104, 52] :=
    funext fun i => (tau_apply _ i).trans (h2 i)
  have h6 : ∑ i, (![92, 130, 182, 260, 208, 156, 104, 52] : Fin 8 → ℤ) i *
      ∑ j, entry i j * (![90, 130, 182, 260, 208, 156, 104, 52] : Fin 8 → ℤ) j = 2364 := by
    decide +kernel
  rw [h3, h4, h5, B_eq]
  change 3 * (∑ i, (![92, 130, 182, 260, 208, 156, 104, 52] : Fin 8 → ℤ) i *
      ∑ j, entry i j * (![90, 130, 182, 260, 208, 156, 104, 52] : Fin 8 → ℤ) j) - 13 * 76 = 6104
  rw [h6]
  norm_num

theorem signOf_or (N : ℕ) (l : Fin 120) : signOf N l = 1 ∨ signOf N l = -1 := by
  unfold signOf
  split_ifs <;> simp

end EightBound
