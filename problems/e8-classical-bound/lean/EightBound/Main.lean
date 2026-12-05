import EightBound.Parity
import EightBound.Vectors

/-! # The theorem -/

set_option autoImplicit false

namespace EightBound

/-- The coordinates of a combination of the lines with integer coefficients. -/
theorem comb_coord (a : Line → ℝ) (α : Fin 120 → ℤ) (h : ∀ n, a (idx n) = α n) (c : Fin 8) :
    comb a c = κ * coord (tau α) c := by
  have h1 : comb a c = ∑ l, a l * line l c := by
    rw [comb, WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  have h2 : coord (tau α) c = ∑ n, α n * root (idx n) c := by
    rw [coord]
    simp only [tau_apply, Finset.sum_mul, root_idx, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => by ring
  rw [h1, sum_line, h2, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [h, line_apply, Int.cast_mul]
  ring

/-- The value of integer coefficients. -/
theorem value_int {a b : Line → ℝ} {α β : Fin 120 → ℤ} (ha : ∀ n, a (idx n) = α n)
    (hb : ∀ n, b (idx n) = β n) : 6 * ∑ l, ∑ m, F (13 / 6) l m * a l * b m =
      ((3 * B (tau α) (tau β) - 13 * ∑ l, α l * β l : ℤ) : ℝ) := by
  rw [bilin, inner_eq]
  have h1 : ∑ c, comb a c * comb b c = 1 / 8 * ((4 * B (tau α) (tau β) : ℤ) : ℝ) := by
    rw [four_B, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [comb_coord a α ha, comb_coord b β hb, Int.cast_mul, ← κ_sq]
    ring
  have h2 : ∑ l, a l * b l = ((∑ l, α l * β l : ℤ) : ℝ) := by
    rw [sum_line, Int.cast_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ha, hb, Int.cast_mul]
  rw [h1, h2]
  push_cast
  ring

/-- **The classical upper bound.** -/
theorem classical_le (a b : Line → ℝ) (ha : ∀ l, a l = 1 ∨ a l = -1)
    (hb : ∀ l, b l = 1 ∨ b l = -1) : ∑ l, ∑ m, F (13 / 6) l m * a l * b m ≤ 3052 / 3 := by
  have key : ∀ x : Line → ℝ, (∀ l, x l = 1 ∨ x l = -1) →
      ∃ ξ : Fin 120 → ℤ, (∀ n, x (idx n) = ξ n) ∧ ∀ n, ξ n = 1 ∨ ξ n = -1 := by
    intro x hx
    have h : ∀ n, ∃ k : ℤ, x (idx n) = k ∧ (k = 1 ∨ k = -1) := by
      intro n
      rcases hx (idx n) with h | h
      · exact ⟨1, by rw [h]; norm_num, Or.inl rfl⟩
      · exact ⟨-1, by rw [h]; norm_num, Or.inr rfl⟩
    choose ξ h1 h2 using h
    exact ⟨ξ, h1, h2⟩
  obtain ⟨α, h1, h2⟩ := key a ha
  obtain ⟨β, h3, h4⟩ := key b hb
  have h5 : ((3 * B (tau α) (tau β) - 13 * ∑ l, α l * β l : ℤ) : ℝ) ≤ ((6104 : ℤ) : ℝ) :=
    Int.cast_le.2 (signs_le h2 h4)
  rw [← value_int h1 h3] at h5
  push_cast at h5
  linarith

/-- **Signs that attain the bound.** -/
theorem classical_attained : ∃ a b : Line → ℝ, (∀ l, a l = 1 ∨ a l = -1) ∧
    (∀ l, b l = 1 ∨ b l = -1) ∧ ∑ l, ∑ m, F (13 / 6) l m * a l * b m = 3052 / 3 := by
  have hs : ∀ (N : ℕ) (l : Line), ((signOf N (idxE.symm l) : ℤ) : ℝ) = 1 ∨
      ((signOf N (idxE.symm l) : ℤ) : ℝ) = -1 := by
    intro N l
    rcases signOf_or N (idxE.symm l) with h | h <;> rw [h] <;> norm_num
  have hi : ∀ (N : ℕ) (n : Fin 120),
      ((signOf N (idxE.symm (idx n)) : ℤ) : ℝ) = (signOf N n : ℤ) := by
    intro N n
    rw [← idxE_apply, Equiv.symm_apply_apply]
  refine ⟨fun l => signOf aN (idxE.symm l), fun l => signOf bN (idxE.symm l), hs aN, hs bN, ?_⟩
  have h := value_int (a := fun l => signOf aN (idxE.symm l))
    (b := fun l => signOf bN (idxE.symm l)) (hi aN) (hi bN)
  rw [signs_eq] at h
  push_cast at h
  linarith

theorem classical_eq : classical (F (13 / 6)) = 3052 / 3 := by
  obtain ⟨a, b, ha, hb, h⟩ := classical_attained
  refine IsGreatest.csSup_eq ⟨⟨a, b, ha, hb, h.symm⟩, ?_⟩
  rintro v ⟨a, b, ha, hb, rfl⟩
  exact classical_le a b ha hb

theorem vectorValue_eq : vectorValue 8 (F (13 / 6)) = 1540 := by
  refine IsGreatest.csSup_eq ⟨⟨line, line, norm_line, norm_line, ?_⟩, ?_⟩
  · rw [vector_lines]
    norm_num
  · rintro v ⟨x, y, hx, hy, rfl⟩
    exact (vector_le (by norm_num) x y hx hy).trans (le_of_eq (by norm_num))

theorem main : Statement := by
  refine ⟨classical_le, classical_attained, fun d x y hx hy =>
    (vector_le (by norm_num) x y hx hy).trans (le_of_eq (by norm_num)), norm_line, ?_, ?_⟩
  · rw [vector_lines]
    norm_num
  · rw [vectorValue_eq, classical_eq]
    norm_num

end EightBound
