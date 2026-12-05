import EightBound.Main

/-! # Checks of the definitions -/

set_option autoImplicit false

namespace EightBound

open Matrix

/-- There are 120 lines. -/
theorem card_lines : Fintype.card Line = 120 := by
  rw [← Fintype.card_congr idxE, Fintype.card_fin]

/-- The entries of the matrix: `1 - t` on the diagonal; `-7/6` for `t = 13/6`. -/
theorem F_diag (t : ℝ) (l : Line) : F t l l = 1 - t := by
  rw [F, Matrix.of_apply, inner_line_self, if_pos rfl]

/-- An entry off the diagonal through the integer coordinates. -/
theorem F_off (t : ℝ) {l m : Line} (h : l ≠ m) :
    F t l m = 1 / 8 * ((∑ c, root l c * root m c : ℤ) : ℝ) := by
  rw [F, Matrix.of_apply, if_neg h, sub_zero, inner_eq, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [line_apply, line_apply, Int.cast_mul, ← κ_sq]
  ring

/-- The two lines of a pair are orthogonal. -/
theorem F_pair (t : ℝ) (q : {q : Fin 8 × Fin 8 // q.1 < q.2}) :
    F t (Sum.inl (q, true)) (Sum.inl (q, false)) = 0 := by
  rw [F_off t (by simp)]
  have h : ∀ q : {q : Fin 8 × Fin 8 // q.1 < q.2},
      ∑ c, root (Sum.inl (q, true)) c * root (Sum.inl (q, false)) c = 0 := by
    decide +kernel
  rw [h, Int.cast_zero, mul_zero]

/-- A pair and a half-spin line with the product `1/2`: `(e₁ + e₀)/√2` and the line of `0`. -/
theorem F_half (t : ℝ) :
    F t (Sum.inl (⟨(0, 1), by decide⟩, true)) (Sum.inr 0) = 1 / 2 := by
  rw [F_off t (by simp)]
  have h : ∑ c, root (Sum.inl (⟨(0, 1), by decide⟩, true)) c * root (Sum.inr 0) c = 4 := by
    decide +kernel
  rw [h]
  norm_num

/-- The number of minus signs of a half-spin line is even: the product of the signs is one. -/
theorem halfSpin_prod : ∀ n, ∏ c, halfSpin n c = 1 := by decide +kernel

/-- Six times the matrix has the diagonal `-7` and the other entries `0, ±3`. -/
theorem six_F (l m : Line) : (l = m → 6 * F (13 / 6) l m = -7) ∧
    (l ≠ m → 6 * F (13 / 6) l m = 0 ∨ 6 * F (13 / 6) l m = 3 ∨ 6 * F (13 / 6) l m = -3) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro rfl
    rw [F_diag]
    norm_num
  · obtain ⟨n, rfl⟩ := idxE.surjective l
    obtain ⟨n', rfl⟩ := idxE.surjective m
    have hn : n ≠ n' := fun h' => h (by rw [h'])
    rw [F_off _ h, idxE_apply, idxE_apply]
    have h1 : ∑ c, root (idx n) c * root (idx n') c = 4 * B (cz n) (cz n') := by
      rw [four_B]
      exact Finset.sum_congr rfl fun c _ => by rw [root_idx, root_idx]; rfl
    rw [h1]
    rcases (B_values n n').resolve_left hn with h2 | h2 | h2 <;> rw [h2] <;> norm_num

/-- Signs exist: the hypotheses of `main` hold for some data. -/
theorem main_witness :
    (∃ (a b : Line → ℝ) (_ : ∀ l, a l = 1 ∨ a l = -1) (_ : ∀ l, b l = 1 ∨ b l = -1), True) ∧
      (∃ (d : ℕ) (x y : Line → EuclideanSpace ℝ (Fin d)) (_ : ∀ l, ‖x l‖ = 1)
        (_ : ∀ l, ‖y l‖ = 1), True) ∧ ∃ _ : Line, True :=
  ⟨⟨fun _ => 1, fun _ => 1, fun _ => Or.inl rfl, fun _ => Or.inl rfl, trivial⟩,
    ⟨8, line, line, norm_line, norm_line, trivial⟩, Sum.inr 0, trivial⟩

end EightBound
