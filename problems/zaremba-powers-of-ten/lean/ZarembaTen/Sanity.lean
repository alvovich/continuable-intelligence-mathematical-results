import ZarembaTen.Main

set_option autoImplicit false

namespace ZarembaTen

/-- The premise of the statement is satisfiable. -/
theorem witness_main : ∃ n : ℕ, ∃ _ : 1 ≤ n, True := ⟨1, le_refl 1, trivial⟩

/-- The second statement has no premise on the exponent. -/
theorem witness_main_double : ∃ _ : ℕ, True := ⟨0, trivial⟩

/-- The partial quotients of three tenths. -/
theorem quotients_three_ten : quotients 3 10 = [3, 3] := by
  simpa [num, den] using (quotients_word [3] 3 (by omega) (by simp)).2.2

/-- The partial quotients depend on the order of the letters. -/
theorem quotients_nineteen : quotients 19 100 = [5, 3, 1, 4] := by
  simpa [num, den] using (quotients_word [5, 3, 1] 4 (by omega) (by simp)).2.2

/-- The bound of the predicate is effective: no fraction has the denominator two with partial
quotients at most one. -/
theorem not_isZaremba_one_two : ¬ IsZaremba 1 2 := by
  rintro ⟨a, h, hc, hx⟩
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · simp at hc
  · have := hx 2 (by simp [quotients])
    omega

end ZarembaTen
