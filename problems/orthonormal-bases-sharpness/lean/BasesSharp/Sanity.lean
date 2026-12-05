import BasesSharp.Main

set_option autoImplicit false

/-!
# Sanity checks for the definitions
-/

namespace BasesSharp

/-- The hypothesis on the number of bases is satisfiable. -/
theorem main_witness : ∃ (L : ℕ) (_ : 3 ≤ L) (_ : ℝ), True := ⟨3, le_rfl, 1, trivial⟩

/-- Three real bases with coherence `1 / 2`, the largest value allowed. -/
theorem attainsWith_three : AttainsWith ℝ 3 (1 / 2) :=
  ((main 3 le_rfl (1 / 2)).1).2 ⟨1, one_pos, by norm_num⟩

/-- The bound is not sharp for three bases with coherence `1 / 3`. -/
theorem not_attainsWith_third : ¬ AttainsWith ℝ 3 (1 / 3) := by
  intro h
  obtain ⟨m, hm, h1⟩ := ((main 3 le_rfl (1 / 3)).1).1 h
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h2 : (2 : ℝ) * m = 3 := by
    push_cast at h1
    field_simp at h1
    linarith
  have h3 : 2 * m = 3 := by exact_mod_cast h2
  omega

/-- The spark in the case of equality is `L m`. -/
theorem spark_eq {𝕜 : Type} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {ι : Type} [Fintype ι] {L : ℕ} (hL : 2 ≤ L) (B : Fin L → OrthonormalBasis ι 𝕜 E) {z : ℕ}
    {μ : ℝ} (hz : IsSpark 𝕜 (union B) z) (hμ : IsCoherence 𝕜 (union B) μ)
    (heq : μ * z = 1 + 1 / ((L : ℝ) - 1)) : ∃ m : ℕ, 0 < m ∧ z = L * m ∧
      μ = 1 / (((L : ℝ) - 1) * m) := exists_of_attains hL B hz hμ heq

end BasesSharp
