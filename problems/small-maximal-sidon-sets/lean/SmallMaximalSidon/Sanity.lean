import SmallMaximalSidon.Families

set_option autoImplicit false

namespace SmallMaximalSidon

/-- The hypotheses of `StatementStruik` are satisfiable. -/
theorem struik_witness : ∃ m : ℕ, ∃ _ : 4 ≤ m, ∃ _ : Even m, True :=
  ⟨4, le_refl 4, ⟨2, rfl⟩, trivial⟩

/-- The hypotheses of `StatementThree` are satisfiable. -/
theorem three_witness : ∃ m : ℕ, ∃ _ : 3 ≤ m, ∃ _ : Odd m, True :=
  ⟨3, le_refl 3, ⟨1, rfl⟩, trivial⟩

/-- The hypotheses of `StatementFive` are satisfiable. -/
theorem five_witness : ∃ m : ℕ, ∃ _ : 5 ≤ m, ∃ _ : Odd m, True :=
  ⟨5, le_refl 5, ⟨2, rfl⟩, trivial⟩

/-- The hypotheses of `StatementSidon` are satisfiable. -/
theorem sidon_witness : ∃ r : ℕ, ∃ _ : r % 6 = 3 ∨ r % 6 = 4 ∨ r % 6 = 5, True :=
  ⟨3, Or.inl rfl, trivial⟩

end SmallMaximalSidon
