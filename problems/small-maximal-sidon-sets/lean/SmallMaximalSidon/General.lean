import SmallMaximalSidon.Statement

set_option autoImplicit false

namespace SmallMaximalSidon

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- A Sidon set is maximal if every point outside it is a sum of three of its points. -/
theorem isMaximalSidon_of_cover (htwo : ∀ g : G, g + g = 0) {A : Set G} (hA : IsSidon A)
    (hc : ∀ g, g ∉ A → ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, g = a + b + c) : IsMaximalSidon A := by
  refine ⟨hA, fun B hB hAB => Set.Subset.antisymm (fun g hg => ?_) hAB⟩
  by_contra hgA
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hc g hgA
  have hne : ∀ x ∈ A, a + b + c ≠ x := fun x hx h => hgA (h ▸ hx)
  have hab : a ≠ b := by
    rintro rfl
    exact hne c hc (by rw [htwo, zero_add])
  have hac : a ≠ c := by
    rintro rfl
    exact hne b hb (by rw [add_right_comm, htwo, zero_add])
  have hbc : b ≠ c := by
    rintro rfl
    exact hne a ha (by rw [add_assoc, htwo, add_zero])
  have hsum : a + b + c + a = b + c := by
    have : a + b + c + a = (a + a) + (b + c) := by abel
    rw [this, htwo, zero_add]
  rcases hB _ hg a (hAB ha) b (hAB hb) c (hAB hc) (hne a ha) hbc hsum with h | h
  · exact hne b hb h.1
  · exact hne c hc h.1

theorem IsSidon.image (e : G ≃+ H) {A : Set G} (hA : IsSidon A) : IsSidon (e '' A) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hab hcd h
  have h' : a + b = c + d := e.injective (by simpa using h)
  rcases hA a ha b hb c hc d hd (fun h => hab (h ▸ rfl)) (fun h => hcd (h ▸ rfl)) h' with h | h
  · exact Or.inl ⟨by rw [h.1], by rw [h.2]⟩
  · exact Or.inr ⟨by rw [h.1], by rw [h.2]⟩

/-- Maximality is preserved by isomorphisms. -/
theorem IsMaximalSidon.image (e : G ≃+ H) {A : Set G} (hA : IsMaximalSidon A) :
    IsMaximalSidon (e '' A) := by
  refine ⟨hA.1.image e, fun B hB hAB => ?_⟩
  have h1 := hA.2 (e.symm '' B) (hB.image e.symm) (fun a ha => ⟨e a, hAB ⟨a, ha, rfl⟩, by simp⟩)
  rw [← h1]
  ext x
  simp

end SmallMaximalSidon
