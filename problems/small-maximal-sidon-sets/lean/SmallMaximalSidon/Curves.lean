import SmallMaximalSidon.Field

set_option autoImplicit false

namespace SmallMaximalSidon

variable {F : Type*} [Field F] {L : Type*}

/-- Points of the first curve, with label `l`. -/
def p₁ (l : L) (x : F) : L × F × F × F := (l, x, 0, x ^ 3)

/-- Points of the second curve, with label `l`. -/
def p₂ (l : L) (x : F) : L × F × F × F := (l, 0, x, x ^ 3)

/-- Points of the third curve, with label `l`. -/
def p₃ (l : L) (x : F) : L × F × F × F := (l, x, x, x ^ 3)

/-- The union of the three labelled cubic curves. -/
def curves (F : Type*) [Field F] {L : Type*} (l₁ l₂ l₃ : L) :
    Set (L × F × F × F) :=
  Set.range (p₁ l₁) ∪ (Set.range (p₂ l₂) ∪ Set.range (p₃ l₃))

theorem mem₁ (l₁ l₂ l₃ : L) (x : F) : p₁ l₁ x ∈ curves F l₁ l₂ l₃ := Or.inl ⟨x, rfl⟩

theorem mem₂ (l₁ l₂ l₃ : L) (x : F) : p₂ l₂ x ∈ curves F l₁ l₂ l₃ := Or.inr (Or.inl ⟨x, rfl⟩)

theorem mem₃ (l₁ l₂ l₃ : L) (x : F) : p₃ l₃ x ∈ curves F l₁ l₂ l₃ := Or.inr (Or.inr ⟨x, rfl⟩)

theorem eq₁₁ (l l' : L) (x y : F) : p₁ l x = p₁ l' y ↔ l = l' ∧ x = y := by
  simp only [p₁, Prod.mk.injEq]; grind

theorem eq₂₂ (l l' : L) (x y : F) : p₂ l x = p₂ l' y ↔ l = l' ∧ x = y := by
  simp only [p₂, Prod.mk.injEq]; grind

theorem eq₃₃ (l l' : L) (x y : F) : p₃ l x = p₃ l' y ↔ l = l' ∧ x = y := by
  simp only [p₃, Prod.mk.injEq]; grind

theorem eq₁₂ (l l' : L) (x y : F) : p₁ l x = p₂ l' y ↔ l = l' ∧ x = 0 ∧ y = 0 := by
  simp only [p₁, p₂, Prod.mk.injEq]; grind

theorem eq₁₃ (l l' : L) (x y : F) : p₁ l x = p₃ l' y ↔ l = l' ∧ x = 0 ∧ y = 0 := by
  simp only [p₁, p₃, Prod.mk.injEq]; grind

theorem eq₂₃ (l l' : L) (x y : F) : p₂ l x = p₃ l' y ↔ l = l' ∧ x = 0 ∧ y = 0 := by
  simp only [p₂, p₃, Prod.mk.injEq]; grind

theorem eq₂₁ (l l' : L) (x y : F) : p₂ l x = p₁ l' y ↔ l = l' ∧ x = 0 ∧ y = 0 := by
  simp only [p₁, p₂, Prod.mk.injEq]; grind

theorem eq₃₁ (l l' : L) (x y : F) : p₃ l x = p₁ l' y ↔ l = l' ∧ x = 0 ∧ y = 0 := by
  simp only [p₁, p₃, Prod.mk.injEq]; grind

theorem eq₃₂ (l l' : L) (x y : F) : p₃ l x = p₂ l' y ↔ l = l' ∧ x = 0 ∧ y = 0 := by
  simp only [p₂, p₃, Prod.mk.injEq]; grind

variable [AddCommGroup L] [CharP F 2]

/-- Three elements with vanishing sum and vanishing sum of cubes contain zero. -/
theorem triple_zero (x y z : F) (h1 : x + y + z = 0) (h3 : x ^ 3 + y ^ 3 + z ^ 3 = 0) :
    x = 0 ∨ y = 0 ∨ z = 0 := by
  have hz : z = x + y := by grind
  subst hz
  have h : x * (y * (x + y)) = 0 := by grind
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inl h
  · rcases mul_eq_zero.1 h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

set_option maxHeartbeats 2000000 in
-- 81 cases of at most one second each
/-- The union of the three curves is a Sidon set for every choice of labels. -/
theorem curves_sidon (hcube : Function.Injective fun x : F => x ^ 3) (l₁ l₂ l₃ : L) :
    IsSidon (curves F l₁ l₂ l₃) := by
  have hinj : ∀ a b : F, a ^ 3 = b ^ 3 → a = b := fun a b h => hcube h
  have hpair : ∀ x y z t : F, x + y = z + t → x ^ 3 + y ^ 3 = z ^ 3 + t ^ 3 →
      x = y ∨ (x = z ∧ y = t) ∨ (x = t ∧ y = z) := fun x y z t h1 h3 => by
    by_cases hxy : x = y
    · exact Or.inl hxy
    · exact Or.inr (cube_pair h1 h3 hxy)
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩) _ (⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩)
    _ (⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩) _ (⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩) hab hcd h <;>
  (simp only [ne_eq, eq₁₁, eq₂₂, eq₃₃, eq₁₂, eq₁₃, eq₂₃, eq₂₁, eq₃₁, eq₃₂, true_and]
    at hab hcd ⊢
   simp only [p₁, p₂, p₃, Prod.mk_add_mk, Prod.mk.injEq, add_zero, zero_add] at h
   obtain ⟨h0, h1, h2, h3⟩ := h
   have e1 := hpair x y z t
   have e2 := triple_zero x y z
   have e3 := triple_zero x y t
   have e4 := triple_zero x z t
   have e5 := triple_zero y z t
   have e6 := hinj x y
   have e7 := hinj x z
   have e8 := hinj x t
   have e9 := hinj y z
   have e10 := hinj y t
   have e11 := hinj z t
   clear hpair hinj hcube
   grind (splits := 20))

end SmallMaximalSidon
