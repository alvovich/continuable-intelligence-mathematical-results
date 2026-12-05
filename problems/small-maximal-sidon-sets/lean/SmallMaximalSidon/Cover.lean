import SmallMaximalSidon.Curves

set_option autoImplicit false

namespace SmallMaximalSidon

variable {F : Type*} [Field F] [CharP F 2] {L : Type*} [AddCommGroup L]

/-- Every point over the sum of the labels is a sum of three points, one on each curve. -/
theorem factorisation (hcube : Function.Surjective fun x : F => x ^ 3) (l₁ l₂ l₃ : L)
    (u v w : F) : ∃ x y z : F,
      ((l₁ + l₂ + l₃, u, v, w) : L × F × F × F) = p₁ l₁ x + p₂ l₂ y + p₃ l₃ z := by
  obtain ⟨t, ht⟩ := hcube (w + u * v * (u + v))
  have ht' : t ^ 3 = w + u * v * (u + v) := ht
  refine ⟨t + v, t + u, t + u + v, ?_⟩
  simp only [p₁, p₂, p₃, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_, ?_⟩ <;> grind

/-- For a nonzero difference one of two complementary cubic equations is solvable. -/
theorem complement [Finite F] (hroot : ∀ s : F, s ^ 2 + s + 1 ≠ 0) {δ : F} (hδ : δ ≠ 0)
    (c ξ : F) : (∃ x : F, c = ξ ^ 3 + x ^ 3 + (x + δ) ^ 3) ∨
      ∃ x : F, c = (ξ + δ) ^ 3 + x ^ 3 + (x + δ) ^ 3 := by
  have hδ3 : δ ^ 3 ≠ 0 := pow_ne_zero 3 hδ
  obtain ⟨e, he⟩ : ∃ e : F, c + ξ ^ 3 = e * δ ^ 3 := ⟨(c + ξ ^ 3) / δ ^ 3, by field_simp⟩
  obtain ⟨η, rfl⟩ : ∃ η : F, ξ = η * δ := ⟨ξ / δ, by field_simp⟩
  rcases artin_or hroot (e + 1) with ⟨s, hs⟩ | ⟨s, hs⟩
  · left
    exact ⟨s * δ, by grind⟩
  · right
    exact ⟨(s + η) * δ, by grind⟩

variable [Finite F]

/-- The coset of the label of the first curve is covered. -/
theorem cover₁ (hcube : Function.Bijective fun x : F => x ^ 3) {t : F} (h0 : t ≠ 0) (h1 : t ≠ 1)
    (htwo : ∀ g : L, g + g = 0) (l₁ l₂ l₃ : L) (u v w : F) :
    ∃ a ∈ curves F l₁ l₂ l₃, ∃ b ∈ curves F l₁ l₂ l₃, ∃ c ∈ curves F l₁ l₂ l₃,
      ((l₁, u, v, w) : L × F × F × F) = a + b + c := by
  by_cases hv : v = 0
  · subst hv
    obtain ⟨x, y, z, hs, hc⟩ := cube_triple hcube.2 h0 h1 u w
    refine ⟨_, mem₁ l₁ l₂ l₃ x, _, mem₁ l₁ l₂ l₃ y, _, mem₁ l₁ l₂ l₃ z, ?_⟩
    simp only [p₁, Prod.mk_add_mk, Prod.mk.injEq, htwo, hs, hc]
    simp
  · rcases complement (no_root hcube.1) hv w u with ⟨x, hx⟩ | ⟨x, hx⟩
    · refine ⟨_, mem₁ l₁ l₂ l₃ u, _, mem₂ l₁ l₂ l₃ x, _, mem₂ l₁ l₂ l₃ (x + v), ?_⟩
      simp only [p₁, p₂, Prod.mk_add_mk, Prod.mk.injEq, add_assoc l₁, htwo]
      refine ⟨by simp, by simp, ?_, hx⟩
      grind
    · refine ⟨_, mem₁ l₁ l₂ l₃ (u + v), _, mem₃ l₁ l₂ l₃ x, _, mem₃ l₁ l₂ l₃ (x + v), ?_⟩
      simp only [p₁, p₃, Prod.mk_add_mk, Prod.mk.injEq, add_assoc l₁, htwo]
      refine ⟨by simp, ?_, ?_, hx⟩ <;> grind

/-- The coset of the label of the second curve is covered. -/
theorem cover₂ (hcube : Function.Bijective fun x : F => x ^ 3) {t : F} (h0 : t ≠ 0) (h1 : t ≠ 1)
    (htwo : ∀ g : L, g + g = 0) (l₁ l₂ l₃ : L) (u v w : F) :
    ∃ a ∈ curves F l₁ l₂ l₃, ∃ b ∈ curves F l₁ l₂ l₃, ∃ c ∈ curves F l₁ l₂ l₃,
      ((l₂, u, v, w) : L × F × F × F) = a + b + c := by
  by_cases hu : u = 0
  · subst hu
    obtain ⟨x, y, z, hs, hc⟩ := cube_triple hcube.2 h0 h1 v w
    refine ⟨_, mem₂ l₁ l₂ l₃ x, _, mem₂ l₁ l₂ l₃ y, _, mem₂ l₁ l₂ l₃ z, ?_⟩
    simp only [p₂, Prod.mk_add_mk, Prod.mk.injEq, htwo, hs, hc]
    simp
  · rcases complement (no_root hcube.1) hu w v with ⟨x, hx⟩ | ⟨x, hx⟩
    · refine ⟨_, mem₂ l₁ l₂ l₃ v, _, mem₁ l₁ l₂ l₃ x, _, mem₁ l₁ l₂ l₃ (x + u), ?_⟩
      simp only [p₁, p₂, Prod.mk_add_mk, Prod.mk.injEq, add_assoc l₂, htwo]
      refine ⟨by simp, ?_, by simp, hx⟩
      grind
    · refine ⟨_, mem₂ l₁ l₂ l₃ (v + u), _, mem₃ l₁ l₂ l₃ x, _, mem₃ l₁ l₂ l₃ (x + u), ?_⟩
      simp only [p₂, p₃, Prod.mk_add_mk, Prod.mk.injEq, add_assoc l₂, htwo]
      refine ⟨by simp, ?_, ?_, hx⟩ <;> grind

/-- The coset of the label of the third curve is covered. -/
theorem cover₃ (hcube : Function.Bijective fun x : F => x ^ 3) {t : F} (h0 : t ≠ 0) (h1 : t ≠ 1)
    (htwo : ∀ g : L, g + g = 0) (l₁ l₂ l₃ : L) (u v w : F) :
    ∃ a ∈ curves F l₁ l₂ l₃, ∃ b ∈ curves F l₁ l₂ l₃, ∃ c ∈ curves F l₁ l₂ l₃,
      ((l₃, u, v, w) : L × F × F × F) = a + b + c := by
  by_cases huv : u + v = 0
  · obtain rfl : v = u := by grind
    obtain ⟨x, y, z, hs, hc⟩ := cube_triple hcube.2 h0 h1 v w
    refine ⟨_, mem₃ l₁ l₂ l₃ x, _, mem₃ l₁ l₂ l₃ y, _, mem₃ l₁ l₂ l₃ z, ?_⟩
    simp only [p₃, Prod.mk_add_mk, Prod.mk.injEq, htwo, hs, hc]
    simp
  · rcases complement (no_root hcube.1) huv w v with ⟨x, hx⟩ | ⟨x, hx⟩
    · refine ⟨_, mem₃ l₁ l₂ l₃ v, _, mem₁ l₁ l₂ l₃ x, _, mem₁ l₁ l₂ l₃ (x + (u + v)), ?_⟩
      simp only [p₁, p₃, Prod.mk_add_mk, Prod.mk.injEq, add_assoc l₃, htwo]
      refine ⟨by simp, ?_, by simp, hx⟩
      grind
    · refine ⟨_, mem₃ l₁ l₂ l₃ (v + (u + v)), _, mem₂ l₁ l₂ l₃ x, _,
        mem₂ l₁ l₂ l₃ (x + (u + v)), ?_⟩
      simp only [p₂, p₃, Prod.mk_add_mk, Prod.mk.injEq, add_assoc l₃, htwo]
      refine ⟨by simp, ?_, ?_, hx⟩ <;> grind

/-- Every point is a sum of three points of the curves if every label coset is one of the four
covered ones. -/
theorem curves_cover (hcube : Function.Bijective fun x : F => x ^ 3)
    (htwo : ∀ g : L, g + g = 0) (l₁ l₂ l₃ : L)
    (hl : ∀ g : L, g = l₁ + l₂ + l₃ ∨
      ((g = l₁ ∨ g = l₂ ∨ g = l₃) ∧ ∃ t : F, t ≠ 0 ∧ t ≠ 1)) (g : L × F × F × F) :
    ∃ a ∈ curves F l₁ l₂ l₃, ∃ b ∈ curves F l₁ l₂ l₃, ∃ c ∈ curves F l₁ l₂ l₃,
      g = a + b + c := by
  obtain ⟨g, u, v, w⟩ := g
  rcases hl g with rfl | ⟨hg, t, h0, h1⟩
  · obtain ⟨x, y, z, h⟩ := factorisation hcube.2 l₁ l₂ l₃ u v w
    exact ⟨_, mem₁ l₁ l₂ l₃ x, _, mem₂ l₁ l₂ l₃ y, _, mem₃ l₁ l₂ l₃ z, h⟩
  · rcases hg with rfl | rfl | rfl
    · exact cover₁ hcube h0 h1 htwo g l₂ l₃ u v w
    · exact cover₂ hcube h0 h1 htwo l₁ g l₃ u v w
    · exact cover₃ hcube h0 h1 htwo l₁ l₂ g u v w

/-- If every label coset is one of the four covered ones, the curves form a maximal Sidon set. -/
theorem curves_maximal (hcube : Function.Bijective fun x : F => x ^ 3)
    (htwo : ∀ g : L, g + g = 0) (l₁ l₂ l₃ : L)
    (hl : ∀ g : L, g = l₁ + l₂ + l₃ ∨
      ((g = l₁ ∨ g = l₂ ∨ g = l₃) ∧ ∃ t : F, t ≠ 0 ∧ t ≠ 1)) :
    IsMaximalSidon (curves F l₁ l₂ l₃) := by
  refine isMaximalSidon_of_cover (fun g => ?_) (curves_sidon hcube.1 l₁ l₂ l₃)
    fun g _ => curves_cover hcube htwo l₁ l₂ l₃ hl g
  obtain ⟨a, b, c, d⟩ := g
  simp only [Prod.mk_add_mk, htwo, add_self', Prod.mk_zero_zero]

end SmallMaximalSidon
