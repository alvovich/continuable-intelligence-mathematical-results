import SmallMaximalSidon.General

set_option autoImplicit false

namespace SmallMaximalSidon

variable {F : Type*} [Field F] [CharP F 2]

theorem two_zero : (2 : F) = 0 := by
  have := CharP.cast_eq_zero F 2
  simpa using this

theorem add_self' (x : F) : x + x = 0 := CharTwo.add_self_eq_zero x

/-- Cubing is injective, so `s² + s + 1` has no root. -/
theorem no_root (hcube : Function.Injective fun x : F => x ^ 3) (s : F) : s ^ 2 + s + 1 ≠ 0 := by
  intro h
  have h3 : s ^ 3 = 1 := by linear_combination (s - 1) * h
  have hs : s = 1 := hcube (by simpa using h3)
  subst hs
  have : (1 : F) = 0 := by linear_combination h - (1 : F) * two_zero (F := F)
  exact one_ne_zero this

/-- Two elements of `x ↦ (x, x³)` are determined by their sum. -/
theorem cube_pair {x y z t : F} (h1 : x + y = z + t) (h3 : x ^ 3 + y ^ 3 = z ^ 3 + t ^ 3)
    (hxy : x ≠ y) : (x = z ∧ y = t) ∨ (x = t ∧ y = z) := by
  have ht : t = x + y + z := by grind
  have hp : (x + y) * ((x + z) * (y + z)) = 0 := by grind
  rcases mul_eq_zero.1 hp with h | h
  · exact absurd (by grind) hxy
  · rcases mul_eq_zero.1 h with h | h
    · left; constructor <;> grind
    · right; constructor <;> grind

/-- Three elements of `x ↦ (x, x³)` represent every pair off the curve. -/
theorem cube_triple (hcube : Function.Surjective fun x : F => x ^ 3) {t : F} (h0 : t ≠ 0)
    (h1 : t ≠ 1) (u w : F) : ∃ x y z : F, x + y + z = u ∧ x ^ 3 + y ^ 3 + z ^ 3 = w := by
  obtain ⟨p, hp⟩ := hcube ((w + u ^ 3) / (t * (t + 1)))
  have ht : t * (t + 1) ≠ 0 := by
    refine mul_ne_zero h0 fun h => h1 ?_
    grind
  have hp' : p ^ 3 * (t * (t + 1)) = w + u ^ 3 := by
    have : p ^ 3 = (w + u ^ 3) / (t * (t + 1)) := hp
    rw [this, div_mul_cancel₀ _ ht]
  refine ⟨u + p, u + t * p, u + (p + t * p), ?_, ?_⟩ <;> grind

/-- The values of `s ↦ s² + s`. -/
def artin (F : Type*) [Field F] [CharP F 2] : AddSubgroup F where
  carrier := {c | ∃ s : F, s ^ 2 + s = c}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨s + t, by grind⟩
  neg_mem' := by
    rintro _ ⟨s, rfl⟩
    exact ⟨s, by grind⟩

theorem mem_artin {c : F} : c ∈ artin F ↔ ∃ s : F, s ^ 2 + s = c := Iff.rfl

/-- If `s² + s + 1` has no root in the finite field, then for every `c` one of the equations
`s² + s = c`, `s² + s = c + 1` is solvable. -/
theorem artin_or [Finite F] (hroot : ∀ s : F, s ^ 2 + s + 1 ≠ 0) (c : F) :
    c ∈ artin F ∨ c + 1 ∈ artin F := by
  classical
  let f : F →+ F :=
    { toFun := fun s => s ^ 2 + s
      map_zero' := by simp
      map_add' := fun s t => by grind }
  have hrange : f.range = artin F := by
    ext c
    rfl
  have hker : Nat.card f.ker = 2 := by
    have : (f.ker : Set F) = {0, 1} := by
      ext s
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, Set.mem_insert_iff, Set.mem_singleton_iff]
      change s ^ 2 + s = 0 ↔ _
      constructor
      · intro h
        have : s * (s + 1) = 0 := by grind
        rcases mul_eq_zero.1 this with h | h
        · exact Or.inl h
        · right; grind
      · rintro (rfl | rfl) <;> grind
    have h2 : Nat.card f.ker = Set.ncard ({0, 1} : Set F) := by
      rw [← this]; rfl
    rw [h2, Set.ncard_pair zero_ne_one]
  have hidx : (artin F).index = 2 := by
    rw [← hrange]
    have h1 := f.range.card_mul_index
    have h2 := AddSubgroup.card_mul_index f.ker
    have h3 : f.ker.index = Nat.card f.range := AddSubgroup.index_ker f
    rw [h3, hker] at h2
    have hpos : 0 < Nat.card f.range := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_left hpos (by rw [h1, ← h2, mul_comm])
  have h1 : (1 : F) ∉ artin F := by
    rintro ⟨s, hs⟩
    exact hroot s (by grind)
  by_cases hc : c ∈ artin F
  · exact Or.inl hc
  · exact Or.inr ((AddSubgroup.add_mem_iff_of_index_two hidx).2 (iff_of_false hc h1))

end SmallMaximalSidon
