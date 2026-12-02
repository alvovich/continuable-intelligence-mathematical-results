import WignerDilation.OperatorProofs.ContourPeel

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv

variable {D : Type*} [DecidableEq D] {x y : D}

/-- Extend a pairing on the remaining darts by one specified matching edge. -/
def extendWickPair (x y : D) (a : Perm {z : D // z ≠ x ∧ z ≠ y}) : Perm D :=
  swap x y * Perm.ofSubtype a

theorem extendWickPair_apply_left (a : Perm {z : D // z ≠ x ∧ z ≠ y}) :
    extendWickPair x y a x = y := by
  simp [extendWickPair, Perm.ofSubtype_apply_of_not_mem]

theorem extendWickPair_apply_right (a : Perm {z : D // z ≠ x ∧ z ≠ y}) :
    extendWickPair x y a y = x := by
  simp [extendWickPair, Perm.ofSubtype_apply_of_not_mem]

theorem extendWickPair_apply_subtype (a : Perm {z : D // z ≠ x ∧ z ≠ y})
    (z : {z : D // z ≠ x ∧ z ≠ y}) :
    extendWickPair x y a z.val = (a z).val := by
  rw [extendWickPair, Perm.mul_apply, Perm.ofSubtype_apply_of_mem a z.property]
  exact swap_apply_of_ne_of_ne (a z).property.1 (a z).property.2

theorem extendWickPair_isWickPair (hxy : x ≠ y)
    {a : Perm {z : D // z ≠ x ∧ z ≠ y}} (ha : IsWickPair a) :
    IsWickPair (extendWickPair x y a) := by
  have hi (z : {z : D // z ≠ x ∧ z ≠ y}) : a (a z) = z := by
    simpa only [pow_two, Perm.mul_apply, Perm.one_apply] using
      congrArg (fun t : Perm {z : D // z ≠ x ∧ z ≠ y} ↦ t z) ha.1
  refine ⟨?_, ?_⟩
  · rw [pow_two]
    apply Perm.ext
    intro z
    rw [Perm.mul_apply, Perm.one_apply]
    by_cases h₁ : z = x
    · subst z
      rw [extendWickPair_apply_left, extendWickPair_apply_right]
    · by_cases h₂ : z = y
      · subst z
        rw [extendWickPair_apply_right, extendWickPair_apply_left]
      · let u : {z : D // z ≠ x ∧ z ≠ y} := ⟨z, h₁, h₂⟩
        have h := extendWickPair_apply_subtype a u
        rw [h, extendWickPair_apply_subtype a (a u), hi u]
  · intro z
    by_cases h₁ : z = x
    · subst z
      rw [extendWickPair_apply_left]
      exact hxy.symm
    · by_cases h₂ : z = y
      · subst z
        rw [extendWickPair_apply_right]
        exact hxy
      · let u : {z : D // z ≠ x ∧ z ≠ y} := ⟨z, h₁, h₂⟩
        rw [extendWickPair_apply_subtype a u]
        exact fun h ↦ ha.2 u (Subtype.ext h)

/-- The complement carved out by the actual extended pairing is definitionally
coordinatized by the original two excluded darts. -/
def extendWickPair_complementEquiv [Fintype D] (a : Perm {z : D // z ≠ x ∧ z ≠ y}) :
    {z : D // z ≠ x ∧ z ≠ y} ≃ ↥(peelDarts (extendWickPair x y a) x) where
  toFun z := ⟨z, by
    simpa only [peelDarts, Finset.mem_filter, Finset.mem_univ, true_and,
      extendWickPair_apply_left] using z.property⟩
  invFun z := ⟨z, by
    simpa only [peelDarts, Finset.mem_filter, Finset.mem_univ, true_and,
      extendWickPair_apply_left] using z.property⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl

end WignerDilation.OperatorProofs
