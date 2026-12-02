import WignerDilation.OperatorProofs.PencilOrbitSplit
import WignerDilation.OperatorProofs.ContourGraph

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv
open scoped BigOperators

open Classical in
/-- The Wick contribution with its cyclic orbit power and exact color test. -/
noncomputable def cyclicWickWeight {D C : Type*} (N p : ℕ) (gamma a : Perm D) (color : D → C) : ℂ :=
  if ∀ x, color (a x) = color x then
    (N : ℂ) ^ Nat.card (RotationVertex (gamma * a)) * ((N : ℂ)⁻¹) ^ p else 0

private theorem cyclicWickWeight_sumCongr {L R C : Type*} [Finite L] [Finite R]
    (N p q : ℕ) (γ a : Perm L) (δ b : Perm R) (c : L → C) (e : R → C) :
    cyclicWickWeight N (p + q) (sumCongr γ δ) (sumCongr a b) (Sum.elim c e) =
      cyclicWickWeight N p γ a c * cyclicWickWeight N q δ b e := by
  have hColor : (∀ x : L ⊕ R, Sum.elim c e (sumCongr a b x) = Sum.elim c e x) ↔
      (∀ x, c (a x) = c x) ∧ ∀ y, e (b y) = e y := by
    constructor
    · exact fun h ↦ ⟨fun x ↦ h (.inl x), fun y ↦ h (.inr y)⟩
    · rintro ⟨hL, hR⟩ (x | y)
      · exact hL x
      · exact hR y
  unfold cyclicWickWeight
  simp only [hColor, sumCongr_mul_exact, card_rotationOrbits_sumCongr, pow_add]
  classical
  by_cases hL : ∀ x, c (a x) = c x <;> by_cases hR : ∀ y, e (b y) = e y <;> simp [hL, hR]
  ring

open Classical in
/-- All Wick terms that remain within their own two traces factor exactly as
the product of the two single-trace Wick sums. -/
theorem sum_internal_cyclicWickWeight {L R C : Type*} [Fintype L] [Fintype R]
    (N p q : ℕ) (γ : Perm L) (δ : Perm R) (c : L → C) (e : R → C) :
    (∑ a : {a : Perm (L ⊕ R) // IsWickPair a ∧ preservesTraceSummands a},
      cyclicWickWeight N (p + q) (sumCongr γ δ) a.1 (Sum.elim c e)) =
    (∑ a : {a : Perm L // IsWickPair a}, cyclicWickWeight N p γ a.1 c) *
      (∑ b : {b : Perm R // IsWickPair b}, cyclicWickWeight N q δ b.1 e) := by
  classical
  let φ := (wickPair_traceSummands_equiv (L := L) (R := R)).symm
  conv_lhs => rw [← φ.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ cyclicWickWeight_sumCongr N p q γ a.1 δ b.1 c e

end WignerDilation.OperatorProofs
