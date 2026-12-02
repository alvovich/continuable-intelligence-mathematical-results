import WignerDilation.OperatorProofs.PencilPairSplit
import WignerDilation.OperatorProofs.CycleAssignments

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv

variable {L R : Type*}

theorem sumCongr_mul_exact (a b : Perm L) (c d : Perm R) :
    sumCongr a c * sumCongr b d = sumCongr (a * b) (c * d) := by
  ext x
  cases x <;> rfl

private theorem sumCongr_pow_exact (a : Perm L) (b : Perm R) (n : ℕ) :
    (sumCongr a b) ^ n = sumCongr (a ^ n) (b ^ n) := by
  induction n with
  | zero =>
    ext x
    cases x <;> simp [sumCongr]
  | succ n ih => simp only [pow_succ, ih, sumCongr_mul_exact]

private theorem sumCongr_zpow_exact (a : Perm L) (b : Perm R) (n : ℤ) :
    (sumCongr a b) ^ n = sumCongr (a ^ n) (b ^ n) := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using sumCongr_pow_exact a b n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, zpow_negSucc, sumCongr_pow_exact]
    rfl

theorem sumCongr_sameCycle_inl (a : Perm L) (b : Perm R) (x y : L) :
    Perm.SameCycle (sumCongr a b) (.inl x) (.inl y) ↔ a.SameCycle x y := by
  constructor <;> rintro ⟨k, h⟩ <;> refine ⟨k, ?_⟩
  · rw [sumCongr_zpow_exact] at h
    exact Sum.inl_injective h
  · rw [sumCongr_zpow_exact]
    exact congrArg Sum.inl h

theorem sumCongr_sameCycle_inr (a : Perm L) (b : Perm R) (x y : R) :
    Perm.SameCycle (sumCongr a b) (.inr x) (.inr y) ↔ b.SameCycle x y := by
  constructor <;> rintro ⟨k, h⟩ <;> refine ⟨k, ?_⟩
  · rw [sumCongr_zpow_exact] at h
    exact Sum.inr_injective h
  · rw [sumCongr_zpow_exact]
    exact congrArg Sum.inr h

theorem sumCongr_not_sameCycle (a : Perm L) (b : Perm R) (x : L) (y : R) :
    ¬ Perm.SameCycle (sumCongr a b) (.inl x) (.inr y) := by
  rintro ⟨k, h⟩
  rw [sumCongr_zpow_exact] at h
  change Sum.inl ((a ^ k) x) = Sum.inr y at h
  cases h

/-- Orbit classes of a disjoint union of permutations are exactly the union
of the two individual orbit-class spaces. -/
def rotationOrbits_sumCongr_equiv (a : Perm L) (b : Perm R) :
    Quotient (Perm.SameCycle.setoid (sumCongr a b)) ≃
      (Quotient (Perm.SameCycle.setoid a) ⊕ Quotient (Perm.SameCycle.setoid b)) where
  toFun := Quotient.lift (Sum.elim (fun x ↦ .inl (Quotient.mk _ x))
    (fun y ↦ .inr (Quotient.mk _ y))) (by
      intro x y h
      cases x with
      | inl x =>
        cases y with
        | inl y => exact congrArg Sum.inl (Quotient.sound ((sumCongr_sameCycle_inl a b x y).mp h))
        | inr y => exact (sumCongr_not_sameCycle a b x y h).elim
      | inr x =>
        cases y with
        | inl y => exact (sumCongr_not_sameCycle a b y x h.symm).elim
        | inr y => exact congrArg Sum.inr (Quotient.sound ((sumCongr_sameCycle_inr a b x y).mp h)))
  invFun := Sum.elim (Quotient.map Sum.inl (fun x y h ↦ (sumCongr_sameCycle_inl a b x y).mpr h))
    (Quotient.map Sum.inr (fun x y h ↦ (sumCongr_sameCycle_inr a b x y).mpr h))
  left_inv p := Quotient.inductionOn p fun z ↦ by cases z <;> rfl
  right_inv p := by
    cases p with
    | inl p => exact Quotient.inductionOn p fun _ ↦ rfl
    | inr p => exact Quotient.inductionOn p fun _ ↦ rfl

theorem card_rotationOrbits_sumCongr [Finite L] [Finite R] (a : Perm L) (b : Perm R) :
    Nat.card (Quotient (Perm.SameCycle.setoid (sumCongr a b))) =
      Nat.card (Quotient (Perm.SameCycle.setoid a)) +
        Nat.card (Quotient (Perm.SameCycle.setoid b)) := by
  rw [Nat.card_congr (rotationOrbits_sumCongr_equiv a b), Nat.card_sum]

end WignerDilation.OperatorProofs
