import WignerDilation.OperatorProofs.GUECyclicTerms
import Mathlib.Logic.Equiv.Sum

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv

variable {L R : Type*}

/-- A permutation preserves the two separate trace faces precisely when no
one of its pairs connects different summands. -/
def preservesTraceSummands (a : Perm (L ⊕ R)) : Prop :=
  (∀ x : L, ∃ y : L, a (.inl x) = .inl y) ∧
    (∀ x : R, ∃ y : R, a (.inr x) = .inr y)

private theorem wick_apply_involution {D : Type*} {a : Perm D}
    (ha : IsWickPair a) (x : D) : a (a x) = x := by
  simpa only [pow_two, Perm.mul_apply, Perm.one_apply] using congrArg (fun q : Perm D ↦ q x) ha.1

private noncomputable def wickLeftPart (a : Perm (L ⊕ R)) (ha : IsWickPair a)
    (hS : preservesTraceSummands a) : Perm L where
  toFun x := (hS.1 x).choose
  invFun x := (hS.1 x).choose
  left_inv x := by
    have h' := congrArg a (hS.1 x).choose_spec
    rw [wick_apply_involution ha] at h'
    exact Sum.inl_injective (h'.trans (hS.1 ((hS.1 x).choose)).choose_spec).symm
  right_inv x := by
    have h' := congrArg a (hS.1 x).choose_spec
    rw [wick_apply_involution ha] at h'
    exact Sum.inl_injective (h'.trans (hS.1 ((hS.1 x).choose)).choose_spec).symm

private noncomputable def wickRightPart (a : Perm (L ⊕ R)) (ha : IsWickPair a)
    (hS : preservesTraceSummands a) : Perm R where
  toFun x := (hS.2 x).choose
  invFun x := (hS.2 x).choose
  left_inv x := by
    have h' := congrArg a (hS.2 x).choose_spec
    rw [wick_apply_involution ha] at h'
    exact Sum.inr_injective (h'.trans (hS.2 ((hS.2 x).choose)).choose_spec).symm
  right_inv x := by
    have h' := congrArg a (hS.2 x).choose_spec
    rw [wick_apply_involution ha] at h'
    exact Sum.inr_injective (h'.trans (hS.2 ((hS.2 x).choose)).choose_spec).symm

private theorem wickLeftPart_apply_inl (a : Perm (L ⊕ R)) (ha : IsWickPair a)
    (hS : preservesTraceSummands a) (x : L) :
    a (.inl x) = .inl (wickLeftPart a ha hS x) :=
  (hS.1 x).choose_spec

private theorem wickRightPart_apply_inr (a : Perm (L ⊕ R)) (ha : IsWickPair a)
    (hS : preservesTraceSummands a) (x : R) :
    a (.inr x) = .inr (wickRightPart a ha hS x) :=
  (hS.2 x).choose_spec

private theorem wickLeftPart_isWick (a : Perm (L ⊕ R)) (ha : IsWickPair a)
    (hS : preservesTraceSummands a) : IsWickPair (wickLeftPart a ha hS) := by
  constructor
  · ext x
    exact (wickLeftPart a ha hS).left_inv x
  · intro x hx
    apply ha.2 (.inl x)
    simpa only [hx] using wickLeftPart_apply_inl a ha hS x

private theorem wickRightPart_isWick (a : Perm (L ⊕ R)) (ha : IsWickPair a)
    (hS : preservesTraceSummands a) : IsWickPair (wickRightPart a ha hS) := by
  constructor
  · ext x
    exact (wickRightPart a ha hS).left_inv x
  · intro x hx
    apply ha.2 (.inr x)
    simpa only [hx] using wickRightPart_apply_inr a ha hS x

private theorem isWickPair_sumCongr {a : Perm L} {b : Perm R}
    (ha : IsWickPair a) (hb : IsWickPair b) : IsWickPair (sumCongr a b) := by
  constructor
  · ext x
    cases x with
    | inl x =>
      change Sum.inl (a (a x)) = Sum.inl x
      rw [wick_apply_involution ha]
    | inr x =>
      change Sum.inr (b (b x)) = Sum.inr x
      rw [wick_apply_involution hb]
  · intro x hx
    cases x with
    | inl x => exact ha.2 x (Sum.inl_injective hx)
    | inr x => exact hb.2 x (Sum.inr_injective hx)

/-- A Wick matching that never crosses between the two trace words is uniquely
the disjoint union of one Wick matching in each word. -/
noncomputable def wickPair_traceSummands_equiv :
    {a : Perm (L ⊕ R) // IsWickPair a ∧ preservesTraceSummands a} ≃
      ({a : Perm L // IsWickPair a} × {a : Perm R // IsWickPair a}) where
  toFun a :=
    (⟨wickLeftPart a.1 a.2.1 a.2.2, wickLeftPart_isWick a.1 a.2.1 a.2.2⟩,
      ⟨wickRightPart a.1 a.2.1 a.2.2, wickRightPart_isWick a.1 a.2.1 a.2.2⟩)
  invFun ab := ⟨sumCongr ab.1.1 ab.2.1, isWickPair_sumCongr ab.1.2 ab.2.2,
    ⟨fun x ↦ ⟨ab.1.1 x, rfl⟩, fun x ↦ ⟨ab.2.1 x, rfl⟩⟩⟩
  left_inv a := by
    apply Subtype.ext
    ext x
    cases x with
    | inl x => exact (wickLeftPart_apply_inl a.1 a.2.1 a.2.2 x).symm
    | inr x => exact (wickRightPart_apply_inr a.1 a.2.1 a.2.2 x).symm
  right_inv ab := by
    let a := sumCongr ab.1.1 ab.2.1
    have hA := isWickPair_sumCongr ab.1.2 ab.2.2
    have hS : preservesTraceSummands a :=
      ⟨fun x ↦ ⟨ab.1.1 x, rfl⟩, fun x ↦ ⟨ab.2.1 x, rfl⟩⟩
    apply Prod.ext <;> apply Subtype.ext <;> ext x
    · change wickLeftPart a hA hS x = ab.1.1 x
      apply Sum.inl_injective (β := R)
      exact (wickLeftPart_apply_inl a hA hS x).symm
    · change wickRightPart a hA hS x = ab.2.1 x
      apply Sum.inr_injective (α := L)
      exact (wickRightPart_apply_inr a hA hS x).symm

end WignerDilation.OperatorProofs
