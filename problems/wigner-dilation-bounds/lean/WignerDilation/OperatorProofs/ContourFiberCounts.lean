import WignerDilation.OperatorProofs.SparsePermCode
import Mathlib.Data.Fintype.Sigma

namespace WignerDilation.OperatorProofs

private noncomputable def removedSetCode {D : Type*} [Fintype D] (s : ℕ)
    (R : {R : Finset D // R.card = s}) : Fin s ↪ D :=
  let e := Fintype.equivFin (↥R.val)
  let h : Fintype.card (↥R.val) = s := (Fintype.card_coe R.val).trans R.prop
  ((finCongr h.symm).trans e.symm).toEmbedding.trans
    ⟨Subtype.val, Subtype.val_injective⟩

private theorem removedSetCode_injective {D : Type*} [Fintype D] (s : ℕ) :
    Function.Injective (removedSetCode (D := D) s) := by
  intro U V h
  have hmem (R : {R : Finset D // R.card = s}) (x : D) :
      x ∈ R.val ↔ ∃ j : Fin s, removedSetCode s R j = x := by
    constructor
    · intro hx
      let e := Fintype.equivFin (↥R.val)
      let hR : Fintype.card (↥R.val) = s := (Fintype.card_coe R.val).trans R.prop
      obtain ⟨j,hj⟩ := ((finCongr hR.symm).trans e.symm).surjective ⟨x,hx⟩
      exact ⟨j, congrArg Subtype.val hj⟩
    · rintro ⟨j,rfl⟩
      exact (((finCongr ((Fintype.card_coe R.val).trans R.prop).symm).trans
        (Fintype.equivFin (↥R.val)).symm) j).prop
  apply Subtype.ext
  ext x
  rw [hmem U x, hmem V x, h]

/-- Giving all deleted darts in order bounds the number of equal-size deletion sets. -/
theorem card_removed_sets_le {D : Type*} [Fintype D] (s : ℕ) :
    Nat.card {R : Finset D // R.card = s} ≤ (Fintype.card D) ^ s := by
  classical
  have h := Nat.card_le_card_of_injective
    (fun R : {R : Finset D // R.card = s} ↦
      (removedSetCode s R : Fin s → D)) (fun _ _ he ↦
        removedSetCode_injective s (Function.Embedding.ext (congrFun he)))
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using h

/-- A uniform bound on the fibers multiplies by the size of the finite code space. -/
theorem realCard_le_of_fiber_le {X Y : Type*} [Finite X] [Finite Y]
    (f : X → Y) (M : ℝ) (h : ∀ y, (Nat.card {x : X // f x = y} : ℝ) ≤ M) :
    (Nat.card X : ℝ) ≤ (Nat.card Y : ℝ) * M := by
  classical
  let : Fintype X := Fintype.ofFinite _
  let : Fintype Y := Fintype.ofFinite _
  let e : X ≃ Σ y : Y, {x : X // f x = y} :=
    { toFun := fun x ↦ ⟨f x, ⟨x,rfl⟩⟩
      invFun := fun y ↦ y.2.val
      left_inv := fun _ ↦ rfl
      right_inv := by rintro ⟨y,⟨x,rfl⟩⟩; rfl }
  rw [Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _ : Y, M := Finset.sum_le_sum fun y _ ↦ by
      simpa only [Nat.card_eq_fintype_card] using h y
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end WignerDilation.OperatorProofs
