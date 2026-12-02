import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

namespace WignerDilation.OperatorProofs

open Finset

variable {A B : Type*} [Fintype A] [DecidableEq B]
variable (g : A → B)

private abbrev Changed (f : A → B) := {x : A // f x ≠ g x}

private noncomputable def sparseCode (s : ℕ) (f : {f : A → B // Fintype.card (Changed g f) ≤ s}) :
    Fin s → Option (A × B) :=
  fun j ↦ if hj : j.val < Fintype.card (Changed g f.val) then
    let x := (Fintype.equivFin (Changed g f.val)).symm ⟨j.val, hj⟩
    some (x.val, f.val x.val)
  else none

private theorem sparseCode_eq_at_changed (s : ℕ)
    (f : {f : A → B // Fintype.card (Changed g f) ≤ s}) {x : A} (hx : f.val x ≠ g x) :
    ∃ j, sparseCode g s f j = some (x, f.val x) := by
  let j := Fintype.equivFin (Changed g f.val) ⟨x, hx⟩
  use Fin.castLE f.prop j
  have hj : j.val < Fintype.card (Changed g f.val) := j.isLt
  unfold sparseCode
  have hcast : (Fin.castLE f.prop j).val < Fintype.card (Changed g f.val) := hj
  rw [dif_pos hcast]
  change some (((Fintype.equivFin (Changed g f.val)).symm j).val,
    f.val ((Fintype.equivFin (Changed g f.val)).symm j).val) = _
  simp [j]

private theorem sparseCode_some (s : ℕ)
    (f : {f : A → B // Fintype.card (Changed g f) ≤ s}) {j : Fin s} {x : A} {b : B}
    (h : sparseCode g s f j = some (x, b)) : f.val x = b := by
  unfold sparseCode at h
  split at h
  · obtain ⟨hx, hb⟩ := Prod.mk.inj (Option.some.inj h)
    simpa only [hx] using hb
  · simp at h

private theorem sparseCode_injective (s : ℕ) : Function.Injective (sparseCode g s) := by
  intro f h he
  apply Subtype.ext
  funext x
  by_cases hf : f.val x = g x
  · by_cases hh : h.val x = g x
    · exact hf.trans hh.symm
    · obtain ⟨j, hj⟩ := sparseCode_eq_at_changed g s h hh
      exact sparseCode_some g s f (by rw [he, hj])
  · obtain ⟨j, hj⟩ := sparseCode_eq_at_changed g s f hf
    exact (sparseCode_some g s h (by rw [← he, hj])).symm

/-- A bounded number of changes of a finite function has a padded record of that length. -/
theorem card_sparse_changes_le [Fintype B] (s : ℕ) :
    Nat.card {f : A → B // Fintype.card (Changed g f) ≤ s} ≤
      (Fintype.card A * Fintype.card B + 1) ^ s := by
  classical
  rw [Nat.card_eq_fintype_card]
  have h := Fintype.card_le_of_injective (sparseCode g s) (sparseCode_injective g s)
  simpa only [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_fin] using h

end WignerDilation.OperatorProofs
