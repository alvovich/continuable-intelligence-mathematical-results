import Mathlib.Data.Finset.Interval
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # One-coordinate reconfiguration with sufficiency at every actual intermediate state -/

namespace SupportReachability
open Relation
variable {E : Type*}

/-- The only elementary operations are a one-coordinate insertion or its reverse. -/
def Step (A B : Finset E) : Prop := A ⋖ B ∨ B ⋖ A

/-- Every endpoint of every actual step is sufficient and respects the same memory budget. -/
def BudgetStep (F : Set (Finset E)) (k : ℕ) (A B : Finset E) : Prop :=
  A ∈ F ∧ B ∈ F ∧ A.card ≤ k ∧ B.card ≤ k ∧ Step A B

/-- A finite executable route, including the memory occupied by its initial state. -/
def Reach (F : Set (Finset E)) (k : ℕ) (A B : Finset E) : Prop :=
  A ∈ F ∧ A.card ≤ k ∧ ReflTransGen (BudgetStep F k) A B

/-- The order-theoretic cover relation is exactly the original coordinate-operation protocol. -/
theorem step_iff_insert (A B : Finset E) :
    Step A B ↔ (∃ e, ∃ he : e ∉ A, A.cons e he = B) ∨
      (∃ e, ∃ he : e ∉ B, B.cons e he = A) := by
  simp only [Step, Finset.covBy_iff_exists_cons]

/-- Each one-coordinate step is reversible without changing its occupied memory. -/
theorem budgetStep_symmetric (F : Set (Finset E)) (k : ℕ) {A B : Finset E} :
    BudgetStep F k A B → BudgetStep F k B A := by
  rintro ⟨hA, hB, hcA, hcB, hs⟩
  exact ⟨hB, hA, hcB, hcA, hs.symm⟩

/-- The final state remains sufficient and in budget, including an empty route. -/
theorem reach_target {F : Set (Finset E)} {k : ℕ} {A B : Finset E} (h : Reach F k A B) :
    B ∈ F ∧ B.card ≤ k := by
  obtain ⟨hA, hk, hp⟩ := h
  induction hp with
  | refl => exact ⟨hA, hk⟩
  | tail p e _ => exact ⟨e.2.1, e.2.2.2.1⟩

/-- A route in a smaller memory envelope is still the identical executable route in a larger one. -/
theorem reach_mono {F : Set (Finset E)} {k l : ℕ} {A B : Finset E}
    (hk : k ≤ l) (h : Reach F k A B) : Reach F l A B := by
  refine ⟨h.1, h.2.1.trans hk, Relation.ReflTransGen.mono ?_ A B h.2.2⟩
  intro U V he
  exact ⟨he.1, he.2.1, he.2.2.1.trans hk, he.2.2.2.1.trans hk, he.2.2.2.2⟩

/-- Actual sequential routes concatenate with matching retained supports. -/
theorem reach_trans {F : Set (Finset E)} {k : ℕ} {A B C : Finset E}
    (hAB : Reach F k A B) (hBC : Reach F k B C) : Reach F k A C :=
  ⟨hAB.1, hAB.2.1, hAB.2.2.trans hBC.2.2⟩

/-- Reversing all actual steps gives a route with the same budget. -/
theorem reach_symmetric {F : Set (Finset E)} {k : ℕ} {A B : Finset E}
    (h : Reach F k A B) : Reach F k B A := by
  refine ⟨(reach_target h).1, (reach_target h).2, ?_⟩
  obtain ⟨_, _, hp⟩ := h
  induction hp with
  | refl => exact .refl
  | tail p e ih => exact (ReflTransGen.single (budgetStep_symmetric F k e)).trans ih

/-- Single additions construct the actual ascending path below its final support. -/
theorem ascending {F : Set (Finset E)}
    (upward : ∀ {A B}, A ∈ F → A ⊆ B → B ∈ F)
    {A B : Finset E} (hA : A ∈ F) (hAB : A ⊆ B) {k : ℕ} (hk : B.card ≤ k) :
    Reach F k A B := by
  classical
  have hp := (le_iff_reflTransGen_covBy (x := A) (y := B)).mp hAB
  refine ⟨hA, (Finset.card_le_card hAB).trans hk, ?_⟩
  clear hAB
  revert hk
  induction hp with
  | refl => intro _; exact .refl
  | @tail B C p e ih =>
    intro hC
    have hAB : A ⊆ B := le_iff_reflTransGen_covBy.mpr p
    have hB : B.card ≤ k := (Finset.card_le_card e.le).trans hC
    exact (ih hB).tail ⟨upward hA hAB, upward hA (hAB.trans e.le), hB, hC, Or.inl e⟩

/-- Adding the second support before removing the first attains the union-cardinality budget. -/
theorem union_route [DecidableEq E] {F : Set (Finset E)}
    (upward : ∀ {A B}, A ∈ F → A ⊆ B → B ∈ F)
    {A B : Finset E} (hA : A ∈ F) (hB : B ∈ F) :
    Reach F (A ∪ B).card A B := by
  classical
  exact reach_trans (ascending upward hA Finset.subset_union_left le_rfl)
    (reach_symmetric (ascending upward hB Finset.subset_union_right le_rfl))

end SupportReachability
