import DoubleTreeMinors.SupportReachability

/-! # Attained minimum memory barriers for one-coordinate sufficient reconfiguration -/

noncomputable section
namespace SupportBarriers
open SupportReachability
variable {E : Type*} [DecidableEq E]

/-- Each vertex is an actual sufficient retained coordinate set. -/
abbrev Sufficient (F : Set (Finset E)) := {A : Finset E // A ∈ F}

/-- The least memory budget admitting an actual finite one-coordinate route. -/
def barrier (F : Set (Finset E))
    (upward : ∀ {A B}, A ∈ F → A ⊆ B → B ∈ F) (A B : Sufficient F) : ℕ := by
  classical
  exact Nat.find (⟨(A.val ∪ B.val).card, union_route upward A.property B.property⟩ :
    ∃ k, Reach F k A.val B.val)

/-- The minimum budget is attained by an actual finite route. -/
theorem barrier_attained (F : Set (Finset E))
    (upward : ∀ {A B}, A ∈ F → A ⊆ B → B ∈ F) (A B : Sufficient F) :
    Reach F (barrier F upward A B) A.val B.val := by
  classical
  exact Nat.find_spec (⟨(A.val ∪ B.val).card, union_route upward A.property B.property⟩ :
    ∃ k, Reach F k A.val B.val)

/-- Feasible memory budgets are exactly the integers above the attained minimum. -/
theorem barrier_le_iff (F : Set (Finset E))
    (upward : ∀ {A B}, A ∈ F → A ⊆ B → B ∈ F) (A B : Sufficient F) (k : ℕ) :
    barrier F upward A B ≤ k ↔ Reach F k A.val B.val := by
  classical
  constructor
  · intro h
    exact reach_mono h (barrier_attained F upward A B)
  · intro h
    exact Nat.find_min' (⟨(A.val ∪ B.val).card, union_route upward A.property B.property⟩ :
      ∃ k, Reach F k A.val B.val) h

/-- Both endpoints occupy memory along every actual route. -/
theorem barrier_lower (F : Set (Finset E))
    (upward : ∀ {A B}, A ∈ F → A ⊆ B → B ∈ F) (A B : Sufficient F) :
    max A.val.card B.val.card ≤ barrier F upward A B :=
  max_le (barrier_attained F upward A B).2.1
    (reach_target (barrier_attained F upward A B)).2

/-- The add-before-delete route gives the exact universal union upper bound. -/
theorem barrier_upper (F : Set (Finset E))
    (upward : ∀ {A B}, A ∈ F → A ⊆ B → B ∈ F) (A B : Sufficient F) :
    barrier F upward A B ≤ (A.val ∪ B.val).card :=
  (barrier_le_iff F upward A B _).mpr (union_route upward A.property B.property)

/-- Reversing the same coordinate operations preserves the optimal peak. -/
theorem barrier_symm (F : Set (Finset E))
    (upward : ∀ {A B}, A ∈ F → A ⊆ B → B ∈ F) (A B : Sufficient F) :
    barrier F upward A B = barrier F upward B A := by
  apply le_antisymm
  · exact (barrier_le_iff F upward A B _).mpr
      (reach_symmetric (barrier_attained F upward B A))
  · exact (barrier_le_iff F upward B A _).mpr
      (reach_symmetric (barrier_attained F upward A B))

/-- Matching actual routes concatenate without adding their peak memory budgets. -/
theorem barrier_triangle (F : Set (Finset E))
    (upward : ∀ {A B}, A ∈ F → A ⊆ B → B ∈ F) (A B C : Sufficient F) :
    barrier F upward A C ≤ max (barrier F upward A B) (barrier F upward B C) :=
  (barrier_le_iff F upward A C _).mpr
    (reach_trans (reach_mono (le_max_left _ _) (barrier_attained F upward A B))
      (reach_mono (le_max_right _ _) (barrier_attained F upward B C)))

/-- Remaining at the same sufficient support consumes exactly its own storage. -/
theorem barrier_self (F : Set (Finset E))
    (upward : ∀ {A B}, A ∈ F → A ⊆ B → B ∈ F) (A : Sufficient F) :
    barrier F upward A A = A.val.card := by
  apply le_antisymm
  · simpa only [Finset.union_self] using barrier_upper F upward A A
  · simpa only [max_self] using barrier_lower F upward A A

/-- The barrier laws, with the route attaining the minimum explicitly retained. -/
theorem barrier_laws (F : Set (Finset E))
    (upward : ∀ {A B}, A ∈ F → A ⊆ B → B ∈ F) (A B C : Sufficient F) :
    Reach F (barrier F upward A B) A.val B.val ∧
      max A.val.card B.val.card ≤ barrier F upward A B ∧
      barrier F upward A B ≤ (A.val ∪ B.val).card ∧
      barrier F upward A B = barrier F upward B A ∧
      barrier F upward A C ≤ max (barrier F upward A B) (barrier F upward B C) :=
  ⟨barrier_attained F upward A B, barrier_lower F upward A B, barrier_upper F upward A B,
    barrier_symm F upward A B, barrier_triangle F upward A B C⟩

end SupportBarriers
