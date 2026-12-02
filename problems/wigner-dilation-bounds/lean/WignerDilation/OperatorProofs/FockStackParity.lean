import WignerDilation.OperatorProofs.FockAdjacentReturn

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

variable {D I : Type*} [DecidableEq I]

/-- A returning stack word has even length, by exact deletion of adjacent pairs. -/
theorem even_length_of_returning_stackRun (f : D → WordStackOp I) (l : List D)
    (h : fockStackRun f l (some []) = some []) : Even l.length := by
  generalize hl : l.length = n
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    by_cases hEmpty : l = []
    · rw [hEmpty, List.length_nil] at hl
      exact ⟨0, by omega⟩
    obtain ⟨l₁, l₂, x, y, i, rfl, hx, hy⟩ := exists_adjacent_of_returning_stackRun f l hEmpty h
    have hRun := (fockStackRun_delete_adjacent f l₁ l₂ x y i hx hy (some [])).symm.trans h
    have hSmall : (l₁ ++ l₂).length < n := by
      simp only [List.length_append, List.length_cons] at hl ⊢
      omega
    obtain ⟨k, hk⟩ := ih (l₁ ++ l₂).length hSmall (l₁ ++ l₂) hRun rfl
    refine ⟨k + 1, ?_⟩
    simp only [List.length_append, List.length_cons] at hl hk
    omega

end WignerDilation.OperatorProofs
