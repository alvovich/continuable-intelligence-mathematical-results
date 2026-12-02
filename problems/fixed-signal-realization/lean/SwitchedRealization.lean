import SwitchedRealization.Minimum
import SwitchedRealization.Algorithm

namespace SwitchedRealization

/-- For every positive dwell tuple the two-coordinate middle realization improves
the total dimension of the algorithmic realization. -/
theorem smaller_than_algorithm (s : Signal) :
    Realizes (reduced s) s ∧ 1 + 2 + 1 <
      modeDimension reach₀ unobs₀ + modeDimension reach₁ unobs₁ +
        modeDimension reach₂ unobs₂ := by
  refine ⟨reduced_realizes s, ?_⟩
  have h := congrArg (fun d : ℕ × ℕ × ℕ => d.1 + d.2.1 + d.2.2) algorithm_profile
  change modeDimension reach₀ unobs₀ + modeDimension reach₁ unobs₁ +
    modeDimension reach₂ unobs₂ = 1 + 3 + 1 at h
  rw [h]
  norm_num

end SwitchedRealization
