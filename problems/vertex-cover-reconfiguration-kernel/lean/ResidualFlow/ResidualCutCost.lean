import ResidualFlow.ResidualSearchCost
import ResidualFlow.FlowCutTest

/-! # Compose actual residual-search counts with the minimum-cut round bound -/

namespace ResidualFlow

open Finset

/-- Budget for each original or augmented residual search, including trace recovery. -/
def residualSearchProbeBound (v : ℕ) : ℕ :=
  (v + 1) * (v * (v * v) + 1) + (1 + v * (v * (v * (v * v) + 2)))

variable {A V : Type*} [LinearOrder A] [LinearOrder V] [DecidableEq V] [Fintype V]
variable (tail head : A → V)

/-- The charged scan is the executed BFS count times the maximum arc scan per edge. -/
def residualSearchVisits (S U : Finset A) (p q : V) : ℕ :=
  let vertices := (univ : Finset V).sort
  (measuredBreadthRoute vertices (residualEdge tail head S U) p q).1 * (S.card + 1)

theorem residualSearchVisits_budget (S U : Finset A) (p q : V) :
    residualSearchVisits tail head S U p q ≤ residualSearchProbeBound (Fintype.card V) *
      (S.card + 1) := by
  unfold residualSearchVisits residualSearchProbeBound
  apply Nat.mul_le_mul_right
  have h := measuredBreadthRoute_budget (univ : Finset V).sort (residualEdge tail head S U) p q
  have hl : ((univ : Finset V).sort).length = Fintype.card V :=
    (length_sort (s := (univ : Finset V)) (· ≤ ·)).trans card_univ
  rwa [hl] at h

/-- An explicit per-round polynomial also counts the arc update along the recovered route. -/
def cutRoundVisitBound (v m : ℕ) : ℕ := (residualSearchProbeBound v + v) * (m + 1)

end ResidualFlow
