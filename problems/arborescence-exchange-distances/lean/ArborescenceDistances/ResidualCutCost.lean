import ArborescenceDistances.ResidualSearchCost
import ArborescenceDistances.CutCost

/-! # Compose actual residual-search counts with the minimum-cut round bound -/

namespace ArborescenceDistances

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

/-- A bounded query is charged only for rounds it actually executes. -/
def chargedCutVisits (S : Finset A) (p q : V) (k : ℕ) : ℕ :=
  (measuredMinimumCut tail head S p q k).1 * cutRoundVisitBound (Fintype.card V) S.card

theorem chargedCutVisits_budget (S : Finset A) (p q : V) (k : ℕ) :
    chargedCutVisits tail head S p q k ≤
      S.card * cutRoundVisitBound (Fintype.card V) S.card :=
  Nat.mul_le_mul_right _ (measuredMinimumCut_budget tail head S p q k)

/-- The exact rooted solver calls at most one threshold query for each vertex. -/
theorem rooted_cutVisits_budget (S : Finset A) (r : V) (k : ℕ) :
    (∑ v : V, chargedCutVisits tail head S r v k) ≤
      Fintype.card V * S.card * cutRoundVisitBound (Fintype.card V) S.card := by
  apply (sum_le_sum fun v _ => chargedCutVisits_budget tail head S r v k).trans
  simp [Nat.mul_assoc]

end ArborescenceDistances
