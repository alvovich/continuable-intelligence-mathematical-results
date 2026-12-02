import ArborescenceDistances.FlowCutTest
import ArborescenceDistances.SearchCost

/-! # An exact count of residual augmentations in the minimum-cut backend -/

namespace ArborescenceDistances

open Finset

variable {A V : Type*} [LinearOrder A] [LinearOrder V] [DecidableEq V] [Fintype V]
variable (tail head : A → V)

/-- Instrument the actual augmentation calls, including the last failed call. -/
def measuredAugmentRounds (S : Finset A) (p q : V) : ℕ → Finset A → ℕ × Option (Finset A) :=
  Nat.rec (fun U => (0, some U)) fun _ rec U =>
    match augmentOnce tail head S U p q with
    | none => (1, none)
    | some W =>
      let rest := rec W
      (rest.1 + 1, rest.2)

theorem measuredAugmentRounds_succ (S : Finset A) (p q : V) (U : Finset A) (n : ℕ) :
    measuredAugmentRounds tail head S p q (n + 1) U =
      match augmentOnce tail head S U p q with
      | none => (1, none)
      | some W =>
        let rest := measuredAugmentRounds tail head S p q n W
        (rest.1 + 1, rest.2) := rfl

theorem measuredAugmentRounds_result (S : Finset A) (p q : V) (U : Finset A) (n : ℕ) :
    (measuredAugmentRounds tail head S p q n U).2 = augmentRounds tail head S p q n U := by
  induction n generalizing U with
  | zero => rfl
  | succ n ih =>
    rw [measuredAugmentRounds_succ, augmentRounds_succ]
    cases augmentOnce tail head S U p q with
    | none => rfl
    | some W => exact ih W

theorem measuredAugmentRounds_budget (S : Finset A) (p q : V) (U : Finset A) (n : ℕ) :
    (measuredAugmentRounds tail head S p q n U).1 ≤ n := by
  induction n generalizing U with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [measuredAugmentRounds_succ]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (ih _)

/-- The threshold guard limits a query to the number of supplied arc identifiers. -/
def measuredMinimumCut (S : Finset A) (p q : V) (k : ℕ) : ℕ × Bool :=
  if p = q then (0, true)
  else if k ≤ S.card then
    let work := measuredAugmentRounds tail head S p q k ∅
    (work.1, work.2.isSome)
  else (0, false)

theorem measuredMinimumCut_result (S : Finset A) (p q : V) (k : ℕ) :
    (measuredMinimumCut tail head S p q k).2 = minimumCutAtLeastBounded tail head S p q k := by
  by_cases hp : p = q
  · simp only [measuredMinimumCut, minimumCutAtLeastBounded, if_pos hp]
  · by_cases hk : k ≤ S.card
    · simp only [measuredMinimumCut, minimumCutAtLeastBounded, if_neg hp, if_pos hk,
        measuredAugmentRounds_result, minimumCutAtLeast]
    · simp only [measuredMinimumCut, minimumCutAtLeastBounded, if_neg hp, if_neg hk]

theorem measuredMinimumCut_budget (S : Finset A) (p q : V) (k : ℕ) :
    (measuredMinimumCut tail head S p q k).1 ≤ S.card := by
  unfold measuredMinimumCut
  split
  · exact Nat.zero_le _
  split
  · exact (measuredAugmentRounds_budget tail head S p q ∅ k).trans (by assumption)
  · exact Nat.zero_le _

omit [LinearOrder V] [Fintype V] in
/-- A residual predicate scan touches at most all original selected arc identifiers.
The runtime of one nested residual BFS is bounded by this factor times its probe count. -/
theorem residualWitness_candidate_bound (S U : Finset A) (p q : V) :
    (measuredFind (fun a => decide (residualPredicate tail head U p q a)) S.sort).1 ≤ S.card := by
  rw [← length_sort (s := S) (· ≤ ·)]
  exact measuredFind_budget _ _

end ArborescenceDistances
