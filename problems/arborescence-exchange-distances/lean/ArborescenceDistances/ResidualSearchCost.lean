import ArborescenceDistances.SearchCost

/-! # Count the residual BFS work in path recovery as well as distance search -/

namespace ArborescenceDistances

open Finset

variable {X : Type*} [DecidableEq X] [Fintype X]

/-- Charge recomputation of an earlier layer for every visited successor. -/
def measuredReachRecovery (vertices : List X) (edge : X → X → Bool) (t : X) :
    ℕ → X → ℕ × Option (List X) :=
  Nat.rec (fun s => (1, if s = t then some [s] else none)) fun n rec s =>
    let layer := measuredReachLayer edge t n
    let next := measuredFind (fun u => edge s u && decide (u ∈ layer.2)) vertices
    let spent := next.1 * (layer.1 + 2)
    match next.2 with
    | none => (spent, none)
    | some u =>
      let rest := rec u
      (spent + rest.1, rest.2.map (List.cons s))

theorem measuredReachRecovery_succ (vertices : List X) (edge : X → X → Bool) (s t : X)
    (n : ℕ) :
    measuredReachRecovery vertices edge t (n + 1) s =
      let layer := measuredReachLayer edge t n
      let next := measuredFind (fun u => edge s u && decide (u ∈ layer.2)) vertices
      let spent := next.1 * (layer.1 + 2)
      match next.2 with
      | none => (spent, none)
      | some u =>
        let rest := measuredReachRecovery vertices edge t n u
        (spent + rest.1, rest.2.map (List.cons s)) := rfl

theorem measuredReachRecovery_result (vertices : List X) (edge : X → X → Bool) (s t : X)
    (n : ℕ) :
    (measuredReachRecovery vertices edge t n s).2 = recoverReachTrace vertices edge t n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change (measuredReachRecovery vertices edge t (n + 1) s).2 =
      (vertices.find? (fun u => edge s u && decide (u ∈ reachLayer edge t n))).bind
        (fun u => (recoverReachTrace vertices edge t n u).map (List.cons s))
    rw [measuredReachRecovery_succ]
    dsimp only []
    simp only [measuredFind_result, measuredReachLayer_same]
    split
    · simp_all only [Option.bind_none]
    · simp_all only [Option.bind_some]

theorem measuredReachRecovery_budget (vertices : List X) (edge : X → X → Bool) (s t : X)
    (n capSize : ℕ) (cap : n ≤ capSize) :
    (measuredReachRecovery vertices edge t n s).1 ≤
      1 + n * (vertices.length * (capSize * (Fintype.card X * Fintype.card X) + 2)) := by
  induction n generalizing s with
  | zero => simp [measuredReachRecovery]
  | succ n ih =>
    rw [measuredReachRecovery_succ]
    dsimp only []
    let term := fun u => edge s u && decide (u ∈ (measuredReachLayer edge t n).2)
    let q := vertices.length * (capSize * (Fintype.card X * Fintype.card X) + 2)
    have hdepth := (measuredReachLayer_probes edge t n).trans
      (Nat.mul_le_mul_right _ (Nat.le_of_succ_le cap))
    have hbefore : (measuredFind term vertices).1 * ((measuredReachLayer edge t n).1 + 2) ≤ q :=
      Nat.mul_le_mul (measuredFind_budget term vertices) (Nat.add_le_add_right hdepth 2)
    rw [show 1 + (n + 1) * q = q + (1 + n * q) by ring]
    split
    · exact hbefore.trans (Nat.le_add_right _ _)
    · exact Nat.add_le_add hbefore (ih _ (Nat.le_of_succ_le cap))

/-- Count both the depth search and all recomputed layers in the returned route. -/
def measuredBreadthRoute (vertices : List X) (edge : X → X → Bool) (s t : X) :
    ℕ × Option (ℕ × List X) :=
  let distance := measuredFirstReach edge s t
  match distance.2 with
  | none => (distance.1, none)
  | some n =>
    let rest := measuredReachRecovery vertices edge t n s
    (distance.1 + rest.1, rest.2.map (fun xs => (n, xs)))

theorem measuredBreadthRoute_result (vertices : List X) (edge : X → X → Bool) (s t : X) :
    (measuredBreadthRoute vertices edge s t).2 = searchTrace vertices edge s t := by
  simp only [measuredBreadthRoute, measuredFirstReach_result, searchTrace]
  split
  · simp_all only [Option.bind_none]
  · simp_all only [Option.bind_some, measuredReachRecovery_result]

theorem measuredBreadthRoute_budget (vertices : List X) (edge : X → X → Bool) (s t : X) :
    (measuredBreadthRoute vertices edge s t).1 ≤
      (Fintype.card X + 1) * (Fintype.card X * (Fintype.card X * Fintype.card X) + 1) +
        (1 + Fintype.card X * (vertices.length *
          (Fintype.card X * (Fintype.card X * Fintype.card X) + 2))) := by
  unfold measuredBreadthRoute
  dsimp only []
  split
  · exact (measuredFirstReach_budget _ _ _).trans (Nat.le_add_right _ _)
  · rename_i n h
    have hn := firstReach_some_le_card _ _ _ ((measuredFirstReach_result edge s t).symm.trans h)
    refine Nat.add_le_add (measuredFirstReach_budget _ _ _) ?_
    exact (measuredReachRecovery_budget vertices edge s t n _ hn).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) 1)

end ArborescenceDistances
