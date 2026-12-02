import TwoMoveBipartite.ComparableExecution
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Exact scanned-list counts for the traversal and component-labeling kernels -/

namespace TwoMoveBipartite

open Finset

variable {n : ℕ}

def ListedGraph.entries (g : ListedGraph n) : ℕ := ∑ v : Fin n, g.neighbors[v.1].length

instance (g : ListedGraph n) : DecidableRel g.toSimpleGraph.Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∈ _))

theorem ListedGraph.entries_eq_twice_edges (g : ListedGraph n) :
    g.entries = 2 * g.toSimpleGraph.edgeFinset.card := by
  rw [← g.toSimpleGraph.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro v _
  have he : (g.neighbors[v.1]).toFinset = g.toSimpleGraph.neighborFinset v := by
    ext w
    rw [List.mem_toFinset, SimpleGraph.mem_neighborFinset]
    rfl
  rw [← List.toFinset_card_of_nodup (g.unique v), he, SimpleGraph.card_neighborFinset_eq_degree]

theorem visit_scan_entries_le (g : ListedGraph n) (allowed : Mask n) (s : Fin n)
    (h : s ∈ allowed.selected) (fuel : ℕ) :
    (visit g allowed fuel (VisitState.init s)).probes ≤ g.entries := by
  rw [VisitState.visit_probe_eq (VisitState.valid_init g allowed s h) fuel
    (show (VisitState.init s).probes = _ by simp [VisitState.init])]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem visit_stack_le (g : ListedGraph n) (allowed : Mask n) (s : Fin n)
    (h : s ∈ allowed.selected) (fuel : ℕ) :
    (visit g allowed fuel (VisitState.init s)).queue.todo.length ≤ n := by
  let q := visit g allowed fuel (VisitState.init s)
  have inv := VisitState.visit_valid (VisitState.valid_init g allowed s h) fuel
  change q.queue.todo.length ≤ n
  rw [← List.toFinset_card_of_nodup inv.pending_nodup]
  simpa only [Fintype.card_fin] using card_le_univ q.queue.todo.toFinset

namespace ForestState

/-- The real row visited in one labeling step, after the seed cursor has advanced. -/
def rowVisits (g : ListedGraph n) (allowed : Mask n) (q : ForestState n) : ℕ :=
  match (q.seed allowed).frontier.queue.todo with
  | [] => 0
  | v :: _ => g.neighbors[v.1].length

theorem step_rowVisits_eq {g : ListedGraph n} {allowed : Mask n} {q : ForestState n}
    (h : Valid g allowed q) :
    (∑ v ∈ (q.step g allowed).done.selected, g.neighbors[v.1].length) =
      (∑ v ∈ q.done.selected, g.neighbors[v.1].length) + q.rowVisits g allowed := by
  let q' := q.seed allowed
  have inv : Valid g allowed q' := valid_seed h
  cases he : q'.frontier.queue.todo with
  | nil =>
    change (∑ v ∈ (q'.scanRow g allowed).done.selected, g.neighbors[v.1].length) =
      (∑ v ∈ q.done.selected, g.neighbors[v.1].length) + _
    simp only [scanRow, he, q', seed_done, rowVisits, Nat.add_zero]
  | cons v vs =>
    have hv : v ∈ q'.frontier.queue.todo := he.symm ▸ List.mem_cons_self ..
    have seen := (inv.partition v).mpr (Or.inr hv)
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp ((inv.coherent v).mpr seen)
    have hn : v ∉ q.done.selected := by simpa only [q', seed_done] using inv.disjoint v hv
    have sums : (q'.scanRow g allowed).done = q.done.mark v := by
      simp only [scanRow, he, hr, q', seed_done]
    have cost : q.rowVisits g allowed = g.neighbors[v.1].length := by
      change (match q'.frontier.queue.todo with
        | [] => 0
        | u :: _ => g.neighbors[u.1].length) = _
      rw [he]
    change (∑ v ∈ (q'.scanRow g allowed).done.selected, g.neighbors[v.1].length) = _
    rw [sums, VisitState.mark_selected, sum_insert hn, cost, Nat.add_comm]

/-- The labeled forest's actual row scan counts, preserving the same result. -/
def measuredRun (g : ListedGraph n) (allowed : Mask n) : ℕ → ForestState n → ℕ × ForestState n :=
  Nat.rec (fun q => (0, q)) fun _ rec q =>
    let result := rec (q.step g allowed)
    (q.rowVisits g allowed + result.1, result.2)

theorem measuredRun_result (g : ListedGraph n) (allowed : Mask n) (q : ForestState n) (fuel : ℕ) :
    (measuredRun g allowed fuel q).2 = run g allowed fuel q := by
  induction fuel generalizing q with
  | zero => rfl
  | succ fuel ih => exact ih (q.step g allowed)

theorem measuredRun_entries {g : ListedGraph n} {allowed : Mask n} {q : ForestState n}
    (h : Valid g allowed q) (fuel : ℕ) :
    (∑ v ∈ (measuredRun g allowed fuel q).2.done.selected, g.neighbors[v.1].length) =
      (∑ v ∈ q.done.selected, g.neighbors[v.1].length) + (measuredRun g allowed fuel q).1 := by
  induction fuel generalizing q with
  | zero => simp [measuredRun]
  | succ fuel ih =>
    change (∑ v ∈ (measuredRun g allowed fuel (q.step g allowed)).2.done.selected,
      g.neighbors[v.1].length) = _
    rw [ih (step_valid h), step_rowVisits_eq h]
    exact Nat.add_assoc _ _ _

theorem wholeForest_scan_entries_le (g : ListedGraph n) (allowed : Mask n) :
    (measuredRun g allowed n (initial n)).1 ≤ g.entries := by
  have eq := measuredRun_entries (valid_initial g allowed) n
  have hzero : (∑ v ∈ (initial n).done.selected, g.neighbors[v.1].length) = 0 := by
    simp [initial]
  rw [hzero, Nat.zero_add] at eq
  rw [← eq]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

end ForestState
end TwoMoveBipartite
