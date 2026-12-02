import TwoMoveBipartite.TraversalCosts

/-! # Each forced adjacency row is scanned only once during incidence accumulation -/

namespace TwoMoveBipartite

open Finset

variable {n : ℕ}

private theorem sum_nodup_list_eq_finset (xs : List (Fin n)) (f : Fin n → ℕ) (h : xs.Nodup) :
    (xs.map f).sum = ∑ x ∈ xs.toFinset, f x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn, hxs⟩ := List.nodup_cons.mp h
    have hnot : x ∉ xs.toFinset := fun h => hn (List.mem_toFinset.mp h)
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, sum_insert hnot, ih hxs]

theorem bucket_rows_scanned_once (g : ListedGraph n) (forced : Labels n) :
    (∑ r : Fin n, (((componentBuckets forced).row r).map
      (fun v => g.neighbors[v.1].length)).sum) ≤ g.entries := by
  let B (r : Fin n) := ((componentBuckets forced).row r).toFinset
  let weight (v : Fin n) := g.neighbors[v.1].length
  have pairwise : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint B := by
    intro r _ s _ ne
    apply disjoint_left.mpr
    intro v vr vs
    have hr := (mem_componentBuckets forced v r).mp (List.mem_toFinset.mp vr)
    have hs := (mem_componentBuckets forced v s).mp (List.mem_toFinset.mp vs)
    exact ne (Option.some.inj (hr.symm.trans hs))
  calc
    _ = ∑ r : Fin n, ∑ v ∈ B r, weight v :=
      sum_congr rfl fun r _ => sum_nodup_list_eq_finset _ _ (componentBuckets_nodup forced r)
    _ = ∑ v ∈ (univ : Finset (Fin n)).biUnion B, weight v := (sum_biUnion pairwise).symm
    _ ≤ g.entries := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem incidence_updates_le (g : ListedGraph n) (forced optional : Labels n) :
    (∑ r : Fin n, (touchingLabels g (componentBuckets forced) optional r).length) ≤ g.entries := by
  apply le_trans (b := ∑ r : Fin n, (((componentBuckets forced).row r).map
    (fun v => g.neighbors[v.1].length)).sum) ?_ (bucket_rows_scanned_once g forced)
  apply sum_le_sum
  intro r _
  rw [touchingLabels, List.length_flatMap]
  exact List.sum_le_sum fun v _ => List.length_filterMap_le _ _

end TwoMoveBipartite
