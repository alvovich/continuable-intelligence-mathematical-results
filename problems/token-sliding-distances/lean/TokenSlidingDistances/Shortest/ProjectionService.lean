import TokenSlidingDistances.Shortest.ClipSplit
import TokenSlidingDistances.Shortest.DownBlockOptimal
open scoped List

namespace TokenSlidingDistances

private theorem upDemand_index_range {l r : ℕ} (hlr : l ≤ r) {i : ℕ}
    (hi : i ∈ upDemand l r) : l ≤ i ∧ i ≤ r := by
  by_cases h : l = r
  · rw [upDemand, if_pos h, List.mem_singleton] at hi
    subst i
    exact ⟨le_rfl, hlr⟩
  · rw [upDemand, if_neg h, List.mem_append, List.mem_append,
      List.mem_singleton, List.mem_singleton] at hi
    rcases hi with (rfl | hmid) | rfl
    · exact ⟨hlr, le_rfl⟩
    · have hi' := mem_descendingEdges.mp hmid
      omega
    · exact ⟨le_rfl, hlr⟩

private theorem upEdges_project {a b : ℕ} (events : List (Bool × ℕ)) :
    upEdges (events.filter (inBlock a b)) =
      (upEdges events).filter (fun i => decide (a < i ∧ i ≤ b)) := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
    obtain ⟨dir, i⟩ := event
    by_cases h : a < i ∧ i ≤ b
    · have hb : inBlock a b (dir, i) := decide_eq_true h
      rw [List.filter_cons_of_pos hb]
      cases dir
      · exact ih
      · change i :: upEdges (rest.filter (inBlock a b)) =
          (i :: upEdges rest).filter (fun j => decide (a < j ∧ j ≤ b))
        simp [h, ih]
    · have hb : ¬inBlock a b (dir, i) := fun h' => h (of_decide_eq_true h')
      rw [List.filter_cons_of_neg hb]
      cases dir
      · exact ih
      · change upEdges (rest.filter (inBlock a b)) =
          (i :: upEdges rest).filter (fun j => decide (a < j ∧ j ≤ b))
        simp [h, ih]

private theorem downEdges_project {a b : ℕ} (events : List (Bool × ℕ)) :
    downEdges (events.filter (inBlock a b)) =
      (downEdges events).filter (fun i => decide (a < i ∧ i ≤ b)) := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
    obtain ⟨dir, i⟩ := event
    by_cases h : a < i ∧ i ≤ b
    · have hb : inBlock a b (dir, i) := decide_eq_true h
      rw [List.filter_cons_of_pos hb]
      cases dir
      · change i :: downEdges (rest.filter (inBlock a b)) =
          (i :: downEdges rest).filter (fun j => decide (a < j ∧ j ≤ b))
        simp [h, ih]
      · exact ih
    · have hb : ¬inBlock a b (dir, i) := fun h' => h (of_decide_eq_true h')
      rw [List.filter_cons_of_neg hb]
      cases dir
      · change downEdges (rest.filter (inBlock a b)) =
          (i :: downEdges rest).filter (fun j => decide (a < j ∧ j ≤ b))
        simp [h, ih]
      · exact ih

theorem projected_up_demand {a b l r : ℕ} {other : List (Bool × ℕ)}
    (ha : a < l) (hlr : l ≤ r) (hb : r ≤ b) (h : upDemand l r <+ upEdges other) :
    upDemand l r <+ upEdges (other.filter (inBlock a b)) := by
  rw [upEdges_project]
  have hs := h.filter (fun i => decide (a < i ∧ i ≤ b))
  have hkept : (upDemand l r).filter (fun i => decide (a < i ∧ i ≤ b)) = upDemand l r :=
    List.filter_eq_self.mpr fun i hi => by
      obtain ⟨hl, hr⟩ := upDemand_index_range hlr hi
      exact decide_eq_true ⟨ha.trans_le hl, hr.trans hb⟩
  rwa [hkept] at hs

theorem projected_down_demand {a b l r : ℕ} {other : List (Bool × ℕ)}
    (ha : a < l) (hlr : l ≤ r) (hb : r ≤ b)
    (h : (upDemand l r).reverse <+ downEdges other) :
    (upDemand l r).reverse <+ downEdges (other.filter (inBlock a b)) := by
  rw [downEdges_project]
  have hs := h.filter (fun i => decide (a < i ∧ i ≤ b))
  have hkept : (upDemand l r).reverse.filter (fun i => decide (a < i ∧ i ≤ b)) =
      (upDemand l r).reverse := List.filter_eq_self.mpr fun i hi => by
    obtain ⟨hl, hr⟩ := upDemand_index_range hlr (List.mem_reverse.mp hi)
    exact decide_eq_true ⟨ha.trans_le hl, hr.trans hb⟩
  rwa [hkept] at hs

end TokenSlidingDistances
