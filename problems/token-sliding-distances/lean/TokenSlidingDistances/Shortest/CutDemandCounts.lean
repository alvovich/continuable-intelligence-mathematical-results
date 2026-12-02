import TokenSlidingDistances.Shortest.CutDemandLower
open scoped List

namespace TokenSlidingDistances

private theorem up_pair_factors {u v : ℕ} {events : List (Bool × ℕ)}
    (h : [u, v] <+ upEdges events) :
    ∃ lead middle tail, events = lead ++ (true, u) :: (middle ++ (true, v) :: tail) := by
  have hh := up_sublist_lifts_tags h
  change [(true, u), (true, v)] <+ events at hh
  obtain ⟨lead, rest, he, hr⟩ := sublist_factor_first hh
  obtain ⟨middle, tail, hrest, _⟩ := sublist_factor_first hr
  exact ⟨lead, middle, tail, he.trans (congrArg (lead ++ (true, u) :: ·) hrest)⟩

theorem one_down_from_ordered_up_pair {s t n i r l : ℕ} {events : List (Bool × ℕ)}
    (h : Walk (LoggedEdge SplitEdge) n (s, []) (t, events))
    (hr : i ≤ r) (hl : l ≤ i) (hword : [r, l] <+ upEdges events) :
    1 ≤ (cutDirections i events).count false := by
  obtain ⟨lead, middle, tail, he⟩ := up_pair_factors hword
  have hm := at_least_one_down (between_up_events_forces_down h hr hl lead middle tail
    (List.nil_append _ ▸ he))
  have hjoin : events = (lead ++ [(true, r)]) ++ middle ++ [(true, l)] ++ tail := by
    rw [he]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hjoin]
  simp only [cutDirections_append, List.count_append]
  omega

/-- The internal bounce condition forces two distinct downs in every realizing walk. -/
theorem two_down_from_ordered_up_triple {s t n i r l : ℕ} {events : List (Bool × ℕ)}
    (h : Walk (LoggedEdge SplitEdge) n (s, []) (t, events))
    (hr : i ≤ r) (hl : l ≤ i) (hword : [r, i, l] <+ upEdges events) :
    2 ≤ (cutDirections i events).count false := by
  have hh := up_sublist_lifts_tags hword
  change [(true, r), (true, i), (true, l)] <+ events at hh
  obtain ⟨lead, rest, he1, hw1⟩ := sublist_factor_first hh
  obtain ⟨mid1, rest2, he2, hw2⟩ := sublist_factor_first hw1
  obtain ⟨mid2, tail, he3, _⟩ := sublist_factor_first hw2
  have hfirst := at_least_one_down (between_up_events_forces_down h hr (le_refl i)
    lead mid1 (mid2 ++ (true, l) :: tail) (by
      rw [he1, he2, he3, List.nil_append]))
  have hsecond := at_least_one_down (between_up_events_forces_down h (le_refl i) hl
    ((lead ++ [(true, r)]) ++ mid1) mid2 tail (by
      rw [he1, he2, he3, List.nil_append]
      simp only [List.append_assoc, List.cons_append, List.nil_append]))
  have hjoin : events =
      (lead ++ [(true, r)]) ++ mid1 ++ [(true, i)] ++ mid2 ++ [(true, l)] ++ tail := by
    rw [he1, he2, he3]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hjoin]
  simp only [cutDirections_append, List.count_append]
  omega

theorem two_down_from_start_right {s t n i l : ℕ} {events : List (Bool × ℕ)}
    (h : Walk (LoggedEdge SplitEdge) n (s, []) (t, events))
    (hs : i ≤ s) (hl : l ≤ i) (hword : [i, l] <+ upEdges events) :
    2 ≤ (cutDirections i events).count false := by
  obtain ⟨lead, middle, tail, he⟩ := up_pair_factors hword
  have hleft := at_least_one_down (start_right_forces_down_before_up h hs lead
    (middle ++ (true, l) :: tail) (by rw [List.nil_append]; exact he))
  have hright := at_least_one_down (between_up_events_forces_down h (le_refl i) hl lead
    middle tail (by rw [List.nil_append]; exact he))
  have hjoin : events = (lead ++ [(true, i)]) ++ middle ++ [(true, l)] ++ tail := by
    rw [he]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hjoin]
  simp only [cutDirections_append, List.count_append]
  omega

theorem two_down_from_finish_left {s t n r i : ℕ} {events : List (Bool × ℕ)}
    (h : Walk (LoggedEdge SplitEdge) n (s, []) (t, events))
    (ht : t < i) (hr : i ≤ r) (hword : [r, i] <+ upEdges events) :
    2 ≤ (cutDirections i events).count false := by
  obtain ⟨lead, middle, tail, he⟩ := up_pair_factors hword
  have hleft := at_least_one_down (between_up_events_forces_down h hr (le_refl i) lead
    middle tail (by rw [List.nil_append]; exact he))
  have hright := at_least_one_down (finish_left_forces_down_after_up h ht
    ((lead ++ [(true, r)]) ++ middle) tail (by
      rw [List.nil_append, he]
      simp only [List.append_assoc, List.cons_append, List.nil_append]))
  have hjoin : events = (lead ++ [(true, r)]) ++ middle ++ [(true, i)] ++ tail := by
    rw [he]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hjoin]
  simp only [cutDirections_append, List.count_append]
  omega

end TokenSlidingDistances
