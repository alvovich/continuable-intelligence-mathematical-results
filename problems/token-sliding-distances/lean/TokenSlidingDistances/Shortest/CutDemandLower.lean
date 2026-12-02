import TokenSlidingDistances.Shortest.Projection
import TokenSlidingDistances.Shortest.TagFactor
import TokenSlidingDistances.Shortest.DemandCover
open scoped List

namespace TokenSlidingDistances

theorem cutDirections_append (i : ℕ) (left right : List (Bool × ℕ)) :
    cutDirections i (left ++ right) = cutDirections i left ++ cutDirections i right :=
  List.filterMap_append

/-- Entering the left side from the right forces a down crossing in the local word. -/
theorem relative_cut_down {n i : ℕ} {x y : ℕ × List (Bool × ℕ)}
    (h : Walk (LoggedEdge SplitEdge) n x y) (events : List (Bool × ℕ))
    (he : y.2 = x.2 ++ events) (ha : i ≤ x.1) (hb : y.1 < i) :
    false ∈ cutDirections i events := by
  obtain ⟨extra, hext, _, hcut⟩ := logged_cut_projection_aux (i := i) h
  have heq : events = extra := (List.append_right_inj _).mp (he.symm.trans hext)
  subst extra
  rw [decide_eq_true ha, decide_eq_false (not_le_of_gt hb)] at hcut
  have hc := edgeWord_balance hcut
  apply List.count_pos_iff.mp
  change (cutDirections i events).count true + 1 = (cutDirections i events).count false + 0 at hc
  omega

theorem between_up_events_forces_down {n i r l : ℕ}
    {x y : ℕ × List (Bool × ℕ)} (h : Walk (LoggedEdge SplitEdge) n x y)
    (hi : i ≤ r) (hl : l ≤ i) (lead middle tail : List (Bool × ℕ))
    (he : y.2 = x.2 ++ (lead ++ (true, r) :: (middle ++ (true, l) :: tail))) :
    false ∈ cutDirections i middle := by
  obtain ⟨a, b, p, q, rCost, _, _, hright, hrest⟩ :=
    factor_logged_event h lead (middle ++ (true, l) :: tail) (true, r) he
  have he' : y.2 = ((x.2 ++ lead) ++ [(true, r)]) ++ (middle ++ (true, l) :: tail) := by
    rw [he]
    simp only [List.append_assoc, List.singleton_append]
  obtain ⟨before, after, e1, e2, e3, _, hmid, hleft, _⟩ :=
    factor_logged_event hrest middle tail (true, l) he'
  refine relative_cut_down hmid middle rfl ?_ ?_
  · exact hi.trans_eq hright.2.2.symm
  · have hb : before + 1 = l := hleft.2.1.trans hleft.2.2
    omega

theorem start_right_forces_down_before_up {n i : ℕ} {x y : ℕ × List (Bool × ℕ)}
    (h : Walk (LoggedEdge SplitEdge) n x y) (hi : i ≤ x.1) (lead tail : List (Bool × ℕ))
    (he : y.2 = x.2 ++ (lead ++ (true, i) :: tail)) :
    false ∈ cutDirections i lead := by
  obtain ⟨a, b, p, q, r, _, hleft, htag, _⟩ := factor_logged_event h lead tail (true, i) he
  have ha : a + 1 = i := htag.2.1.trans htag.2.2
  exact relative_cut_down hleft lead rfl hi (by omega)

theorem finish_left_forces_down_after_up {n i : ℕ} {x y : ℕ × List (Bool × ℕ)}
    (h : Walk (LoggedEdge SplitEdge) n x y) (hi : y.1 < i) (lead tail : List (Bool × ℕ))
    (he : y.2 = x.2 ++ (lead ++ (true, i) :: tail)) :
    false ∈ cutDirections i tail := by
  obtain ⟨a, b, p, q, r, _, _, htag, hright⟩ := factor_logged_event h lead tail (true, i) he
  have hb : y.2 = ((x.2 ++ lead) ++ [(true, i)]) ++ tail := by
    rw [he]
    simp only [List.append_assoc, List.singleton_append]
  exact relative_cut_down hright tail hb htag.2.2.ge hi

/-- Each retained up label has exactly the corresponding up tag in the original trace. -/
theorem up_tag_filter (trace : List (Bool × ℕ)) :
    trace.filter Prod.fst = (upEdges trace).map (fun i => (true, i)) := by
  induction trace with
  | nil => rfl
  | cons h rest ih =>
    obtain ⟨dir, e⟩ := h
    cases dir <;> simp [upEdges, ih]

theorem up_sublist_lifts_tags {need : List ℕ} {trace : List (Bool × ℕ)}
    (h : need <+ upEdges trace) : (need.map (fun i => (true, i))) <+ trace := by
  have hs := h.map (fun i => (true, i))
  rw [← up_tag_filter] at hs
  exact hs.trans List.filter_sublist

end TokenSlidingDistances
