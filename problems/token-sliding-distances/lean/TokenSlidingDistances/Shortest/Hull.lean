import TokenSlidingDistances.Shortest.CutDemandLower
import TokenSlidingDistances.Shortest.Visit
import TokenSlidingDistances.Shortest.ClipSplit
import TokenSlidingDistances.Shortest.DownBlockOptimal
open scoped List

namespace TokenSlidingDistances

private theorem no_cut_tag_projection_nil {i : ℕ} (hp : 0 < i)
    {word : List (Bool × ℕ)} (h : ¬∃ d, (d, i) ∈ word) :
    word.filter (inBlock (i - 1) i) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro e he hkeep
  obtain ⟨hl, hr⟩ := of_decide_eq_true hkeep
  have heq : e.2 = i := by omega
  exact h ⟨e.1, by rw [← heq]; exact he⟩

private theorem visit_same_side_without_cut {s t m i : ℕ}
    {word : List (Bool × ℕ)} (hp : 0 < i) (hvisit : HasSplitVisit s t m word)
    (h : ¬∃ d, (d, i) ∈ word) : clipSplit (i - 1) i s = clipSplit (i - 1) i m := by
  obtain ⟨first, last, he, hfirst, _⟩ := hvisit
  have hNo : ¬∃ d, (d, i) ∈ first := by
    rintro ⟨d, hd⟩
    exact h ⟨d, he ▸ List.mem_append_left last hd⟩
  have hclip := clip_logged_split (by omega : i - 1 ≤ i) hfirst
  rw [no_cut_tag_projection_nil hp hNo] at hclip
  exact congrArg Prod.fst (same_log_walk_eq hclip rfl).2

theorem two_visits_force_hull_hits {s t a b : ℕ} {word : List (Bool × ℕ)}
    (hLeft : HasSplitVisit s t a word) (hRight : HasSplitVisit s t b word)
    (i : ℕ) (hi : a < i) (hb : i ≤ b) :
    ∃ dir, (dir, i) ∈ word := by
  classical
  by_contra h
  have hp : 0 < i := by omega
  have h1 := visit_same_side_without_cut hp hLeft h
  have h2 := visit_same_side_without_cut hp hRight h
  have hl : clipSplit (i - 1) i a = i - 1 := by
    rw [clipSplit, max_eq_left (by omega : a ≤ i - 1), min_eq_left (by omega)]
  have hh : clipSplit (i - 1) i b = i := by
    rw [clipSplit, min_eq_right (hb.trans (le_max_right _ _))]
  rw [hl] at h1
  rw [hh] at h2
  omega

private theorem upDemand_endpoints (l r : ℕ) : l ∈ upDemand l r ∧ r ∈ upDemand l r := by
  by_cases he : l = r
  · subst r
    simp [upDemand]
  · simp [upDemand, he]

private theorem up_gives_tag {i : ℕ} {word : List (Bool × ℕ)} (hi : i ∈ upEdges word) :
    (true, i) ∈ word := by
  have hm : (true, i) ∈ (upEdges word).map (fun a => (true, a)) :=
    List.mem_map.mpr ⟨i, hi, rfl⟩
  rw [← up_tag_filter] at hm
  exact List.mem_of_mem_filter hm

private theorem down_gives_tag {i : ℕ} {word : List (Bool × ℕ)} (hi : i ∈ downEdges word) :
    (false, i) ∈ word := by
  obtain ⟨⟨s, j⟩, he, hs⟩ := List.mem_filterMap.mp hi
  cases s
  · have ht : j = i := Option.some.inj hs
    rwa [ht] at he
  · simp at hs

/-- Every supporting endpoint is a literal split visited by any realizing route. -/
def hullPoints (s t : ℕ) (up down : Finset (ℕ × ℕ)) : Finset ℕ :=
  insert s (insert t (((up ∪ down).image fun d => d.1 - 1) ∪
    ((up ∪ down).image Prod.snd)))

theorem hullPoints_nonempty (s t : ℕ) (up down : Finset (ℕ × ℕ)) :
    (hullPoints s t up down).Nonempty := ⟨s, Finset.mem_insert_self _ _⟩

theorem hull_point_visited {s t n : ℕ} {up down : Finset (ℕ × ℕ)}
    {word : List (Bool × ℕ)} (h : Walk (LoggedEdge SplitEdge) n (s, []) (t, word))
    (hu : servesUpBlock up word) (hd : servesDownBlock down word)
    (hPos : ∀ d ∈ up ∪ down, 0 < d.1)
    {m : ℕ} (hm : m ∈ hullPoints s t up down) :
    HasSplitVisit s t m word := by
  have hwalk : Walk (LoggedEdge SplitEdge) word.length (s, []) (t, word) := by
    rw [← (logged_cut_projection (i := 0) h).1]
    exact h
  simp only [hullPoints, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hm
  rcases hm with rfl | rfl | ⟨d, hmem, rfl⟩ | ⟨d, hmem, rfl⟩
  · exact ⟨[], word, rfl, Walk.nil _, hwalk⟩
  · exact ⟨word, [], (List.append_nil _).symm, hwalk, Walk.nil _⟩
  · apply visit_lower_from_edge h
    have hp := hPos d (Finset.mem_union.mpr hmem)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d.1)]
    obtain hU | hD := hmem
    · exact ⟨true, up_gives_tag ((hu d hU).subset (upDemand_endpoints _ _).1)⟩
    · exact ⟨false, down_gives_tag ((hd d hD).subset
        (List.mem_reverse.mpr (upDemand_endpoints _ _).1))⟩
  · apply visit_upper_from_edge h
    obtain hU | hD := hmem
    · exact ⟨true, up_gives_tag ((hu d hU).subset (upDemand_endpoints _ _).2)⟩
    · exact ⟨false, down_gives_tag ((hd d hD).subset
        (List.mem_reverse.mpr (upDemand_endpoints _ _).2))⟩

end TokenSlidingDistances
