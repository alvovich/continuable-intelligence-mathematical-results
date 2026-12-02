import TokenSlidingDistances.Shortest.TagFactor
import TokenSlidingDistances.Shortest.Projection
namespace TokenSlidingDistances

universe u v

private theorem logged_strip_aux {σ : Type u} {Tag : Type v}
    {step : Tag → ℕ → σ → σ → Prop} {n : ℕ} {x y : σ × List Tag}
    (h : Walk (LoggedEdge step) n x y) :
    ∃ extra, y.2 = x.2 ++ extra ∧ Walk (LoggedEdge step) n (x.1, []) (y.1, extra) := by
  induction h with
  | nil => exact ⟨[], (List.append_nil _).symm, Walk.nil _⟩
  | @cons a b x y z hstep rest ih =>
    obtain ⟨e, he, ht⟩ := hstep
    obtain ⟨extra, hex, htail⟩ := ih
    have h1 : Walk (LoggedEdge step) a (x.1, []) (y.1, [e]) := by
      simpa only [Nat.add_zero] using Walk.cons ⟨e, he, rfl⟩ (Walk.nil (y.1, [e]))
    refine ⟨e :: extra, ?_, logged_walk_append h1 htail⟩
    rw [hex, ht, List.append_assoc]
    rfl

/-- Drop the initial log while retaining the exact same typed walk. -/
theorem logged_walk_strip_prefix {σ : Type u} {Tag : Type v}
    {step : Tag → ℕ → σ → σ → Prop} {n : ℕ} {x y : σ × List Tag}
    (h : Walk (LoggedEdge step) n x y) (trace : List Tag) (he : y.2 = x.2 ++ trace) :
    Walk (LoggedEdge step) n (x.1, []) (y.1, trace) := by
  obtain ⟨extra, hex, hw⟩ := logged_strip_aux h
  have hc : trace = extra := (List.append_right_inj _).1 (he.symm.trans hex)
  rwa [hc]

/-- A visit is a factorization of a split word into two legal exact-length pieces. -/
def HasSplitVisit (s t pivot : ℕ) (word : List (Bool × ℕ)) : Prop :=
  ∃ first last, word = first ++ last ∧
    Walk (LoggedEdge SplitEdge) first.length (s, []) (pivot, first) ∧
    Walk (LoggedEdge SplitEdge) last.length (pivot, []) (t, last)

theorem log_visit_from_incident_tag {s t pivot cost : ℕ} {word : List (Bool × ℕ)}
    (h : Walk (LoggedEdge SplitEdge) cost (s, []) (t, word))
    {e : Bool × ℕ} (he : e ∈ word)
    (hincident : ∀ {n x y}, SplitEdge e n x y → x = pivot ∨ y = pivot) :
    HasSplitVisit s t pivot word := by
  obtain ⟨left, right, hword⟩ := List.append_of_mem he
  obtain ⟨a, b, c1, c2, c3, _, hpre, hstep, hpost⟩ :=
    factor_logged_event h left right e (by simpa only [List.nil_append] using hword)
  have hpre' : Walk (LoggedEdge SplitEdge) left.length (s, []) (a, left) := by
    rw [← (logged_cut_projection (i := 0) (by simpa only [List.nil_append] using hpre)).1]
    simpa only [List.nil_append] using hpre
  have hpost' : Walk (LoggedEdge SplitEdge) right.length (b, []) (t, right) := by
    have hq := logged_walk_strip_prefix hpost right (by
      simp only [List.nil_append, List.append_assoc, List.singleton_append]
      exact hword)
    rw [← (logged_cut_projection (i := 0) hq).1]
    exact hq
  have htag : Walk (LoggedEdge SplitEdge) 1 (a, []) (b, [e]) := by
    have hc : c2 = 1 := hstep.1
    subst c2
    simpa only [Nat.add_zero] using Walk.cons ⟨e, hstep, rfl⟩ (Walk.nil (b, [e]))
  obtain hsa | hsb := hincident hstep
  · subst pivot
    refine ⟨left, e :: right, hword, hpre', ?_⟩
    rw [List.length_cons, Nat.add_comm]
    exact logged_walk_append htag hpost'
  · subst pivot
    refine ⟨left ++ [e], right, ?_, ?_, hpost'⟩
    · rw [hword, List.append_assoc, List.singleton_append]
    · rw [List.length_append, List.length_singleton]
      exact logged_walk_append hpre' htag

theorem visit_upper_from_edge {s t pivot cost : ℕ} {word : List (Bool × ℕ)}
    (h : Walk (LoggedEdge SplitEdge) cost (s, []) (t, word))
    (he : ∃ dir, (dir, pivot) ∈ word) : HasSplitVisit s t pivot word := by
  obtain ⟨dir, hd⟩ := he
  exact log_visit_from_incident_tag h hd fun hs =>
    by cases dir
       · exact Or.inl hs.2.2
       · exact Or.inr hs.2.2

theorem visit_lower_from_edge {s t pivot cost : ℕ} {word : List (Bool × ℕ)}
    (h : Walk (LoggedEdge SplitEdge) cost (s, []) (t, word))
    (he : ∃ dir, (dir, pivot + 1) ∈ word) : HasSplitVisit s t pivot word := by
  obtain ⟨dir, hd⟩ := he
  apply log_visit_from_incident_tag h hd
  intro n x y hs
  cases dir
  · have h1 := hs.2.1
    have h2 := hs.2.2
    exact Or.inr (by omega)
  · have h1 := hs.2.1
    have h2 := hs.2.2
    exact Or.inl (by omega)

end TokenSlidingDistances
