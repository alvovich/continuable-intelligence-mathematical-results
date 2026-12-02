import TokenSlidingDistances.Shortest.Visit
namespace TokenSlidingDistances

/-- Split edge tags at the common boundary of the two child blocks. -/
def leftOfCut (m : ℕ) (e : Bool × ℕ) : Bool := decide (e.2 ≤ m)

def rightOfCut (m : ℕ) (e : Bool × ℕ) : Bool := !leftOfCut m e

private theorem separated_concat {m : ℕ} {left right : List (Bool × ℕ)}
    (hl : ∀ e ∈ left, e.2 ≤ m) (hr : ∀ e ∈ right, m < e.2) :
    (left ++ right).filter (leftOfCut m) = left ∧
      (left ++ right).filter (rightOfCut m) = right := by
  have h1 : left.filter (leftOfCut m) = left :=
    List.filter_eq_self.mpr fun e he => decide_eq_true (hl e he)
  have h2 : right.filter (rightOfCut m) = right :=
    List.filter_eq_self.mpr fun e he => by
      unfold rightOfCut leftOfCut
      rw [decide_eq_false (not_le_of_gt (hr e he))]
      rfl
  have h3 : left.filter (rightOfCut m) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    unfold rightOfCut leftOfCut
    rw [decide_eq_true (hl e he)]
    decide
  have h4 : right.filter (leftOfCut m) = [] :=
    List.filter_eq_nil_iff.mpr fun e he hf => (not_le_of_gt (hr e he)) (of_decide_eq_true hf)
  simp only [List.filter_append, h1, h2, h3, h4, List.nil_append, List.append_nil, and_self]

private theorem split_insert_separated {s t m : ℕ} {main other : List (Bool × ℕ)}
    (selectMain : (Bool × ℕ) → Bool)
    (hm : HasSplitVisit s t m main)
    (ho : Walk (LoggedEdge SplitEdge) other.length (m, []) (m, other))
    (hMain : ∀ e ∈ main, selectMain e)
    (hOther : ∀ e ∈ other, ¬selectMain e) :
    ∃ word : List (Bool × ℕ), Walk (LoggedEdge SplitEdge) word.length (s, []) (t, word) ∧
      word.length = main.length + other.length ∧
      word.filter selectMain = main ∧ word.filter (fun e => !selectMain e) = other := by
  obtain ⟨first, last, hmain, hfirst, hlast⟩ := hm
  have hexclude : other.filter selectMain = [] := List.filter_eq_nil_iff.mpr hOther
  have hs := splice_closed_walk hfirst ho hlast hexclude
  have h1 : first.filter (fun e => !selectMain e) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    rw [hMain e (by rw [hmain, List.mem_append]; exact Or.inl he)]
    decide
  have h2 : last.filter (fun e => !selectMain e) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    rw [hMain e (by rw [hmain, List.mem_append]; exact Or.inr he)]
    decide
  refine ⟨(first ++ other) ++ last, ?_, ?_, ?_, ?_⟩
  · simpa only [List.length_append] using hs.1
  · rw [hmain]
    simp only [List.length_append]
    omega
  · rw [hs.2, ← hmain]
    exact List.filter_eq_self.mpr hMain
  · rw [splice_projection_of_excursion h1 h2]
    apply List.filter_eq_self.mpr
    intro e he
    rw [Bool.eq_false_of_not_eq_true (hOther e he)]
    rfl

/-- Gluing two separated interval words at their common split. The exact filtered
projections and sum of local lengths are preserved in all four endpoint positions. -/
theorem glue_two_blocks {s t m : ℕ} {left right : List (Bool × ℕ)}
    (hL : Walk (LoggedEdge SplitEdge) left.length (min s m, []) (min t m, left))
    (hR : Walk (LoggedEdge SplitEdge) right.length (max s m, []) (max t m, right))
    (hVisitL : HasSplitVisit (min s m) (min t m) m left)
    (hVisitR : HasSplitVisit (max s m) (max t m) m right)
    (htagsL : ∀ e ∈ left, e.2 ≤ m) (htagsR : ∀ e ∈ right, m < e.2) :
    ∃ word : List (Bool × ℕ), Walk (LoggedEdge SplitEdge) word.length (s, []) (t, word) ∧
      word.length = left.length + right.length ∧
      word.filter (leftOfCut m) = left ∧ word.filter (rightOfCut m) = right := by
  by_cases hs : s ≤ m <;> by_cases ht : t ≤ m
  · rw [min_eq_left hs, min_eq_left ht] at hVisitL
    rw [max_eq_right hs, max_eq_right ht] at hR
    exact split_insert_separated (leftOfCut m) hVisitL hR
      (fun e he => decide_eq_true (htagsL e he))
      (fun e he hf => (not_le_of_gt (htagsR e he)) (of_decide_eq_true hf))
  · have ht' := le_of_not_ge ht
    rw [min_eq_left hs, min_eq_right ht'] at hL
    rw [max_eq_right hs, max_eq_left ht'] at hR
    exact ⟨left ++ right, by simpa only [List.length_append] using logged_walk_append hL hR,
      List.length_append, separated_concat htagsL htagsR⟩
  · have hs' := le_of_not_ge hs
    rw [min_eq_right hs', min_eq_left ht] at hL
    rw [max_eq_left hs', max_eq_right ht] at hR
    have hl : left.filter (leftOfCut m) = left :=
      List.filter_eq_self.mpr fun e he => decide_eq_true (htagsL e he)
    have hr : right.filter (leftOfCut m) = [] :=
      List.filter_eq_nil_iff.mpr fun e he hf =>
        (not_le_of_gt (htagsR e he)) (of_decide_eq_true hf)
    have hleft : (right ++ left).filter (leftOfCut m) = left := by
      rw [List.filter_append, hr, hl, List.nil_append]
    have hright : (right ++ left).filter (rightOfCut m) = right := by
      have h1 : right.filter (rightOfCut m) = right := List.filter_eq_self.mpr fun e he => by
        unfold rightOfCut leftOfCut
        rw [decide_eq_false (not_le_of_gt (htagsR e he))]
        rfl
      have h2 : left.filter (rightOfCut m) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he
        unfold rightOfCut leftOfCut
        rw [decide_eq_true (htagsL e he)]
        decide
      rw [List.filter_append, h1, h2, List.append_nil]
    exact ⟨right ++ left, by simpa only [List.length_append] using logged_walk_append hR hL,
      by rw [List.length_append, Nat.add_comm], hleft, hright⟩
  · have hs' := le_of_not_ge hs
    have ht' := le_of_not_ge ht
    rw [max_eq_left hs', max_eq_left ht'] at hVisitR
    rw [min_eq_right hs', min_eq_right ht'] at hL
    have h := split_insert_separated (rightOfCut m) hVisitR hL
      (fun e he => by unfold rightOfCut leftOfCut; rw [decide_eq_false (not_le_of_gt
        (htagsR e he))]; rfl)
      (fun e he => by unfold rightOfCut leftOfCut; rw [decide_eq_true (htagsL e he)]; decide)
    obtain ⟨word, hw, hlen, hright, hleft⟩ := h
    refine ⟨word, hw, hlen.trans (Nat.add_comm _ _), ?_, hright⟩
    simpa only [rightOfCut, Bool.not_not] using hleft

end TokenSlidingDistances
