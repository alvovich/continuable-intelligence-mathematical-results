import TokenSlidingDistances.Shortest.OptimalCuts
namespace TokenSlidingDistances

/-- Shortest word across one required cut, with at most one requested direction. -/
def singletonWord (a : ℕ) (p t : Bool) (need : Option Bool) : List (Bool × ℕ) :=
  if p = t then [(!p, a + 1), (p, a + 1)]
  else if need = some p then [(t, a + 1), (p, a + 1), (t, a + 1)]
  else [(t, a + 1)]

private theorem singleton_step (a : ℕ) (p : Bool) :
    Walk (LoggedEdge SplitEdge) 1 (a + p.toNat, []) (a + (!p).toNat, [(!p, a + 1)]) := by
  have h : SplitEdge (!p, a + 1) 1 (a + p.toNat) (a + (!p).toNat) := by
    cases p <;> simp [SplitEdge]
  simpa only [Nat.add_zero] using Walk.cons ⟨(!p, a + 1), h, rfl⟩
    (Walk.nil (a + (!p).toNat, [(!p, a + 1)]))

theorem singleton_word_walk (a : ℕ) (p t : Bool) (need : Option Bool) :
    Walk (LoggedEdge SplitEdge) (singletonWord a p t need).length
      (a + p.toNat, []) (a + t.toNat, singletonWord a p t need) := by
  have hs := singleton_step a p
  have hback := singleton_step a (!p)
  rw [Bool.not_not] at hback
  by_cases hpt : p = t
  · subst t
    rw [singletonWord, if_pos rfl]
    exact logged_walk_append hs hback
  · have ht : t = !p := by cases t <;> cases p <;> simp_all
    subst t
    rw [singletonWord, if_neg hpt]
    by_cases hm : need = some p
    · rw [if_pos hm]
      exact logged_walk_append (logged_walk_append hs hback) hs
    · rw [if_neg hm]
      exact hs

theorem singleton_word_down_count (a : ℕ) (p t : Bool) (need : Option Bool) :
    (cutDirections (a + 1) (singletonWord a p t need)).length =
      (singletonWord a p t need).length := by
  by_cases he : p = t
  · rw [singletonWord, if_pos he]
    simp [cutDirections, List.filterMap_cons]
  · rw [singletonWord, if_neg he]
    split <;> simp [cutDirections]

/-- The one-edge word minimizes the retained crossing length on its cut. -/
theorem singleton_word_optimal {a : ℕ} {p t : Bool} {need : Option Bool}
    {word : List Bool} (hword : EdgeWord p word t) (hvisit : 0 < word.length)
    (hneed : ∀ d, need = some d → d ∈ word) :
    (singletonWord a p t need).length ≤ word.length := by
  have hb := edgeWord_balance hword
  have hl := edgeWord_length hword
  by_cases he : p = t
  · rw [singletonWord, if_pos he]
    have hh : List.count true word = List.count false word := by rw [he] at hb; omega
    change 2 ≤ word.length
    omega
  · rw [singletonWord, if_neg he]
    by_cases hc : need = some p
    · rw [if_pos hc]
      have hm := List.count_pos_iff.mpr (hneed p hc)
      change 3 ≤ word.length
      cases p <;> cases t
      · exact (he rfl).elim
      · change 0 < word.count false at hm
        change word.count true + 0 = word.count false + 1 at hb
        omega
      · change 0 < word.count true at hm
        change word.count true + 1 = word.count false + 0 at hb
        omega
      · exact (he rfl).elim
    · rw [if_neg hc]
      exact hvisit

end TokenSlidingDistances
