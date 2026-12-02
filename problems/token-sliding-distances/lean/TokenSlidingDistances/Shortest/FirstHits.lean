import TokenSlidingDistances.Shortest.RunWord
open scoped List

namespace TokenSlidingDistances

/-- A labeled step changing just the active coordinate in its permitted direction. -/
structure LevelStep {k : ℕ} (dir : Bool) (i : Fin k) (x y : Fin k → ℕ) : Prop where
  ordered : Monotone y
  unchanged : ∀ j, j ≠ i → y j = x j
  direction : if dir then x i ≤ y i else y i ≤ x i

/-- Explicitly retain events and exact start and finish profiles of the coordinate walk. -/
inductive LevelTrace {k : ℕ} : List (Bool × Fin k) → (Fin k → ℕ) → (Fin k → ℕ) → Prop
  | nil (x) : LevelTrace [] x x
  | cons {dir : Bool} {i : Fin k} {x y z : Fin k → ℕ} {trace : List (Bool × Fin k)} :
      LevelStep dir i x y → LevelTrace trace y z → LevelTrace ((dir, i) :: trace) x z

/-- Read the indices of all upward events in a trace. -/
def upIndices {k : ℕ} (trace : List (Bool × Fin k)) : List (Fin k) :=
  trace.filterMap fun e => if e.1 then some e.2 else none

/-- In every realizing trace, the first hits of an upward level serve its originally
unfulfilled coordinates in descending order. No greedy or monotone-progress assumption. -/
theorem first_hits_word_sublist {k : ℕ} {trace : List (Bool × Fin k)}
    {x z : Fin k → ℕ} (htrace : LevelTrace trace x z) (need : Finset (Fin k)) (c : ℕ)
    (hx : ∀ j ∈ need, x j < c) (hz : ∀ j ∈ need, c ≤ z j) :
    descendingWord need <+ upIndices trace := by
  induction htrace generalizing need with
  | nil =>
    have he : need = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj =>
      (not_lt_of_ge (hz j hj)) (hx j hj)
    simp [he, descendingWord, upIndices]
  | @cons dir i x y z trace hstep htrace ih =>
    by_cases hhit : i ∈ need ∧ c ≤ y i
    · have hdir : dir = true := by
        by_contra hn
        have he : dir = false := Bool.eq_false_iff.mpr hn
        have hd := hstep.direction
        rw [he] at hd
        exact (not_lt_of_ge hhit.2) (hd.trans_lt (hx i hhit.1))
      have hmax : ∀ j ∈ need, j ≤ i := by
        intro j hj
        by_contra hn
        have hj' : i < j := lt_of_not_ge hn
        have hy := hhit.2.trans (hstep.ordered hj'.le)
        rw [hstep.unchanged j hj'.ne'] at hy
        exact (not_lt_of_ge hy) (hx j hj)
      have hleave (j : Fin k) (hj : j ∈ need.erase i) : y j < c := by
        rw [hstep.unchanged j (Finset.mem_erase.mp hj).1]
        exact hx j (Finset.mem_of_mem_erase hj)
      have hm := ih (need.erase i) hleave (fun j hj => hz j (Finset.mem_of_mem_erase hj))
      rw [descendingWord_cons_of_max hhit.1 hmax]
      simpa [upIndices, hdir] using hm.cons_cons i
    · have hleave (j : Fin k) (hj : j ∈ need) : y j < c := by
        by_cases he : j = i
        · subst j
          exact lt_of_not_ge (fun hy => hhit ⟨hj, hy⟩)
        · rw [hstep.unchanged j he]
          exact hx j hj
      have hm := ih need hleave hz
      cases dir
      · simpa [upIndices] using hm
      · simpa [upIndices] using hm.cons i

end TokenSlidingDistances
