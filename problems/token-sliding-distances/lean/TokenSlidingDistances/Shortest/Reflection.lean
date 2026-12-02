import TokenSlidingDistances.Shortest.FirstHits
import Mathlib.Data.Fin.Rev

open scoped List

namespace TokenSlidingDistances

/-- Index reversal and coordinate complementation exchange the two directional rules. -/
def reflectValues {k : ℕ} (top : ℕ) (x : Fin k → ℕ) (j : Fin k) : ℕ :=
  top - x j.rev

def reflectEvents {k : ℕ} (trace : List (Bool × Fin k)) : List (Bool × Fin k) :=
  trace.map fun e => (!e.1, e.2.rev)

theorem reflected_level_step {k top : ℕ}
    {dir : Bool} {i : Fin k} {x y : Fin k → ℕ} (h : LevelStep dir i x y) :
    LevelStep (!dir) i.rev (reflectValues top x) (reflectValues top y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j l hjl
    exact Nat.sub_le_sub_left (h.ordered (Fin.rev_le_rev.mpr hjl)) top
  · intro j hj
    have hn : j.rev ≠ i := by
      intro he
      exact hj (by simpa using congrArg Fin.rev he)
    change top - y j.rev = top - x j.rev
    rw [h.unchanged j.rev hn]
  · cases dir
    · change top - x i.rev.rev ≤ top - y i.rev.rev
      rw [Fin.rev_rev]
      exact Nat.sub_le_sub_left h.direction top
    · change top - y i.rev.rev ≤ top - x i.rev.rev
      rw [Fin.rev_rev]
      exact Nat.sub_le_sub_left h.direction top

theorem reflected_level_trace {k top : ℕ} {trace : List (Bool × Fin k)}
    {x y : Fin k → ℕ} (h : LevelTrace trace x y) :
    LevelTrace (reflectEvents trace) (reflectValues top x) (reflectValues top y) := by
  induction h with
  | nil => exact LevelTrace.nil _
  | cons hstep _ ih => exact LevelTrace.cons (reflected_level_step hstep) ih

/-- The mirror first-hit necessity, in the reflected order on the downward events. -/
theorem down_first_hits_word_sublist {k top c : ℕ} {trace : List (Bool × Fin k)}
    {x z : Fin k → ℕ} (htrace : LevelTrace trace x z) (need : Finset (Fin k))
    (hc : c ≤ top) (hx : ∀ j ∈ need, c ≤ x j)
    (hz : ∀ j ∈ need, z j < c) :
    descendingWord (need.image Fin.rev) <+ upIndices (reflectEvents trace) := by
  apply first_hits_word_sublist (reflected_level_trace (top := top) htrace) _ (top + 1 - c)
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hx' := hx i hi
    simp only [reflectValues, Fin.rev_rev]
    omega
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hz' := hz i hi
    simp only [reflectValues, Fin.rev_rev]
    omega

end TokenSlidingDistances
