import TokenSlidingDistances.Shortest.FirstHits
import TokenSlidingDistances.Shortest.Gluing
namespace TokenSlidingDistances

/-- A finite ordered state with weakly increasing shifted ranks and the split. -/
structure ShiftedState (n k : ℕ) where
  split : ℕ
  split_le : split ≤ k
  values : Fin k → ℕ
  ordered : Monotone values
  bounded : ∀ j, values j + j.val < n

def realizeShifted {n k : ℕ} (x : ShiftedState n k) : Finset (Vertex n) :=
  orderedState x.split (shiftedRanks x.values x.bounded)

/-- A properly positioned crossing in the half-graph with its elementary cost. -/
def ShiftedCrossing {n k : ℕ} (event : Bool × Fin k) (cost : ℕ)
    (x y : ShiftedState n k) : Prop :=
  cost = 1 ∧ LevelStep event.1 event.2 x.values y.values ∧
    if event.1 then x.split = event.2.val ∧ y.split = event.2.val + 1
    else y.split = event.2.val ∧ x.split = event.2.val + 1

theorem realize_crossing {n k : ℕ} {event : Bool × Fin k} {cost : ℕ}
    {x y : ShiftedState n k} (h : ShiftedCrossing event cost x y) :
    Slide (halfGraph n) cost (realizeShifted x) (realizeShifted y) := by
  obtain ⟨dir, j⟩ := event
  obtain ⟨hc, hs, hsplit⟩ := h
  subst cost
  cases dir
  · obtain ⟨hy, hx⟩ := hsplit
    simp only [realizeShifted, hx, hy]
    exact (shifted_ordered_up j.isLt y.ordered x.ordered y.bounded x.bounded
      (fun i hi => hs.unchanged i (fun h => hi (congrArg Fin.val h))) hs.direction).reverse
  · obtain ⟨hx, hy⟩ := hsplit
    simp only [realizeShifted, hx, hy]
    exact shifted_ordered_up j.isLt x.ordered y.ordered x.bounded y.bounded
      (fun i hi => (hs.unchanged i (fun h => hi (congrArg Fin.val h))).symm) hs.direction

/-- Every tagged crossing sequence reconstructs a path in the elementary graph of the same cost. -/
theorem realize_logged_halfgraph_walk {n k cost : ℕ}
    {x y : ShiftedState n k} {left right : List (Bool × Fin k)}
    (h : Walk (LoggedEdge ShiftedCrossing) cost (x, left) (y, right)) :
    Walk (Slide (halfGraph n)) cost (realizeShifted x) (realizeShifted y) :=
  h.map (fun a => realizeShifted a.1) (fun he => by
    obtain ⟨_, hs, _⟩ := he
    exact realize_crossing hs)

theorem logged_crossing_level_trace_aux {n k cost : ℕ}
    {x y : ShiftedState n k × List (Bool × Fin k)}
    (h : Walk (LoggedEdge ShiftedCrossing) cost x y) :
    ∃ events, y.2 = x.2 ++ events ∧ LevelTrace events x.1.values y.1.values := by
  induction h with
  | nil => exact ⟨[], (List.append_nil _).symm, LevelTrace.nil _⟩
  | cons he _ ih =>
    obtain ⟨ev, hcross, hlog⟩ := he
    obtain ⟨events, hacc, htrace⟩ := ih
    exact ⟨ev :: events, by rw [hacc, hlog, List.append_assoc]; rfl,
      LevelTrace.cons hcross.2.1 htrace⟩

/-- Preserve every ordered event and every active coordinate in the level trace. -/
theorem logged_crossing_level_trace {n k cost : ℕ}
    {x y : ShiftedState n k} {trace : List (Bool × Fin k)}
    (h : Walk (LoggedEdge ShiftedCrossing) cost (x, []) (y, trace)) :
    LevelTrace trace x.values y.values := by
  obtain ⟨events, he, htrace⟩ := logged_crossing_level_trace_aux h
  have he' : trace = events := by simpa only [List.nil_append] using he
  rw [he']
  exact htrace

end TokenSlidingDistances
