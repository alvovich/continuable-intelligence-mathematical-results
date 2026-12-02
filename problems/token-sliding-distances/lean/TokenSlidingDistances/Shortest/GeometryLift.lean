import TokenSlidingDistances.Shortest.EndpointWord
namespace TokenSlidingDistances

/-- A crossing with the finite token label, forgetting the actual coordinates. -/
def GeometryEdge {k : ℕ} (tag : Bool × Fin k) (cost a b : ℕ) : Prop :=
  cost = 1 ∧ if tag.1 then a = tag.2.val ∧ b = tag.2.val + 1
    else b = tag.2.val ∧ a = tag.2.val + 1

theorem shiftedCrossing_geometry {n k cost : ℕ} {x y : ShiftedState n k}
    {tag : Bool × Fin k} (h : ShiftedCrossing tag cost x y) :
    GeometryEdge tag cost x.split y.split := ⟨h.1, h.2.2⟩

theorem logged_shifted_geometry {n k cost : ℕ} {x y : ShiftedState n k}
    {left right : List (Bool × Fin k)}
    (h : Walk (LoggedEdge ShiftedCrossing) cost (x, left) (y, right)) :
    Walk (LoggedEdge GeometryEdge) cost (x.split, left) (y.split, right) := by
  refine h.map (fun q => (q.1.split, q.2)) ?_
  intro w a b he
  obtain ⟨tag, hcross, hlog⟩ := he
  exact ⟨tag, shiftedCrossing_geometry hcross, hlog⟩

private theorem greedy_extend_geometry {n k cost : ℕ} {a b : ℕ × List (Bool × Fin k)}
    (h : Walk (LoggedEdge GeometryEdge) cost a b) (u v : Fin k → ℕ)
    (hu : ∀ j, u j + j.val < n) (hv : ∀ j, v j + j.val < n)
    (source : ShiftedState n k) (hs : source.split = a.1)
    (hbox : endpointBox u v source.values) :
    ∃ finish : ShiftedState n k, ∃ word : List (Bool × Fin k),
      finish.split = b.1 ∧ b.2 = a.2 ++ word ∧
      finish.values = word.foldl (mixedUpdate u v) source.values ∧
      Walk (LoggedEdge ShiftedCrossing) cost (source, a.2) (finish, b.2) := by
  induction h generalizing source with
  | nil =>
    exact ⟨source, [], hs, (List.append_nil _).symm, rfl, Walk.nil _⟩
  | @cons aCost bCost a b dest hstep hrest ih =>
    obtain ⟨ev, hg, hlog⟩ := hstep
    have hl := mixed_level_step source.ordered hbox ev
    have hb : b.1 ≤ k := by
      have hi := ev.2.isLt
      cases hd : ev.1
      · have hgeom := hg.2
        rw [hd] at hgeom
        exact hgeom.1.le.trans hi.le
      · have hgeom := hg.2
        rw [hd] at hgeom
        rw [hgeom.2]
        exact hi
    let middle : ShiftedState n k :=
      ⟨b.1, hb, mixedUpdate u v source.values ev, hl.1.ordered, fun j => by
        have hj := Nat.add_le_add_right (hl.2 j).2 j.val
        exact hj.trans_lt (by
          rw [← max_add_add_right]
          exact max_lt (hu j) (hv j))⟩
    have hc : ShiftedCrossing ev aCost source middle := by
      refine ⟨hg.1, hl.1, ?_⟩
      change (if ev.1 then source.split = ev.2.val ∧ b.1 = ev.2.val + 1
        else b.1 = ev.2.val ∧ source.split = ev.2.val + 1)
      rw [hs]
      exact hg.2
    obtain ⟨finish, word, ht, htags, hvals, htail⟩ := ih middle rfl hl.2
    refine ⟨finish, ev :: word, ht, ?_, hvals, Walk.cons ⟨ev, hc, hlog⟩ htail⟩
    rw [htags, hlog, List.append_assoc]
    rfl

theorem shiftedState_eq_of_split_values {n k : ℕ} {x y : ShiftedState n k}
    (hSplit : x.split = y.split) (hValues : x.values = y.values) : x = y := by
  cases x
  cases y
  simp_all

/-- A finite geometric trace is realizable exactly when it contains its threshold words.
The realizing path has the same logged events and the same number of elementary moves. -/
theorem geometric_trace_iff_logged_realization {n k cost : ℕ} {x y : ShiftedState n k}
    {trace : List (Bool × Fin k)}
    (h : Walk (LoggedEdge GeometryEdge) cost (x.split, []) (y.split, trace)) :
    Walk (LoggedEdge ShiftedCrossing) cost (x, []) (y, trace) ↔
      serviceRequirements n x.values y.values trace := by
  constructor
  · exact fun hw => level_trace_has_service_requirements (logged_crossing_level_trace hw)
  · intro hwords
    obtain ⟨finish, word, hsplit, htag, hval, hw⟩ :=
      greedy_extend_geometry h x.values y.values x.bounded y.bounded x rfl
        (initial_endpointBox _ _)
    have he : trace = word := by simpa only [List.nil_append] using htag
    subst word
    have hx : ∀ j, x.values j ≤ n := fun j => by have hb := x.bounded j; omega
    have hy : ∀ j, y.values j ≤ n := fun j => by have hb := y.bounded j; omega
    rw [mixed_update_reaches_profile x.ordered y.ordered hx hy trace hwords] at hval
    rwa [shiftedState_eq_of_split_values hsplit hval] at hw

end TokenSlidingDistances
