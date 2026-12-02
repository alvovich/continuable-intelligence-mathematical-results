import TokenSlidingDistances.Shortest.LineExact
import TokenSlidingDistances.Shortest.RawLabels
import TokenSlidingDistances.Shortest.HalfGraphTraceEquiv
namespace TokenSlidingDistances

theorem naturalTag_finite_map_recovers {k : ℕ} (hk : 0 < k) (word : List (Bool × ℕ))
    (h : ∀ e ∈ word, 0 < e.2 ∧ e.2 ≤ k) :
    (word.map (finiteTag hk)).map naturalTag = word := by
  rw [List.map_map]
  calc
    _ = word.map id := List.map_congr_left (fun e he =>
      finiteTag_nat hk (h e he).1 (h e he).2)
    _ = _ := List.map_id _

/-- Join the sorted numeric interval representation to actual elementary slides at the optimum. -/
theorem halfGraph_optimal_of_numeric_demands {n k : ℕ} {x y : ShiftedState n k}
    (up down : Finset (ℕ × ℕ))
    (hu : ∀ d ∈ up, 0 < d.1 ∧ d.1 ≤ d.2 ∧ d.2 ≤ k)
    (hd : ∀ d ∈ down, 0 < d.1 ∧ d.1 ≤ d.2 ∧ d.2 ≤ k)
    (hOpp : OppositeDisjoint up down)
    (hWords : ∀ trace,
      serviceRequirements n x.values y.values trace ↔
        servesUpBlock up (trace.map naturalTag) ∧ servesDownBlock down (trace.map naturalTag)) :
    ∃ word : List (Bool × ℕ),
      Walk (LoggedEdge SplitEdge) word.length (x.split, []) (y.split, word) ∧
      servesUpBlock up word ∧ servesDownBlock down word ∧
      ExactDistance (Slide (halfGraph n)) (realizeShifted x) (realizeShifted y) word.length := by
  obtain ⟨word, hWalk, hBound, hUp, hDown, hMin⟩ :=
    interval_service_shortest x.split_le y.split_le up down hu hd hOpp
  refine ⟨word, hWalk, hUp, hDown, ?_, ?_⟩
  · by_cases hk : 0 < k
    · have hgeom := natural_to_geometry_walk hk hWalk hBound
      have hs := (hWords _).mpr (by
        rw [naturalTag_finite_map_recovers hk word hBound]
        exact ⟨hUp, hDown⟩)
      exact realize_logged_halfgraph_walk ((geometric_trace_iff_logged_realization hgeom).mpr hs)
    · have he : k = 0 := by omega
      subst k
      have hnil : word = [] := by
        cases word with
        | nil => rfl
        | cons e rest =>
          have hbad := hBound e List.mem_cons_self
          omega
      have hx : x.split = 0 := Nat.eq_zero_of_le_zero x.split_le
      have hy : y.split = 0 := Nat.eq_zero_of_le_zero y.split_le
      have hxy : x = y := shiftedState_eq_of_split_values (hx.trans hy.symm)
        (funext fun i => Fin.elim0 i)
      rw [hxy, hnil]
      exact Walk.nil _
  · intro m hw
    obtain ⟨trace, hGeom, hServ⟩ := (halfGraph_walk_iff_geometry_words).mp hw
    have hs := (hWords trace).mp hServ
    exact hMin (geometry_to_natural_walk hGeom) hs.1 hs.2

end TokenSlidingDistances
