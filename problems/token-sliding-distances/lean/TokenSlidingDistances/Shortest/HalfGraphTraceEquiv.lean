import TokenSlidingDistances.Shortest.GeometryLift
import TokenSlidingDistances.Shortest.ConverseLift
namespace TokenSlidingDistances

/-- Reduce exact elementary HalfGraph path costs to finite geometric traces with a
necessary and sufficient threshold certificate. -/
theorem halfGraph_walk_iff_geometry_words {n k cost : ℕ} {x y : ShiftedState n k} :
    Walk (Slide (halfGraph n)) cost (realizeShifted x) (realizeShifted y) ↔
      ∃ trace : List (Bool × Fin k),
        Walk (LoggedEdge GeometryEdge) cost (x.split, []) (y.split, trace) ∧
        serviceRequirements n x.values y.values trace := by
  rw [exact_cost_logged_halfgraph_walk_iff]
  constructor
  · rintro ⟨trace, h⟩
    have hg := logged_shifted_geometry h
    exact ⟨trace, hg, (geometric_trace_iff_logged_realization hg).1 h⟩
  · rintro ⟨trace, hg, hw⟩
    exact ⟨trace, (geometric_trace_iff_logged_realization hg).2 hw⟩

/-- The same exact-cost equivalence for every pair of size-k independent endpoints. -/
theorem halfGraph_endpoints_iff_geometry_words {n k : ℕ} {a b : Finset (Vertex n)}
    (ha : Independent (halfGraph n) a) (haCard : a.card = k)
    (hb : Independent (halfGraph n) b) (hbCard : b.card = k) :
    ∃ x y : ShiftedState n k, realizeShifted x = a ∧ realizeShifted y = b ∧
      ∀ cost, Walk (Slide (halfGraph n)) cost a b ↔
        ∃ trace : List (Bool × Fin k),
          Walk (LoggedEdge GeometryEdge) cost (x.split, []) (y.split, trace) ∧
          serviceRequirements n x.values y.values trace := by
  obtain ⟨x, hx⟩ := exists_realizeShifted ha haCard
  obtain ⟨y, hy⟩ := exists_realizeShifted hb hbCard
  refine ⟨x, y, hx, hy, fun cost => ?_⟩
  rw [← hx, ← hy]
  exact halfGraph_walk_iff_geometry_words

end TokenSlidingDistances
