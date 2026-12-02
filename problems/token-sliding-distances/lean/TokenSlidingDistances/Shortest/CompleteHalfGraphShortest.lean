import TokenSlidingDistances.Shortest.HalfGraphOptimal
import TokenSlidingDistances.Shortest.NumericDown
namespace TokenSlidingDistances

theorem shifted_halfGraph_shortest_word {n k : ℕ} (x y : ShiftedState n k) :
    ∃ word : List (Bool × ℕ),
      Walk (LoggedEdge SplitEdge) word.length (x.split, []) (y.split, word) ∧
      servesUpBlock (upDemandSet n x.values y.values) word ∧
      servesDownBlock (downDemandSet n x.values y.values) word ∧
      ExactDistance (Slide (halfGraph n)) (realizeShifted x) (realizeShifted y) word.length := by
  have hx : ∀ i, x.values i ≤ n := by
    intro i
    have hi := x.bounded i
    omega
  have hy : ∀ i, y.values i ≤ n := by
    intro i
    have hi := y.bounded i
    omega
  apply halfGraph_optimal_of_numeric_demands (upDemandSet n x.values y.values)
    (downDemandSet n x.values y.values)
  · intro d hd
    have h := upDemandSet_spec.mp hd
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro d hd
    exact downDemandSet_bounds hd
  · exact opposite_numeric_demands hx hy
  · exact numeric_demands_service_iff x.ordered y.ordered hy

/-- For every pair of independent half-graph configurations of equal size, the
finite interval-demand construction yields an exact shortest elementary route. -/
theorem halfGraph_exact_shortest_interval_word {n k : ℕ} {I J : Finset (Vertex n)}
    (hI : Independent (halfGraph n) I) (hJ : Independent (halfGraph n) J)
    (hIk : I.card = k) (hJk : J.card = k) :
    ∃ x y : ShiftedState n k, realizeShifted x = I ∧ realizeShifted y = J ∧
      ∃ word : List (Bool × ℕ),
        Walk (LoggedEdge SplitEdge) word.length (x.split, []) (y.split, word) ∧
        servesUpBlock (upDemandSet n x.values y.values) word ∧
        servesDownBlock (downDemandSet n x.values y.values) word ∧
        ExactDistance (Slide (halfGraph n)) I J word.length := by
  obtain ⟨x, hx⟩ := exists_realizeShifted hI hIk
  obtain ⟨y, hy⟩ := exists_realizeShifted hJ hJk
  exact ⟨x, y, hx, hy, by
    simpa only [hx, hy] using shifted_halfGraph_shortest_word x y⟩

end TokenSlidingDistances
