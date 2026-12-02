import ArborescenceDistances.WorkEnvelope
import ArborescenceDistances.ResidualCutCost

/-! # Explicit fixed-parameter timing envelope on the original graph

The work counters count visits and potential visits to the actual finite lists. They are
independent of wall-clock time or compiler-specific optimizations. In the explicit-list machine
model, each profile query, probe, and proposal also executes polynomial-size local scans.
-/

namespace ArborescenceDistances

open Finset

private theorem queryProbeBound_polynomial {Q : ℕ} (positive : 1 ≤ Q) :
    queryProbeBound Q ≤ 4 * Q ^ 4 := by
  have hh : 1 ≤ Q * (Q * Q) := Nat.mul_le_mul positive (Nat.mul_le_mul positive positive)
  calc
    _ ≤ (Q + Q) * (Q * (Q * Q) + Q * (Q * Q)) :=
      Nat.mul_le_mul (Nat.add_le_add_left positive Q) (Nat.add_le_add_left hh _)
    _ = _ := by ring

/-- A normalized envelope for the number of actual distance and recovery probes. -/
theorem main_loop_timing (vertices arcs Q : ℕ) (positive : 1 ≤ Q) :
    (1 + vertices * Q * arcs ^ 2) * (vertices * queryProbeBound Q) ≤
      8 * Q ^ 5 * (vertices + arcs + 1) ^ 4 := by
  let p := vertices + arcs + 1
  have hp : 1 ≤ p := by omega
  have hv : vertices ≤ p := by omega
  have ha : arcs ≤ p := by omega
  have hu : vertices * Q * arcs ^ 2 ≤ Q * p ^ 3 := by
    calc
      _ ≤ p * Q * p ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_right _ hv)
        (Nat.pow_le_pow_left ha _)
      _ = _ := by ring
  have hbig : 1 ≤ Q * p ^ 3 := Nat.mul_le_mul positive (by
    simpa only [one_pow] using Nat.pow_le_pow_left hp 3)
  have hx : 1 + vertices * Q * arcs ^ 2 ≤ 2 * Q * p ^ 3 := by
    calc
      _ ≤ Q * p ^ 3 + Q * p ^ 3 := Nat.add_le_add hbig hu
      _ = _ := by ring
  have hy := Nat.mul_le_mul hv (queryProbeBound_polynomial positive)
  calc
    _ ≤ (2 * Q * p ^ 3) * (p * (4 * Q ^ 4)) := Nat.mul_le_mul hx hy
    _ = _ := by ring

namespace Digraph
variable {V A : Type*} {b : ℕ} (D : Digraph V A b)
variable [LinearOrder V] [Fintype V] [LinearOrder A] [Fintype A]

/-- Actual computed BFS probes across shortest-route recovery obey a fixed-parameter bound. -/
theorem chargedBreadthProbes_fpt {k s : ℕ} {fixed : Option V} (hk : 0 < k)
    (small : ∀ c, Fintype.card {v // D.block v = c} ≤ s)
    (S T : InputState D.tail D.head k fixed) :
    D.chargedBreadthProbes k s fixed S.1 T.1 ≤
      8 * (k + 1) ^ (40 * s ^ 2) * (Fintype.card V + Fintype.card A + 1) ^ 4 := by
  let Q := componentProfileBound k s
  have hQ : 1 ≤ Q := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hs : 1 ≤ s := by
    obtain ⟨v, hv⟩ := D.nonemptyBlock 0
    have hcard : 0 < Fintype.card {v // D.block v = 0} :=
      Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
    exact hcard.trans_le (small 0)
  have hp : Q ^ 5 ≤ (k + 1) ^ (40 * s ^ 2) := by
    change ((k + 1) ^ (4 * s * (s + 1))) ^ 5 ≤ _
    rw [← Nat.pow_mul]
    apply Nat.pow_le_pow_right (Nat.le_add_left 1 k)
    have h := Nat.mul_le_mul_left (4 * s) (show s + 1 ≤ 2 * s by omega)
    calc
      (4 * s * (s + 1)) * 5 ≤ (4 * s * (2 * s)) * 5 := Nat.mul_le_mul_right _ h
      _ = _ := by ring
  calc
    _ ≤ (1 + Fintype.card V * Q * Fintype.card A ^ 2) *
        (Fintype.card V * queryProbeBound Q) := D.chargedBreadthProbes_budget hk small S T
    _ ≤ 8 * Q ^ 5 * (Fintype.card V + Fintype.card A + 1) ^ 4 :=
      main_loop_timing _ _ _ hQ
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hp)

omit [LinearOrder A] in
/-- For feasible original endpoints on multiple vertices, the number of trees is
bounded by the explicit number of identifiers. -/
theorem packing_parameter_le_arcs {k : ℕ} {fixed : Option V}
    (vertices : 1 < Fintype.card V) (S : InputState D.tail D.head k fixed) :
    k ≤ Fintype.card A := by
  have hh : 1 ≤ Fintype.card V - 1 := by omega
  calc
    k = k * 1 := (Nat.mul_one _).symm
    _ ≤ k * (Fintype.card V - 1) := Nat.mul_le_mul_left _ hh
    _ = S.1.card := (inputFeasible_card _ _ S.2).symm
    _ ≤ _ := card_le_univ _

end Digraph

variable {V A : Type*} [LinearOrder V] [Fintype V] [Nonempty V] [LinearOrder A] [Fintype A]

/-- The measured route bound on original incidences, using size of actual SCCs. -/
theorem input_shortest_trace_fpt (tail head : A → V) {k s : ℕ} {fixed : Option V}
    (hk : 0 < k)
    (small : ∀ v : V,
      Nat.card {u : V // FullReaches tail head u v ∧ FullReaches tail head v u} ≤ s)
    (S T : InputState tail head k fixed) :
    (computeOrderedDigraph tail head).chargedBreadthProbes k s fixed S.1 T.1 ≤
      8 * (k + 1) ^ (40 * s ^ 2) * (Fintype.card V + Fintype.card A + 1) ^ 4 := by
  let D := computeOrderedDigraph tail head
  apply D.chargedBreadthProbes_fpt hk ?_ S T
  intro c
  obtain ⟨v, hv⟩ := D.nonemptyBlock c
  have e : {u // D.block u = c} ≃
      {u : V // FullReaches tail head u v ∧ FullReaches tail head v u} :=
    Equiv.subtypeEquivRight fun u => hv ▸ sccIndex_correct tail head u v
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e]
  exact small v

/-- The input algorithm returns the certified shortest sequence when one exists
and reports unreachability precisely, with the same finite search envelope. -/
theorem input_shortest_trace_spec (tail head : A → V) {k s : ℕ} {fixed : Option V}
    (hk : 0 < k)
    (small : ∀ v : V,
      Nat.card {u : V // FullReaches tail head u v ∧ FullReaches tail head v u} ≤ s)
    (S T : InputState tail head k fixed) :
    ((∃ xs n, inputShortestTrace tail head k fixed S.1 T.1 = some xs ∧
        SearchTrace arcExchangeBool S.1 T.1 n xs ∧
        (∀ X ∈ xs, InputFeasible tail head k fixed X) ∧
        Shortest (fun u v : InputState tail head k fixed => Exchange u.1 v.1) n S T) ∨
      (inputShortestTrace tail head k fixed S.1 T.1 = none ∧
        ¬ ∃ n, Walk (fun u v : InputState tail head k fixed => Exchange u.1 v.1) n S T)) ∧
      (computeOrderedDigraph tail head).chargedBreadthProbes k s fixed S.1 T.1 ≤
        8 * (k + 1) ^ (40 * s ^ 2) * (Fintype.card V + Fintype.card A + 1) ^ 4 := by
  refine ⟨?_, input_shortest_trace_fpt tail head hk small S T⟩
  classical
  by_cases h : ∃ n, Walk (fun u v : InputState tail head k fixed => Exchange u.1 v.1) n S T
  · have sh : Shortest (fun u v : InputState tail head k fixed => Exchange u.1 v.1)
        (Nat.find h) S T := ⟨Nat.find_spec h, fun _ hw => Nat.find_min' h hw⟩
    obtain ⟨xs, hx, route, feasible⟩ := inputShortestTrace_complete tail head hk S T sh
    exact Or.inl ⟨xs, _, hx, route, feasible, sh⟩
  · exact Or.inr ⟨(inputShortestTrace_none_iff tail head hk S T).mpr h, h⟩

end ArborescenceDistances
