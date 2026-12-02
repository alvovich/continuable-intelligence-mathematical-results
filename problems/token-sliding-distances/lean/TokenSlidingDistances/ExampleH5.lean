import TokenSlidingDistances.Shortest.CompleteHalfGraphShortest
import TokenSlidingDistances.BlockOptimum

/-! # The example in `H₅`

From coordinates `(1, 2, 4)` all on the right to `(2, 4, 5)` all on the left in `H₅`, the
nonsingleton demands are `[1, 2]` and `[2, 3]`, the exact distance is nine, attained by the
split walk `0, 1, 2, 3, 2, 1, 0, 1, 2, 3`, and replacing both demands by their union gives
eleven.
-/

namespace TokenSlidingDistances

/-- A split word that walks between the splits, stays on the edges `1, …, k`, and serves both
demand sets lifts to an elementary walk of the same length between the realized
configurations. -/
theorem serving_word_lifts {n k : ℕ} (hk : 0 < k) {x y : ShiftedState n k}
    (hy : ∀ i, y.values i ≤ n) {word : List (Bool × ℕ)}
    (hw : Walk (LoggedEdge SplitEdge) word.length (x.split, []) (y.split, word))
    (hb : ∀ e ∈ word, 0 < e.2 ∧ e.2 ≤ k)
    (hup : servesUpBlock (upDemandSet n x.values y.values) word)
    (hdown : servesDownBlock (downDemandSet n x.values y.values) word) :
    Walk (Slide (halfGraph n)) word.length (realizeShifted x) (realizeShifted y) := by
  have hgeom := natural_to_geometry_walk hk hw hb
  have hs := (numeric_demands_service_iff x.ordered y.ordered hy _).mpr (by
    rw [naturalTag_finite_map_recovers hk word hb]
    exact ⟨hup, hdown⟩)
  exact realize_logged_halfgraph_walk ((geometric_trace_iff_logged_realization hgeom).mpr hs)

/-- The initial configuration: shifted values `(0, 0, 1)`, all tokens on the right. -/
def exampleStart : ShiftedState 5 3 where
  split := 0
  split_le := by norm_num
  values := ![0, 0, 1]
  ordered := Fin.monotone_iff_le_succ.mpr (by decide)
  bounded := by decide

/-- The final configuration: shifted values `(1, 2, 2)`, all tokens on the left. -/
def exampleTarget : ShiftedState 5 3 where
  split := 3
  split_le := le_rfl
  values := ![1, 2, 2]
  ordered := Fin.monotone_iff_le_succ.mpr (by decide)
  bounded := by decide

/-- Adding back the one-based label index gives the coordinates `(1, 2, 4)` and `(2, 4, 5)`. -/
theorem example_coordinates :
    (fun i : Fin 3 => exampleStart.values i + i.val + 1) = ![1, 2, 4] ∧
      (fun i : Fin 3 => exampleTarget.values i + i.val + 1) = ![2, 4, 5] := by
  constructor <;> funext i <;> fin_cases i <;> rfl

/-- The two nonsingleton demands. -/
def exampleDemands : Finset (ℕ × ℕ) := {(1, 2), (2, 3)}

private theorem up_demands_decide :
    ∀ p ∈ Finset.range 4, ∀ q ∈ Finset.range 4, ∀ c ∈ Finset.range 6, (0 < p ∧ p ≤ q ∧ ∀ i : Fin 3,
      (p ≤ i.val + 1 ∧ i.val + 1 ≤ q ↔ (![0, 0, 1] : Fin 3 → ℕ) i < c ∧
        c ≤ (![1, 2, 2] : Fin 3 → ℕ) i)) → (p, q) = (1, 2) ∨ (p, q) = (2, 3) := by
  decide

theorem example_upDemands :
    upDemandSet 5 exampleStart.values exampleTarget.values = exampleDemands := by
  ext ⟨p, q⟩
  rw [upDemandSet_spec]
  constructor
  · rintro ⟨hp, hpq, hq, c, hc, hs⟩
    have h := up_demands_decide p (Finset.mem_range.mpr (by omega))
      q (Finset.mem_range.mpr (by omega)) c (Finset.mem_range.mpr (by omega)) ⟨hp, hpq, hs⟩
    simp only [exampleDemands, Finset.mem_insert, Finset.mem_singleton]
    exact h
  · intro h
    simp only [exampleDemands, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, 1, by norm_num, by decide⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, 2, by norm_num, by decide⟩

private theorem down_demands_decide :
    ∀ p ∈ Finset.range 4, ∀ q ∈ Finset.range 4, ∀ c ∈ Finset.range 6,
      ¬ (0 < p ∧ p ≤ q ∧ ∀ i : Fin 3,
      (p ≤ i.val + 1 ∧ i.val + 1 ≤ q ↔
        reflectValues 5 (![0, 0, 1] : Fin 3 → ℕ) i < c ∧
          c ≤ reflectValues 5 (![1, 2, 2] : Fin 3 → ℕ) i)) := by
  decide

/-- There are no decreasing coordinates, hence no down demands. -/
theorem example_downDemands :
    downDemandSet 5 exampleStart.values exampleTarget.values = ∅ := by
  rw [downDemandSet, Finset.image_eq_empty, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨p, q⟩ hd
  obtain ⟨hp, hpq, hq, c, hc, hs⟩ := upDemandSet_spec.mp hd
  exact down_demands_decide p (Finset.mem_range.mpr (by omega))
    q (Finset.mem_range.mpr (by omega)) c (Finset.mem_range.mpr (by omega)) ⟨hp, hpq, hs⟩

/-- The canonical block walk for the two demands is the split walk
`0, 1, 2, 3, 2, 1, 0, 1, 2, 3`. -/
theorem example_split_walk :
    upBlock 0 3 0 3 (marksBounce exampleDemands 0 3) =
      [(true, 1), (true, 2), (true, 3), (false, 3), (false, 2), (false, 1),
        (true, 1), (true, 2), (true, 3)] := by
  decide

private theorem example_cover :
    ∀ i, 0 < i → i ≤ 3 → ∃ d ∈ exampleDemands, d.1 < d.2 ∧ d.1 ≤ i ∧ i ≤ d.2 := by
  intro i h0 h3
  by_cases h : i ≤ 2
  · exact ⟨(1, 2), by simp [exampleDemands], by norm_num, by simp; omega, by simp; omega⟩
  · exact ⟨(2, 3), by simp [exampleDemands], by norm_num, by simp; omega, by simp; omega⟩

private theorem example_range :
    ∀ d ∈ exampleDemands, 0 < d.1 ∧ d.1 ≤ d.2 ∧ d.2 ≤ 3 := by
  simp [exampleDemands]

/-- On the split line the least cost serving the two demands is nine. -/
theorem example_line_optimum :
    IsLeast {c | ∃ other, Walk (LoggedEdge SplitEdge) c (0, []) (3, other) ∧
      servesUpBlock exampleDemands other} 9 := by
  have h := (upBlock_exact_local_optimum exampleDemands le_rfl (by norm_num) (by norm_num)
    le_rfl example_range example_cover).1
  rwa [example_split_walk] at h

/-- Replacing both demands by their union `[1, 3]` gives the least cost eleven. -/
theorem example_union_optimum :
    IsLeast {c | ∃ other, Walk (LoggedEdge SplitEdge) c (0, []) (3, other) ∧
      servesUpBlock {(1, 3)} other} 11 := by
  have hcover : ∀ i, 0 < i → i ≤ 3 → ∃ d ∈ ({(1, 3)} : Finset (ℕ × ℕ)),
      d.1 < d.2 ∧ d.1 ≤ i ∧ i ≤ d.2 := fun i h0 h3 =>
    ⟨(1, 3), Finset.mem_singleton_self _, by norm_num, by simp; omega, by simp; omega⟩
  have h := (upBlock_exact_local_optimum {(1, 3)} le_rfl (by norm_num) (by norm_num) le_rfl
    (by simp) hcover).1
  have hlen : (upBlock 0 3 0 3 (marksBounce {(1, 3)} 0 3)).length = 11 := by decide
  rwa [hlen] at h

/-- The exact elementary token-sliding distance of the example is nine. -/
theorem example_distance :
    ExactDistance (Slide (halfGraph 5)) (realizeShifted exampleStart)
      (realizeShifted exampleTarget) 9 := by
  have hy : ∀ i, exampleTarget.values i ≤ 5 := by decide
  have hw := upBlock_walk 0 3 0 3 (marksBounce exampleDemands 0 3) (by norm_num) (by norm_num)
    (by norm_num)
  have hb : ∀ e ∈ upBlock 0 3 0 3 (marksBounce exampleDemands 0 3), 0 < e.2 ∧ e.2 ≤ 3 :=
    fun e he => upBlock_edges_range le_rfl (by norm_num) (by norm_num) le_rfl he
  have hup : servesUpBlock (upDemandSet 5 exampleStart.values exampleTarget.values)
      (upBlock 0 3 0 3 (marksBounce exampleDemands 0 3)) := by
    rw [example_upDemands]
    exact upBlock_all_demands exampleDemands example_range example_cover
  have hdown : servesDownBlock (downDemandSet 5 exampleStart.values exampleTarget.values)
      (upBlock 0 3 0 3 (marksBounce exampleDemands 0 3)) := by
    rw [example_downDemands]
    intro d hd
    exact absurd hd (Finset.notMem_empty d)
  have hlift := serving_word_lifts (by norm_num) hy hw hb hup hdown
  rw [example_split_walk] at hlift
  refine ⟨hlift, fun m hm => ?_⟩
  obtain ⟨word, hword, hwup, _, hexact⟩ :=
    shifted_halfGraph_shortest_word exampleStart exampleTarget
  rw [example_upDemands] at hwup
  have hlow := example_line_optimum.2 ⟨word, hword, hwup⟩
  exact hlow.trans (hexact.2 m hm)

end TokenSlidingDistances
