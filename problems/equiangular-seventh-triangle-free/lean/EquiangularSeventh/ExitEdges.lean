import EquiangularSeventh.ClassK

/-!
# The class branch with exit edges

Variants of `KClass.stage_m1`, `stage_0`, `stage_1`, `stage_2`, `k_branch` in which `G.Connected`
is replaced by `ExitHyp G`: every set `T` with `4(|T| + 2) ≤ n` that contains a vertex of positive
degree has an edge leaving it. Vertices of degree `0` pass the tests directly.
-/

namespace EquiangularSeventh.KClass

open Finset Matrix Module

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Exit edges from small sets that meet a non-isolated vertex. -/
def ExitHyp : Prop :=
  ∀ T : Finset V, (∃ s ∈ T, 0 < G.degree s) → 4 * (T.card + 2) ≤ Fintype.card V →
    ∃ s ∈ T, ∃ w, w ∉ T ∧ G.Adj s w

theorem stage_m1' (hx : ExitHyp G) (hn : 1129 ≤ Fintype.card V) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : KHyp G) (r : V) : G.degree r ≤ 8 := by
  have hT := card_B1 G r
  have hr := hΔ r
  by_cases h0 : G.degree r = 0
  · omega
  obtain ⟨s, hs, w, hw, hsw⟩ := hx (B1 G r) ⟨r, Finset.mem_insert_self _ _, by omega⟩ (by omega)
  have h1 := card_NS_crude G 9 hΔ (insert w (B1 G r))
  have h2 := Finset.card_insert_le w (B1 G r)
  refine BallTests.star_test_plus G r w s (fun h => hw ((mem_B1 G).2 h)) ((mem_B1 G).1 hs) hsw ?_
  intro y hy
  refine hK (insert w (B1 G r)) (by omega) y fun x hx => ?_
  rcases hy x hx with h | h
  · exact Finset.mem_insert_of_mem ((mem_B1 G).2 h)
  · rw [h]
    exact Finset.mem_insert_self _ _

theorem stage_0' (hx : ExitHyp G) (hn : 1129 ≤ Fintype.card V) (hΔ : ∀ v, G.degree v ≤ 8)
    (hK : KHyp G) (u v : V) (huv : G.Adj u v) : 10 ≤ (10 - G.degree u) * (10 - G.degree v) := by
  have hTu := card_B1 G u
  have hTv := card_B1 G v
  have hu8 := hΔ u
  have hv8 := hΔ v
  have hT := Finset.card_union_le (B1 G u) (B1 G v)
  obtain ⟨s, hs, w, hw, hsw⟩ := hx (B1 G u ∪ B1 G v)
    ⟨u, Finset.mem_union_left _ (Finset.mem_insert_self _ _),
      (G.degree_pos_iff_exists_adj u).2 ⟨v, huv⟩⟩ (by omega)
  have h1 := card_NS_crude G 8 hΔ (insert w (B1 G u ∪ B1 G v))
  have h2 := Finset.card_insert_le w (B1 G u ∪ B1 G v)
  have hreal := BallTests.dstar_test_plus G u v w s huv
    (fun h => hw (by
      rcases h with h | h
      · exact Finset.mem_union_left _ ((mem_B1 G).2 h)
      · exact Finset.mem_union_right _ ((mem_B1 G).2 h)))
    (by
      rcases Finset.mem_union.1 hs with h | h
      · exact Or.inl ((mem_B1 G).1 h)
      · exact Or.inr ((mem_B1 G).1 h))
    hsw (by omega) (by
      intro y hy
      refine hK (insert w (B1 G u ∪ B1 G v)) (by omega) y fun x hx => ?_
      rcases hy x hx with (h | h) | h
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ((mem_B1 G).2 h))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ ((mem_B1 G).2 h))
      · rw [h]
        exact Finset.mem_insert_self _ _)
  have e : (((10 - G.degree u) * (10 - G.degree v) : ℕ) : ℝ) =
      (10 - (G.degree u : ℝ)) * (10 - G.degree v) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
  have h3 : (9 : ℝ) < (((10 - G.degree u) * (10 - G.degree v) : ℕ) : ℝ) := by
    rw [e]
    exact hreal
  have h4 : 9 < (10 - G.degree u) * (10 - G.degree v) := by exact_mod_cast h3
  omega

theorem stage_1' (hx : ExitHyp G) (hn : 1129 ≤ Fintype.card V) (hΔ : ∀ v, G.degree v ≤ 8)
    (hpair : ∀ a b, G.Adj a b → 10 ≤ (10 - G.degree a) * (10 - G.degree b))
    (hK : KHyp G) (v : V) :
    ∑ u ∈ G.neighborFinset v, (1 : ℝ) / (10 - G.degree u) < 1 := by
  have hT1 := card_B1 G v
  have hv8 := hΔ v
  have hT2 := card_NS_crude G 8 hΔ (B1 G v)
  have hB2 : (B2 G v).card ≤ 81 := by
    unfold B2
    nlinarith
  by_cases h0 : G.degree v = 0
  · have he : G.neighborFinset v = ∅ := by
      rw [← Finset.card_eq_zero, SimpleGraph.card_neighborFinset_eq_degree, h0]
    rw [he, Finset.sum_empty]
    norm_num
  obtain ⟨s, hs, w, hw, hsw⟩ := hx (B2 G v)
    ⟨v, (mem_B2 G).2 (Or.inl rfl), by omega⟩ (by omega)
  have h1 := NS_insert G w (B2 G v)
  have h3 := B3_le_265 G hΔ hpair v
  have hw8 := hΔ w
  have h4 : (NS G (insert w (B2 G v))).card ≤ 274 := by
    unfold B3 at h3
    omega
  refine BallTests.vertex_test_plus G v w s (fun h => hw ((mem_B2 G).2 h)) ((mem_B2 G).1 hs) hsw
    (fun u _ => by have := hΔ u; omega) ?_
  intro y hy
  refine hK (insert w (B2 G v)) (by omega) y fun x hx => ?_
  rcases hy x hx with h | h
  · exact Finset.mem_insert_of_mem ((mem_B2 G).2 h)
  · rw [h]
    exact Finset.mem_insert_self _ _

theorem stage_2' (hx : ExitHyp G) (hn : 1129 ≤ Fintype.card V) (hΔ : ∀ v, G.degree v ≤ 8)
    (hV : ∀ v, ∑ u ∈ G.neighborFinset v, (1 : ℝ) / (10 - G.degree u) < 1)
    (hK : KHyp G) (u v : V) (huv : G.Adj u v) :
    1 < 9 * (1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x)) *
      (1 - ∑ x ∈ (G.neighborFinset v).erase u, (1 : ℝ) / (10 - G.degree x)) := by
  have hu3 := B3_le_121 G hΔ hV u
  have hv3 := B3_le_121 G hΔ hV v
  have hsub2 : ∀ x, (B2 G x).card ≤ (B3 G x).card := fun x =>
    Finset.card_le_card (fun y hy => (mem_NS G).2 (Or.inl hy))
  have hu2 := hsub2 u
  have hv2 := hsub2 v
  have hT := Finset.card_union_le (B2 G u) (B2 G v)
  obtain ⟨s, hs, w, hw, hsw⟩ := hx (B2 G u ∪ B2 G v)
    ⟨u, Finset.mem_union_left _ ((mem_B2 G).2 (Or.inl rfl)),
      (G.degree_pos_iff_exists_adj u).2 ⟨v, huv⟩⟩ (by omega)
  have h1 := NS_insert G w (B2 G u ∪ B2 G v)
  have h2 := NS_union G (B2 G u) (B2 G v)
  have hw8 := hΔ w
  have h4 : (NS G (insert w (B2 G u ∪ B2 G v))).card ≤ 251 := by
    unfold B3 at hu3 hv3
    omega
  refine BallTests.edge_test_plus G u v w s huv
    (fun h => hw (by
      rcases h with h | h
      · exact Finset.mem_union_left _ ((mem_B2 G).2 h)
      · exact Finset.mem_union_right _ ((mem_B2 G).2 h)))
    (by
      rcases Finset.mem_union.1 hs with h | h
      · exact Or.inl ((mem_B2 G).1 h)
      · exact Or.inr ((mem_B2 G).1 h))
    hsw (fun x => (hΔ x).trans (by norm_num)) ?_
  intro y hy
  refine hK (insert w (B2 G u ∪ B2 G v)) (by omega) y fun x hx => ?_
  rcases hy x hx with (h | h) | h
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ((mem_B2 G).2 h))
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ ((mem_B2 G).2 h))
  · rw [h]
    exact Finset.mem_insert_self _ _

theorem k_branch' (hx : ExitHyp G) (hn : 1129 ≤ Fintype.card V) (hΔ9 : ∀ v, G.degree v ≤ 9)
    (htf : TriFree G) (hK : KHyp G) :
    (finrank ℝ (CubicBound.eig3 (G.adjMatrix ℝ)) : ℝ) ≤ Fintype.card V / 4 - 2 := by
  have hΔ := stage_m1' G hx hn hΔ9 hK
  have hpair := stage_0' G hx hn hΔ hK
  have hV := stage_1' G hx hn hΔ hpair hK
  have hE := stage_2' G hx hn hΔ hV hK
  have hm := m_le_deg G htf (fun v y hy => hK (B2 G v) (by
      have := B3_le_265 G hΔ hpair v
      unfold B3 at this
      omega) y fun u hu => (mem_B2 G).2 (hy u hu))
  have hVq : ∀ v, ∑ u ∈ G.neighborFinset v, (1 : ℚ) / (10 - G.degree u) < 1 := by
    intro v
    have h' : ((∑ u ∈ G.neighborFinset v, (1 : ℚ) / (10 - G.degree u) : ℚ) : ℝ) < 1 := by
      push_cast
      exact hV v
    exact_mod_cast h'
  have hEq : ∀ u v, G.Adj u v →
      1 < 9 * (1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℚ) / (10 - G.degree x)) *
        (1 - ∑ x ∈ (G.neighborFinset v).erase u, (1 : ℚ) / (10 - G.degree x)) := by
    intro u v huv
    have h' : (1 : ℝ) < ((9 * (1 - ∑ x ∈ (G.neighborFinset u).erase v,
        (1 : ℚ) / (10 - G.degree x)) *
        (1 - ∑ x ∈ (G.neighborFinset v).erase u, (1 : ℚ) / (10 - G.degree x)) : ℚ) : ℝ) := by
      push_cast
      exact hE u v huv
    exact_mod_cast h'
  have hsum := peel_univ G hΔ9 hVq hEq
  have hsumR : ∑ v, (G.degree v : ℝ) ≤ 223/50 * Fintype.card V := by
    have h := (Rat.cast_le (K := ℝ)).2 hsum
    push_cast at h
    exact h
  have hnR : (1129 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  rw [← Finset.sum_div] at hm
  linarith

end EquiangularSeventh.KClass
