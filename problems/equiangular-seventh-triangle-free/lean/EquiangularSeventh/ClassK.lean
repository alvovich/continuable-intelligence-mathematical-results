import EquiangularSeventh.StageTests
import EquiangularSeventh.Balls

/-!
# Assembly: the class `K(n)` and the bound `m ≤ n/4 - 2`
-/

namespace EquiangularSeventh.KClass

open Finset Matrix Module

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The class condition `K(n)`: the Rayleigh bound `3` on every `S` with `|N[S]| ≤ n/4 - 2`. -/
def KHyp : Prop :=
  ∀ S : Finset V, 4 * ((NS G S).card + 2) ≤ Fintype.card V →
    ∀ y : V → ℝ, (∀ x, y x ≠ 0 → x ∈ S) → y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ 3 * (y ⬝ᵥ y)

/-- No triangles. -/
def TriFree : Prop := ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a

theorem card_B1 (v : V) : (B1 G v).card ≤ 1 + G.degree v := by
  unfold B1
  rw [add_comm, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_insert_le _ _

theorem stage_m1 (hc : G.Connected) (hn : 1129 ≤ Fintype.card V) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : KHyp G) (r : V) : G.degree r ≤ 8 := by
  have hT := card_B1 G r
  have hr := hΔ r
  obtain ⟨s, hs, w, hw, hsw⟩ := exit_edge G hc (B1 G r) ⟨r, Finset.mem_insert_self _ _⟩ (by omega)
  have h1 := card_NS_crude G 9 hΔ (insert w (B1 G r))
  have h2 := Finset.card_insert_le w (B1 G r)
  refine BallTests.star_test_plus G r w s (fun h => hw ((mem_B1 G).2 h)) ((mem_B1 G).1 hs) hsw ?_
  intro y hy
  refine hK (insert w (B1 G r)) (by omega) y fun x hx => ?_
  rcases hy x hx with h | h
  · exact Finset.mem_insert_of_mem ((mem_B1 G).2 h)
  · rw [h]
    exact Finset.mem_insert_self _ _

theorem stage_0 (hc : G.Connected) (hn : 1129 ≤ Fintype.card V) (hΔ : ∀ v, G.degree v ≤ 8)
    (hK : KHyp G) (u v : V) (huv : G.Adj u v) : 10 ≤ (10 - G.degree u) * (10 - G.degree v) := by
  have hTu := card_B1 G u
  have hTv := card_B1 G v
  have hu8 := hΔ u
  have hv8 := hΔ v
  have hT := Finset.card_union_le (B1 G u) (B1 G v)
  obtain ⟨s, hs, w, hw, hsw⟩ := exit_edge G hc (B1 G u ∪ B1 G v)
    ⟨u, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩ (by omega)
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

theorem stage_1 (hc : G.Connected) (hn : 1129 ≤ Fintype.card V) (hΔ : ∀ v, G.degree v ≤ 8)
    (hpair : ∀ a b, G.Adj a b → 10 ≤ (10 - G.degree a) * (10 - G.degree b))
    (hK : KHyp G) (v : V) :
    ∑ u ∈ G.neighborFinset v, (1 : ℝ) / (10 - G.degree u) < 1 := by
  have hT1 := card_B1 G v
  have hv8 := hΔ v
  have hT2 := card_NS_crude G 8 hΔ (B1 G v)
  have hB2 : (B2 G v).card ≤ 81 := by
    unfold B2
    nlinarith
  obtain ⟨s, hs, w, hw, hsw⟩ := exit_edge G hc (B2 G v)
    ⟨v, (mem_B2 G).2 (Or.inl rfl)⟩ (by omega)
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

theorem stage_2 (hc : G.Connected) (hn : 1129 ≤ Fintype.card V) (hΔ : ∀ v, G.degree v ≤ 8)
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
  obtain ⟨s, hs, w, hw, hsw⟩ := exit_edge G hc (B2 G u ∪ B2 G v)
    ⟨u, Finset.mem_union_left _ ((mem_B2 G).2 (Or.inl rfl))⟩ (by omega)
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

omit [DecidableEq V] in
theorem cube_diag (htf : TriFree G) (v : V) :
    (G.adjMatrix ℝ * G.adjMatrix ℝ * G.adjMatrix ℝ) v v = 0 := by
  classical
  simp only [Matrix.mul_apply, SimpleGraph.adjMatrix_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun u _ => ?_
  by_cases h1 : G.Adj v u <;> by_cases h2 : G.Adj u w <;> by_cases h3 : G.Adj w v <;>
    first
    | exact absurd h3 (htf v u w h1 h2)
    | simp [h1, h2, h3]

omit [DecidableEq V] in
/-- The cubic bound for a triangle-free graph: `m ≤ ∑_v d_v / 18`. -/
theorem m_le_deg (htf : TriFree G)
    (hball : ∀ v (y : V → ℝ), (∀ u, y u ≠ 0 → CubicBound.InBall2 G v u) →
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ 3 * (y ⬝ᵥ y)) :
    (finrank ℝ (CubicBound.eig3 (G.adjMatrix ℝ)) : ℝ) ≤ ∑ v, (G.degree v : ℝ) / 18 := by
  classical
  refine (CubicBound.graph_bound_ball G (c := 0) (by norm_num) hball).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [cube_diag G htf v]
  ring

/-- **The class branch.** `K(n)`, triangle-free, connected, `n ≥ 1129`, `Δ ≤ 9` give
`m ≤ n/4 - 2`. -/
theorem k_branch (hc : G.Connected) (hn : 1129 ≤ Fintype.card V) (hΔ9 : ∀ v, G.degree v ≤ 9)
    (htf : TriFree G) (hK : KHyp G) :
    (finrank ℝ (CubicBound.eig3 (G.adjMatrix ℝ)) : ℝ) ≤ Fintype.card V / 4 - 2 := by
  have hΔ := stage_m1 G hc hn hΔ9 hK
  have hpair := stage_0 G hc hn hΔ hK
  have hV := stage_1 G hc hn hΔ hpair hK
  have hE := stage_2 G hc hn hΔ hV hK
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

/-- **The complementary branch (M1).** If `K(n)` fails, `m ≤ |N[S]| ≤ n/4 - 2`. -/
theorem notk_branch (hQ : ∀ g : V → ℝ,
      g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) ≤ 3 * (g ⬝ᵥ g) + (∑ x, g x) ^ 2 / 2)
    (hK : ¬ KHyp G) :
    (finrank ℝ (CubicBound.eig3 (G.adjMatrix ℝ)) : ℝ) ≤ Fintype.card V / 4 - 2 := by
  unfold KHyp at hK
  push Not at hK
  obtain ⟨S, hS, y, hy, hyA⟩ := hK
  have h := finrank_le_NS G hQ S y hy hyA
  have h1 : (finrank ℝ (CubicBound.eig3 (G.adjMatrix ℝ)) : ℝ) ≤ (NS G S).card := by
    exact_mod_cast h
  have h2 : (4 * ((NS G S).card + 2) : ℝ) ≤ Fintype.card V := by exact_mod_cast hS
  linarith

omit [DecidableEq V] in
/-- **The triangle-free bound, graph form.** Under `Q = 3I + J/2 - A ⪰ 0`, a connected triangle-free
graph with `n ≥ 1129` and `Δ ≤ 9` has `dim ker (A - 3) ≤ n/4 - 2`. -/
theorem rung_triangle_free (hQ : ∀ g : V → ℝ,
      g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) ≤ 3 * (g ⬝ᵥ g) + (∑ x, g x) ^ 2 / 2)
    (hc : G.Connected) (hn : 1129 ≤ Fintype.card V) (hΔ9 : ∀ v, G.degree v ≤ 9)
    (htf : TriFree G) :
    (finrank ℝ (CubicBound.eig3 (G.adjMatrix ℝ)) : ℝ) ≤ Fintype.card V / 4 - 2 := by
  classical
  by_cases hK : KHyp G
  · exact k_branch G hc hn hΔ9 htf hK
  · exact notk_branch G hQ hK

end EquiangularSeventh.KClass
