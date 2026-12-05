import EquiangularSeventh.Multiplicity
import EquiangularSeventh.TreeTests

/-!
# Balls, their sizes, and exit edges
-/

namespace EquiangularSeventh.KClass

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The closed neighbourhood `B₁(v)` of a vertex. -/
def B1 (v : V) : Finset V := insert v (G.neighborFinset v)
/-- The ball of radius two. -/
def B2 (v : V) : Finset V := NS G (B1 G v)
/-- The ball of radius three. -/
def B3 (v : V) : Finset V := NS G (B2 G v)

theorem mem_B1 {v x : V} : x ∈ B1 G v ↔ x = v ∨ G.Adj v x := by
  simp [B1, SimpleGraph.mem_neighborFinset]

theorem mem_B2 {v x : V} : x ∈ B2 G v ↔ BallTests.InBall2 G v x := by
  unfold B2 BallTests.InBall2
  rw [mem_NS, mem_B1]
  constructor
  · rintro (h | ⟨s, hs, hsx⟩)
    · rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases (mem_B1 G).1 hs with h | h
      · rw [h] at hsx
        exact Or.inr (Or.inl hsx)
      · exact Or.inr (Or.inr ⟨s, h, hsx⟩)
  · rintro (h | h | ⟨s, hs, hsx⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨s, (mem_B1 G).2 (Or.inr hs), hsx⟩

theorem card_NS_le (S : Finset V) : (NS G S).card ≤ S.card + ∑ s ∈ S, G.degree s := by
  unfold NS
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  refine (Finset.card_biUnion_le).trans (le_of_eq ?_)
  simp [SimpleGraph.card_neighborFinset_eq_degree]

theorem card_NS_crude (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (S : Finset V) :
    (NS G S).card ≤ S.card * (1 + D) := by
  have h1 := card_NS_le G S
  have h2 : ∑ s ∈ S, G.degree s ≤ S.card * D := by
    have := Finset.sum_le_card_nsmul S (fun s => G.degree s) D (fun s _ => hD s)
    simpa using this
  nlinarith

theorem NS_insert (w : V) (T : Finset V) :
    (NS G (insert w T)).card ≤ (NS G T).card + 1 + G.degree w := by
  have hsub : NS G (insert w T) ⊆ insert w (NS G T ∪ G.neighborFinset w) := by
    intro x hx
    rw [mem_NS] at hx
    simp only [Finset.mem_insert, Finset.mem_union, mem_NS, SimpleGraph.mem_neighborFinset]
    rcases hx with hx | ⟨s, hs, hsx⟩
    · rcases Finset.mem_insert.1 hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inl h))
    · rcases Finset.mem_insert.1 hs with h | h
      · rw [h] at hsx
        exact Or.inr (Or.inr hsx)
      · exact Or.inr (Or.inl (Or.inr ⟨s, h, hsx⟩))
  calc (NS G (insert w T)).card ≤ (insert w (NS G T ∪ G.neighborFinset w)).card :=
        Finset.card_le_card hsub
    _ ≤ (NS G T ∪ G.neighborFinset w).card + 1 := Finset.card_insert_le _ _
    _ ≤ (NS G T).card + (G.neighborFinset w).card + 1 :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = (NS G T).card + 1 + G.degree w := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        ring

theorem NS_union (A B : Finset V) : (NS G (A ∪ B)).card ≤ (NS G A).card + (NS G B).card := by
  have hsub : NS G (A ∪ B) ⊆ NS G A ∪ NS G B := by
    intro x hx
    rw [mem_NS] at hx
    rw [Finset.mem_union, mem_NS, mem_NS]
    rcases hx with hx | ⟨s, hs, hsx⟩
    · rcases Finset.mem_union.1 hx with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rcases Finset.mem_union.1 hs with h | h
      · exact Or.inl (Or.inr ⟨s, h, hsx⟩)
      · exact Or.inr (Or.inr ⟨s, h, hsx⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- The ball of radius three:
`|B₃(v)| ≤ 1 + d_v + ∑_{u ~ v} (d_u - 1) + ∑_{u ~ v} ∑_{x ~ u, x ≠ v} (d_x - 1)`. -/
theorem card_B3 (v : V) : (B3 G v).card ≤ 1 + G.degree v +
    ∑ u ∈ G.neighborFinset v, (G.degree u - 1) +
    ∑ u ∈ G.neighborFinset v, ∑ x ∈ (G.neighborFinset u).erase v, (G.degree x - 1) := by
  set C : Finset V := insert v (G.neighborFinset v ∪
    (G.neighborFinset v).biUnion (fun u => (G.neighborFinset u).erase v) ∪
    (G.neighborFinset v).biUnion (fun u =>
      ((G.neighborFinset u).erase v).biUnion (fun x => (G.neighborFinset x).erase u))) with hC
  have hsub : B3 G v ⊆ C := by
    intro y hy
    have key : ∀ y, BallTests.InBall2 G v y → y ∈ C := by
      intro y hy
      simp only [hC, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase,
        SimpleGraph.mem_neighborFinset]
      rcases hy with h | h | ⟨s, hs, hsy⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inl h))
      · by_cases hyv : y = v
        · exact Or.inl hyv
        · exact Or.inr (Or.inl (Or.inr ⟨s, hs, hyv, hsy⟩))
    unfold B3 at hy
    rw [mem_NS] at hy
    rcases hy with hy | ⟨x, hx, hxy⟩
    · exact key y ((mem_B2 G).1 hy)
    · rcases (mem_B2 G).1 hx with h | h | ⟨s, hs, hsx⟩
      · rw [h] at hxy
        exact key y (Or.inr (Or.inl hxy))
      · exact key y (Or.inr (Or.inr ⟨x, h, hxy⟩))
      · by_cases hxv : x = v
        · rw [hxv] at hxy
          exact key y (Or.inr (Or.inl hxy))
        · by_cases hys : y = s
          · rw [hys]
            exact key s (Or.inr (Or.inl hs))
          · simp only [hC, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
              Finset.mem_erase, SimpleGraph.mem_neighborFinset]
            exact Or.inr (Or.inr ⟨s, hs, x, ⟨hxv, hsx⟩, hys, hxy⟩)
  have hcard : C.card ≤ 1 + G.degree v + ∑ u ∈ G.neighborFinset v, (G.degree u - 1) +
      ∑ u ∈ G.neighborFinset v, ∑ x ∈ (G.neighborFinset u).erase v, (G.degree x - 1) := by
    have e1 : ∀ u ∈ G.neighborFinset v, ((G.neighborFinset u).erase v).card = G.degree u - 1 := by
      intro u hu
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).2
        ((G.mem_neighborFinset v u).1 hu).symm), SimpleGraph.card_neighborFinset_eq_degree]
    have e2 : ∀ u ∈ G.neighborFinset v, ∀ x ∈ (G.neighborFinset u).erase v,
        ((G.neighborFinset x).erase u).card = G.degree x - 1 := by
      intro u _ x hx
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x u).2
        ((G.mem_neighborFinset u x).1 (Finset.mem_of_mem_erase hx)).symm),
        SimpleGraph.card_neighborFinset_eq_degree]
    calc C.card ≤ (G.neighborFinset v ∪
          (G.neighborFinset v).biUnion (fun u => (G.neighborFinset u).erase v) ∪
          (G.neighborFinset v).biUnion (fun u =>
            ((G.neighborFinset u).erase v).biUnion
              (fun x => (G.neighborFinset x).erase u))).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (G.neighborFinset v).card +
          ((G.neighborFinset v).biUnion (fun u => (G.neighborFinset u).erase v)).card +
          ((G.neighborFinset v).biUnion (fun u =>
            ((G.neighborFinset u).erase v).biUnion
              (fun x => (G.neighborFinset x).erase u))).card + 1 := by
          have := Finset.card_union_le (G.neighborFinset v ∪
            (G.neighborFinset v).biUnion (fun u => (G.neighborFinset u).erase v))
            ((G.neighborFinset v).biUnion (fun u =>
              ((G.neighborFinset u).erase v).biUnion (fun x => (G.neighborFinset x).erase u)))
          have := Finset.card_union_le (G.neighborFinset v)
            ((G.neighborFinset v).biUnion (fun u => (G.neighborFinset u).erase v))
          omega
      _ ≤ G.degree v + ∑ u ∈ G.neighborFinset v, (G.degree u - 1) +
          ∑ u ∈ G.neighborFinset v, ∑ x ∈ (G.neighborFinset u).erase v, (G.degree x - 1) + 1 := by
          have h1 : ((G.neighborFinset v).biUnion (fun u => (G.neighborFinset u).erase v)).card ≤
              ∑ u ∈ G.neighborFinset v, (G.degree u - 1) :=
            Finset.card_biUnion_le.trans (le_of_eq (Finset.sum_congr rfl e1))
          have h2 : ((G.neighborFinset v).biUnion (fun u =>
              ((G.neighborFinset u).erase v).biUnion
                (fun x => (G.neighborFinset x).erase u))).card ≤
              ∑ u ∈ G.neighborFinset v, ∑ x ∈ (G.neighborFinset u).erase v, (G.degree x - 1) :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u hu =>
              Finset.card_biUnion_le.trans (le_of_eq (Finset.sum_congr rfl (e2 u hu))))
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          omega
      _ = _ := by ring
  exact (Finset.card_le_card hsub).trans hcard

/-- The largest degree next to a vertex of degree `b` under `(10 - b)(10 - c) ≥ 10`. -/
def Mx (b : ℕ) : ℕ := if b = 8 then 5 else if b = 7 then 6 else if b = 6 then 7 else 8

/-- The per-neighbour cap. -/
def Kx (a : ℕ) : ℕ := if a = 8 then 32 else if a = 7 then 35 else 36

theorem pairM : ∀ a < 9, ∀ b < 9, 10 ≤ (10 - a) * (10 - b) → b ≤ Mx a := by decide

theorem numK : ∀ a < 9, ∀ b < 9, b ≤ Mx a → (b - 1) + (b - 1) * (Mx b - 1) ≤ Kx a := by decide

theorem numTot : ∀ a < 9, 1 + a + a * Kx a ≤ 265 := by decide

/-- **Ball size after the double-star stage:** `|B₃(v)| ≤ 265`. -/
theorem B3_le_265 (hΔ : ∀ x, G.degree x ≤ 8)
    (hpair : ∀ a b, G.Adj a b → 10 ≤ (10 - G.degree a) * (10 - G.degree b)) (v : V) :
    (B3 G v).card ≤ 265 := by
  refine (card_B3 G v).trans ?_
  have hu : ∀ u ∈ G.neighborFinset v, (G.degree u - 1) +
      ∑ x ∈ (G.neighborFinset u).erase v, (G.degree x - 1) ≤ Kx (G.degree v) := by
    intro u hu
    have hvu := (G.mem_neighborFinset v u).1 hu
    have hbu : G.degree u ≤ Mx (G.degree v) :=
      pairM _ (by have := hΔ v; omega) _ (by have := hΔ u; omega) (hpair v u hvu)
    have hx : ∑ x ∈ (G.neighborFinset u).erase v, (G.degree x - 1) ≤
        (G.degree u - 1) * (Mx (G.degree u) - 1) := by
      have h1 : ∀ x ∈ (G.neighborFinset u).erase v, G.degree x - 1 ≤ Mx (G.degree u) - 1 := by
        intro x hx
        have hux := (G.mem_neighborFinset u x).1 (Finset.mem_of_mem_erase hx)
        have := pairM _ (by have := hΔ u; omega) _ (by have := hΔ x; omega) (hpair u x hux)
        omega
      have h2 := Finset.sum_le_card_nsmul _ _ _ h1
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).2 hvu.symm),
        SimpleGraph.card_neighborFinset_eq_degree, smul_eq_mul] at h2
      exact h2
    have := numK _ (by have := hΔ v; omega) _ (by have := hΔ u; omega) hbu
    omega
  have hs := Finset.sum_le_card_nsmul _ _ _ hu
  rw [SimpleGraph.card_neighborFinset_eq_degree, smul_eq_mul] at hs
  rw [Finset.sum_add_distrib] at hs
  have := numTot (G.degree v) (by have := hΔ v; omega)
  linarith

theorem term20 (d : ℕ) (hd : d ≤ 8) : ((d - 1 : ℕ) : ℝ) ≤ 20 * (1 / (10 - (d : ℝ))) := by
  interval_cases d <;> norm_num

theorem tot122 (d : ℕ) (hd : d ≤ 8) :
    1 + (d : ℝ) + 20 + d * (20 * (1 - 1 / (10 - (d : ℝ)))) < 122 := by
  interval_cases d <;> norm_num

/-- **Ball size after the strict vertex test:** `|B₃(v)| ≤ 121`. -/
theorem B3_le_121 (hΔ : ∀ x, G.degree x ≤ 8)
    (hV : ∀ v, ∑ u ∈ G.neighborFinset v, (1 : ℝ) / (10 - G.degree u) < 1) (v : V) :
    (B3 G v).card ≤ 121 := by
  have h0 := card_B3 G v
  have hpos : ∀ x, (0 : ℝ) ≤ 1 / (10 - G.degree x) := by
    intro x
    have : (G.degree x : ℝ) ≤ 8 := by exact_mod_cast hΔ x
    apply div_nonneg zero_le_one
    linarith
  have h1 : ((∑ u ∈ G.neighborFinset v, (G.degree u - 1) : ℕ) : ℝ) ≤
      20 * ∑ u ∈ G.neighborFinset v, (1 : ℝ) / (10 - G.degree u) := by
    push_cast [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => term20 _ (hΔ u)
  have h2 : ∀ u ∈ G.neighborFinset v,
      ((∑ x ∈ (G.neighborFinset u).erase v, (G.degree x - 1) : ℕ) : ℝ) ≤
        20 * (1 - 1 / (10 - (G.degree v : ℝ))) := by
    intro u hu
    have hvu := (G.mem_neighborFinset v u).1 hu
    have e := Finset.sum_erase_eq_sub (f := fun x => (1 : ℝ) / (10 - G.degree x))
      ((G.mem_neighborFinset u v).2 hvu.symm)
    have hb : ((∑ x ∈ (G.neighborFinset u).erase v, (G.degree x - 1) : ℕ) : ℝ) ≤
        20 * ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x) := by
      push_cast [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => term20 _ (hΔ x)
    have := hV u
    rw [e] at hb
    linarith
  have h3 : ((∑ u ∈ G.neighborFinset v, ∑ x ∈ (G.neighborFinset u).erase v,
      (G.degree x - 1) : ℕ) : ℝ) ≤ G.degree v * (20 * (1 - 1 / (10 - (G.degree v : ℝ)))) := by
    push_cast
    have := Finset.sum_le_card_nsmul (G.neighborFinset v) _ _ (fun u hu => by
      have := h2 u hu
      push_cast at this
      exact this)
    rw [SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul] at this
    exact this
  have h4 := hV v
  have h5 := tot122 (G.degree v) (hΔ v)
  have h6 : ((B3 G v).card : ℝ) < 122 := by
    have h0' : ((B3 G v).card : ℝ) ≤ 1 + G.degree v +
        ((∑ u ∈ G.neighborFinset v, (G.degree u - 1) : ℕ) : ℝ) +
        ((∑ u ∈ G.neighborFinset v, ∑ x ∈ (G.neighborFinset u).erase v,
          (G.degree x - 1) : ℕ) : ℝ) := by exact_mod_cast h0
    linarith
  have h7 : (B3 G v).card < 122 := by exact_mod_cast h6
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- **Exit edge.** A connected graph leaves every nonempty proper vertex set. -/
theorem exit_edge (hc : G.Connected) (T : Finset V) (hne : T.Nonempty)
    (hT : T.card < Fintype.card V) : ∃ s ∈ T, ∃ w, w ∉ T ∧ G.Adj s w := by
  classical
  obtain ⟨s₀, hs₀⟩ := hne
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card (t := (univ : Finset V))
    (by simpa using hT)
  obtain ⟨p⟩ := hc.preconnected s₀ t
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (↑T) (by simpa using hs₀) (by simpa using ht)
  exact ⟨d.fst, by simpa using hd1, d.snd, by simpa using hd2, d.adj⟩

end EquiangularSeventh.KClass
