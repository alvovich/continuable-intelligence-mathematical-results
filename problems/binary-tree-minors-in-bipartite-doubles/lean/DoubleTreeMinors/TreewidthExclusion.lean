import DoubleTreeMinors.TreeNormalization
import DoubleTreeMinors.SpinePathBags
import DoubleTreeMinors.ForkBase
import DoubleTreeMinors.MarkedSpine
import DoubleTreeMinors.TarWidth

/-! # Binary-tree exclusion at bounded treewidth -/

open Finset SimpleGraph

namespace DoubleTreeMinors

universe u

/-- In a connected graph, treewidth bounds pathwidth up to a recursive binary-tree witness. -/
theorem pathwidth_or_fork (h w : ℕ) :
    ∀ {V : Type u} [Finite V] [DecidableEq V] {G : SimpleGraph V}, G.Connected →
      HasTreewidthAtMost G w →
      let _ : Fintype V := Fintype.ofFinite V
      HasPathwidthAtMost G ((w + 1) * h + 1) ∨ ForkWitness G (h + 1) univ := by
  classical
  induction h with
  | zero =>
    intro V finite dec G connected _
    let : Fintype V := Fintype.ofFinite V
    simpa using width_one_or_fork connected
  | succ h ih =>
    intro V finite dec G connected width
    let : Fintype V := Fintype.ofFinite V
    obtain ⟨n, T, D, cap, sides⟩ := TreeBags.exists_connected_side_decomp connected width
    let : DecidableEq (Fin n) := Classical.decEq _
    rcases D.spine_or_larger_witness (h := h + 1) (connected_univ connected) sides with
      ⟨a, b, p, simple, low⟩ | fork
    · apply Or.inl
      have refineLow (q : Fin n) (hq : q ∈ p.support.toFinset)
          (z : Fin n) (hz : z ∈ TreeBags.offshoots (T := T) p.support.toFinset q) :
          HasPathwidthAtMost (G.induce (D.privateHost z q : Set V)) ((w + 1) * h + 1) := by
        apply pathwidth_of_components
        let R := D.privateHost z q
        let H := G.induce (R : Set V)
        intro c
        let C := componentRegion c
        have cw := treewidth_induce (treewidth_induce width (R : Set V)) (C : Set (↑R : Type u))
        rcases ih (componentRegion_connected c) cw with narrow | witness
        · exact narrow
        · let embed := (Embedding.induce (G := G) (R : Set V)).comp
            (Embedding.induce (G := H) (C : Set (↑R : Type u)))
          let F := (@univ (↑(C : Set (↑R : Type u))) (Fintype.ofFinite _)).map embed.toEmbedding
          have sub : F ⊆ R := by
            intro x hx
            obtain ⟨v, _, rfl⟩ := mem_map.mp hx
            exact v.val.property
          exact (low q hq z hz ⟨F, sub, witness.map embed⟩).elim
      have narrow := D.pathwidth_from_spine p simple cap refineLow
      simpa [Nat.mul_succ, Nat.add_right_comm] using narrow
    · exact Or.inr fork

section Exclusion

variable {V : Type u} [Finite V] {G : SimpleGraph V} {h w : ℕ}

/-- Exact bounded-treewidth base estimate in the absence of the published double model. -/
theorem excluded_binary_bounded_treewidth_width (positive : 1 ≤ h)
    (width : HasTreewidthAtMost G w)
    (free : ¬ Nonempty (DoubleModel G (Binary.source h) (Binary.target h)
      (fun l => l = 4 ∨ l = 6))) :
    HasPathwidthAtMost G ((w + 1) * (h - 1) + 1) := by
  classical
  have hEq : h - 1 + 1 = h := by omega
  apply pathwidth_of_components
  intro c
  let C := componentRegion c
  have connected := componentRegion_connected c
  have cw := treewidth_induce width (C : Set V)
  rcases pathwidth_or_fork (h - 1) w connected cw with bounded | fork
  · exact bounded
  · rw [hEq] at fork
    have inHost := fork.map (Embedding.induce (G := G) (C : Set V))
    obtain ⟨topological⟩ := inHost.binary_subdivision
    exact (free ⟨topological.toDoubleExact (Binary.children h)⟩).elim

/-- The original side-to-side budget from Corollary 6. -/
theorem excluded_binary_bounded_treewidth_buffer [Fintype V] [Nonempty V] (positive : 1 ≤ h)
    (width : HasTreewidthAtMost G w)
    (free : ¬ Nonempty (DoubleModel G (Binary.source h) (Binary.target h)
      (fun l => l = 4 ∨ l = 6))) :
    open scoped Classical in
    TarReach (double G) (Fintype.card V - ((w + 1) * (h - 1) + 2)) (side false) (side true) := by
  classical
  apply (side_tar_iff_pathwidth G _).mpr
  have bound := (pathwidth_le_iff G _).mpr
    (excluded_binary_bounded_treewidth_width positive width free)
  omega

/-- The original quantitative all-pairs buffer on every induced subgraph of the double. -/
theorem excluded_binary_bounded_treewidth_induced_tar (positive : 1 ≤ h)
    (width : HasTreewidthAtMost G w)
    (free : ¬ Nonempty (DoubleModel G (Binary.source h) (Binary.target h)
      (fun l => l = 4 ∨ l = 6)))
    {S : Set (Copy V)} {A B : Finset S}
    (hA : ((double G).induce S).IsIndepSet (A : Set S))
    (hB : ((double G).induce S).IsIndepSet (B : Set S))
    (equal : A.card = B.card) :
    TarReach ((double G).induce S) (A.card - (2 * (w + 1) * (h - 1) + 3)) A B := by
  have hwidth := induced_double_width_bound
    (excluded_binary_bounded_treewidth_width positive width free) S
  have route := tar_of_width hwidth hA hB equal
  have hK : 1 ≤ 2 * ((w + 1) * (h - 1) + 1) + 1 := by omega
  rw [max_eq_left hK] at route
  convert route using 2; ring

end Exclusion

end DoubleTreeMinors
