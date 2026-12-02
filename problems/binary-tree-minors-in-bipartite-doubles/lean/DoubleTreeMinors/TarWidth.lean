import DoubleTreeMinors.Transfers
import DoubleTreeMinors.Exclusion

/-! # TAR routes for every pair at the pathwidth threshold -/

open Finset SimpleGraph

namespace DoubleTreeMinors

variable {V : Type*} {G : SimpleGraph V}

namespace WidthIntervals

variable [Fintype V] {k : ℕ} {I : Type*} [LinearOrder I]

omit [Fintype V] in
private theorem restore_sdiff [DecidableEq V] {B S : Finset V} (h : S ⊆ B) :
    (B \ S) ∪ S = B := by
  ext x
  simp only [mem_union, mem_sdiff]
  exact ⟨fun h' => h'.elim And.left (fun hx => h hx), fun hx => by
    by_cases hs : x ∈ S
    · exact Or.inr hs
    · exact Or.inl ⟨hx, hs⟩⟩

open scoped Classical in
/-- Every equal-size independent pair has a route using at most the interval width. -/
theorem restricted_tar_width (D : WidthIntervals G k I) (positive : 0 < k)
    {A B : Finset V} (indepA : G.IsIndepSet (A : Set V)) (indepB : G.IsIndepSet (B : Set V))
    (equal : A.card = B.card) : RestrictedTarReach G (A.card - k) (A ∪ B) A B := by
  classical
  have go (n : ℕ) : ∀ {A B : Finset V},
      A.card = B.card → B.card = n → G.IsIndepSet (A : Set V) → G.IsIndepSet (B : Set V) →
      RestrictedTarReach G (A.card - k) (A ∪ B) A B := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A B same size hA hB
      by_cases diff : (B \ A).Nonempty
      · obtain ⟨block⟩ := exists_transfer_block D positive hA hB same diff
        let C := A \ block.release
        let D' := B \ block.take
        have releA : block.release ⊆ A := block.release_sub.trans sdiff_subset
        have takeB : block.take ⊆ B := block.take_sub.trans sdiff_subset
        have cardC : C.card = A.card - block.take.card := by
          rw [card_sdiff_of_subset releA, ← block.equal]
        have cardD : D'.card = B.card - block.take.card := card_sdiff_of_subset takeB
        have small : D'.card < n := by
          have hpos := card_pos.mpr block.nonempty
          have hbound := card_le_card takeB
          omega
        have route := ih D'.card small (cardC.trans (congrArg (· - block.take.card) same) |>.trans
          cardD.symm) rfl (RestrictedTarReach.indep_subset hA sdiff_subset)
          (RestrictedTarReach.indep_subset hB sdiff_subset)
        have noOverlap : Disjoint (C ∪ D') block.take := by
          refine Finset.disjoint_left.mpr (fun v hv hb => ?_)
          rcases mem_union.mp hv with hc | hd
          · exact (mem_sdiff.mp (block.take_sub hb)).2 (mem_sdiff.mp hc).1
          · exact (mem_sdiff.mp hd).2 hb
        have noConflict (v : V) (hv : v ∈ C ∪ D') (u : V) (hu : u ∈ block.take) :
            ¬ G.Adj v u := by
          intro edge
          rcases mem_union.mp hv with hc | hd
          · have nei := (mem_withinNeighbors G A block.take v).mpr
              ⟨(mem_sdiff.mp hc).1, u, hu, edge.symm⟩
            exact (mem_sdiff.mp hc).2 (block.all_neighbors nei)
          · exact RestrictedTarReach.noEdge hB (mem_sdiff.mp hd).1 (takeB hu) edge
        have backB : D' ∪ block.take = B := restore_sdiff takeB
        have together : (C ∪ D') ∪ block.take ⊆ A ∪ B := by
          rw [union_assoc, backB]
          exact union_subset_union sdiff_subset Subset.rfl
        have floor : A.card - k ≤ C.card - k + block.take.card := by
          have hb := card_le_card releA
          rw [← block.equal] at hb
          omega
        have extended := (route.fixedUnion (RestrictedTarReach.indep_subset hB takeB)
          noOverlap noConflict).widen together floor
        rw [backB] at extended
        exact block.route.trans extended
      · have sub : B ⊆ A := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp diff)
        have eq := eq_of_subset_of_card_le sub same.le
        subst B
        exact RestrictedTarReach.refl ⟨hA, Nat.sub_le _ _, subset_union_left⟩
  exact go B.card equal rfl indepA indepB

end WidthIntervals

/-- The pathwidth bounds every equal-size independent TAR buffer, with one slot at width zero. -/
theorem tar_of_width [Finite V] {w : ℕ} (width : HasPathwidthAtMost G w)
    {A B : Finset V} (indepA : G.IsIndepSet (A : Set V)) (indepB : G.IsIndepSet (B : Set V))
    (equal : A.card = B.card) : TarReach G (A.card - max w 1) A B := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have fit : HasPathwidthAtMost G (max w 1) := by
    obtain ⟨l, D, h⟩ := width
    exact ⟨l, D, fun i => (h i).trans (Nat.add_le_add_right (le_max_left _ _) _)⟩
  obtain ⟨_, ⟨intervals⟩⟩ := WidthIntervals.exists_widthIntervals fit
  exact (intervals.restricted_tar_width (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
    indepA indepB equal).toTarReach

/-- The full hereditary excluded-tree TAR upper bound at two times the tree order minus three. -/
theorem excluded_tree_induced_tar {W E : Type*} [Finite V] [Fintype W] [Fintype E] [DecidableEq W]
    {T : SimpleGraph W} {source target : E → W}
    (tree : T.IsTree) (edge : ∀ e, T.Adj (source e) (target e))
    (children : ∀ x, (univ.filter fun e => source e = x).card ≤ 2)
    (parents : ∀ x, (univ.filter fun e => target e = x).card ≤ 1)
    (size : 2 ≤ Fintype.card W)
    (free : ¬ Nonempty (DoubleModel G source target (fun l => l = 4 ∨ l = 6)))
    {S : Set (Copy V)} {A B : Finset S}
    (hA : ((double G).induce S).IsIndepSet (A : Set S))
    (hB : ((double G).induce S).IsIndepSet (B : Set S))
    (equal : A.card = B.card) :
    TarReach ((double G).induce S) (A.card - (2 * Fintype.card W - 3)) A B := by
  have hwidth := excluded_tree_induced_width tree edge children parents size free S
  have route := tar_of_width hwidth hA hB equal
  have hK : 1 ≤ 2 * Fintype.card W - 3 := by omega
  rwa [max_eq_left hK] at route

end DoubleTreeMinors
