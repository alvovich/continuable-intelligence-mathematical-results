import DoubleTreeMinors.RegionalGlue
import DoubleTreeMinors.ForkMaps

/-! # Exact assembly of finite componentwise width bounds -/

open Finset SimpleGraph

namespace DoubleTreeMinors

variable {V : Type*} {G : SimpleGraph V}

/-- Each connected component as a finite subset of actual vertices. -/
noncomputable def componentRegion [Finite V] (c : G.ConnectedComponent) : Finset V :=
  c.supp.toFinite.toFinset

@[simp] theorem mem_componentRegion [Finite V] (c : G.ConnectedComponent) (v : V) :
    v ∈ componentRegion c ↔ G.connectedComponentMk v = c := by
  simp [componentRegion]

/-- These regions induce connected graphs. -/
theorem componentRegion_connected [Finite V] (c : G.ConnectedComponent) :
    (G.induce (componentRegion c : Set V)).Connected := by
  have eq : (componentRegion c : Set V) = c.supp := by ext v; simp
  rw [eq]
  exact c.connected_toSimpleGraph

/-- Width at most a common bound on each component implies this bound on the original graph. -/
theorem pathwidth_of_components [Finite V] {w : ℕ}
    (narrow : ∀ c : G.ConnectedComponent,
      HasPathwidthAtMost (G.induce (componentRegion c : Set V)) w) :
    HasPathwidthAtMost G w := by
  classical
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let cells : List (Finset V) := (univ : Finset G.ConnectedComponent).toList.map componentRegion
  have disjointCells : cells.Pairwise fun A B =>
      Disjoint A B ∧ ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
    rw [List.pairwise_map]
    apply (univ : Finset G.ConnectedComponent).nodup_toList.imp
    intro a b ne
    refine ⟨Finset.disjoint_left.mpr fun v ha hb => ?_, fun u ha v hb e => ?_⟩
    · exact ne (((mem_componentRegion _ _).mp ha).symm.trans ((mem_componentRegion _ _).mp hb))
    · exact ne (((mem_componentRegion _ _).mp ha).symm.trans
        ((ConnectedComponent.connectedComponentMk_eq_of_adj e).trans
          ((mem_componentRegion _ _).mp hb)))
  have cellCap (U : Finset V) (hU : U ∈ cells) :
      HasPathwidthAtMost (G.induce (U : Set V)) w := by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hU
    exact narrow c
  obtain ⟨n, D, cap, _⟩ := glue_with_separator (∅ : Finset V) cells w disjointCells cellCap
  let E : PathBags (I := Fin (n + 1)) G := {
    bag := D.bag
    covers := fun v => D.covers v (mem_union_left _ ((mem_regionUnion _ _).mpr
      ⟨componentRegion (G.connectedComponentMk v),
        List.mem_map.mpr ⟨G.connectedComponentMk v, by simp, rfl⟩, by simp⟩))
    edge := fun {u v} e => by
      have cover (a : V) : a ∈ regionUnion cells ∪ (∅ : Finset V) :=
        mem_union_left _ ((mem_regionUnion _ _).mpr
          ⟨componentRegion (G.connectedComponentMk a),
            List.mem_map.mpr ⟨G.connectedComponentMk a, by simp, rfl⟩, by simp⟩)
      exact D.edge (cover u) (cover v) e
    interval := D.interval }
  exact ⟨n + 1, E, fun i => by simpa [E] using cap i⟩

end DoubleTreeMinors
