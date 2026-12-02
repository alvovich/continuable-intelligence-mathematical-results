import VertexCoverKernel.ResidualReach

/-! # Construct the crown directly from the saturated residual network -/

namespace VertexCoverKernel

open Finset ResidualFlow

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- The reachable left vertices of the actual finite residual network. -/
def residualBody (U : Finset V) (S P : Finset (Arc V)) : Finset V :=
  U.filter fun u => source ∈ reachLayer (residualEdge arcTail arcHead S P)
    (left u) (Fintype.card (Point V))

theorem mem_residualBody {U : Finset V} {S P : Finset (Arc V)} {u : V} :
    u ∈ residualBody U S P ↔ u ∈ U ∧ BoundaryReach S P (left u) := by
  simp only [residualBody, Finset.mem_filter, BoundaryReach, mem_last_reachLayer]

/-- The executable scan of the given finite boundary. -/
def boundaryNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (D W : Finset V) : Finset V :=
  D.filter fun d => ∃ u ∈ W, G.Adj u d

omit [Fintype V] [LinearOrder V] in
theorem boundaryNeighbors_eq (G : SimpleGraph V) [DecidableRel G.Adj] (D W : Finset V) :
    boundaryNeighbors G D W = neighbors G D W := by
  ext v
  exact mem_filter.trans mem_neighbors.symm

variable {G : SimpleGraph V} [DecidableRel G.Adj] {V₀ S T : Finset V}

theorem residual_crown_of_flow (hS : CoverOn G V₀ S) (hT : CoverOn G V₀ T)
    {P : Finset (Arc V)} {k : ℕ}
    (flow : UnitFlow arcTail arcHead
      (canonicalBoundary G (V₀ \ (S ∪ T)) (S ∩ T)) P source sink k)
    (noPath : ¬ BoundaryReach (canonicalBoundary G (V₀ \ (S ∪ T)) (S ∩ T)) P sink) :
    let U := V₀ \ (S ∪ T)
    let D := S ∩ T
    let W := residualBody U (canonicalBoundary G U D) P
    let H := boundaryNeighbors G D W
    Nonempty (EndpointCrown G V₀ S T W H) := by
  classical
  intro U D W H
  let m := flowMatching flow
  have hW : W ⊆ U := fun _ hx => (mem_residualBody.mp hx).1
  have hH : H ⊆ D := filter_subset _ _
  have reachH (d : H) : BoundaryReach (canonicalBoundary G U D) P (right d.val) := by
    have hn : d.val ∈ neighbors G D W := (boundaryNeighbors_eq G D W) ▸ d.property
    obtain ⟨hd, u, hu, hadj⟩ := mem_neighbors.mp hn
    exact boundary_neighbor_reached flow (hW hu) hd hadj (mem_residualBody.mp hu).2
  have leftMatch (d : H) : ∃ u, m.matched u d.val :=
    reached_saturated_right flow noPath (hH d.property) (reachH d)
  have rightMatch (u : (U \ W : Finset V)) : ∃ d, m.matched u.val d := by
    by_contra hn
    obtain ⟨hu, hv⟩ := mem_sdiff.mp u.property
    exact hv (mem_residualBody.mpr ⟨hu, reachable_free_left flow hu hn⟩)
  choose L hL using leftMatch
  choose R hR using rightMatch
  refine ⟨⟨hW, hH, ?_, ⟨L, ?_, ?_, ?_⟩, ⟨R, ?_, ?_, ?_⟩⟩⟩
  · intro w v hw hv ha
    change v ∈ boundaryNeighbors G D W
    rw [boundaryNeighbors_eq]
    exact mem_neighbors.mpr ⟨outside_neighbor_common hS hT (hW hw) hv ha, w, hw, ha⟩
  · intro d e heq
    apply Subtype.ext
    exact m.uniqueRight (hL d) (heq ▸ hL e)
  · intro d
    exact mem_residualBody.mpr ⟨(m.edges (hL d)).1,
      reachable_matching_right flow (hL d) (reachH d)⟩
  · intro d
    exact (m.edges (hL d)).2.2.symm
  · intro u v heq
    apply Subtype.ext
    exact m.uniqueLeft (hR u) (heq ▸ hR v)
  · intro u
    refine mem_sdiff.mpr ⟨(m.edges (hR u)).2.1, ?_⟩
    intro hh
    exact (mem_sdiff.mp u.property).2 (mem_residualBody.mpr
      ⟨(m.edges (hR u)).1, reachable_matching_right flow (hR u) (reachH ⟨R u, hh⟩)⟩)
  · intro u
    exact (m.edges (hR u)).2.2

/-- The two deleted sets computed from the given finite graph and its two covers. -/
def computedCrown (G : SimpleGraph V) [DecidableRel G.Adj] (V₀ S T : Finset V) :
    Finset V × Finset V :=
  let U := V₀ \ (S ∪ T)
  let D := S ∩ T
  let C := canonicalBoundary G U D
  let answer := maximumFlow arcTail arcHead C source sink
  let W := residualBody U C answer.selected
  (W, boundaryNeighbors G D W)

/-- Every returned crown satisfies the two saturation certificates on the original graph. -/
theorem computedCrown_correct (hS : CoverOn G V₀ S) (hT : CoverOn G V₀ T) :
    let WH := computedCrown G V₀ S T
    Nonempty (EndpointCrown G V₀ S T WH.1 WH.2) := by
  let C := canonicalBoundary G (V₀ \ (S ∪ T)) (S ∩ T)
  have h := maximumFlow_spec arcTail arcHead C (@source_ne_sink V)
  exact residual_crown_of_flow hS hT h.1 h.2.2

end VertexCoverKernel
