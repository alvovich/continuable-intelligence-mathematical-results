import VertexCoverKernel.ExtractMatching

/-! # Alternating reachability of the original cover boundary -/

namespace VertexCoverKernel

open Finset ResidualFlow

variable {V : Type*} [DecidableEq V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {U D : Finset V} {P : Finset (Arc V)}

abbrev BoundaryReach (S P : Finset (Arc V)) (v : Point V) : Prop :=
  ∃ n, Walk (fun x y => residualEdge arcTail arcHead S P x y = true) n source v

theorem boundaryReach_snoc {S : Finset (Arc V)} {x y : Point V}
    (hx : BoundaryReach S P x) (hy : residualEdge arcTail arcHead S P x y = true) :
    BoundaryReach S P y := by
  obtain ⟨n, r⟩ := hx
  exact ⟨n + 1, r.snoc hy⟩

omit [DecidableEq V] [LinearOrder V] in
private theorem walk_last_or_same {e : Point V → Point V → Prop} {p q : Point V} {n : ℕ}
    (w : Walk e n p q) : p = q ∨ ∃ k y, Walk e k p y ∧ e y q := by
  induction w with
  | nil => exact Or.inl rfl
  | @cons a _ x _ _ h _ ih =>
    rcases ih with eq | ⟨k, x, wk, hq⟩
    · exact Or.inr ⟨0, x, Walk.refl _, eq ▸ h.2⟩
    · exact Or.inr ⟨a + k, x, WeightedWalk.Walk.cons h wk, hq⟩

theorem residual_forward {S : Finset (Arc V)} {a : Arc V}
    (hS : a ∈ S) (hP : a ∉ P) :
    residualEdge arcTail arcHead S P (arcTail a) (arcHead a) = true := by
  exact (residualEdge_correct _ _).mpr
    ⟨a, hS, by simp only [residualPredicate, if_neg hP, and_self]⟩

theorem residual_backward {S : Finset (Arc V)} {a : Arc V}
    (hS : a ∈ S) (hP : a ∈ P) :
    residualEdge arcTail arcHead S P (arcHead a) (arcTail a) = true := by
  exact (residualEdge_correct _ _).mpr
    ⟨a, hS, by simp only [residualPredicate, if_pos hP, and_self]⟩

private theorem residual_into_left {x : Point V} {u : V}
    (h : residualEdge arcTail arcHead (canonicalBoundary G U D) P x (left u) = true) :
    (x = source ∧ enter u ∉ P) ∨ ∃ v, x = right v ∧ edge u v ∈ P := by
  obtain ⟨a, ha, hr⟩ := (residualEdge_correct _ _).mp h
  by_cases hm : a ∈ P
  · simp only [residualPredicate, if_pos hm] at hr
    have hhead : arcHead a = x := hr.1
    have htail : arcTail a = left u := hr.2
    rcases mem_boundary_iff.mp ha with ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩ | ⟨v, _, w, _, _, rfl⟩
    · exact False.elim ((source_ne_left u) (by simpa only [arcTail_enter] using htail))
    · exact False.elim ((left_ne_right _ _) (by simpa only [arcTail_exit] using htail.symm))
    · have he : v = u := left_eq_left.mp (by simpa only [arcTail_edge] using htail)
      exact Or.inr ⟨w, by simpa only [arcHead_edge] using hhead.symm, he ▸ hm⟩
  · simp only [residualPredicate, if_neg hm] at hr
    have htail : arcTail a = x := hr.1
    have hhead : arcHead a = left u := hr.2
    rcases mem_boundary_iff.mp ha with ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩ | ⟨v, _, w, _, _, rfl⟩
    · have he : v = u := left_eq_left.mp (by simpa only [arcHead_enter] using hhead)
      exact Or.inl ⟨by simpa only [arcTail_enter] using htail.symm, he ▸ hm⟩
    · exact False.elim ((sink_ne_left u) (by simpa only [arcHead_exit] using hhead))
    · exact False.elim ((left_ne_right _ _) (by simpa only [arcHead_edge] using hhead.symm))

variable {n : ℕ}
variable (flow : UnitFlow arcTail arcHead (canonicalBoundary G U D) P source sink n)

theorem reachable_free_left {u : V} (hu : u ∈ U)
    (free : ¬ ∃ v, (flowMatching flow).matched u v) :
    BoundaryReach (canonicalBoundary G U D) P (left u) := by
  have hf : enter u ∉ P := fun h => free ((flowMatching_enter_iff flow u).mp h)
  have step := residual_forward (P := P) ((enter_mem_boundary (G := G) (D := D)).mpr hu) hf
  exact boundaryReach_snoc ⟨0, Walk.refl _⟩
    (by simpa only [arcTail_enter, arcHead_enter] using step)

theorem reachable_matching_right {u v : V} (h : (flowMatching flow).matched u v)
    (hr : BoundaryReach (canonicalBoundary G U D) P (right v)) :
    BoundaryReach (canonicalBoundary G U D) P (left u) := by
  have step := residual_backward (flow.1 h) h
  exact boundaryReach_snoc hr (by simpa only [arcTail_edge, arcHead_edge] using step)

theorem reachable_matching_left {u v : V} (h : (flowMatching flow).matched u v)
    (hr : BoundaryReach (canonicalBoundary G U D) P (left u)) :
    BoundaryReach (canonicalBoundary G U D) P (right v) := by
  obtain ⟨k, w⟩ := hr
  rcases walk_last_or_same w with eq | ⟨k', z, path, hlast⟩
  · exact False.elim (source_ne_left u eq)
  · rcases residual_into_left hlast with ⟨_, he⟩ | ⟨w, hw, hm⟩
    · exact False.elim (he ((flowMatching_enter_iff flow u).mpr ⟨v, h⟩))
    · have eq : w = v := (flowMatching flow).uniqueRight hm h
      exact ⟨k', (hw.trans (congrArg right eq)) ▸ path⟩

include flow in
theorem boundary_neighbor_reached {u d : V} (hu : u ∈ U) (hd : d ∈ D) (hadj : G.Adj u d)
    (h : BoundaryReach (canonicalBoundary G U D) P (left u)) :
    BoundaryReach (canonicalBoundary G U D) P (right d) := by
  by_cases hm : edge u d ∈ P
  · exact reachable_matching_left flow hm h
  · have step := residual_forward (edge_mem_boundary.mpr ⟨hu, hd, hadj⟩) hm
    exact boundaryReach_snoc h (by simpa only [arcTail_edge, arcHead_edge] using step)

theorem reached_saturated_right
    (noPath : ¬ BoundaryReach (canonicalBoundary G U D) P sink) {d : V} (hd : d ∈ D)
    (h : BoundaryReach (canonicalBoundary G U D) P (right d)) :
    ∃ u, (flowMatching flow).matched u d := by
  apply (flowMatching_exit_iff flow d).mp
  by_contra hn
  have step := residual_forward ((exit_mem_boundary (G := G) (U := U)).mpr hd) hn
  exact noPath (boundaryReach_snoc h (by simpa only [arcTail_exit, arcHead_exit] using step))

end VertexCoverKernel
