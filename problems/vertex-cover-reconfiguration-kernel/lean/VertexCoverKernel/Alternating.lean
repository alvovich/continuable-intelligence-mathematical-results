import VertexCoverKernel.Crown
import Mathlib.Logic.Relation

/-!
# Certificate from alternating reachability

Forward arcs are all outside-to-boundary edges. A matched forward arc
followed by another step can only return to its source. The note uses
this observation to justify the no-augmenting-path premise for a
maximum matching.
-/

namespace VertexCoverKernel

open Finset

variable {V : Type*} [DecidableEq V]

/-- A one-to-one relation of adjacent vertices across two sets. -/
structure BipartiteMatching (G : SimpleGraph V) (U D : Finset V) where
  matched : V → V → Prop
  edges {u d : V} : matched u d → u ∈ U ∧ d ∈ D ∧ G.Adj u d
  uniqueRight {u d e : V} : matched u d → matched u e → d = e
  uniqueLeft {u v d : V} : matched u d → matched v d → u = v

variable {G : SimpleGraph V} {U D : Finset V}

omit [DecidableEq V] in
/-- Every edge points from outside to boundary, and matching edges also
point back. -/
def BipartiteMatching.hop (m : BipartiteMatching G U D) (a b : V) : Prop :=
  (a ∈ U ∧ b ∈ D ∧ G.Adj a b) ∨ m.matched b a

omit [DecidableEq V] in
/-- Vertices reached from an unmatched outside vertex. -/
def BipartiteMatching.reached (m : BipartiteMatching G U D) (v : V) : Prop :=
  ∃ u ∈ U, (∀ d, ¬ m.matched u d) ∧ Relation.ReflTransGen m.hop u v

omit [DecidableEq V] in
theorem BipartiteMatching.reached_next (m : BipartiteMatching G U D)
    {x y : V} (hx : m.reached x) (hxy : m.hop x y) : m.reached y := by
  obtain ⟨u, hu, hfree, hp⟩ := hx
  exact ⟨u, hu, hfree, hp.tail hxy⟩

omit [DecidableEq V] in
theorem BipartiteMatching.reached_right_has_predecessor (m : BipartiteMatching G U D)
    (hUD : Disjoint U D) {d : V} (hd : d ∈ D) (hr : m.reached d) :
    ∃ u ∈ U, m.reached u ∧ G.Adj u d := by
  obtain ⟨r, hrU, hfree, hp⟩ := hr
  cases hp with
  | refl => exact False.elim ((disjoint_left.mp hUD) hrU hd)
  | tail h hlast =>
    rcases hlast with hforward | hback
    · exact ⟨_, hforward.1, ⟨r, hrU, hfree, h⟩, hforward.2.2⟩
    · exact False.elim ((disjoint_left.mp hUD) (m.edges hback).1 hd)

omit [DecidableEq V] in
/-- The reached outside set, computable by directed reachability. -/
noncomputable def BipartiteMatching.body (m : BipartiteMatching G U D) : Finset V := by
  classical
  exact U.filter m.reached

omit [DecidableEq V] in
theorem BipartiteMatching.mem_body (m : BipartiteMatching G U D) {v : V} :
    v ∈ m.body ↔ v ∈ U ∧ m.reached v := by
  classical
  exact mem_filter

omit [DecidableEq V] in
theorem BipartiteMatching.reached_head (m : BipartiteMatching G U D)
    (hUD : Disjoint U D) {d : V} :
    d ∈ neighbors G D m.body ↔ d ∈ D ∧ m.reached d := by
  constructor
  · rintro hd
    obtain ⟨hdD, u, hu, hadj⟩ := mem_neighbors.mp hd
    obtain ⟨huU, hur⟩ := m.mem_body.mp hu
    exact ⟨hdD, m.reached_next hur (Or.inl ⟨huU, hdD, hadj⟩)⟩
  · rintro ⟨hd, hr⟩
    obtain ⟨u, huU, hur, hadj⟩ := m.reached_right_has_predecessor hUD hd hr
    exact mem_neighbors.mpr ⟨hd, u, m.mem_body.mpr ⟨huU, hur⟩, hadj⟩

/-- A matching with no reached free boundary vertex yields the two
saturations required by the reduction. -/
theorem BipartiteMatching.crown_certificate (m : BipartiteMatching G U D)
    (hUD : Disjoint U D)
    (hNoAugment : ∀ d ∈ D, m.reached d → ∃ u, m.matched u d) :
    let W := m.body
    let H := neighbors G D W
    W ⊆ U ∧ Nonempty (Saturates G H W) ∧ Nonempty (Saturates G (U \ W) (D \ H)) := by
  classical
  let W := m.body
  let H := neighbors G D W
  have hW : W ⊆ U := fun _ h => (m.mem_body.mp h).1
  have hHead (d : H) : ∃ u, m.matched u d.val := by
    obtain ⟨hd, hr⟩ := (m.reached_head hUD).mp d.property
    exact hNoAugment d.val hd hr
  choose left hLeft using hHead
  have hOutside (u : (U \ W : Finset V)) : ∃ d, m.matched u.val d := by
    by_contra h
    push Not at h
    obtain ⟨hu, hn⟩ := mem_sdiff.mp u.property
    exact hn (m.mem_body.mpr ⟨hu, u.val, hu, h, .refl⟩)
  choose right hRight using hOutside
  refine ⟨hW, ⟨⟨left, ?_, ?_, ?_⟩⟩, ⟨⟨right, ?_, ?_, ?_⟩⟩⟩
  · intro a b hab
    apply Subtype.ext
    exact m.uniqueRight (hLeft a) (hab ▸ hLeft b)
  · intro d
    obtain ⟨_, hr⟩ := (m.reached_head hUD).mp d.property
    exact m.mem_body.mpr ⟨(m.edges (hLeft d)).1, m.reached_next hr (Or.inr (hLeft d))⟩
  · intro d
    exact (m.edges (hLeft d)).2.2.symm
  · intro a b hab
    apply Subtype.ext
    exact m.uniqueLeft (hRight a) (hab ▸ hRight b)
  · intro u
    refine mem_sdiff.mpr ⟨(m.edges (hRight u)).2.1, ?_⟩
    intro hH
    obtain ⟨_, hr⟩ := (m.reached_head hUD).mp hH
    exact (mem_sdiff.mp u.property).2 (m.mem_body.mpr
      ⟨(m.edges (hRight u)).1, m.reached_next hr (Or.inr (hRight u))⟩)
  · intro u
    exact (m.edges (hRight u)).2.2

theorem endpoint_crown_of_matching {V₀ S T : Finset V}
    (hS : CoverOn G V₀ S) (hT : CoverOn G V₀ T)
    (m : BipartiteMatching G (V₀ \ (S ∪ T)) (S ∩ T))
    (hNoAugment : ∀ d ∈ S ∩ T, m.reached d → ∃ u, m.matched u d) :
    Nonempty (EndpointCrown G V₀ S T m.body (neighbors G (S ∩ T) m.body)) := by
  have hUD : Disjoint (V₀ \ (S ∪ T)) (S ∩ T) := by
    rw [disjoint_left]
    intro v hvU hvD
    exact (mem_sdiff.mp hvU).2 (mem_union_left T (mem_inter.mp hvD).1)
  obtain ⟨hW, ⟨mH⟩, ⟨mU⟩⟩ := m.crown_certificate hUD hNoAugment
  refine ⟨⟨hW, neighbors_subset G _ _, ?_, mH, mU⟩⟩
  intro w v hw hv hadj
  exact mem_neighbors.mpr ⟨outside_neighbor_common hS hT (hW hw) hv hadj, w, hw, hadj⟩

end VertexCoverKernel
