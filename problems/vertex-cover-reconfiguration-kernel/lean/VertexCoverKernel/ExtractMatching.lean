import VertexCoverKernel.MatchingNetwork

/-! # Matching edges extracted from the actual selected unit flow -/

namespace VertexCoverKernel

open Finset ResidualFlow

variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {U D : Finset V}

private abbrev In (P : Finset (Arc V)) (v : Point V) := enteringArcs arcTail arcHead P {v}
private abbrev Out (P : Finset (Arc V)) (v : Point V) := enteringArcs arcHead arcTail P {v}

theorem incoming_left_iff {P : Finset (Arc V)} (hp : P ⊆ canonicalBoundary G U D)
    {u : V} {a : Arc V} : a ∈ In P (left u) ↔ a = enter u ∧ a ∈ P := by
  simp only [In, mem_enteringArcs, mem_singleton]
  constructor
  · rintro ⟨hm, hh, _⟩
    rcases mem_boundary_iff.mp (hp hm) with ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩ | ⟨v, _, w, _, _, rfl⟩
    · exact ⟨congrArg enter (left_eq_left.mp (by simpa only [arcHead_enter] using hh)), hm⟩
    · exact False.elim ((sink_ne_left _) (by simpa only [arcHead_exit] using hh))
    · exact False.elim ((left_ne_right _ _) (by simpa only [arcHead_edge] using hh.symm))
  · rintro ⟨rfl, hm⟩
    exact ⟨hm, arcHead_enter _, by simp⟩

theorem outgoing_left_iff {P : Finset (Arc V)} (hp : P ⊆ canonicalBoundary G U D) {u : V}
    {a : Arc V} : a ∈ Out P (left u) ↔ ∃ v ∈ D, a = edge u v ∧ a ∈ P := by
  simp only [Out, mem_enteringArcs, mem_singleton]
  constructor
  · rintro ⟨hm, hh, _⟩
    rcases mem_boundary_iff.mp (hp hm) with ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩ | ⟨v, _, w, hw, _, rfl⟩
    · exact False.elim ((source_ne_left _) (by simpa only [arcTail_enter] using hh))
    · exact False.elim ((left_ne_right _ _) (by simpa only [arcTail_exit] using hh.symm))
    · have he : v = u := left_eq_left.mp (by simpa only [arcTail_edge] using hh)
      exact ⟨w, hw, he ▸ rfl, hm⟩
  · rintro ⟨v, _, rfl, hm⟩
    exact ⟨hm, arcTail_edge _ _, by simpa only [arcHead_edge] using (left_ne_right u v).symm⟩

theorem outgoing_right_iff {P : Finset (Arc V)} (hp : P ⊆ canonicalBoundary G U D)
    {v : V} {a : Arc V} : a ∈ Out P (right v) ↔ a = exit v ∧ a ∈ P := by
  simp only [Out, mem_enteringArcs, mem_singleton]
  constructor
  · rintro ⟨hm, hh, _⟩
    rcases mem_boundary_iff.mp (hp hm) with ⟨u, _, rfl⟩ | ⟨u, _, rfl⟩ | ⟨u, _, w, _, _, rfl⟩
    · exact False.elim ((source_ne_right _) (by simpa only [arcTail_enter] using hh))
    · exact ⟨congrArg exit (right_eq_right.mp (by simpa only [arcTail_exit] using hh)), hm⟩
    · exact False.elim ((left_ne_right _ _) (by simpa only [arcTail_edge] using hh))
  · rintro ⟨rfl, hm⟩
    exact ⟨hm, arcTail_exit _, by simp⟩

theorem incoming_right_iff {P : Finset (Arc V)} (hp : P ⊆ canonicalBoundary G U D) {v : V}
    {a : Arc V} : a ∈ In P (right v) ↔ ∃ u ∈ U, a = edge u v ∧ a ∈ P := by
  simp only [In, mem_enteringArcs, mem_singleton]
  constructor
  · rintro ⟨hm, hh, _⟩
    rcases mem_boundary_iff.mp (hp hm) with ⟨u, _, rfl⟩ | ⟨u, _, rfl⟩ | ⟨u, hu, w, _, _, rfl⟩
    · exact False.elim ((left_ne_right _ _) (by simpa only [arcHead_enter] using hh))
    · exact False.elim ((sink_ne_right _) (by simpa only [arcHead_exit] using hh))
    · have he : w = v := right_eq_right.mp (by simpa only [arcHead_edge] using hh)
      exact ⟨u, hu, he ▸ rfl, hm⟩
  · rintro ⟨u, _, rfl, hm⟩
    exact ⟨hm, arcHead_edge _ _, by simpa only [arcTail_edge] using left_ne_right u v⟩

private theorem In_left_subset {P : Finset (Arc V)} (hp : P ⊆ canonicalBoundary G U D) (u : V) :
    In P (left u) ⊆ {enter u} := by
  intro a ha
  exact mem_singleton.mpr ((incoming_left_iff hp).mp ha).1

private theorem Out_right_subset {P : Finset (Arc V)} (hp : P ⊆ canonicalBoundary G U D) (v : V) :
    Out P (right v) ⊆ {exit v} := by
  intro a ha
  exact mem_singleton.mpr ((outgoing_right_iff hp).mp ha).1

theorem flow_balance_left {P : Finset (Arc V)} {n : ℕ}
    (h : UnitFlow arcTail arcHead (canonicalBoundary G U D) P source sink n) (u : V) :
    (In P (left u)).card = (Out P (left u)).card := by
  have hz := h.2 {left u}
  simp only [cutBalance, cutBit, mem_singleton, source_ne_left, sink_ne_left, if_false,
    sub_self, mul_zero] at hz
  change ((In P (left u)).card : ℤ) - (Out P (left u)).card = 0 at hz
  omega

theorem flow_balance_right {P : Finset (Arc V)} {n : ℕ}
    (h : UnitFlow arcTail arcHead (canonicalBoundary G U D) P source sink n) (v : V) :
    (In P (right v)).card = (Out P (right v)).card := by
  have hz := h.2 {right v}
  simp only [cutBalance, cutBit, mem_singleton, source_ne_right, sink_ne_right, if_false,
    sub_self, mul_zero] at hz
  change ((In P (right v)).card : ℤ) - (Out P (right v)).card = 0 at hz
  omega

/-- The middle arcs of the actual flow form a matching on the original vertices. -/
def flowMatching {P : Finset (Arc V)} {n : ℕ}
    (h : UnitFlow arcTail arcHead (canonicalBoundary G U D) P source sink n) :
    BipartiteMatching G U D where
  matched u v := edge u v ∈ P
  edges hmem := edge_mem_boundary.mp (h.1 hmem)
  uniqueRight {u d e} hd he := by
    have hu := (edge_mem_boundary.mp (h.1 hd)).1
    have hD := (edge_mem_boundary.mp (h.1 hd)).2.1
    have hE := (edge_mem_boundary.mp (h.1 he)).2.1
    have hd' := (outgoing_left_iff h.1 (u := u)).mpr ⟨d, hD, rfl, hd⟩
    have he' := (outgoing_left_iff h.1 (u := u)).mpr ⟨e, hE, rfl, he⟩
    have hb : (Out P (left u)).card ≤ 1 := by
      rw [← flow_balance_left h]
      exact (card_le_card (In_left_subset h.1 u)).trans (card_singleton _).le
    exact (edge_eq_edge.mp (card_le_one.mp hb _ hd' _ he')).2
  uniqueLeft {u v d} hu hv := by
    have hU := (edge_mem_boundary.mp (h.1 hu)).1
    have hV := (edge_mem_boundary.mp (h.1 hv)).1
    have hu' := (incoming_right_iff h.1 (v := d)).mpr ⟨u, hU, rfl, hu⟩
    have hv' := (incoming_right_iff h.1 (v := d)).mpr ⟨v, hV, rfl, hv⟩
    have hb : (In P (right d)).card ≤ 1 := by
      rw [flow_balance_right h]
      exact (card_le_card (Out_right_subset h.1 d)).trans (card_singleton _).le
    exact (edge_eq_edge.mp (card_le_one.mp hb _ hu' _ hv')).1

theorem flowMatching_enter_iff {P : Finset (Arc V)} {n : ℕ}
    (h : UnitFlow arcTail arcHead (canonicalBoundary G U D) P source sink n) (u : V) :
    enter u ∈ P ↔ ∃ v, (flowMatching h).matched u v := by
  constructor
  · intro hm
    have hIn := card_pos.mpr ⟨_, (incoming_left_iff h.1).mpr ⟨rfl, hm⟩⟩
    rw [flow_balance_left h] at hIn
    obtain ⟨a, ha⟩ := card_pos.mp hIn
    obtain ⟨v, _, rfl, hmem⟩ := (outgoing_left_iff h.1).mp ha
    exact ⟨v, hmem⟩
  · rintro ⟨v, hv⟩
    have hv' := (flowMatching h).edges hv
    have hOut := card_pos.mpr ⟨edge u v, (outgoing_left_iff h.1).mpr ⟨v, hv'.2.1, rfl, hv⟩⟩
    rw [← flow_balance_left h] at hOut
    obtain ⟨a, ha⟩ := card_pos.mp hOut
    obtain ⟨rfl, hmem⟩ := (incoming_left_iff h.1).mp ha
    exact hmem

theorem flowMatching_exit_iff {P : Finset (Arc V)} {n : ℕ}
    (h : UnitFlow arcTail arcHead (canonicalBoundary G U D) P source sink n) (v : V) :
    exit v ∈ P ↔ ∃ u, (flowMatching h).matched u v := by
  constructor
  · intro hm
    have hOut := card_pos.mpr ⟨_, (outgoing_right_iff h.1).mpr ⟨rfl, hm⟩⟩
    rw [← flow_balance_right h] at hOut
    obtain ⟨a, ha⟩ := card_pos.mp hOut
    obtain ⟨u, _, rfl, hmem⟩ := (incoming_right_iff h.1).mp ha
    exact ⟨u, hmem⟩
  · rintro ⟨u, hu⟩
    have hu' := (flowMatching h).edges hu
    have hIn := card_pos.mpr ⟨edge u v, (incoming_right_iff h.1).mpr ⟨u, hu'.1, rfl, hu⟩⟩
    rw [flow_balance_right h] at hIn
    obtain ⟨a, ha⟩ := card_pos.mp hIn
    obtain ⟨rfl, hmem⟩ := (outgoing_right_iff h.1).mp ha
    exact hmem

end VertexCoverKernel
