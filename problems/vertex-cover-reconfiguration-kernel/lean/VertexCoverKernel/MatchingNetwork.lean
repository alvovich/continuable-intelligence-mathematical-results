import VertexCoverKernel.MaximumFlow
import VertexCoverKernel.Alternating
import VertexCoverKernel.Kernel
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.WithTopBot

/-! # The finite directed network of the original bipartite boundary -/

namespace VertexCoverKernel

open Finset ResidualFlow

variable {V : Type*}

abbrev Point (V : Type*) := Fin 4 ×ₗ WithBot V
abbrev Arc (V : Type*) := Fin 3 ×ₗ (V ×ₗ V)

def source : Point V := toLex (0, ⊥)
def sink : Point V := toLex (3, ⊥)
def left (u : V) : Point V := toLex (1, ↑u)
def right (v : V) : Point V := toLex (2, ↑v)

def enter (u : V) : Arc V := toLex (0, toLex (u, u))
def edge (u v : V) : Arc V := toLex (1, toLex (u, v))
def exit (v : V) : Arc V := toLex (2, toLex (v, v))

def arcTail (a : Arc V) : Point V :=
  if (ofLex a).1 = 0 then source
  else if (ofLex a).1 = 1 then left (ofLex (ofLex a).2).1
  else right (ofLex (ofLex a).2).1

def arcHead (a : Arc V) : Point V :=
  if (ofLex a).1 = 0 then left (ofLex (ofLex a).2).1
  else if (ofLex a).1 = 1 then right (ofLex (ofLex a).2).2
  else sink

@[simp] theorem arcTail_enter (u : V) : arcTail (enter u) = source := by rfl
@[simp] theorem arcHead_enter (u : V) : arcHead (enter u) = left u := by rfl
@[simp] theorem arcTail_edge (u v : V) : arcTail (edge u v) = left u := by rfl
@[simp] theorem arcHead_edge (u v : V) : arcHead (edge u v) = right v := by rfl
@[simp] theorem arcTail_exit (u : V) : arcTail (exit u) = right u := by rfl
@[simp] theorem arcHead_exit (u : V) : arcHead (exit u) = sink := by rfl

@[simp] theorem left_eq_left {u v : V} : left u = left v ↔ u = v := by simp [left]
@[simp] theorem right_eq_right {u v : V} : right u = right v ↔ u = v := by simp [right]
@[simp] theorem left_ne_right (u v : V) : left u ≠ right v := by simp [left, right]
@[simp] theorem source_ne_left (u : V) : (source : Point V) ≠ left u := by simp [source, left]
@[simp] theorem source_ne_right (u : V) : (source : Point V) ≠ right u := by simp [source, right]
@[simp] theorem sink_ne_left (u : V) : (sink : Point V) ≠ left u := by simp [sink, left]
@[simp] theorem sink_ne_right (u : V) : (sink : Point V) ≠ right u := by simp [sink, right]
@[simp] theorem source_ne_sink : (source : Point V) ≠ sink := by simp [source, sink]

@[simp] theorem enter_eq_enter {u v : V} : enter u = enter v ↔ u = v := by simp [enter]
@[simp] theorem exit_eq_exit {u v : V} : exit u = exit v ↔ u = v := by simp [exit]
@[simp] theorem edge_eq_edge {u v a b : V} : edge u v = edge a b ↔ u = a ∧ v = b := by
  simp [edge]
@[simp] theorem enter_ne_exit (u v : V) : enter u ≠ exit v := by simp [enter, exit]
@[simp] theorem enter_ne_edge (u a b : V) : enter u ≠ edge a b := by simp [enter, edge]
@[simp] theorem exit_ne_edge (v a b : V) : exit v ≠ edge a b := by simp [exit, edge]

variable [DecidableEq V]

def canonicalBoundary (G : SimpleGraph V) [DecidableRel G.Adj] (U D : Finset V) :
    Finset (Arc V) :=
  (U.image enter ∪ (D.image exit)) ∪
    ((U.product D).filter (fun uv => G.Adj uv.1 uv.2)).image (fun p => edge p.1 p.2)

theorem mem_boundary_iff {G : SimpleGraph V} [DecidableRel G.Adj] {U D : Finset V}
    {a : Arc V} :
    a ∈ canonicalBoundary G U D ↔
      (∃ u ∈ U, enter u = a) ∨ (∃ v ∈ D, exit v = a) ∨
        ∃ u ∈ U, ∃ v ∈ D, G.Adj u v ∧ edge u v = a := by
  simp only [canonicalBoundary, mem_union, mem_image, mem_filter]
  constructor
  · rintro ((⟨u, h, rfl⟩ | ⟨v, h, rfl⟩) | ⟨⟨u, v⟩, ⟨hp, ha⟩, rfl⟩)
    · exact Or.inl ⟨u, h, rfl⟩
    · exact Or.inr (Or.inl ⟨v, h, rfl⟩)
    · obtain ⟨hu, hv⟩ := mem_product.mp hp
      exact Or.inr (Or.inr ⟨u, hu, v, hv, ha, rfl⟩)
  · rintro (⟨u, h, rfl⟩ | ⟨v, h, rfl⟩ | ⟨u, hu, v, hv, ha, rfl⟩)
    · exact Or.inl (Or.inl ⟨u, h, rfl⟩)
    · exact Or.inl (Or.inr ⟨v, h, rfl⟩)
    · exact Or.inr ⟨(u, v), ⟨mem_product.mpr ⟨hu, hv⟩, ha⟩, rfl⟩

@[simp] theorem enter_mem_boundary {G : SimpleGraph V} [DecidableRel G.Adj] {U D : Finset V}
    {u : V} : enter u ∈ canonicalBoundary G U D ↔ u ∈ U := by
  rw [mem_boundary_iff]
  simp [exit, edge, enter]

@[simp] theorem exit_mem_boundary {G : SimpleGraph V} [DecidableRel G.Adj] {U D : Finset V}
    {v : V} : exit v ∈ canonicalBoundary G U D ↔ v ∈ D := by
  rw [mem_boundary_iff]
  simp [enter, exit, edge]

@[simp] theorem edge_mem_boundary {G : SimpleGraph V} [DecidableRel G.Adj] {U D : Finset V}
    {u v : V} : edge u v ∈ canonicalBoundary G U D ↔ u ∈ U ∧ v ∈ D ∧ G.Adj u v := by
  rw [mem_boundary_iff]
  simp [enter, exit, edge]

theorem boundary_card_le (G : SimpleGraph V) [DecidableRel G.Adj] (U D : Finset V) :
    (canonicalBoundary G U D).card ≤ U.card + D.card + U.card * D.card := by
  have h₁ := card_image_le (f := enter) (s := U)
  have h₂ := card_image_le (f := exit) (s := D)
  have h₃ := (card_image_le (f := fun p => edge p.1 p.2)
    (s := (U.product D).filter (fun p => G.Adj p.1 p.2))).trans
      (card_le_card (filter_subset _ _))
  unfold canonicalBoundary
  apply (card_union_le _ _).trans
  rw [← card_product] at *
  exact add_le_add ((card_union_le _ _).trans (add_le_add h₁ h₂)) h₃

end VertexCoverKernel
