import VertexCoverKernel.ConstructKernel
import Mathlib.Data.Sym.Card

/-! # The once-subdivided complete graph of the example -/

namespace VertexCoverKernel.SubdividedClique

open Finset

variable {V : Type*}

abbrev Edge (V : Type*) := {e : Sym2 V // ¬ e.IsDiag}
abbrev Site (V : Type*) := V ⊕ Edge V

/-- A subdivision site is adjacent to exactly its two original endpoints. -/
def graph (V : Type*) : SimpleGraph (Site V) where
  Adj
    | .inl u, .inr e => u ∈ e.val
    | .inr e, .inl u => u ∈ e.val
    | _, _ => False
  symm := by constructor; intro x y; cases x <;> cases y <;> exact id
  loopless := by constructor; intro x; cases x <;> exact id

variable [Fintype V] [DecidableEq V]

noncomputable def cover (a : V) : Finset (Site V) := by
  classical
  exact univ.filter fun s => match s with
    | .inl v => v ≠ a
    | .inr e => a ∈ e.val

noncomputable def outside (a b : V) : Finset (Site V) := by
  classical
  exact univ.filter fun s => match s with
    | .inl _ => False
    | .inr e => a ∉ e.val ∧ b ∉ e.val

noncomputable def head (a b : V) : Finset (Site V) := by
  classical
  exact univ.filter fun s => match s with
    | .inl u => u ≠ a ∧ u ≠ b
    | .inr _ => False

@[simp] theorem inl_mem_cover (a u : V) : Sum.inl u ∈ cover a ↔ u ≠ a := by simp [cover]
@[simp] theorem inr_mem_cover (a : V) (e : Edge V) : Sum.inr e ∈ cover a ↔ a ∈ e.val := by
  simp [cover]

@[simp] theorem inl_mem_outside (a b u : V) : Sum.inl u ∉ outside a b := by simp [outside]
@[simp] theorem inr_mem_outside (a b : V) (e : Edge V) :
    Sum.inr e ∈ outside a b ↔ a ∉ e.val ∧ b ∉ e.val := by
  simp [outside]

@[simp] theorem inl_mem_head (a b u : V) : Sum.inl u ∈ head a b ↔ u ≠ a ∧ u ≠ b := by simp [head]
@[simp] theorem inr_mem_head (a b : V) (e : Edge V) : Sum.inr e ∉ head a b := by simp [head]

theorem cover_full (a : V) : CoverOn (graph V) univ (cover a) := by
  rw [coverOn_iff_edges]
  refine ⟨subset_univ _, ?_⟩
  rintro (u | e) (v | f) _ _ hAdj
  · exact False.elim hAdj
  · by_cases h : u = a
    · subst u
      exact Or.inr ((inr_mem_cover _ _).mpr hAdj)
    · exact Or.inl ((inl_mem_cover _ _).mpr h)
  · by_cases h : v = a
    · subst v
      exact Or.inl ((inr_mem_cover _ _).mpr hAdj)
    · exact Or.inr ((inl_mem_cover _ _).mpr h)
  · exact False.elim hAdj

theorem outside_eq (a b : V) (h : a ≠ b) :
    outside a b = univ \ (cover a ∪ cover b) := by
  ext x
  cases x with
  | inl u =>
    simp only [inl_mem_outside, mem_sdiff, mem_univ, mem_union, inl_mem_cover, true_and]
    refine ⟨False.elim, fun hn => hn ?_⟩
    by_cases eq : u = a
    · exact Or.inr (eq.symm ▸ h)
    · exact Or.inl eq
  | inr e =>
    simp only [inr_mem_outside, mem_sdiff, mem_univ, mem_union, inr_mem_cover, true_and, not_or]

theorem head_subset_common (a b : V) : head a b ⊆ cover a ∩ cover b := by
  rintro (u | e) h
  · exact mem_inter.mpr ⟨(inl_mem_cover _ _).mpr ((inl_mem_head _ _ _).mp h).1,
      (inl_mem_cover _ _).mpr ((inl_mem_head _ _ _).mp h).2⟩
  · exact False.elim ((inr_mem_head _ _ _) h)

theorem outside_adj_in_head (a b : V) {x y : Site V} (hx : x ∈ outside a b)
    (h : (graph V).Adj x y) : y ∈ head a b := by
  rcases x with u | e
  · exact False.elim ((inl_mem_outside _ _ _) hx)
  · rcases y with v | f
    · obtain ⟨ha, hb⟩ := (inr_mem_outside _ _ _).mp hx
      exact (inl_mem_head _ _ _).mpr ⟨fun eq => ha (eq ▸ h), fun eq => hb (eq ▸ h)⟩
    · exact False.elim h

end VertexCoverKernel.SubdividedClique
