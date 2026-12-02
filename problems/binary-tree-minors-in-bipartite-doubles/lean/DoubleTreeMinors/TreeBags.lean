import DoubleTreeMinors.Separations
import DoubleTreeMinors.BagComposition
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # The actual bounded-width tree decompositions and their edge separations -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors

variable {V I : Type*}

/-- A tree decomposition, using the interval condition on each unique index path. -/
structure TreeBags (G : SimpleGraph V) (T : SimpleGraph I) where
  is_tree : T.IsTree
  bag : I → Finset V
  covers : ∀ v, ∃ i, v ∈ bag i
  edge : ∀ {u v}, G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i
  interval : ∀ {v i j}, ∀ p : T.Walk i j, p.IsPath → v ∈ bag i → v ∈ bag j →
    ∀ q ∈ p.support, v ∈ bag q

/-- Treewidth at most w in the standard finite sense. -/
def HasTreewidthAtMost (G : SimpleGraph V) (w : ℕ) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)), ∃ D : TreeBags G T, ∀ i, (D.bag i).card ≤ w + 1

namespace TreeBags

variable {G : SimpleGraph V} {T : SimpleGraph I} (D : TreeBags G T)

open scoped Classical in
/-- The index vertices on one side of a cut tree edge. -/
noncomputable def halfIndices [Fintype I] (T : SimpleGraph I) (x y : I) : Finset I :=
  univ.filter fun q => (T.deleteEdges {s(x, y)}).Reachable x q

@[simp] theorem mem_halfIndices [Fintype I] {x y q : I} :
    q ∈ halfIndices T x y ↔ (T.deleteEdges {s(x, y)}).Reachable x q := by
  simp [halfIndices]

private theorem cut_sym (T : SimpleGraph I) (x y : I) :
    T.deleteEdges {s(x, y)} = T.deleteEdges {s(y, x)} := by
  congr 2
  exact Sym2.eq_swap

include D in
theorem half_disjoint [Fintype I] {x y : I} (edge : T.Adj x y) :
    Disjoint (halfIndices T x y) (halfIndices T y x) := by
  have bridge := (isAcyclic_iff_forall_isBridge.mp D.is_tree.isAcyclic)
    ((SimpleGraph.mem_edgeSet T).mpr edge)
  refine Finset.disjoint_left.mpr fun q h₁ h₂ => ?_
  have hx := mem_halfIndices.mp h₁
  have hy := mem_halfIndices.mp h₂
  rw [← cut_sym T x y] at hy
  exact (isBridge_iff.mp bridge) (hx.trans hy.symm)

include D in
theorem half_covers [Fintype I] (x y z : I) :
    z ∈ halfIndices T x y ∨ z ∈ halfIndices T y x := by
  classical
  let Cut := T.deleteEdges {s(x, y)}
  have go {u v : I} (p : T.Walk u v) (start : Cut.Reachable x u ∨ Cut.Reachable y u) :
      Cut.Reachable x v ∨ Cut.Reachable y v := by
    induction p with
    | nil => exact start
    | @cons u v w edge p ih =>
      apply ih
      by_cases same : s(u, v) = s(x, y)
      · apply Sym2.eq_iff.mp at same
        rcases same with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr (.rfl)
        · exact Or.inl (.rfl)
      · have stays : Cut.Adj u v := by simpa [Cut, deleteEdges_adj, same] using edge
        exact start.imp (fun p => p.trans stays.reachable) (fun p => p.trans stays.reachable)
  obtain ⟨p⟩ := D.is_tree.connected.preconnected x z
  have route := go p (Or.inl .rfl)
  rw [mem_halfIndices, mem_halfIndices, ← cut_sym T x y]
  exact route

include D in
private theorem crossing_not_reachable [Fintype I] {x y i j : I} (edge : T.Adj x y)
    (hi : i ∈ halfIndices T x y) (hj : j ∈ halfIndices T y x) :
    ¬ (T.deleteEdges {s(x, y)}).Reachable i j := by
  intro connect
  have hx := mem_halfIndices.mp hi
  exact Finset.disjoint_left.mp (D.half_disjoint edge) (mem_halfIndices.mpr (hx.trans connect)) hj

open scoped Classical in
/-- The host vertices occurring in the bags from one side of the tree edge. -/
noncomputable def halfHost [Fintype V] [Fintype I] (x y : I) : Finset V :=
  univ.filter fun v => ∃ i ∈ halfIndices T x y, v ∈ D.bag i

@[simp] theorem mem_halfHost [Fintype V] [Fintype I] {x y : I} {v : V} :
    v ∈ D.halfHost x y ↔ ∃ i ∈ halfIndices T x y, v ∈ D.bag i := by
  simp [halfHost]

theorem halfHost_covers [Fintype V] [Fintype I] (x y : I) (v : V) :
    v ∈ D.halfHost x y ∨ v ∈ D.halfHost y x := by
  obtain ⟨i, hi⟩ := D.covers v
  exact (D.half_covers x y i).imp (fun p => D.mem_halfHost.mpr ⟨i, p, hi⟩)
    (fun p => D.mem_halfHost.mpr ⟨i, p, hi⟩)

/-- A tree edge gives a genuine separation of the original graph. -/
noncomputable def hostSeparation [Fintype V] [Fintype I] (x y : I) : Separation G where
  left := D.halfHost x y
  right := D.halfHost y x
  covers := D.halfHost_covers x y
  noncross := by
    intro u v hu hru hv hlv edge
    obtain ⟨i, h₁, h₂⟩ := D.edge edge
    rcases D.half_covers x y i with h | h
    · exact hlv (D.mem_halfHost.mpr ⟨i, h, h₂⟩)
    · exact hru (D.mem_halfHost.mpr ⟨i, h, h₁⟩)

/-- The exact middle set at a tree edge is the intersection of its two bags. -/
theorem hostSeparation_middle [Fintype V] [Fintype I] [DecidableEq V]
    {x y : I} (edge : T.Adj x y) :
    (D.hostSeparation x y).middle = D.bag x ∩ D.bag y := by
  classical
  ext v
  simp only [Separation.middle, hostSeparation, mem_inter, mem_halfHost]
  constructor
  · rintro ⟨⟨i, hi, hvi⟩, ⟨j, hj, hvj⟩⟩
    obtain ⟨p, simple⟩ := D.is_tree.connected.exists_isPath i j
    have cross := p.mem_edges_of_not_reachable_deleteEdges (D.crossing_not_reachable edge hi hj)
    exact ⟨D.interval p simple hvi hvj x (p.fst_mem_support_of_mem_edges cross),
      D.interval p simple hvi hvj y (p.snd_mem_support_of_mem_edges cross)⟩
  · rintro ⟨hx, hy⟩
    exact ⟨⟨x, mem_halfIndices.mpr .rfl, hx⟩, ⟨y, mem_halfIndices.mpr .rfl, hy⟩⟩

end TreeBags

end DoubleTreeMinors
