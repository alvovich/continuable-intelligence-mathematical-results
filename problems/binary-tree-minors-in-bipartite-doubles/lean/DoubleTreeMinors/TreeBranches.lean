import DoubleTreeMinors.TreeBags
import DoubleTreeMinors.ForkWitness

/-! # Components of an index tree after removing one node -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors.TreeBags

variable {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I} [Fintype I]
variable (D : TreeBags G T)
variable {x y z q : I}

include D in
/-- A neighbor branch omits the attachment node it is cut off from. -/
theorem branch_excludes (edge : T.Adj x y) : x ∉ halfIndices T y x :=
  fun h => Finset.disjoint_left.mp (D.half_disjoint edge) (mem_halfIndices.mpr .rfl) h

include D in
/-- Different branches at a common index node are vertex disjoint. -/
theorem branches_disjoint (ey : T.Adj x y) (ez : T.Adj x z) (ne : y ≠ z) :
    Disjoint (halfIndices T y x) (halfIndices T z x) := by
  refine Finset.disjoint_left.mpr fun v hv hw => ?_
  obtain ⟨p, simple⟩ := D.is_tree.connected.exists_isPath x v
  have avoid (a : I) (ed : T.Adj x a) (ha : v ∈ halfIndices T a x) :
      s(x, a) ∈ p.edges := by
    apply p.mem_edges_of_not_reachable_deleteEdges
    intro cut
    exact Finset.disjoint_left.mp (D.half_disjoint ed) (mem_halfIndices.mpr cut) ha
  have h₁ := D.is_tree.isAcyclic.eq_snd_of_adj_start simple ey
    (p.snd_mem_support_of_mem_edges (avoid y ey hv))
  have h₂ := D.is_tree.isAcyclic.eq_snd_of_adj_start simple ez
    (p.snd_mem_support_of_mem_edges (avoid z ez hw))
  exact ne (h₁.trans h₂.symm)

include D in
/-- Every other index node belongs to the branch pointed to by its first edge. -/
theorem branches_cover (neq : q ≠ x) : ∃ y, T.Adj x y ∧ q ∈ halfIndices T y x := by
  obtain ⟨p, hp⟩ := D.is_tree.connected.exists_isPath x q
  cases p with
  | nil => exact (neq rfl).elim
  | @cons x y q e rest =>
    refine ⟨y, e, mem_halfIndices.mpr ⟨rest.toDeleteEdges _ ?_⟩⟩
    intro c hc hm
    have h : c = s(y, x) := hm
    subst c
    have no : s(x, y) ∉ rest.edges := (List.nodup_cons.mp hp.isTrail.edges_nodup).1
    exact no (Sym2.eq_swap ▸ hc)

include D in
/-- The branch of a different outgoing edge is strictly contained in the opposite half. -/
theorem branch_subset_opposite (ey : T.Adj x y) (ez : T.Adj x z) (ne : z ≠ y) :
    halfIndices T z x ⊆ halfIndices T x y := by
  intro q hq
  exact (D.half_covers x y q).resolve_right
    (fun h => Finset.disjoint_left.mp (D.branches_disjoint ez ey ne) hq h)

include D in
theorem branch_card_lt_opposite (ey : T.Adj x y) (ez : T.Adj x z) (ne : z ≠ y) :
    (halfIndices T z x).card < (halfIndices T x y).card := by
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨D.branch_subset_opposite ey ez ne, fun eq => ?_⟩
  exact D.branch_excludes ez (eq.symm ▸ (mem_halfIndices.mpr .rfl))

include D in
/-- A nonattachment edge from one half stays in that half. -/
theorem branch_closed_of_adj (e : T.Adj x y) {a b : I}
    (ha : a ∈ halfIndices T y x) (hb : b ≠ x) (edge : T.Adj a b) :
    b ∈ halfIndices T y x := by
  have different : s(a, b) ≠ s(y, x) := by
    intro eq
    rcases Sym2.eq_iff.mp eq with ⟨_, hb'⟩ | ⟨ha', _⟩
    · exact hb hb'
    · exact D.branch_excludes e (ha' ▸ ha)
  have inCut : (T.deleteEdges {s(y, x)}).Adj a b := by
    simpa [deleteEdges_adj, different] using edge
  exact mem_halfIndices.mpr ((mem_halfIndices.mp ha).trans inCut.reachable)

include D in
theorem different_branches_nonadjacent (ey : T.Adj x y) (ez : T.Adj x z) (ne : y ≠ z)
    {a b : I} (ha : a ∈ halfIndices T y x) (hb : b ∈ halfIndices T z x) : ¬ T.Adj a b := by
  intro e
  have notx : b ≠ x := fun he => D.branch_excludes ez (he ▸ hb)
  exact Finset.disjoint_left.mp (D.branches_disjoint ey ez ne)
    (D.branch_closed_of_adj ey ha notx e) hb

/-- Each half of the cut has its original index-node connectivity. -/
theorem half_connected (x y : I) : RegionConnected T (halfIndices T x y) := by
  classical
  refine ⟨⟨x, mem_halfIndices.mpr .rfl⟩, ?_⟩
  intro u hu v hv
  let C := T.deleteEdges {s(x, y)}
  have hu' : C.Reachable x u := mem_halfIndices.mp hu
  have hv' : C.Reachable x v := mem_halfIndices.mp hv
  obtain ⟨p⟩ := hu'.symm.trans hv'
  refine ⟨p.mapLe (deleteEdges_le _), fun w hw => ?_⟩
  rw [Walk.support_mapLe_eq_support] at hw
  let prefixPath := p.takeUntil w hw
  exact mem_halfIndices.mpr (hu'.trans prefixPath.reachable)

/-- The unique neighbor of the attachment node in an old node's component. -/
noncomputable def branchIndex (x : I) (q : {v : I // v ≠ x}) : {y : I // T.Adj x y} :=
  ⟨Classical.choose (D.branches_cover q.property),
    (Classical.choose_spec (D.branches_cover q.property)).1⟩

theorem branchIndex_mem (x : I) (q : {v : I // v ≠ x}) :
    q.val ∈ halfIndices T (D.branchIndex x q).val x :=
  (Classical.choose_spec (D.branches_cover q.property)).2

theorem branchIndex_eq {x : I} (q : {v : I // v ≠ x}) {y : I} (edge : T.Adj x y)
    (inHalf : q.val ∈ halfIndices T y x) :
    (D.branchIndex x q).val = y := by
  by_contra! different
  exact Finset.disjoint_left.mp (D.branches_disjoint (D.branchIndex x q).property edge different)
    (D.branchIndex_mem x q) inHalf

theorem branchIndex_at_neighbor {x : I} (q : {v : I // v ≠ x}) (edge : T.Adj x q.val) :
    (D.branchIndex x q).val = q.val :=
  D.branchIndex_eq q edge (mem_halfIndices.mpr .rfl)

theorem branchIndex_adj {x : I} {q r : {v : I // v ≠ x}} (edge : T.Adj q.val r.val) :
    (D.branchIndex x q).val = (D.branchIndex x r).val := by
  have e := (D.branchIndex x q).property
  have same := D.branch_closed_of_adj e (D.branchIndex_mem x q) r.property edge
  exact (D.branchIndex_eq r e same).symm

end DoubleTreeMinors.TreeBags
