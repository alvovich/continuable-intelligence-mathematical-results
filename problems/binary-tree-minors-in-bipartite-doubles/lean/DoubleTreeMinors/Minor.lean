import DoubleTreeMinors.MinorArms
import DoubleTreeMinors.Buffer

/-! # Subcubic minor models lift to actual topological double models -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors

variable {V W E : Type*} {G : SimpleGraph V} {source target : E → W}

namespace TopologicalModel

/-- Lift any oriented actual subdivision with at most two outgoing edges to exact 2/4/6 pieces. -/
noncomputable def toDoubleExact [Fintype E] [DecidableEq W]
    (M : TopologicalModel G source target)
    (children : ∀ x, (univ.filter fun e => source e = x).card ≤ 2) :
    DoubleModel G source target (fun l => l = 4 ∨ l = 6) := by
  let D := M.toDoubleModel children
  refine { D with branch_shape := fun x => ?_ }
  rcases D.branch_shape x with edge | ⟨start, cycle, cyc, even, length, support⟩
  · exact Or.inl edge
  · have lower := cyc.isCircuit.three_le_length
    exact Or.inr ⟨start, cycle, cyc, even, by omega, support⟩

end TopologicalModel

/-- The branch-set form of a graph minor, with an actual edge between each prescribed pair. -/
structure OrdinaryMinorModel (G : SimpleGraph V) (source target : E → W) where
  branch : W → Set V
  connected : ∀ x, (G.induce (branch x)).Connected
  disjoint : ∀ x y, x ≠ y → Disjoint (branch x) (branch y)
  edge_ne : ∀ e, source e ≠ target e
  between : ∀ e, ∃ u ∈ branch (source e), ∃ v ∈ branch (target e), G.Adj u v

namespace OrdinaryMinorModel

/-- The two possible incidences of an indexed edge with a vertex. -/
abbrev Port (source target : E → W) (x : W) :=
  {e : E // source e = x} ⊕ {e : E // target e = x}

private def Port.index {x : W} : Port source target x → E :=
  Sum.elim Subtype.val Subtype.val

private theorem Port.incident {x : W} (i : Port source target x) :
    source i.index = x ∨ target i.index = x := by
  rcases i with i | i
  · exact Or.inl i.2
  · exact Or.inr i.2

private theorem Port.card [Fintype E] [DecidableEq W] (x : W) :
    Fintype.card (Port source target x) =
      (univ.filter fun e => source e = x).card + (univ.filter fun e => target e = x).card := by
  simp only [Port, Fintype.card_sum, Fintype.card_subtype]

variable (M : OrdinaryMinorModel G source target)

private noncomputable def fromEndpoint (e : E) : M.branch (source e) :=
  ⟨Classical.choose (M.between e), (Classical.choose_spec (M.between e)).1⟩

private noncomputable def toEndpoint (e : E) : M.branch (target e) :=
  let found := (Classical.choose_spec (M.between e)).2
  ⟨Classical.choose found, (Classical.choose_spec found).1⟩

private theorem endpoint_adj (e : E) :
    G.Adj (M.fromEndpoint e).val (M.toEndpoint e).val :=
  (Classical.choose_spec (Classical.choose_spec (M.between e)).2).2

private noncomputable def takePort (x : W) : Port source target x → M.branch x
  | .inl ⟨e, eq⟩ => eq ▸ M.fromEndpoint e
  | .inr ⟨e, eq⟩ => eq ▸ M.toEndpoint e

private def view (x : W) : G.induce (M.branch x) →g G :=
  ⟨Subtype.val, fun h => h⟩

private theorem view_injective (x : W) : Function.Injective (M.view x) :=
  Subtype.val_injective

private theorem mapping_in_branch (x : W) {a b : M.branch x}
    (p : (G.induce (M.branch x)).Walk a b) {v : V} (h : v ∈ (p.map (M.view x)).support) :
    v ∈ M.branch x := by
  rw [Walk.support_map] at h
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
  exact u.property

include M in
/-- Every actual subcubic branch-set model contains an actual subdivision. -/
theorem exists_topological [Fintype E] [DecidableEq W]
    (degree : ∀ x, (univ.filter fun e => source e = x).card +
      (univ.filter fun e => target e = x).card ≤ 3) :
    Nonempty (TopologicalModel G source target) := by
  classical
  have families (x : W) : Nonempty (MinorArms.Family (G.induce (M.branch x)) (M.takePort x)) :=
    MinorArms.exists_family (M.takePort x) (M.connected x)
      (by simpa only [Port.card] using degree x)
  let family (x : W) := Classical.choice (families x)
  let center (x : W) : V := (family x).center.val
  have center_mem (x : W) : center x ∈ M.branch x := (family x).center.property
  let arm (x : W) (i : Port source target x) :
    G.Walk (center x) (M.takePort x i).val := ((family x).arm i).map (M.view x)
  have arm_path (x : W) (i : Port source target x) : (arm x i).IsPath :=
    ((family x).simple i).map (M.view_injective x)
  have inside (x : W) (i : Port source target x) {u : V} (hu : u ∈ (arm x i).support) :
      u ∈ M.branch x := M.mapping_in_branch x _ hu
  have arms_meet (x : W) {i j : Port source target x} (ne : i ≠ j) {u : V}
      (hi : u ∈ (arm x i).support) (hj : u ∈ (arm x j).support) : u = center x := by
    change u ∈ (((family x).arm i).map (M.view x)).support at hi
    change u ∈ (((family x).arm j).map (M.view x)).support at hj
    rw [Walk.support_map] at hi hj
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hj
    have eq := M.view_injective x he
    subst b
    exact congrArg Subtype.val ((family x).disjoint ne a ha hb)
  let op (e : E) : Port source target (source e) := .inl ⟨e, rfl⟩
  let ip (e : E) : Port source target (target e) := .inr ⟨e, rfl⟩
  let bridge (e : E) : G.Adj (M.takePort (source e) (op e)).val
      (M.takePort (target e) (ip e)).val := M.endpoint_adj e
  let path (e : E) : G.Walk (center (source e)) (center (target e)) :=
    (arm (source e) (op e)).append (Walk.cons (bridge e) (arm (target e) (ip e)).reverse)
  have path_mems (e : E) {u : V} (hu : u ∈ (path e).support) :
      ∃ x, ∃ i : Port source target x, i.index = e ∧ u ∈ (arm x i).support := by
    change u ∈ ((arm (source e) (op e)).append (Walk.cons (bridge e)
      (arm (target e) (ip e)).reverse)).support at hu
    rw [mem_support_append_iff] at hu
    rcases hu with hl | hr
    · exact ⟨source e, op e, rfl, hl⟩
    rw [Walk.support_cons, List.mem_cons, support_reverse, List.mem_reverse] at hr
    rcases hr with hm | hr
    · refine ⟨source e, op e, rfl, ?_⟩
      rw [hm]
      exact (arm (source e) (op e)).end_mem_support
    · exact ⟨target e, ip e, rfl, hr⟩
  have neq_of_disjoint {x y : W} {u : V} (hx : u ∈ M.branch x) (hy : u ∈ M.branch y) : x = y := by
    by_contra ne
    exact Set.disjoint_left.mp (M.disjoint x y ne) hx hy
  have no_center {e : E} {x : W} {i : Port source target x}
      (he : i.index = e) (hi : center x ∈ interior (path e)) : False := by
    rcases Port.incident i with hs | ht
    · exact hi.2.1 (congrArg center (he ▸ hs).symm)
    · exact hi.2.2 (congrArg center (he ▸ ht).symm)
  refine ⟨{
    center := center
    center_inj := fun x y he => neq_of_disjoint (center_mem x) (he.symm ▸ center_mem y)
    edge_ne := M.edge_ne
    path := path
    simple := ?_
    interior_avoids := ?_
    interior_disjoint := ?_
  }⟩
  · intro e
    let p := arm (source e) (op e)
    let q := arm (target e) (ip e)
    have disj := Set.disjoint_left.mp (M.disjoint _ _ (M.edge_ne e))
    have hx : (M.takePort (source e) (op e)).val ∉ q.reverse.support := by
      intro h
      have onTarget := inside (target e) (ip e)
        (show (M.takePort (source e) (op e)).val ∈ q.support from by
          simpa only [support_reverse, List.mem_reverse] using h)
      exact disj (M.takePort (source e) (op e)).property onTarget
    apply MinorArms.append_simple p _ (arm_path _ _)
      ((q.isPath_reverse_iff.mpr (arm_path _ _)).cons hx)
    intro u hu hv
    change u ∈ (Walk.cons (bridge e) q.reverse).support at hv
    rw [Walk.support_cons, List.mem_cons, support_reverse, List.mem_reverse] at hv
    exact hv.elim id (fun h => (disj (inside _ _ hu) (inside _ _ h)).elim)
  · intro e x hx
    obtain ⟨y, i, he, hmem⟩ := path_mems e hx.1
    have hxy := neq_of_disjoint (center_mem x) (inside y i hmem)
    subst y
    exact no_center he hx
  · intro e f ne
    refine Set.disjoint_left.mpr (fun u he hf => ?_)
    obtain ⟨x, i, hi, hmi⟩ := path_mems e he.1
    obtain ⟨y, j, hj, hmj⟩ := path_mems f hf.1
    have eq := neq_of_disjoint (inside x i hmi) (inside y j hmj)
    subst y
    have hne : i ≠ j := fun ij => ne (hi.symm.trans ((congrArg Port.index ij).trans hj))
    have hu := arms_meet x hne hmi hmj
    exact no_center hi (hu ▸ he)

include M in
/-- A binary orientation of an ordinary minor supplies the required branch lengths. -/
theorem exists_double [Fintype E] [DecidableEq W]
    (children : ∀ x, (univ.filter fun e => source e = x).card ≤ 2)
    (parents : ∀ x, (univ.filter fun e => target e = x).card ≤ 1) :
    Nonempty (DoubleModel G source target (fun l => l = 4 ∨ l = 6)) := by
  obtain ⟨topological⟩ := M.exists_topological (fun x => by
    have hc := children x
    have hp := parents x
    omega)
  exact ⟨topological.toDoubleExact children⟩

end OrdinaryMinorModel

end DoubleTreeMinors
