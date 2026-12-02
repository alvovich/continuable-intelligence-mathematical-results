import WignerDilation.OperatorProofs.RetainedContour
import WignerDilation.OperatorProofs.ForestOrbits
import WignerDilation.OperatorProofs.PairOrbitProduct

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv SimpleGraph

noncomputable section

variable {D : Type*} [Fintype D] {a sigma : Perm D} (ha : IsWickPair a)
variable (T : SimpleGraph (RotationVertex sigma)) (hT : T ≤ ribbonSimpleGraph ha.1)

local notation "S" => retainedRibbonDarts ha T hT
local notation "R" => {x : D // x ∈ S}
local notation "b" => retainedPairing a S (retainedRibbonDarts_iff_partner ha T hT)
private def treeDartVertex (x : R) : RotationVertex sigma := rotationVertex sigma x.val

local notation "v" => (treeDartVertex ha T hT)

private def treeDartPairOrbitEdge (q : PairOrbit b) : T.edgeSet :=
  let x := pairOrbitRep q
  ⟨ribbonDartEdge sigma a x.val, ribbonDartEdge_mem_of_retained ha T hT x.val x.prop⟩

private theorem treeDartPairOrbitEdge_apply (x : R) :
    (treeDartPairOrbitEdge ha T hT (pairOrbit b x)).val = ribbonDartEdge sigma a x.val := by
  let q := pairOrbit b x
  have hb := retainedPairing_isWickPair a S (retainedRibbonDarts_iff_partner ha T hT) ha
  have hx : (b).SameCycle (pairOrbitRep q) x := Quotient.exact (pairOrbit_pairOrbitRep q)
  change ribbonDartEdge sigma a (pairOrbitRep q).val = ribbonDartEdge sigma a x.val
  rcases sameCycle_of_two_pow hb.1 hx with hx | hx
  · rw [hx]
  · rw [hx]
    exact (ribbonDartEdge_partner ha (pairOrbitRep q).val).symm

private theorem treeDartPairOrbitEdge_bijective :
    Function.Bijective (treeDartPairOrbitEdge ha T hT) := by
  constructor
  · intro q r hqr
    let x : R := pairOrbitRep q
    let y : R := pairOrbitRep r
    obtain ⟨e, he⟩ := retainedRibbonDarts_cases ha T hT x.val x.prop
    obtain ⟨f, hf⟩ := retainedRibbonDarts_cases ha T hT y.val y.prop
    have hxe : ribbonDartEdge sigma a x.val = e.val := by
      rcases he with hx | hx
      · rw [hx, ribbonDartRep_spec]
      · rw [hx, ribbonDartEdge_partner ha, ribbonDartRep_spec]
    have hyf : ribbonDartEdge sigma a y.val = f.val := by
      rcases hf with hy | hy
      · rw [hy, ribbonDartRep_spec]
      · rw [hy, ribbonDartEdge_partner ha, ribbonDartRep_spec]
    have hef : e = f := by
      apply Subtype.ext
      exact hxe.symm.trans ((congrArg Subtype.val hqr).trans hyf)
    subst f
    let z : R := ⟨ribbonDartRep ha T hT e, ribbonDartRep_mem_retained ha T hT e⟩
    have horbit (z' : R) (hz' : z'.val = z.val ∨ z'.val = a z.val) :
        pairOrbit b z' = pairOrbit b z := by
      rcases hz' with hz' | hz'
      · rw [Subtype.ext hz']
      · rw [show z' = b z from Subtype.ext hz', pairOrbit_partner]
    exact (pairOrbit_pairOrbitRep q).symm.trans
      ((horbit x he).trans ((horbit y hf).symm.trans (pairOrbit_pairOrbitRep r)))
  · intro e
    let x : R := ⟨ribbonDartRep ha T hT e, ribbonDartRep_mem_retained ha T hT e⟩
    refine ⟨pairOrbit b x, Subtype.ext ?_⟩
    rw [treeDartPairOrbitEdge_apply]
    exact ribbonDartRep_spec ha T hT e

private theorem graphOfDartPairs_le_of_forall (l : List (R × R))
    (h : ∀ e ∈ l, T.Adj (v e.1) (v e.2)) : graphOfDartPairs v l ≤ T := by
  induction l with
  | nil => exact bot_le
  | cons e l ih =>
    change graphOfDartPairs v l ⊔ SimpleGraph.edge (v e.1) (v e.2) ≤ T
    exact sup_le (ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)))
      ((SimpleGraph.edge_le_iff (G := T)).mpr (Or.inr (h e List.mem_cons_self)))

private theorem graphOfDartPairs_adj_of_mem (l : List (R × R)) {e : R × R}
    (he : e ∈ l) (hn : v e.1 ≠ v e.2) :
    (graphOfDartPairs v l).Adj (v e.1) (v e.2) := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil he)
  | cons f l ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inr (by simp [SimpleGraph.edge_adj, hn])
    · exact Or.inl (ih he)

/-- The original pairing restricted to a chosen nontrivial spanning tree has a single face. -/
theorem retainedRibbonDarts_face_sameCycle [DecidableEq D] [Nontrivial (RotationVertex sigma)]
    (ht : T.IsTree) (x y : R) :
    (retainedRotation sigma S * b).SameCycle x y := by
  classical
  let : Fintype (PairOrbit b) := Fintype.ofFinite _
  let ql : List (PairOrbit b) := Finset.univ.toList
  let l : List (R × R) := ql.map (fun q ↦ (pairOrbitRep q, b (pairOrbitRep q)))
  have hq (q : PairOrbit b) : q ∈ ql := Finset.mem_toList.mpr (Finset.mem_univ _)
  have hqn : ql.Nodup := Finset.nodup_toList _
  have hb := retainedPairing_isWickPair a S (retainedRibbonDarts_iff_partner ha T hT) ha
  have hadj (q : PairOrbit b) : T.Adj (v (pairOrbitRep q)) (v (b (pairOrbitRep q))) :=
    (SimpleGraph.mem_edgeSet (G := T)).mp (treeDartPairOrbitEdge ha T hT q).prop
  have hlN : (l.map (fun e ↦ s(v e.1, v e.2))).Nodup := by
    rw [List.map_map]
    apply hqn.map
    intro _ _ h
    exact (treeDartPairOrbitEdge_bijective ha T hT).1 (Subtype.ext h)
  have hlA (e : R × R) (he : e ∈ l) : T.Adj (v e.1) (v e.2) := by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp he
    exact hadj q
  have hl : graphOfDartPairs v l = T := by
    apply le_antisymm (graphOfDartPairs_le_of_forall ha T hT l hlA)
    intro u w huw
    let e : T.edgeSet := ⟨s(u,w), (SimpleGraph.mem_edgeSet (G := T)).mpr huw⟩
    obtain ⟨q, hq'⟩ := (treeDartPairOrbitEdge_bijective ha T hT).2 e
    let p : R × R := (pairOrbitRep q, b (pairOrbitRep q))
    have hp : p ∈ l := List.mem_map.mpr ⟨q, hq q, rfl⟩
    have hEdge : s(v p.1, v p.2) = s(u,w) := congrArg Subtype.val hq'
    exact (SimpleGraph.mem_edgeSet (G := graphOfDartPairs v l)).mp (by
      rw [← hEdge]
      exact (SimpleGraph.mem_edgeSet (G := graphOfDartPairs v l)).mpr
        (graphOfDartPairs_adj_of_mem ha T hT l hp (hlA p hp).ne))
  have hfold :
      l.foldr (fun e f ↦ f * swap e.1 e.2) (retainedRotation sigma S) =
        retainedRotation sigma S * b := by
    rw [List.foldr_map]
    apply Perm.ext
    intro z
    rw [foldr_pairOrbit_swap_apply hb ql hqn z, if_pos (hq _)]
    rfl
  have hr := forest_product_orbits v (retainedRibbonDarts_rotation_surjective ha T hT ht)
    (retainedRotation sigma S) (retainedRotation_sameCycle sigma S) l hlN
    (fun e he ↦ (hlA e he).ne) (hl.symm ▸ ht.isAcyclic) x y
  rw [hfold, hl] at hr
  exact hr.mpr (ht.preconnected _ _)

end

end WignerDilation.OperatorProofs
