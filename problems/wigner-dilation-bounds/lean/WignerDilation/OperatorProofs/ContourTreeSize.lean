import WignerDilation.OperatorProofs.ContourTreeDarts

namespace WignerDilation.OperatorProofs

open Equiv SimpleGraph

variable {D : Type*} [Fintype D] {a sigma : Perm D}

open Classical in
/-- The number removed by the spanning tree construction is exactly twice the cycle deficit. -/
theorem card_removed_ribbonDarts {p : ℕ} (hd : Fintype.card D = 2 * p)
    (ha : IsWickPair a) (T : SimpleGraph (RotationVertex sigma))
    (hT : T ≤ ribbonSimpleGraph ha.1) (ht : T.IsTree) :
    (retainedRibbonDarts ha T hT)ᶜ.card =
      2 * (p + 1 - Nat.card (RotationVertex sigma)) := by
  classical
  have htree := (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
  have hkeep := card_retainedRibbonDarts ha T hT
  rw [Finset.card_compl, hd, hkeep]
  omega

open Classical in
/-- A nontrivial spanning tree leaves a representative dart at every original rotation vertex. -/
theorem retainedRibbonDarts_rotation_surjective
    [Nontrivial (RotationVertex sigma)] (ha : IsWickPair a)
    (T : SimpleGraph (RotationVertex sigma)) (hT : T ≤ ribbonSimpleGraph ha.1) (ht : T.IsTree) :
    Function.Surjective
      (fun x : {x : D // x ∈ retainedRibbonDarts ha T hT} ↦ rotationVertex sigma x.1) := by
  classical
  intro u
  let : Fintype (RotationVertex sigma) := Fintype.ofFinite _
  obtain ⟨w, hw⟩ := ht.preconnected.exists_adj_of_nontrivial u
  let e : T.edgeSet := ⟨s(u,w), (SimpleGraph.mem_edgeSet (G := T)).mpr hw⟩
  let x := ribbonDartRep ha T hT e
  have hx : x ∈ retainedRibbonDarts ha T hT := by
    unfold retainedRibbonDarts
    refine Finset.mem_map.mpr ⟨(e,false), Finset.mem_univ _, rfl⟩
  have hs := ribbonDartRep_spec ha T hT e
  change s(rotationVertex sigma x, rotationVertex sigma (a x)) = s(u,w) at hs
  rw [Sym2.eq_iff] at hs
  rcases hs with ⟨he,_⟩ | ⟨_,he⟩
  · exact ⟨⟨x,hx⟩, he⟩
  · exact ⟨⟨a x,(retainedRibbonDarts_iff_partner ha T hT x).mp hx⟩, he⟩

end WignerDilation.OperatorProofs
