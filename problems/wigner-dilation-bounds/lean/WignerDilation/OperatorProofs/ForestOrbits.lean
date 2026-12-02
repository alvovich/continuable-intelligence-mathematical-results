import WignerDilation.OperatorProofs.OrbitJoin
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace WignerDilation.OperatorProofs

open Equiv SimpleGraph

variable {D V : Type*}

private theorem joinedOrbit_iff_graph {p : Perm D} {G : SimpleGraph V} {v : D → V}
    (hs : Function.Surjective v)
    (hp : ∀ a b, p.SameCycle a b ↔ G.Reachable (v a) (v b)) {x y : D}
    (hne : v x ≠ v y) (a b : D) :
    JoinedOrbit p x y a b ↔ (G ⊔ SimpleGraph.edge (v x) (v y)).Reachable (v a) (v b) := by
  let H := G ⊔ SimpleGraph.edge (v x) (v y)
  have hconn : H.Reachable (v x) (v y) :=
    ⟨.cons (Or.inr (by simp [SimpleGraph.edge_adj, hne])) .nil⟩
  have eqv : Equivalence (JoinedOrbit p x y) := Relation.EqvGen.is_equivalence _
  have hold (u w : D) (h : p.SameCycle u w) : JoinedOrbit p x y u w :=
    Relation.EqvGen.rel _ _ (.inl h)
  have hjoin : JoinedOrbit p x y x y := Relation.EqvGen.rel _ _ (.inr ⟨rfl,rfl⟩)
  constructor
  · intro h
    induction h with
    | rel u w h =>
      rcases h with h' | ⟨rfl,rfl⟩
      · exact ((hp u w).mp h').mono le_sup_left
      · exact hconn
    | refl => exact .rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro hab
    let s (u : V) := (hs u).choose
    have hsv (u : V) : v (s u) = u := (hs u).choose_spec
    have section_same (u : D) : JoinedOrbit p x y (s (v u)) u :=
      hold _ _ ((hp _ _).mpr (by simp [hsv]))
    let R (u w : V) := JoinedOrbit p x y (s u) (s w)
    have eR : Equivalence R := ⟨fun u ↦ eqv.refl _, fun h ↦ eqv.symm h, fun h₁ h₂ ↦ eqv.trans h₁ h₂⟩
    have hx (u w : V) (h : H.Adj u w) : R u w := by
      rcases h with h' | he
      · apply hold _ _
        apply (hp _ _).mpr
        simpa [hsv] using h'.reachable
      · simp only [SimpleGraph.edge_adj] at he
        rcases he.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact eqv.trans (section_same x) (eqv.trans hjoin (eqv.symm (section_same y)))
        · exact eqv.trans (section_same y) (eqv.trans (eqv.symm hjoin) (eqv.symm (section_same x)))
    have hpath {u w : V} (h : Relation.ReflTransGen H.Adj u w) : R u w := by
      induction h with
      | refl => exact eR.refl _
      | tail _ edge ih => exact eR.trans ih (hx _ _ edge)
    rw [SimpleGraph.reachable_eq_reflTransGen] at hab
    have hR := hpath hab
    exact eqv.trans (eqv.symm (section_same a)) (eqv.trans hR (section_same b))

/-- Edges accumulated from an explicit list of dart pairs. -/
def graphOfDartPairs (v : D → V) : List (D × D) → SimpleGraph V :=
  List.rec ⊥ (fun e _ prior => prior ⊔ SimpleGraph.edge (v e.1) (v e.2))

private theorem mem_map_of_graphOfDartPairs (v : D → V) (es : List (D × D)) {e : Sym2 V}
    (he : e ∈ (graphOfDartPairs v es).edgeSet) :
    e ∈ es.map (fun x ↦ s(v x.1, v x.2)) := by
  induction es with
  | nil => simp [graphOfDartPairs] at he
  | cons x es ih =>
    simp only [graphOfDartPairs, SimpleGraph.edgeSet_sup, Set.mem_union] at he
    rcases he with he | he
    · exact List.mem_cons_of_mem _ (ih he)
    · have heq : e = s(v x.1, v x.2) := by
        have hmm : e = s(v x.1, v x.2) ∧ ¬e.IsDiag := by
          simpa [SimpleGraph.edge] using
            (show e ∈ (SimpleGraph.edge (v x.1) (v x.2)).edgeSet from he)
        exact hmm.1
      rw [heq]
      exact List.mem_cons_self

variable [DecidableEq D] [Finite D]

/-- Along a forest, each original dart transposition joins two previously separate components.
The remaining cycles record exactly the components after all included pair edges. -/
theorem forest_product_orbits (v : D → V) (hs : Function.Surjective v) (sigma : Perm D)
    (hσ : ∀ a b, sigma.SameCycle a b ↔ v a = v b) (es : List (D × D))
    (hn : (es.map (fun x ↦ s(v x.1, v x.2))).Nodup)
    (hnl : ∀ e ∈ es, v e.1 ≠ v e.2)
    (hacyc : (graphOfDartPairs v es).IsAcyclic) (a b : D) :
    (es.foldr (fun e p ↦ p * swap e.1 e.2) sigma).SameCycle a b ↔
      (graphOfDartPairs v es).Reachable (v a) (v b) := by
  induction es generalizing a b with
  | nil => simpa [graphOfDartPairs] using hσ a b
  | cons e es ih =>
    let G := graphOfDartPairs v es
    let H := G ⊔ SimpleGraph.edge (v e.1) (v e.2)
    let p := es.foldr (fun e p ↦ p * swap e.1 e.2) sigma
    have hne : v e.1 ≠ v e.2 := hnl _ (List.mem_cons_self ..)
    have hn' := List.nodup_cons.mp hn
    have hih (x y : D) : p.SameCycle x y ↔ G.Reachable (v x) (v y) :=
      ih hn'.2 (fun e he ↦ hnl e (List.mem_cons_of_mem _ he))
        (hacyc.anti (show G ≤ H from le_sup_left)) x y
    have hadj : H.Adj (v e.1) (v e.2) := Or.inr (by simp [SimpleGraph.edge_adj, hne])
    have hb := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hacyc) hadj
    have hdel : G ≤ H.deleteEdges {s(v e.1, v e.2)} := by
      intro x y hxy
      refine SimpleGraph.deleteEdges_adj.mpr ⟨Or.inl hxy, ?_⟩
      rw [Set.mem_singleton_iff]
      intro eq
      have hmem := mem_map_of_graphOfDartPairs v es ((SimpleGraph.mem_edgeSet (G := G)).mpr hxy)
      rw [eq] at hmem
      exact hn'.1 hmem
    have hsep : ¬ p.SameCycle e.1 e.2 := fun q ↦
      SimpleGraph.isBridge_iff.mp hb (((hih e.1 e.2).mp q).mono hdel)
    change (p * swap e.1 e.2).SameCycle a b ↔ H.Reachable (v a) (v b)
    rw [sameCycle_mul_swap_iff_joined p hsep]
    exact joinedOrbit_iff_graph hs hih hne a b

end WignerDilation.OperatorProofs
