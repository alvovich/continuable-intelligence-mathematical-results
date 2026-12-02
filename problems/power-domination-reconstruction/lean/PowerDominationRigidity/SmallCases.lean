import PowerDominationRigidity.Bipartite

/-!
# Small cases of the corollary

The order-two case and the case `K_{1,2}` of the corollary: in order two the only graph
without isolated vertices is the complete graph, isomorphic to `K_{1,1}`; and `K_{1,2}` and `K_3`,
placed on the same three vertices, have the same power-dominating seeds (every nonempty seed),
hence the same full TAR graph, although they are not isomorphic.
-/

namespace PowerDominationRigidity

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Adjacency in the full TAR graph: two power-dominating seeds that differ by one vertex. -/
def TARAdj (G : SimpleGraph V) (S T : Finset V) : Prop :=
  PowerDominating G S ∧ PowerDominating G T ∧ (symmDiff S T).card = 1

/-- Equal power-domination families give the same full TAR graph. -/
theorem tarAdj_eq_of_family_eq {G H : SimpleGraph V}
    (h : ∀ S : Finset V, PowerDominating G S ↔ PowerDominating H S) :
    TARAdj G = TARAdj H := by
  funext S T
  simp only [TARAdj, h S, h T]

theorem powerDominating_of_closed_eq_univ {G : SimpleGraph V} {S : Finset V}
    (h : closed G S = univ) : PowerDominating G S := by
  unfold PowerDominating
  rw [h]
  exact .refl _

/-- A seed whose closed neighborhood misses at most the vertex `w`, adjacent to an observed `u`,
is power dominating. -/
theorem powerDominating_of_one_missing {G : SimpleGraph V} {S : Finset V} {u w : V}
    (hu : u ∈ closed G S) (huw : G.Adj u w) (hall : ∀ z, z ∉ closed G S → z = w) :
    PowerDominating G S := by
  by_cases hw : w ∈ closed G S
  · apply powerDominating_of_closed_eq_univ
    apply univ_subset_iff.1
    intro z _
    by_contra hz
    exact hz (hall z hz ▸ hw)
  · have hf : CanForce G (closed G S) u w := ⟨hu, hw, huw, fun hz _ => hall _ hz⟩
    have he : insert w (closed G S) = univ := by
      apply univ_subset_iff.1
      intro z _
      by_cases hz : z ∈ closed G S
      · exact mem_insert_of_mem hz
      · exact mem_insert.2 (Or.inl (hall z hz))
    change Reach G (closed G S) univ
    rw [← he]
    exact .step (.refl _) hf

/-- The empty seed fails in every graph with a vertex. -/
theorem not_powerDominating_empty [Nonempty V] (G : SimpleGraph V) :
    ¬PowerDominating G ∅ :=
  (failed_iff_fort G).2
    ⟨univ, ⟨univ_nonempty, fun u _ hu _ _ => (hu (mem_univ u)).elim⟩, disjoint_empty_left _⟩

/-- In a complete graph with a vertex, every nonempty seed succeeds, and only those. -/
theorem top_powerDominating_iff [Nonempty V] (S : Finset V) :
    PowerDominating (⊤ : SimpleGraph V) S ↔ S.Nonempty := by
  constructor
  · intro h
    by_contra hS
    rw [not_nonempty_iff_eq_empty] at hS
    subst hS
    exact not_powerDominating_empty _ h
  · rintro ⟨s, hs⟩
    apply powerDominating_of_closed_eq_univ
    apply univ_subset_iff.1
    intro v _
    by_cases hv : v = s
    · exact (mem_closed _).2 (Or.inl (hv ▸ hs))
    · exact (mem_closed _).2 (Or.inr ⟨s, hs, by simpa [eq_comm] using hv⟩)

/-! ## Order two -/

omit [DecidableEq V] in
/-- In order two, a graph without isolated vertices is the complete graph. -/
theorem eq_top_of_card_two {G : SimpleGraph V} (hV : Fintype.card V = 2) (hi : NoIsolates G) :
    G = ⊤ := by
  classical
  ext x y
  rw [SimpleGraph.top_adj]
  refine ⟨G.ne_of_adj, fun hxy => ?_⟩
  have hpair : ({x, y} : Finset V) = univ :=
    eq_univ_of_card _ (by rw [card_pair hxy, hV])
  obtain ⟨u, hu⟩ := hi x
  have hmem : u ∈ ({x, y} : Finset V) := hpair ▸ mem_univ u
  rcases mem_insert.1 hmem with rfl | hmem
  · exact (G.ne_of_adj hu rfl).elim
  · rwa [mem_singleton.1 hmem] at hu

omit [DecidableEq V] in
/-- In order two, every graph without isolated vertices is isomorphic to `K_{1,1}`. -/
theorem iso_K11_of_card_two {G : SimpleGraph V} (hV : Fintype.card V = 2) (hi : NoIsolates G) :
    Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin 1)) := by
  classical
  obtain rfl := eq_top_of_card_two hV hi
  have hc : Fintype.card V = Fintype.card (Fin 1 ⊕ Fin 1) := by simp [hV]
  let e : V ≃ Fin 1 ⊕ Fin 1 := Fintype.equivOfCardEq hc
  have key : ∀ a b : Fin 1 ⊕ Fin 1,
      (completeBipartiteGraph (Fin 1) (Fin 1)).Adj a b ↔ a ≠ b := by
    simp only [completeBipartiteGraph_adj]
    decide
  refine ⟨⟨e, fun {x y} => ?_⟩⟩
  rw [key, SimpleGraph.top_adj, ne_eq, ne_eq, e.injective.eq_iff]

/-! ## `K_{1,2}` and `K_3` -/

/-- The star `K_{1,2}` on the vertex set `Fin 1 ⊕ Fin 2`. -/
abbrev K12 : SimpleGraph (Fin 1 ⊕ Fin 2) := completeBipartiteGraph (Fin 1) (Fin 2)

/-- `K_3` on the same three vertices. -/
abbrev K3 : SimpleGraph (Fin 1 ⊕ Fin 2) := ⊤

/-- In `K_{1,2}` every nonempty seed succeeds, and only those. -/
theorem K12_powerDominating_iff (S : Finset (Fin 1 ⊕ Fin 2)) :
    PowerDominating K12 S ↔ S.Nonempty := by
  constructor
  · intro h
    by_contra hS
    rw [not_nonempty_iff_eq_empty] at hS
    subst hS
    exact not_powerDominating_empty _ h
  · rintro ⟨s, hs⟩
    have hc : Sum.inl 0 ∈ closed K12 S := by
      rcases s with s | s
      · exact (mem_closed _).2 (Or.inl (Subsingleton.elim s 0 ▸ hs))
      · exact (mem_closed _).2 (Or.inr ⟨Sum.inr s, hs, by simp⟩)
    rcases s with s | s
    · obtain rfl := Subsingleton.elim s 0
      apply powerDominating_of_closed_eq_univ
      apply univ_subset_iff.1
      rintro (v | v) _
      · exact (mem_closed _).2 (Or.inl (Subsingleton.elim v 0 ▸ hs))
      · exact (mem_closed _).2 (Or.inr ⟨Sum.inl 0, hs, by simp⟩)
    · have hsC : Sum.inr s ∈ closed K12 S := subset_closed _ _ hs
      refine powerDominating_of_one_missing (u := Sum.inl 0) (w := Sum.inr (1 - s)) hc
        (by simp) (fun z hz => ?_)
      have h1 : z ≠ Sum.inl 0 := fun he => hz (he ▸ hc)
      have h2 : z ≠ Sum.inr s := fun he => hz (he ▸ hsC)
      have key : ∀ (s : Fin 2) (z : Fin 1 ⊕ Fin 2),
          z ≠ Sum.inl 0 → z ≠ Sum.inr s → z = Sum.inr (1 - s) := by decide
      exact key s z h1 h2

/-- `K_{1,2}` and `K_3` have the same power-dominating seeds. -/
theorem K12_K3_same_family (S : Finset (Fin 1 ⊕ Fin 2)) :
    PowerDominating K12 S ↔ PowerDominating K3 S :=
  (K12_powerDominating_iff S).trans (top_powerDominating_iff S).symm

/-- `K_{1,2}` and `K_3` have the same full TAR graph. -/
theorem K12_K3_same_TAR : TARAdj K12 = TARAdj K3 :=
  tarAdj_eq_of_family_eq K12_K3_same_family

/-- `K_3` has no isolated vertices. -/
theorem K3_noIsolates : NoIsolates K3 := by
  intro v
  refine ⟨if v = Sum.inl 0 then Sum.inr 0 else Sum.inl 0, ?_⟩
  revert v
  decide

/-- `K_{1,2}` has no isolated vertices. -/
theorem K12_noIsolates : NoIsolates K12 := by
  intro v
  refine ⟨if v = Sum.inl 0 then Sum.inr 0 else Sum.inl 0, ?_⟩
  revert v
  simp only [completeBipartiteGraph_adj]
  decide

/-- `K_{1,2}` and `K_3` are not isomorphic: `K_{1,2}` has no triangle. -/
theorem K12_not_iso_K3 : IsEmpty (K12 ≃g K3) := by
  refine ⟨fun f => ?_⟩
  have tri : ∀ a b c : Fin 1 ⊕ Fin 2,
      ¬(K12.Adj a b ∧ K12.Adj b c ∧ K12.Adj a c) := by
    simp only [completeBipartiteGraph_adj]
    decide
  have adj : ∀ x y : Fin 1 ⊕ Fin 2, x ≠ y → K12.Adj (f.symm x) (f.symm y) := fun x y hxy =>
    f.symm.map_rel_iff'.2 hxy
  exact tri (f.symm (Sum.inl 0)) (f.symm (Sum.inr 0)) (f.symm (Sum.inr 1))
    ⟨adj _ _ (by decide), adj _ _ (by decide), adj _ _ (by decide)⟩

/-- The TAR graph does not determine `K_{1,2}` among graphs without isolated vertices:
`K_3` has the same power-dominating seeds and the same TAR graph, has no isolated vertices,
and is not isomorphic to `K_{1,2}`. -/
theorem K12_not_determined :
    NoIsolates K3 ∧ (∀ S, PowerDominating K12 S ↔ PowerDominating K3 S) ∧
      TARAdj K12 = TARAdj K3 ∧ IsEmpty (K12 ≃g K3) :=
  ⟨K3_noIsolates, K12_K3_same_family, K12_K3_same_TAR, K12_not_iso_K3⟩

end PowerDominationRigidity
