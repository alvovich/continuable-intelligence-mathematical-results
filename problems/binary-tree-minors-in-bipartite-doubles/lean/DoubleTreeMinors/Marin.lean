import DoubleTreeMinors.BinaryTree
import DoubleTreeMinors.RestrictedTar

/-! # Marin's same-label double and the original two maximum independent sets -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors

variable {V W : Type*}

/-- The double with vertical matching and same-label horizontal edges. -/
def sameLabelDouble (G : SimpleGraph V) : SimpleGraph (Copy V) where
  Adj x y := (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (G.Adj x.1 y.1 ∧ x.2 = y.2)
  symm := ⟨by
    intro x y h
    exact h.elim (fun h => Or.inl ⟨h.1.symm, h.2.symm⟩)
      (fun h => Or.inr ⟨h.1.symm, h.2.symm⟩)⟩
  loopless := ⟨by intro x h; exact h.elim (fun h => h.2 rfl) (fun h => h.1.ne rfl)⟩

/-- Keep even labels and switch the two labels at every marked vertex. -/
def flipCopies (parity : V → Bool) : Copy V ≃ Copy V where
  toFun q := (q.1, if parity q.1 then !q.2 else q.2)
  invFun q := (q.1, if parity q.1 then !q.2 else q.2)
  left_inv := by
    rintro ⟨u, s⟩
    cases hs : parity u <;> cases s <;> simp [hs]
  right_inv := by
    rintro ⟨u, s⟩
    cases hs : parity u <;> cases s <;> simp [hs]

/-- Flipping alternating base levels is an isomorphism of the original graph models. -/
def relabelIso {G : SimpleGraph V} (parity : V → Bool)
    (flips : ∀ {u v}, G.Adj u v → parity u ≠ parity v) :
    sameLabelDouble G ≃g double G where
  toEquiv := flipCopies parity
  map_rel_iff' := by
    rintro ⟨u, s⟩ ⟨v, t⟩
    rw [double_adj]
    change
      ((if parity u then !s else s) ≠ (if parity v then !t else t) ∧ (u = v ∨ G.Adj u v)) ↔
        (u = v ∧ s ≠ t) ∨ (G.Adj u v ∧ s = t)
    by_cases h : u = v
    · subst v
      cases parity u <;> cases s <;> cases t <;> simp
    · by_cases edge : G.Adj u v
      · have diff := flips edge
        cases pu : parity u <;> cases pv : parity v
        · exact (diff (pu.trans pv.symm)).elim
        · cases s <;> cases t <;> simp [h, edge]
        · cases s <;> cases t <;> simp [h, edge]
        · exact (diff (pu.trans pv.symm)).elim
      · simp [h, edge]

private theorem double_side_indep {G : SimpleGraph V} [Fintype V] (b : Bool) :
    (double G).IsIndepSet (side (V := V) b : Set (Copy V)) := by
  intro u hu v hv _ e
  have hu' := mem_singleton.mp (mem_product.mp hu).2
  have hv' := mem_singleton.mp (mem_product.mp hv).2
  exact ((double_adj G _ _).mp e).1 (hu'.trans hv'.symm)

private theorem indep_projection_inj {G : SimpleGraph V} {S : Finset (Copy V)}
    (hS : (double G).IsIndepSet (S : Set (Copy V))) :
    (S : Set (Copy V)).InjOn Prod.fst := by
  rintro ⟨u, i⟩ hu ⟨v, j⟩ hv he
  change u = v at he
  subst v
  by_contra! neq
  exact RestrictedTarReach.noEdge hS hu hv ((double_adj G _ _).mpr
    ⟨fun eq => neq (congrArg (fun b => (u, b)) eq), Or.inl rfl⟩)

private theorem indep_card_double {G : SimpleGraph V} [Fintype V] {S : Finset (Copy V)}
    (hS : (double G).IsIndepSet (S : Set (Copy V))) : S.card ≤ Fintype.card V := by
  classical
  rw [← card_image_of_injOn (indep_projection_inj hS)]
  exact card_le_univ _

/-- For a connected base the sides are precisely the two maximum independent sets. -/
theorem double_maximum_iff {G : SimpleGraph V} [Fintype V] (connected : G.Connected)
    (S : Finset (Copy V)) :
    (double G).IsMaximumIndepSet S ↔ S = side false ∨ S = side true := by
  classical
  constructor
  · intro maxS
    have filled : S.image Prod.fst = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_image_of_injOn (indep_projection_inj maxS.isIndepSet)]
      have hs := maxS.maximum (side false) (double_side_indep false)
      simpa [side] using hs
    have full (v : V) : ∃ b, (v, b) ∈ S := by
      have h : v ∈ S.image Prod.fst := filled.symm ▸ mem_univ v
      obtain ⟨⟨u, b⟩, hmem, he⟩ := mem_image.mp h
      change u = v at he
      exact ⟨b, he ▸ hmem⟩
    choose b inS using full
    have adjacent {u v : V} (e : G.Adj u v) : b u = b v := by
      by_contra neq
      exact RestrictedTarReach.noEdge maxS.isIndepSet (inS u) (inS v)
        ((double_adj G _ _).mpr ⟨neq, Or.inr e⟩)
    let start := Classical.choice connected.nonempty
    have sameAlong {u v : V} (p : G.Walk u v) : b u = b v := by
      induction p with
      | nil => rfl
      | cons e p ih => exact (adjacent e).trans ih
    have same (v : V) : b v = b start := by
      obtain ⟨p⟩ := connected.preconnected v start
      exact sameAlong p
    have eq : S = side (b start) := by
      ext ⟨v, i⟩
      simp only [side, mem_product, mem_univ, mem_singleton, true_and]
      constructor
      · intro hv
        have hpair : (v, i) = (v, b v) :=
          indep_projection_inj maxS.isIndepSet hv (inS v) rfl
        exact (congrArg Prod.snd hpair).trans (same v)
      · intro hi
        have eq : i = b v := hi.trans (same v).symm
        exact eq.symm ▸ inS v
    cases hb : b start
    · exact Or.inl (hb ▸ eq)
    · exact Or.inr (hb ▸ eq)
  · rintro (rfl | rfl)
    · refine ⟨double_side_indep false, fun t ht => ?_⟩
      simpa [side] using indep_card_double ht
    · refine ⟨double_side_indep true, fun t ht => ?_⟩
      simpa [side] using indep_card_double ht

private theorem image_indep {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {S : Finset V} (h : G.IsIndepSet (S : Set V)) :
    H.IsIndepSet (S.map e.toEquiv.toEmbedding : Set W) := by
  intro u hu v hv _ edge
  have hu' : u ∈ S.map e.toEquiv.toEmbedding := hu
  have hv' : v ∈ S.map e.toEquiv.toEmbedding := hv
  obtain ⟨u0, hu0, heU⟩ := mem_map.mp hu'
  obtain ⟨v0, hv0, heV⟩ := mem_map.mp hv'
  subst u
  subst v
  exact RestrictedTarReach.noEdge h hu0 hv0 (e.map_rel_iff.mp edge)

/-- An isomorphism transports every actual TAR move above the same cardinal floor. -/
theorem tar_map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} {S T : Finset V}
    (h : TarReach G k S T) :
    TarReach H k (S.map e.toEquiv.toEmbedding) (T.map e.toEquiv.toEmbedding) := by
  classical
  let f := e.toEquiv.toEmbedding
  have move {A B : Finset V} (h : SupportReachability.Step A B) :
      SupportReachability.Step (A.map f) (B.map f) := by
    have up {A B : Finset V} (a : V) (ha : a ∉ A) (eq : A.cons a ha = B) :
        ∃ ha' : f a ∉ A.map f, (A.map f).cons (f a) ha' = B.map f := by
      have out : f a ∉ A.map f := by simpa using ha
      exact ⟨out, (map_cons _ _ _ _).symm.trans (congrArg (Finset.map f) eq)⟩
    apply (SupportReachability.step_iff_insert _ _).mpr
    rcases (SupportReachability.step_iff_insert _ _).mp h with ⟨a, ha, eq⟩ | ⟨a, ha, eq⟩
    · exact Or.inl ⟨f a, up a ha eq⟩
    · exact Or.inr ⟨f a, up a ha eq⟩
  obtain ⟨indep, cap, route⟩ := h
  refine ⟨image_indep e indep, (card_map _).symm ▸ cap, ?_⟩
  induction route with
  | refl => exact .refl
  | tail _ s ih =>
    exact ih.tail ⟨image_indep e s.1, image_indep e s.2.1,
      (card_map _).symm ▸ s.2.2.1, (card_map _).symm ▸ s.2.2.2.1, move s.2.2.2.2⟩

/-- Isomorphic graph presentations have the same admissible TAR buffers. -/
theorem tar_map_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H)
    (k : ℕ) (S T : Finset V) :
    TarReach H k (S.map e.toEquiv.toEmbedding) (T.map e.toEquiv.toEmbedding) ↔
      TarReach G k S T := by
  constructor
  · intro route
    have r := tar_map_iso e.symm route
    have same (X : Finset V) :
        (X.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = X :=
      e.toEquiv.finsetCongr.left_inv X
    rwa [same, same] at r
  · exact tar_map_iso e

/-- Maximum independent sets are preserved by the graph isomorphism. -/
theorem maximum_map_iso_iff {G : SimpleGraph V} {H : SimpleGraph W} [Finite V] [Finite W]
    (e : G ≃g H) (S : Finset V) :
    H.IsMaximumIndepSet (S.map e.toEquiv.toEmbedding) ↔ G.IsMaximumIndepSet S := by
  have reverse (X : Finset V) :
      (X.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = X :=
    e.toEquiv.finsetCongr.left_inv X
  constructor
  · intro maxS
    refine ⟨?_, ?_⟩
    · have indep := image_indep e.symm maxS.isIndepSet
      rwa [reverse] at indep
    · intro S' hS'
      simpa only [card_map] using maxS.maximum _ (image_indep e hS')
  · intro maxS
    refine ⟨image_indep e maxS.isIndepSet, fun S' hS' => ?_⟩
    simpa only [card_map] using maxS.maximum _ (image_indep e.symm hS')

namespace Binary

/-- The original same-label graph in Marin's construction. -/
def marinGraph (h : ℕ) : SimpleGraph (Copy (Node h)) := sameLabelDouble (tree h)

/-- Relabel at odd depth to obtain the symmetric double of the actual complete tree. -/
def marinIso (h : ℕ) : marinGraph h ≃g double (tree h) :=
  relabelIso (oddDepth h) opposite_parity

/-- The two maximum sets in the original graph, before relabeling. -/
def marinSide (h : ℕ) (b : Bool) : Finset (Copy (Node h)) :=
  (side (V := Node h) b).map (marinIso h).symm.toEquiv.toEmbedding

theorem marin_maximum_iff (h : ℕ) (S : Finset (Copy (Node h))) :
    (marinGraph h).IsMaximumIndepSet S ↔ S = marinSide h false ∨ S = marinSide h true := by
  let e := marinIso h
  rw [← maximum_map_iso_iff e, double_maximum_iff (connected h)]
  have unmap (B : Finset (Copy (Node h))) :
      S.map e.toEquiv.toEmbedding = B ↔ S = B.map e.symm.toEquiv.toEmbedding := by
    constructor
    · intro hSB
      rw [← hSB]
      exact (e.toEquiv.finsetCongr.left_inv S).symm
    · intro hSB
      rw [hSB]
      exact e.toEquiv.finsetCongr.right_inv B
  exact or_congr (unmap _) (unmap _)

end Binary

end DoubleTreeMinors
