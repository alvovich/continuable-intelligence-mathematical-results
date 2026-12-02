import DoubleTreeMinors.BagComposition

/-! # Putting a common separator in each bag while joining disjoint pieces -/

open Finset SimpleGraph

namespace DoubleTreeMinors

variable {V : Type*} {G : SimpleGraph V}

namespace RegionalBags

variable [DecidableEq V] {S : Finset V} {I : Type*} [LinearOrder I]

/-- Add a fixed set to every bag, covering all of its vertices and incident edges. -/
def addSet [Nonempty I] (D : RegionalBags G S I) (A : Finset V) :
    RegionalBags G (S ∪ A) I where
  bag i := D.bag i ∪ A
  sub i := union_subset_union (D.sub i) Subset.rfl
  covers u hu := by
    rcases mem_union.mp hu with hs | ha
    · obtain ⟨i, hi⟩ := D.covers u hs
      exact ⟨i, mem_union_left _ hi⟩
    · exact ⟨Classical.choice inferInstance, mem_union_right _ ha⟩
  edge := by
    intro u v hu hv edge
    rcases mem_union.mp hu with hs | ha <;> rcases mem_union.mp hv with ht | hb
    · obtain ⟨i, h₁, h₂⟩ := D.edge hs ht edge
      exact ⟨i, mem_union_left _ h₁, mem_union_left _ h₂⟩
    · obtain ⟨i, h⟩ := D.covers u hs
      exact ⟨i, mem_union_left _ h, mem_union_right _ hb⟩
    · obtain ⟨i, h⟩ := D.covers v ht
      exact ⟨i, mem_union_right _ ha, mem_union_left _ h⟩
    · exact ⟨Classical.choice inferInstance, mem_union_right _ ha, mem_union_right _ hb⟩
  interval hij hjk hi hk := by
    rcases mem_union.mp hi with hi | ha
    · rcases mem_union.mp hk with hk | hb
      · exact mem_union_left _ (D.interval hij hjk hi hk)
      · exact mem_union_right _ hb
    · exact mem_union_right _ ha

/-- Restrict an ambient decomposition to an ordinary decomposition on the induced graph. -/
noncomputable def induce (D : RegionalBags G S I) :
    PathBags (I := I) (G.induce (S : Set V)) where
  bag i := (D.bag i).subtype fun x => x ∈ S
  covers v := by
    obtain ⟨i, hi⟩ := D.covers v.val v.property
    exact ⟨i, mem_subtype.mpr hi⟩
  edge e := by
    obtain ⟨i, hu, hv⟩ := D.edge (Subtype.property _) (Subtype.property _) e
    exact ⟨i, mem_subtype.mpr hu, mem_subtype.mpr hv⟩
  interval hij hjk hi hk :=
    mem_subtype.mpr (D.interval hij hjk (mem_subtype.mp hi) (mem_subtype.mp hk))

/-- Include the bags of an induced graph back in the ambient vertex type. -/
def ofInduce (D : PathBags (I := I) (G.induce (S : Set V))) : RegionalBags G S I where
  bag i := (D.bag i).map ⟨Subtype.val, Subtype.val_injective⟩
  sub i := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := mem_map.mp hx
    exact u.property
  covers x hx := by
    obtain ⟨i, hi⟩ := D.covers ⟨x, hx⟩
    exact ⟨i, mem_map.mpr ⟨⟨x, hx⟩, hi, rfl⟩⟩
  edge hu hv e := by
    obtain ⟨i, h₁, h₂⟩ := D.edge (v := ⟨_, hu⟩) (w := ⟨_, hv⟩) e
    exact ⟨i, mem_map.mpr ⟨⟨_, hu⟩, h₁, rfl⟩, mem_map.mpr ⟨⟨_, hv⟩, h₂, rfl⟩⟩
  interval := by
    intro v i j k hij hjk hi hk
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hi
    obtain ⟨y, hy, h⟩ := mem_map.mp hk
    have : y = x := Subtype.ext h
    subst y
    exact mem_map.mpr ⟨x, D.interval hij hjk hx hy, rfl⟩

omit [DecidableEq V] in
@[simp] theorem card_ofInduce (D : PathBags (I := I) (G.induce (S : Set V))) (i : I) :
    ((ofInduce D).bag i).card = (D.bag i).card :=
  card_map _

/-- Rename an equal vertex region without modifying its path bags. -/
def relabelRegion {S T : Finset V} (D : RegionalBags G S I) (h : S = T) :
    RegionalBags G T I := h ▸ D

omit [DecidableEq V] in
@[simp] theorem relabelRegion_bag {S T : Finset V} (D : RegionalBags G S I) (h : S = T) (i : I) :
    (D.relabelRegion h).bag i = D.bag i := by
  subst T
  rfl

end RegionalBags

variable [DecidableEq V]

/-- Union of a finite listed collection of ambient regions. -/
abbrev regionUnion (L : List (Finset V)) : Finset V := L.foldr (· ∪ ·) ∅

theorem mem_regionUnion (L : List (Finset V)) (x : V) :
    x ∈ regionUnion L ↔ ∃ T ∈ L, x ∈ T := by
  induction L with
  | nil => simp
  | cons S L ih =>
    change x ∈ S ∪ regionUnion L ↔ _
    simp only [mem_union, ih, List.mem_cons]
    aesop

private theorem twoRegions_edges {A S T : Finset V}
    (cross : ∀ u ∈ S, ∀ v ∈ T, ¬ G.Adj u v)
    {u v : V} (hu : u ∈ (S ∪ A) ∪ (T ∪ A)) (hv : v ∈ (S ∪ A) ∪ (T ∪ A))
    (edge : G.Adj u v) :
    u ∈ S ∪ A ∧ v ∈ S ∪ A ∨ u ∈ T ∪ A ∧ v ∈ T ∪ A := by
  by_cases hU : u ∈ A
  · exact (mem_union.mp hv).imp (fun h => ⟨mem_union_right _ hU, h⟩)
      (fun h => ⟨mem_union_right _ hU, h⟩)
  by_cases hV : v ∈ A
  · exact (mem_union.mp hu).imp (fun h => ⟨h, mem_union_right _ hV⟩)
      (fun h => ⟨h, mem_union_right _ hV⟩)
  rcases (mem_union.mp hu).imp (fun h => (mem_union.mp h).resolve_right hU)
    (fun h => (mem_union.mp h).resolve_right hU) with h₁ | h₁ <;>
    rcases (mem_union.mp hv).imp (fun h => (mem_union.mp h).resolve_right hV)
      (fun h => (mem_union.mp h).resolve_right hV) with h₂ | h₂
  · exact Or.inl ⟨mem_union_left _ h₁, mem_union_left _ h₂⟩
  · exact (cross _ h₁ _ h₂ edge).elim
  · exact (cross _ h₂ _ h₁ edge.symm).elim
  · exact Or.inr ⟨mem_union_left _ h₁, mem_union_left _ h₂⟩

/-- Bounded decompositions on the parts, with a common separator repeated in every bag. -/
theorem glue_with_separator (A : Finset V) (pieces : List (Finset V)) (w : ℕ)
    (orthogonal : pieces.Pairwise fun S T =>
      Disjoint S T ∧ ∀ u ∈ S, ∀ v ∈ T, ¬ G.Adj u v)
    (bounded : ∀ S ∈ pieces, HasPathwidthAtMost (G.induce (S : Set V)) w) :
    ∃ n, ∃ D : RegionalBags G (regionUnion pieces ∪ A) (Fin (n + 1)),
      (∀ i, (D.bag i).card ≤ w + 1 + A.card) ∧ (∀ i, A ⊆ D.bag i) := by
  induction pieces with
  | nil =>
    let D : RegionalBags G (regionUnion [] ∪ A) (Fin 1) :=
      { bag := fun _ => A
        sub := fun _ => subset_union_right
        covers := fun _ h => ⟨0, by simpa using h⟩
        edge := fun h₁ h₂ _ => ⟨0, by simpa using h₁, by simpa using h₂⟩
        interval := fun _ _ h _ => h }
    exact ⟨0, D, fun _ => by dsimp [D]; omega, fun _ => Subset.rfl⟩
  | cons S rest ih =>
    obtain ⟨n, D, hd, sep⟩ := ih (List.pairwise_cons.mp orthogonal).2
      (fun T ht => bounded T (List.mem_cons_of_mem _ ht))
    obtain ⟨l, dl, db⟩ := bounded S List.mem_cons_self
    cases l with
    | zero =>
      have empty : S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        obtain ⟨i, _⟩ := dl.covers ⟨u, hu⟩
        exact i.elim0
      have unionEq : regionUnion (S :: rest) = regionUnion rest := by
        change S ∪ regionUnion rest = regionUnion rest
        rw [empty, empty_union]
      let E := D.relabelRegion (congrArg (· ∪ A) unionEq.symm)
      exact ⟨n, E, fun i => by simpa only [E, RegionalBags.relabelRegion_bag] using hd i,
        fun i => by simpa only [E, RegionalBags.relabelRegion_bag] using sep i⟩
    | succ m =>
      let E := (RegionalBags.ofInduce dl).addSet A
      have ecap (i : Fin (m + 1)) : (E.bag i).card ≤ w + 1 + A.card := by
        apply (card_union_le _ _).trans
        rw [RegionalBags.card_ofInduce]
        exact Nat.add_le_add_right (db i) _
      have disj : Disjoint S (regionUnion rest) := by
        refine Finset.disjoint_left.mpr fun v hv hr => ?_
        obtain ⟨T, hT, mem⟩ := (mem_regionUnion rest v).mp hr
        exact Finset.disjoint_left.mp ((List.pairwise_cons.mp orthogonal).1 T hT).1 hv mem
      have noEdges (u : V) (hu : u ∈ S) (v : V) (hv : v ∈ regionUnion rest) :
          ¬ G.Adj u v := by
        obtain ⟨T, ht, hm⟩ := (mem_regionUnion rest v).mp hv
        exact ((List.pairwise_cons.mp orthogonal).1 T ht).2 u hu v hm
      have meet (u : V) (hu : u ∈ S ∪ A) (hv : u ∈ regionUnion rest ∪ A) :
          u ∈ E.bag (Fin.last m) ∧ u ∈ D.bag 0 := by
        have haveA : u ∈ A := by
          by_contra no
          exact Finset.disjoint_left.mp disj ((mem_union.mp hu).resolve_right no)
            ((mem_union.mp hv).resolve_right no)
        exact ⟨mem_union_right _ haveA, sep 0 haveA⟩
      let joined := E.concatenate D (twoRegions_edges noEdges) meet
      have shape : (S ∪ A) ∪ (regionUnion rest ∪ A) = regionUnion (S :: rest) ∪ A := by
        change (S ∪ A) ∪ (regionUnion rest ∪ A) = (S ∪ regionUnion rest) ∪ A
        ext v
        simp only [mem_union]
        tauto
      refine ⟨m + n + 1, joined.relabelRegion shape, ?_, ?_⟩
      · intro i
        have cap := E.concatenate_width D (twoRegions_edges noEdges) meet ecap hd i
        simpa only [RegionalBags.relabelRegion_bag] using cap
      · intro i v hv
        rw [RegionalBags.relabelRegion_bag]
        by_cases hi : i.val < m + 1
        · change v ∈ dite (i.val < m + 1) (fun h => E.bag ⟨i.val, h⟩) _
          rw [dif_pos hi]
          exact mem_union_right _ hv
        · have hIndex : i.val - (m + 1) < n + 1 := by have := i.isLt; omega
          change v ∈ dite (i.val < m + 1) _ (fun _ => D.bag ⟨i.val - (m + 1), hIndex⟩)
          rw [dif_neg hi]
          exact sep _ hv

end DoubleTreeMinors
