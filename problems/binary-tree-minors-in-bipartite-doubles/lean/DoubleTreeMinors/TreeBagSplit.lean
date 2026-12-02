import DoubleTreeMinors.TreeSplit
import DoubleTreeMinors.TreeFatness

/-! # Splitting the actual bags while retaining every running occurrence interval -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors.TreeBags

variable {V I F : Type*} {G : SimpleGraph V} {T : SimpleGraph I} {x y : I}
variable (D : TreeBags G T) (assign : BranchAssign T x y F)

/-- Proof data for partitioning the replaced bag along original graph components. -/
structure BagSplit (piece : F → Finset V) : Prop where
  subset : ∀ c, piece c ⊆ D.bag x
  unique : ∀ v ∈ D.bag x, ∃! c, v ∈ piece c
  edge : ∀ {u v}, u ∈ D.bag x → v ∈ D.bag x → G.Adj u v → ∃ c, u ∈ piece c ∧ v ∈ piece c
  attach : ∀ (z : {z : I // T.Adj x z ∧ z ≠ y}), ∀ v ∈ D.bag x,
    v ∈ D.bag z.val → v ∈ piece (assign z)

private def newBag (D : TreeBags G T) (piece : F → Finset V) : SplitNode I x F → Finset V
  | .inl i => D.bag i.val
  | .inr c => piece c

variable {piece : F → Finset V}

private theorem onWalk_of_occurrence_conn {K : SimpleGraph I} (tree : K.IsTree)
    {predicate : I → Prop} {u v : I} (p : K.Walk u v) (simple : p.IsPath)
    (some : ∃ q : K.Walk u v, ∀ x ∈ q.support, predicate x) :
    ∀ x ∈ p.support, predicate x := by
  classical
  obtain ⟨q, stays⟩ := some
  have eq := (tree.isAcyclic.subsingleton_path u v).elim (⟨p, simple⟩ : K.Path u v) q.toPath
  intro t ht
  have hs : t ∈ q.toPath.val.support :=
    congrArg (fun w : K.Path u v => w.val.support) eq ▸ ht
  exact stays t (q.support_toPath_subset_support hs)

/-- The constructed split of the index tree is a decomposition of the same graph. -/
noncomputable def splitBags [Finite I] (eXY : T.Adj x y) (data : D.BagSplit assign piece) :
    TreeBags G (splitIndex assign) := by
  classical
  let K := splitIndex assign
  have isTree : K.IsTree := D.split_is_tree eXY assign
  let bag := newBag (x := x) D piece
  have interval_v (v : V) {a b : SplitNode I x F} (ha : v ∈ bag a) (hb : v ∈ bag b) :
      ∃ p : K.Walk a b, ∀ q ∈ p.support, v ∈ bag q := by
    let occurrence := {i : I | v ∈ D.bag i}
    let representative (h : v ∈ D.bag x) : F := Classical.choose (data.unique v h)
    have here (h : v ∈ D.bag x) : v ∈ piece (representative h) :=
      (Classical.choose_spec (data.unique v h)).1
    have same (h : v ∈ D.bag x) {c : F} (hc : v ∈ piece c) : representative h = c :=
      ((Classical.choose_spec (data.unique v h)).2 c hc).symm
    let lift (q : occurrence) : SplitNode I x F :=
      if h : q.val = x then .inr (representative (h ▸ q.property)) else .inl ⟨q.val, h⟩
    have lift_mem (q : occurrence) : v ∈ bag (lift q) := by
      by_cases h : q.val = x
      · rw [show lift q = .inr (representative (h ▸ q.property)) from dif_pos h]
        exact here (h ▸ q.property)
      · rw [show lift q = .inl ⟨q.val, h⟩ from dif_neg h]
        exact q.property
    have crossing (q : occurrence) (ne : q.val ≠ x) (edge : T.Adj x q.val)
        (old : v ∈ D.bag x) :
        K.Adj (.inr (representative old)) (.inl ⟨q.val, ne⟩) := by
      by_cases parent : q.val = y
      · exact Or.inl parent
      · exact Or.inr ⟨edge, parent, (same old (data.attach ⟨q.val, edge, parent⟩ v
          old q.property)).symm⟩
    let hom : T.induce occurrence →g K :=
      ⟨lift, by
        intro q r edge
        have oldEdge : T.Adj q.val r.val := edge
        by_cases hq : q.val = x <;> by_cases hr : r.val = x
        · rw [hq, hr] at oldEdge
          exact (T.loopless.irrefl x oldEdge).elim
        · rw [show lift q = .inr (representative (hq ▸ q.property)) from dif_pos hq,
            show lift r = .inl ⟨r.val, hr⟩ from dif_neg hr]
          rw [hq] at oldEdge
          exact crossing r hr oldEdge (hq ▸ q.property)
        · rw [show lift q = .inl ⟨q.val, hq⟩ from dif_neg hq,
            show lift r = .inr (representative (hr ▸ r.property)) from dif_pos hr]
          rw [hr] at oldEdge
          exact (crossing q hq oldEdge.symm (hr ▸ r.property)).symm
        · rw [show lift q = .inl ⟨q.val, hq⟩ from dif_neg hq,
            show lift r = .inl ⟨r.val, hr⟩ from dif_neg hr]
          exact edge⟩
    let lower (u : SplitNode I x F) (h : v ∈ bag u) : occurrence :=
      match u with
      | .inl q => ⟨q.val, h⟩
      | .inr c => ⟨x, data.subset c h⟩
    have lift_lower (u : SplitNode I x F) (h : v ∈ bag u) : lift (lower u h) = u := by
      rcases u with q | c
      · have notX := q.property
        exact dif_neg notX
      · have right : lift (lower (.inr c) h) =
            Sum.inr (representative (data.subset c h)) := dif_pos rfl
        exact right.trans (congrArg Sum.inr (same (data.subset c h) h))
    obtain ⟨p, simple⟩ := D.is_tree.connected.exists_isPath (lower a ha).val (lower b hb).val
    have ps (i : I) (hi : i ∈ p.support) : i ∈ occurrence :=
      D.interval p simple (lower a ha).property (lower b hb).property i hi
    let strict := (p.induce occurrence ps).copy (Subtype.ext rfl) (Subtype.ext rfl)
    let lifted := strict.map hom
    have endsA : hom (lower a ha) = a := lift_lower a ha
    have endsB : hom (lower b hb) = b := lift_lower b hb
    refine ⟨lifted.copy endsA endsB, fun q hq => ?_⟩
    have inLifted : q ∈ lifted.support := by simpa only [support_copy] using hq
    change q ∈ (strict.map hom).support at inLifted
    rw [Walk.support_map] at inLifted
    obtain ⟨z, _, eq⟩ := List.mem_map.mp inLifted
    exact eq ▸ lift_mem z
  exact {
    is_tree := isTree
    bag := bag
    covers := fun v => by
      obtain ⟨i, hi⟩ := D.covers v
      by_cases he : i = x
      · subst i
        obtain ⟨c, hc, _⟩ := data.unique v hi
        exact ⟨.inr c, hc⟩
      · exact ⟨.inl ⟨i, he⟩, hi⟩
    edge := fun h => by
      obtain ⟨i, hu, hv⟩ := D.edge h
      by_cases he : i = x
      · subst i
        obtain ⟨c, hc, hd⟩ := data.edge hu hv h
        exact ⟨.inr c, hc, hd⟩
      · exact ⟨.inl ⟨i, he⟩, hu, hv⟩
    interval := fun p simple hu hv =>
      onWalk_of_occurrence_conn isTree p simple (interval_v _ hu hv)
  }

@[simp] theorem splitBags_old [Finite I] (eXY : T.Adj x y) (data : D.BagSplit assign piece)
    (q : {q : I // q ≠ x}) :
    (D.splitBags assign eXY data).bag (.inl q) = D.bag q.val := rfl

@[simp] theorem splitBags_piece [Finite I] (eXY : T.Adj x y) (data : D.BagSplit assign piece)
    (c : F) : (D.splitBags assign eXY data).bag (.inr c) = piece c := rfl

end DoubleTreeMinors.TreeBags
