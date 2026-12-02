import DoubleTreeMinors.SpanningMinor

/-! # The forest-minor width bound for an actual finite tree -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors.Separation

universe u v

variable {V : Type u} [Finite V] [DecidableEq V] {G : SimpleGraph V}

omit [Finite V] in
private theorem good_proper_left {S : Separation G} {w : ℕ}
    (wide : ¬ HasPathwidthAtMost G w) (good : S.Good w) :
    ∃ v ∈ S.right, v ∉ S.left := by
  by_contra! full
  have all (v : V) : v ∈ S.left := (S.covers v).elim id (full v)
  obtain ⟨n, D, cap, _⟩ := good
  let D' : PathBags (I := Fin (n + 1)) G :=
    { bag := D.bag
      covers := fun v => D.covers v (all v)
      edge := fun e => D.edge (all _) (all _) e
      interval := D.interval }
  exact wide ⟨n + 1, D', cap⟩

private theorem zero_maximal (G : SimpleGraph V) (w : ℕ) :
    ∃ S : Separation G, S.middle.card = 0 ∧ S.MaximalGood w := by
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨S, hs, good⟩ := maximal_extension (zero_good G w)
  have le := hs.2
  simp only [zeroSeparation, middle, empty_inter, card_empty, Nat.le_zero] at le
  exact ⟨S, le, good⟩

private theorem after_adjoin {S : Separation G} {v' : V} (right : v' ∈ S.right)
    (fresh : v' ∉ S.left) {w : ℕ} (maximal : S.MaximalGood w)
    (bound : (S.adjoin v' right).middle.card ≤ w + 1) :
    ∃ P : Separation G, P.MaximalGood w ∧ (S.adjoin v' right).Before P ∧
      P.middle.card = (S.adjoin v' right).middle.card ∧
      Nonempty (Linkage (S.adjoin v' right) P (S.adjoin v' right).middle.card) := by
  classical
  let T := S.adjoin v' right
  have freshMiddle : v' ∉ S.middle := fun h => fresh (mem_inter.mp h).1
  have small : T.middle.card = S.middle.card + 1 := by
    rw [middle_adjoin, card_insert_of_notMem freshMiddle]
  have goodT : T.Good w :=
    good_adjoin right fresh maximal.1 (by simpa only [middle_adjoin] using bound)
  obtain ⟨P, ex, goodP⟩ := maximal_extension goodT
  have after : S.Before T := S.before_adjoin v' right
  have newIn (U : Separation G) (h : T.Before U) : v' ∈ U.left :=
    h.1 (mem_insert_self _ _)
  have orderLower (U : Separation G) (hTU : T.Before U) (hUP : U.Before P) :
      T.middle.card ≤ U.middle.card := by
    by_contra! tooSmall
    let Q (n : ℕ) := ∃ U : Separation G, T.Before U ∧ U.Before P ∧ U.middle.card = n
    have Q_ex : ∃ n, Q n := ⟨U.middle.card, U, hTU, hUP, rfl⟩
    obtain ⟨R, hTR, hRP, rsize⟩ := Nat.find_spec Q_ex
    have compare (Z : Separation G) (hRZ : R.Before Z) (hZP : Z.Before P) :
        R.middle.card ≤ Z.middle.card := by
      rw [rsize]
      exact Nat.find_min' Q_ex ⟨Z, before_trans hTR hRZ, hZP, rfl⟩
    obtain ⟨paths⟩ := exists_linkage hRP R.middle.card compare
    have goodR := good_pullback hRP goodP.1 paths
    have minimal_le := Nat.find_min' Q_ex ⟨U, hTU, hUP, rfl⟩
    rw [← rsize] at minimal_le
    have lower : R.middle.card ≤ S.middle.card := by omega
    have es := maximal.2 R ⟨before_trans after hTR, lower⟩ goodR
    exact fresh (es ▸ newIn R hTR)
  have horder := (ex.2.antisymm (orderLower P ex.1 P.before_refl))
  exact ⟨P, goodP, ex.1, horder, exists_linkage ex.1 T.middle.card orderLower⟩

private theorem small_tree_leaf {W : Type v} [Finite W] (T : SimpleGraph W)
    (hT : T.IsTree) :
    ∃ leaf : W, ((T.induce ({leaf}ᶜ : Set W)).IsTree ∨ IsEmpty ({leaf}ᶜ : Set W)) ∧
      ∀ {a b}, T.Adj leaf a → T.Adj leaf b → a = b := by
  classical
  by_cases h : Subsingleton W
  · let leaf := Classical.choice hT.connected.nonempty
    refine ⟨leaf, Or.inr ⟨fun x => x.property (Subsingleton.elim _ _)⟩, ?_⟩
    exact fun _ _ => Subsingleton.elim _ _
  · have : Nontrivial W := not_subsingleton_iff_nontrivial.mp h
    let : Fintype W := Fintype.ofFinite W
    obtain ⟨leaf, degree⟩ := hT.exists_vert_degree_one_of_nontrivial
    have tree' : (T.induce ({leaf}ᶜ : Set W)).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one degree,
        hT.isAcyclic.induce _⟩
    obtain ⟨u, _, unique⟩ := degree_eq_one_iff_existsUnique_adj.mp degree
    exact ⟨leaf, Or.inl tree', fun ea eb => (unique _ ea).trans (unique _ eb).symm⟩

private theorem span_tree_of_large (w : ℕ) (wide : ¬ HasPathwidthAtMost G w)
    (n : ℕ) :
    ∀ (W : Type v) [Fintype W] (T : SimpleGraph W),
      Fintype.card W = n → (T.IsTree ∨ IsEmpty W) → n ≤ w + 2 →
      ∃ S : Separation G, S.middle.card = n ∧ Nonempty (SpanningMinor S T) ∧
        (n ≤ w + 1 → S.MaximalGood w) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W instW T count tree size
    by_cases zero : n = 0
    · have : IsEmpty W := Fintype.card_eq_zero_iff.mp (count.trans zero)
      obtain ⟨S, he, maximal⟩ := zero_maximal G w
      let emptyModel : SpanningMinor S T :=
        { branch := fun x => isEmptyElim x
          inside := fun x => isEmptyElim x
          connected := fun x => isEmptyElim x
          disjoint := fun x => isEmptyElim x
          between := by
            intro x
            exact isEmptyElim x
          touches := fun x => isEmptyElim x }
      exact ⟨S, he.trans zero.symm, ⟨emptyModel⟩, fun _ => maximal⟩
    · have hT : T.IsTree := tree.resolve_right fun h =>
        zero (count.symm.trans (Fintype.card_eq_zero_iff.mpr h))
      obtain ⟨leaf, smallTree, neighbors⟩ := small_tree_leaf T hT
      let W' := ({leaf}ᶜ : Set W)
      let T' : SimpleGraph W' := T.induce _
      have smaller : Fintype.card W' = n - 1 := by
        change Fintype.card {x : W // ¬x = leaf} = n - 1
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, count]
      obtain ⟨S, Ssize, ⟨M⟩, maxSmall⟩ := ih (n - 1) (by omega) _ T' smaller smallTree (by omega)
      have maxS := maxSmall (by omega)
      have existsNew : ∃ v' : V, ∃ vr : v' ∈ S.right, v' ∉ S.left ∧
          Nonempty (SpanningMinor (S.adjoin v' vr) T) := by
        by_cases has : ∃ x, T.Adj leaf x
        · obtain ⟨x, edge⟩ := has
          have ne : x ≠ leaf := edge.ne.symm
          obtain ⟨u, hu, hB⟩ := M.touches ⟨x, ne⟩
          obtain ⟨v', vr, vf, e⟩ := maximal_has_neighbor maxS hu
          refine ⟨v', vr, vf, ⟨M.addLeaf vr vf (fun {y} hne hy => ?_)⟩⟩
          have eq := neighbors hy edge
          subst y
          exact ⟨u, hB, e.symm⟩
        · obtain ⟨v', vr, vf⟩ := good_proper_left wide maxS.1
          exact ⟨v', vr, vf, ⟨M.addLeaf vr vf (fun _ edge => (has ⟨_, edge⟩).elim)⟩⟩
      obtain ⟨v', vr, vf, ⟨M'⟩⟩ := existsNew
      let S' := S.adjoin v' vr
      have freshMid : v' ∉ S.middle := fun h => vf (mem_inter.mp h).1
      have fullsize : S'.middle.card = n := by
        rw [middle_adjoin, card_insert_of_notMem freshMid, Ssize]
        omega
      by_cases more : n ≤ w + 1
      · obtain ⟨P, maxP, bp, psize, ⟨L⟩⟩ := after_adjoin vr vf maxS (fullsize.symm ▸ more)
        exact ⟨P, psize.trans fullsize, ⟨M'.extend L bp⟩, fun _ => maxP⟩
      · exact ⟨S', fullsize, ⟨M'⟩, fun h => (more h).elim⟩

/-- Seymour's width bound supplies an actual model of the specified tree. -/
theorem tree_model_of_large_width {W : Type v} [Fintype W] (T : SimpleGraph W) (tree : T.IsTree)
    {w : ℕ} (size : Fintype.card W ≤ w + 2) (wide : ¬ HasPathwidthAtMost G w) :
    ∃ S : Separation G, Nonempty (SpanningMinor S T) := by
  obtain ⟨S, _, h, _⟩ := span_tree_of_large w wide (Fintype.card W) W T rfl (Or.inl tree) size
  exact ⟨S, h⟩

end DoubleTreeMinors.Separation
