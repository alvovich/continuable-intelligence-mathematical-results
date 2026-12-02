import DoubleTreeMinors.BinaryTree
import DoubleTreeMinors.TripleWidth

/-! # Sharp lower pathwidth bound for the complete binary tree -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors.Binary

private def grandchild {h : ℕ} (b : Bool × Bool) (x : Node h) : Node (h + 2) :=
  child b.1 (child b.2 x)

private def grandEmbedding (h : ℕ) (b : Bool × Bool) : tree h ↪g tree (h + 2) where
  toFun := grandchild b
  inj' := by
    intro x y eq
    exact (child_inj.mp (child_inj.mp eq).2).2
  map_rel_iff' := by
    intro u v
    change (tree (h + 2)).Adj (child b.1 (child b.2 u)) (child b.1 (child b.2 v)) ↔
      (tree h).Adj u v
    simp

private def label : Fin 3 → Bool × Bool :=
  Fin.cases (false, false) (Fin.cases (false, true) (fun _ => (true, false)))

private theorem label_inj : Function.Injective label := by
  intro i j he
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

private theorem other_subtree {h : ℕ} {b c : Bool × Bool} (bc : b ≠ c) (x : Node h) :
    grandchild b x ∉ Set.range (grandEmbedding h c) := by
  rintro ⟨y, hEq⟩
  change grandchild c y = grandchild b x at hEq
  obtain ⟨first, next⟩ := child_inj.mp hEq
  exact bc (Prod.ext first.symm (child_inj.mp next).1.symm)

private theorem root_outside {h : ℕ} (b : Bool × Bool) :
    root (h + 2) ∉ Set.range (grandEmbedding h b) := by
  rintro ⟨x, hEq⟩
  exact child_ne_root _ _ hEq

private theorem parent_outside {h : ℕ} (b : Bool × Bool) (c : Bool) :
    child c (root (h + 1)) ∉ Set.range (grandEmbedding h b) := by
  rintro ⟨x, hEq⟩
  exact child_ne_root _ _ (child_inj.mp hEq).2

private def walkGrand (h : ℕ) (b : Bool × Bool) (x : Node h) :
    (tree (h + 2)).Walk (root (h + 2)) (grandchild b x) :=
  Walk.cons ((adj_root_child b.1 (root (h + 1))).mpr rfl)
    (Walk.cons ((adj_child_child (i := b.1) (j := b.1)).mpr ⟨rfl,
      (adj_root_child b.2 (root h)).mpr rfl⟩)
      ((fromRoot h x).map (grandEmbedding h b).toHom))

private theorem walkGrand_support (h : ℕ) (b : Bool × Bool) (x : Node h) :
    (walkGrand h b x).support = root (h + 2) :: child b.1 (root (h + 1)) ::
      ((fromRoot h x).map (grandEmbedding h b).toHom).support :=
  rfl

private theorem walkGrand_avoids {h : ℕ} {b c : Bool × Bool} (ne : b ≠ c) (x : Node h) :
    ∀ v ∈ (walkGrand h b x).support, v ∉ Set.range (grandEmbedding h c) := by
  intro v hv
  rw [walkGrand_support, List.mem_cons, List.mem_cons] at hv
  rcases hv with he | he | isMapped
  · rw [he]
    exact root_outside c
  · rw [he]
    exact parent_outside c b.1
  · have ht : v ∈ ((fromRoot h x).map (grandEmbedding h b).toHom).support := isMapped
    rw [Walk.support_map] at ht
    obtain ⟨u, _, he⟩ := List.mem_map.mp ht
    rw [← he]
    exact other_subtree ne u

/-- Removing any two levels decreases the lower width by at least one. -/
theorem width_rises_two (h : ℕ) : pathwidth (tree h) + 1 ≤ pathwidth (tree (h + 2)) := by
  let embed (i : Fin 3) := grandEmbedding h (label i)
  apply three_copies_raise_width embed le_rfl
  · intro i j hij
    refine Set.disjoint_left.mpr fun v hi hj => ?_
    obtain ⟨u, rfl⟩ := hi
    exact other_subtree (label_inj.ne hij) u hj
  · intro i j r ne1 ne2 a b
    let p : (tree (h + 2)).Walk (root (h + 2)) (embed i a) := walkGrand h (label i) a
    let q : (tree (h + 2)).Walk (root (h + 2)) (embed j b) := walkGrand h (label j) b
    refine ⟨p.reverse.append q, ?_⟩
    intro v hv
    rw [mem_support_append_iff] at hv
    rcases hv with h₁ | h₂
    · rw [p.support_reverse, List.mem_reverse] at h₁
      exact walkGrand_avoids (label_inj.ne ne1) a v h₁
    · exact walkGrand_avoids (label_inj.ne ne2) b v h₂

private theorem one_width_lower : 1 ≤ pathwidth (tree 1) := by
  by_contra! bad
  obtain ⟨_, D, width⟩ := (pathwidth_le_iff (tree 1) 0).mp (by omega)
  have edge := (adj_root_child false (root 0)).mpr rfl
  obtain ⟨i, hu, hv⟩ := D.edge edge
  have htwo : ({root 1, child false (root 0)} : Finset (Node 1)).card = 2 := by
    apply card_pair
    exact (child_ne_root _ _).symm
  have sub : ({root 1, child false (root 0)} : Finset (Node 1)) ⊆ D.bag i := by
    intro v hm
    exact (mem_insert.mp hm).elim (fun e => e.symm ▸ hu) (fun h => (mem_singleton.mp h).symm ▸ hv)
  have impossible := (card_le_card sub).trans (width i)
  omega

/-- Every complete binary tree has width at least the ceiling of half its height. -/
theorem lower_pathwidth (h : ℕ) : (h + 1) / 2 ≤ pathwidth (tree h) := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    cases h with
    | zero => simp
    | succ h =>
      cases h with
      | zero => exact one_width_lower
      | succ h =>
        have old := ih h (by omega)
        have raise := width_rises_two h
        change (h + 2 + 1) / 2 ≤ pathwidth (tree (h + 2))
        omega

end DoubleTreeMinors.Binary
