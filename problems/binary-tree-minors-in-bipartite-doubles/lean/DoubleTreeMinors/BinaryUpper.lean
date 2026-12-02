import DoubleTreeMinors.BinaryLower

/-! # Sharp upper pathwidth bound for the complete binary tree -/

open Finset SimpleGraph

namespace DoubleTreeMinors.Binary

private def RootEnded (h w : ℕ) : Prop :=
  ∃ n, ∃ D : PathBags (I := Fin (n + 1)) (tree h),
    (∀ i, (D.bag i).card ≤ w + 1) ∧ root h ∈ D.bag (Fin.last n)

private theorem root_ended_zero (w : ℕ) : RootEnded 0 w := by
  let : Subsingleton (Node 0) := inferInstanceAs (Subsingleton PUnit)
  let D : PathBags (I := Fin 1) (tree 0) :=
    { bag := fun _ => {root 0}
      covers := fun v => ⟨0, mem_singleton.mpr (Subsingleton.elim v (root 0))⟩
      edge := fun e => (e.ne (Subsingleton.elim _ _)).elim
      interval := fun _ _ h _ => h }
  exact ⟨0, D, fun _ => by simp [D], mem_singleton_self _⟩

private theorem root_ended_to_width {h w : ℕ} (d : RootEnded h w) :
    HasPathwidthAtMost (tree h) w := by
  obtain ⟨n, D, cap, _⟩ := d
  exact ⟨n + 1, D, cap⟩

private def childRegion (h : ℕ) (b : Bool) : Finset (Node (h + 1)) :=
  univ.map (childEmbedding (h := h) b).toEmbedding

private theorem mem_childRegion {h : ℕ} {b : Bool} {v : Node (h + 1)} :
    v ∈ childRegion h b ↔ ∃ x, child b x = v := by
  rw [childRegion, mem_map]
  simp only [mem_univ, true_and]
  rfl

private theorem child_memRegion {h : ℕ} {b : Bool} (x : Node h) :
    child b x ∈ childRegion h b :=
  mem_childRegion.mpr ⟨x, rfl⟩

private theorem root_notRegion (h : ℕ) (b : Bool) : root (h + 1) ∉ childRegion h b := by
  intro he
  obtain ⟨x, hx⟩ := mem_childRegion.mp he
  exact child_ne_root b x hx

private def extendedRegion (h : ℕ) (b : Bool) : Finset (Node (h + 1)) :=
  insert (root (h + 1)) (childRegion h b)

private theorem meet_regions {h : ℕ} {v : Node (h + 1)}
    (left : v ∈ extendedRegion h false) (right : v ∈ extendedRegion h true) :
    v = root (h + 1) := by
  rcases mem_insert.mp left with rfl | hLeft
  · rfl
  rcases mem_insert.mp right with rfl | hRight
  · rfl
  obtain ⟨u, hu⟩ := mem_childRegion.mp hLeft
  obtain ⟨w, hw⟩ := mem_childRegion.mp hRight
  exact (Bool.false_ne_true (child_inj.mp (hu.trans hw.symm)).1).elim

private theorem region_partition (h : ℕ) :
    extendedRegion h false ∪ extendedRegion h true = univ := by
  apply eq_univ_of_forall
  intro v
  rcases v with _ | ⟨b, v⟩
  · exact mem_union_left _ (mem_insert_self _ _)
  · cases b
    · exact mem_union_left _ (mem_insert_of_mem (child_memRegion v))
    · exact mem_union_right _ (mem_insert_of_mem (child_memRegion v))

private theorem edges_separate {h : ℕ} {v u : Node (h + 1)}
    (e : (tree (h + 1)).Adj u v) :
    u ∈ extendedRegion h false ∧ v ∈ extendedRegion h false ∨
      u ∈ extendedRegion h true ∧ v ∈ extendedRegion h true := by
  rcases u with _ | ⟨i, u⟩ <;> rcases v with _ | ⟨j, v⟩
  · exact (e.ne rfl).elim
  · cases j
    · exact Or.inl ⟨mem_insert_self _ _, mem_insert_of_mem (child_memRegion v)⟩
    · exact Or.inr ⟨mem_insert_self _ _, mem_insert_of_mem (child_memRegion v)⟩
  · cases i
    · exact Or.inl ⟨mem_insert_of_mem (child_memRegion u), mem_insert_self _ _⟩
    · exact Or.inr ⟨mem_insert_of_mem (child_memRegion u), mem_insert_self _ _⟩
  · have eq := (adj_child_child.mp (show
      (tree (h + 1)).Adj (child i u) (child j v) from e)).1
    subst j
    cases i
    · exact Or.inl ⟨mem_insert_of_mem (child_memRegion u), mem_insert_of_mem (child_memRegion v)⟩
    · exact Or.inr ⟨mem_insert_of_mem (child_memRegion u), mem_insert_of_mem (child_memRegion v)⟩

/-- Add the top root after the lower root has appeared in the terminal bag. -/
private theorem attach_root {h w : ℕ} (b : Bool) (hcap : 1 ≤ w)
    (d : RootEnded h w) :
    ∃ n, ∃ D : RegionalBags (tree (h + 1)) (extendedRegion h b) (Fin (n + 1)),
      (∀ i, (D.bag i).card ≤ w + 1) ∧ root (h + 1) ∈ D.bag (Fin.last n) := by
  obtain ⟨n, bags, cap, last⟩ := d
  let D : RegionalBags (tree (h + 1)) (childRegion h b) (Fin (n + 1)) :=
    bags.mapRegion (childEmbedding (h := h) b)
  let A : Finset (Node (h + 1)) := {root (h + 1), child b (root h)}
  have old : childRegion h b ⊆ extendedRegion h b := subset_insert _ _
  have new : A ⊆ extendedRegion h b :=
    insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr
      (mem_insert_of_mem (child_memRegion (root h))))
  have covers (v : Node (h + 1)) (hm : v ∈ extendedRegion h b) :
      v ∈ childRegion h b ∨ v ∈ A := by
    rcases mem_insert.mp hm with rfl | hv
    · exact Or.inr (mem_insert_self _ _)
    · exact Or.inl hv
  have neighbor {v : Node (h + 1)} (mem : v ∈ extendedRegion h b)
      (edge : (tree (h + 1)).Adj (root (h + 1)) v) : v ∈ A := by
    rcases mem_insert.mp mem with rfl | inChild
    · exact (edge.ne rfl).elim
    · obtain ⟨x, rfl⟩ := mem_childRegion.mp inChild
      have eq := (adj_root_child b x).mp edge
      subst x
      exact mem_insert_of_mem (mem_singleton_self _)
  have edges {u v : Node (h + 1)} (hu : u ∈ extendedRegion h b) (hv : v ∈ extendedRegion h b)
      (edge : (tree (h + 1)).Adj u v) :
      u ∈ childRegion h b ∧ v ∈ childRegion h b ∨ u ∈ A ∧ v ∈ A := by
    by_cases eq : u = root (h + 1)
    · subst u
      exact Or.inr ⟨mem_insert_self _ _, neighbor hv edge⟩
    by_cases eq' : v = root (h + 1)
    · subst v
      exact Or.inr ⟨neighbor hu edge.symm, mem_insert_self _ _⟩
    exact Or.inl ⟨(mem_insert.mp hu).resolve_left eq, (mem_insert.mp hv).resolve_left eq'⟩
  have common (u : Node (h + 1)) (hu : u ∈ childRegion h b) (hm : u ∈ A) :
      u ∈ D.bag (Fin.last n) := by
    rcases mem_insert.mp hm with he | hm
    · exact (root_notRegion h b (he ▸ hu)).elim
    · obtain rfl := mem_singleton.mp hm
      exact mem_map.mpr ⟨root h, last, rfl⟩
  let E := D.appendLast A old new covers edges common
  refine ⟨n + 1, E, fun i => ?_, ?_⟩
  · by_cases hi : i.val < n + 1
    · rw [show E.bag i = D.bag ⟨i.val, hi⟩ from
        RegionalBags.appendLast_earlier _ _ _ _ _ _ _ _ hi]
      exact (card_map _).le.trans (cap _)
    · rw [show E.bag i = A from RegionalBags.appendLast_last _ _ _ _ _ _ _ _ hi]
      exact (card_insert_le _ _).trans (by simpa using (Nat.add_le_add_right hcap 1))
  · have h : E.bag (Fin.last (n + 1)) = A :=
      RegionalBags.appendLast_last _ _ _ _ _ _ _ _ (by simp [Fin.last])
    rw [h]
    exact mem_insert_self _ _

private def forget_region {h n : ℕ}
    (D : RegionalBags (tree (h + 1)) (extendedRegion h false ∪ extendedRegion h true)
      (Fin (n + 1))) : PathBags (I := Fin (n + 1)) (tree (h + 1)) where
  bag := D.bag
  covers := fun v => D.covers v (by rw [region_partition]; exact mem_univ _)
  edge := fun e => D.edge (by rw [region_partition]; exact mem_univ _)
    (by rw [region_partition]; exact mem_univ _) e
  interval := D.interval

private theorem widen_root_arm {h w : ℕ} (old : RootEnded h (w + 1))
    (small : HasPathwidthAtMost (tree h) w) : RootEnded (h + 1) (w + 1) := by
  obtain ⟨n, D, dcap, dend⟩ := attach_root false (Nat.succ_pos _) old
  obtain ⟨l, other, ocap⟩ := small
  cases l with
  | zero =>
    obtain ⟨i, _⟩ := other.covers (root h)
    exact i.elim0
  | succ m =>
    let E : RegionalBags (tree (h + 1)) (extendedRegion h true) (Fin (m + 1)) :=
      (other.mapRegion (childEmbedding (h := h) true)).addEverywhere (root (h + 1))
    have meet (v : Node (h + 1)) (hl : v ∈ extendedRegion h false)
        (hr : v ∈ extendedRegion h true) : v ∈ D.bag (Fin.last n) ∧ v ∈ E.bag 0 := by
      rw [meet_regions hl hr]
      exact ⟨dend, mem_insert_self _ _⟩
    let combined := D.concatenate E (fun _ _ => edges_separate) meet
    have ecap (i : Fin (m + 1)) : (E.bag i).card ≤ w + 2 := by
      refine (card_insert_le _ _).trans ?_
      change ((other.bag i).map (childEmbedding (h := h) true).toEmbedding).card + 1 ≤ w + 2
      rw [card_map]
      exact Nat.add_le_add_right (ocap i) 1
    refine ⟨n + m + 1, forget_region combined, fun i => ?_, ?_⟩
    · exact D.concatenate_width E (fun _ _ => edges_separate) meet dcap ecap i
    · change root (h + 1) ∈ combined.bag (Fin.last (n + m + 1))
      rw [show combined.bag (Fin.last (n + m + 1)) = E.bag (Fin.last m) from
        RegionalBags.concatenate_last _ _ _ _]
      exact mem_insert_self _ _

private theorem merge_root_arms {h w : ℕ} (positive : 1 ≤ w) (arms : RootEnded h w) :
    HasPathwidthAtMost (tree (h + 1)) w := by
  obtain ⟨n, D, dcap, dend⟩ := attach_root false positive arms
  obtain ⟨m, E, ecap, eend⟩ := attach_root true positive arms
  have meet (v : Node (h + 1)) (hl : v ∈ extendedRegion h false)
      (hr : v ∈ extendedRegion h true) : v ∈ D.bag (Fin.last n) ∧ v ∈ E.reverse.bag 0 := by
    rw [meet_regions hl hr]
    exact ⟨dend, by simpa [RegionalBags.reverse] using eend⟩
  let combined := D.concatenate E.reverse (fun _ _ => edges_separate) meet
  refine ⟨n + m + 2, forget_region combined, fun i => ?_⟩
  exact D.concatenate_width E.reverse (fun _ _ => edges_separate) meet dcap (fun j => ecap j.rev) i

/-- A diameter spine yields the ceiling of half the height as an upper width bound. -/
theorem upper_pathwidth (h : ℕ) : HasPathwidthAtMost (tree h) ((h + 1) / 2) := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    cases h with
    | zero => exact root_ended_to_width (root_ended_zero 0)
    | succ h =>
      cases h with
      | zero => exact merge_root_arms (by decide) (root_ended_zero 1)
      | succ h =>
        let w := (h + 1) / 2
        have rootBound : ∀ k ≤ h + 1, RootEnded k (w + 1) := by
          intro k hk
          induction k with
          | zero => exact root_ended_zero _
          | succ k prev =>
            have modest := ih k (by omega)
            have hWidth : (k + 1) / 2 ≤ w := by dsimp [w]; omega
            obtain ⟨l, D, cap⟩ := modest
            have small : HasPathwidthAtMost (tree k) w :=
              ⟨l, D, fun i => (cap i).trans (Nat.add_le_add_right hWidth _)⟩
            exact widen_root_arm (prev (by omega)) small
        have width := merge_root_arms (Nat.succ_pos _) (rootBound (h + 1) le_rfl)
        have eq : (h + 1 + 1 + 1) / 2 = w + 1 := by dsimp [w]; omega
        exact eq.symm ▸ width

/-- The exact pathwidth of the full binary tree at its edge-height. -/
theorem exact_pathwidth (h : ℕ) : pathwidth (tree h) = (h + 1) / 2 :=
  le_antisymm ((pathwidth_le_iff _ _).mpr (upper_pathwidth h)) (lower_pathwidth h)

end DoubleTreeMinors.Binary
