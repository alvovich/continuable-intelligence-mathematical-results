import DoubleTreeMinors.Cover

/-! # Exact side buffer on the original graph -/

namespace DoubleTreeMinors

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem growth_insert {S T : Finset V} (hs : S ⊆ T) (hc : (T \ S).card = 1) :
    ∃ v ∉ S, T = insert v S := by
  obtain ⟨v, hv⟩ := card_eq_one.mp hc
  have h := mem_sdiff.mp (show v ∈ T \ S by rw [hv]; simp)
  refine ⟨v, h.2, subset_antisymm ?_ (insert_subset h.1 hs)⟩
  intro u hu
  by_cases hen : u ∈ S
  · exact mem_insert_of_mem hen
  · have d := mem_sdiff.mpr ⟨hu, hen⟩
    rw [hv, mem_singleton] at d
    exact mem_insert.mpr (Or.inl d)

omit [Fintype V] in
private theorem trail_list {f : Finset V → ℕ} {w : ℕ} {A B : Finset V} {l : List (Finset V)}
    (p : Crusade.Trail (Crusade.Growing f w) A l B) (hA : f A ≤ w) :
    ∃ xs : List V, xs.Nodup ∧ Disjoint A xs.toFinset ∧ A ∪ xs.toFinset = B ∧
      ∀ i, f (A ∪ (xs.take i).toFinset) ≤ w := by
  induction p with
  | done A => exact ⟨[], by simp [hA]⟩
  | @next A M B l s tail ih =>
    obtain ⟨v, fresh, he⟩ := growth_insert s.1 s.2.1
    obtain ⟨xs, hd, hdis, heq, hwidth⟩ := ih s.2.2
    rw [he] at hdis heq hwidth
    refine ⟨v :: xs, List.nodup_cons.mpr ⟨?_, hd⟩, ?_, ?_, ?_⟩
    · exact fun hv => (disjoint_left.mp hdis) (mem_insert_self _ _) (List.mem_toFinset.mpr hv)
    · simp only [List.toFinset_cons, disjoint_left, mem_insert]
      rintro u hu (rfl | huo)
      · exact fresh hu
      · exact disjoint_left.mp hdis (mem_insert_of_mem hu) huo
    · simpa only [List.toFinset_cons, union_insert, insert_union] using heq
    · intro i
      cases i with
      | zero => simpa using hA
      | succ i =>
        simpa only [List.take_succ_cons, List.toFinset_cons, union_insert, insert_union]
          using hwidth i

private theorem initialVertices_of_list (xs : List V) (hd : xs.Nodup)
    (hall : xs.toFinset = univ) :
    ∃ e : Layout V, ∀ i, initialVertices e i = (xs.take i).toFinset := by
  classical
  have hn : xs.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hd, hall, card_univ]
  have hs : Function.Surjective xs.get := by
    intro v
    refine List.get_of_mem (List.mem_toFinset.mp ?_)
    rw [hall]
    exact mem_univ _
  let fromList : Fin xs.length ≃ V := Equiv.ofBijective xs.get ⟨hd.injective_get, hs⟩
  let e : Layout V := fromList.symm.trans (Fin.castOrderIso hn).toEquiv
  have index (v : V) : (e v).val = (fromList.symm v).val := rfl
  refine ⟨e, fun i => ?_⟩
  ext v
  rw [mem_prefix, index, List.mem_toFinset, List.mem_iff_getElem]
  constructor
  · intro ht
    let j := fromList.symm v
    have hsub : j.val < (xs.take i).length := by
      rw [List.length_take]
      exact Nat.lt_min.mpr ⟨ht, j.isLt⟩
    refine ⟨j.val, hsub, ?_⟩
    rw [List.getElem_take]
    exact fromList.apply_symm_apply v
  · rintro ⟨j, hj, he⟩
    rw [List.getElem_take] at he
    have hit : j < i ∧ j < xs.length := by
      simpa only [List.length_take, Nat.lt_min] using hj
    have eq : fromList.symm v = (⟨j, hit.2⟩ : Fin xs.length) :=
      (fromList.symm_apply_eq).mpr he.symm
    rw [eq]
    exact hit.1

private theorem boundary_empty (G : SimpleGraph V) : boundary G ∅ = ∅ := by
  ext v
  simp [boundary]

omit [DecidableEq V] in
private theorem neighbors_empty (G : SimpleGraph V) : oppositeNeighbors G ∅ = ∅ := by
  ext v
  simp

omit [DecidableEq V] in
private theorem neighbors_univ (G : SimpleGraph V) : oppositeNeighbors G univ = univ := by
  exact eq_univ_of_forall fun v =>
    (mem_oppositeNeighbors G univ v).mpr ⟨v, mem_univ v, matching_adj v false⟩

omit [DecidableEq V] in
private theorem initialVertices_zero (e : Layout V) : initialVertices e 0 = ∅ := by
  ext v
  simp

omit [DecidableEq V] in
private theorem initialVertices_all (e : Layout V) :
    initialVertices e (Fintype.card V) = univ := by
  exact eq_univ_of_forall fun v => (mem_prefix e _ v).mpr (e v).isLt

private theorem initialVertices_insert (e : Layout V) {i : ℕ} (hi : i < Fintype.card V) :
    initialVertices e (i + 1) = insert (e.symm ⟨i, hi⟩) (initialVertices e i) := by
  ext v
  simp only [mem_prefix, mem_insert, e.eq_symm_apply]
  constructor
  · intro h
    by_cases he : (e v).val = i
    · exact Or.inl (Fin.ext he)
    · exact Or.inr (by omega)
  · rintro (h | h)
    · have hv := congrArg Fin.val h
      change (e v).val = i at hv
      omega
    · omega

private theorem layerSet_endpoints (G : SimpleGraph V) :
    layerSet ∅ (oppositeNeighbors G ∅) = side false ∧
      layerSet univ (oppositeNeighbors G univ) = side true := by
  rw [neighbors_empty, neighbors_univ]
  exact ⟨by simp [layerSet, side], by simp [layerSet, side]⟩

omit [DecidableEq V] in
private theorem width_to_cover {G : SimpleGraph V} {w : ℕ} (h : HasPathwidthAtMost G w) :
    SupportReachability.Reach (doubleCovers G) (Fintype.card V + (w + 1))
      (side false) (side true) := by
  classical
  obtain ⟨e, he⟩ := (width_iff_external_boundary G w).mp h
  let coverAt (i : ℕ) :=
    layerSet (initialVertices e i) (oppositeNeighbors G (initialVertices e i))
  have first : coverAt 0 = side false := by
    simpa only [coverAt, initialVertices_zero] using (layerSet_endpoints G).1
  have last : coverAt (Fintype.card V) = side true := by
    simpa only [coverAt, initialVertices_all] using (layerSet_endpoints G).2
  have r : ∀ i ≤ Fintype.card V, SupportReachability.Reach (doubleCovers G)
      (Fintype.card V + (w + 1)) (side false) (coverAt i) := by
    intro i hi
    induction i with
    | zero =>
      have c : (side (V := V) false).card = Fintype.card V := by simp [side]
      rw [← first] at c
      have cover : coverAt 0 ∈ doubleCovers G := layerSet_cover Subset.rfl
      rw [← first]
      exact ⟨cover, by omega, .refl⟩
    | succ i ih =>
      have hit := Nat.lt_of_succ_le hi
      have fresh : e.symm (⟨i, hit⟩ : Fin (Fintype.card V)) ∉ initialVertices e i := by simp
      have hEq := initialVertices_insert e hit
      have bound := he (i + 1)
      rw [hEq] at bound
      apply SupportReachability.reach_trans (ih hit.le)
      simpa only [coverAt, hEq] using (transfer_route (G := G) fresh bound)
  rw [← last]
  exact r _ le_rfl

omit [DecidableEq V] in
private theorem cover_to_width {G : SimpleGraph V} {w : ℕ}
    (h : SupportReachability.Reach (doubleCovers G) (Fintype.card V + (w + 1))
      (side false) (side true)) : HasPathwidthAtMost G w := by
  classical
  obtain ⟨l, p⟩ := Crusade.growing_of_crusade (boundary_submodular G) (cover_route_crusade h)
  obtain ⟨xs, hd, _, hall, hw⟩ := trail_list p (by simp [boundary_empty])
  rw [empty_union] at hall
  obtain ⟨e, eq⟩ := initialVertices_of_list xs hd hall
  exact (width_iff_external_boundary G w).mpr
    ⟨e, fun i => by simpa only [eq, empty_union] using hw i⟩

omit [DecidableEq V] in
/-- Arbitrary TAR cover routes between the two sides have exactly the pathwidth threshold. -/
theorem cover_route_iff_pathwidth (G : SimpleGraph V) (w : ℕ) :
    SupportReachability.Reach (doubleCovers G) (Fintype.card V + (w + 1))
      (side false) (side true) ↔ HasPathwidthAtMost G w :=
  ⟨cover_to_width, width_to_cover⟩

end DoubleTreeMinors
