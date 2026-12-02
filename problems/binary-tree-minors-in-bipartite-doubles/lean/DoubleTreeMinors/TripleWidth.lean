import DoubleTreeMinors.BagComposition

/-! # Three disjoint embedded pieces force a larger pathwidth -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors

variable {V X : Type*} {G : SimpleGraph V} {H : SimpleGraph X}

namespace PathBags

variable {I : Type*} [LinearOrder I] [Fintype X]

/-- Restrict ambient bags to the actual preimages of an induced embedding. -/
noncomputable def pullEmbedding (D : PathBags (I := I) G) (f : H ↪g G) :
    PathBags (I := I) H := by
  classical
  let bag (i : I) := univ.filter fun x => f x ∈ D.bag i
  have memBag (i : I) (x : X) : x ∈ bag i ↔ f x ∈ D.bag i := by simp [bag]
  exact {
    bag := bag
    covers := fun x => by
      obtain ⟨i, hi⟩ := D.covers (f x)
      exact ⟨i, (memBag _ _).mpr hi⟩
    edge := fun edge => by
      obtain ⟨i, hi, hj⟩ := D.edge (f.map_rel_iff.mpr edge)
      exact ⟨i, (memBag _ _).mpr hi, (memBag _ _).mpr hj⟩
    interval := fun hij hjk hi hk =>
      (memBag _ _).mpr (D.interval hij hjk ((memBag _ _).mp hi) ((memBag _ _).mp hk)) }

@[simp] theorem mem_pullEmbedding (D : PathBags (I := I) G) (f : H ↪g G) (i : I) (x : X) :
    x ∈ (D.pullEmbedding f).bag i ↔ f x ∈ D.bag i := by
  classical
  simp [pullEmbedding]

end PathBags

theorem PathBags.path_hits_bag {I : Type*} [LinearOrder I] (D : PathBags (I := I) G)
    {a b : V} (p : G.Walk a b) {i j k : I} (hij : i ≤ j) (hjk : j ≤ k)
    (hi : a ∈ D.bag i) (hk : b ∈ D.bag k) : ∃ v ∈ p.support, v ∈ D.bag j := by
  induction p generalizing i with
  | nil => exact ⟨_, start_mem_support _, D.interval hij hjk hi hk⟩
  | @cons u v b e q ih =>
    obtain ⟨r, hu, hv⟩ := D.edge e
    by_cases hr : j ≤ r
    · exact ⟨u, Walk.start_mem_support _, D.interval hij hr hi hu⟩
    · obtain ⟨x, hx, hmem⟩ := ih (le_of_not_ge hr) hv hk
      exact ⟨x, List.mem_cons_of_mem _ hx, hmem⟩

private theorem sort_three {l : ℕ} (e : Fin 3 → Fin l) (inj : Function.Injective e) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ e i < e j ∧ e j < e k := by
  have n01 : e 0 ≠ e 1 := inj.ne (by decide)
  have n12 : e 1 ≠ e 2 := inj.ne (by decide)
  have n02 : e 0 ≠ e 2 := inj.ne (by decide)
  rcases lt_or_gt_of_ne n01 with a | a <;> rcases lt_or_gt_of_ne n12 with b | b
  · exact ⟨0, 1, 2, by decide, by decide, by decide, a, b⟩
  · rcases lt_or_gt_of_ne n02 with h | h
    · exact ⟨0, 2, 1, by decide, by decide, by decide, h, b⟩
    · exact ⟨2, 0, 1, by decide, by decide, by decide, h, a⟩
  · rcases lt_or_gt_of_ne n02 with h | h
    · exact ⟨1, 0, 2, by decide, by decide, by decide, a, h⟩
    · exact ⟨1, 2, 0, by decide, by decide, by decide, b, h⟩
  · exact ⟨2, 1, 0, by decide, by decide, by decide, b, a⟩

/-- Three disjoint copies of width at least k, with bypass paths, force width at least k+1. -/
theorem three_copies_raise_width [Fintype V] [Fintype X] [Nonempty X] {k : ℕ}
    (f : Fin 3 → H ↪g G) (wide : k ≤ pathwidth H)
    (separate : ∀ i j, i ≠ j → Disjoint (Set.range (f i)) (Set.range (f j)))
    (bypass : ∀ i j r, i ≠ r → j ≠ r → ∀ a b : X,
      ∃ p : G.Walk (f i a) (f j b), ∀ v ∈ p.support, v ∉ Set.range (f r)) :
    k + 1 ≤ pathwidth G := by
  classical
  by_contra! hsmall
  have fit : HasPathwidthAtMost G k := (pathwidth_le_iff G k).mp (by omega)
  obtain ⟨l, D, cap⟩ := fit
  have saturated (i : Fin 3) :
      ∃ j, ∃ x : X, f i x ∈ D.bag j ∧ ∀ v ∈ D.bag j, v ∈ Set.range (f i) := by
    let P := D.pullEmbedding (f i)
    have existsBag : ∃ j, k + 1 ≤ (P.bag j).card := by
      by_contra! no
      by_cases zero : k = 0
      · let x := Classical.choice (inferInstance : Nonempty X)
        obtain ⟨j, hj⟩ := P.covers x
        have h := card_pos.mpr (show (P.bag j).Nonempty from ⟨x, hj⟩)
        have bad := no j
        omega
      · have smaller : HasPathwidthAtMost H (k - 1) := by
          refine ⟨l, P, fun j => ?_⟩
          have bad := no j
          omega
        have bad := (pathwidth_le_iff H (k - 1)).mpr smaller
        omega
    obtain ⟨j, good⟩ := existsBag
    have ee : (P.bag j).Nonempty := card_pos.mp ((Nat.zero_lt_succ k).trans_le good)
    obtain ⟨x, hx⟩ := ee
    have subset : (P.bag j).map (f i).toEmbedding ⊆ D.bag j := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
      exact (PathBags.mem_pullEmbedding _ _ _ _).mp hu
    have card_eq : (P.bag j).map (f i).toEmbedding = D.bag j := by
      apply eq_of_subset_of_card_le subset
      rw [card_map]
      exact (cap j).trans good
    refine ⟨j, x, (PathBags.mem_pullEmbedding _ _ _ _).mp hx, fun v hv => ?_⟩
    rw [← card_eq] at hv
    obtain ⟨u, _, eq⟩ := mem_map.mp hv
    exact ⟨u, eq⟩
  choose index pick seen belongs using saturated
  have inj : Function.Injective index := by
    intro i j eq
    by_contra ne
    have hx := seen i
    rw [eq] at hx
    exact Set.disjoint_left.mp (separate i j ne) ⟨pick i, rfl⟩ (belongs j _ hx)
  obtain ⟨i, j, m, nij, _, njm, order1, order2⟩ := sort_three index inj
  obtain ⟨p, path⟩ := bypass i m j nij njm.symm (pick i) (pick m)
  obtain ⟨v, hv, visits⟩ := D.path_hits_bag p order1.le order2.le (seen i) (seen m)
  exact path v hv (belongs j v visits)

end DoubleTreeMinors
