import Mathlib

set_option autoImplicit false

/-!
# The theorems of Rado and Rado-Horn for vectors

`rado` is Rado's theorem on independent transversals for vectors over a field: finite sets `A i` of
vectors have a linearly independent system of representatives if and only if the union of any `k`
of these sets spans a space of dimension at least `k`. `radoHorn` is the theorem of Rado and Horn:
a finite family of vectors is a union of `r` linearly independent families if and only if any
subfamily `F` satisfies `card F ≤ r * dim span F`. Only the nontrivial implications are proved.
-/

namespace TwoPaving

open Module Submodule

variable {K V ι α : Type*} [Field K] [AddCommGroup V] [Module K V]

section Rado

variable [DecidableEq α]

/-- The dimension of the span of the vectors with labels in the sets `A i`, `i ∈ F`. -/
noncomputable def unionRank (K : Type*) {V ι α : Type*} [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq α] (f : α → V) (A : ι → Finset α) (F : Finset ι) : ℕ :=
  finrank K (span K (f '' (F.biUnion A : Finset α)))

lemma exists_erase [DecidableEq ι] [FiniteDimensional K V] (f : α → V) (A : ι → Finset α)
    (hA : ∀ F, F.card ≤ unionRank K f A F) {i : ι} {x y : α} (hx : x ∈ A i) (hy : y ∈ A i)
    (hxy : x ≠ y) :
    ∃ z ∈ A i, ∀ F, F.card ≤ unionRank K f (Function.update A i ((A i).erase z)) F := by
  by_contra! hcon
  obtain ⟨F, hF⟩ := hcon x hx
  obtain ⟨G, hG⟩ := hcon y hy
  have key : ∀ (z : α) (H : Finset ι),
      unionRank K f (Function.update A i ((A i).erase z)) H < H.card → i ∈ H ∧
      span K (f '' ((H.erase i).biUnion A : Finset α)) ⊔ span K (f '' ((A i).erase z : Finset α)) =
        span K (f '' (H.biUnion (Function.update A i ((A i).erase z)) : Finset α)) := by
    intro z H hH
    have hi : i ∈ H := by
      by_contra hi
      have : H.biUnion (Function.update A i ((A i).erase z)) = H.biUnion A :=
        Finset.biUnion_congr rfl fun j hj => by
          rw [Function.update_of_ne]
          rintro rfl
          exact hi hj
      rw [unionRank, this] at hH
      exact absurd (hA H) (not_le.mpr hH)
    refine ⟨hi, ?_⟩
    have : H.biUnion (Function.update A i ((A i).erase z)) =
        (H.erase i).biUnion A ∪ (A i).erase z := by
      conv_lhs => rw [← Finset.insert_erase hi]
      rw [Finset.biUnion_insert, Function.update_self, Finset.union_comm]
      congr 1
      exact Finset.biUnion_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [this, Finset.coe_union, Set.image_union, span_union]
  obtain ⟨hiF, hF'⟩ := key x F hF
  obtain ⟨hiG, hG'⟩ := key y G hG
  rw [unionRank, ← hF'] at hF
  rw [unionRank, ← hG'] at hG
  set P := span K (f '' ((F.erase i).biUnion A : Finset α)) ⊔
    span K (f '' ((A i).erase x : Finset α)) with hP
  set Q := span K (f '' ((G.erase i).biUnion A : Finset α)) ⊔
    span K (f '' ((A i).erase y : Finset α)) with hQ
  have hsum := finrank_sup_add_finrank_inf_eq P Q
  have h1 : (insert i (F.erase i ∪ G.erase i)).card ≤ finrank K (P ⊔ Q : Submodule K V) := by
    refine (hA _).trans (finrank_mono (span_le.mpr ?_))
    rintro _ ⟨a, ha, rfl⟩
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_union] at ha
    obtain ⟨j, hj, ha⟩ := ha
    rcases hj with rfl | hj | hj
    · by_cases hax : a = x
      · refine mem_sup_right (mem_sup_right (subset_span ⟨a, ?_, rfl⟩))
        rw [hax]
        exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxy, hx⟩)
      · refine mem_sup_left (mem_sup_right (subset_span ⟨a, ?_, rfl⟩))
        simp [ha, hax]
    · refine mem_sup_left (mem_sup_left (subset_span ⟨a, ?_, rfl⟩))
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, hj, ha⟩)
    · refine mem_sup_right (mem_sup_left (subset_span ⟨a, ?_, rfl⟩))
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, hj, ha⟩)
  have h2 : (F.erase i ∩ G.erase i).card ≤ finrank K (P ⊓ Q : Submodule K V) := by
    refine (hA _).trans (finrank_mono (le_inf ?_ ?_))
    · refine le_sup_of_le_left (span_mono (Set.image_mono ?_))
      exact Finset.coe_subset.mpr (Finset.biUnion_subset_biUnion_of_subset_left _
        Finset.inter_subset_left)
    · refine le_sup_of_le_left (span_mono (Set.image_mono ?_))
      exact Finset.coe_subset.mpr (Finset.biUnion_subset_biUnion_of_subset_left _
        Finset.inter_subset_right)
  rw [Finset.card_insert_of_notMem (by simp)] at h1
  have h3 := Finset.card_union_add_card_inter (F.erase i) (G.erase i)
  have h4 := Finset.card_erase_add_one hiF
  have h5 := Finset.card_erase_add_one hiG
  omega

/-- Rado's theorem: a linearly independent transversal of finitely many finite sets of vectors. -/
theorem rado [Finite ι] [FiniteDimensional K V] (f : α → V) (A : ι → Finset α)
    (hA : ∀ F, F.card ≤ unionRank K f A F) :
    ∃ t : ι → α, (∀ i, t i ∈ A i) ∧ LinearIndependent K fun i => f (t i) := by
  classical
  have := Fintype.ofFinite ι
  induction hN : ∑ i, (A i).card using Nat.strong_induction_on generalizing A with
  | _ N ih =>
    by_cases h : ∃ i, ∃ x ∈ A i, ∃ y ∈ A i, x ≠ y
    · obtain ⟨i, x, hx, y, hy, hxy⟩ := h
      obtain ⟨z, hz, hz'⟩ := exists_erase f A hA hx hy hxy
      obtain ⟨t, ht, hind⟩ := ih _ (by
        rw [← hN]
        refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
        · by_cases hj : j = i
          · subst hj
            simpa using Finset.card_le_card (Finset.erase_subset z (A j))
          · rw [Function.update_of_ne hj]
        · simpa using Finset.card_erase_lt_of_mem hz) _ hz' rfl
      refine ⟨t, fun j => ?_, hind⟩
      by_cases hj : j = i
      · subst hj
        have := ht j
        rw [Function.update_self] at this
        exact Finset.mem_of_mem_erase this
      · have := ht j
        rwa [Function.update_of_ne hj] at this
    · push Not at h
      have hne : ∀ i, (A i).Nonempty := by
        intro i
        by_contra hi
        have := hA {i}
        rw [Finset.not_nonempty_iff_eq_empty] at hi
        simp [unionRank, hi] at this
      choose t ht using hne
      refine ⟨t, ht, linearIndependent_iff_card_le_finrank_span.mpr ?_⟩
      have h1 := hA Finset.univ
      rw [unionRank, Finset.card_univ] at h1
      refine h1.trans (finrank_mono (span_mono ?_))
      rintro _ ⟨a, ha, rfl⟩
      simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe] at ha
      obtain ⟨i, -, ha⟩ := ha
      exact ⟨i, by rw [h i a ha (t i) (ht i)]⟩

end Rado

/-- The theorem of Rado and Horn: a finite family of vectors in which any subfamily `F` satisfies
`card F ≤ r * dim span F` can be coloured with `r` colours such that the vectors of every colour
are linearly independent. -/
theorem radoHorn [Finite ι] [FiniteDimensional K V] (r : ℕ) (v : ι → V)
    (hv : ∀ F : Finset ι, F.card ≤ r * finrank K (span K (v '' F))) :
    ∃ t : ι → Fin r, ∀ c, LinearIndependent K fun i : {i // t i = c} => v i := by
  classical
  let f : Fin r × ι → Fin r → V := fun p => Pi.single p.1 (v p.2)
  have hA : ∀ F : Finset ι,
      F.card ≤ unionRank K f (fun i => Finset.univ ×ˢ ({i} : Finset ι)) F := by
    intro F
    refine (hv F).trans ?_
    obtain ⟨B, hBF, hspan, hB⟩ := exists_linearIndependent K (v '' F)
    have : Fintype B := ((F.finite_toSet.image v).subset hBF).fintype
    have hcard : finrank K (span K (v '' F)) = Fintype.card B := by
      rw [← hspan, finrank_span_set_eq_card hB, Set.toFinset_card]
    have hli := Pi.linearIndependent_single (R := K) (fun (_ : Fin r) (b : B) => (b : V))
      fun _ => hB
    have h1 := finrank_span_eq_card hli
    rw [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      at h1
    rw [hcard, ← h1, unionRank]
    refine finrank_mono (span_mono ?_)
    rintro _ ⟨⟨c, b⟩, rfl⟩
    obtain ⟨i, hi, hib⟩ := hBF b.2
    refine ⟨(c, i), ?_, ?_⟩
    · simpa using hi
    · simp only [f, hib]
  obtain ⟨t, ht, hind⟩ := rado f _ hA
  have ht2 : ∀ i, (t i).2 = i := fun i => Finset.mem_singleton.mp (Finset.mem_product.mp (ht i)).2
  refine ⟨fun i => (t i).1, fun c => ?_⟩
  refine LinearIndependent.of_comp (LinearMap.single K (fun _ : Fin r => V) c) ?_
  have h2 := hind.comp (fun i : {i // (t i).1 = c} => (i : ι)) Subtype.val_injective
  have h3 : (fun i : {i // (t i).1 = c} => f (t i)) =
      LinearMap.single K (fun _ : Fin r => V) c ∘ fun i : {i // (t i).1 = c} => v i := by
    funext i
    simp [f, ht2, i.2]
  rw [← h3]
  exact h2

end TwoPaving
