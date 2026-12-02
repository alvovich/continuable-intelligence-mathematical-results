import SparseMomentExtension.LexRestriction

/-!
# A lexicographic prefix without a common zero contains the whole column
-/

open Finset

namespace SparseMomentExtension

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

private theorem eq_pure_of_other_exponents_zero (x : κ → ℕ) (t : κ)
    (hzero : ∀ j, j ≠ t → x j = 0) :
    x = Pi.single t (∑ j, x j) := by
  classical
  have he : (∑ j, x j) = x t := by
    rw [Finset.sum_eq_single t]
    · exact fun j _ hj ↦ hzero j hj
    · simp
  ext j
  by_cases hj : j = t <;> simp [he, hj, hzero]

private theorem terminal_pure_least (a x : κ → ℕ) (t : κ) (ht : ∀ j, j ≤ t)
    (ha : a = Pi.single t (∑ j, a j)) (hx : (∑ j, x j) = ∑ j, a j) :
    IsLexPrefix a x := by
  classical
  by_cases hzero : ∀ j, j ≠ t → x j = 0
  · exact Or.inl ((eq_pure_of_other_exponents_zero x t hzero).trans (hx ▸ ha.symm))
  · push Not at hzero
    obtain ⟨j, hjt, hj⟩ := hzero
    let S := Finset.univ.filter (fun j ↦ j ≠ t ∧ x j ≠ 0)
    have hS : S.Nonempty := ⟨j, by simp [S, hjt, hj]⟩
    let k := S.min' hS
    have hk : k ≠ t ∧ x k ≠ 0 := by
      simpa [S] using Finset.min'_mem S hS
    refine Or.inr ⟨k, ?_, ?_, hx⟩
    · intro i hi
      have hit : i ≠ t := fun h ↦ (not_lt_of_ge (ht k)) (h ▸ hi)
      have hxzero : x i = 0 := by
        by_contra! h
        have hmi : i ∈ S := by simp [S, hit, h]
        exact (not_lt_of_ge (Finset.min'_le S i hmi)) hi
      rw [congrFun ha i, hxzero]
      simp [hit]
    · rw [congrFun ha k]
      simpa [hk.1] using Nat.pos_of_ne_zero hk.2

private theorem cutoff_eq_terminal_pure_of_mem (a : κ → ℕ) (t : κ)
    (ht : ∀ j, j ≤ t) (h : IsLexPrefix a (Pi.single t (∑ j, a j))) :
    a = Pi.single t (∑ j, a j) := by
  classical
  rcases h with he | ⟨k, hprefix, hk, _⟩
  · exact he.symm
  · have hkt : k = t := by
      by_contra! ht'
      simp [ht'] at hk
    subst k
    have ha0 : ∀ j, j ≠ t → a j = 0 := by
      intro j hj
      have hl : j < t := lt_of_le_of_ne (ht j) hj
      simpa [hj] using (hprefix j hl).symm
    exact eq_pure_of_other_exponents_zero a t ha0

/-- If the retained prefix has no simultaneous zero on the unit sphere, it contains
every degree monomial. Testing just the last coordinate axis detects omission. -/
theorem all_degree_of_no_common_zero (a : κ → ℕ) (hdegree : 0 < ∑ j, a j)
    (hno : ∀ x : κ → ℝ, (∑ j, x j ^ 2) = 1 →
      ∃ i : PrefixExponent a, evalPowers (lexExponents a) x i ≠ 0) :
    ∀ y : κ → ℕ, (∑ j, y j) = ∑ j, a j → IsLexPrefix a y := by
  classical
  have hn : Finset.univ.Nonempty (α := κ) := by
    by_contra h
    have hz : Finset.univ = (∅ : Finset κ) := Finset.not_nonempty_iff_eq_empty.mp h
    simp [hz] at hdegree
  let t := Finset.univ.max' hn
  have ht (j : κ) : j ≤ t := Finset.le_max' _ _ (Finset.mem_univ j)
  let x : κ → ℝ := Pi.single t 1
  have hunit : (∑ j, x j ^ 2) = 1 := by
    rw [Finset.sum_eq_single t]
    · simp [x]
    · intro j _ hj
      simp [x, hj]
    · simp
  obtain ⟨i, hi⟩ := hno x hunit
  have hzero (j : κ) (hjt : j ≠ t) : i.val j = 0 := by
    by_contra! he
    change (∏ k, x k ^ i.val k) ≠ 0 at hi
    apply hi
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [x, hjt, zero_pow he])
  have hpure := eq_pure_of_other_exponents_zero i.val t hzero
  rw [prefix_degree i.property] at hpure
  have hmem : IsLexPrefix a (Pi.single t (∑ j, a j)) := hpure ▸ i.property
  exact fun y hy ↦ terminal_pure_least a y t ht (cutoff_eq_terminal_pure_of_mem a t ht hmem) hy

omit [Fintype κ] [LinearOrder κ] in
theorem allocate_degree (s : Finset κ) (α : κ → ℕ) (m : ℕ)
    (hm : m ≤ ∑ i ∈ s, α i) :
    ∃ β : κ → ℕ, (∀ i, β i ≤ α i) ∧ (∀ i ∉ s, β i = 0) ∧
      (∑ i ∈ s, β i) = m := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    have hm0 : m = 0 := by simpa using Nat.eq_zero_of_le_zero (by simpa using hm)
    exact ⟨0, by simp, by simp, by simp [hm0]⟩
  | @insert i s hi ih =>
    let mi := min (α i) m
    have hrest : m - mi ≤ ∑ j ∈ s, α j := by
      rw [Finset.sum_insert hi] at hm
      dsimp [mi]
      omega
    obtain ⟨q, hqa, hqs, hq⟩ := ih (m - mi) hrest
    let β j := if j = i then mi else q j
    refine ⟨β, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        simp [β, mi]
      · simpa [β, hj] using hqa j
    · intro j hj
      have hj' : j ≠ i ∧ j ∉ s := by simpa [Finset.mem_insert] using hj
      simp [β, hj'.1, hqs j hj'.2]
    · have hsum : (∑ j ∈ s, β j) = ∑ j ∈ s, q j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hne : j ≠ i := fun he ↦ hi (he ▸ hj)
        simp [β, hne]
      rw [Finset.sum_insert hi, hsum, hq]
      simp only [β, if_pos rfl]
      exact Nat.add_sub_of_le (min_le_right _ _)

/-- Every monomial of degree 2d splits into a product of two degree-d monomials.
In a full prefix this identifies every full coordinate as a retained product. -/
theorem all_products_of_all_degree (a : κ → ℕ)
    (hall : ∀ y : κ → ℕ, (∑ j, y j) = ∑ j, a j → IsLexPrefix a y) :
    ∀ i : FormExponent κ (doubledDegree a), IsRetainedProduct a i := by
  intro i
  let α : κ → ℕ := i.val
  let d := ∑ j, a j
  have hsum : (∑ j, α j) = d + d := (Finsupp.degree_eq_sum _).symm.trans i.property
  obtain ⟨β, hb, _, hβ⟩ := allocate_degree Finset.univ α d (by omega)
  let γ j := α j - β j
  have he (j : κ) : β j + γ j = α j := Nat.add_sub_of_le (hb j)
  have hγ : (∑ j, γ j) = d := by
    have hy : (∑ j, β j) + ∑ j, γ j = ∑ j, α j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ ↦ he j)
    omega
  refine ⟨⟨β, hall β hβ⟩, ⟨γ, hall γ hγ⟩, ?_⟩
  apply Finsupp.equivFunOnFinite.injective
  change α = ((Finsupp.equivFunOnFinite.symm β : κ →₀ ℕ) : κ → ℕ) +
    ((Finsupp.equivFunOnFinite.symm γ : κ →₀ ℕ) : κ → ℕ)
  rw [show ((Finsupp.equivFunOnFinite.symm β : κ →₀ ℕ) : κ → ℕ) = β from
    Finsupp.equivFunOnFinite.apply_symm_apply _,
    show ((Finsupp.equivFunOnFinite.symm γ : κ →₀ ℕ) : κ → ℕ) = γ from
    Finsupp.equivFunOnFinite.apply_symm_apply _]
  exact funext (fun j ↦ (he j).symm)

set_option maxHeartbeats 800000 in
-- Elaboration expands the coefficient maps and their dual pairings.
/-- If the retained column has no common unit-sphere zero, the two restrictions
are the same sets. This follows because every full degree product is then retained. -/
theorem lex_sparse_restriction_eq_of_no_common_zero (a : κ → ℕ)
    [Fintype (FormExponent κ (doubledDegree a))] [Fintype (ProductExponent a)]
    [Fintype (LexMonomialIndex a)] (hdegree : 0 < ∑ j, a j)
    (hno : ∀ x : κ → ℝ, (∑ j, x j ^ 2) = 1 →
      ∃ i : PrefixExponent a, evalPowers (lexExponents a) x i ≠ 0) :
    sparseMomentImage a = sparseProjectiveImage a := by
  have hall := all_products_of_all_degree a (all_degree_of_no_common_zero a hdegree hno)
  have hCP : fullProjectiveGram a = (fullNonnegative a : Set (FormCoords κ (doubledDegree a))) := by
    refine subset_antisymm (fullProjectiveGram_subset_fullNonnegative a hdegree) ?_
    intro f hf
    let y : ProductCoords a := fun i ↦ f i.val
    have hy : insertProductCoords a y = f := by
      ext i
      simp [insertProductCoords, y, hall i]
    have hsp : fullPolynomial a f ∈ retainedSpan (lexMonomial a) (lexRetained a) := by
      rw [← hy]
      change polynomialOf _ (insertProductCoords a y) ∈ _
      rw [polynomial_insertProductCoords, ← productCoords_range]
      exact ⟨y, rfl⟩
    have hP : fullPolynomial a f ∈ nonnegativeHomogeneousForm κ (doubledDegree a) ∩
        (retainedSpan (lexMonomial a) (lexRetained a) : Set (MvPolynomial κ ℝ)) :=
      ⟨(mem_fullNonnegative a f).mp hf, hsp⟩
    exact ((Set.ext_iff.mp (lex_exact_projective_section a hdegree) _).mpr hP).1
  unfold sparseMomentImage sparseProjectiveImage
  rw [hCP]

end SparseMomentExtension
