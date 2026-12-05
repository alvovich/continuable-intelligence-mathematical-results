import EightBound.Lattice

/-! # The roots supported on the nodes with the label zero

The products of two positive roots, the sum of two positive roots with the product `-1`, and the two
bounds for the sum of the squared products of the roots of a subsystem: the count of pairs
(`sum_pairs`) and the Cauchy-Schwarz inequality in the span of the subsystem (`rank_B`).
-/

set_option autoImplicit false

namespace EightBound

open Matrix

theorem cz_nonneg (l : Fin 120) (i : Fin 8) : 0 ≤ cz l i := Int.natCast_nonneg _

theorem ht_eq (l : Fin 120) : ht l = ∑ i, cz l i := by
  rw [Fin.sum_univ_eight]
  rfl

theorem cz_sig_eq (i : Fin 8) : cz (sig i) = Pi.single i 1 := by
  funext j
  rw [cz_sig, Pi.single_apply]

theorem B_sig (i : Fin 8) (y : Fin 8 → ℤ) : B (cz (sig i)) y = pr y i := by
  rw [cz_sig_eq, B_single]

theorem cz_perm_eq (i : Fin 8) (l : Fin 120) (hl : l ≠ sig i) :
    cz (perm i l) = refl i (cz l) := by
  rw [refl_cz, eps, if_neg hl, one_smul]

theorem ht_perm (i : Fin 8) (l : Fin 120) (hl : l ≠ sig i) :
    ht (perm i l) = ht l - lab l i := by
  rw [ht_eq, ht_eq]
  simp only [(cz_perm i l).resolve_left hl, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem B_refl_refl (i : Fin 8) (x y : Fin 8 → ℤ) : B (refl i x) (refl i y) = B x y := by
  rw [B_refl, refl_refl]

theorem refl_add (i : Fin 8) (x y : Fin 8 → ℤ) : refl i (x + y) = refl i x + refl i y := by
  rw [refl, refl, refl, pr, pr, pr, Matrix.mulVec_add, Pi.add_apply, add_smul]
  abel

theorem perm_inj {i : Fin 8} {l m : Fin 120} (h : perm i l = perm i m) : l = m := by
  rw [← perm_perm i l, h, perm_perm]

/-- A root has a positive product with a simple root. -/
theorem exists_lab (l : Fin 120) : ∃ i, 0 < lab l i := by
  by_contra h
  push Not at h
  have h1 := norm_root l
  have h2 : ∑ i, cz l i * lab l i ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (cz_nonneg l i) (h i)
  omega

theorem ht_pos (l : Fin 120) : 0 < ht l := by
  rw [ht_eq]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => cz_nonneg l i) fun h => ?_
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => cz_nonneg l i).1 h.symm
  have h2 := norm_root l
  rw [Finset.sum_eq_zero fun i hi => by rw [h1 i hi, zero_mul]] at h2
  omega

theorem B_values_aux : ∀ (n : ℕ) (l m : Fin 120), ht l ≤ n →
    l = m ∨ B (cz l) (cz m) = -1 ∨ B (cz l) (cz m) = 0 ∨ B (cz l) (cz m) = 1 := by
  intro n
  induction n with
  | zero =>
    intro l m h
    have := ht_pos l
    omega
  | succ n ih =>
    intro l m h
    obtain ⟨i, hi⟩ := exists_lab l
    by_cases hl : l = sig i
    · rw [hl, B_sig, pr_cz]
      rcases lab_values i m with h1 | h1
      · exact Or.inl h1.symm
      · exact Or.inr h1
    · by_cases hm : m = sig i
      · rw [hm, B_comm, B_sig, pr_cz]
        exact lab_values i l
      · have h1 : lab l i = 1 := by
          rcases (lab_values i l).resolve_left hl with h | h | h <;> omega
        have h2 : ht (perm i l) ≤ n := by
          rw [ht_perm i l hl]
          push_cast at h
          omega
        have h3 := ih (perm i l) (perm i m) h2
        rw [cz_perm_eq i l hl, cz_perm_eq i m hm, B_refl_refl] at h3
        exact h3.imp_left perm_inj

/-- The product of two different positive roots is `-1`, `0` or `1`. -/
theorem B_values (l m : Fin 120) :
    l = m ∨ B (cz l) (cz m) = -1 ∨ B (cz l) (cz m) = 0 ∨ B (cz l) (cz m) = 1 :=
  B_values_aux (ht l).toNat l m (by omega)

theorem cz_injective {l m : Fin 120} (h : cz l = cz m) : l = m := by
  have h1 := B_root m
  rcases B_values l m with h2 | h2 | h2 | h2
  · exact h2
  all_goals rw [h] at h2; omega

theorem exists_add_aux : ∀ (n : ℕ) (l m : Fin 120), ht l ≤ n → B (cz l) (cz m) = -1 →
    ∃ r, cz r = cz l + cz m := by
  intro n
  induction n with
  | zero =>
    intro l m h
    have := ht_pos l
    omega
  | succ n ih =>
    intro l m h hB
    obtain ⟨i, hi⟩ := exists_lab l
    by_cases hl : l = sig i
    · rw [hl, B_sig, pr_cz] at hB
      have hm : m ≠ sig i := by
        rintro rfl
        rw [lab_sig] at hB
        omega
      refine ⟨perm i m, ?_⟩
      funext j
      rw [(cz_perm i m).resolve_left hm j, hB, Pi.add_apply, hl, cz_sig]
      split_ifs <;> ring
    · have h1 : lab l i = 1 := by
        rcases (lab_values i l).resolve_left hl with h | h | h <;> omega
      have hm : m ≠ sig i := by
        rintro rfl
        rw [B_comm, B_sig, pr_cz] at hB
        omega
      have h2 : ht (perm i l) ≤ n := by
        rw [ht_perm i l hl]
        push_cast at h
        omega
      obtain ⟨r, hr⟩ := ih (perm i l) (perm i m) h2 (by
        rw [cz_perm_eq i l hl, cz_perm_eq i m hm, B_refl_refl]
        exact hB)
      rw [cz_perm_eq i l hl, cz_perm_eq i m hm, ← refl_add] at hr
      have hr' : r ≠ sig i := by
        rintro rfl
        have h3 := congrFun (congrArg (refl i) hr) i
        rw [refl_refl, refl_cz, perm_sig, eps, if_pos rfl, Pi.smul_apply, cz_sig, if_pos rfl,
          Pi.add_apply] at h3
        have h4 := cz_nonneg l i
        have h5 := cz_nonneg m i
        rw [smul_eq_mul] at h3
        omega
      exact ⟨perm i r, by rw [cz_perm_eq i r hr', hr, refl_refl]⟩

/-- **The sum of two positive roots with the product `-1` is a root.** -/
theorem exists_add (l m : Fin 120) (h : B (cz l) (cz m) = -1) : ∃ r, cz r = cz l + cz m :=
  exists_add_aux (ht l).toNat l m (by omega) h

theorem ht_add {l m r : Fin 120} (h : cz r = cz l + cz m) : ht r = ht l + ht m := by
  rw [ht_eq, ht_eq, ht_eq, h, ← Finset.sum_add_distrib]
  rfl

/-- **The count of pairs**: in a set of positive roots that is closed under sums the pairs with the
product `1` are at least twice as many as the pairs with the product `-1`. -/
theorem card_pairs {S : Finset (Fin 120)}
    (hS : ∀ l ∈ S, ∀ m ∈ S, ∀ r, cz r = cz l + cz m → r ∈ S) :
    2 * ((S ×ˢ S).filter fun q => B (cz q.1) (cz q.2) = -1).card ≤
      ((S ×ˢ S).filter fun q => B (cz q.1) (cz q.2) = 1).card := by
  have hex : ∀ l m : Fin 120, ∃ r, B (cz l) (cz m) = -1 → cz r = cz l + cz m := by
    intro l m
    by_cases h : B (cz l) (cz m) = -1
    · obtain ⟨r, hr⟩ := exists_add l m h
      exact ⟨r, fun _ => hr⟩
    · exact ⟨l, fun h' => absurd h' h⟩
  choose add hadd using hex
  set M := (S ×ˢ S).filter fun q => B (cz q.1) (cz q.2) = -1 with hM
  have hmem : ∀ q ∈ M, q.1 ∈ S ∧ q.2 ∈ S ∧ B (cz q.1) (cz q.2) = -1 := by
    intro q hq
    rw [hM, Finset.mem_filter, Finset.mem_product] at hq
    exact ⟨hq.1.1, hq.1.2, hq.2⟩
  have h1 : (M.image fun q => (q.1, add q.1 q.2)).card = M.card := by
    refine Finset.card_image_of_injOn fun q hq q' hq' h => ?_
    have e := hadd _ _ (hmem q hq).2.2
    have e' := hadd _ _ (hmem q' hq').2.2
    simp only [Prod.mk.injEq] at h
    rw [h.2, e', h.1] at e
    exact Prod.ext h.1 (cz_injective (add_left_cancel e)).symm
  have h2 : (M.image fun q => (add q.1 q.2, q.2)).card = M.card := by
    refine Finset.card_image_of_injOn fun q hq q' hq' h => ?_
    have e := hadd _ _ (hmem q hq).2.2
    have e' := hadd _ _ (hmem q' hq').2.2
    simp only [Prod.mk.injEq] at h
    rw [h.1, e', h.2] at e
    exact Prod.ext (cz_injective (add_right_cancel e)).symm h.2
  have hdis : Disjoint (M.image fun q => (q.1, add q.1 q.2))
      (M.image fun q => (add q.1 q.2, q.2)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q', hq', h⟩ := Finset.mem_image.1 hx'
    have e := ht_add (hadd _ _ (hmem q hq).2.2)
    have e' := ht_add (hadd _ _ (hmem q' hq').2.2)
    simp only [Prod.mk.injEq] at h
    rw [h.1] at e'
    rw [← h.2] at e
    have := ht_pos q.2
    have := ht_pos q'.1
    omega
  rw [two_mul]
  nth_rewrite 1 [← h1]
  rw [← h2, ← Finset.card_union_of_disjoint hdis]
  refine Finset.card_le_card (Finset.union_subset ?_ ?_)
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hl, hm, hB⟩ := hmem q hq
    have e := hadd _ _ hB
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hl, hS _ hl _ hm _ e⟩, ?_⟩
    simp only [e, B_add_right, B_root, hB]
    norm_num
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hl, hm, hB⟩ := hmem q hq
    have e := hadd _ _ hB
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hS _ hl _ hm _ e, hm⟩, ?_⟩
    simp only [e, B_add_left, B_root, hB]
    norm_num

theorem sum_pairs {S : Finset (Fin 120)}
    (hS : ∀ l ∈ S, ∀ m ∈ S, ∀ r, cz r = cz l + cz m → r ∈ S) :
    2 * (S.card : ℤ) ≤
      ∑ l ∈ S, ∑ m ∈ S, (3 * B (cz l) (cz m) - B (cz l) (cz m) ^ 2) := by
  have h1 : ∀ l m : Fin 120, 3 * B (cz l) (cz m) - B (cz l) (cz m) ^ 2 =
      2 * (if l = m then 1 else 0) + 2 * (if B (cz l) (cz m) = 1 then 1 else 0) -
        4 * (if B (cz l) (cz m) = -1 then 1 else 0) := by
    intro l m
    by_cases hlm : l = m
    · rw [hlm, B_root]
      norm_num
    · rw [if_neg hlm]
      rcases (B_values l m).resolve_left hlm with h | h | h <;> rw [h] <;> norm_num
  have h2 := card_pairs hS
  rw [← Finset.sum_product']
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h3 : (∑ q ∈ S ×ˢ S, if q.1 = q.2 then (1 : ℤ) else 0) = S.card := by
    rw [Finset.sum_product]
    simp
  rw [h3, Finset.sum_boole, Finset.sum_boole]
  zify at h2
  linarith

/-! ### The Cauchy-Schwarz inequality in the span -/

theorem sq_sum_le {ι κ : Type*} [Fintype κ] (s : Finset ι) (x : ι → κ → ℝ) :
    (∑ i ∈ s, ∑ a, x i a * x i a) ^ 2 ≤
      Fintype.card κ * ∑ i ∈ s, ∑ j ∈ s, (∑ a, x i a * x j a) ^ 2 := by
  have h1 : ∑ i ∈ s, ∑ j ∈ s, (∑ a, x i a * x j a) ^ 2 =
      ∑ a, ∑ c, (∑ i ∈ s, x i a * x i c) ^ 2 := by
    have e1 : ∀ i j, (∑ a, x i a * x j a) ^ 2 =
        ∑ a, ∑ c, (x i a * x i c) * (x j a * x j c) := by
      intro i j
      rw [pow_two, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
    have e2 : ∀ a c, (∑ i ∈ s, x i a * x i c) ^ 2 =
        ∑ i ∈ s, ∑ j ∈ s, (x i a * x i c) * (x j a * x j c) := by
      intro a c
      rw [pow_two, Finset.sum_mul_sum]
    simp only [e1, e2]
    calc _ = ∑ i ∈ s, ∑ a, ∑ j ∈ s, ∑ c, (x i a * x i c) * (x j a * x j c) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ a, ∑ i ∈ s, ∑ c, ∑ j ∈ s, (x i a * x i c) * (x j a * x j c) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have h2 : ∑ a, (∑ i ∈ s, x i a * x i a) ^ 2 ≤ ∑ a, ∑ c, (∑ i ∈ s, x i a * x i c) ^ 2 :=
    Finset.sum_le_sum fun a _ =>
      Finset.single_le_sum (f := fun c => (∑ i ∈ s, x i a * x i c) ^ 2)
        (fun c _ => sq_nonneg _) (Finset.mem_univ a)
  rw [h1, Finset.sum_comm]
  refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_
  rw [Finset.card_univ]
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-- The squared products of a family and the dimension. -/
theorem rank_le {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (s : Finset ι) (v : ι → E) :
    (∑ i ∈ s, inner ℝ (v i) (v i)) ^ 2 ≤
      Module.finrank ℝ E * ∑ i ∈ s, ∑ j ∈ s, inner ℝ (v i) (v j) ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  have h : ∀ i j, inner ℝ (v i) (v j) = ∑ a, inner ℝ (v i) (b a) * inner ℝ (v j) (b a) := by
    intro i j
    rw [← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun a _ => by rw [real_inner_comm (v j)]
  simp only [h]
  have h2 := sq_sum_le s fun i a => inner ℝ (v i) (b a)
  rwa [Fintype.card_fin] at h2

/-- The coordinates as a vector of the Euclidean space. -/
noncomputable def vec (y : Fin 8 → ℤ) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun c => (coord y c : ℝ)

theorem inner_vec (x y : Fin 8 → ℤ) : inner ℝ (vec x) (vec y) = ((4 * B x y : ℤ) : ℝ) := by
  rw [four_B, vec, vec, PiLp.inner_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Int.cast_mul]
  exact mul_comm _ _

theorem vec_eq (y : Fin 8 → ℤ) : vec y = ∑ i, (y i : ℝ) • vec (Pi.single i 1) := by
  ext c
  have h : ∀ i, coord (Pi.single i 1) c = simple i c := by
    intro i
    simp [coord, Pi.single_apply]
  simp only [vec, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, h,
    smul_eq_mul]
  rw [coord, Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ => Int.cast_mul _ _

/-- **The rank bound.** -/
theorem rank_B {S : Finset (Fin 120)} {J : Finset (Fin 8)}
    (hJ : ∀ l ∈ S, ∀ i, i ∉ J → cz l i = 0) :
    4 * (S.card : ℤ) ^ 2 ≤ J.card * ∑ l ∈ S, ∑ m ∈ S, B (cz l) (cz m) ^ 2 := by
  let e : J → EuclideanSpace ℝ (Fin 8) := fun i => vec (Pi.single i.1 1)
  let E := Submodule.span ℝ (Set.range e)
  have hmem : ∀ l : S, vec (cz l.1) ∈ E := by
    intro l
    rw [vec_eq]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i ∈ J
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · rw [hJ l.1 l.2 i hi, Int.cast_zero, zero_smul]
      exact Submodule.zero_mem _
  have hrank : Module.finrank ℝ E ≤ J.card := by
    have := finrank_range_le_card (R := ℝ) e
    rwa [Fintype.card_coe] at this
  have h1 := rank_le (Finset.univ : Finset S) fun l => (⟨vec (cz l.1), hmem l⟩ : E)
  simp only [Submodule.coe_inner, inner_vec] at h1
  rw [Finset.sum_coe_sort S fun l => ((4 * B (cz l) (cz l) : ℤ) : ℝ)] at h1
  have h2 : ∀ l : S, (∑ m : S, ((4 * B (cz l.1) (cz m.1) : ℤ) : ℝ) ^ 2) =
      ∑ m ∈ S, ((4 * B (cz l.1) (cz m) : ℤ) : ℝ) ^ 2 := fun l =>
    Finset.sum_coe_sort S fun m => ((4 * B (cz l.1) (cz m) : ℤ) : ℝ) ^ 2
  simp only [h2] at h1
  rw [Finset.sum_coe_sort S fun l => ∑ m ∈ S, ((4 * B (cz l) (cz m) : ℤ) : ℝ) ^ 2] at h1
  simp only [B_root, Finset.sum_const, nsmul_eq_mul] at h1
  have h3 : ∑ l ∈ S, ∑ m ∈ S, ((4 * B (cz l) (cz m) : ℤ) : ℝ) ^ 2 =
      16 * ∑ l ∈ S, ∑ m ∈ S, ((B (cz l) (cz m) : ℤ) : ℝ) ^ 2 := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    push_cast
    ring
  rw [h3] at h1
  have h4 : (0 : ℝ) ≤ ∑ l ∈ S, ∑ m ∈ S, ((B (cz l) (cz m) : ℤ) : ℝ) ^ 2 :=
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ => sq_nonneg _
  have h5 : (Module.finrank ℝ E : ℝ) ≤ J.card := by exact_mod_cast hrank
  have h6 := mul_le_mul_of_nonneg_right h5 h4
  have h7 : 4 * (S.card : ℝ) ^ 2 ≤
      J.card * ∑ l ∈ S, ∑ m ∈ S, ((B (cz l) (cz m) : ℤ) : ℝ) ^ 2 := by
    push_cast at h1 h6 ⊢
    linarith
  exact_mod_cast h7

end EightBound
